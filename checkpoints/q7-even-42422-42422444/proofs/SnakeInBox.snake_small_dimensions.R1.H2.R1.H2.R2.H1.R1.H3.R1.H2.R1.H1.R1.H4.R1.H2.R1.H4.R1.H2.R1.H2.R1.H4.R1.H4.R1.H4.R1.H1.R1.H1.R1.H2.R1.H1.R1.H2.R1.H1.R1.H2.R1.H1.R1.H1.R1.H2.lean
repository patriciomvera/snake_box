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
private def s23311 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 125353654517836) (lf 90117) (lf 90117)) (node (lf 1035923583015338118) (lf 8486529189186280128556) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 14698569923) (lf 7305793441184017317910) (lf 14698569923) (lf 14698569923)) (lf 2105565)) (node (node (lf 1663115) (lf 1117010363385823256) (lf 1663115) (lf 1663115)) (node (lf 1507476) (lf 125351842578508) (lf 1507476) (lf 1507476)) (node (lf 6510338135) (lf 12349390886) (lf 6510338135) (lf 6510338135)) (lf 3178801)) (node (node (lf 1220629) (lf 8486457122796149047324) (lf 1220629) (lf 1220629)) (node (lf 15235375299) (lf 7674728314962298044424) (lf 15235375299) (lf 15235375299)) (node (lf 61029942616135) (lf 8560226107782356140102) (lf 61029942616135) (lf 61029942616135)) (lf 3441009)) (node (node (lf 1302559) (lf 117661971955796) (lf 1302559) (lf 1302559)) (node (lf 1044945627757707400) (lf 114358605185036) (lf 1044945627757707400) (lf 1044945627757707400)) (lf 1941733) (lf 11543863340))) (node (node (node (lf 1597587) (lf 1026940568519524363) (lf 1597587) (lf 1597587)) (node (lf 24741897609229) (lf 1117002666804314176) (lf 24741897609229) (lf 24741897609229)) (node (lf 120960574849172) (lf 6494019610548032061466) (lf 120960574849172) (lf 120960574849172)) (lf 3383707)) (node (node (lf 81605370723245044590002182) (lf 117658213859356) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 135252279607446) (lf 9150593984532266614870) (lf 135252279607446) (lf 135252279607446)) (node (lf 1585320401457348688) (lf 882806693846089776) (lf 1585320401457348688) (lf 1585320401457348688)) (lf 3227973)) (node (node (lf 10256524826167014998022) (lf 102266124582956) (lf 10256524826167014998022) (lf 10256524826167014998022)) (node (lf 1026937276696404162) (lf 828744804203675660) (lf 1026937276696404162) (lf 1026937276696404162)) (lf 135805189808295) (lf 3441021)) (node (node (lf 12819095707) (lf 14630649946) (lf 12819095707) (lf 12819095707)) (node (lf 5436465227) (lf 7305631310497920057364) (lf 5436465227) (lf 5436465227)) (lf 13577312605488510992464) (lf 15033491552))) (node (node (node (lf 13221601413) (lf 1116978477548142616) (lf 13221601413) (lf 13221601413)) (node (lf 1062946280693858444) (lf 136347495825472) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 12765570287955625000986) (lf 127553684439066) (lf 12765570287955625000986) (lf 12765570287955625000986)) (lf 3326223)) (node (node (lf 1187857) (lf 8486276978811053899804) (lf 1187857) (lf 1187857)) (node (lf 4094124077) (lf 909808496441638932) (lf 4094124077) (lf 4094124077)) (node (lf 1859683) (lf 936856486981271620) (lf 1859683) (lf 1859683)) (lf 3342673)) (node (node (lf 85232590957989897410068490) (lf 123157785346106) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 127007083520195) (lf 7674566187574735667212) (lf 127007083520195) (lf 127007083520195)) (lf 66527500738633) (lf 136348502523915)) (node (node (lf 88521290514576) (lf 9150422824656682041388) (lf 88521290514576) (lf 88521290514576)) (node (lf 16040714443) (lf 8191246162823429537812) (lf 16040714443) (lf 16040714443)) (lf 991349) (lf 94567328743468))) (node (node (node (lf 9739988966106397196292) (lf 1008900880973791256) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 16040452267) (lf 1026937269984591948) (lf 16040452267) (lf 16040452267)) (node (lf 6241869853) (lf 7674737335355692335136) (lf 6241869853) (lf 6241869853)) (lf 3391773)) (node (node (lf 11879456905) (lf 1026906483658850332) (lf 11879456905) (lf 11879456905)) (node (lf 1441187619047702560) (lf 90169080578056) (lf 1441187619047702560) (lf 1441187619047702560)) (node (lf 107598678058756990325784612) (lf 8560181067388035842110) (lf 107598678058756990325784612) (lf 107598678058756990325784612)) (lf 3490145)) (node (node (lf 18143888187405) (lf 116561655005256) (lf 18143888187405) (lf 18143888187405)) (node (lf 57729796874309) (lf 96766418878476) (lf 57729796874309) (lf 57729796874309)) (lf 15906463915) (lf 10469212171)) (node (node (lf 10773348923200854310916) (lf 1008900880974053420) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 114912791167120) (lf 7010555464011580047382) (lf 114912791167120) (lf 114912791167120)) (lf 2039929) (lf 102262098051083)))) (node (node (node (node (lf 286739) (lf 963886877550231636) (lf 286739) (lf 286739)) (node (lf 102816082665643) (lf 102259682181178) (lf 102816082665643) (lf 102816082665643)) (node (lf 12544308438262509879364) (lf 7674737329858134196246) (lf 12544308438262509879364) (lf 12544308438262509879364)) (lf 210014640652382)) (node (node (lf 81000833945388945089052676) (lf 1117012562409111576) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 12819308711) (lf 136347495825484) (lf 12819308711) (lf 12819308711)) (node (lf 123710025195735) (lf 114360350015526) (lf 123710025195735) (lf 123710025195735)) (lf 3473723)) (node (node (lf 10182981044251920580612) (lf 9150548916650155622428) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 55530505183301) (lf 108860778528776) (lf 55530505183301) (lf 55530505183301)) (node (lf 131407277777123) (lf 122059750096976) (lf 131407277777123) (lf 131407277777123)) (lf 3375481)) (node (node (lf 6375612447) (lf 126458065109076) (lf 6375612447) (lf 6375612447)) (node (lf 99739700883462732043010058) (lf 122055186694156) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (lf 7584211047) (lf 1105984))) (node (node (node (lf 1409359877) (lf 1026943867054456843) (lf 1409359877) (lf 1409359877)) (node (lf 90673421238057828838834188) (lf 126450682921024) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 12618104422856248672278) (lf 7305703371390492999706) (lf 12618104422856248672278) (lf 12618104422856248672278)) (lf 3293449)) (node (node (lf 1433745) (lf 126454307012636) (lf 1433745) (lf 1433745)) (node (lf 34638710399003) (lf 8412724223781565628506) (lf 34638710399003) (lf 34638710399003)) (node (lf 1585320401323032608) (lf 107763951239216) (lf 1585320401323032608) (lf 1585320401323032608)) (lf 3227975)) (node (node (lf 14429708439) (lf 116559775957036) (lf 14429708439) (lf 14429708439)) (node (lf 1026937276495052932) (lf 82472767504396) (lf 1026937276495052932) (lf 1026937276495052932)) (lf 9076843046387410583718) (lf 3359103)) (node (node (lf 14966841503) (lf 15033303136) (lf 14966841503) (lf 14966841503)) (node (lf 5302214727) (lf 96766955749396) (lf 5302214727) (lf 5302214727)) (lf 974965) (lf 15436144742))) (node (node (node (lf 7231862348606289805445) (lf 13422362648) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 7449485359) (lf 8043744296414825070664) (lf 7449485359) (lf 7449485359)) (node (lf 121510733373595) (lf 7674638256163890004000) (lf 121510733373595) (lf 121510733373595)) (lf 3211543)) (node (node (lf 5435957261) (lf 837755297698627612) (lf 5435957261) (lf 5435957261)) (node (lf 4094009373) (lf 792723702222815268) (lf 4094009373) (lf 4094009373)) (node (lf 15504023779) (lf 13289062470) (lf 15504023779) (lf 15504023779)) (lf 3359063)) (node (node (lf 120407060603027) (lf 136351925076026) (lf 120407060603027) (lf 120407060603027)) (node (lf 7896134315035445444742) (lf 7453232280287582666764) (lf 7896134315035445444742) (lf 7896134315035445444742)) (lf 128108608659657) (lf 94560952975371)) (node (node (lf 123156108116112) (lf 963864884029161516) (lf 123156108116112) (lf 123156108116112)) (node (lf 1712209) (lf 127553281785876) (lf 1712209) (lf 1712209)) (lf 991351) (lf 981879286095626284))) (node (node (node (lf 900799099506311300) (lf 125351036977176) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 1450033) (lf 1008923970718318668) (lf 1450033) (lf 1450033)) (node (lf 6241820749) (lf 8560226086891635212320) (lf 6241820749) (lf 6241820749)) (lf 3178785)) (node (node (lf 14027202705) (lf 9150485866255372320796) (lf 14027202705) (lf 14027202705)) (node (lf 1597507) (lf 96766150443016) (lf 1597507) (lf 1597507)) (node (lf 128108474425509) (lf 7674737355146901635140) (lf 128108474425509) (lf 128108474425509)) (lf 3391845)) (node (node (lf 88521223397525) (lf 125357748158536) (lf 88521223397525) (lf 88521223397525)) (node (lf 12101532530700077023300) (lf 909828289194442764) (lf 12101532530700077023300) (lf 12101532530700077023300)) (lf 130857723248842) (lf 837755301926486044)) (node (node (lf 11611185285) (lf 1116987273641558060) (lf 11611185285) (lf 11611185285)) (node (lf 1728595) (lf 8560081966206000955414) (lf 1728595) (lf 1728595)) (lf 141303956300009) (lf 119852807749643)))) (node (node (node (node (lf 1204357) (lf 116555749425163) (lf 1204357) (lf 1204357)) (node (lf 12550774955) (lf 1116994970222854202) (lf 12550774955) (lf 12550774955)) (node (lf 12544308438262509764628) (lf 114359276273686) (lf 12544308438262509764628) (lf 12544308438262509764628)) (lf 17249018081)) (node (node (lf 95118293049477) (lf 1117015860944044056) (lf 95118293049477) (lf 95118293049477)) (node (lf 16577405095) (lf 9150548947436481200212) (lf 16577405095) (lf 16577405095)) (node (lf 1008928926708973774) (lf 96768432144426) (lf 1008928926708973774) (lf 1008928926708973774)) (lf 3350935)) (node (node (lf 10537312389) (lf 981870488190664732) (lf 10537312389) (lf 10537312389)) (node (lf 97926090784102505085681668) (lf 8560226073697495678984) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 131407277777063) (lf 130856782774366) (lf 131407277777063) (lf 131407277777063)) (lf 3473785)) (node (node (lf 4228112407) (lf 123159664394326) (lf 4228112407) (lf 4228112407)) (node (lf 981897982089117834) (lf 8781650055176219508748) (lf 981897982089117834) (lf 981897982089117834)) (lf 16040911023) (lf 13422362635))) (node (node (node (lf 4630618117) (lf 126452897808486) (lf 4630618117) (lf 4630618117)) (node (lf 95119232770189) (lf 1026938369496236096) (lf 95119232770189) (lf 95119232770189)) (node (lf 999917328870719638) (lf 12349292570) (lf 999917328870719638) (lf 999917328870719638)) (lf 3260685)) (node (node (lf 1695883) (lf 774704902110019612) (lf 1695883) (lf 1695883)) (node (lf 11584834534455803985946) (lf 1035947768579670106) (lf 11584834534455803985946) (lf 11584834534455803985946)) (node (lf 141302345490593) (lf 111062486171696) (lf 141302345490593) (lf 141302345490593)) (lf 3244363)) (node (node (lf 18143619768329) (lf 126455380754476) (lf 18143619768329) (lf 18143619768329)) (node (lf 56630151028807) (lf 7305604284502109274124) (lf 56630151028807) (lf 56630151028807)) (lf 62129454243941) (lf 3473791)) (node (node (lf 53328528777241) (lf 136354743648356) (lf 53328528777241) (lf 53328528777241)) (node (lf 7449731143) (lf 999900282278887444) (lf 7449731143) (lf 7449731143)) (lf 974931) (lf 917515))) (node (node (node (lf 319495) (lf 14630469656) (lf 319495) (lf 319495)) (node (lf 4228243495) (lf 8486529204579442917448) (lf 4228243495) (lf 4228243495)) (node (lf 999920078253867210) (lf 999900283084193824) (lf 999920078253867210) (lf 999920078253867210)) (lf 3326231)) (node (node (lf 3288604689) (lf 8412553052910864777244) (lf 3288604689) (lf 3288604689)) (node (lf 4362592287) (lf 81372987424776) (lf 4362592287) (lf 4362592287)) (node (lf 1892579) (lf 13960151120) (lf 1892579) (lf 1892579)) (lf 3440987)) (node (node (lf 8043492070650799079562) (lf 14362001472) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 8486466157489704943750) (lf 7010528436916257636364) (lf 8486466157489704943750) (lf 8486466157489704943750)) (lf 136355080093924) (lf 5100470283)) (node (node (lf 11208532131) (lf 1035922479140831276) (lf 11208532131) (lf 11208532131)) (node (lf 62128917192777) (lf 7010456384819777716246) (lf 62128917192777) (lf 62128917192777)) (lf 974935) (lf 94565516541959))) (node (node (node (lf 1138699) (lf 109956263641112) (lf 1138699) (lf 1138699)) (node (lf 97318457409680) (lf 1035947767908483148) (lf 97318457409680) (lf 97318457409680)) (node (lf 14832853205) (lf 130852622024736) (lf 14832853205) (lf 14832853205)) (lf 3227943)) (node (node (lf 1812127763) (lf 1008892084881031196) (lf 1812127763) (lf 1812127763)) (node (lf 13356277955) (lf 891813890416492552) (lf 13356277955) (lf 13356277955)) (node (lf 128108474179749) (lf 114362363281476) (lf 128108474179749) (lf 128108474179749)) (lf 3359079)) (node (node (lf 121506572230797) (lf 14227767372) (lf 121506572230797) (lf 121506572230797)) (node (lf 128107132035271) (lf 104463000387596) (lf 128107132035271) (lf 128107132035271)) (lf 130857051963562) (lf 954848888546885643)) (node (node (lf 1026915284114751620) (lf 9150539918246993887276) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 5839151123) (lf 1044936278686892054) (lf 5839151123) (lf 5839151123)) (lf 140754200477880) (lf 116553870311435)))) (node (node (node (node (lf 1597575) (lf 1035945571099918422) (lf 1597575) (lf 1597575)) (node (lf 6862972516324592599178) (lf 8412697184591615311930) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 120960574963908) (lf 130851950936086) (lf 120960574963908) (lf 120960574963908)) (lf 3350935)) (node (node (lf 139275) (lf 10469507100) (lf 139275) (lf 139275)) (node (lf 16577257623) (lf 1026937270790029396) (lf 16577257623) (lf 16577257623)) (node (lf 1008928926440472734) (lf 7453376411968333201450) (lf 1008928926440472734) (lf 1008928926440472734)) (lf 3473729)) (node (node (lf 954848892909928580) (lf 9150593952646429409308) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 125908377215173) (lf 7010429357724455305228) (lf 125908377215173) (lf 125908377215173)) (lf 131407143526567) (lf 3219847)) (node (node (lf 10805829783) (lf 136353804124246) (lf 10805829783) (lf 10805829783)) (node (lf 42336231399437) (lf 7010456383720266088468) (lf 42336231399437) (lf 42336231399437)) (lf 62129856716849) (lf 14227767303))) (node (node (node (lf 11074084997) (lf 981870486713761816) (lf 11074084997) (lf 11074084997)) (node (lf 792728653582860428) (lf 1026943867054456896) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 9076798001593970114710) (lf 111061009776666) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 3211535)) (node (node (lf 1433759) (lf 7895981168451274506268) (lf 1433759) (lf 1433759)) (node (lf 104466155389082) (lf 9150621013826612281444) (lf 104466155389082) (lf 104466155389082)) (node (lf 1013431976714698912) (lf 130853695766576) (lf 1013431976714698912) (lf 1013431976714698912)) (lf 3457357)) (node (node (lf 1269787) (lf 109963645616186) (lf 1269787) (lf 1269787)) (node (lf 98531217821732469624815622) (lf 8191048000041778364428) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (lf 62129454243913) (lf 9060220939)) (node (node (lf 87045020344130017658339344) (lf 837764092986343468) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (node (lf 14966989007) (lf 107762072190996) (lf 14966989007) (lf 14966989007)) (lf 2023651) (lf 16644137080))) (node (node (node (lf 1368199) (lf 917528) (lf 1368199) (lf 1368199)) (node (lf 12819243183) (lf 9150620998433449492552) (lf 12819243183) (lf 12819243183)) (node (lf 1810525) (lf 8560145022098342395936) (lf 1810525) (lf 1810525)) (lf 3277083)) (node (node (lf 10805715085) (lf 954848888547180572) (lf 10805715085) (lf 10805715085)) (node (lf 105015844126878) (lf 8559964864919107715080) (lf 105015844126878) (lf 105015844126878)) (node (lf 1859747) (lf 15973417070) (lf 1859747) (lf 1859747)) (lf 3277151)) (node (node (lf 1286173) (lf 15435874368) (lf 1286173) (lf 1286173)) (node (lf 40136939708425) (lf 8560054939110678544396) (lf 40136939708425) (lf 40136939708425)) (lf 136355080077512) (lf 123151744958475)) (node (node (lf 15235080355) (lf 900814490990870572) (lf 15235080355) (lf 15235080355)) (node (lf 123709085573321) (lf 87970996813846) (lf 123709085573321) (lf 123709085573321)) (lf 2040055) (lf 954865381221548043))) (node (node (node (lf 614411) (lf 125351037075480) (lf 614411) (lf 614411)) (node (lf 11879694480) (lf 1035951066443415628) (lf 11879694480) (lf 11879694480)) (node (lf 14832803997) (lf 8560081973902582349860) (lf 14832803997) (lf 14832803997)) (lf 3309867)) (node (node (lf 10403111059) (lf 1116978477548535836) (lf 10403111059) (lf 10403111059)) (node (lf 13624729795) (lf 1044936277747367944) (lf 13624729795) (lf 13624729795)) (node (lf 1044961022799544484) (lf 111063962566726) (lf 1044961022799544484) (lf 1044961022799544484)) (lf 3285391)) (node (node (lf 990879889489084564) (lf 15301640268) (lf 990879889489084564) (lf 990879889489084564)) (node (lf 128107132035209) (lf 8191246158425383026700) (lf 128107132035209) (lf 128107132035209)) (lf 7584194605) (lf 1026906486276390940)) (node (node (lf 1324114368627269638) (lf 8412697176895033917484) (lf 1324114368627269638) (lf 1324114368627269638)) (node (lf 14295916691) (lf 104463671476246) (lf 14295916691) (lf 14295916691)) (lf 892989) (lf 119856096297036))))) (node (node (node (node (node (lf 155653) (lf 7516815367) (lf 155653) (lf 155653)) (node (lf 1400875) (lf 1026915280557473836) (lf 1400875) (lf 1400875)) (node (lf 14698569875) (lf 7453367393773962166294) (lf 14698569875) (lf 14698569875)) (lf 1941725)) (node (node (lf 1155085) (lf 1008926169741606936) (lf 1155085) (lf 1155085)) (node (lf 12349374612) (lf 1117018059967332428) (lf 12349374612) (lf 12349374612)) (node (lf 6376087639) (lf 1044936279760633894) (lf 6376087639) (lf 6376087639)) (lf 3244337)) (node (node (lf 46731190542357) (lf 8043744272225569259548) (lf 46731190542357) (lf 46731190542357)) (node (lf 8338874188302428700867) (lf 107761266884616) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 61029808136231) (lf 122059079008326) (lf 61029808136231) (lf 61029808136231)) (lf 3457393)) (node (node (lf 2214846491) (lf 119860995244116) (lf 2214846491) (lf 2214846491)) (node (lf 1044949476249747592) (lf 8191291194421656813580) (lf 1044949476249747592) (lf 1044949476249747592)) (lf 1941677) (lf 12483354682))) (node (node (node (lf 1597603) (lf 1026940571136852058) (lf 1597603) (lf 1597603)) (node (lf 26941055082509) (lf 116553870311488) (lf 26941055082509) (lf 26941055082509)) (node (lf 1761367) (lf 828755800259641370) (lf 1761367) (lf 1761367)) (lf 3178761)) (node (node (lf 1187979) (lf 119857237147676) (lf 1187979) (lf 1187979)) (node (lf 135252682260630) (lf 1026938370301657174) (lf 135252682260630) (lf 135252682260630)) (node (lf 1585320401457348640) (lf 936849889374634032) (lf 1585320401457348640) (lf 1585320401457348640)) (lf 3342661)) (node (node (lf 10256777031044682629126) (lf 11543248940) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 954873085387358340) (lf 7231799293808627335180) (lf 954873085387358340) (lf 954873085387358340)) (lf 9076870068535266394310) (lf 3473789)) (node (node (lf 14966579355) (lf 136354072559706) (lf 14966579355) (lf 14966579355)) (node (lf 5436465223) (lf 87970862596116) (lf 5436465223) (lf 5436465223)) (lf 13577312605488510992432) (lf 15033171979))) (node (node (node (lf 11074183301) (lf 11543085080) (lf 11074183301) (lf 11074183301)) (node (lf 3288719403) (lf 981894675969966152) (lf 3288719403) (lf 3288719403)) (node (lf 12765570287955624935450) (lf 130852219371546) (lf 12765570287955624935450) (lf 12765570287955624935450)) (lf 3195157)) (node (node (lf 1140957193) (lf 774704905331245084) (lf 1140957193) (lf 1140957193)) (node (lf 4094124061) (lf 909809595953266710) (lf 4094124061) (lf 4094124061)) (node (lf 6913040483) (lf 13154844740) (lf 6913040483) (lf 6913040483)) (lf 3391829)) (node (node (lf 102815008792731) (lf 125356808634426) (lf 102815008792731) (lf 102815008792731)) (node (lf 127007486189767) (lf 87970325725196) (lf 127007486189767) (lf 127007486189767)) (lf 66528037642313) (lf 85763786211339)) (node (node (lf 1008894837821505680) (lf 900814488306450476) (lf 1008894837821505680) (lf 1008894837821505680)) (node (lf 14966972615) (lf 111060607123476) (lf 14966972615) (lf 14966972615)) (lf 958565) (lf 954857684640038923))) (node (node (node (lf 79791760533807327459983364) (lf 1026915279751708696) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 12819226791) (lf 1035944469373550668) (lf 12819226791) (lf 12819226791)) (node (lf 6510321749) (lf 108862389141536) (lf 6510321749) (lf 6510321749)) (lf 3473693)) (node (node (lf 14026940553) (lf 1035913683047809052) (lf 14026940553) (lf 14026940553)) (node (lf 11806208975238779502624) (lf 91268592222216) (lf 11806208975238779502624) (lf 11806208975238779502624)) (node (lf 107598678076771388835266596) (lf 114361960628286) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (lf 3514795)) (node (node (lf 85837127663781805736280084) (lf 117661166649416) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 44535120437257) (lf 8191147079233580695564) (lf 44535120437257) (lf 44535120437257)) (lf 16040878251) (lf 10470121500)) (node (node (lf 11611185315) (lf 1026915279751970860) (lf 11611185315) (lf 11611185315)) (node (lf 123159329751184) (lf 7674638250666331865110) (lf 123159329751184) (lf 123159329751184)) (lf 1693419988264583272) (lf 5100797963)))) (node (node (node (node (lf 77978150488493595035746308) (lf 963886874261880843) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 11745468587) (lf 954865381221597242) (lf 11745468587) (lf 11745468587)) (node (lf 12544308438262509879316) (lf 108861718052886) (lf 12544308438262509879316) (lf 12544308438262509879316)) (lf 210014640652350)) (node (node (lf 81000834017446539126980612) (lf 1026943867054456856) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 12819308695) (lf 8043744303011894837332) (lf 12819308695) (lf 12819308695)) (node (lf 123710025195727) (lf 122056931524646) (lf 123710025195727) (lf 123710025195727)) (lf 3506491)) (node (node (lf 10537312403) (lf 8265123215508996046876) (lf 10537312403) (lf 10537312403)) (node (lf 55531042054213) (lf 8560181037701221892104) (lf 55531042054213) (lf 55531042054213)) (node (lf 128108608643271) (lf 127557308317776) (lf 128108608643271) (lf 128108608643271)) (lf 3408249)) (node (node (lf 2080595991) (lf 14227996756) (lf 2080595991) (lf 2080595991)) (node (lf 13893198019) (lf 127552744914956) (lf 13893198019) (lf 13893198019)) (lf 7584211023) (lf 524299))) (node (node (node (lf 2483101701) (lf 123152819290123) (lf 2483101701) (lf 2483101701)) (node (lf 90673421238059478307602444) (lf 7516815424) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 122609976631495) (lf 96767358402586) (lf 122609976631495) (lf 122609976631495)) (lf 3178765)) (node (node (lf 1695889) (lf 10469900316) (lf 1695889) (lf 1695889)) (node (lf 34638576050203) (lf 9150593986731289870426) (lf 34638576050203) (lf 34638576050203)) (node (lf 123710025212113) (lf 7453376415266868084784) (lf 123710025212113) (lf 123710025212113)) (lf 3260743)) (node (node (lf 963857191810515078) (lf 119858310889516) (lf 963857191810515078) (lf 963857191810515078)) (node (lf 1026937276696404100) (lf 6272586616372495335436) (lf 1026937276696404100) (lf 1026937276696404100)) (lf 9076870068535266164902) (lf 3383707)) (node (node (lf 1318945) (lf 136354475212896) (lf 1318945) (lf 1318945)) (node (lf 6375989323) (lf 8191147083631627206676) (lf 6375989323) (lf 6375989323)) (lf 958547) (lf 15435874315))) (node (node (node (lf 1105927) (lf 622616) (lf 1105927) (lf 1105927)) (node (lf 3154468903) (lf 8265105225299742343240) (lf 3154468903) (lf 3154468903)) (node (lf 122610245066907) (lf 96767761055776) (lf 122610245066907) (lf 122610245066907)) (lf 3227927)) (node (node (lf 2214731785) (lf 7822257242551085383708) (lf 2214731785) (lf 2214731785)) (node (lf 1564735) (lf 101166881873968) (lf 1564735) (lf 1564735)) (node (lf 1876195) (lf 999907981276201030) (lf 1876195) (lf 1876195)) (lf 3490135)) (node (node (lf 120409073885339) (lf 13422362688) (lf 120409073885339) (lf 120409073885339)) (node (lf 8486430125394151096454) (lf 8191102043237306908684) (lf 8486430125394151096454) (lf 8486430125394151096454)) (lf 136904835915977) (lf 94567328481304)) (node (node (lf 2617548835) (lf 981879282807078956) (lf 2617548835) (lf 2617548835)) (node (lf 53331750395977) (lf 130851816718356) (lf 53331750395977) (lf 53331750395977)) (lf 8121147495) (lf 1008900880973791243))) (node (node (node (lf 900799099506311300) (lf 126450682822680) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 62126769446957) (lf 1035945568885194828) (lf 62126769446957) (lf 62126769446957)) (node (lf 6241820701) (lf 8781587015776552484896) (lf 6241820701) (lf 6241820701)) (lf 3211553)) (node (node (lf 1204243) (lf 954848888547278876) (lf 1204243) (lf 1204243)) (node (lf 4765294659) (lf 8191147077034557440008) (lf 4765294659) (lf 4765294659)) (node (lf 125909316706469) (lf 108864805060676) (lf 125909316706469) (lf 125909316706469)) (lf 3424613)) (node (node (lf 88521223397517) (lf 126457259802696) (lf 88521223397517) (lf 88521223397517)) (node (lf 114912455614661) (lf 12349177868) (lf 114912455614661) (lf 114912455614661)) (lf 130857723248810) (lf 85766202163211)) (node (node (lf 15369347237) (lf 7896161321232462676012) (lf 15369347237) (lf 15369347237)) (node (lf 5839167571) (lf 8781442895090918227990) (lf 5839167571) (lf 5839167571)) (lf 141303956185273) (lf 123151745286155)))) (node (node (node (node (lf 1335429) (lf 1008923973335646294) (lf 1335429) (lf 1335429)) (node (lf 102816082649251) (lf 7822320309438543102010) (lf 102816082649251) (lf 102816082649251)) (node (lf 121510330785941) (lf 8781587010278994346006) (lf 121510330785941) (lf 121510330785941)) (lf 17249009888)) (node (node (lf 702640716170477700) (lf 125351842578456) (lf 702640716170477700) (lf 702640716170477700)) (node (lf 16577405079) (lf 8265123246295321624660) (lf 16577405079) (lf 16577405079)) (node (lf 8265145767599913156766) (lf 8560081977201117233194) (lf 8265145767599913156766) (lf 8265145767599913156766)) (lf 3375425)) (node (node (lf 117108525670533) (lf 9150566931048665137180) (lf 117108525670533) (lf 117108525670533)) (node (lf 117111478853827) (lf 122054918258696) (lf 117111478853827) (lf 117111478853827)) (node (lf 135805324288199) (lf 130857453863016) (lf 135805324288199) (lf 135805324288199)) (lf 3506553)) (node (node (lf 6375596055) (lf 125358687682646) (lf 6375596055) (lf 6375596055)) (node (lf 44535388921925) (lf 8781695091172493295628) (lf 44535388921925) (lf 44535388921925)) (lf 131407076245678) (lf 13422911560))) (node (node (node (lf 4630683653) (lf 10469212184) (lf 4630683653) (lf 4630683653)) (node (lf 130303739125925) (lf 1008926169741606976) (lf 130303739125925) (lf 130303739125925)) (node (lf 1108007568553951382) (lf 1044936278955327514) (lf 1108007568553951382) (lf 1108007568553951382)) (lf 3293453)) (node (node (lf 1302663) (lf 7379472334386467536924) (lf 1302663) (lf 1302663)) (node (lf 105015911211163) (lf 1026943867859796064) (lf 105015911211163) (lf 105015911211163)) (node (lf 123709890896033) (lf 114361021104176) (lf 123709890896033) (lf 123709890896033)) (lf 3342667)) (node (node (lf 18143619751945) (lf 11543642156) (lf 18143619751945) (lf 18143619751945)) (node (lf 56630687899719) (lf 7453178237092054122508) (lf 56630687899719) (lf 56630687899719)) (lf 66527500755045) (lf 3506559)) (node (node (lf 53330676293661) (lf 15435956326) (lf 53330676293661) (lf 53330676293661)) (node (lf 7449862223) (lf 104463537258516) (lf 7449862223) (lf 7449862223)) (lf 974899) (lf 1138800))) (node (node (node (lf 581639) (lf 15033171992) (lf 581639) (lf 581639)) (node (lf 7449600047) (lf 1026930673720262728) (lf 7449600047) (lf 7449600047)) (node (lf 999920078253867162) (lf 1044936279357980704) (lf 999920078253867162) (lf 999920078253867162)) (lf 3490073)) (node (node (lf 5436088337) (lf 9150422815860589019164) (lf 5436088337) (lf 5436088337)) (node (lf 11732417495893935505438) (lf 8559955857719852957704) (lf 11732417495893935505438) (lf 11732417495893935505438)) (node (lf 15504007363) (lf 1044949475108126800) (lf 15504007363) (lf 15504007363)) (lf 3473755)) (node (node (lf 8043618172539944263818) (lf 14630469696) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 1646665) (lf 7453250294686092181516) (lf 1646665) (lf 1646665)) (lf 128108541542600) (lf 116557292929048)) (node (node (lf 11476967587) (lf 94565516705836) (lf 11476967587) (lf 11476967587)) (node (lf 101553310987325458780586000) (lf 84672461881366) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (lf 7986798679) (lf 94565516541963))) (node (node (node (lf 106507) (lf 1008916274136809496) (lf 106507) (lf 106507)) (node (lf 11879694508) (lf 119854284357708) (lf 11879694508) (lf 11879694508)) (node (lf 14832853149) (lf 93469494558756) (lf 14832853149) (lf 14832853149)) (lf 3309863)) (node (node (lf 10134659219) (lf 1026906483658948636) (lf 10134659219) (lf 10134659219)) (node (lf 13624713411) (lf 936849886690279432) (lf 13624713411) (lf 13624713411)) (node (lf 130307497435301) (lf 8560226106682844512324) (lf 130307497435301) (lf 130307497435301)) (lf 3424615)) (node (node (lf 88521223348365) (lf 14362001484) (lf 88521223348365) (lf 88521223348365)) (node (lf 128106595147913) (lf 8191210129628363997196) (lf 128106595147913) (lf 128106595147913)) (lf 1941613) (lf 954848892238331932)) (node (node (lf 1368103) (lf 8043744281021662281772) (lf 1368103) (lf 1368103)) (node (lf 14430150867) (lf 7305766419586253045782) (lf 14430150867) (lf 14430150867)) (lf 136905708339384) (lf 117656804573260)))) (node (node (node (node (lf 1204363) (lf 117655261069323) (lf 1204363) (lf 1204363)) (node (lf 1417261) (lf 981886980865081402) (lf 1417261) (lf 1417261)) (node (lf 120960574963860) (lf 7010483408616565243930) (lf 120960574963860) (lf 120960574963860)) (lf 3449251)) (node (node (lf 90119) (lf 109961632350236) (lf 90119) (lf 90119)) (node (lf 104465954029718) (lf 9150611997831264501844) (lf 104465954029718) (lf 104465954029718)) (node (lf 1004422578034032798) (lf 108863060230186) (lf 1004422578034032798) (lf 1004422578034032798)) (lf 3506497)) (node (node (lf 1237015) (lf 8486529180390187106332) (lf 1237015) (lf 1237015)) (node (lf 117111478853765) (lf 7305577262904345001996) (lf 117111478853765) (lf 117111478853765)) (lf 127008828350631) (lf 3375485)) (node (node (lf 12819112095) (lf 123159932829786) (lf 12819112095) (lf 12819112095)) (node (lf 44535388872717) (lf 7305604288900155785236) (lf 44535388872717) (lf 44535388872717)) (lf 62129722695761) (lf 14228185172))) (node (node (node (lf 13221568645) (lf 1026906483658555416) (lf 13221568645) (lf 13221568645)) (node (lf 1062946280693907620) (lf 1035951066443415616) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 1794139) (lf 114359544709146) (lf 1794139) (lf 1794139)) (lf 3244303)) (node (node (lf 1695903) (lf 8043555121041219354652) (lf 1695903) (lf 1695903)) (node (lf 12550750362) (lf 1117018059967430756) (lf 12550750362) (lf 12550750362)) (node (lf 1153045214564941984) (lf 8560289146082511536176) (lf 1153045214564941984) (lf 1153045214564941984)) (lf 3490125)) (node (node (lf 50031738724379) (lf 12482871354) (lf 50031738724379) (lf 50031738724379)) (node (lf 98531217821735768159698950) (lf 8781343810401557757964) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (lf 66527500755017) (lf 117656804573195)) (node (node (lf 87046200935750735069642768) (lf 837764093791649836) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (node (lf 16040730831) (lf 7453376399873705295892) (lf 16040730831) (lf 16040730831)) (lf 2023635) (lf 837764092583575563))) (node (node (node (lf 1630343) (lf 16643981336) (lf 1630343) (lf 1630343)) (node (lf 16040468655) (lf 1117002666804641864) (lf 16040468655) (lf 16040468655)) (node (lf 6510321755) (lf 7674728328156437577760) (lf 6510321755) (lf 6510321755)) (lf 3293467)) (node (node (lf 11879456909) (lf 963856087936139292) (lf 11879456909) (lf 11879456909)) (node (lf 35738356260913) (lf 7674566185375712411656) (lf 35738356260913) (lf 35738356260913)) (node (lf 1876069) (lf 1071978769453793374) (lf 1876069) (lf 1876069)) (lf 3318163)) (node (node (lf 18143888236565) (lf 917568) (lf 18143888236565) (lf 18143888236565)) (node (lf 57729796874311) (lf 8781415867995595816972) (lf 57729796874311) (lf 57729796874311)) (lf 16040960227) (lf 125351036649483)) (node (node (lf 15235113123) (lf 954857684640301100) (lf 15235113123) (lf 15235113123)) (node (lf 123709085524113) (lf 8191075027137100775446) (lf 123709085524113) (lf 123709085524113)) (lf 16577781975) (lf 963872580610506763))) (node (node (node (lf 1155211) (lf 7516815384) (lf 1155211) (lf 1155211)) (node (lf 11879678096) (lf 123152819290188) (lf 11879678096) (lf 11879678096)) (node (lf 1826911) (lf 108862657576996) (lf 1826911) (lf 1826911)) (lf 3391789)) (node (node (lf 14161207443) (lf 8043735265026314502172) (lf 14161207443) (lf 14161207443)) (node (lf 14161600707) (lf 104462731952136) (lf 14161600707) (lf 14161600707)) (node (lf 1062975421309026468) (lf 8560199086184591867974) (lf 1062975421309026468) (lf 1062975421309026468)) (lf 3309935)) (node (node (lf 990879889489084556) (lf 15435874380) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 1044949476249747652) (lf 111060070252556) (lf 1044949476249747652) (lf 1044949476249747652)) (lf 7315693645) (lf 85769423388683)) (node (node (lf 11745419427) (lf 981879284283686956) (lf 11745419427) (lf 11745419427)) (node (lf 14698602707) (lf 8191210135125922136086) (lf 14698602707) (lf 14698602707)) (lf 761917) (lf 123151745384459))))) (node (node (node (node (node (lf 286725) (lf 9060614220) (lf 286725) (lf 286725)) (node (lf 90067113590792198824411146) (lf 9150611975841031946284) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 8043744303020015894674) (lf 7674728322658879438870) (lf 8043744303020015894674) (lf 8043744303020015894674)) (lf 17181802716)) (node (node (lf 42334217805837) (lf 1026940568519524376) (lf 42334217805837) (lf 42334217805837)) (node (lf 1343636) (lf 126451354222668) (lf 1343636) (lf 1343636)) (node (lf 6376087631) (lf 107763280150566) (lf 6376087631) (lf 6376087631)) (lf 3359035)) (node (node (lf 10182728842672787832836) (lf 8265105201110486532124) (lf 10182728842672787832836) (lf 10182728842672787832836)) (node (lf 1613893) (lf 8560172030501967134728) (lf 1613893) (lf 1613893)) (node (lf 108203214782563847118798918) (lf 127556637229126) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (lf 3482023)) (node (node (lf 2214846487) (lf 123159530176596) (lf 2214846487) (lf 2214846487)) (node (lf 1044949476249731208) (lf 8560226075896518934540) (lf 1044949476249731208) (lf 1044949476249731208)) (lf 15906676909) (lf 12482723851))) (node (node (node (lf 7158066364012550996100) (lf 119854284357643) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 90673421238059478307651620) (lf 117653516156992) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 52232641372183) (lf 93468823470106) (lf 52232641372183) (lf 52232641372183)) (lf 3211529)) (node (node (lf 1187975) (lf 123155772080156) (lf 1187975) (lf 1187975)) (node (lf 2039993) (lf 9150621006130030886998) (lf 2039993) (lf 2039993)) (node (lf 12986944728738600452128) (lf 12349472816) (lf 12986944728738600452128) (lf 12986944728738600452128)) (lf 3162439)) (node (node (lf 10671546515) (lf 109962706092076) (lf 10671546515) (lf 10671546515)) (node (lf 1026930679425286276) (lf 7453160222693544607756) (lf 1026930679425286276) (lf 1026930679425286276)) (lf 9076870068535266394278) (lf 3506557)) (node (node (lf 12819095703) (lf 125359358771296) (lf 12819095703) (lf 12819095703)) (node (lf 6376005711) (lf 8560009907512451268628) (lf 6376005711) (lf 6376005711)) (lf 13577312605488510795824) (lf 15301927012))) (node (node (node (lf 13221666949) (lf 12482723864) (lf 13221666949) (lf 13221666949)) (node (lf 3288719399) (lf 1117002666804346952) (lf 3288719399) (lf 3288719399)) (node (lf 12765561280206010400794) (lf 8781650062872800903194) (lf 12765561280206010400794) (lf 12765561280206010400794)) (lf 3227925)) (node (node (lf 2214731789) (lf 9150359765465805717532) (lf 2214731789) (lf 2214731789)) (node (lf 4362575917) (lf 909815093511405600) (lf 4362575917) (lf 4362575917)) (node (lf 6778806339) (lf 1044942878038360132) (lf 6778806339) (lf 6778806339)) (lf 3424597)) (node (node (lf 120407194837147) (lf 126456320278586) (lf 120407194837147) (lf 120407194837147)) (node (lf 127008023060679) (lf 90169349013516) (lf 127008023060679) (lf 127008023060679)) (lf 108807751488355205487820872) (lf 1105944)) (node (node (lf 123156108132508) (lf 94563100786732) (lf 123156108132508) (lf 123156108132508)) (node (lf 16040714439) (lf 114359142055956) (lf 16040714439) (lf 16040714439)) (lf 958549) (lf 963864884028997643))) (node (node (node (lf 9740205138888510980100) (lf 94565516541976) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 16040452263) (lf 116555749425228) (lf 16040452263) (lf 16040452263)) (node (lf 6510321741) (lf 111061412429856) (lf 6510321741) (lf 6510321741)) (lf 3490077)) (node (node (lf 11879587985) (lf 85769423683612) (lf 11879587985) (lf 11879587985)) (node (lf 1441187619047604256) (lf 828759097586614280) (lf 1441187619047604256) (lf 1441187619047604256)) (node (lf 107598678076773038304034852) (lf 122058542137406) (lf 107598678076773038304034852) (lf 107598678076773038304034852)) (lf 3539297)) (node (node (lf 85837127663781805736280076) (lf 119860189937736) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 57729259970569) (lf 8560081960708442816524) (lf 57729259970569) (lf 57729259970569)) (lf 16040681643) (lf 774704900767711243)) (node (node (lf 125905692565667) (lf 1035922479140929580) (lf 125905692565667) (lf 125905692565667)) (node (lf 1008921229322158224) (lf 96767089967126) (lf 1008921229322158224) (lf 1008921229322158224)) (lf 1693419988264583272) (lf 116553870213131)))) (node (node (node (node (lf 1106053) (lf 981901273039798283) (lf 1106053) (lf 1106053)) (node (lf 102815948431523) (lf 963872580610555962) (lf 102815948431523) (lf 102815948431523)) (node (lf 12544308434414017740820) (lf 7674755344256643710998) (lf 12544308434414017740820) (lf 12544308434414017740820)) (lf 210014640521278)) (node (node (lf 81000834017453136398098442) (lf 1035951066443415576) (lf 81000834017453136398098442) (lf 81000834017453136398098442)) (node (lf 16577454265) (lf 8265105231896812109908) (lf 16577454265) (lf 16577454265)) (node (lf 123710025162911) (lf 127554489745446) (lf 123710025162911) (lf 123710025162911)) (lf 3522875)) (node (node (lf 117108525670547) (lf 8412697168098940895260) (lf 117108525670547) (lf 117108525670547)) (node (lf 55531042086981) (lf 111059801817096) (lf 55531042086981) (lf 55531042086981)) (node (lf 128108608643239) (lf 130855843250256) (lf 128108608643239) (lf 128108608643239)) (lf 3424633)) (node (node (lf 4228112411) (lf 136353669906516) (lf 4228112411) (lf 4228112411)) (node (lf 14698537163) (lf 130851279847436) (lf 14698537163) (lf 14698537163)) (lf 13503521126143398363182) (lf 1138752))) (node (node (node (lf 4630585349) (lf 1035953267681312868) (lf 4630585349) (lf 4630585349)) (node (lf 97318390292645) (lf 136347495530560) (lf 97318390292645) (lf 97318390292645)) (node (lf 118211661586583) (lf 8191147086930162090010) (lf 118211661586583) (lf 118211661586583)) (lf 3195149)) (node (node (lf 1302667) (lf 136349911810076) (lf 1302667) (lf 1302667)) (node (lf 11584834534455804051498) (lf 8486529214475047567450) (lf 11584834534455804051498) (lf 11584834534455804051498)) (node (lf 141302345490641) (lf 108863462883376) (lf 141302345490641) (lf 141302345490641)) (lf 3342663)) (node (node (lf 18143619768341) (lf 123156845821996) (lf 18143619768341) (lf 18143619768341)) (node (lf 1630279) (lf 828747003226963980) (lf 1630279) (lf 1630279)) (lf 9076870067985174806694) (lf 3408255)) (node (node (lf 35736342749209) (lf 126459138850916) (lf 35736342749209) (lf 35736342749209)) (node (lf 7449731147) (lf 8560081965106489327636) (lf 7449731147) (lf 7449731147)) (lf 958515) (lf 917511))) (node (node (node (lf 73735) (lf 14227767320) (lf 73735) (lf 73735)) (node (lf 4228243499) (lf 8265123239698251857992) (lf 4228243499) (lf 4228243499)) (node (lf 122610245001371) (lf 8191147090228696973344) (lf 122610245001371) (lf 122610245001371)) (lf 3277079)) (node (node (lf 3288473609) (lf 7896044218846057807900) (lf 3288473609) (lf 3288473609)) (node (lf 4362592315) (lf 13959602256) (lf 4362592315) (lf 4362592315)) (node (lf 15369789635) (lf 1044943977549987910) (lf 15369789635) (lf 15369789635)) (lf 3359067)) (node (node (lf 120409073868947) (lf 622656) (lf 120409073868947) (lf 120409073868947)) (node (lf 8486466154191170060422) (lf 6494019602851450667020) (lf 8486466154191170060422) (lf 8486466154191170060422)) (lf 136904835899593) (lf 4295163915)) (node (node (lf 2886000675) (lf 1008900880973955116) (lf 2886000675) (lf 2886000675)) (node (lf 62127843418185) (lf 5903651740395191353366) (lf 62127843418185) (lf 62127843418185)) (lf 8121147479) (lf 1026915279751708683))) (node (node (node (lf 109960357789828) (lf 7516717080) (lf 109960357789828) (lf 109960357789828)) (node (lf 62125695672337) (lf 117655261069388) (lf 62125695672337) (lf 62125695672337)) (node (lf 6241755165) (lf 122056528871456) (lf 6241755165) (lf 6241755165)) (lf 3244321)) (node (node (lf 1543675923) (lf 963856087936237596) (lf 1543675923) (lf 1543675923)) (node (lf 5033730115) (lf 8560081958509419560968) (lf 5033730115) (lf 5033730115)) (node (lf 130307766132933) (lf 8560181070686570725444) (lf 130307766132933) (lf 130307766132933)) (lf 3457381)) (node (node (lf 121506840682651) (lf 13422690376) (lf 121506840682651) (lf 121506840682651)) (node (lf 128106595147973) (lf 1044936278015803404) (lf 128106595147973) (lf 128106595147973)) (lf 130857723052202) (lf 85767007469579)) (node (node (lf 125905692565637) (lf 8412670155297269645356) (lf 125905692565637) (lf 125905692565637)) (node (lf 6107603027) (lf 12349259798) (lf 6107603027) (lf 6107603027)) (lf 140754200477928) (lf 125351036977163)))) (node (node (node (node (lf 1597573) (lf 1008923970718318603) (lf 1597573) (lf 1597573)) (node (lf 12550791339) (lf 9150485882748046737466) (lf 12550791339) (lf 12550791339)) (node (lf 117112149942421) (lf 122055857782806) (lf 117112149942421) (lf 117112149942421)) (lf 3195139)) (node (node (lf 774698310208405636) (lf 94568469331996) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 12819161239) (lf 8486484175180238897236) (lf 12819161239) (lf 12819161239)) (node (lf 1008928926708973726) (lf 12349423658) (lf 1008928926708973726) (lf 1008928926708973726)) (lf 3408193)) (node (node (lf 14295474325) (lf 8412724189696705167388) (lf 14295474325) (lf 14295474325)) (node (lf 125907571876035) (lf 127552476479496) (lf 125907571876035) (lf 125907571876035)) (lf 135805324288167) (lf 3539321)) (node (node (lf 6375858207) (lf 126458199326806) (lf 6375858207) (lf 6375858207)) (node (lf 59928820162635) (lf 82473304375316) (lf 59928820162635) (lf 59928820162635)) (lf 62129856913489) (lf 622599))) (node (node (node (lf 9463472261) (lf 774704900767711256) (lf 9463472261) (lf 9463472261)) (node (lf 97318390243469) (lf 1026940568519524416) (lf 97318390243469) (lf 97318390243469)) (node (lf 1108003719927611542) (lf 104463939911706) (lf 1108003719927611542) (lf 1108003719927611542)) (lf 3326221)) (node (node (lf 1433735) (lf 774704902915325980) (lf 1433735) (lf 1433735)) (node (lf 12752216234) (lf 1117015860944175200) (lf 12752216234) (lf 12752216234)) (node (lf 141302345375905) (lf 122057602613296) (lf 141302345375905) (lf 141302345375905)) (lf 3375437)) (node (node (lf 1261025489527685140) (lf 136350985551916) (lf 1261025489527685140) (lf 1261025489527685140)) (node (lf 98530627489893313900199942) (lf 7674539165976971395084) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (lf 57731273498697) (lf 3539327)) (node (node (lf 35736342700049) (lf 136354877866086) (lf 35736342700049) (lf 35736342700049)) (node (lf 14027448523) (lf 8560145015501272629268) (lf 14027448523) (lf 14027448523)) (lf 811091) (lf 16644104312))) (node (node (node (lf 1122439) (lf 15301640216) (lf 1122439) (lf 1122439)) (node (lf 11879702699) (lf 9150611991234194735176) (lf 11879702699) (lf 11879702699)) (node (lf 999920078253801626) (lf 7674701306558673305632) (lf 999920078253801626) (lf 999920078253801626)) (lf 3195163)) (node (node (lf 5436219409) (lf 900805692213428252) (lf 5436219409) (lf 5436219409)) (node (lf 12819325103) (lf 7305586267904576503816) (lf 12819325103) (lf 12819325103)) (node (lf 15504007331) (lf 14899675230) (lf 15504007331) (lf 15504007331)) (lf 3490139)) (node (node (lf 8043618171440365453450) (lf 15033172032) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 44535120453701) (lf 93467883945996) (lf 44535120453701) (lf 44535120453701)) (lf 1117020816129425608) (lf 116553869885451)) (node (node (lf 15235063971) (lf 1116987273641459756) (lf 15235063971) (lf 15235063971)) (node (lf 101553901283135817486237712) (lf 7010483406417541988374) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (lf 16712130791) (lf 102258876825611))) (node (node (node (lf 221195) (lf 109958679560216) (lf 221195) (lf 221195)) (node (lf 97318457409680) (lf 1117012562409111628) (lf 97318457409680) (lf 97318457409680)) (node (lf 15101305045) (lf 8560054952304818077732) (lf 15101305045) (lf 15101305045)) (lf 3195179)) (node (node (lf 10403094675) (lf 1035913683047907356) (lf 10403094675) (lf 10403094675)) (node (lf 14161584323) (lf 12349145096) (lf 14161584323) (lf 14161584323)) (node (lf 1062977070778040516) (lf 122058944790596) (lf 1062977070778040516) (lf 1062977070778040516)) (lf 3457383)) (node (node (lf 121506840682645) (lf 14630469708) (lf 121506840682645) (lf 121506840682645)) (node (lf 114912455598217) (lf 7453376395475658784780) (lf 114912455598217) (lf 114912455598217)) (lf 7584194661) (lf 963856087935844363)) (node (node (lf 1324083581831888902) (lf 8412679162496524402732) (lf 1324083581831888902) (lf 1324083581831888902)) (node (lf 14698586323) (lf 7453340372176197894166) (lf 14698586323) (lf 14698586323)) (lf 140754200363192) (lf 117653516156939)))) (node (node (node (node (lf 1597579) (lf 1008926169741606923) (lf 1597579) (lf 1597579)) (node (lf 26941055131685) (lf 1026922977138868282) (lf 26941055131685) (lf 26941055131685)) (node (lf 117112082825364) (lf 7305631313796454940698) (lf 117112082825364) (lf 117112082825364)) (lf 3482023)) (node (node (lf 253963) (lf 10469605404) (lf 253963) (lf 253963)) (node (lf 135252682408102) (lf 981902374027870294) (lf 135252682408102) (lf 135252682408102)) (node (lf 1843297) (lf 8560181056392919564330) (lf 1843297) (lf 1843297)) (lf 3522881)) (node (node (lf 47830433718291) (lf 1026906484464451612) (lf 47830433718291) (lf 47830433718291)) (node (lf 125907571875973) (lf 81373255860236) (lf 125907571875973) (lf 125907571875973)) (lf 135805726941351) (lf 3391869)) (node (node (lf 14966595743) (lf 125358956118106) (lf 14966595743) (lf 14966595743)) (node (lf 100344827939109294114947084) (lf 84672327663636) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (lf 62129722695729) (lf 14227767307))) (node (node (node (lf 10000375941) (lf 1035913683047514136) (lf 10000375941) (lf 10000375941)) (node (lf 1062946280693907596) (lf 1117015860944044096) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 52232909840411) (lf 8191291202118238208026) (lf 52232909840411) (lf 52232909840411)) (lf 3260687)) (node (node (lf 1695919) (lf 8264916049926136627228) (lf 1695919) (lf 1695919)) (node (lf 104466155389082) (lf 1117019159479058534) (lf 104466155389082) (lf 104466155389082)) (node (lf 1153045214564843680) (lf 12752191550) (lf 1153045214564843680) (lf 1153045214564843680)) (lf 3178833)) (node (node (lf 85231410240267290920763402) (lf 116560715481146) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 113812943986883) (lf 7010483400919983849484) (lf 113812943986883) (lf 113812943986883)) (lf 66528037642341) (lf 123154362793995)) (node (node (lf 123705863954589) (lf 7822257251347178405932) (lf 123705863954589) (lf 123705863954589)) (node (lf 13893198023) (lf 7674737328758622568468) (lf 13893198023) (lf 13893198023)) (lf 1859795) (lf 837764098019508268))) (node (node (node (lf 1122313) (lf 94562295316504) (lf 1122313) (lf 1122313)) (node (lf 11745452199) (lf 981901273039798348) (lf 11745452199) (lf 11745452199)) (node (lf 6241869909) (lf 107762877497376) (lf 6241869909) (lf 6241869909)) (lf 3326235)) (node (node (lf 14026940557) (lf 981870486714056732) (lf 14026940557) (lf 14026940557)) (node (lf 35738356162593) (lf 87970057289736) (lf 35738356162593) (lf 35738356162593)) (node (lf 107598678076773038304280644) (lf 1071984267011932264) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (lf 3408225)) (node (node (lf 18143888236557) (lf 16643981376) (lf 18143888236557) (lf 18143888236557)) (node (lf 44535120453641) (lf 7010555458514021908492) (lf 44535120453641) (lf 44535120453641)) (lf 15906660555) (lf 126452897726488)) (node (node (lf 1017906985415508131) (lf 963864884029259820) (lf 1017906985415508131) (lf 1017906985415508131)) (node (lf 123159329751240) (lf 8560009908611962896406) (lf 123159329751240) (lf 123159329751240)) (lf 2023655) (lf 981886979388424203))) (node (node (node (lf 1269899) (lf 981902372551442456) (lf 1269899) (lf 1269899)) (node (lf 12416491669) (lf 1117015860944044108) (lf 12416491669) (lf 12416491669)) (node (lf 53332690034775) (lf 114360215797796) (lf 53332690034775) (lf 53332690034775)) (lf 3457325)) (node (node (lf 14161240211) (lf 8265096193911231774748) (lf 14161240211) (lf 14161240211)) (node (lf 15235342531) (lf 8560145008904202862600) (lf 15235342531) (lf 15235342531)) (node (lf 1062977070777794724) (lf 8781560015069509140550) (lf 1062977070777794724) (lf 1062977070777794724)) (lf 3375473)) (node (node (lf 990878240020267148) (lf 917580) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 936859236700815496) (lf 8191264172823892541452) (lf 936859236700815496) (lf 936859236700815496)) (lf 7315693613) (lf 11543830572)) (node (node (lf 15503515811) (lf 8412724198492798189612) (lf 15503515811) (lf 15503515811)) (node (lf 14430134467) (lf 8560145016600784257046) (lf 14430134467) (lf 14430134467)) (lf 1711431637323710524) (lf 123154631229516))))) (node (node (node (node (node (lf 548869) (lf 7516815371) (lf 548869) (lf 548869)) (node (lf 10994466657705893576714) (lf 1116987273641852972) (lf 10994466657705893576714) (lf 10994466657705893576714)) (node (lf 1744981) (lf 107762206408726) (lf 1744981) (lf 1744981)) (lf 7449862207)) (node (node (lf 80999653353768227677749252) (lf 119854284357656) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 12349374612) (lf 1117019159478976588) (lf 12349374612) (lf 12349374612)) (node (lf 105784551419033653416149022) (lf 108862791794726) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (lf 3391803)) (node (node (lf 83418980732527781374738436) (lf 963856089681149980) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 46734412161093) (lf 7674737322161552801800) (lf 46734412161093) (lf 46734412161093)) (node (lf 108203214782563847118798886) (lf 127556905664586) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (lf 3252619)) (node (node (lf 4228128799) (lf 125358553464916) (lf 4228128799) (lf 4228128799)) (node (lf 1663051) (lf 8781587004781436207116) (lf 1663051) (lf 1663051)) (lf 1957999) (lf 524295))) (node (node (node (lf 872488965) (lf 119856096477274) (lf 872488965) (lf 872488965)) (node (lf 90673421238059478307651596) (lf 123151745384512) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 12618104422856248672326) (lf 828759098794573850) (lf 12618104422856248672326) (lf 12618104422856248672326)) (lf 3227913)) (node (node (lf 1302673) (lf 125354795368476) (lf 1302673) (lf 1302673)) (node (lf 1531963) (lf 1117010363386036310) (lf 1531963) (lf 1531963)) (node (lf 1585320401457250336) (lf 1044936280431722544) (lf 1585320401457250336) (lf 1585320401457250336)) (lf 3211591)) (node (node (lf 14429642899) (lf 11543347244) (lf 14429642899) (lf 14429642899)) (node (lf 8412670170696942895236) (lf 7674521151578461880332) (lf 8412670170696942895236) (lf 8412670170696942895236)) (lf 8781695141208057757862) (lf 3539325)) (node (node (lf 14966579351) (lf 126458870415456) (lf 14966579351) (lf 14966579351)) (node (lf 7449747535) (lf 6494019607249497178132) (lf 7449747535) (lf 7449747535)) (lf 13577312604388730732592) (lf 15301959780))) (node (node (node (lf 13221798021) (lf 524312) (lf 13221798021) (lf 13221798021)) (node (lf 4228259887) (lf 9150539933640156676168) (lf 4228259887) (lf 4228259887)) (node (lf 12765570287405265141786) (lf 6494019613846566944800) (lf 12765570287405265141786) (lf 12765570287405265141786)) (lf 3162391)) (node (node (lf 3288473613) (lf 837755296893321244) (lf 3288473613) (lf 3288473613)) (node (lf 4362575901) (lf 10738376736) (lf 4362575901) (lf 4362575901)) (node (lf 6778806307) (lf 936857586492899398) (lf 6778806307) (lf 6778806307)) (lf 3490133)) (node (node (lf 102814874558611) (lf 12483166266) (lf 102814874558611) (lf 102814874558611)) (node (lf 127008023109831) (lf 8560027917512914272268) (lf 127008023109831) (lf 127008023109831)) (lf 136904835916005) (lf 1138712)) (node (node (lf 123156108132496) (lf 954857684640202796) (lf 123156108132496) (lf 123156108132496)) (node (lf 16040845519) (lf 122055723565076) (lf 16040845519) (lf 16040845519)) (lf 2023543) (lf 981879282806915083))) (node (node (node (lf 79174032212100) (lf 119852807749656) (lf 79174032212100) (lf 79174032212100)) (node (lf 16040583343) (lf 1117009263874179148) (lf 16040583343) (lf 16040583343)) (node (lf 6510321693) (lf 114359947362336) (lf 6510321693) (lf 6510321693)) (lf 3522845)) (node (node (lf 14027071633) (lf 1116978477548437532) (lf 14027071633) (lf 14027071633)) (node (lf 1441187618913386528) (lf 7305703361494888349704) (lf 1441187618913386528) (lf 1441187618913386528)) (node (lf 128108474425541) (lf 127556100358206) (lf 128108474425541) (lf 128108474425541)) (lf 3375461)) (node (node (lf 85837127663781805736230924) (lf 123158724870216) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 57729796874249) (lf 8781442889593360089100) (lf 57729796874249) (lf 57729796874249)) (lf 15235375275) (lf 837755296490422283)) (node (node (lf 15369281699) (lf 94565516804140) (lf 15369281699) (lf 15369281699)) (node (lf 123159329702032) (lf 8191147084731138834454) (lf 123159329702032) (lf 123159329702032)) (lf 206716307161204) (lf 117653516058635)))) (node (node (node (node (lf 1138821) (lf 1026937269984591883) (lf 1138821) (lf 1138821)) (node (lf 11611234467) (lf 1026922976333267002) (lf 11611234467) (lf 11611234467)) (node (lf 102762974726246480931749908) (lf 111060741341206) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (lf 210014103650366)) (node (node (lf 95118293082253) (lf 123152819290136) (lf 95118293082253) (lf 95118293082253)) (node (lf 12416508055) (lf 8486466160781729382484) (lf 12416508055) (lf 12416508055)) (node (lf 122610245099679) (lf 7453277332776530870314) (lf 122610245099679) (lf 122610245099679)) (lf 3309887)) (node (node (lf 14295408787) (lf 8486484144393913319452) (lf 14295408787) (lf 14295408787)) (node (lf 55531042021381) (lf 114358336749576) (lf 55531042021381) (lf 55531042021381)) (node (lf 131407277777095) (lf 127558247841886) (lf 131407277777095) (lf 131407277777095)) (lf 3449251)) (node (node (lf 6375596059) (lf 119861129461846) (lf 6375596059) (lf 6375596059)) (node (lf 14698504387) (lf 8560289126291302236172) (lf 14698504387) (lf 14698504387)) (lf 16040911055) (lf 13422878792))) (node (node (node (lf 1409392645) (lf 125351842578443) (lf 1409392645) (lf 1409392645)) (node (lf 97318390292621) (lf 981902372551442496) (lf 97318390292621) (lf 97318390292621)) (node (lf 1108007568553951430) (lf 909828290133966874) (lf 1108007568553951430) (lf 1108007568553951430)) (lf 3244301)) (node (node (lf 1433739) (lf 6862963500321660567580) (lf 1433739) (lf 1433739)) (node (lf 11584834534455804051482) (lf 1026940569324912730) (lf 11584834534455804051482) (lf 11584834534455804051482)) (node (lf 123710025113761) (lf 8191246178216592326704) (lf 123710025113761) (lf 123710025113761)) (lf 3424585)) (node (node (lf 13745439023113) (lf 125355869110316) (lf 13745439023113) (lf 13745439023113)) (node (lf 47834058006599) (lf 7010456379322219577356) (lf 47834058006599) (lf 47834058006599)) (lf 1908841) (lf 3441023)) (node (node (lf 35736342732825) (lf 15301738596) (lf 35736342732825) (lf 35736342732825)) (node (lf 6375989319) (lf 12349243412) (lf 6375989319) (lf 6375989319)) (lf 974947) (lf 1106032))) (node (node (node (lf 188423) (lf 14362001432) (lf 188423) (lf 188423)) (node (lf 7449468971) (lf 9150593976835685220424) (lf 7449468971) (lf 7449468971)) (node (lf 120410684874907) (lf 12349341728) (lf 120410684874907) (lf 120410684874907)) (lf 3293463)) (node (node (lf 5435957257) (lf 8043618171436002656284) (lf 5435957257) (lf 5435957257)) (node (lf 4362592303) (lf 76974940848136) (lf 4362592303) (lf 4362592303)) (node (lf 15369789603) (lf 13557497930) (lf 15369789603) (lf 15369789603)) (lf 3391835)) (node (node (lf 6862900449933387776138) (lf 14227767360) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 8486466157489772093574) (lf 828755799320117260) (lf 8486466157489772093574) (lf 8486466157489772093574)) (lf 1117020816129425608) (lf 9060319256)) (node (node (lf 3422904355) (lf 1026915279751872556) (lf 3422904355) (lf 3422904355)) (node (lf 62128917192781) (lf 6493947550754970746902) (lf 62128917192781) (lf 62128917192781)) (lf 974951) (lf 1026915282369413164))) (node (node (node (lf 109960827576454) (lf 136347495432216) (lf 109960827576454) (lf 109960827576454)) (node (lf 11216124826914795126800) (lf 1008926169741606988) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 15101305051) (lf 127554087092256) (lf 15101305051) (lf 15101305051)) (lf 3195173)) (node (node (lf 1812111379) (lf 981870486714155036) (lf 1812111379) (lf 1812111379)) (node (lf 5033746499) (lf 882806691161735176) (lf 5033746499) (lf 5033746499)) (node (lf 130307766132901) (lf 111063828348996) (lf 130307766132901) (lf 130307766132901)) (lf 3506533)) (node (node (lf 86322065875085) (lf 136352864600136) (lf 86322065875085) (lf 86322065875085)) (node (lf 110514274869385) (lf 7674701295563557027852) (lf 110514274869385) (lf 110514274869385)) (lf 129757540335786) (lf 85771235721244)) (node (node (lf 15369281669) (lf 8486457131592242069548) (lf 15369281669) (lf 15369281669)) (node (lf 6107619411) (lf 999900282413105174) (lf 6107619411) (lf 6107619411)) (lf 1153058410315186360) (lf 7516717067)))) (node (node (node (node (lf 1204359) (lf 1026938369496236043) (lf 1204359) (lf 1204359)) (node (lf 12550758563) (lf 102262098198586) (lf 12550758563) (lf 12550758563)) (node (lf 121510330671253) (lf 127553416003606) (lf 121510330671253) (lf 121510330671253)) (lf 3318163)) (node (node (lf 774704907278172292) (lf 102265050841116) (lf 774704907278172292) (lf 774704907278172292)) (node (lf 16577454247) (lf 981901274516242516) (lf 16577454247) (lf 16577454247)) (node (lf 1008928926708908190) (lf 1044936280029069354) (lf 1008928926708908190) (lf 1008928926708908190)) (lf 3440961)) (node (node (lf 14295408773) (lf 8486511165991677591580) (lf 14295408773) (lf 14295408773)) (node (lf 125908377182403) (lf 130851011411976) (lf 125908377182403) (lf 125908377182403)) (lf 128108608413863) (lf 3187075)) (node (node (lf 10805829787) (lf 14362214486) (lf 10805829787) (lf 10805829787)) (node (lf 44535388921869) (lf 8559964871516177481748) (lf 44535388921869) (lf 44535388921869)) (lf 62129856913457) (lf 1105996))) (node (node (node (lf 10000343173) (lf 85766202163224) (lf 10000343173) (lf 10000343173)) (node (lf 130304007577765) (lf 119854284357696) (lf 130304007577765) (lf 130304007577765)) (node (lf 1108007568553853078) (lf 7453376403172240179226) (lf 1108007568553853078) (lf 1108007568553853078)) (lf 3162383)) (node (node (lf 1695879) (lf 7822194192156302082076) (lf 1695879) (lf 1695879)) (node (lf 12752216218) (lf 1035953266137808996) (lf 12752216218) (lf 12752216218)) (node (lf 1153045214564942032) (lf 127555160834096) (lf 1153045214564942032) (lf 1153045214564942032)) (lf 3391821)) (node (node (lf 1261025489527668744) (lf 12482773050) (lf 1261025489527668744) (lf 1261025489527668744)) (node (lf 98531217785703672605851654) (lf 84671790792716) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (lf 66528037642343) (lf 9059893259)) (node (node (lf 53330676293657) (lf 16643981424) (lf 53330676293657) (lf 53330676293657)) (node (lf 14027448519) (lf 7674728321559367811092) (lf 14027448519) (lf 14027448519)) (lf 811059) (lf 16643981323))) (node (node (node (lf 1237127) (lf 15435874328) (lf 1237127) (lf 1237127)) (node (lf 11879702695) (lf 1035937872975020104) (lf 11879702695) (lf 11879702695)) (node (lf 990912328639266970) (lf 104464342564896) (lf 990912328639266970) (lf 990912328639266970)) (lf 3244315)) (node (node (lf 9731940489) (lf 85767007764508) (lf 9731940489) (lf 9731940489)) (node (lf 12819325087) (lf 82472499068936) (lf 12819325087) (lf 12819325087)) (node (lf 1859779) (lf 15570763880) (lf 1859779) (lf 1859779)) (lf 3539291)) (node (node (lf 8043618172539877081226) (lf 15301640256) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 57729259987013) (lf 8191120057635816423436) (lf 57729259987013) (lf 57729259987013)) (lf 136355080093896) (lf 117656804573208)) (node (node (lf 11476983971) (lf 8412616112101741101100) (lf 11476983971) (lf 11476983971)) (node (lf 101553901350691461298454544) (lf 7305631311597431685142) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (lf 16712130775) (lf 102259682131979))) (node (node (node (lf 352267) (lf 123151745384472) (lf 352267) (lf 352267)) (node (lf 97318457409680) (lf 1026943867054456908) (lf 97318457409680) (lf 97318457409680)) (node (lf 15101304989) (lf 96768029491236) (lf 15101304989) (lf 15101304989)) (lf 3244331)) (node (node (lf 14161191059) (lf 85769423781916) (lf 14161191059) (lf 14161191059)) (node (lf 15235326147) (lf 999900281473581064) (lf 15235326147) (lf 15235326147)) (node (lf 1062977070778040484) (lf 127556503011396) (lf 1062977070778040484) (lf 1062977070778040484)) (lf 3228009)) (node (node (lf 720662262378037388) (lf 15033172044) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 128106595131529) (lf 108861046964236) (lf 128106595131529) (lf 128106595131529)) (lf 7584194637) (lf 981870486713761803)) (node (node (lf 10847144907794593103878) (lf 963864885774172204) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 14295916739) (lf 7674701301061115166742) (lf 14295916739) (lf 14295916739)) (lf 893021) (lf 119852807847947)))) (node (node (node (node (lf 1335443) (lf 1008926172627337306) (lf 1335443) (lf 1335443)) (node (lf 26941055131661) (lf 954873077803057216) (lf 26941055131661) (lf 26941055131661)) (node (lf 990909030104334484) (lf 87971265249306) (lf 990909030104334484) (lf 990909030104334484)) (lf 3514795)) (node (node (lf 385035) (lf 116558702215196) (lf 385035) (lf 385035)) (node (lf 135252682408086) (lf 9150566962934502342742) (lf 135252682408086) (lf 135252682408086)) (node (lf 53332689952801) (lf 127554758180906) (lf 53332689952801) (lf 53332689952801)) (lf 3547567)) (node (node (lf 47830836387863) (lf 1116978477548830748) (lf 47830836387863) (lf 47830836387863)) (node (lf 125908377182341) (lf 6493929530858903093260) (lf 125908377182341) (lf 125908377182341)) (lf 131407143297191) (lf 3416479)) (node (node (lf 10671579287) (lf 126458467762266) (lf 10671579287) (lf 10671579287)) (node (lf 100344827939107644646129676) (lf 7010483405318030360596) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (lf 62129454063665) (lf 14362402902))) (node (node (node (lf 11074117765) (lf 85769423388696) (lf 11074117765) (lf 11074117765)) (node (lf 1062944631225090188) (lf 125351842578496) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 12765570287955625001034) (lf 122056126218266) (lf 12765570287955625001034) (lf 12765570287955625001034)) (lf 3293455)) (node (node (lf 7600842271574581133446) (lf 8412490002516081475612) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 4362575931) (lf 792710508083281932) (lf 4362575931) (lf 4362575931)) (node (lf 1153045214430625952) (lf 1044939579503476798) (lf 1153045214430625952) (lf 1153045214430625952)) (lf 3244369)) (node (node (lf 85232590831888008332066826) (lf 119859250413626) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 118210990497987) (lf 7305631306099873546252) (lf 118210990497987) (lf 118210990497987)) (lf 62129454227529) (lf 9060614155)) (node (node (lf 123705863938193) (lf 8043618180232095678508) (lf 123705863938193) (lf 123705863938193)) (node (lf 14966972619) (lf 108861583835156) (lf 14966972619) (lf 14966972619)) (lf 16510632146) (lf 94563100622859))) (node (node (node (lf 40133852274697) (lf 94563100622872) (lf 40133852274697) (lf 40133852274697)) (node (lf 12819226795) (lf 1008922871206674508) (lf 12819226795) (lf 12819226795)) (node (lf 6241869901) (lf 7453376406470775062560) (lf 6241869901) (lf 6241869901)) (lf 3375389)) (node (node (lf 10805715081) (lf 1008892084880932892) (lf 10805715081) (lf 10805715081)) (node (lf 1441187619047702576) (lf 8560009900915381501960) (lf 1441187619047702576) (lf 1441187619047702576)) (node (lf 107598678076773038304280612) (lf 107764890763326) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (lf 3440993)) (node (node (lf 15944730714125) (lf 13422395464) (lf 15944730714125) (lf 15944730714125)) (node (lf 57729259986953) (lf 7674638245168773726220) (lf 57729259986953) (lf 57729259986953)) (lf 15906660523) (lf 7516389387)) (node (node (lf 1351717) (lf 981879282807177260) (lf 1351717) (lf 1351717)) (node (lf 1008921229322158224) (lf 8781370837496880168982) (lf 1008921229322158224) (lf 1008921229322158224)) (lf 2023639) (lf 1026922976333217803))) (node (node (node (lf 1400971) (lf 1008923970718318616) (lf 1400971) (lf 1400971)) (node (lf 1507492) (lf 1035953265466703948) (lf 1507492) (lf 1507492)) (node (lf 6510338139) (lf 127554355527716) (lf 6510338139) (lf 6510338139)) (lf 3522861)) (node (node (lf 945840594210685075) (lf 8412670146501176623132) (lf 945840594210685075) (lf 945840594210685075)) (node (lf 14161633475) (lf 7305793433487435923464) (lf 14161633475) (lf 14161633475)) (node (lf 1892455) (lf 114362497499206) (lf 1892455) (lf 1892455)) (lf 3408241)) (node (node (lf 990879889489035404) (lf 16643981388) (lf 990879889489035404) (lf 990879889489035404)) (node (lf 8560226109437932765320) (lf 8781559983183671934988) (lf 8560226109437932765320) (lf 8560226109437932765320)) (lf 7315497005) (lf 11543085067)) (node (node (lf 15503581351) (lf 1008900882047959084) (lf 15503581351) (lf 15503581351)) (node (lf 14430134419) (lf 8781505945485701529622) (lf 14430134419) (lf 14430134419)) (lf 2105581) (lf 125351037075467))))))
set_option maxRecDepth 524288 in
private def p23311 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x170c26e44df8b86137a379c70f0de51abe38786ae8dd71c3c37546e38e3e1c7235bc71f0d6d19ee38f867a8cc31c7c330469f8e0e1bda322c7070c8918de38b86368d3b1a7c34e468d8d3e1a3233fc69f0cfd199e34f86668dc31b8c37046d58dc61b52365c6e30d951b1e37186c68d771b8c35d46658dc61992378c7050de91ae638286b88ddb1c1437646a38e561bc2348c6910d451b6e36d86fa8db31be436c400b8e32002a337c7190cdd17f639385fc8e471c942fe471d8e3a17f238dc71b0bf91c8639185fc8c2b1c842fe400b8c2a002a125c0510495369e078804f1b4d37ce0c18df29bef175c2f8439181020e4204bc07b012d025603d809484030164100421980fe086269dc07f1a750d2e02d834a80df0154037409380f6024a095c057025501ae02a806a9a4301f4690415180fa05420a7c07d029d055603e8154869b016c1a6434f80b60d3a1a4c05b0691355e17c8d569a93038c6a44df58cda06e26f9c07501de056c09e4df189ae009233ec7050cf934f60668d3c9bdf175c2f6435180b60d426f6c497093237ae1fd84569bd3160c11e4de781ce0f82347c6db0d1d27ce24089f28d671a443594de581da04b40904de380420ca26f0c0f50049377e0e881f09bbb0d6c6d8463d8a7235ca050c63d0141019e01a805500cd353601c8d4c9acf00e46b34ddb877202fa321c6430115367e12d82788cab195435341f983f20282125c24b1b3d376603f8255017d375e39686089b5f02ac13c4da9809a0d7419b463b8c7602826d2c6bd07a91a0e32180868c7718ec31380648c6f18dc05041f79b4207da339c6270d0518a609880cb048a013431486db0ce607d400480051b4918a602686290c9e36ba0fccda903f136d605380b904f1351607982808cf31b6c33c46a18e0e1a82356c6910d59190e6da80a087af02841eb8d450c6d018e014804d0196056c03186430209375634b82e69ba7189c3174205855608126e8c45b07de11f42204dcf8342373612c82d89b9701dc1024dc18b8237026e4c2bf059a0b7a6e3c72d0d0f1c7c34340df80aa00dc06f46c18d821a4431a46338cf21b6c3194dc584ae09e234bc70d0d2d17962f285fd0e161c7c38e4dad814e02cc6d645e78b820fb422e85e68c3f187c3634dc387ce128a6e0c5c90bc936fe39686cf8e3e1b3a386c70f0e1918fe31f80a09b7b040414046c38e3e1b0a6ddc5d10902183233ac5331a71190e32187190c4918e61e38496840f081c05086390ce919c638386709b7319b4313c7070c4d34f60288d3c80cf035c0334dab809e02846d581228d0b1cac3424d3d80520182316c7190c591a06340826e8e5318342fe8d3d0e5136de69286e69b5336a43384db58c6e1c5c3154641806a00dc0be46198d5a028430c86409b6718ec0504db181420cdc31d86a98e0e1aa219dc2ef084a0cea6d7c061000604826a4c0391a9136b601b80668c9b1934050464b8e0e192a6d5c64b1b531c1c31d464d8c7a193409046478e2e191a6cec04f0056032c09880610142367431146598df219626d3c18b0241195638c86548d4b1c5c35246398e3218e2334c6690375054e03e81529b4b048403086470e2e188a335c66b1b471c6432146178c2e19ca13ac0db04e9368633980a10c2e18fa0abc07d02ad367e0e681f482af03e40ab468181421a046cec7170c6d01b602a806c9b37016413181d104011c0e2d1861d8c3a1c0a6ccc5c90c16349c2f14069807601a206fc0df00cd365e03e81569b2b0f0c24d4d9381760b626c8c1d90b7d363e2a585ec8bcf102c36385e70c3f187c3894d8d88ce06c425146218e1218843948d7f8b92183230dc70d0c361a5c16f44a58bfa12946bf871c9b17176415285f09b1335640124d8783a600fc0f84d8387e6360a6c2c3f308f2360e08a841a9b031b0c6bfc71f0db935f62e085e68d8b1c3c36246cd8d9a1cac32f46538c3e194a6bdc04303e135e636a86e30d1535de39586cc8d931cac3644d758c2217b26b9c6090b421ca439586fc9ae312841f3c70d0e1e1b7a1eec3dd01560f9a6b7c4f50c0610626b6c5c507d610226b5c01100420c8a6b4c1d30575359e02a80e100cd10de17c8436950f359c6b485310a7a2a1a6b4ca890a662a126b3ca83150214dc53f4d65961e0d6c58445f58c2217d2355c6ab0c9b1be43264d638696358628585130b7d357e05880b7004935762e184e51ab717f4375870f0e4135660ea85be9aaf016c1de83489aab175c1ba4d5381ee10126a8c5d50be5353e23f84a49a9b037c6a5c05500cd07260798118838b072405381c49a9301541bc806a9a8f039413c4d458e2e1af225ac25b0b2510de04083bd072110c621b85bb0861125625a84b30c09124604082f31a890dd624a80bb092101a602a80e306ea01a26a2c3b50721350e2fe82df0e3a1c7c34a4d4183de079c0124d3f8bfa1b3469ec72b0e3534ee0eb82189a7317042f284df1a6f1c2c374c71f0dd134d61128d338bfa19f438287229a6304441404d2f81ee03f40bc4d2d87b20f6c05f4d2b8b821724294852d0a5e161c2f28d298c16349e3848d258e561ca2691c5c10b9a179a690c0fd02a1347e16382c913a5239647282c5118534761fb83f90049346e2bc826b0b4d0ab615f82ac9a330fbc21f4d1784d615e411245e38b82178a68ac3cd07a229f21b4c33306d1) (q (ReplayFast.packedGroup 6 0x1b3636681649ea3172c2f14f4f87e63d362ef85be9b530e046d483849e9700dc0364f4983363b4275bc4631d6d3d1e0bd8179007a0252602c4c918091aee35d86ee9e8b177c2174f43821e0a127a0c45b08fe10fa79fc315063a00926f1c0111bc53856040807f1c293cf613485a29e771bac3804f39992e2db410f8ca6980b152427a4b27879a1682591c08100fa11cc22a439987322c9c1c98b2287330e5c1cc8c049e6f3b542514f359a4a182a799c5b5050e04042074f318d8e1022797c4691e2d3cb605880af010201fc2ff8b98900315fc4004f2b8b2615c2794c5870c153c9e3718f258e163702791c08100fe383a3e7c08100fe15ec70787ce9e4301ec03f8f038b0a3c0a78fc07b00fe37a278ec60304793c6e03d807d08f204540be4f1988ea3a0236dc6db0c7d3c5e72886149e2b02c4056808100fa37ac24c84549e271854788c70d1ce12006040807f0afa2002787c3ed08153c36040807d08e20fd422b4f0b8e4218742d047038e061c82784c7210dda1372783c23d1e0b02bc05182789e0707ac11f4b9f816202bc040807f1733385c2b645a58e4218742d248019c1e200259ec53d0f652c665cc8b19173e057c59e4b999732306a780c5770e453bfe23f84409bd7020403e8dea9dfb187c2054b3582c2056c59a4e739ce61852751cea3081117962e085e497332e640b08b2e9633056c0ae8b189df7057c5a141d784ba075c1004ef984ae3bca77bc98712e20c244b04ef587861c1a0edc1db0b7d3bce0e882009c470bc471143ab80f20eac31b4ef184a206546d94eef8b9e182a776ccc306c63342775c3b707c13ba60e982189dcf00847658d1d0231295e2a0853d14ad3b962ba8ec09dc714dc29d853314a534de29e84e51a6e178a770c33f00493b5e02b8ed69cef0fec73b4d8388ee360a76fc0471c253b76162826b1a853b6e2d18ed98c3a1c426dfcdbf08813b5e02d84309b970e5c0444633843e18ca603c363180d18ce04386331b9503c60c580f10279374e6e980869dab1b843914ed3895e0f7a768c07f04be02fa767c47302f9002e0058624839b087c0e68dca9d9b011c0124ecb89a63b262ee85be9d8f0ec428083369d8b02f40558201002601aa752c3c3069d09ee1de8ea484e709ec05482729d87349430448cb91960b1c5054ec18986137a75fc3eb08153af62c4860a9d77141c35186e69d6f0fac75b4eb98dc21cca75bcdbb08161b143974eb588ea1062759c5c90bcd3ac61fd84529d5f03d40a74e938af63a4a756c4191d5716f427a4ea987ea1062747c2bf1d1d3a9e06e83e29d4b0be41a5432b81ce071a190c321002a0caa751c6c70e453a8630886049d3f11fc74ec45b09453a6e23883f508353a660a582ba9d2f1b0c37484dd0b6a102274ac4691d270c341cf44478906111a748c3f5083d3a3e16682b09d1b07ac1424e8b8bbe10e2744c5df053d3a1e18c8e8587e61072741c31908413a061f9841a9cff084415d4e7d899615a273dc2cb056d39e62398e778296114a6b7c3191add110e23f84429ceb1c4c6be4e738d8a102a738c5c91af939be12f82d88dbf1b7436f86c30e1a102c2d88d7c9cdb06dc254439d879e15dc1ce4e6b860a1372734c4cf099a009272cc4671cb1399e1fa84509c9f11747274e658d2e0b820dec1bf037a02fa731c1150509398613582269cbf08442b54e5d8daa111272dc2110569396603a8073058e395e0d981649cab3744729c6d11ca31c346be4e4f87da11126edc19d01ce376a323c04f084a0cec35581228c5700bc02780c51c9a1bec323862a9c9b05840434e4b848e0b741694e4989a215a2723c24705ba18fc34782d29c8b11dc0bf4e43995a0d646544b7f96fe140c5ba4e41806a024a71fc19f01f2053a25ec4bd0c0212e271ec3fb08de1224228408b819200c41cd808a9c1f16047074e3b8332071a6f8c4d91be138e61d18cf89c6f10ec24d4e3580f605f2719c4790c0938c603381769c5f0bf417d85be9c5b12540e24e2b8e4a0c8a714c3b70695389e1f984189c4b03a413c4e2386da0d2a710c0db04f119a632386689c3f132c27a4e1d88b6185270dc2ab031a04f270cc2bb05b1385e2c98e1589a215ba709c725064d384623485fc9c1f132c2b74e0d89a214a26dccdb90375382e1cd80889c130edc1a44e078152029c16c4e0585e20c8a701c023064938066ac81f09b4b18dc6d24dff84ce164a6fec2f106a137ee1e282f1069537e601c8d4a9bcb0bac19b4da9876e0d426cec5830475358e2ba86e29a3f13c41934d17810e18bc322810491cb037404a472b81ce070a393c5fd0d3a0b82392c2f705ea16fa38fc0371a951c7639186e109411c6607383de8cef1c3c095424b8cee19c412547178262369a387c5df0539190e039864283ef01440fb41f980a207e2383c05b1ac51c160c28d9c840b01dc102433b87560cea031c0ef00c51bee0c28de48c53061431446f9874636a2032c04d00c90186026806089c3170c27044e38b86138a09ec075027907d602881f4811701cc045413f80ea04fa0a0c07502810ce60298338866f014c19b408780e6021a19ac0530669048e02781228243013c090438980f20e22044c07301110236039808c881b171420644118b8a1042207c5c5081d102e2e2840a8813171420446f79a3e239237ac2c51a2d13962e184e489bb) (ReplayFast.packedGroup 6 0x42200cc35300aa00a40528b0f06aa2c0c7bf8505002e040405b80b30326006472544ab80b2015457180b5048a04266a38ae8814b00340148353016e029408483e489230b9c25486e10d35042602a84af1dae0424589400d80aa00a400b8101016602940968add001a2c0c1aa8b0f038e12cc25784211dae2c4c2128809060e1fca006c055002e04b456e80b3014a00340e343af8b760a8a00ccf891d363a0424d400d86a614140148055002e04b456e8f8d0956006400684ed0052015458783a300b22b8c00b80ed0c0a3d842588ae91dae2c4c12280d50326109439d8daa821310943ab4029875e016c2958cad06a61ac41d78017095a00a47b2812f01da04247c28d3d0c4a368c1d5c0a500320034049832302b2185a084cf6502020d4c02d81091ed2078409780cd016e029402d80590096321c67c82451a7a188c76983ab1a05078600c800d09223a6c19141099eca03b4097802906a6016c7c28d3d0c4a368c337810918f62ddc0e58019001a088c0f084db06490eae0c983aa82132cfc20381088d6312b400b8f8f0d621c1609787448d9709ac16282e68d63016c02b8c0118111a0e341836306ca3402341cce906ce33b2295c0b51a8d0ebe00b84ad075e04045eb8744875f016c02b8f8f0a560ebc0c28c0a875f016c67f84ad002e04cc0658029100a0eba30bc407020d109e2e684270d9639d2295c0170a56058402d8b768a570564052800d0125141600c800d08ea0c8a25cc05b00b2176c294441786b62c021d7cdb900c1070e2c4850482eb187c6e04017875e0d4c00c8017001a05d423b8475064604640e141758d6205d20e1c05b00aa2b445df8359177105d61d7841700b6322c25c8175038633fc631849f0f41070e25c817508f63b5c02b873906ba2e546084175816602940ba81c28973005c006847708ea04621d7c41708f63b5c02c805700aa3d847c78813191612e425683af15d22c3c56b8ae301aa0914212873b04fa3d6c570861703eb072c0fa44b9902614ac02d8f8508f6015c67f8cad1816033c1d28245032609f463d802b09723dfc631849f0e7a1c1225cc0b3014a016c02584b9038205640b98b7700e6088c341452b902611ec76b805900ae0ebc1ae8c89182232cc13e8193084a033463e873b039614aa645c05b1ede2efc1ae8bc4972b10943cf481380b63e44664835d19a112ae25384aa8e8333ac1b28d048e7f0d641af8cf68e7311ec76b805700aa2b745878ad7093e109440944ad80b63de2255c05b00aa359458a44a786ba0d7c685441786a62e5425387390e820d741ac84ad082e33d42558cf0895b1ce43a084a7095a3e3c1af835906ba0d4c00c800d1a161cfc6784741972a129c39c84ad1f1e016c7b483530032003467f836319d6105c39f44ad8e8212b402d8f61195912b605a835d191612b47b08cb299173d9c684474186a602dc05280590e820d746458f6307c234227b1c057096212b47b18c669917322c2568c888e831d047c24f6580b6015c60547418e82016c68184b118c51d0602d80570c52302a39cc4a7172a016c02a8f8f16123e4402d80551aca3d941a98019001a2c3c58a835507462c0c20b827d15c21ce439fc60509db13b4192473980b2015457181cb00ae2b5c025861109623d8456e8ae9030a034c122873903ea19c46d987410e7e16646cc4739848a061402582dd03ea1ce46d04f938c42370220bc019001a105c1914f9180aa2bd27c7c3531f1b02dc05283e09f17052c15b4f0f88ba3c3a7c4c019001a0c8a761c5e31d861c227c3c5df05453e1602d8059190d3da667f83671a09129e25387a0972b016c5df84a70f423dbc1ae8bc7178a015c2578b951ed22e8a7b7c05515a11ac61a986b0894f12742534b0186ae2c02253c4a706a602dc05283e51edd3e0e26484f69f0316f42dc84349edf201402a8b0e9a3f15642ab84c909f514ae122804b0c7e185c0fa44a78a5614bc40283531a3e370438986e1094e02dc05a80a507ca3dbc13c8cb29edf016464480571ec718a46084d1f9ec61ed260ec5db1edd14ae4028353016e029402d852b07ca33fa295c35f100a0d4c05b80a507ca342a293c52b0b72149a59fc019001a347a598cb31183a057c59f4b3182c2056c5984f7f816602940e34f7d82622e525ebc05b00ae2f5c0978ba09ef71724304444d889a125a7bcc055161120161e883cb10093dde1668d7e9eeb11c43024f738d861b7423184a298030d8c6004f6b8b0a1812725c05b00aa2c4c1ae8d028ce717641528e4a84df19cc1374f639ec63daa7b8c2cb05453dbe02d80571edb0fcc21a4f6b80ae30547b280b3014a071c6368f6982621d127b3ce2519693d9602a8b129ec702dc059805b00ae126424b85d707f610d2628c13118a11cd616f869d0e693d8605a80a504f13d7e23986049ebb07ac13f4e4b80b2015c15046db899214a2358c0b7014a0f92350c5650ace148a33cc1871c9507de12281f68cb716f40ee4633806a1b6a225c3a107260e2418886a10d61090e1e2834a840b02ec05581c6827b163c043c4d10a4500261798390800b112c6cb40038556087c002813d0006002412140058cb6196433c8631040a00140434141887a0502121c2430c653d6e02781930c7d3d661fe8301860216fa36dc0d700d5163636d858c9eaf06dc7aace651b813d4e38586e909b9))) (q (ReplayFast.packedGroup 6 0x1a6272ac5cd1ca90f7e05d83de9fdf0b2c7f782249fef0ff46a041c781ce071c7fac0bb07c53fce135894e9fe30b2c7f7c2030569169613582c50b493fb613589529fd7175c15285f29ca30ff42df46d188fe118c2e48e510da21cbc7c48efe8e0709ac3814fe9854a0a027f3cd7708813f960888fe383de0a127f0cfcd1fbf01040be4fdd860e059a7edc28905693f6613585a29faf0c7427c4fd5925a09ac4aa4dd78dc6375a75dcfb31db23aea7e9c4c91e813f461a283829f9f132427c4f41868a3d02537c1b705cd297e5378a5e9ae335c46be4fcd82f205f406c80949f97004c011832294bf297c232845b14b9297e52f845f15253f262648ec89dff0fb477f4fc78af217920bac17508193f161df84989e2f170478b4fc3822a3f0623c8420857301f403f82b89f7f127c6594e3598ae338c24f8ce48cd701f471a41bb838e05ea083c1070cd606ea7decd5f015a125a7ddc4cf0b7d3ee62408a2e8e6b1cd43054fb789063dea7dacedb1b813ece2c485370b413ec60fe8faf8a5214941e283489f5b12046c64fab8bba13542df4aa1890611fc5504fa78b7a16ec7d34fa988b6228a46fc8dd08b6237a7d3c1fd0a593e966e18d7c9f470c1420f4fa188e20fd420c8e9b05e63e7e02283249e2717047894f9d8bb616fa7cdc2d505693e667cc88f908ca24627ccc46d08ce29f27cacf9508ca119c4794f9788da22927caca7708da24527c8c47107ea3e3e0238043083d3e3623f86d10e5e110c7c4cd7f027239ea7c2ca9508be298a30dc61b0bc53dfe2be86e29e633cc43774f79835612f27b9c3ed02cd3dbe1868e9694df1174234846314dd3d662ef8f589ed311a439046a38d461c2233ac4c30b9619d27b3c5dd05413d961fd8f449d47113c2df41678b8a3a8a041c08302cd3d4e2ed8345085d1aee1cf86bb09c5288e2e58f52812f00fc04b430185fe0c0247ec3e9081523c64788a2311d6119447e4a2388ce11b452f48f188d2118c23588f091b3288c23688d89caf06cc39342e38cce1a740d982c705760ad409c82cb1cae0b8c041826904793d8e74b8f249eb7100c0a684529ea714cc2f14f518af607da604c4811ee630227a0c5db0a453bee1bd803b0705356e16b82b497270ad40d08150970f356c26f4b67970e2d9c2cf8b92911706cc0d7888a9de3176c2964eef8ba2120c39447a18f4223821f3c4a307ce178a6f0c0810832106c1798de09dcb347c27e4ee38b9a3c5a76ac25f1da7068416c4dd59baa35f2761c0e702f5394e1e485a09a7f34fc7274e0b8b92394c7054ced8a6e3934676872e9d7714dc7a84eaf8b7a16e42174e8b8b1214dc6cc4e7d833e03e40a84e778a7a168a73ac4c30a6215d47844e4d8b9e16243044e4b8bae10ba720c5d50a452a2e23f8481151538ee2eb8f589c170fb47a04dd3804a1cf61ff85be894f129c39e4db99a4a36ea6d1c3ff024e3a2a6cac47f1f25359606a8da49a9f3bb457a4d3d8206179a69dc0b9038d18863108d7c9a4f34946744cf98a961492676c70d1b8133a62c48eee816706cc0594c8b8aea17f2434c70b0bc51e860d88868895b371c30544a997462f1424f8bc68007091c00140cb819612b2225c531095107de29981f68387173c0e142ed85da112a3a0c0511de1191e0c986468e7f0f243d044ab8b0612aa072c0e51c75105e1af8416831f1cfc3a04141831e050252bc53314ad321e0648e0a98fb00bc726444787de111a221c45b08850cee029833a80c704cc0314c7b88b6353a226c1a3089906660cc812a983b14c47724c0988c63afa600c4731ced1bee02786fa97af160473e4005834600125cac6111bed1f3e2bf87ce84bb097469d4b7788b611943fb4b3f878e2c3613080be96030f3c250461f8c3e348a113cd33044d2b861fa8eb4959f00440108324957315d426e4a598996160427b433985d60ce2465c8cb057e0b0c46c4a51857e0b0c46d481388ba11ac23488ee8033006477d8c1e901311d420d47398a7e1ce2402c5df0bba0d323f9c53f0a72150c55c47a186ba1a0a3abc5dd0992148a3a9c96f0a6e25aa253c4a71ac91d3e07082788e7b2c54253c4a71ed11cee4b487398a8626c239bc30d0616257a38bc5310a7e14f452c470594aa3b8c5284061804e0182358c42b1b29001607e80048cdf035c720466983a607c2312c3f508a5185e0d18eae8a57135401245058b923b0a276c50f048501860618dd300c112ce07e844f1b2d12b60c581310cd21c5a226c3bf089912ae108823a8953130c77285891d750f5e12383ab81aa167c1eb433585d60e8c1cd80310116190c317811f0d520cd2198c06f00da02ac00a8348865f15ec26e41f78b96130c7a985e2805315ec69c400d801a00a41a981f700ae0d747c68c1083ef015c02a8ad683c313c414241cb88ba0fb420441618c12349c6be415b839607da084c61b1b8102ce76a84a8814b1b0c2044017880a16fa006c00d0e0a005a00cc16102b62cda006c017005204041a98055001a00641d18331065e0ea4587875d0eae2c3460e81e10ea62c0c183874e8033003402a801700322b7439b818500aa03b41a9804b014a19340698f8d161d029602c805515c609147b08ae880330034014801706a601540528b0f06aa0e8c58184ab01660064076805500960484326864900e600046d183ab159d02ce02a80b501aa) (q (ReplayFast.packedGroup 6 0xa7415081a520aa3d3c09550f39d2e21a2878c20d0575380e0098e02a1df0b1416f50ed8b0a07ac7c150eb8b0a13da654c363195143a6080828498ef2a4c0124ad5834631da026c04d15a92b6e06680d101aa2b6a56ac04f00a62b52873c47f1ef5041e0768185020d42d6237847702a1422623c90b4806b00d484450e5807e2392871cf1908ea438602284189d473a8c15d50df88f2107a6b9c5310b12173c6b950dd8b760a72061c0c300c9436e1db834ea1b30c241974e0d896e039c25d4ba18b8a11ac3714b1b97422c6a5d1ce0d0b252e7658e8b9d02ba2e8a5d0cba102ba2e6a86bd0d5136226dc29889b49db33b642d350d5a1aa26bc29b89aca1ab14cc29e89b2a1a72bd40988beca1a32f940988ae8a19f007419241db83b60862866cad11e3211d40d3841b07f204aa5e8c18717a1432e17783a9066d275e2bc857513ad432605380bb07c12cae01080110b020c92348c07700ea2caa31ac6910c69245e2c19044907b245c41e81b711c5431e30884bea18b00e4861c0a91a9537160708dc4a0db03e483650c1877a0be41a8425b84b636bc25a50a78b02429a85fc5ff047509be066826f00c93a7623e8e9c87ab0e841ea4def8c2237ba79bc4671e6d17ce2eb85f2a17b040c2084efd87d63bf285dc5c30bca16bc5c350b9822a3a6a85bc3cd0612168479d832ea16b347420c41f3859607cc14e50b3871e1142858cce91b6e3072857c1eb102d42b616186e29e4f170423682c71e4d182636e872d0942165430450a1a14239c2855c057056e03e401250a9832e053a614c16f02a118ee026863a8f0301fc03d82390f012f3e6148bcf084a30b2853c4cb0ad51896238862498a3134472f4bef88ca1b8a1f8c0ed07e210a257bcbef18a22bda852c3870ad12c062328b00827704ec6e84cf386b233ca7d2c4631f493b6676c85e295bf04bc0968ade8017002c03250a388d235b2850c70b0d8635b272fc5831cbd427e18c8ea8a13b0c6460250338a3e4122225c5cf089531f62399032818b031463e507988de41e281ec4732079420e2c290829d5311c47544ee780463b9a19ac04f06691936027864c9c8f061c7234f7f8b863dfa84dc5c30dc5426622f8614a12f01146b58118a12b00dc0355093808a0c8a848c1df09c9399673285e2a07714dc81d47358366119c25141bb80fa01ec0dd4357859a1cd20c7c18f16060d5c58a508f824e0a82846c28d0b7d422e2dd80fea113035c04a5087899a0c5c27a40c7818e000a7b9c45d1ee52a962e48aa48a3b14742df50858bba14a2841c4cf03ca13da840c0a91a752aae0cb8d9695172a845458aaaa0ff00940a382b69ca3177c72842e58d2e0b9283ec47f1f1141ee14985bea0f31224758507784060ac609c82b0a0eb0c5c1fb841e8e7b176c39e4c9580fa01fc15d4c91992a329410f8b6a8377028c05681ba97b302045ec4c7783520ada639c147021605f25a2cb4519222d841108c76968b2d1410e822316a92d165a2821f18e50abe16682ae84e3028c0578270a07b052481e507387f63d3212ac25504b615aa01dc03b00d941c613e8cd687bf029c1ef506f85963662836c19f025541ae14682b6a0d3011c27a4fbf9f7e312a643c031190d3df6568887c97b30bcc0124ad197b22e8c7be8ad097b341a456b813317b141a6096812f15b9419e17f8390a0cb0a8414e81a50255367e2658d9e9fef3d345498ff6a0c7161c6cc5025814e4092552c5d1154941861318200a0bf1704793505d857e0b3417046778cee0a6a1abc3571611416e0a28452a0b32fb457a8ca5190218a462750579a82042c14050558542414e07d85be95e30d6c1b38af0a0a313dc26684cf050a413e0858024a09b01044724d9f9b3e15aa825cd1319ce181c687504984ca0802694c5c91a5105862e481609517120454f487f951621fa6e3c2cd057e18346e382b09527177c39e4a8d88f23474012810d083512b616682bf095a0ac21b4c3cd06d10ab616682ac90ff2a342418a9290fb21f4441848310fd411e0228e2aa08b11dc750504381ee16fa3a9c75312d9367e2c181eb1b3d41061668ce8a07f023c0bd503d8806114a81dc5770bc9367e11f823b011e367a81cc4691a853cbe2e08f2ea06f084474c84cb0b0608442b5856f07820e4417981eb09f540d63088d8a9df70e0c77d8d4aa067052c22b4aa58b9e2a92818c2f106992af629a8abca05f117c8064f718ba23dc2816c5410a7a25b2815c3eb131d40a62ee8524a0470c348115027891230027f3cfe70e35363e2ea86111b1d36fe2e8848307de36fc30450258156126a811c30b14892a461f683ef1521408623c841aa03f176c2df852b89a614aa80ecfab00493dc63648d2507de120c214860d02363dc280dc6390a45406622e83ed202f120c7c4501587da3e2638587090d9e34947c484408c4317243104f119b763c443975013808e3802808c67b0d293cd61fe8eca8d831b041e9461b8a7a09ac30d4efd9dfa370237ecf350df91b66152900a890f028436c8486a01f0a942a58d50a01b17441f784831b7e1832375c6eb1839402e08a8280a013077c13f5007858a29ba4f9c47f13e521f623f848110f93ee623f8fb8a00b3fe416f5003867a0c0a800c2c51a853ffe09c8dd097872f0c607812d18c93ff605584989a5334a46be4ffb8d8e1c4c7384ff98c3a) (ReplayFast.packedGroup 6 0x25f25fbc2dd16de18ac5fb487990f215d443d486d911e21b40d9883e9edf0b3431046178c2e42a425e414f829e115a77fc5791fb13b9e2bd8f6e881711742054b05836e12420e6c24503990d6e1ad8b049ae715d46b940c7831a031a6c3c2311b0d030e01c8dde804f009c0614ea7876a3a9a733c4711ccd03660b980d8832f05a40cb4e1f8b02387a348c0730d21067e1f990e282af067c0ab4ee3803a3b9a723c5cb207537d62e28ee2866b0d5419a4dc38b8217f22d2c5790b491aee2bd86ba9b13034472342af857e0aba1cec4650739293622e8efe949329242408a4c961b15a42b783c5161935260218d8899ff0104179832499d744b467f8cea8d93044c086852a8d2f2bd46a48cd08c8b119418690f28923417434b8e70885306cc24843f19b86348a082c5870ead00ce1f585cd08c635f47d2870b0e121c4c36186c90dc23afc6b6842907e212840198185025a041406986451be937f61c28dfd070545e62c38504a2bf15dc8af517783fa0772739c5c51ce53b6e76d85e2a2eb06bc82e4f6f88d23dba10fc5c5043d45ce16386148c3f11ac081861f1d7d45c60d78d230d2e41728a6c469214133fe8a68cfe9f230fd47c88e00a2df38341f084b696bb176c21a448f891e2d72699c2c9010a11b4699822aa28b11cc0a58fcca20715fc88142618ade15a413085929e77162479d420780ee081a7cec0ab015214742c94d9189923e72693c21703b9098e14f82a104c63642373c2a504fd18d669386e6862316041fb83f91a82451420a8284811316048a2403180620c4431a80889def13042d78f290ad53b861668dba918f416c7a281271dc122be46388b1057e22ba463c2c50582231a0aac2c9058e27320a7c14f02aa068c2284c038732300a39bc7371dee25e28b6ce2f069145ae009801f02313bde77b8737060e25a28b4c0451c251cde39b8ef6a2cf05ec01e8178a03b010c01f817c9d8f3b2c80e4ca39cd207ac6b74ca181ea05420cbc0f5032e054206cc0d9007a024a55ec403080235023f9c1c5189d1c1638287f3157a150429d8ab6957b1fcc55d84db0fe62af2572cae519460d8c65046199d8e0ec430c5165803e00440f8406d807201b28b1c2c31e2d45862c18211047d457e1e785a0a2bb0c341974fd7899215247eb515b83d245660888284a2af09fc74481e9024e0092802c1af1ea93f762d8846b1ce532fe0fe8a931d990aae65f8c97055630ca2d1d0050b452d9616382bf119d2d662bb8fdc843f11ac10f4b4784d643ba10fc1031ce5087610f8b65168e08745ac515594e615ec55751538b1236fa8a8d0490ad5453e05c8200a29b44b41b18b089e7715d429884c30b423cec26e514b80b24492869d0d3189d45260858e8c9adf161427d45b98b7216ec6b750178b0e429a7e2c3ef202d3cf62dd8c93822a437c63ac285060a4242614c58321fe08ec2c38f3c88130fac18684690811295e73c8c7d0e2f2b547e246b3858a3dfa32ec01102163f32318c583042215ba21ec1171f220a121c4c1e9022e0a12111c5b90539088614d829d057a177c836413f81ea30a2003c3a501920e5c21e813f0cba196435986310712001c044421f843e324c1108c78843f088c10f8c748e0b1c1452b871714b5451e2c983c10add44960e88ecc9d8b0bc41a44d919b220802035c06b1d8a44926f2c3a306aa37928a2c4cb09f5450e2c18240a28303f489e513f89a216fa89ec51b0a4216fa28ec5190a3944ee201849aa0f70ef42b84fa79f4e3eaa07dc0fb20f518ee071806e819f033c31d513980b216fc39280fb1a3a101289bc2ef066d35962cc8d64a26b0dcc28b8ec5069544ce03b824d1b653b363928ecca26302a4055859280cb033c032512f89a23b22896d12d16060d74678512d86aa0d64587512b84fe0a04894c0430231449e166893ca0b7177c2194b5d88e6416a5a6cb4d049a2d72763c2eb1d8d0d461e290330a3e008c1a85125802a0d2a887c077221d448e023832887ab0e4c1ea4491858e119c24840b3858e02ca890c57f0dc5447e88f9121036e06c444c512192aa06bc452511f90a6211c0d98832a23b0804151509581c64252114c57f0451446e6e4893891670b1416388b29b4f18bc3258da6960b0d741aa8b0481c30384037511988d611b4531511787e63e721b5c36b09e93cbe2e68f2e9d9f01ec03e8ece967b3c8c59e4f2b8e4619940b1440b87da040c2054b9d80322e72755cf230f4d3a0e18c8eab1d69207e18c8e268ffb11d474147f9903e1ff422d87f8903f117c232881e967b1e9c59e8f2aa22b160c30251138c0206ea888c2a51aa1443e126864c9e5b11bc3024edd8af23b72341c52f06be1a0a795cf2b0f710cee2ec80af014601ec03f82a504f20cec2f74f2b8bb214bc1528f2d0bdd2cc605780ad1e552c6e5988b1a8167119c0594f2b992a0b626eec0b1015e020403f8f2a8cab014c0648ddc867717fc11e400382ba000a0a0c33b0caa050212cc22f04b20aec0d080be91bf237c233846114654436012814d056d442e26580210422397c70782bb078205341c85109842212ac883c23f01b6024a85bc53f216d441613f8281008643ea881c2c908ce1b8a73bc5751ced37fe1e08dfe9a6f15d469b42a985521102880c5dd054543fe2c190fd89a215aa87dc211042e07c287cc045050943de8218024a1eb)))) (q (q (ReplayFast.packedGroup 6 0x30440dc862f0d520cdc60540198072352c0548ef30bba028c0e884d1006d001e01c8d4b01523bcc2ee80a303a2146c1a080370501000e01c805506ee021c59e8d4b01523bcc2ee91250006001c079827d17d9001e1408377010e2cf401c8d4b01523bcc64e80c30006177402a836f1ace449405580a700ce35341448cbf003204840038141227614720a0c7571bc504861bb8087167a00e46a580a91de632742ee805506de359c0338bd90d420eaa003c28917f20a2407581210a3a03f40c18b9d17a62ca460780071829006602a803906de0ddc0438b3d1a9602a47798c9d01560a2465f80c3000607446b380a700ce353403483531a3a3a6c404851d0012124c00c812182422f7c3038bda824304845f5860717cd04862cf82dd12b500660dc8bfb17fe2f545f08bf317ea38d40c4824905dd000e01c8d4b01523bcc26883770072352c0548ef306de021c02a8b3d0bba00640618003224a03ac6a685230b7e2a4c5ec80fd0806048401c8d4b204a019c27f8d6706de2e740a08cad1962191c65a414186ee354403381770b0e01a425e81411a5224620a0c59f00ce05dc483891108fa3352090c377010e00e46a580a900aa2cf477985dd224a000c00c8a930b7e03f420180690072352c1448d4d00ce2c640bb9025097a38d445240198072352c0548ef30bba2cf402a912509a2410a001c11b0072352c0548ef30bba0b2c14f827d00aa00e41bb836f010e2cf46a580a91de6177400186a1224a03ac08d8cbf032213fc0338d671a9a01a41a980c3024244bc07e840302ee409425e801916360504126883f10fa167c657424d825a318a0a0cb1d17362eec0038bc0803306440a082a704ba086c00c8b1d00e60af200cc019049a2dec3238b88849b18ac60f8c65000e31b20a0c1770236013c1268073057a00640a0859f1b12241c2128c6c857b064402784a907ae2ea2126cb1d16861bec3278b610d1e19e20afc02f0c8504861bb80c300060dbc89a83a11c71000e01c8d4b01523bcc2ee8377010e2cf402a82cb224a064408d80c100ce359c6a6836f0756146428e904301fa030c5ec812107460e8461b8b75195632640018c5e824300e46a582cb01523bcc2ee8377010e2cf402a912506de359c033811b07561464821919903d6147407e82bd08062f6426d8691018603ac65f8191009e13fc0608d4d06a60484126815f048e36cc3548bc32196326a126c1770322046c02780c1049a44cc6d580a10d3e1964280859f07ae36942a28d2308ca17045e18b9d0e160e5445786e28a0340945e78b9d1c35057e623812d174d048602a803906ee0dbc0438b3d1ace019c6a580a91de6046c16583ab03220484324862d01821aac2ee851d224a03dc07e80c30d2219341238b4d1842323c0af8ba6875717743ab8523053e44946ef85bd04fa3c7420d8de285df014c03c83ab05de01e45f58b1f0a0219520a0cbe5185632b465881411969192e47588f911da204c6fa41b987460e9c1d08cfc8187030c03480391a9a359c6a5806701822fdc64e8c111826060c63386fb025a2cd4325866d0372338c16e8cb2997f17747c08cbe982701a41448cd097ef01a45e240c380d2030c5e2476f80721dba061c0c300d235346334be3936e24d4135895c81872f8c06181d100aa021c59e8f3f01fa13ac01c8d4b01523b247794be3993a021c59e80690072015410d8d6717c6352c03380a91de617745b3851919c12d9e10d8bf70b2e2d9c3158c1297c701a40338be30c562d7a670c5bf01fa44925fbc21b00ce0a041448bf712b532761478280810f021c8388281051e305a0afc02f02be372a5ecc03900aa07448c68bd88edf430c10046ab8322443a043c0871a9a31ba043d07106de0d4c89b86ab03ae021c5e486fb0ca21ab468284ff0aca1dba355d0c51de60d4c1b79137010e177427f90710072074402a8d4b01463b34075918d0d560a2414046ab81a606145e4812d0df61aac3b78c9d19c233ec1d0910e8edf0e8c3b751999de6177401c81d100aa352c05187250a3a3474194513780d2342a3b7d1371a0d057603d807d1716341c620839702ba1dba8cbc0f31b5a04aa043c36f0bba021a8cac4bf033a12da879c4cb21e609828c9c4151aa53e5e2348e46983718c41e08e5e97a311947cb4bcd8b061364107856a8307060c0c581850322306a0c1cbcd030606345ea4bcd97a22f328c8c2111bd1463e2a685f2a31b0f048248009080614728c5c5490ead44d60eb85dd0d4143de0a68373880603fa035c373226a145c011806b0152080259fc07f167d35961cd8d64806f015401b90f68e6f1cdc662454f8e0a153c66b4d17871a345a8c4c3f5080604626b2c3a71ac9461e68685971965345e237848b08a903be077815f1a2d3cae1638f2a940b461c541857f1409461e2be857b13d143662be857b124d14d629a84c321b1077610784d903b946162ab8e1ea15b170c2ba90ac9af335e42215183804a13647a750cf801e433a8c0c2cd1ea945fe2648d6ea2fb0f041c8517b824e03fa896ca170af62872879c5911c910dae1b8836aa1c710dc8338434818f057c0634643872e190a854c3f31d69190e1d086429caf38340e084ba9c47142c711472988ce395a2d9c2cd0e361ca434285b3055d1c76303871c847309e411c503b836641725d2cba515be2f727ecc9790aea) (q (ReplayFast.packedGroup 6 0x424202cc2cb1f15015e2c1856a80ab09f4568404b88e23a42006c43b0721002e0068377016a1ea402c8057016a14bc00683770f5e1ea402c800b0792015402587a50aea348c388861d016e168202cc7b500ab152c3c7400b801a0ddc05a804b0a5e002c02a80578f3e016c02b8ed71f0211ec119405580b2015c40c8ed708f63e4c1658f8680971ea42a4878e801700343c78337016a14bc02d805506fa0c14005906f0579002e05a852f0b9a178c388861d0e161ba41bb800d00b6016402b80550eba1eac41683730aea2ae473b85a1098e131406a800b16122b8c56b83a3023e056a005c05b00ae012c01580650016188c08e86a50df2302a19bc5e1016f161c05a805b00b215442ee8336816b0de405a805b00b2149c05b85dd17450de63d4837786ee19cc3da4377801a1e3c3a28f610b961e243d785370bc61c5434e837906ee1df40f5808909560c643c1879b0f2e0afc2bb84690bc90dde1bb87a486f31e2402b805504d6434436543778f5e00343c78a230e161ba4261853315720c1426d85e109fe016c02a855107010dce4188d3710590d6e2bd8644867311ec310433789a214b219ad0fb05690b7623a84b6857b016402b91008467016c02c84b91de214bc8bc4193898614c426e4185829639fa0c1c14102ef085c15d415f808a3f7a0aec5c31ce904861fa8d2081df03bc5888cf31a0103be39f835b161503b62a683190bda17fc3008eac81d715dc59340c59f76374a045d043082a3522035c90b0906241202ec5950b3e32e201bc037205a1cec4d74037936e1ce44b7402f800601b200cce1f21f5001e03980791665000e017827d0072352c0548ef30bba038c06080ab014600bc6d680671ace037c00c811b00060d4c0e8805d00aa001c03585490a1a02346ef81b90b7e00dc17f82e90116409425e408b8436144428684ff092615a411980c50d2e32940758d031a2233d42cc808a81d7064c66c8cc90492014a003c0391a96038c001800706f5022e6f286a70d5218b435f808b07aa2df2046cf8105dd00be0e8876f0502074400180ed01d60f24144803900aa00bc15c8121056d00be00180ed01d60f24017837a809f170c2e28a9a805f00e400c811b05020a240e880031a9602ac05380a300ce0a942ee8d67005e03ac6a6804f06a6015481983450a3602340bb81b90306126c54582bc818b01dc039807916a500be01c81851bbe000c07680eb07920dec02a803903a20a046a68289227a057421b808d2066086c27f80191c62046c0c1804f0cde057c19b80c5186a2dc462b8bb3005e04b407740c5866e0ce419a82dd18e22f2c5c68c431b4e031219ac59506690ce608d8bc3187233bc5bd8da701150cde06480d316850cd603c8253074e013c2c6415f9716344c6738bc91a0e0324129815e82bb05040408b3d1d9e0574637408d80fa02320c2c0eb0792000c0768d4d00aa30140f585730c0600d40bf837b084205dc1a28341227a061478a8abc830b23c420280fd173a22bc789417781d60f240e8800301da353401c805506f612f481985210a360d041a1913d000a06143018477180a19bc6ef8dc502ed061600180ed01d60f241bd83430682146c29081d12066353401c8055097e05e46e285ff180a377c3378177847a01fc0dc83911c91048e23a842081d705dc01c8d4b01c6030405180671ace0a040e8800301da0a246a684ff00320d4c02a8423068a0bbc26485190a56377c19a80eb030a048c32886ad066e2edc19c8bbc866f086c01c8d4b01c6019c6b3811b0c562e145b38b5e82ef00e46a580e30156029c05181d1000603b42ee80671ace353400c805502ed0cd60278c6918b62d046358c5518c231240398249032218620bbc37b2066146c04681b902ee126c25e8d0b178a319c8c3812d10d903b614082891a9a0064001803903a201541bc806b0a2a152428685111bbe086c6b38d4b00ce028c05380ab018206e417780ed17022f143158c6685df394463b40ed89360bbc0768c71179618ac5c640ed897a0e9c2cc8249066e03b46368c6318ba2d0c19a887c866f2ecc3038bc681db0614076812d0ebe1932177cb61189618ac5d442dd98e204b45e542bd99ca30fc6888cb519ea2e2403a82531ac909365ee8bfd05ba2fa2029c053076236c20dcc5bf0283100c2008024810f33642cc8ca48033006414780391a9602a477980a303a2015414080f3232e3cd40124019810e00e46a580a91de6038c051800303a2015400c8121811a0dea061c2ff1d9502361a091410049006600180870072352c07180a91de6030c02a80391a96028c0548ef3003209f46a680870512177407180ab014e000c0e8837b0a360d041a280250b7e0dcc09086b10979021e00c82890072352c0548ef30bba038c06080ab014e028c0338d4d00060d4c0e8805500d6152428685111bbe09f410d80870b7e05042ff8603097e023421883fb092d023624c808c828317742df8e4905fe00941b990668243124c046cc19182a181c5fc40878bba021c07e85be810f13fc01282e91d96100417f815102b202340438b28811b0e64601808d1649006601c8d4b01523bcc071800300321444061c51f06f5006600380391a9602a477984ff01c60304033800306a601548c58ddf04360a0400c82e91d963b8c17f81591642021c1cc8c03011b0e6c6064087811a) (ReplayFast.packedGroup 6 0x11c40a780f508ad292e2de8450949311a44ba4a2388c611a44bb4a1d88be23ea4ecc0a71ff9233616388cc93af0fd42df49c38a4e3b22001c00306fd241e1a08405227924166a98f7c91e30b5416b80be8c33005430c48eba0da0ada463c28b1a8a04aa317c4310c5d22ce08b88c68e8b233424188ce8dbf17747d7908507ee0bc475a45158a2a0ada352c2c7115d10ae2de842b0a45167e0ad817e8863438420d43958b92116c23f8d7085cb0edc8b6411b8bc2435c1ca85df05ca14f42f08b3d0a5e046c01b834508621a944c5443185ca14f4297811b072a178401b834511e224144d0411b872a177c172853d0bc2170421880371352256c4558345058e06cc42c811b13160fcc4be842f0af61d1208dc1b308ce040c36f873508f617240818d3d1afa268438983fb0ca6046c21c44318bc20e54172853d006e26a44ad88b313161724172853d072a21640db8fa508f62c1423f8947180226821cac5e121ae0b9429e8997167a256c69183951316167c4a388eb086226822cfcd230e1a170415f886d134202d44be439585ca14f41ca899688633f1422f897c8067120401943959a461c2c361840912f90b962f090d70bc200dc21883950bbe0b9459e852f068a23c44498aaf0b92167c4538d3d0d4a2a622cfc43105ca0e541a288f1155e14bc482859f153124167598e7102021c2c361828503960c141bd838107b637e2218c5e121ae178401b82e5072a177c59e852f068a172421886a588ea389c0cf8f6d0626049c012852b11a910c6172839511e2267442a84311a7a261a2f3c127011910c62f090d70bc210c401b459f967a0fcc78c86a51d9110c61ca834505ca2cf429788a712ae11dc21889871c4e3a040cf83130d4a235432144318b920b941ca834511e2267429783ed08ba179c2cf8e710202250c1408f8908f63abc218828f210923c62448f64872b17841ca90d68b3b15fc69943958b3a0e545518b3d123a28fc4499171143a187c54c8d2311d62abc2308fc491d70fd474d8ecb1f5610f4463c10f0049087e1f5821e8b3b264c2e68395114e255c1638855035e37542ce8f13026b11b44bc411b823604d21cac5e1072a435a304c57721310e564d789930bba0b9423b8b3d12ae348c2cf8709128618244c383951cc604544ce812310123dc41fc914a8c13167c4a182e508ee2cf430483959f160b2c310847b0729182680c899c885310a415b459f857e0b342cf42e585ca2692214d06d05450b962f090d705ca10a42f080370c1222cc54c8a3f118e224a46ac1fd2109231e0db85c9160a3e9450e847b08fe3004557460985ca10a455186091a4628743848d251dc228fa459c3450bba2cf4297847907e63a045ae8f530d4a04a4839901a90db0fd489746098c120adc1658f108c1304e40a58e55155d0b9621482e512ad165623184811d7e1b0c30442e590aa06dc582859505ca250c02c899c90d30434012459588b6172423f81610b2a35c22cfce710e2a1a74694859705bd0b966948e710b2e0b92214c9a5135e229c4ab84290b3d20fe0a0866e906303cc150482da0aa41921f8c1b309020fc22cfc59f12ad20661638ba08f6b0ff433c47af81ea046237dc4790df51ea61658ef6810f021c66847a5871e18c2083c12d020d1e7e8ad8e7f028e14023cdc2c91efd1e5e0bd916711c91e3e1c785688f13292423f84831495131626289d714a516462c78591017d04f62c7813d077a392225cc4b91c911e0e2e18f088efb119c2f2476f88f60fc2366c6cd08891d761658f568e8b11ec79b459b8a4e106a214c59d0b3610a239fc1af0d95167e23381b30b820b1c6e180b30d3a167c173441f883e0a1439dc3f907ee07a40f180248a13144428490f4846702ac05d81c082fb08cc0be473991ca12fa37dc1151cc6077c272830508411be67d08e668d9308ec710823e8d7f02dc15146b1a2d60a120c1c15119424594142400b8016060a045c00b01151ab60058b3e811b002c04641b9801606e20a0c00b02810bbe00582ee818b002c06246ab8016460a354c00b1a911a9e0058b0c8623002c18846a580161b22350c00b15791a7e0058ca28d2f002c8ab452b801614aa33cc00b203d19ce00588c68cdf002c763466d80163b3212cc00b04b11956005910c8ca3002c734464f80164222326c00b20fd192600590508c8f002c82b464580163fda321c00b151918be0058de08c5b002c79f462b80163d22311c00b1bb118660058ee28b63002c76841bd801606f22d7c00b1bb516360058d40817f002c05f4545801634b2012c00b0049149e0058d1c8a430b1c0d782e68a2b41b414f450186ee397a263c8b311aa0b244e144c58afa15d44ec44b99aae14b21adc1670b623c5a197c469061a0d6c2d785b11e620cba24dcee710d1124e7738f2488fb06bc795415d857e057221fc5670575109610b82b487af00f401f828484eb095413a43d5887a04540c29144876311cc1cac00b02960e5473c811103050eae0ef90e88743291c8118a548733002c0a090b300490e56142814b203a39fc7e643798b7e0dde0058df086e709ac492424ba2b6092a19bc6cb1ff23bfa15ec203202d092e0058e991cf208340a04233955605fa0a9c2b302a5073612581cc82b7002c088904e823f07f4814411d81e604aa05bd053025502d62bd909880cb0e4c21f405b8dd2))) (q (q (ReplayFast.packedGroup 6 0x1a7a41dcf210b0a421c8418b1c86670ccc66647a19076222c3d08a388f3f32543cf442b8bb610aa1d8cb230761092e591824a8d073c6c3414a0d8a923f4a2cacf1b0b29047e26a811e82a706840a941938aea064a2dcc54d0b710bd617a9192800f01d4003404f8b82013a171c46705c519562d48fdc84b301ec12c42b985721952505c583221127262bd90b6922b0ae485548e18b06367a188cf2306211a7e790869e8c8f191c13f483b91c220ec0db8914938f3314666835519a5233652888cd141926f64de89c70582282a4dec2c5057e26f241bc8370592217246dc9c90592236a506ca511419235e59288d705922712592c2c5058e22d2464c8c914120b0c46b48c9858e0afc4644b218e4a0ca60228328963f06f40bc4b198b7e1c9420a909296272bfc75a4b0d825e305a33ccdeb07f619e2585c1df04fa3e8c2724b0784d6372257fc31b062622cc293880895e3106421083f711652abe44f82c91251017602e918694bf188c15a4a0f94be23441638a0e95573c3c74f8df3149923f647e85be94bf0afc16188e08d07045473190df03de1a0a243c3b3090d020e6be8dd50e1609a433080830481294e0f78fd6943b24a4365894e8c97204c325846d08c229724e8c9d1113a117c45149d188da11844ba490192024464555464b8bf6204c50e864a826b04d4453498f91660a1247fc31b00861082167c2b7056a050c10a80be84df0b3c13747fd8ffa294c47f4901a2322402213caaf084e23824c0c38311320b1444a48e39302230416288e293030b1c16489d092ef056c142490582b60a0246cc8d908d611a446b487f97a225dc233889c8ffb11ac23488f289c709fc140916522510cae2da84e282db0cac235816c8ea722a4236897a8dbf246c2368a7e8d07079c293459588f2045483a8e6308360fe42c644fd85923c4a27cc4f911ee117c48844f988da118453944178d06105c57f8361160d0d7e5788af306be331a27accc906be2bd2213c2c9139d0eee2e4860a87070b241638922865b07ac27e431f89922cf4297908709ea0c7c7d7425783ae095a0bfd0430231058601f804302fd046e1f98d90820b00943288e5081bf28ac2bf89d28007046c2978003020a11d40b0832d014a3a0c3fe83191d6a17fc1fb8da901be12fc1ed871e865b000c08281610236132459e852f0b02387c84e86df063f07f41b5416188ea046c40f83f31f920292082c10502c2046c29783bb1c3e0c1418f8537132a45344bd431f932e45344be416182360e0c0f7831e820b04142c0811a820b046c26485dd167a14bc7c181e703de06e427c8b0b163216544c0898309060fbc2138161065a04122cac11b09f214bc7c181ef03ce2c2c58c85dd167a13240dc84f5060a3fec29dc1cb131e428c4ba44f98bba046c2978f8303ce2cf426481ef037213d418286450a76150c4b0896509f2258a29dc9a11316265c27cc45d21410eee4c4853713150cae4b8846d113d05b6234889c80c709f420e40038006029408d8063024b0c644ec406382360e0c0f381eb00c600e400180a50a5e05b413e8d4b015202ac2c9831f0996160470f8261214e2c2c18a83910432049487b431f8236079c59e84cb05dd05b608d838303ce07ac031802f0072000c0528b3d09f2352c05480ab0b26276418a84eb09e618b413090a7072208640a68281056e040416583ba80c7000c052811b0a5e018c1c1811b03de079c18f8003014a178459e852f099616043228b0b0a7609f430986050b2a0494568816d161a066c19541258526049405b416d85462b44845816d0389165642b853710b114ee08d83830006029459e84cb0c8a0c7c29d82cb1b7a0eea29dc1ef03ce16045858d4505350eee2e483bb0a6e269c4c4859513290eee1dd898a89f32cf42ef82a1024e2ae21ddc9a91d6e265a18fc003014a046c59e852f063e0e0c0e88201017a0eec275862d152637f212bc20104ae08ea1ddc0030a5e02941c2831f80060c7c1c1c11b06a314bc52c431f83a2080405480bd07c5029605285e10ea502962a1853b1365000e08d852f063e000c031c3191c3d000e18f85dd023614bc589800310fe2962001c11b00c60c7c0018b3d16260c1426485dd0a5e3b241f483510a4a161c52c86a114be02921a8c5dd0236132418f8b13063a2cf40fe81b900c6000c297838306a210dc5eb40038992177459e852f068a1b6c0fe8003163218b2001c00309f10c7e08d8b3d120a0eec18f81e703de149c7e443bb8236177429783bb03de38ac589c11b13b314bc70f431f8992177459e852f1f9e0c7c18b8fb11385241608d84c9222e132459e852f0c8a0eee2ee8fcf208e0a121b5c4c9063e270a031c11b0b020f741a984c90bba2cf42978f8309ea42741b5887f063a0c543ab86db077607f41f18b0b03722c6407389d91f3a44e4821890501fa30fc6368bc700c62c4a58ec8b31d192c6e230846d14e12c662658a929623075c8a84b0d840a35346fe4b0b967a14bc316865109e9288e511846308ca25c2511ca23130921fe1b7802f0db5029673881610e16029443f488d907a06bc0d9888c957b01b401d84fc957316342668644955f0b1416388be955711a447a4381805e0e0254cc3130c8522be2bd8bee8d4b22bc35282c3059226e2546c023002a07c252ac4811ae1294e2368a60891f0fec247414f87ea) (ReplayFast.packedGroup 6 0x147628e9048848709ec121856c986f348473e8432986b21641e7884a98572a6c14244b989a212e20c1c2bb1ab6060a610d01d1f99197623981490cb9307e0f181e903710c6e78d8115083e0c6c1898c199666009253bc8710aee29da5fdc92912e22fec4c54c1392ae25344aa832f129d2ff65fe8c13135d0ca6194912305093056542857b156d20ee34f85571075304e2bb8fd891f3304c489845f11f1304e236846114e930462a490ec95fb3c347548afd1d35086610c8ee90d61303e2de86a109f5143e2a4850e981b0fb48154c0b8af62992603c5bd0ad1300e316855697ff09fc0f18b8097fb15ec7ec4bfb8582391a5dec47520e9287650e89330afe25f25a6c98d12fe2f8c49a8bbd1159299e5a6846108d6260a503cbe513d215dc5034a1d8af215dc4934a11943a262a0b3c53f02cd239e0be8a671fc1234e46988e7058628421f2c0a907c91c0e2bc8702938f084459a46eb8dd61852445cccd198a222c4e343a18a8a0df2183c30707412fe61818024825b04b46374bf7841e08ea5fac3051d69234e16382bf11a52fce7a1811717692fbe2b5856d09ae0e425f2c57f0af22a22559c2851cfe05bc8b04a9b941600f48b04871956615ec53d43cb879621c21dccbe5204a0ee454d4beb862e22ca00bc725002d2f968b780bb1cad2f862608e6a90ef21dc15b430382820c0a3c7cbb300fe0ddc3c78024889715f445a414f829e22ca0f9d0b103e6112a33bc0b90ced21960db8864976b3c345da4bdf9f0a11742348a7097bb130c2834bdb8b123bfa059c3cf0165299e0208a6682c706bc0b14865835e22f2431c86310c92f665ec85790afa28fa5ecc9d30aea273a5e9c57b0bf924662688f4090df2f4c43781b712312f562bd857d138927b65ea89ed13a92ed61bb89d693db2f544f6486f90de2f4c4734b9797421a52381c2c50e05089e2368085044d09de074827695fb0c4c4594ad384f637ec2b44891a09a125472243b188f60ec2420c891108121d65cb887515a5298657e8c5902662ed21b1cc5d18ce0d8c56e457194c215c25e8c57f11e52f3e5c28b9c957715f42ba89fe953746540e084be9507045c5c3455b89b2156a13bc25504ed218e5e7857510c5230e2ba857d1185156e1bb855b00fe2eca533c17d012a029c6cb4a6185820b145084a51829611cc200838f08ad20061628f728ae3270415f89d48ac72f444008aba8ab70ddc2b1855b015e15c2504ca511411138626184e093db0b1c46247cf8f9e15ec2be89da86070e3c181433d85f20cf413048018aea15ec544423ba20e08ea183ca67060e2a6a3e7c9ed0afe29823e0c8010f9e1f02183c30706162a0a533c3090616299a444cd15111111be2378f5a97ab0b2416288e697a706c40d78a3c97a315dc2ba8a82970f149c5894afb8b7a37742934891912206cc43745f18c2217c2449ccdf15f60d94673487990f215dc2bd88929653170c5c34837965220da435c88d10d5053e1c7814e878b0f1483d4a819bba0bba501cb3d209515c626b8bb31abe164a294c4d70ae10e061a08725070214a24f3c9e713c715e42bb857513c5279e4f38a030afe2a024f3c57b0afa279a432c865179f15e42be8892886b38bc21a4bcb89ae0bba5e3c27f03c6241239bc559006e0c8439b4bc59c2a1ed22aac4f10aa92d9e0bf81c916cd14ae2ed852b0a592e6e5cd8ae887730ee41f04b0d97922c3458a4ba58aae2962246c4bf097a123485a4b97974a04cc0988b969787129c70283609717132c2c086a6818f32dc6208c9f19ce2f240638b8a96fb2df44db47b589a21cf639e87b500492b7e004826090e724944398ad98afe257a56bc4d1222d29160108326911f106430184fa899f30446038ad686cf0a1426784cd02b50d861b3888f06c20d8c58a488f961e0d94685488994b629141e78a4e90eb2b7c56c487392be24944b7889b08da0b2482f487190ea21c41e7887291030fdc4c74877a0da0a6a1e5c3cb111e0f3443b431186223f2243dc881090622221e5c3cb07a221ea3c4c3750f112f066698cc507362db25dec5c50b392eee8a3856a8a1f355c2878bd691d70a2c47547898f1233525dbcbb3096a451c26b8d5e976715ac2b6808106ed2ea66378b150262305a1b3ccf719e20d9c5814ba7808a05fa5cec045064d1cae24a872a973732a46594b8984620aea571cae3190a0d8c6444b858042005408c48fd820223f2579cc950371105e7178d5f22d903be20b80ee95df0ee425d435f95e60d7c1b3836115dd0d7e57c836319890d761af835c850f3d2c036828680bb01746898cb70b32342a1aecaf919a60d746664b8191660a025bec53913692d7e5af8cc296eb0f2c54441c984fe0a0402181c896cf146c1504b5f95ea0d646644af399a62bcc1b28cc082cf171439086ed061613742da81668d471a8c2f148f5963623d245bc8b708da276a5aec1bd22cd2d4e5a9846d08be22ea5a9c8b508c2277a5a6c8a31047117444f47799e1a1de4230882296872294230899a8cab19542f24b4180fe01ec783464b8bee192a3fccf0d0ff12cfe83a858c966b0aec6ad8ca09667078c142481f88ea207a594c2c7058a20d234fc1eb06321a7a593c1b113992c960368b239e960a1258ec2c72009294615f82c5137528264e282c11411222e84a835915f1192679085851fca192234fcf430712)) (q (ReplayFast.packedGroup 6 0x41ec2964a0f90960c3442649f58a622342306caa50c19247623c811302be437a444c37515160f744448d0887170e2c1899002920717642de882c8c6b18d40c945d38b8615d42e946ab824e1aaa20ec32508391bf637e8efe82cf15d40b348d18b123c2a2e9c5d30b12234247bcdb7032523462408dd69113222455a8b7514b523364a78f0f12a522ee7b380f320c922e64a78981174121e6107876890770ffc8bd417d812205f207bc5dd2256072407b8f67106f14342df40c38b06030c72446978bbe09fc0f18281170a072434b8d9b0541088e598850d04451ff60fe90648f5343fc2b7858f20cd193e54c864e8ef315d460a476f88f204542cd476988e640f41cc405580aa434a19ec34106791d162938378868715642a8834306f913860ef82cb1dee137a263c4250c99124610b8b3487e32d0c2338fa887cf0c14270423b8902240a0d0c5831cb608443d441518616072a0a7c2111cfe2bbc6ad802102a104d614091051669042604a810912f2020e04180950212283c61584268107025408481350006417c0a7857f0342042404a85f707ce000c2b985f90b9208ec14287a102023d5424880830596396c46843e7800628c451c85cd09021e841f341a18aee053c0848095147e02541f881a113cd0fc60848095123a44b4551917110f108ee2fb8109012a2f444fe83f113e9053e0848095029e131c7a7874504760c223a2cf4f09ae1de45058f94898f042404a87fd00060c246158a0f20bd0c26001842720bd08ee1c48f431885053e04a8bfc8213053c6378108829f053c64a8109050a292c08b8f4311ee0b1c1628bdb04fe17ec54d88371172348c7e288bb172611c41fa8bf309fe0a441848c0316260e64432876f1179053e0848285149623dc5ed88cd1a461c2c38486cf1a4a0afc1638769119a1a9408b8f430bf6160c621823b041e053c5b287451f6e20ec68c4309898e238c1848f5097b704245258285022e3d0c1f985df06f23d3c64a8c430d49292e0848003149630ac2498aae9497124c46548f798d6042224dc5cd093513768548be11e9d0966186840e821323dc5258c2b04b213740018dc120be1c4430e889d08c225d414281171e8632541fa866f021225f2525c4dd113a1374001894d127646040d7884a9417312c78c48f784b2000c0b6905e84b3137404a857511ee096461589e684b3000c04a825917b6321443c42598aea28aa0d0d161141639fc72d84ab04b200440d08151216a306c245838d149532160d7918089bb137443f8c8489bb322464280031b821c2c374845f08da15ec4518c8f03ee137426089d70bba1d4a647c30515c132260b68c858af63c4a5c9cb93117621b44604c7788da42ea637c8d718562322635c89905860e0c615893698d3080c1564c479f660d540e148718aea21c25e8cbd1117d22de45b846908d622d219ac1eb0669300e26c8d2697173c8c5c548c7834a231a5fdc58117f5192626a91768b7307ac32440ed8b7203b258fc45d20290c7e84e831e8a13177428445b3857e16ca4e2c477163d1b3623086cc873327141cc4bfb817a43ca30bc0f50c2d096606d825897b715d48964b938422282c0208a9b0022012c5c98e7e95df18c460d839089332b5424c4adf82160a12524c58901d5002e8ac814b00160de2508c30d09c9271603e808108a90e7e2648317138a0e7c1b549c587ea3b221a8c46912c1098e093826284af0d4412b497b8af215dc4e2497395de12fa41dc58721491ebe2bf8a728d6302f46c9453b83fa0a8a0bec4790022044c0be440d83f62eea1cfc20f179a383c2c783908083282c020916086cf11b41cf435183ae07ec3644095812a02347f28f2106ce35bc3248e6306a215242ee8e2a86db0b2c1448d2a86a3178404a808d1e420d9c6b791490c92155c316820f11c1023604485e1012a0a14022808d06a21ebc73f43519e4220ec5f584151f5502362658095050a01142c28f2121d602342a4835117ee2faa1a8d0970509023604a90eb0bc20a140228101060a3c841a8855710760db4358811901e602342e485e30e161c243618d250819025604a80888213249c4bd8bdb129902566238095021232541b382850bba1c940ad81fd1a4d04266238095050a042c13f8c9506ce17846368a591a4e300a04ac089060a311c14280950bba3f94791810b06f20fa40808e6306a205d44de8108812b02241a88c471b821c24692870b0d860a140808fe5060a398c265858117f611dc04a9073081b172429d8411081a11a41f589728a77253c4c491271d7a262a04ac7150d3a1c2c361810b060a2b7c05580bb012a365c0bd81ab142229242ef853a97f7288c208898917f624f2084c175129e24a4893898b1fe60422623cc690bba31ac623828498db075c7ed4c6998de022418e8c6b18d209fc636828498d331ac6344ba197422262637c5e1174931b662387af20d531ae04483110bc20c645d24c6982da1a9452c852f18cb287482f4c61863202225e1c3dd1785317e0538ff498b7023c7614c599cc616547c84a498e2a1a7438586c30202284447e8f0f1491241e48384168f0301fc3c04c558b062f123c0cb3d00f61e02625cf4f09b222ca624c0a3015e09e478f4c4789962e9c044423980fe01ec05180af0471310e2c1837700fe08ea620cf230b1a02223c0c21d0f0130fe00d801d0809) (ReplayFast.packedGroup 6 0xc42ab8ba5006e12ac02989b51362216c4db895d13462f8c49a85c30b9e162457687030dfa0cdc098845b08c2117416581ab049a26ac456898d1b0623aa029c02704fa00c42558ba5006e040402985cb0bc61c2c37482a700a225b44d780618a6a25f2028c5cb0bc61c2469287110c3a1bc42c489e319da3ecc6748edb074a2d6426181f717ba311c02887911b122dd2029c99f12b226cc4988eb313c60b1482f898908c2398c454402d96be21ca013c02704fe01840e98c95005a072407980cb170100b606d802704fe01840e980431e9600c464a8aa309fe177430c829f1166054c07b8b6702fe132428c80371b0e384c66e8ca715f22db45f88cc5199a222c6198249019a01cc175818b00a5009e13f806103a63d2c0188c95054e056408a810b120a032c016819702e60adc06d82970cda38bc5af8c3116d62bd45f6802701e1036e0188f670aae32942a78cd71eba2d92065c27f03a6325406080cb15724412065c8c710ed0306551829505323cd428a402d84fe074c7a58c9520b22a8c2ee8f350cda0a7c01682b31862313c57a8bed093a032a030c27f00863d2c0188d5b05762cd409f819701ea056408a80c100c209fc0188c95054e2ae406d4061823a2dac64890d300c22bd206dc559006e377c64b8ca716da07341cd40c184fe07ac39b4031992a03841398db51742036c140827f0202010c11a822d03d6078c15a82bb0ab200dc47880f50c462db4060802519a60ba411b8ca102b2402c1908cc517820d7c18380311d66290a11bc27f0502010c64a81e301ea00940a587a481b709cc64a8db51742270406d8a1f1e06156415a828b144209f40f481e3046e0a2414680a9148e00947178301174614a2523c02121ee0e4470b8bee944309cc64a8db51742270406d9160943f084413949c191e2297a311cba11b6a03a471286231f35189e16489c08a6f162429b8fb4819303243134a1586322752509c54d1fd527562a48e1e89ef41a427b44cd899a13ea4e0c46d0afe1852474c9c1059a2752109c2131f3516462c88c508f07170c6ae87230f06077c3638f328f132afc04b8ac88e2f17d442d41ed889e34820f2c4cb0c6207940f6910b071e0092351c30513b1141e2e586a30a0d10ee4db88ab172a06cc4d4436586ca0c046f643659c5e10ba176c091047900b60368a2304fa040401683c906ca258c3c482ed0b9a348c38586c31d7e29544c2436595ea330c5af836521b6382417d8d6119ad0bb64b18a47149e28846048eb703660b2c21d8a14805b09f46618af5005a04046688d4f05da25ba21dcf8b11d10bb63c4843b12c6288c691870b0e121b0c6928ebf130a287c17684811dc2333c66a8717142520b678a883e8e0f0b3469445e78b0e0b2c694437b84d60b1410d827f04e6077c5658bbe86df15e429b905e81c729641b780391a96028c2f380e306f60cfc2c645e786de00e46a580a3062a16321b7c0391c3e0dbc00d801f0bcd03fe05681a301fe0092360c843108e3b7442c43b7876e0dc438346578232010c13f439b8ab200dc6414031873600c2013c0270cad189e1cd86c1190d009e313802686733e2c12582cb067119e62ec82a504fe0a04021867906f20fec52d4679854a19bc41f8679105921e62c182411b3a024443c408d8b1a0232435c1411d9117be2ec82a51bee17ba41ec83d10d5129630384a4816715dc0594bbf8af23b747f88d34883f11e408a841e9713051c6398b8915bd1aae1f986ab20b5144670a859084cb14441328ef281ff16f407f4b099612318c0998bbe990b10ec1ba45b18226149a0d4c1a90b6131e652c8e1f008e16040f38bc4808340dc020808898df07ac04a4a3f947e0a02635cc6d08512d665ac89568a7716ec29d4a15859a2852634c1ed03ca009251dc95d059a2522446c24503e920f641e888d036228ea4fec9fd0366273a473c4791d3640847e083f911cd316e02383190cd1312e00190ba9887407433446eb8aea1baa47bc8f71c9916de2db8c691ded30ae7078bfb1dd12a961f58aa4982b17147b44b1186321a0a390c2bf0e4110360eb840d16212fe610291311a76164a468c8d110b108de11b827297e706bc4244be186c20b940c74325808e1c941924bdb9e0a1e025e8ce2501d22e4a5d0c0bd1b5d2b7662e8c6306b22b725c9c0bd07c129160088a44846708cc6f34b8586020e4238cc2050e312dd64b6894b066e2492131c2810086079c131864496cb000c5f14b59925e09ac4d74b43867a2fe2589c859108609ac4234ab58bb217bc140810f14b609fa552c46916b10efe1df84969547075c83082b484c716f42668262847711fc11d42638bbe098c0124a9b9d3e3604787497b8bbe423a06fc97b01bd2a6618c8eb494933a94860834d05f611422f8c5d90be128e629c8a48920f1204250c4a11d723932353c3bd0d4d18f62c4863c84ab09545db47a589ae1e944e348bb8bba22ea481c0370ab231e2457c5c3115d20b60fe89028bdf2a641408a3903c609fa1f1c5d90bde18042ff85f304fe078c0f4828109a204f42df882d02fe410c0dc8907229600bc5e3837f05fe0f8c31880a71b2e316a54cca4b147e0a0c8b28a5ba0ca366c779829f017204aa525c27f050204440858ddf20c928fe8b58a3994724184418c83120c928e614f829d229e0472518d0b1131114b62688591017e))))) (q (q (q (ReplayFast.packedGroup 6 0xc0a0b9c3fd0869058e29c8368826f177418f40f9858e058a07bc5791cc103362328f0080c3135c19e405389a2156a016c02d206a01460288858805b00b402985f1136d014e0168061131621644ad8dbd08ee12743d887ad000639c438586871d6626840668053084641e48138139128e3a3c15f91811ede1c1c12781b5035a121a029c0850006262c2f0899700a60fac5d785dd02ea3d2c1828af516be0b9477640cd80c2262c738870b0d8600b4066899712fa11a46de8ebe819b01844c58003005a335c3d9897d092626bc13f854904c50186016900a80a7265c04289b30aae2924199402d92b6014c49982c5005a262c4be8a1d08d20a9478989b680a70a944db8c6f054a26dc001802d131626bc249897c805b00b423b87b3022a0e2473181e30b3500b623b895b0f6624cc13982a51b0604544db88591cc6265c0018d230e161ba40308b1103de079c3418bbd164a00942788fe101f2014c016406183be04544d790d909ca0c140914051936e0144066898a80a326dc45587b300c226bc07b80031ce21c4c3708137132e3eb44d4895b035e0b1c8c08b1d128e0b2c01382b5150608340284137936e018407b810f022e1ecc1f985df06f101864db81371a4637044cb812500c104de63789330b8222ac386862712f903de066898b0b9222ac4d780031ce2256c3858715035e0b1c34e8e6523020b9c165894704d20ad41428d8721f6464421e89331342118435940cd9156040c2358e710e161c4c38a86c30ca61a7485e8305019a26bc185879b061e000c4ad81af058e2c74173826f026d0336455846b18de276437b8a1d0ca90216066808501ee176436c82a51fd22584080818b02e6258c5258eb7122e259a0b9c0f7054a05cc04281df019a25a44b685d903e625ac3c98fe90222042c33781010db22584424894b172a0fec4b38965036e2a6a060c29d01820a7a0c5c08501ee3fa408882a50bb205cc4a582cb059a0a7414f8939018307440608914819b03dc3738085032e252c0f58925058a03dc36c89610316257c234857f0bfa1a744b680cd06f6446a0cbc2a501ed062e04280f70b8a1b644b04085810a05ce37380f6826306cc56380b2810b021409889690aea25b2098c1eb15b22492042c94b11362fcc44d81df010a07ac4b485c312960b1c07b858302621ca4393896708b23a82098c94b05960b3472d8938810b249444d895f010a033413987890b3903de4a58131124a0b1407b896f03be02544b485c912be15ec08480030bca398c1a8413192be25bc07b81df012a25a42bd81091296170473887090e2a1c34692869d026224e415f8f771b92426423d826910f22592098c96f01ee077c559810881ef04c42c180f712d225bc2e4894b12be000c73880290e161c243438d25034224e40a9c2cd0b6d04c64b7894b01ee25a44af857b0cea25ac2688925058a312c2ee846908be16fc4b083f512c903de4b7800312de31bc49285c9129603ac4b640f1898615d42c4872d0e5e1cc437486f30c3a064c0e183550b4103ae2f1870b0e2219ec30e80e18dea0af477f40db862a3012067c87114ed029615f85fd0d1a16cc1578e8f090a073c103409783ca0102030c52f014a31e401b405384362f8c6e0870b0dd21c3413587b3058a170450e897d20be42643138459134222ac02980950cba045459f405396b23cf462c405192fa287402889b320be19d423681df1cc622aa028c97d143a177482f846d08be22ac4d08f911cc500c643a828b14c100b65f48aed025e2eb2015c559004e3f8c14281e7192a155c7e484f109de303c0f5802b0a4e14bc0ef898114ce31945a6402b804e0a142ac81e71fc6325414085571f9213a417784ef0bba00ac17f80250c9a03f414482bb0aca12e2015c559004e3f8c14281e7192a13a4177855709e213bc7e48c0f0a1e17747078bfb1c9209942c7842905960acc4e28d2b1111009e0138031192a00ac25581e303d2084473f8e9901ea1e94012402b80a6009c64a802b012a036c0f38051005a2fac84b402d804e00ac06d805100a6025464a86a11e96387c4ec85571ac200b2028cc9514a2191a015c0e1004e00c42ac8037005609f48828f391d32025a015c0370ab203840298f4b006201444b68791129625a426280cd0b920b145768fb51db2240c30d858b04a600ac16880ce80a33d2c013855901d6014c738870b0dd201444d78061136501460298e710e1600dc2ac80e1004e00c464a82a70af203c402889590bba13444eb9043001622e2078c26b196d038602980271e960a9c49289231266150c070855900a224c4075c5dd09a2275c839916917c1038649985431b821c4430e80950b02010c0f38a1d124e03ac7938587112a042c3c740db8996009c13e8a590112155c02285dd15e6032e10b864880a72f8c01880530ab200dc65b405397c600c4029827d1949014e2658a590112155c2ee8b18804f00c4013827d0196156404a805312ba268c4c6808909560c1450388011269014e013827d0196156404a80531f92165408d84150826222477285ff0771032e01380530bba09f4080803109a2296425585bf006e032c06d8cb716b239c438586c3119a038413586b3134211744c540e192563c3c49440db992a398c2488880819b25b41b9894a8197009c13e8a59006e00c42558be3196d014e013827d1e96) (q (ReplayFast.packedGroup 6 0xaac093883b01fe113415e82a305a215b487d8e6e85a3099c31c814d1da50af60eb851d0ad90a661f98f4d0712160c14c42af87e63d3426b8389055e006c35542af87e63d341c4858300a50aae1bc8bb51f790a660878052852f2ea4045429590de2102137c27d04cb0ffc89e897a80fb2cf403d807f00fa0aac79c87bc84c70c741a28549099206b439e4259a2ba16d40e7424f89e23b7a120c0671bf20902126cacb1a8508de07a81690cad08d611a883510ba06cc430423590ca2c9c458422d9e36107a063c07d00fe01ec5988271018d067e2e18d6282cf11d457f8af082a307ac37340cda1a6022a059c3051f85022e0288847109608d40a880b3011621542e1819f10a611944578c35019a1bfc36382a5045a210c80585a51a3621342c385890a5e10240b388571232213a116c0b300a2022c42a85c3019a1b1c0a88747178e135c11a81510116215436c8e51109a1024427419f909608d4152808b10aa01442ba80b3109608b411a85e102a21c5c805852f033e2132116c22d02a108d6045885500a215d40a880b30b86216c29e8dc10e161c3437486e3213211642348851109a04541fa900b16160a12116c46908be213485c885082cf059c042419f941e1e0a0a8c833011621542e18151010a211c11685411b821c340288575033e45ca116c151108e20cc42d82a50be2214c88f8467010a02cc04588550b8601442ba853f07a21c9c2528f0a840f11ec37c4151840e0544152885a840f081c116885b02a3000c0a8422d846a402411642358166022c42a85f30bea3544427885300a2174c42b422d8166022c42a85c30a960144375885682a30544103c833033f11b442541518b9202cc04588550bca15ec42540c5822a31d2059c0b3018a21343a38207106611e4731811511fe193c4238b33058a210a062c0c5011621540a888570a6201420a8c0c502a2216c297840701661d1c6c78847058a210c15283e282a3022c42a81318a7a0142062c4070bf617e40458855018a216c5078f62818b101c42382c5057e2114028903510a6210c16388330bf617e404588551096283c74b86ff22be161c3cf40b38166021404588550a7e0142059c08b10aa021442382c7106602cc36c884d061617ec2fc80c503be139437786c71fd2022c42a830b02021042062c847057e21141638833058a2acc42140b3908e0afc42282c510860b1c41980850bf617e4045885510b6150419c8dc110a21c2c7e286e90d86213c0a8884d08f2398c80583f31615022e062808b0166211c16382c5057e20cc421884508ee16142dc8ea10055031604580c510b631bc0988842818b15340458847058e0b1441985b91085022e0cf808b109e031442d85cd00a217046be870d109615dc30488511e5e427c426419f818a216c02880850a86022c42785cd012a31bc0ef884301d6211a062c84b01660144308808b109e03144268aa5010a15342ec85ec818b02cc02885770ba218440768085079a031431e88570baa151c6ba40c5816611d423d848305ba45bc42883b51ccd022e0598747045a0fcc854819f062e022c42d85d71bde139c062408b816642a418b884b103e021478c80510e8e02542a184eb1b821c44045861d0bb628e442b422d845a2134425846910b60254028874718de07bc0f3884306de1ed442b422d909a17140288237045a08d211bc84d08d2212a11aca13010a014411a83cd109508d60598def0a8e215c29788d0840f0b1c42341939fca1942059c0b300a104c61628846816704c41168853016621342e28a23032630d410385470b7208d2098c8531066212c42381c50261081e4298c350166081c4278a23120e215a103c8530326284c04280b30bae288c10384c90a8e17b42ff84f7157a2f0a11ac84710861b04162871d0b4908b62bb884a840f02141e885d710ae128423d847f10a20fec217827b08a218046c540b38326214c076884b07ba0f2c0288acd0db220cc05988468327216c738870b0326214c42d85c118de165441988432206212a0c9c85b10a6288c4258051186a15dc2e483951d7635c4428885709021324839884e80cb117c1f784831ae6393439686e90d9e01940c9413b854a2ad209bc479029639fc7f0405180a226dc152802d12b604dc4cb813b0db210ec3f9413b80a226dc152828100a226dc09d8d8a83ef098c26486448277262c02889b70dce1804080895b026e265c2ec82a5005a26a43d98859036e2a6c62789a1038a08140b483fb091e042c1b286a8826f00b44d48137115606cc163813b134207dc1708db90d2507de02889b70bb20a943d982cb053a07cc166894683e70ad415b828104fe074c0eb814d008620fa09dc02d135206cc1638e9d0dba1b94367869d1ba204ec17081391cf6251a09bc423005a26a402889b70bb20a943d986d904fe0a044c58a2310b20404088810b036e3afc8328a5b0d86074436e883f1d3a2682028c02d135201444cb84811ce2188438587090e260b2c3678d250dc2256c7bb8735128e22ac7c582b71ffe2682028c95b0bc200b44d486131ce21c4c370805110b206dc58289471d3e26841fd90731ebe157463e40518bc2014208dc11b026d025e791809683cb0fdc1c541cf88d209620e6c479063503de16280f6836b07a419a41ad89aa23520cbc7f91445062e26983808017325400541758046) (ReplayFast.packedGroup 6 0x2f1a000c0010436026404d809d013e01d403c807700ca033c0a4815d0fd61fec40e89410aee117c74780a50d1616ac72e415d80ea01e40398077020e1ad40ae4149800239fa067c82b1cfe08ba032c07108e63fa4085867880030c3c2ff8065000205140a4808f0122014c2b4856f041e1ab43b4400180ca05ac0b7821b02b201d403c807300ee033c0ab8001020e1ad4117815d873a1f8c3eb815d0fed08be03a807900ee1fbc3f0882502bb35e4747410780ea01dc34281070fd23a3c3ee41079aee01d403c844280030264000809b013a027c03a80790fd61fec415881d128215dc22f80a50b8a2b1456181071581033e032830f0bfe02440a3808980a618c2032c089089a0244032844f0ed217646ac4065819e0c3c044823111c205bc0b88091045e11340ae8b7700ea01943f687df1042205c166900c82bb055c21b85d708722e1405d84b280cb0af411885ff00ca1eac2ea84d10f5216fa032c1df09fe019457d841a80cb173c5bb807500ee057403284810fc6371c3eb422f811e02440388143028e16442808dff1cb5019603c807309861aec18688111016019440640cf861e022411888e1089a17fc04780910436026404d809d013e01c403a87eb0ff620ac06788290b8608bc40e82bd08be02944a08143028e164401287ab1c76019440a422f8fd601d403b903d0296113c3b48bb3128235642c385c70959022618785ff00e20224077c08f012206140a18147042212ac2c882bd00a60952044c071061e11342ff808f012202241578ea70bfe0084030838f05e6365c197822f04820df2044c071061e0224753816b19fe0c7c01084d7071e0be46cb8157065e1594199863301dd0cce72085eb0c660332197cdb5217d0c7e038830f089a17fc04882af863e42fc157876917420e42157c08f055e2f340a2838d0a2212d218fc16b02e202441078567004a34bc18ec5d90b7d022604888e10112296410782f30a9a190c191431b9d1e1f5a077c55301dd0c3e0b89114860f245c183415d8fce205c3ed87f51036202c186846902b90c2e5a58b910a062de2183d04500e601dc18583070ac22d52185c07500ee0c3c0b5830b0ac23092187c477218e23948729158861701d403c8c3881b3036439c430780f201cc5bd420581ee404436540c5803600845ff9164805b00b44da86e71fd2010c2ec82a5192a031418381e315460a8414e81a501e600941808e2f061617bc2ff8601061e184409d83fd18fa081415d816f047a2e8418d420598fa08c4159817b040a0c6e24b8e4a861f00b44da80c5060e0c2c2ec86e703c63fa41528aa3054203cc32b430b81fe04ea183c0c5005a26d43738fe9008617640f886691c0235a46ad830723123282183c6e71fd2010c0f881d5042619a436c85ef0bfe2eea062c02d136a1b9c7f485d9054a32540f381f7154620c2016c0c51262256473887150d3a0b1401682cb060e0b7a016c959018a00b404a81df1ce21c2c33d82b504061bd4028430784d60142062c003018a04240ef83070b92178c3848d250616068469c857515090c2e00180c50212077c18385c90bc61c2469281a100510c1e0628c6f12b2000c18540c598de26b40018e710e161ba463783070672456c64a80c501fe0c3c5388a631d661b440808a79050a11dc0f18b8906ee2a02187cee713110316535857b09262a3c062822c805b00b41878f8b05960ec4310430f9ce21c5434e895912620144045873f115100b60168930861306dc74f402d92b239c44cf89ad005a1c2c3748003058a02cc7bf857d08ba262426e8994805b39c438586e90006108c016899f1f8a120c2fb8bdf08be23d4310900b14fe0b2c79e8c6a805b0c1c4d6802d0af615f44f2402d9ce21c2c2e4895900060c2416280b31efe00b43a980590c350c264f2849b1e4e27bc1ea88c0860f2564001830706120c2e48d8a7f0dbe0b1c82f8577156d0c1e0018e71061607a40f1821b192a0ce43b785e117be3f1454a8a7109360c1a185c2850212040408a833917be3f1477e8a948613108c73887091a4a172400185e10422068472d858305963c443068d2908f6120c2c3879f0212077c0f48029176629c42378a78860f26d45008339155905f62de83f907ea0fdc15e8aef02fa0092181c2bf12790bae239887902c21da2172ce710e161ba437d4155822a239a059c1550436136c0598083113902ce17285c90afa045414281df0262178c38586e901661392174c3f514ad04de09b804a85cb136c028853d05ca0b1460942e58a7a288c164c57d20bd05562be82c90006417c0ac8467223e255473887150d3a1b2c02840838106077c172857b0006055417482c918ed0ba60aa82e5114a020c0ef857b0cea000c232832f18962abc35282c511c6172473885dd00523e442da907d11b9055604181df05ca000c2bd867502aa22f446085c91ce2119419785dd005217943898aaf09821b847c88f4f046a27cc2514155800615ec04181df08da312c0aa82c70b9239c419780290e262abc26086e11e9e21747d688da85cb109c7ca82e5117e273c4fe8b590b820b9c34a89e70dc50b962bf8f9506110b76791858518d22fdc01242d18c26445215ec023055f160c26c820f05310aae878802481df03bc04242998ad645f42b740ff8b06177c1f983891e9a2b5c26c84cb09ae0a6478c8285055e))) (q (ReplayFast.packedGroup 6 0xe2472d8071051a1d12032c071022a1e94459405d8f0a1a1c02e878a800b00043c580cf01361c2469280050d0e01d403b85c91d1e1f6472d82110596019440840cf8e12349404d8005019e1a1c3c5800100ea01dc2e48e8f0fae08440da82cb00ca201a067c07900ea1b3c72786870f16000403b81090fee061418d40058cf61e2c0398077000a1efa04dc7091a4a00043c585c1013604d4234813f019e02543e682c52241033e33d81df019e1f3403c80750d9e393c33d81df019e1f1c343878b00ee3a3c3dd81450eca20642bb87d2828b01c404b413f80ea1a1c3c5800100ee31bc2e48e8f0fbe084472d82cb00ca20ba09ac67b0002203c04a81df019e31bc3e140cf8f1601cc03b82c50451026e35b809b0f390306182822c814b35f42e48000813b39c4000409b80f201cc2bd8e94812f1974033ca510b1901963058ce90b0e43fc3d540018f16019400087b7054a019c2f887ca80cf019400087b7054a1d2403381af058e01c403a807900ee396432f86670cca35dc34286e50d36110c7478fad05c21f1c3dd87c5059607cc387400180ce0b1c03287b7000201c403a807300ee1764028826b01ee09cc33e869905be0b2c1528c27053e0a7471f81f31cf9019e000876080cb0274033807500f2019404b881d014a261404d865f1aee111c07f88148137027404b806700ca207423087eb058e01d4039809b02c9029640e87eb058e01d403c807307da1b3404dc1af0eb1025e3db815100ca019c04b882100ce1fa416387b70c22445423a87f70136203204bc7b70c22019403a807900e6033c09a8097058e029488a8475101e0fb436681af0eb50296163846100ea01cc04d80a50cce059488a81af08ea1d5204bc07500f201cc3f680c10af6393c18680970da504d623087b70c2201d403c8073088e1b4c35c911508ea04d43f68e930fc904d603a807907de01cc16386cd020f06bc04540cf8fc6118403a8073058e033c36b866702ca06bc3a840cf80ea01e472787b70c22445423a87f081831f9407f87e680cb019c000877700ca01d403c8e4f088e1dc407f8774813b019c000807500f203043bb844300cb1b5c346806500ce1edc000809c8183019c3db800101820b0c163809d0fa90306233806700ea01e403980c10fd2110c36b866702ca06c43a640c180ce1edc0008e590cbe041c04ec151054a04d2033c0670f15026e03c80730af60c3460a80978d720d9a033c06700ea01dc04d82c708ce396432f86670d0a3a3c04e8807014a1f8404b882e814b170c5e9409f8422160c73f8e5b08920b2c794856c813b01d403b80670136396432f86851d1e198c35c866708ce0b1c03c8073073a02743eb80970ffd02762e18c8a8137019c000807900e6026c3b6877b073a1ad46928e5b05961edc0008dbb19d21dd43d585d707f644fa04dc06700021d9c03286870d2a41740db874280cf160c3db87a30c223cb2032c00100ea01dc3b38e8f0ed5017603a80771d1d001e239814b1d32456c5c4820d02820aac63e8f5914ad00063db830700ca000403980770bb23fa415286e70222030416b8007057604fc5a740078bb20a943738fe90222030403a80790566019c6174001854a000403a807900e62da402e8c2e8003001c000844d00cf1764038807500e63fa408582a50dce2cb4180858d1b0d001e000844d00ea01dc1528c22800b03dc02840018002001c002805d82de3fa2002c07300ee0a945a74001800e3b5400085650ac2159c04f8005013a05ac13a80671c6a017404d40678ac205c4302856702d617a42f58067014a02e425985be814b076c066844f02ad02760008565013a027c0038ed500e62dcc5c88b83013616641398b62813f02742b385610aca001c753807317223b545b9800104ba026c13b8b630b2e2e3c1ee8073019e0dc418587aa813b159c000856504ba001c04f80a5013a0004002814507be08bc06785890f55033e2ea8cf8813b0ed42b3856504ba12cc04e85d50a4a152c1f281da813b1eac25980050ace16fc2eb858901390296052809f0002001c1398ed500e6033c5b08b710b32026a067c0730c0e2dba052c09f0ace1584000800702de05ac753800504ea02940b58c671f7e1664117809b028a39bc62b40a58ac2159c13a849f1f7e12a4052813300ce2c3a052c7490e9a09ac3af409f800e027c2b280731719027e00080050aca05ac7538c71093e343204ec4811035001e0038565000e000403a807300ee15842b3809d1672311404f8ea7187a09d46168599045e1fbc3f084731d62371c2e8881a813b027403a80731d4e2cda04ec075013a30ea04fc001000902760008005013a08bc24084731d62206a04ec49f079e1efc3f1807300ee0812003c07500ee3092002c07500e601dc3f589410f963a3c344867d01ee20aa000c00100e601e45bd809d000e02f405d83c105b2001404f84b30ace0c72002c0010d2202740028dcf1bd1001600080050149001e2ec8006813f0014000807500e62ce40678b3a800f01945c2400580ca00046aa80050176068c0d3800721c60dd2002c065013a00041df8d55000e365c002801f0b7e125c0398079017a0f1c1e184d1013e1eaa067c607165d027604e8fe8814b01cc03b8b5b16ae181c5a8409f96fe08045a4409d800201cc03b9161042209f45a7409b8fde0b343f0409984fa) (q (ReplayFast.packedGroup 6 0xb2c5f1805112ba281c2d1406f808a17740378bcf02321324821406f808a1774087841500de0a8c598866e80df177441b405f846a02cc3d0404d8092006c02685dd035a017c392806f050a00ec02283231cc622cc03f807b014602b413881c1043a2ea43a5406f8e4a43b47cf828480bf01342ee8027054a012c01b84c9163101360248027054a006c026828d00be296401d8705011645a4586405f80de3db402f406f96620a14022810f0ca20bdc7cf405f93ae16fc17a8284809b006c0248027054a012c0378077000200ec253804d00f22f6c84b815b05e629643828c8d19ce341458a8c1718fe341c128808b00be06440fa83a91b4101e67318bdb00762fac382808b04662ea203bc02314b23e7a037c04b004e0a44037820103b23f2c20a85be80df009c0258291008a02bc0fd8725116638aa025c2850093009c152803b003609f402485bb0bba15540258705094e0a5c38c88090641012e0f584f3004e0a9402485dd0aaa09f401d801b094e012c44883dc8097006c2538e2d00f1012602483250096011c715404b83ce13ac023806f05463bcc057804a80df079c598804b8a4e16fa024c049004e006c0258047054a07c42ac81ac8097012486781e3159e19b2024c02704fa079c27884f303d601241b5811b018d0126275801b09e242140ff852309e6012403f80810162385a024c1e71ad619b2013c0270bba3d9c14f8b3104fe07f42ee803b0036452c024824f09ea335a024c36b0189009e01d801b004e0a7c14d85d904fe1554779835d01522e4a013c0270092155a013c027009317641508d9b0dcd009e02480270501012601d801b06ba381c35883e0803b000c5be401b809201dc00e82f1100a006c0378b31009501be00e82f1100a01bc03b8049013a02941a5801b0546026c28d9033227a445c21580b9140619b205cc2f121f20c8a04ec01b05e2201420b804721f1006e178806f100a006c008809d1d8a40c46ab80ab01761ac4151851b13862e2c193409d80de0bc4402809d014b02f43588347223902761788a930022006c1a584c9148a03fc0468f428093007417888050092414c04e842d1e9901262de801d05e20124818809d09920044079841d1489012600e8077024e012471182f10696132440280a5099216f407f9013131e09c43c040a5973a3b7c142404985e2201405880491abd01de03b801c813b3b1405d812a80ef0bc403b80ab01760ef45c58e0280df01bc26c809d042e0f12037cc9505e2201403780111656029456989c31c090296595801105e213442658243148a43ec7a1409d85e201de1a583491f560fcc7e5406f992a012e01280498cda43e200ec0490046008400e82fb002a19bc17e82ef069e02ac03790db06c2012403b8e2e809300040258049013a13b4052828b0512033c05c80a7017606040cd806f06960d8c57184ff099e09e45cd824515b618a407381f8819f012c024809d014a0a2c40280cf01ba3bd421940dd819e012c024809d014a2cc415283ff01ba15642c6828481cf2c3c1d38b1681bb012c024809d014a0a947a5827d0ab2155c015917f012a37345f18b9a819f012c024809d014a0a941a480bd00560b62052c805014a0d241a6833101762f8428b850b0d7d0296024804b054a027404d83470aad026e04d834a813b2c941b0409b9ac2145c216910080930124775408d8e7a13240f8404981ce18ec7148e0900960a9404d804907fe049c1db8fc922020b2c703809d04de00dc018c031011501260518e291c12012c1528049004a19bc216853b1c0e023404ec0270509012602580491c1209f4714809d01ce18ec03c40498136037431d8e291c12012c1528049004e381c880809d885a13447a6409b81d2039c06e80a70152028c31d8e291c12012c152880503fa145c28d851f227a0a24147873d222e41cc215809b22b230dc15b914304322d1444988e900060a5a04dc28f011b039c31d827d00f32b44045404b80f202344028e291c12012c598826503fa146c01291171a6244aa046c8051c5238240258b3104ca3d9c21682810d5209fa03cc28700f1012e744804b053901e61af8079011a154c1a6834b016207dc373408d86be20146b0850b0a2e415486e8f67034a10b4095407986be20142ab855909923f2428b8f5d20aa43741398b3115ca191c0468be280ef1764289855680eb43f44da407380e606c40d78a3280e7219c0d9888280e325d4186898280cb3fb449540618712149a02ec1e303fa083c32d404b885a44f2014cf230632012c087802907ee3102025ce8706321a7c588812300962a2c1ba8295038a2f8c1398c4c80530c6475a802900ba268c23f89aa80bb00a423d847108a20e3c18c810f188100a618c810f1d52045c3288f4f0632045c32880290b1a223a014ca1518c20c6475a837504fa26d42c081e5081a01841308c811996140c66d85931bfe19da002c5c51c21000600080050e160292002c09d000a19ec3c5807300ee014407b877e800b0174108800500e2396c73f83891ab600a4559827f1e860a3409083788053017400281e300ca0a0403883890a4e39fc72d82cb00021c2469286cf0136053414685bf09a21eac07f80750a66000407f80710712078c29385bf09a21eac2e584c103be00a46bf87f709061fd203ac00118de01d403c90af088e208204dc0650502) (ReplayFast.packedGroup 6 0x1c64d185c9003a0d4c0028e710e2a1a74388861d0e1619ec00181590aea34dc03880191cee169c2c5892b0116254c80382c5019208aa038c9a30b9234dc1828005045a01c204dc8f1059d01d62c3858900e901ce2bc857713bd0196186832b039d0016002899d00e60fc4032809d00a215d42e1899b12ea267c1e789f480e740d4039406580fa01ca00cc0651341001600281eb0b0a026c7468f430032045c16e409b80a2026c00e407380e6268a04dc0730136284c4d1409b80e600140f580a10136260a050c57714ea153452c409b800a30440508073013a171437186150e5a1b1404d854d122626d454f8e4d043e21ea04dc5851d1a0cb40808305181a103a002c0731346007450980ed013a0014488809b152e2a7410f8886800b00740768a13013a001406f88dd129e28bc10f8866800b019400e80ed013a00144ef88ef14ba15e45cb80a2800b019400e809d114615dc0768983000a1a74051c54d0a420b9c0d982a50bea220a050c81314ba11b447d407393a201cc04e8f1280e701cc50e409b8f5e27ea039c073014615d473887150d3a026c50d80a1122245d44434073813a3c4c051807309f2000458d890e80e70274789801d00e6178408481e903c6160c5cf8c55170e192a051cc6f121a026c50c8e710e2a1a7451a9175110901ce637809b1ce21c5434e807314322434554903b146901ce0518e710e2a1a7404d80a900e6417405289408153233c4858b051071029673887150d3a40ec49f40a3813a028446f8f12814315d451b409b8b92027405084db000639c400e87091a4a028c72d89c703420b2c16b82d5050a18840ef847b1a7215d404d8c950a8a28dc7bc8f5481470284738870b0cf6136c04e81830406028c05285f716a608947f689a0814b0284738870b013a067c7bf89fa8147077c08440a180a226742e4809518de077c4a9892b000603aa04ec953058e228a020c1eb0081026e08489e703d232542bd85731cb6084473f82cb0c4234a423d85870ada14040a6806b086e368a048c44b11e5020e04188d680d7000c310806b10fa2c747dc8a26811f074c08440819d160142014c029003901f6807801c80f309ac1ab4077811e024472d88f11cfe306c0a383768097091c06a804a80df1184371406b847601aa02ac055003900ee67681950af214dc7d9824704da0e9401d82d28003162429884c30aea39c42838ced0a6e19d46948711111a1bc430e867103863ecc1d180d50001006618b84cc802f052c8a28473203900261888009099217740018095003a31bc0f38a530a9200ac13e8bc9018e06e40c58375004a343c07d887d161a305c6a6812c8013002416584c90bba000c00e854900560a248318524801331bc04a8009003a152452981e7099217747e4801700323c8c0dc40198bc230fc3258f130d4a0ad415b8429003203f48a54009803a152452981e7099217742b987c1180a036c09e81b9004a3b2400480fd056e30aa00bcfc9003a00ac13e8a5303ce13242ee8477184219ac07e81b9002e2752036c05d00c101561318c0480771a3c01d404d8a92038a000c0010e81012e0008da4808f00040504045800218da01dc0010c7d00de0008680805700ac01b8549099217741a0851f20aa3c8c2c68a58806f15243ab811f099215242c08f2317ae13dc7648141086d00ae2a484c9035a17747918e1f0c5a410c14040278216296a00ec08500372c9400e802b1606007400d818f19d6009c152803704fa347c2ff860317a2390c2ac80951ed62f8a01bc285003a006c0c78027054a1564015801d0036063c67580371d1a13bc13984951c862c4c01d8133177100ae00e801b031e33ac01b8027054a00ac02382850ab23a342778273092a01145848b12808f063c675827d1a3e15645e88585012a2f8c022ce4315cd00ae00e801b031e33ac01382a506b200ac13e8d1f0ab22f442c2809517c62ba2015c359050a009c00e801b031e33ac01b82a5008a11dc33585590056155c8648e8d03de079c27784e90bba3f247e68495037234bc6cb4045804e007400d818f19d60a942ac855717a2432474681ef03ce13bc27485dd15d21cac5898055178a02da01bc01d003600dc03683dd19d500ee00e801b15ba3174631863b06aa319a01bc01d00360f745918cea804f007400d828716bd007600e85dd006e132458c8037003a006c2ee802700760a3c0f086da807713242ee8fc905021c947ae8415174e09fc32384f1192a2cc4138807c806f00742ee8027003600dc01d8047050601140799169082a16fc111866e808f011c01b403b8076011e15285588077011c2ee8725049e14240628fa7219e009201bc01d2222006c013803719ae0a3c2689084803b00742a9803b054a17cc55a403b80760a1400e802700960a4c192404b850200ee00e854f004e007414987251f3d0076025801d007609f452c403b89960074142802701f60a4c26d81e71d5619b200ec03b0096013400e8cd6809b006c15285f507ba0d72025c55709e21b9a024d0130509009e01382a5009a155c0268049004e0a942ee804b050a01bc88081fd0a1a01142ac823917d606e48218105002d01be1528285008a177459882890ab213240ee839f0e4a056c0bf404b8096006c0138049009a01bc73185dd0a5e0a9439291691f92025401587b90ae2056c7d3853b0b0e)))) (q (q (ReplayFast.packedGroup 6 0x137c76084c103d2078c00b80b50dc6001423689010ee621aa00bc8cb000601cc738870b0dd204240ef84df09823b0400581e903c600b42ee8af3029d002e00580b3093a005a005c00b002e39c438588af124d005e00d805b1ce21c5434e87110c3a1c2c0988017129e3b9c4a640178262014400e8353002e249c77f8d1b168e1b2c1d380d307a6094c0c386bd0f2a011200bc0171dce24a48938b4680b7005c025cf1b0171006e00d800b09b6012c06e8013021219a40ef81d500b601b42bd805e80db39c438586e90006170427283051d5201bc002405f802e15cc2be8bd50ad626ec2c3870680b7136c02d857b0121016e2e0800b000639c4386870b0dd2012c08481df09ca037c44e404b809622640258017112a017c44b404b9ce21c2c00b804b00b61acc235893d00bf39c438a869d059a2d1c028405b80da11ac494404b9ce21c2c00b894f08d6012c4dc90ad13a5012e001800b0591006e00180170016136c05989cd1282017c8c04017802e02cc00d805b009622f423689e08097005c059801b144617dc738870d0016170402580830009016e511846508b6119c00288b5009704dc174810d0226177c5da401b802e39c438a869d0e261b8400184db0166002c02d857b0aea023c05788c317b2218c3e88a6f1b1a39b47ab83a5032a006c02540af802e016c2ba80b313fd023e02d8575002e02cc4ff805b09b6218c02d808f000a39c438986e106122f52047c0170006002c26d8f8b15762f543ae886280b7000c005905e802f005c02d9027026236142e480ae80db136c005808e80b704c400b800b192a39c438580e3000a01b40cf8f7f00b501b600b806d192a038c002849d08ba117c4ed80d514c9038e0a58f8b14a2345c0bb82d502b62712057c5e30e1a136c4f3800b0b82001484c85e508ba25c2036c4db13ce0b9400bc0170bbe01b48548725192a282a036c06d000a39c438586c30016136c2e080af0dc615ec04887cf0816218a047c9e71e2501b600b907320f2130409c806d1ce21c2c33086e90006136c08481df09be17dc2bd87cf17aa218c048810301f1005e00b808f00db0fd423a84db0212077c03685dd1ce21c2c3748003005a0f9c75a408f802e136c06e808f0305037e182909915c2001200bce710e16037c2be8017129e05b435940df800639c4385800b09b622dc06f8ee710be22d430f89dc81bf1f3c82f40d5803a0d4c73887150d3a1c4430e8003129e2d1c77f8d1b0d96094c1d380d307a6061c35e87990089020e70e909913c1016e7e289f6802f002c2038e710e1605b484d400b80b6002c4de8e710e16000c7738a0880172604738870b0dd2000c02d85f909b6002c140828503be4594546867509be00b426085dd0b7e020c00b84048107000c738870b0dd217e40ef84df098241cc002801d0cea00b41a284e5060a16d464a86cf00b617ec041803901aa0adc15a81390286085422083a1016611fc4c28ee713c103562ee836c810700742fc81df0cea00b41a284db151a459464a8ddf0a56179c263400b992a0444085808304fa035401280e305160a340b9808301c60a34085805b04fa044464a8e710e161b0c2fd8377001623f406f800481c7042c64a811100b6020c13e80d5004a0404738870b0d8617ec7c5800517963c3c06fc94f058a3f144f540d5884a0a246014083822217e426d827f03be07c40ea81d10cd219d4110802d059617747d588bb1ece10b4695405b8bf2136c02d80031ce21c2c37486fb0105016e2e485f909b6037409880d50bc63aa485c870b060a016c08440dd803a059c0078f1b03e2042206ac5f909b6004c2f1870b0dd21bec084866903061a92067c4db098213443bc84de819315ec508409d88f223fc327802309b20272063cc6f1261001e239814b1d323e2c1258209000e122c0de903f11e103160a38211011218c42b682ed09a2096a05cc1151cc6408439d88e6816f3e6c36440af88c2208a056cceb06fa0212054c07d0275028e2de82ee813b074c14c40738aea302a036cf8f1c01019621282b8803303c4726400592a601b4152801d000a463c00c4005800a01b47f4810b054a007437385d914b600ac00cc99d00da001403280190dce07a42ec8fe902160014624858300a602641808631127d0066002806d09b6176436c86e71fd20a940888a4b00e609cc00c8e011bbe2e5486e8a2305960934162892a80cb01b426d8005059a0afc03285d90db20a94525807304e600645ca8a2304990196002806d0036021404e82a5130601942f88a2280cb01b40518fe902021b9c0ef82bf0b861c8430a86ed0d8a01944ba40a582f641dc11e40a389b615d48aa401b86a6006a050c5830422396c03b84e1047d027608a81cd07f24082039c57d0aea27ea038c07722c101b64d1806d00e231bc4ce407180da268c0388095133901c6036801900e2268c73887150d3a1c4430e870b0cf6000c0ef89531b9243bc16282cb143a089410182b5133a038450d4071934639c438a869d139627e43e489fb1b92132c04a8645137e002401680730a6d01b64d18e710e16000c002806d03be398c4c18ee712e901b626d89a31ce21c2c374806d183a455433a406d934639c4385800300e2209c55885dd09a216fc04e806d152e3b9c539409d946e1c5434e870b0cf600644fd8dc90afa43bc1628fef1435) (q (ReplayFast.packedGroup 6 0x740048001000e11fc016889f024a3704282870d0b0e3e341c38bd6805b0004003859512e201441e78394801328741c1800708ce3c4a000c007000225e42328009114e00b449789e709f900b6016800100120424001800703c607a472d82cb1e22264c62a90d4805b00042e480090212229c4bc87a70006001c2e08dc10e161c248818d25125e07a472d8e7f0596182c6ca8587000a053428040098006001c0008009000a00b402c8620805b11ec2408c011325002673887130dc200044bc800708fe2c0402840038012000c63785950d4a006e00e8007093a165443f812518de3192004c0030002250c0048001114e001c4bc84650b922ff48b1400980021e9c05c40038002000c4a18009057e255a004c007093a288c00d4003800e12745118c6f006e24f44908009006e000c01685f9000e39c438986e10e22187404a81e70016127449d8051079e2c047d9839508f600ec4a24037800600b463780370bf20b0449380511ce21c4c37087110c3a02540f3800b000e12741e78b011f660e5423d80c70077001481e8473105900de6378007093a288c50e8f12805b31bc003849d1446227c35288950013002400b40038002056400186a5058631bc4a140098af20142001c051000e0004004898718de172450e80030ef90026003849d1446002400dcbfd1e250026003849d1446002400bd05f0d460d6a004c577000225e46378a1c800f000400389a5012a31bc0ef800300a224b42e48001134a03ac4aa4007803a001c028809503ce07bc63785c11ce21c2c00b80090f1a248c49b8b870af20b044a7801b0dc5002673887150d3a1c4430e8003003a0144637802d006e00242a48a0d009a28742c38e531fa100de0638b07128900b673887091a4a1c4430e80032082162477f8920802f001c028809503ce07bc63782a7192a005c01b802d0bf239c4388861d1d1614dc16d87870076248a01bc08d0011005e00e8007012a079c0f78c95170e000c0288c6f002e248c4a785c91f8e006e234894c802f007404a81e703de32545c38e710e221874385867b000601440ef8c6f0996038432280091252031c7cb8926800f39c40288001002e229c23b87a712ae1c2c38487150d0e349434e800712860afc82e8dc9059a41040d5826916b20eec4d6858709a2160c5e680c300ae02941188976800f000400b88a708ee1e9c4ab801d003617ec162892f1712001c8ad81cd000a261c7598b1f1f8a040423d8993050a30640f183fd0ce5006e386870b0002005c45385c117fa25e484c86e3000a11a485c8986802f00042e4895701160b1c0d780031ce239948c087150e1a0b2c4a1869d056a0b9c13481590002170408489791b0e189c8c8892e801707bc04a40018016000400d85bd07ee0fd400b81090b06078c0228298802f005c0ef8036802f005c738800100161c2c37480030af6030427240379cc6000200dc0170af6000426d85e1000639c438586e9192604240ef84df1d82139426083051d6a006c76481c5107a1544629401b8002005c2bd80031ce21c2c3748c930212077c272830500c5005e00b853d0aea00dc08481df1ce21c2c37484df09820004005858300360fdc1fa8299057a011603f80608037005c2ba853d006e04240ef8e710e161ba427283050036232485d84590832000201bc01b0096000200dc0010bc2002c07f80170b06084400d8a25006e29a473887150c260b8c71988ec806f005c2e480368037173400d80378016160c0008b9f08ea08447cd8d5b1cfe00dc0c2807702fa01c40a382bd23223e3c3378bb6806f0004084812103be2fd469b401b8016160c00085e11cb6184c73f82cb1eea38cc1f88139201a001200bca2b0006000400580ff1b821c5434e801700360b346e48d9904d2161c5e680371e3e007405c8afd00d500de6e48269003a3c7c0b3401b942e005e0018001001603fc2c182111cb639fc1658d990b0e2f3472f856d0b7a005c5368f1114f5005e23a862e8003000c00b84930002005c49d85c90016160c73887091a4a1c2c3678e5b042239fc16581391a5218842c3847b179a15b41c38e4f000a061404f814d021207a41cc4001802e39c438586c30dd2000c00d800b0b062e7c00b8e710e123494388861d000600dc2fd85f708b21174002804511b228ac0008a290bba134460f8c2900b6083c7bd85871c920e3c4bb405b88f6002c73887110c3a1c2c3438003185221e4101820b041e09a43b48e771a8e459c30382b0808b002c2c18e710e2a1a743848d250e161a1c37480031eee41746e4870702a611ec0d582690b0e137c5e681df05d6042201bce710e16011415f819f100639c438387150d3a372412487091a4a3ddc1d9800b043641740688189006d01161538e710e12349438586cf001628ac000819f145223242ee84d122b616fc1f4805d01460504512800509060aa46bf401b84b20eac064401792e2005c00d800b192a01cc73887091a4a1c2c37480030141006e00d8303129d006e00b800b1ce21c2c2e0870d016a00148ad801d00e61ba400185831892006c27f8f511d820c140ef828515be095c1bb81dd1686056a00dc0171ce2170438680b5000a2624005915b1892006c56f883f00ba19ba00dce710e161ba4001800b03be078c06781b90bba262200bc0731ce21c2c374870d0006002c2e0810903be) (ReplayFast.packedGroup 6 0x4c003801b0c06008c8ac811107ae167c004808f04e600e4642808115d62eac0cc808b025e2f9a011c01b0c06002400d80070c06007c00a800f0026002c02f80010afa170c8ac83d70b3e361404781df203a06ac09c80a70bfa008c34e83ed05ce253a011c5fd0e461a7433f86d50dc20b9c115844500e201ac1cb8c7a803f008c00d8c95006a005c00f81f1178a0a147318101004900d664a80230036001c3018009011e09cc01a80cb0f6a32140408cb4806b006c003808f0016017c000857d0b8619a415a82cb200200da011c0070016017c000857d014a130c01a81df21ae029c594401f803e008c26c800c806b006c0038c95050a09fc7318101021631b41bb8c0315020094301800921ae15440478273190a020465d4025800e002c02f80010afa005c0168083014e39ca005ca230036018c0cb800a800f00946c18007006a051c64a84770bfe006c00e8053091a25cc1ed809a804b11dc003801d004a00d40a180590bfe006c029807f0975014e64a8477037e05a404d828507b22a346a684b706520312012c007006a051c0a18139192a01642ff80010036398c08a808b003a41b40ef8a8d0176202409181670b760ebc62d806904260b2c0df8067216214b40524007802e2e7c0128035008e04e40a3845f000e45640298569001a161c7288dbf0089001e00e801b173e00d40a3800708ee005c04f8a8d037e12546a6832901360d0c1c24025806a0e1c02c805f000215f42e18139015a00b40538024815b2e7c0a380078036398c08a8d83003a2a340038808804b117469f400d804a085c5d9856f0782003204fc1610cd2014c5d982b50ade099c8a383c1225e0bfc0064035992a016423b801b02ee0aec621809f0c0a00d42588ad522ce3d1c0558e3701620bba01ac01b013e02b423b82bb18860adc12f8177192a12f40df81bd006a02c626b8976806b006c15d8c43016200d415b8177192a09fc00e89771a960a3477d8725068502b623b84950f2d027e23b82bb056e17fc04f8e0d096e12ec31583d90039027e15d85ff056e097c64a84770036027c0de84af078600d464a82b70576097c00d81770bfe027c0de83c3095e11dc0df8fcd016a16ec2d88b210e3e02b205ac55f0b7e0a34882409f88ee05ec0bc916701b1016623b801b0013027c02c8177192a002415d40a7858a00da03fc9731c6d01ee0068b988017027c005891d08f2027c02c817710d23f3202fc01b0075005e04f8016806b057c32080ac802f325403d8605002e017c0bb8059006a01fc15b82bb004a097c5ae403580f6029c02c817700360014258817b02f2459c01a864d004a03cc84680cc814f16f421f80c680bf02d406180c8802f01ec02f80170186032406383c7180d017e10a82ba802f01ec02c817700be05ec0bc91670c9a009415d801700fe03cc0d480c70116035c2b39043051a434a02fc07b00be03240ce8dec80bf01ec02c817700be029c05f864d004a386400b807f0ace3d3424c40bfa03a456202fc0bf03360ada02cc0850182031a00dc05908ee325473f81471cb6006c2c180cf05aa017c8c88d4702c201ce1bb8bbb0bba000a033c073205e019a067c583192a03bc8b040c5878602b202cc05900f60b4202cce7f00b211fc06286d50e66396c3cf82cb0b0e183a062c13908860e1c2c180c48193027c03d80c8817711d447f81d1004902c605d80ab01621a9a034c475084212fc25d80692199018e22d845f00c5001622980048193115400240c788ae0012061c38d000903061c78004816b122c00240a3829a001204fc14b00090216200800480ff100c002407b88e6001203bc3fb00090196051867280bf01ec03b40338206022a00cc09f016a21b405a807f013e0fd40198e3d0912006454c827b1e8900ce023807f0032017c05a809f07ea2a6404280a508da00cc51c87010d5e0194182816280cb0fd454c91848033029400084c3013e02d403f845900be16240618065010a272400c406587ea03041658eb508620c4c03240c380be000405a809f07ea029403f88091d6a0c1447b8f3b08f60f2430b862480332a1c00080a5010a081c00c40c197ea18d202fc05f08da019a05ac06108d600b2059c5210115000600089b080eb000403a4029800200a2057c00111d1029600089b48143000451d409f800223e204ec00111a5025e00089ec812b00045f240918002158a047c00117c502360008a0481070004548408180022a8203fc0011f3101ce0008aa680e3000451e406f80022902036c00113d101ae0008a2c80cf00045444063800229f2030c0011159017e000891e80b700044624059800226aa02bc0010f71013600089f0809700044a44047800225fa022c001133100ee0008934806f00044ae403380022422016c0011319006e1598ed4802f40f4002400b87ea0012004cc4312ed001e071809d0809000e2df8c1b0c62419c31882111d4500060008c6f00060a9c003801b1ce21c2c38487130d861b3c69286e10012001423f81cb15562934705839521ce3a7c3108659031a0eb41c9825301a61e540234009800e006c2318001012a0024001802d0ec6225444e857f002e0b1400e800b0d4200cc4508d911152132c01b8065062a0cfc0ba403785960202016c65d1e46019a00dc001012a000c64a802d000a025c0008009113e260400d402d8006))) (q (q (ReplayFast.packedGroup 5 0x3e000801d001e03b40544011800201440038011134a002437381df216201f44d340118002001c4aa8051003a00240a880ed04e624b47ea8a2315963b72006c9592162255a004c00100fa000416585d9053e0a7400081d700120074003813b001e37dc09381290dce17fc300912b1df2074477981bb1fd202f40218d7b02b6019411e8f5902de37b2004c001003a1764015918f01da09fc7f480270391001e81a80008007120c23f89908003002401480030002001c0aa80088003000c04880008007004c0048f1b0005000604b80010b8600642fe869d001a016c00880368007000c05c400d806e000400a800c802700dc00180610096027404880010b8600642fe869d0025005604680970002023c03082cb0b860b340258047056a080c1134011811e02ca006c0510032170c76e803680172ec408e8af680130144016800900c200dc00480190066002c001800d0b8a3b7401d400d85960adc09c8009003200442e2847d0115002e00888190d2a0284163810705c10026004805f006e002c15f804a8017005400680370012017c0288011005a011c8ad801d0b8a1b8c391872d0d8e012c02b9041014a3044000830d1ada002c022400d806e002402f8011009a01b4057808f0b8a40e2005d12f00ba1ed2004c03700a200240058581009e005476e82cd00950026004805100960b140088b070d2a1a1c00a86e30b5216b403c800d0559005602384690059004e8ba808a802301442bb80468007006c73f800322c2004407a804300250046001919104223e6c3a78e5b059639fc6ad85830082006c140828d1a8e2e845cc81ed0b7e13442a890d70061000e00180110501004e73f82111f36356c2c18b9f06ee02245dd81ed225d004673f82111f36160c5cf80f5007a01ca001ce7f04223e6c2c18b9f0036000c00880210146024c055807a8007084472d828d0b06000c1bb803f016d003e007801301da0072009c029001f0fcc07f85df001e045c009810f1e9a015c1bb40139c021b9a007c5df01fe0fcc0248e84801b080c03a400b80121604003400980be029c02f8095001200b42e2801708ba002c15b82cb00be001c00d8b9f001a023c6a1400d80de15e438d8eef1a4a254467480550149002e00b8009005a11742e2801b000e017c09c800d0016394400e831501b613ec052808f03be003c1628bbf00a1003e037915312a100360a38b9f0326001a005c147002e2e7c0038fe50019002601480078012005c00f80070016017c000857d0b86006c8ac81df001e00b41f6808f014e34d410182b505760b2c09c8d431fce11fc038400f8012001c3098e328013007c00a8011001e) (ReplayFast.packedGroup 2 0x142d78086801728c44c340038002004c37382810086042c080808b003a17640038a5b0ffa4194015854b1af600bc19d80990cde19b41a0808506fe321400181c718be002a009c00100fa004c0008f5d001e17bc2ff8b410d2e04ea009c001001e00742ec8013002a463c51f4015801e138a009c07d0001)) (q (ReplayFast.packedGroup 1 0x7400185f30a96004c373800901160044007805103be284c0058cbd1b360a840038df7222618041408101001a06dc6278a9b2102039411b8bf900ee) (ReplayFast.packedGroup 0 0x415280010bb2))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok23311 : (runProg 6 (evenMask 217) (s23311,get4 s23311 0) p23311).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.H2 := by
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
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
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
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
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
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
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
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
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
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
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
  have Z758 := (m.sepC 15 (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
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
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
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
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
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
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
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
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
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
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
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
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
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
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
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
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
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
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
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
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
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
  have Z2516 := (m.upC 48 0 [49, 56, 16] (by decide))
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
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2640 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2648 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2652 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2657 := (m.upC 50 1 [54, 58, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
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
  have Z2687 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2746 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2751 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2752 := (m.upC 52 1 [53, 48, 20] (by decide))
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
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2864 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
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
  have Z2936 := (m.upC 56 0 [57, 40] (by decide))
  have Z2937 := (m.upC 56 0 [57, 24] (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2946 := (m.upC 56 0 [48, 24] (by decide))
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
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3032 := (m.upC 58 0 [56, 50, 42] (by decide))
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
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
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
  have Z3380 := (m.bitC 5 5 (by decide))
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
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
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
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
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
  have Z3975 := (m.poolC true [11, 13] [4] 0 0 (by decide))
  have Z3978 := (m.poolC true [11, 19] [2] 1 0 (by decide))
  have Z3980 := (m.poolC true [11, 19] [4] 0 1 (by decide))
  have Z3983 := (m.poolC true [11, 21] [4] 0 0 (by decide))
  have Z3984 := (m.poolC true [11, 21] [4] 0 1 (by decide))
  have Z3999 := (m.poolC true [11, 31] [4] 0 0 (by decide))
  have Z4006 := (m.poolC true [11, 37] [2] 1 0 (by decide))
  have Z4007 := (m.poolC true [11, 37] [4] 0 0 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4011 := (m.poolC true [11, 41] [4] 0 0 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4023 := (m.poolC true [11, 47] [4] 0 0 (by decide))
  have Z4027 := (m.poolC true [11, 49] [4] 0 0 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4039 := (m.poolC true [11, 55] [4] 0 0 (by decide))
  have Z4051 := (m.poolC true [13, 19] [4] 0 0 (by decide))
  have Z4052 := (m.poolC true [13, 19] [4] 0 1 (by decide))
  have Z4055 := (m.poolC true [13, 21] [4] 0 0 (by decide))
  have Z4067 := (m.poolC true [13, 28] [4] 0 0 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4079 := (m.poolC true [13, 37] [4] 0 0 (by decide))
  have Z4080 := (m.poolC true [13, 37] [4] 0 1 (by decide))
  have Z4083 := (m.poolC true [13, 41] [4] 0 0 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4087 := (m.poolC true [13, 42] [4] 0 0 (by decide))
  have Z4091 := (m.poolC true [13, 44] [4] 0 0 (by decide))
  have Z4100 := (m.poolC true [13, 49] [4] 0 1 (by decide))
  have Z4111 := (m.poolC true [13, 55] [4] 0 0 (by decide))
  have Z4122 := (m.poolC true [19, 21] [2] 1 0 (by decide))
  have Z4123 := (m.poolC true [19, 21] [4] 0 0 (by decide))
  have Z4124 := (m.poolC true [19, 21] [4] 0 1 (by decide))
  have Z4134 := (m.poolC true [19, 28] [2] 1 0 (by decide))
  have Z4135 := (m.poolC true [19, 28] [4] 0 0 (by decide))
  have Z4137 := (m.poolC true [19, 31] [2] 0 0 (by decide))
  have Z4138 := (m.poolC true [19, 31] [2] 1 0 (by decide))
  have Z4139 := (m.poolC true [19, 31] [4] 0 0 (by decide))
  have Z4140 := (m.poolC true [19, 31] [4] 0 1 (by decide))
  have Z4142 := (m.poolC true [19, 35] [2] 1 0 (by decide))
  have Z4143 := (m.poolC true [19, 35] [4] 0 0 (by decide))
  have Z4144 := (m.poolC true [19, 35] [4] 0 1 (by decide))
  have Z4145 := (m.poolC true [19, 37] [2] 0 0 (by decide))
  have Z4146 := (m.poolC true [19, 37] [2] 1 0 (by decide))
  have Z4149 := (m.poolC true [19, 41] [2] 0 0 (by decide))
  have Z4150 := (m.poolC true [19, 41] [2] 1 0 (by decide))
  have Z4151 := (m.poolC true [19, 41] [4] 0 0 (by decide))
  have Z4154 := (m.poolC true [19, 42] [2] 1 0 (by decide))
  have Z4162 := (m.poolC true [19, 47] [2] 1 0 (by decide))
  have Z4163 := (m.poolC true [19, 47] [4] 0 0 (by decide))
  have Z4166 := (m.poolC true [19, 49] [2] 1 0 (by decide))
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
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4211 := (m.poolC true [21, 37] [4] 0 0 (by decide))
  have Z4212 := (m.poolC true [21, 37] [4] 0 1 (by decide))
  have Z4215 := (m.poolC true [21, 41] [4] 0 0 (by decide))
  have Z4219 := (m.poolC true [21, 42] [4] 0 0 (by decide))
  have Z4223 := (m.poolC true [21, 44] [4] 0 0 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4232 := (m.poolC true [21, 49] [4] 0 1 (by decide))
  have Z4241 := (m.poolC true [21, 55] [2] 0 0 (by decide))
  have Z4243 := (m.poolC true [21, 55] [4] 0 0 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4379 := (m.poolC true [28, 37] [4] 0 0 (by decide))
  have Z4383 := (m.poolC true [28, 41] [4] 0 0 (by decide))
  have Z4387 := (m.poolC true [28, 42] [4] 0 0 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4411 := (m.poolC true [28, 55] [4] 0 0 (by decide))
  have Z4427 := (m.poolC true [31, 37] [4] 0 0 (by decide))
  have Z4431 := (m.poolC true [31, 41] [4] 0 0 (by decide))
  have Z4435 := (m.poolC true [31, 42] [4] 0 0 (by decide))
  have Z4439 := (m.poolC true [31, 44] [4] 0 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4447 := (m.poolC true [31, 49] [4] 0 0 (by decide))
  have Z4459 := (m.poolC true [31, 55] [4] 0 0 (by decide))
  have Z4515 := (m.poolC true [37, 41] [4] 0 0 (by decide))
  have Z4518 := (m.poolC true [37, 42] [2] 1 0 (by decide))
  have Z4519 := (m.poolC true [37, 42] [4] 0 0 (by decide))
  have Z4523 := (m.poolC true [37, 44] [4] 0 0 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4527 := (m.poolC true [37, 47] [4] 0 0 (by decide))
  have Z4528 := (m.poolC true [37, 47] [4] 0 1 (by decide))
  have Z4531 := (m.poolC true [37, 49] [4] 0 0 (by decide))
  have Z4532 := (m.poolC true [37, 49] [4] 0 1 (by decide))
  have Z4541 := (m.poolC true [37, 55] [2] 0 0 (by decide))
  have Z4542 := (m.poolC true [37, 55] [2] 1 0 (by decide))
  have Z4543 := (m.poolC true [37, 55] [4] 0 0 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4555 := (m.poolC true [41, 42] [4] 0 0 (by decide))
  have Z4559 := (m.poolC true [41, 44] [4] 0 0 (by decide))
  have Z4567 := (m.poolC true [41, 49] [4] 0 0 (by decide))
  have Z4579 := (m.poolC true [41, 55] [4] 0 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4595 := (m.poolC true [42, 47] [4] 0 0 (by decide))
  have Z4599 := (m.poolC true [42, 49] [4] 0 0 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4611 := (m.poolC true [42, 55] [4] 0 0 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4628 := (m.poolC true [44, 49] [4] 0 1 (by decide))
  have Z4639 := (m.poolC true [44, 55] [4] 0 0 (by decide))
  have Z4640 := (m.poolC true [44, 55] [4] 0 1 (by decide))
  have Z4651 := (m.poolC true [47, 49] [4] 0 0 (by decide))
  have Z4663 := (m.poolC true [47, 55] [4] 0 0 (by decide))
  have Z4674 := (m.poolC true [49, 50] [2] 1 0 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4698 := (m.poolC true [50, 55] [2] 1 0 (by decide))
  have Z4733 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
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
  have Z4773 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [11, 31, 50] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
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
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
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
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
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
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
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
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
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
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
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
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z6057 := (m.poolC false [5, 23] [57] 0 0 (by decide))
  have Z6145 := (m.poolC false [9, 36] [57] 0 0 (by decide))
  have Z6209 := (m.poolC false [10, 36] [57] 0 0 (by decide))
  have Z6325 := (m.poolC false [15, 36] [57] 0 0 (by decide))
  have Z6333 := (m.poolC false [15, 43] [57] 0 0 (by decide))
  have Z6357 := (m.poolC false [17, 23] [57] 0 0 (by decide))
  have Z6493 := (m.poolC false [23, 27] [57] 0 0 (by decide))
  have Z6673 := (m.poolC false [39, 43] [57] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 23, 46] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 18, 46] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 20, 46] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 30, 46] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 36, 46] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 43, 54] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 46, 51] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 46, 54] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 23, 46] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 43, 54] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [10, 12, 23] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 43] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 54] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [10, 23, 30] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 23, 54] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 36] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 54] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 36, 43] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [10, 39, 54] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 20, 43] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 23, 27] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [12, 23, 34] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 23, 43] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 36, 43] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 39, 43] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 43, 54] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 46, 54] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 20, 23] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 36] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 36, 43] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [20, 34, 43] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [23, 34, 36] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [23, 36, 43] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [23, 46, 51] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 46, 54] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 36, 43] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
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
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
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
  have u27 := (R u91 Z1341 91)
  have u53 := (R u117 Z2719 117)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u122 := (R u126 (R u121 (R u90 Z2998 90) 121) 126)
  have u61 := (R u63 (R u62 (R u57 Z3125 57) 62) 63)
  have u125 := (R u126 (R u121 (R u117 Z3155 117) 121) 126)
  have good : Claims4 f s23311 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),(R Z4532 u102 102),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R Z966 u84 84),Z5298,(R Z966 u84 84),(R Z966 u84 84)⟩,⟨(R u121 Z2126 121),Z7265,(R u121 Z2126 121),(R u121 Z2126 121)⟩,(R u126 Z3202 126)⟩,⟨⟨(R u71 (R u65 Z233 65) 71),(R Z4874 u76 76),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R (R (R u90 (R Z1337 u89 89) 90) u94 94) u122 122),(R (R Z5740 u102 102) u120 120),(R (R (R u90 (R Z1337 u89 89) 90) u94 94) u122 122),(R (R (R u90 (R Z1337 u89 89) 90) u94 94) u122 122)⟩,⟨(R u63 Z2407 63),(R (R (R Z7593 u28 28) u44 44) u108 108),(R u63 Z2407 63),(R u63 Z2407 63)⟩,Z3545⟩,⟨⟨Z440,Z5016,Z440,Z440⟩,⟨(R u65 Z1704 65),Z6858,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2619,Z7825,Z2619,Z2619⟩,Z3828⟩,⟨⟨Z705,(R (R Z5148 u20 20) u84 84),Z705,Z705⟩,⟨(R Z1868 u108 108),(R (R Z7027 u44 44) u108 108),(R Z1868 u108 108),(R Z1868 u108 108)⟩,(R u126 (R u117 Z2803 117) 126),(R (R Z4124 u20 20) u84 84)⟩⟩,⟨⟨⟨(R u65 Z32 65),Z4627,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1082,(R Z5596 u96 96),Z1082,Z1082⟩,⟨(R (R Z2188 u108 108) u122 122),Z7332,(R (R Z2188 u108 108) u122 122),(R (R Z2188 u108 108) u122 122)⟩,Z3341⟩,⟨⟨(R u7 Z317 7),(R (R Z4912 u20 20) u84 84),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R u91 (R Z1391 u89 89) 91),Z5800,(R u91 (R Z1391 u89 89) 91),(R u91 (R Z1391 u89 89) 91)⟩,⟨(R (R Z2475 u44 44) u64 64),(R Z7689 u28 28),(R (R Z2475 u44 44) u64 64),(R (R Z2475 u44 44) u64 64)⟩,Z3635⟩,⟨⟨(R Z514 u27 27),(R (R Z5059 u20 20) u84 84),(R Z514 u27 27),(R Z514 u27 27)⟩,⟨(R Z1759 u102 102),(R Z6907 u28 28),(R Z1759 u102 102),(R Z1759 u102 102)⟩,Z2659,Z3876⟩,⟨⟨(R u71 Z745 71),(R (R (R Z5169 u20 20) u84 84) u120 120),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R u7 Z1981 7),Z7075,(R u7 Z1981 7),(R u7 Z1981 7)⟩,(R Z2899 u64 64),(R (R Z4162 u20 20) u84 84)⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z4749 u76 76),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R Z1128 u94 94),(R (R Z5650 u96 96) u120 120),(R Z1128 u94 94),(R Z1128 u94 94)⟩,⟨(R Z2318 u61 61),(R (R Z7393 u44 44) u108 108),(R Z2318 u61 61),(R Z2318 u61 61)⟩,Z3390⟩,⟨⟨Z334,Z4932,Z334,Z334⟩,⟨(R u62 Z1509 62),Z6145,(R u62 Z1509 62),(R u62 Z1509 62)⟩,⟨Z2507,(R Z7743 u28 28),Z2507,Z2507⟩,Z3696⟩,⟨⟨Z625,(R (R Z5108 u20 20) u84 84),Z625,Z625⟩,⟨Z1794,Z6941,Z1794,Z1794⟩,Z2680,Z3967⟩,⟨⟨(R (R Z805 u76 76) u96 96),Z5233,(R (R Z805 u76 76) u96 96),(R (R Z805 u76 76) u96 96)⟩,⟨(R u71 Z2019 71),Z7155,(R u71 Z2019 71),(R u71 Z2019 71)⟩,(R u62 (R u57 Z2966 57) 62),(R Z4212 u102 102)⟩⟩,⟨⟨⟨(R Z162 u20 20),(R Z4777 u76 76),(R Z162 u20 20),(R Z162 u20 20)⟩,⟨(R u71 Z1171 71),(R Z5711 u102 102),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R u62 Z2358 62),Z7469,(R u62 Z2358 62),(R u62 Z2358 62)⟩,Z3452⟩,⟨⟨(R u71 Z366 71),(R Z4985 u96 96),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R (R Z1629 u28 28) u64 64),(R (R Z6802 u44 44) u108 108),(R (R Z1629 u28 28) u64 64),(R (R Z1629 u28 28) u64 64)⟩,⟨Z2584,Z7780,Z2584,Z2584⟩,Z3762⟩,⟨⟨Z663,(R (R Z5128 u20 20) u84 84),Z663,Z663⟩,⟨Z1830,(R (R Z6988 u44 44) u108 108),Z1830,Z1830⟩,(R u117 Z2755 117),(R (R Z4051 u20 20) u84 84)⟩,⟨⟨(R Z887 u20 20),(R Z5261 u102 102),(R Z887 u20 20),(R Z887 u20 20)⟩,⟨(R (R Z2079 u102 102) u120 120),Z7239,(R (R Z2079 u102 102) u120 120),(R (R Z2079 u102 102) u120 120)⟩,Z3071,(R Z4411 u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z4554,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z1051,(R (R Z5510 u96 96) u102 102),Z1051,Z1051⟩,⟨(R Z2157 u44 44),Z7273,(R Z2157 u44 44),(R Z2157 u44 44)⟩,(R (R u63 (R Z3232 u61 61) 63) u64 64)⟩,⟨⟨Z269,(R Z4881 u76 76),Z269,Z269⟩,⟨(R u91 Z1372 91),(R (R Z5750 u102 102) u120 120),(R u91 Z1372 91),(R u91 Z1372 91)⟩,⟨Z2428,(R (R Z7623 u44 44) u108 108),Z2428,Z2428⟩,Z3594⟩,⟨⟨(R Z464 u26 26),Z5027,(R Z464 u26 26),(R Z464 u26 26)⟩,⟨Z1724,(R (R Z6865 u44 44) u108 108),Z1724,Z1724⟩,⟨Z2640,(R (R Z7843 u44 44) u108 108),Z2640,Z2640⟩,Z3858⟩,⟨⟨(R u7 Z714 7),(R (R Z5152 u20 20) u84 84),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨Z1893,(R (R Z7031 u44 44) u108 108),Z1893,Z1893⟩,(R u63 Z2830 63),(R (R (R Z4138 u20 20) u84 84) u96 96)⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4651,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1101,(R (R Z5603 u96 96) u102 102),Z1101,Z1101⟩,⟨(R Z2212 u44 44),Z7346,(R Z2212 u44 44),(R Z2212 u44 44)⟩,Z3357⟩,⟨⟨(R u71 Z321 71),(R (R Z4916 u20 20) u84 84),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨Z1450,Z5817,Z1450,Z1450⟩,⟨(R (R Z2480 u44 44) u64 64),(R (R Z7708 u44 44) u108 108),(R (R Z2480 u44 44) u64 64),(R (R Z2480 u44 44) u64 64)⟩,Z3645⟩,⟨⟨(R u91 Z538 91),(R (R Z5063 u20 20) u84 84),(R u91 Z538 91),(R u91 Z538 91)⟩,⟨(R Z1763 u102 102),(R (R Z6913 u44 44) u108 108),(R Z1763 u102 102),(R Z1763 u102 102)⟩,Z2663,Z3880⟩,⟨⟨(R u71 Z751 71),(R (R (R Z5175 u20 20) u84 84) u120 120),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨(R u7 Z1990 7),(R (R Z7124 u44 44) u108 108),(R u7 Z1990 7),(R u7 Z1990 7)⟩,(R u57 Z2933 57),(R (R Z4170 u20 20) u84 84)⟩⟩,⟨⟨⟨Z87,(R (R (R Z4756 u20 20) u76 76) u84 84),Z87,Z87⟩,⟨(R u7 Z1139 7),Z5672,(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨Z2330,Z7439,Z2330,Z2330⟩,Z3424⟩,⟨⟨(R u7 Z338 7),(R Z4968 u102 102),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R u62 Z1520 62),Z6357,(R u62 Z1520 62),(R u62 Z1520 62)⟩,⟨(R u121 Z2535 121),(R (R (R Z7750 u28 28) u44 44) u108 108),(R u121 Z2535 121),(R u121 Z2535 121)⟩,Z3716⟩,⟨⟨Z632,(R (R Z5113 u20 20) u84 84),Z632,Z632⟩,⟨Z1813,Z6965,Z1813,Z1813⟩,Z2695,(R Z3983 u76 76)⟩,⟨⟨(R (R Z810 u76 76) u96 96),(R Z5238 u96 96),(R (R Z810 u76 76) u96 96),(R (R Z810 u76 76) u96 96)⟩,⟨Z2030,(R (R Z7168 u44 44) u108 108),Z2030,Z2030⟩,(R u63 (R u57 Z3019 57) 63),Z4224⟩⟩,⟨⟨⟨(R Z189 u76 76),(R (R Z4832 u76 76) u96 96),(R Z189 u76 76),(R Z189 u76 76)⟩,⟨Z1182,(R Z5718 u102 102),Z1182,Z1182⟩,⟨(R u62 Z2365 62),Z7481,(R u62 Z2365 62),(R u62 Z2365 62)⟩,Z3469⟩,⟨⟨(R u71 Z370 71),Z5000,(R u71 Z370 71),(R u71 Z370 71)⟩,⟨Z1659,(R (R Z6835 u44 44) u108 108),Z1659,Z1659⟩,⟨Z2590,Z7798,Z2590,Z2590⟩,Z3776⟩,⟨⟨Z679,(R (R Z5132 u20 20) u84 84),Z679,Z679⟩,⟨(R Z1839 u44 44),(R Z6995 u28 28),(R Z1839 u44 44),(R Z1839 u44 44)⟩,(R (R u117 Z2766 117) u125 125),Z4068⟩,⟨⟨(R u90 Z907 90),(R Z5266 u102 102),(R u90 Z907 90),(R u90 Z907 90)⟩,⟨Z2083,Z7246,Z2083,Z2083⟩,Z3102,(R Z4439 u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z4579 u120 120),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u117 Z1058 117),(R Z5519 u96 96),(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨(R Z2162 u44 44),(R (R Z7283 u44 44) u108 108),(R Z2162 u44 44),(R Z2162 u44 44)⟩,(R u126 Z3302 126)⟩,⟨⟨Z290,(R Z4887 u76 76),Z290,Z290⟩,⟨(R u91 Z1376 91),Z5759,(R u91 Z1376 91),(R u91 Z1376 91)⟩,⟨(R Z2448 u127 127),(R (R Z7639 u44 44) u108 108),(R Z2448 u127 127),(R Z2448 u127 127)⟩,Z3613⟩,⟨⟨(R u90 Z483 90),(R Z5033 u120 120),(R u90 Z483 90),(R u90 Z483 90)⟩,⟨Z1734,Z6876,Z1734,Z1734⟩,⟨Z2646,(R (R Z7850 u44 44) u108 108),Z2646,Z2646⟩,Z3862⟩,⟨⟨(R u7 Z722 7),(R (R Z5158 u20 20) u84 84),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R Z1919 u102 102),Z7035,(R Z1919 u102 102),(R Z1919 u102 102)⟩,(R u117 Z2864 117),(R (R Z4143 u20 20) u84 84)⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z4698 u120 120),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1108,(R Z5619 u96 96),Z1108,Z1108⟩,⟨(R Z2237 u108 108),(R (R (R Z7358 u28 28) u44 44) u108 108),(R Z2237 u108 108),(R Z2237 u108 108)⟩,Z3376⟩,⟨⟨(R u71 Z326 71),(R Z4924 u96 96),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R Z1471 u61 61),(R Z5829 u120 120),(R Z1471 u61 61),(R Z1471 u61 61)⟩,⟨Z2490,(R (R Z7719 u44 44) u108 108),Z2490,Z2490⟩,Z3665⟩,⟨⟨Z551,(R (R Z5068 u20 20) u84 84),Z551,Z551⟩,⟨Z1771,Z6925,Z1771,Z1771⟩,Z2667,Z3884⟩,⟨⟨Z771,(R (R Z5181 u20 20) u84 84),Z771,Z771⟩,⟨(R u7 Z1996 7),(R Z7134 u28 28),(R u7 Z1996 7),(R u7 Z1996 7)⟩,(R u57 Z2940 57),(R (R (R Z4179 u20 20) u84 84) u120 120)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R (R (R Z4760 u20 20) u76 76) u84 84),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u7 Z1146 7),Z5693,(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R Z2342 u125 125),(R Z7450 u28 28),(R Z2342 u125 125),(R Z2342 u125 125)⟩,Z3430⟩,⟨⟨(R u7 Z342 7),Z4973,(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R u63 Z1563 63),(R (R Z6744 u44 44) u108 108),(R u63 Z1563 63),(R u63 Z1563 63)⟩,⟨(R u121 (R u117 Z2544 117) 121),(R (R (R Z7759 u28 28) u44 44) u108 108),(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,Z3737⟩,⟨⟨Z647,(R (R (R Z5118 u20 20) u84 84) u96 96),Z647,Z647⟩,⟨Z1817,Z6973,Z1817,Z1817⟩,(R (R Z2714 u84 84) u120 120),(R (R Z4007 u76 76) u102 102)⟩,⟨⟨(R u65 Z840 65),(R Z5242 u96 96),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z2047,Z7179,Z2047,Z2047⟩,(R u63 (R u57 Z3030 57) 63),(R Z4241 u120 120)⟩⟩,⟨⟨⟨Z194,(R (R Z4838 u76 76) u102 102),Z194,Z194⟩,⟨(R (R Z1229 u84 84) u96 96),(R Z5727 u102 102),(R (R Z1229 u84 84) u96 96),(R (R Z1229 u84 84) u96 96)⟩,⟨(R u126 Z2380 126),(R (R Z7485 u44 44) u108 108),(R u126 Z2380 126),(R u126 Z2380 126)⟩,Z3501⟩,⟨⟨(R u1 Z398 1),(R Z5005 u102 102),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u65 Z1689 65),(R Z6841 u28 28),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2602,(R (R Z7808 u44 44) u108 108),Z2602,Z2602⟩,Z3784⟩,⟨⟨Z687,(R (R (R Z5138 u20 20) u84 84) u102 102),Z687,Z687⟩,⟨Z1850,(R (R Z7005 u44 44) u108 108),Z1850,Z1850⟩,(R (R u117 Z2771 117) u125 125),Z4083⟩,⟨⟨(R Z913 u84 84),Z5275,(R Z913 u84 84),(R Z913 u84 84)⟩,⟨(R u57 Z2099 57),(R Z7255 u28 28),(R u57 Z2099 57),(R u57 Z2099 57)⟩,(R (R Z3120 u108 108) u122 122),(R Z4515 u102 102)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4602,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1070,Z5560,Z1070,Z1070⟩,⟨(R (R Z2183 u108 108) u122 122),(R (R Z7289 u44 44) u108 108),(R (R Z2183 u108 108) u122 122),(R (R Z2183 u108 108) u122 122)⟩,Z3328⟩,⟨⟨(R u7 Z302 7),(R (R (R Z4908 u20 20) u84 84) u96 96),(R u7 Z302 7),(R u7 Z302 7)⟩,⟨(R u91 Z1387 91),(R Z5776 u120 120),(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨(R Z2452 u127 127),Z7667,(R Z2452 u127 127),(R Z2452 u127 127)⟩,Z3617⟩,⟨⟨(R Z488 u76 76),Z5040,(R Z488 u76 76),(R Z488 u76 76)⟩,⟨Z1752,Z6892,Z1752,Z1752⟩,Z2652,Z3868⟩,⟨⟨(R u71 Z736 71),(R (R Z5163 u20 20) u84 84),(R u71 Z736 71),(R u71 Z736 71)⟩,⟨Z1931,Z7059,Z1931,Z1931⟩,Z2888,(R (R Z4149 u20 20) u84 84)⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z4743 u76 76),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R Z1123 u94 94),(R Z5632 u96 96),(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨Z2241,(R (R Z7384 u44 44) u108 108),Z2241,Z2241⟩,Z3384⟩,⟨⟨(R u71 Z330 71),Z4928,(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R (R Z1497 u94 94) u125 125),Z5855,(R (R Z1497 u94 94) u125 125),(R (R Z1497 u94 94) u125 125)⟩,⟨(R Z2502 u108 108),(R (R Z7729 u44 44) u108 108),(R Z2502 u108 108),(R Z2502 u108 108)⟩,Z3675⟩,⟨⟨Z599,(R (R Z5103 u20 20) u84 84),Z599,Z599⟩,⟨Z1789,Z6929,Z1789,Z1789⟩,Z2672,(R Z3923 u96 96)⟩,⟨⟨Z779,(R Z5222 u96 96),Z779,Z779⟩,⟨(R u71 Z2012 71),(R (R Z7148 u44 44) u108 108),(R u71 Z2012 71),(R u71 Z2012 71)⟩,(R u121 Z2955 121),(R (R Z4184 u20 20) u84 84)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R (R (R (R Z4765 u20 20) u76 76) u84 84) u120 120),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R u71 Z1163 71),Z5700,(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨Z2348,Z7459,Z2348,Z2348⟩,Z3446⟩,⟨⟨(R u71 Z362 71),(R Z4981 u96 96),(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R (R Z1603 u96 96) u127 127),Z6762,(R (R Z1603 u96 96) u127 127),(R (R Z1603 u96 96) u127 127)⟩,⟨(R u121 (R u117 Z2551 117) 121),(R (R (R Z7765 u28 28) u44 44) u108 108),(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,Z3754⟩,⟨⟨Z652,(R (R (R Z5122 u20 20) u84 84) u96 96),Z652,Z652⟩,⟨Z1822,Z6980,Z1822,Z1822⟩,(R (R Z2718 u84 84) u120 120),(R Z4023 u76 76)⟩,⟨⟨(R u65 Z853 65),(R Z5255 u120 120),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z2061,(R (R Z7198 u44 44) u108 108),Z2061,Z2061⟩,(R u121 (R u91 Z3048 91) 121),Z4383⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),(R (R Z4853 u76 76) u102 102),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R (R (R Z1233 u84 84) u96 96) u120 120),(R Z5733 u102 102),(R (R (R Z1233 u84 84) u96 96) u120 120),(R (R (R Z1233 u84 84) u96 96) u120 120)⟩,⟨(R u126 Z2393 126),Z7520,(R u126 Z2393 126),(R u126 Z2393 126)⟩,Z3524⟩,⟨⟨(R u65 Z424 65),(R Z5010 u102 102),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u65 Z1698 65),(R Z6846 u28 28),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R Z2610 u122 122),(R (R Z7819 u44 44) u108 108),(R Z2610 u122 122),(R Z2610 u122 122)⟩,Z3823⟩,⟨⟨(R Z701 u94 94),(R (R (R Z5142 u20 20) u84 84) u102 102),(R Z701 u94 94),(R Z701 u94 94)⟩,⟨Z1863,Z7019,Z1863,Z1863⟩,(R u62 Z2787 62),Z4100⟩,⟨⟨(R (R Z942 u20 20) u27 27),Z5286,(R (R Z942 u20 20) u27 27),(R (R Z942 u20 20) u27 27)⟩,⟨(R u121 Z2119 121),(R (R Z7261 u44 44) u108 108),(R u121 Z2119 121),(R u121 Z2119 121)⟩,(R u62 Z3192 62),(R Z4524 u102 102)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R (R Z4541 u102 102) u120 120),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z1023,(R Z5300 u120 120),Z1023,Z1023⟩,⟨(R u121 Z2128 121),Z7266,(R u121 Z2128 121),(R u121 Z2128 121)⟩,(R u126 Z3207 126)⟩,⟨⟨Z247,(R Z4876 u76 76),Z247,Z247⟩,⟨(R (R u90 (R Z1338 u89 89) 90) u122 122),(R Z5741 u102 102),(R (R u90 (R Z1338 u89 89) 90) u122 122),(R (R u90 (R Z1338 u89 89) 90) u122 122)⟩,⟨(R u63 Z2413 63),(R Z7595 u28 28),(R u63 Z2413 63),(R u63 Z2413 63)⟩,Z3547⟩,⟨⟨Z453,Z5021,Z453,Z453⟩,⟨Z1706,(R (R Z6859 u44 44) u108 108),Z1706,Z1706⟩,⟨Z2632,(R (R Z7827 u44 44) u108 108),Z2632,Z2632⟩,Z3829⟩,⟨⟨(R u7 Z707 7),(R (R Z5149 u20 20) u84 84),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R Z1869 u108 108),Z7028,(R Z1869 u108 108),(R Z1869 u108 108)⟩,(R u126 (R u117 Z2807 117) 126),(R (R Z4134 u20 20) u84 84)⟩⟩,⟨⟨⟨(R u65 Z33 65),Z4628,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z1088,(R (R Z5598 u96 96) u102 102),Z1088,Z1088⟩,⟨Z2189,(R Z7333 u28 28),Z2189,Z2189⟩,Z3351⟩,⟨⟨(R u71 Z318 71),(R (R Z4913 u20 20) u84 84),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R u91 (R Z1393 u89 89) 91),(R Z5804 u120 120),(R u91 (R Z1393 u89 89) 91),(R u91 (R Z1393 u89 89) 91)⟩,⟨(R (R Z2477 u44 44) u64 64),(R Z7692 u28 28),(R (R Z2477 u44 44) u64 64),(R (R Z2477 u44 44) u64 64)⟩,Z3641⟩,⟨⟨(R Z519 u27 27),(R (R (R Z5060 u20 20) u84 84) u96 96),(R Z519 u27 27),(R Z519 u27 27)⟩,⟨(R Z1760 u102 102),Z6909,(R Z1760 u102 102),(R Z1760 u102 102)⟩,Z2660,Z3877⟩,⟨⟨(R u71 Z746 71),(R (R Z5170 u20 20) u84 84),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R u7 Z1984 7),(R (R Z7078 u44 44) u108 108),(R u7 Z1984 7),(R u7 Z1984 7)⟩,(R Z2900 u64 64),(R (R Z4163 u20 20) u84 84)⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R (R Z4751 u20 20) u76 76) u84 84),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u7 Z1132 7),(R Z5655 u102 102),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R Z2319 u61 61),(R (R Z7394 u44 44) u108 108),(R Z2319 u61 61),(R Z2319 u61 61)⟩,Z3413⟩,⟨⟨(R u7 Z335 7),(R Z4934 u120 120),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R u62 Z1510 62),Z6209,(R u62 Z1510 62),(R u62 Z1510 62)⟩,⟨(R u57 Z2509 57),(R (R (R Z7744 u28 28) u44 44) u108 108),(R u57 Z2509 57),(R u57 Z2509 57)⟩,Z3708⟩,⟨⟨Z628,(R (R Z5109 u20 20) u84 84),Z628,Z628⟩,⟨Z1797,(R (R Z6942 u44 44) u108 108),Z1797,Z1797⟩,Z2683,(R Z3975 u76 76)⟩,⟨⟨(R Z806 u76 76),(R Z5235 u96 96),(R Z806 u76 76),(R Z806 u76 76)⟩,⟨(R u71 Z2021 71),(R (R Z7159 u44 44) u108 108),(R u71 Z2021 71),(R u71 Z2021 71)⟩,(R u62 (R u57 Z2970 57) 62),Z4215⟩⟩,⟨⟨⟨Z163,(R Z4778 u76 76),Z163,Z163⟩,⟨(R u71 Z1172 71),(R Z5712 u102 102),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R u62 Z2360 62),(R (R Z7470 u44 44) u108 108),(R u62 Z2360 62),(R u62 Z2360 62)⟩,Z3455⟩,⟨⟨(R u71 Z367 71),(R Z4986 u96 96),(R u71 Z367 71),(R u71 Z367 71)⟩,⟨(R Z1630 u64 64),(R (R Z6814 u44 44) u108 108),(R Z1630 u64 64),(R Z1630 u64 64)⟩,⟨Z2585,(R (R Z7787 u44 44) u108 108),Z2585,Z2585⟩,Z3763⟩,⟨⟨Z675,(R (R Z5129 u20 20) u84 84),Z675,Z675⟩,⟨Z1831,Z6989,Z1831,Z1831⟩,(R u117 Z2758 117),(R (R Z4052 u20 20) u84 84)⟩,⟨⟨(R u90 Z895 90),(R Z5262 u102 102),(R u90 Z895 90),(R u90 Z895 90)⟩,⟨(R (R Z2080 u102 102) u120 120),Z7243,(R (R Z2080 u102 102) u120 120),(R (R Z2080 u102 102) u120 120)⟩,(R (R Z3092 u44 44) u64 64),(R (R Z4427 u96 96) u102 102)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z4555,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u117 Z1053 117),(R Z5511 u96 96),(R u117 Z1053 117),(R u117 Z1053 117)⟩,⟨(R Z2159 u44 44),(R (R Z7274 u44 44) u108 108),(R Z2159 u44 44),(R Z2159 u44 44)⟩,(R (R u63 (R Z3233 u61 61) 63) u64 64)⟩,⟨⟨Z270,(R Z4883 u76 76),Z270,Z270⟩,⟨(R u91 Z1373 91),Z5753,(R u91 Z1373 91),(R u91 Z1373 91)⟩,⟨Z2429,(R (R Z7627 u44 44) u108 108),Z2429,Z2429⟩,Z3595⟩,⟨⟨(R u90 Z472 90),Z5029,(R u90 Z472 90),(R u90 Z472 90)⟩,⟨Z1726,Z6867,Z1726,Z1726⟩,⟨Z2642,(R (R Z7844 u44 44) u108 108),Z2642,Z2642⟩,Z3859⟩,⟨⟨(R u7 Z716 7),(R (R (R Z5154 u20 20) u84 84) u120 120),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R u117 Z1909 117),(R (R Z7032 u44 44) u108 108),(R u117 Z1909 117),(R u117 Z1909 117)⟩,(R u63 Z2833 63),(R (R (R Z4139 u20 20) u84 84) u96 96)⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z4663 u120 120),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1102,(R (R (R Z5605 u96 96) u102 102) u120 120),Z1102,Z1102⟩,⟨Z2226,(R (R Z7349 u44 44) u108 108),Z2226,Z2226⟩,Z3372⟩,⟨⟨(R u71 Z322 71),(R (R (R Z4918 u20 20) u84 84) u120 120),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨Z1461,Z5821,Z1461,Z1461⟩,⟨Z2482,Z7712,Z2482,Z2482⟩,Z3647⟩,⟨⟨(R Z541 u76 76),(R (R Z5065 u20 20) u84 84),(R Z541 u76 76),(R Z541 u76 76)⟩,⟨(R Z1764 u102 102),Z6920,(R Z1764 u102 102),(R Z1764 u102 102)⟩,Z2664,Z3881⟩,⟨⟨Z758,(R (R Z5176 u20 20) u84 84),Z758,Z758⟩,⟨(R u7 Z1992 7),Z7125,(R u7 Z1992 7),(R u7 Z1992 7)⟩,(R u57 Z2936 57),(R (R Z4171 u20 20) u84 84)⟩⟩,⟨⟨⟨Z88,(R (R (R (R Z4757 u20 20) u76 76) u84 84) u102 102),Z88,Z88⟩,⟨(R u7 Z1141 7),Z5673,(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z2334,(R (R Z7440 u44 44) u108 108),Z2334,Z2334⟩,Z3425⟩,⟨⟨(R u7 Z339 7),Z4969,(R u7 Z339 7),(R u7 Z339 7)⟩,⟨Z1553,(R Z6493 u28 28),Z1553,Z1553⟩,⟨(R u121 (R u117 Z2538 117) 121),(R Z7751 u28 28),(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩,Z3722⟩,⟨⟨Z635,(R (R (R Z5115 u20 20) u84 84) u96 96),Z635,Z635⟩,⟨Z1814,Z6968,Z1814,Z1814⟩,Z2700,(R Z3984 u76 76)⟩,⟨⟨(R u1 Z814 1),(R Z5239 u96 96),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z2041,(R (R Z7169 u44 44) u108 108),Z2041,Z2041⟩,(R u57 Z3020 57),Z4227⟩⟩,⟨⟨⟨(R Z190 u84 84),(R (R Z4833 u76 76) u96 96),(R Z190 u84 84),(R Z190 u84 84)⟩,⟨Z1197,(R Z5720 u102 102),Z1197,Z1197⟩,⟨(R u62 Z2367 62),Z7482,(R u62 Z2367 62),(R u62 Z2367 62)⟩,Z3470⟩,⟨⟨Z387,(R Z5002 u102 102),Z387,Z387⟩,⟨(R u1 Z1663 1),Z6836,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2596,(R (R Z7799 u44 44) u108 108),Z2596,Z2596⟩,Z3778⟩,⟨⟨Z680,(R (R Z5133 u20 20) u84 84),Z680,Z680⟩,⟨Z1845,(R (R (R Z6997 u28 28) u44 44) u108 108),Z1845,Z1845⟩,(R (R u117 Z2767 117) u125 125),(R Z4071 u96 96)⟩,⟨⟨(R u90 Z908 90),Z5268,(R u90 Z908 90),(R u90 Z908 90)⟩,⟨(R u57 Z2086 57),Z7247,(R u57 Z2086 57),(R u57 Z2086 57)⟩,Z3115,(R Z4443 u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4594,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1060,Z5522,Z1060,Z1060⟩,⟨Z2169,Z7286,Z2169,Z2169⟩,(R (R (R Z3315 u96 96) u120 120) u127 127)⟩,⟨⟨(R Z295 u102 102),(R (R Z4891 u76 76) u120 120),(R Z295 u102 102),(R Z295 u102 102)⟩,⟨(R u91 Z1377 91),Z5761,(R u91 Z1377 91),(R u91 Z1377 91)⟩,⟨Z2449,Z7641,Z2449,Z2449⟩,Z3614⟩,⟨⟨Z484,Z5034,Z484,Z484⟩,⟨Z1740,(R (R Z6878 u44 44) u108 108),Z1740,Z1740⟩,⟨Z2647,(R (R Z7851 u44 44) u108 108),Z2647,Z2647⟩,Z3863⟩,⟨⟨(R u7 Z723 7),(R (R Z5159 u20 20) u84 84),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1925,Z7036,Z1925,Z1925⟩,(R (R Z2876 u120 120) u127 127),(R (R Z4144 u20 20) u84 84)⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R (R Z4733 u20 20) u76 76) u84 84),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1109,(R Z5625 u96 96),Z1109,Z1109⟩,⟨(R Z2238 u108 108),(R Z7360 u28 28),(R Z2238 u108 108),(R Z2238 u108 108)⟩,Z3378⟩,⟨⟨(R u71 Z327 71),Z4925,(R u71 Z327 71),(R u71 Z327 71)⟩,⟨Z1487,(R Z5840 u120 120),Z1487,Z1487⟩,⟨Z2495,(R (R Z7723 u44 44) u108 108),Z2495,Z2495⟩,Z3670⟩,⟨⟨Z557,(R (R (R Z5070 u20 20) u84 84) u120 120),Z557,Z557⟩,⟨Z1773,Z6926,Z1773,Z1773⟩,Z2668,Z3885⟩,⟨⟨Z774,(R (R (R Z5184 u20 20) u84 84) u120 120),Z774,Z774⟩,⟨(R u7 Z1997 7),(R (R Z7141 u44 44) u108 108),(R u7 Z1997 7),(R u7 Z1997 7)⟩,(R u57 Z2941 57),(R (R (R Z4180 u20 20) u84 84) u120 120)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R (R (R Z4761 u20 20) u76 76) u84 84),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R u7 Z1149 7),(R Z5695 u120 120),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R Z2344 u125 125),(R Z7451 u28 28),(R Z2344 u125 125),(R Z2344 u125 125)⟩,Z3437⟩,⟨⟨(R u7 Z343 7),Z4977,(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R Z1574 u27 27),Z6746,(R Z1574 u27 27),(R Z1574 u27 27)⟩,⟨(R u121 Z2547 121),(R Z7761 u28 28),(R u121 Z2547 121),(R u121 Z2547 121)⟩,Z3738⟩,⟨⟨Z649,(R (R (R Z5119 u20 20) u84 84) u96 96),Z649,Z649⟩,⟨Z1818,Z6976,Z1818,Z1818⟩,(R (R Z2715 u84 84) u120 120),(R Z4010 u76 76)⟩,⟨⟨(R u65 Z843 65),(R (R Z5244 u96 96) u120 120),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z2052,(R (R Z7184 u44 44) u108 108),Z2052,Z2052⟩,(R u57 Z3032 57),(R Z4243 u120 120)⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R Z4842 u76 76),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R (R (R Z1230 u84 84) u96 96) u120 120),(R (R Z5729 u102 102) u120 120),(R (R (R Z1230 u84 84) u96 96) u120 120),(R (R (R Z1230 u84 84) u96 96) u120 120)⟩,⟨(R u126 Z2384 126),(R (R Z7508 u44 44) u108 108),(R u126 Z2384 126),(R u126 Z2384 126)⟩,Z3505⟩,⟨⟨(R u65 Z415 65),(R Z5006 u102 102),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u65 Z1692 65),(R Z6843 u28 28),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2605,Z7810,Z2605,Z2605⟩,Z3787⟩,⟨⟨Z689,(R (R (R Z5139 u20 20) u84 84) u102 102),Z689,Z689⟩,⟨Z1854,Z7006,Z1854,Z1854⟩,Z2772,Z4084⟩,⟨⟨Z917,Z5277,Z917,Z917⟩,⟨(R u121 Z2112 121),Z7258,(R u121 Z2112 121),(R u121 Z2112 121)⟩,(R (R Z3121 u108 108) u122 122),(R Z4518 u102 102)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R Z4611 u120 120),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1076,(R Z5563 u120 120),Z1076,Z1076⟩,⟨(R (R Z2185 u108 108) u122 122),Z7298,(R (R Z2185 u108 108) u122 122),(R (R Z2185 u108 108) u122 122)⟩,Z3333⟩,⟨⟨(R u7 Z307 7),(R (R Z4909 u20 20) u84 84),(R u7 Z307 7),(R u7 Z307 7)⟩,⟨(R u91 (R Z1388 u89 89) 91),Z5777,(R u91 (R Z1388 u89 89) 91),(R u91 (R Z1388 u89 89) 91)⟩,⟨(R Z2453 u127 127),(R (R Z7669 u44 44) u108 108),(R Z2453 u127 127),(R Z2453 u127 127)⟩,Z3618⟩,⟨⟨Z493,Z5042,Z493,Z493⟩,⟨Z1753,Z6894,Z1753,Z1753⟩,Z2655,Z3873⟩,⟨⟨(R u71 Z739 71),(R (R Z5165 u20 20) u84 84),(R u71 Z739 71),(R u71 Z739 71)⟩,⟨Z1937,Z7061,Z1937,Z1937⟩,Z2890,(R (R Z4150 u20 20) u84 84)⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z4745 u76 76),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R Z1124 u94 94),(R Z5633 u96 96),(R Z1124 u94 94),(R Z1124 u94 94)⟩,⟨Z2295,(R (R Z7388 u44 44) u108 108),Z2295,Z2295⟩,Z3385⟩,⟨⟨(R u71 Z331 71),Z4929,(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R (R (R Z1498 u89 89) u94 94) u125 125),(R Z5860 u120 120),(R (R (R Z1498 u89 89) u94 94) u125 125),(R (R (R Z1498 u89 89) u94 94) u125 125)⟩,⟨(R Z2503 u108 108),Z7730,(R Z2503 u108 108),(R Z2503 u108 108)⟩,Z3677⟩,⟨⟨Z609,(R (R (R Z5104 u20 20) u84 84) u102 102),Z609,Z609⟩,⟨Z1791,Z6931,Z1791,Z1791⟩,Z2674,Z3939⟩,⟨⟨Z780,(R Z5224 u102 102),Z780,Z780⟩,⟨(R u71 Z2013 71),Z7152,(R u71 Z2013 71),(R u71 Z2013 71)⟩,(R u121 Z2956 121),Z4199⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R (R (R Z4766 u20 20) u76 76) u84 84),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R u71 Z1165 71),(R Z5705 u120 120),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R u62 Z2351 62),Z7463,(R u62 Z2351 62),(R u62 Z2351 62)⟩,Z3447⟩,⟨⟨(R u71 Z363 71),(R Z4982 u96 96),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨Z1608,Z6788,Z1608,Z1608⟩,⟨Z2560,(R Z7767 u28 28),Z2560,Z2560⟩,Z3756⟩,⟨⟨Z653,(R (R (R (R Z5124 u20 20) u84 84) u96 96) u120 120),Z653,Z653⟩,⟨Z1824,Z6981,Z1824,Z1824⟩,(R u117 Z2746 117),(R Z4027 u76 76)⟩,⟨⟨(R u65 Z856 65),(R Z5258 u102 102),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z2074,Z7199,Z2074,Z2074⟩,(R u121 Z3058 121),Z4387⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),(R (R (R Z4856 u76 76) u102 102) u120 120),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R (R (R Z1234 u84 84) u96 96) u120 120),(R (R Z5735 u102 102) u120 120),(R (R (R Z1234 u84 84) u96 96) u120 120),(R (R (R Z1234 u84 84) u96 96) u120 120)⟩,⟨Z2401,(R (R Z7548 u44 44) u108 108),Z2401,Z2401⟩,Z3528⟩,⟨⟨(R u65 Z428 65),Z5013,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u65 Z1700 65),(R (R Z6852 u44 44) u108 108),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R Z2611 u122 122),Z7821,(R Z2611 u122 122),(R Z2611 u122 122)⟩,Z3824⟩,⟨⟨(R Z702 u94 94),(R (R (R Z5143 u20 20) u84 84) u102 102),(R Z702 u94 94),(R Z702 u94 94)⟩,⟨(R Z1865 u108 108),(R (R Z7023 u44 44) u108 108),(R Z1865 u108 108),(R Z1865 u108 108)⟩,(R u62 Z2789 62),(R Z4111 u120 120)⟩,⟨⟨(R u91 Z954 91),(R Z5289 u120 120),(R u91 Z954 91),(R u91 Z954 91)⟩,⟨(R u121 Z2121 121),Z7262,(R u121 Z2121 121),(R u121 Z2121 121)⟩,(R u62 Z3193 62),(R Z4527 u102 102)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R (R Z4542 u102 102) u120 120),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z1044,Z5301,Z1044,Z1044⟩,⟨Z2131,Z7267,Z2131,Z2131⟩,(R u126 (R (R (R Z3210 u94 94) u122 122) u125 125) 126)⟩,⟨⟨Z267,(R Z4877 u76 76),Z267,Z267⟩,⟨(R (R (R u90 (R Z1339 u89 89) 90) u94 94) u122 122),(R (R Z5744 u102 102) u120 120),(R (R (R u90 (R Z1339 u89 89) 90) u94 94) u122 122),(R (R (R u90 (R Z1339 u89 89) 90) u94 94) u122 122)⟩,⟨(R u63 Z2415 63),(R (R Z7608 u44 44) u108 108),(R u63 Z2415 63),(R u63 Z2415 63)⟩,Z3589⟩,⟨⟨(R Z461 u26 26),Z5022,(R Z461 u26 26),(R Z461 u26 26)⟩,⟨Z1712,Z6861,Z1712,Z1712⟩,⟨Z2634,(R (R Z7828 u44 44) u108 108),Z2634,Z2634⟩,Z3830⟩,⟨⟨(R u7 Z710 7),(R (R Z5150 u20 20) u84 84),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R Z1870 u108 108),Z7029,(R Z1870 u108 108),(R Z1870 u108 108)⟩,(R u126 Z2816 126),(R (R Z4135 u20 20) u84 84)⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z4639 u120 120),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1098,(R (R Z5599 u96 96) u102 102),Z1098,Z1098⟩,⟨Z2207,(R (R Z7339 u44 44) u108 108),Z2207,Z2207⟩,Z3352⟩,⟨⟨(R u71 Z319 71),(R (R Z4914 u20 20) u84 84),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R u91 (R u90 Z1424 90) 91),Z5809,(R u91 (R u90 Z1424 90) 91),(R u91 (R u90 Z1424 90) 91)⟩,⟨(R Z2478 u64 64),(R (R (R Z7693 u28 28) u44 44) u108 108),(R Z2478 u64 64),(R Z2478 u64 64)⟩,Z3642⟩,⟨⟨(R u91 Z531 91),(R (R Z5061 u20 20) u84 84),(R u91 Z531 91),(R u91 Z531 91)⟩,⟨(R Z1761 u102 102),Z6911,(R Z1761 u102 102),(R Z1761 u102 102)⟩,Z2661,Z3878⟩,⟨⟨(R u71 Z748 71),(R (R Z5172 u20 20) u84 84),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨(R u7 Z1986 7),Z7080,(R u7 Z1986 7),(R u7 Z1986 7)⟩,(R Z2902 u64 64),(R (R Z4166 u20 20) u84 84)⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R (R Z4754 u20 20) u76 76) u84 84),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u7 Z1135 7),(R Z5661 u102 102),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R Z2320 u61 61),Z7396,(R Z2320 u61 61),(R Z2320 u61 61)⟩,Z3415⟩,⟨⟨(R u7 Z336 7),Z4935,(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R u62 Z1515 62),Z6325,(R u62 Z1515 62),(R u62 Z1515 62)⟩,⟨(R u57 Z2515 57),(R Z7746 u28 28),(R u57 Z2515 57),(R u57 Z2515 57)⟩,Z3710⟩,⟨⟨Z629,(R (R Z5110 u20 20) u84 84),Z629,Z629⟩,⟨Z1799,(R (R Z6955 u44 44) u108 108),Z1799,Z1799⟩,Z2687,(R (R (R Z3978 u20 20) u76 76) u84 84)⟩,⟨⟨(R (R Z807 u76 76) u96 96),(R (R Z5236 u96 96) u102 102),(R (R Z807 u76 76) u96 96),(R (R Z807 u76 76) u96 96)⟩,⟨(R u71 Z2022 71),(R (R Z7163 u44 44) u108 108),(R u71 Z2022 71),(R u71 Z2022 71)⟩,(R u62 (R u57 Z2971 57) 62),Z4219⟩⟩,⟨⟨⟨(R Z164 u20 20),(R (R Z4781 u76 76) u120 120),(R Z164 u20 20),(R Z164 u20 20)⟩,⟨(R u71 Z1174 71),(R (R Z5714 u102 102) u120 120),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R u62 Z2362 62),(R (R Z7475 u44 44) u108 108),(R u62 Z2362 62),(R u62 Z2362 62)⟩,Z3456⟩,⟨⟨(R u71 Z368 71),(R (R Z4988 u96 96) u120 120),(R u71 Z368 71),(R u71 Z368 71)⟩,⟨(R (R Z1631 u28 28) u64 64),(R Z6829 u28 28),(R (R Z1631 u28 28) u64 64),(R (R Z1631 u28 28) u64 64)⟩,⟨Z2586,(R (R Z7791 u44 44) u108 108),Z2586,Z2586⟩,Z3764⟩,⟨⟨Z676,(R (R Z5130 u20 20) u84 84),Z676,Z676⟩,⟨Z1834,Z6990,Z1834,Z1834⟩,(R u117 Z2761 117),Z4055⟩,⟨⟨Z897,(R Z5263 u102 102),Z897,Z897⟩,⟨(R Z2081 u120 120),(R (R Z7244 u44 44) u108 108),(R Z2081 u120 120),(R Z2081 u120 120)⟩,(R (R Z3093 u28 28) u64 64),(R Z4431 u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4559,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1054,(R Z5512 u96 96),Z1054,Z1054⟩,⟨(R Z2160 u44 44),Z7278,(R Z2160 u44 44),(R Z2160 u44 44)⟩,(R (R u63 (R Z3234 u61 61) 63) u64 64)⟩,⟨⟨Z271,(R Z4884 u76 76),Z271,Z271⟩,⟨(R u91 Z1374 91),Z5754,(R u91 Z1374 91),(R u91 Z1374 91)⟩,⟨Z2434,(R (R Z7628 u44 44) u108 108),Z2434,Z2434⟩,Z3596⟩,⟨⟨Z473,Z5030,Z473,Z473⟩,⟨Z1729,(R (R Z6870 u44 44) u108 108),Z1729,Z1729⟩,⟨Z2643,(R (R Z7845 u44 44) u108 108),Z2643,Z2643⟩,Z3860⟩,⟨⟨(R u7 Z719 7),(R (R Z5155 u20 20) u84 84),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R u117 Z1911 117),(R (R Z7033 u44 44) u108 108),(R u117 Z1911 117),(R u117 Z1911 117)⟩,(R Z2848 u53 53),(R (R (R Z4140 u20 20) u84 84) u96 96)⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4674,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1103,(R (R Z5606 u96 96) u102 102),Z1103,Z1103⟩,⟨Z2230,Z7350,Z2230,Z2230⟩,Z3373⟩,⟨⟨(R u71 Z324 71),(R (R Z4919 u20 20) u84 84),(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R Z1469 u61 61),Z5823,(R Z1469 u61 61),(R Z1469 u61 61)⟩,⟨Z2488,(R (R Z7714 u44 44) u108 108),Z2488,Z2488⟩,Z3651⟩,⟨⟨Z547,(R (R Z5066 u20 20) u84 84),Z547,Z547⟩,⟨Z1765,(R Z6922 u28 28),Z1765,Z1765⟩,Z2665,Z3882⟩,⟨⟨Z764,(R (R Z5178 u20 20) u84 84),Z764,Z764⟩,⟨(R u7 Z1993 7),Z7126,(R u7 Z1993 7),(R u7 Z1993 7)⟩,(R u57 Z2937 57),(R (R (R Z4177 u20 20) u84 84) u120 120)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R (R (R Z4758 u20 20) u76 76) u84 84),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R u7 Z1143 7),Z5680,(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨Z2336,Z7441,Z2336,Z2336⟩,Z3427⟩,⟨⟨(R u7 Z340 7),Z4970,(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R u63 Z1557 63),(R (R Z6673 u44 44) u108 108),(R u63 Z1557 63),(R u63 Z1557 63)⟩,⟨(R u121 Z2541 121),(R Z7752 u28 28),(R u121 Z2541 121),(R u121 Z2541 121)⟩,Z3733⟩,⟨⟨Z644,(R (R (R (R Z5116 u20 20) u84 84) u96 96) u102 102),Z644,Z644⟩,⟨Z1815,Z6971,Z1815,Z1815⟩,Z2706,(R (R Z3999 u76 76) u96 96)⟩,⟨⟨(R u1 Z823 1),(R Z5240 u96 96),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z2042,Z7173,Z2042,Z2042⟩,(R u57 Z3021 57),Z4231⟩⟩,⟨⟨⟨(R (R Z191 u76 76) u84 84),(R (R (R Z4835 u76 76) u96 96) u120 120),(R (R Z191 u76 76) u84 84),(R (R Z191 u76 76) u84 84)⟩,⟨Z1198,(R (R Z5722 u102 102) u120 120),Z1198,Z1198⟩,⟨(R u62 Z2368 62),(R (R Z7483 u44 44) u108 108),(R u62 Z2368 62),(R u62 Z2368 62)⟩,Z3471⟩,⟨⟨(R u1 Z389 1),(R Z5003 u102 102),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u1 Z1666 1),Z6837,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2598,Z7801,Z2598,Z2598⟩,Z3780⟩,⟨⟨Z682,(R (R (R Z5135 u20 20) u84 84) u120 120),Z682,Z682⟩,⟨Z1847,(R Z6999 u28 28),Z1847,Z1847⟩,(R (R u117 Z2769 117) u125 125),(R Z4079 u102 102)⟩,⟨⟨Z909,Z5271,Z909,Z909⟩,⟨(R u57 Z2089 57),(R (R (R Z7253 u28 28) u44 44) u108 108),(R u57 Z2089 57),(R u57 Z2089 57)⟩,(R (R Z3118 u108 108) u122 122),(R Z4447 u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4595,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u117 Z1064 117),Z5530,(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨Z2171,(R (R Z7287 u44 44) u108 108),Z2171,Z2171⟩,Z3319⟩,⟨⟨(R Z296 u102 102),(R (R Z4904 u20 20) u84 84),(R Z296 u102 102),(R Z296 u102 102)⟩,⟨(R u91 Z1384 91),Z5763,(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨(R Z2450 u127 127),(R (R (R Z7648 u28 28) u44 44) u108 108),(R Z2450 u127 127),(R Z2450 u127 127)⟩,Z3615⟩,⟨⟨(R u90 Z485 90),Z5036,(R u90 Z485 90),(R u90 Z485 90)⟩,⟨Z1741,(R (R Z6879 u44 44) u108 108),Z1741,Z1741⟩,Z2648,Z3864⟩,⟨⟨(R u7 Z725 7),(R (R Z5160 u20 20) u84 84),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1927,(R (R Z7049 u44 44) u108 108),Z1927,Z1927⟩,Z2884,(R (R (R Z4145 u20 20) u84 84) u102 102)⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z4734 u76 76),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1114,(R Z5626 u96 96),Z1114,Z1114⟩,⟨(R Z2239 u108 108),(R (R Z7366 u44 44) u108 108),(R Z2239 u108 108),(R Z2239 u108 108)⟩,Z3380⟩,⟨⟨(R u71 Z328 71),(R Z4926 u102 102),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R (R (R Z1495 u89 89) u94 94) u125 125),(R Z5850 u120 120),(R (R (R Z1495 u89 89) u94 94) u125 125),(R (R (R Z1495 u89 89) u94 94) u125 125)⟩,⟨Z2500,(R (R Z7727 u44 44) u108 108),Z2500,Z2500⟩,Z3671⟩,⟨⟨(R (R Z569 u28 28) u44 44),(R (R Z5071 u20 20) u84 84),(R (R Z569 u28 28) u44 44),(R (R Z569 u28 28) u44 44)⟩,⟨Z1787,Z6927,Z1787,Z1787⟩,Z2669,Z3886⟩,⟨⟨Z775,(R (R Z5185 u20 20) u84 84),Z775,Z775⟩,⟨(R u71 Z2007 71),Z7143,(R u71 Z2007 71),(R u71 Z2007 71)⟩,(R u57 Z2945 57),(R (R Z4182 u20 20) u84 84)⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R (R (R Z4762 u20 20) u76 76) u84 84),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R u71 Z1158 71),Z5696,(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R Z2345 u125 125),Z7456,(R Z2345 u125 125),(R Z2345 u125 125)⟩,Z3443⟩,⟨⟨(R u7 Z344 7),(R Z4979 u96 96),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R u91 Z1590 91),Z6757,(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨(R u121 Z2548 121),(R (R (R Z7763 u28 28) u44 44) u108 108),(R u121 Z2548 121),(R u121 Z2548 121)⟩,Z3739⟩,⟨⟨Z650,(R (R (R Z5120 u20 20) u84 84) u96 96),Z650,Z650⟩,⟨Z1819,(R (R Z6978 u44 44) u108 108),Z1819,Z1819⟩,(R Z2716 u84 84),(R Z4011 u76 76)⟩,⟨⟨(R u65 Z847 65),(R Z5245 u96 96),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z2053,Z7193,Z2053,Z2053⟩,(R u121 Z3046 121),(R Z4371 u96 96)⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R (R Z4846 u76 76) u120 120),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R (R Z1231 u84 84) u120 120),(R Z5730 u102 102),(R (R Z1231 u84 84) u120 120),(R (R Z1231 u84 84) u120 120)⟩,⟨(R u126 Z2386 126),Z7510,(R u126 Z2386 126),(R u126 Z2386 126)⟩,Z3519⟩,⟨⟨(R u65 Z418 65),(R Z5007 u102 102),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u65 Z1694 65),(R (R (R Z6844 u28 28) u44 44) u108 108),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R Z2607 u122 122),(R (R Z7812 u44 44) u108 108),(R Z2607 u122 122),(R Z2607 u122 122)⟩,Z3789⟩,⟨⟨Z691,(R (R (R Z5140 u20 20) u84 84) u102 102),Z691,Z691⟩,⟨Z1857,Z7016,Z1857,Z1857⟩,(R u62 Z2783 62),Z4087⟩,⟨⟨(R (R Z938 u20 20) u27 27),Z5279,(R (R Z938 u20 20) u27 27),(R (R Z938 u20 20) u27 27)⟩,⟨(R u121 Z2115 121),Z7259,(R u121 Z2115 121),(R u121 Z2115 121)⟩,(R (R Z3123 u108 108) u122 122),(R Z4519 u102 102)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z4623,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1077,(R Z5574 u120 120),Z1077,Z1077⟩,⟨(R (R Z2186 u108 108) u122 122),Z7300,(R (R Z2186 u108 108) u122 122),(R (R Z2186 u108 108) u122 122)⟩,Z3335⟩,⟨⟨(R u7 Z308 7),(R (R (R Z4910 u20 20) u84 84) u102 102),(R u7 Z308 7),(R u7 Z308 7)⟩,⟨(R u91 (R Z1389 u89 89) 91),(R Z5793 u120 120),(R u91 (R Z1389 u89 89) 91),(R u91 (R Z1389 u89 89) 91)⟩,⟨Z2454,Z7671,Z2454,Z2454⟩,Z3619⟩,⟨⟨Z497,(R Z5044 u120 120),Z497,Z497⟩,⟨Z1754,(R (R Z6897 u44 44) u108 108),Z1754,Z1754⟩,Z2657,Z3874⟩,⟨⟨(R u71 Z740 71),(R (R Z5166 u20 20) u84 84),(R u71 Z740 71),(R u71 Z740 71)⟩,⟨Z1948,(R (R Z7064 u44 44) u108 108),Z1948,Z1948⟩,Z2891,(R (R Z4151 u20 20) u84 84)⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z4746 u76 76),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R Z1126 u94 94),(R Z5636 u96 96),(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨Z2310,Z7389,Z2310,Z2310⟩,Z3386⟩,⟨⟨(R u71 Z332 71),Z4930,(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R (R Z1499 u89 89) u125 125),(R Z5866 u120 120),(R (R Z1499 u89 89) u125 125),(R (R Z1499 u89 89) u125 125)⟩,⟨(R Z2505 u108 108),(R (R (R Z7737 u28 28) u44 44) u108 108),(R Z2505 u108 108),(R Z2505 u108 108)⟩,Z3689⟩,⟨⟨Z620,(R (R Z5105 u20 20) u84 84),Z620,Z620⟩,⟨Z1792,Z6937,Z1792,Z1792⟩,Z2677,Z3947⟩,⟨⟨Z788,Z5225,Z788,Z788⟩,⟨(R u71 Z2016 71),Z7153,(R u71 Z2016 71),(R u71 Z2016 71)⟩,(R u121 Z2961 121),Z4200⟩⟩,⟨⟨⟨Z141,(R (R Z4771 u76 76) u96 96),Z141,Z141⟩,⟨(R u71 Z1167 71),(R Z5709 u102 102),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R u62 Z2354 62),(R (R Z7464 u44 44) u108 108),(R u62 Z2354 62),(R u62 Z2354 62)⟩,Z3449⟩,⟨⟨(R u71 Z364 71),(R Z4983 u96 96),(R u71 Z364 71),(R u71 Z364 71)⟩,⟨Z1614,(R (R Z6789 u44 44) u108 108),Z1614,Z1614⟩,⟨Z2581,(R Z7768 u28 28),Z2581,Z2581⟩,Z3759⟩,⟨⟨Z654,(R (R (R Z5125 u20 20) u84 84) u96 96),Z654,Z654⟩,⟨Z1825,Z6983,Z1825,Z1825⟩,(R u117 Z2751 117),(R Z4030 u76 76)⟩,⟨⟨(R Z859 u89 89),(R Z5259 u102 102),(R Z859 u89 89),(R Z859 u89 89)⟩,⟨(R (R Z2077 u102 102) u120 120),Z7200,(R (R Z2077 u102 102) u120 120),(R (R Z2077 u102 102) u120 120)⟩,(R u121 (R u91 Z3059 91) 121),Z4391⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),(R Z4868 u76 76),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R u90 Z1328 90),(R Z5736 u102 102),(R u90 Z1328 90),(R u90 Z1328 90)⟩,⟨Z2402,(R (R Z7557 u44 44) u108 108),Z2402,Z2402⟩,Z3531⟩,⟨⟨(R u65 Z431 65),Z5014,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u65 Z1701 65),Z6854,(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R Z2612 u122 122),Z7822,(R Z2612 u122 122),(R Z2612 u122 122)⟩,Z3826⟩,⟨⟨(R Z703 u94 94),(R (R (R (R Z5145 u20 20) u84 84) u102 102) u120 120),(R Z703 u94 94),(R Z703 u94 94)⟩,⟨(R Z1866 u108 108),Z7024,(R Z1866 u108 108),(R Z1866 u108 108)⟩,(R u62 Z2790 62),(R (R Z4122 u20 20) u84 84)⟩,⟨⟨(R u91 Z958 91),Z5292,(R u91 Z958 91),(R u91 Z958 91)⟩,⟨(R u121 Z2123 121),Z7263,(R u121 Z2123 121),(R u121 Z2123 121)⟩,(R (R u62 (R Z3194 u61 61) 62) u64 64),(R Z4528 u102 102)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R (R Z4543 u102 102) u120 120),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R Z1046 u53 53),(R Z5310 u120 120),(R Z1046 u53 53),(R Z1046 u53 53)⟩,⟨Z2136,(R (R Z7268 u44 44) u108 108),Z2136,Z2136⟩,(R u63 Z3231 63)⟩,⟨⟨Z268,(R (R Z4880 u76 76) u120 120),Z268,Z268⟩,⟨(R (R (R u90 Z1340 90) u94 94) u122 122),(R Z5745 u102 102),(R (R (R u90 Z1340 90) u94 94) u122 122),(R (R (R u90 Z1340 90) u94 94) u122 122)⟩,⟨Z2423,(R (R Z7614 u44 44) u108 108),Z2423,Z2423⟩,Z3591⟩,⟨⟨Z462,(R Z5026 u120 120),Z462,Z462⟩,⟨Z1723,Z6864,Z1723,Z1723⟩,⟨Z2635,(R (R Z7838 u44 44) u108 108),Z2635,Z2635⟩,Z3854⟩,⟨⟨(R u7 Z713 7),(R (R Z5151 u20 20) u84 84),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨Z1871,Z7030,Z1871,Z1871⟩,Z2825,(R (R (R Z4137 u20 20) u84 84) u96 96)⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z4640 u120 120),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1100,(R (R Z5601 u96 96) u102 102),Z1100,Z1100⟩,⟨(R Z2210 u44 44),(R Z7343 u28 28),(R Z2210 u44 44),(R Z2210 u44 44)⟩,Z3353⟩,⟨⟨(R u71 Z320 71),(R (R Z4915 u20 20) u84 84),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨Z1447,(R Z5814 u120 120),Z1447,Z1447⟩,⟨(R (R Z2479 u44 44) u64 64),(R Z7695 u28 28),(R (R Z2479 u44 44) u64 64),(R (R Z2479 u44 44) u64 64)⟩,Z3644⟩,⟨⟨(R u91 Z535 91),(R (R (R Z5062 u20 20) u84 84) u102 102),(R u91 Z535 91),(R u91 Z535 91)⟩,⟨Z1762,Z6912,Z1762,Z1762⟩,Z2662,Z3879⟩,⟨⟨(R u71 Z749 71),(R (R Z5173 u20 20) u84 84),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨(R u7 Z1987 7),Z7107,(R u7 Z1987 7),(R u7 Z1987 7)⟩,(R Z2904 u64 64),(R (R Z4168 u20 20) u84 84)⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R (R (R Z4755 u20 20) u76 76) u84 84) u96 96),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u7 Z1137 7),Z5670,(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R Z2321 u61 61),Z7423,(R Z2321 u61 61),(R Z2321 u61 61)⟩,Z3422⟩,⟨⟨(R u7 Z337 7),(R Z4966 u96 96),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R u62 Z1516 62),(R (R Z6333 u44 44) u108 108),(R u62 Z1516 62),(R u62 Z1516 62)⟩,⟨(R u57 Z2516 57),(R Z7749 u28 28),(R u57 Z2516 57),(R u57 Z2516 57)⟩,Z3713⟩,⟨⟨Z631,(R (R (R Z5112 u20 20) u84 84) u120 120),Z631,Z631⟩,⟨Z1808,Z6957,Z1808,Z1808⟩,Z2694,(R (R (R Z3980 u20 20) u76 76) u84 84)⟩,⟨⟨(R (R Z809 u76 76) u96 96),(R Z5237 u96 96),(R (R Z809 u76 76) u96 96),(R (R Z809 u76 76) u96 96)⟩,⟨(R u71 Z2023 71),(R (R Z7167 u44 44) u108 108),(R u71 Z2023 71),(R u71 Z2023 71)⟩,Z3018,Z4223⟩⟩,⟨⟨⟨(R (R Z188 u76 76) u84 84),(R (R Z4830 u76 76) u96 96),(R (R Z188 u76 76) u84 84),(R (R Z188 u76 76) u84 84)⟩,⟨(R u71 Z1175 71),(R Z5715 u102 102),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R u62 Z2364 62),(R (R Z7479 u44 44) u108 108),(R u62 Z2364 62),(R u62 Z2364 62)⟩,Z3458⟩,⟨⟨(R u71 Z369 71),(R Z4989 u96 96),(R u71 Z369 71),(R u71 Z369 71)⟩,⟨(R (R Z1632 u28 28) u64 64),Z6832,(R (R Z1632 u28 28) u64 64),(R (R Z1632 u28 28) u64 64)⟩,⟨Z2589,(R (R Z7792 u44 44) u108 108),Z2589,Z2589⟩,Z3775⟩,⟨⟨Z678,(R (R Z5131 u20 20) u84 84),Z678,Z678⟩,⟨Z1837,Z6991,Z1837,Z1837⟩,(R u117 Z2764 117),Z4067⟩,⟨⟨(R u90 Z899 90),(R (R Z5265 u102 102) u120 120),(R u90 Z899 90),(R u90 Z899 90)⟩,⟨(R (R Z2082 u102 102) u120 120),Z7245,(R (R Z2082 u102 102) u120 120),(R (R Z2082 u102 102) u120 120)⟩,(R (R (R Z3094 u28 28) u44 44) u64 64),(R Z4435 u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z4567,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u117 Z1056 117),(R Z5515 u96 96),(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨Z2161,(R (R Z7279 u44 44) u108 108),Z2161,Z2161⟩,(R (R u63 (R Z3235 u61 61) 63) u64 64)⟩,⟨⟨Z287,(R (R Z4886 u76 76) u120 120),Z287,Z287⟩,⟨(R u91 Z1375 91),Z5756,(R u91 Z1375 91),(R u91 Z1375 91)⟩,⟨Z2440,Z7637,Z2440,Z2440⟩,Z3611⟩,⟨⟨(R u90 Z476 90),Z5031,(R u90 Z476 90),(R u90 Z476 90)⟩,⟨Z1732,(R (R Z6874 u44 44) u108 108),Z1732,Z1732⟩,⟨Z2645,(R (R Z7849 u44 44) u108 108),Z2645,Z2645⟩,Z3861⟩,⟨⟨(R u7 Z720 7),(R (R Z5157 u20 20) u84 84),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R u117 Z1914 117),Z7034,(R u117 Z1914 117),(R u117 Z1914 117)⟩,(R u117 Z2863 117),(R (R Z4142 u20 20) u84 84)⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z4683 u120 120),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1105,(R Z5617 u96 96),Z1105,Z1105⟩,⟨(R Z2236 u108 108),(R Z7356 u28 28),(R Z2236 u108 108),(R Z2236 u108 108)⟩,Z3375⟩,⟨⟨(R u71 Z325 71),Z4923,(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R Z1470 u61 61),(R Z5825 u120 120),(R Z1470 u61 61),(R Z1470 u61 61)⟩,⟨Z2489,Z7715,Z2489,Z2489⟩,Z3654⟩,⟨⟨Z548,(R (R Z5067 u20 20) u84 84),Z548,Z548⟩,⟨Z1770,Z6923,Z1770,Z1770⟩,Z2666,Z3883⟩,⟨⟨Z770,(R (R (R Z5180 u20 20) u84 84) u120 120),Z770,Z770⟩,⟨(R u7 Z1995 7),(R (R (R Z7133 u28 28) u44 44) u108 108),(R u7 Z1995 7),(R u7 Z1995 7)⟩,(R u57 Z2939 57),(R (R (R Z4178 u20 20) u84 84) u120 120)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R (R (R Z4759 u20 20) u76 76) u84 84),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R u7 Z1145 7),Z5691,(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨Z2339,(R (R (R Z7449 u28 28) u44 44) u108 108),Z2339,Z2339⟩,Z3428⟩,⟨⟨(R u7 Z341 7),Z4971,(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R u63 Z1562 63),(R (R Z6727 u44 44) u108 108),(R u63 Z1562 63),(R u63 Z1562 63)⟩,⟨(R u121 Z2542 121),(R (R (R Z7755 u28 28) u44 44) u108 108),(R u121 Z2542 121),(R u121 Z2542 121)⟩,Z3735⟩,⟨⟨Z646,(R (R (R Z5117 u20 20) u84 84) u96 96),Z646,Z646⟩,⟨Z1816,(R Z6972 u28 28),Z1816,Z1816⟩,(R Z2713 u120 120),(R (R Z4006 u76 76) u102 102)⟩,⟨⟨(R u1 Z828 1),(R Z5241 u96 96),(R u1 Z828 1),(R u1 Z828 1)⟩,⟨Z2044,Z7177,Z2044,Z2044⟩,(R u63 (R u57 Z3029 57) 63),Z4232⟩⟩,⟨⟨⟨(R (R Z192 u76 76) u84 84),(R (R Z4836 u76 76) u96 96),(R (R Z192 u76 76) u84 84),(R (R Z192 u76 76) u84 84)⟩,⟨(R Z1205 u20 20),(R Z5725 u102 102),(R Z1205 u20 20),(R Z1205 u20 20)⟩,⟨(R u126 Z2377 126),(R (R Z7484 u44 44) u108 108),(R u126 Z2377 126),(R u126 Z2377 126)⟩,Z3489⟩,⟨⟨(R u1 Z392 1),(R Z5004 u102 102),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u1 Z1672 1),(R Z6840 u28 28),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2599,(R (R Z7804 u44 44) u108 108),Z2599,Z2599⟩,Z3782⟩,⟨⟨Z683,(R (R Z5136 u20 20) u84 84),Z683,Z683⟩,⟨Z1848,Z7004,Z1848,Z1848⟩,(R (R u117 Z2770 117) u125 125),(R Z4080 u102 102)⟩,⟨⟨(R u90 Z910 90),Z5272,(R u90 Z910 90),(R u90 Z910 90)⟩,⟨(R u57 Z2095 57),(R Z7254 u28 28),(R u57 Z2095 57),(R u57 Z2095 57)⟩,(R Z3119 u122 122),(R (R Z4459 u96 96) u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4599,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u117 Z1067 117),(R (R Z5539 u102 102) u120 120),(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨Z2180,(R (R Z7288 u44 44) u108 108),Z2180,Z2180⟩,Z3326⟩,⟨⟨(R Z298 u102 102),(R (R Z4907 u20 20) u84 84),(R Z298 u102 102),(R Z298 u102 102)⟩,⟨(R u91 Z1385 91),(R Z5765 u120 120),(R u91 Z1385 91),(R u91 Z1385 91)⟩,⟨(R Z2451 u127 127),(R Z7650 u28 28),(R Z2451 u127 127),(R Z2451 u127 127)⟩,Z3616⟩,⟨⟨(R u90 Z486 90),Z5037,(R u90 Z486 90),(R u90 Z486 90)⟩,⟨Z1746,(R (R Z6880 u44 44) u108 108),Z1746,Z1746⟩,Z2649,Z3866⟩,⟨⟨(R u71 Z733 71),(R (R (R Z5162 u20 20) u84 84) u120 120),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨Z1928,Z7051,Z1928,Z1928⟩,Z2885,(R (R (R Z4146 u20 20) u84 84) u102 102)⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R Z4738 u76 76) u96 96),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1115,(R (R Z5629 u96 96) u120 120),Z1115,Z1115⟩,⟨(R Z2240 u108 108),Z7377,(R Z2240 u108 108),(R Z2240 u108 108)⟩,Z3382⟩,⟨⟨(R u71 Z329 71),Z4927,(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R (R (R Z1496 u89 89) u94 94) u125 125),(R Z5854 u120 120),(R (R (R Z1496 u89 89) u94 94) u125 125),(R (R (R Z1496 u89 89) u94 94) u125 125)⟩,⟨(R Z2501 u108 108),(R (R Z7728 u44 44) u108 108),(R Z2501 u108 108),(R Z2501 u108 108)⟩,Z3672⟩,⟨⟨(R (R Z572 u28 28) u44 44),(R (R (R Z5102 u20 20) u84 84) u96 96),(R (R Z572 u28 28) u44 44),(R (R Z572 u28 28) u44 44)⟩,⟨Z1788,(R (R Z6928 u44 44) u108 108),Z1788,Z1788⟩,Z2671,(R Z3895 u76 76)⟩,⟨⟨Z777,(R (R (R Z5190 u20 20) u84 84) u120 120),Z777,Z777⟩,⟨(R u71 Z2010 71),Z7147,(R u71 Z2010 71),(R u71 Z2010 71)⟩,(R u57 Z2946 57),(R (R Z4183 u20 20) u84 84)⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R (R (R Z4763 u20 20) u76 76) u84 84),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R u71 Z1161 71),(R Z5699 u120 120),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R Z2346 u125 125),(R (R Z7457 u44 44) u108 108),(R Z2346 u125 125),(R Z2346 u125 125)⟩,Z3445⟩,⟨⟨(R u71 Z361 71),(R (R Z4980 u96 96) u102 102),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R u91 Z1591 91),(R (R Z6760 u44 44) u108 108),(R u91 Z1591 91),(R u91 Z1591 91)⟩,⟨(R u121 (R u117 Z2550 117) 121),(R (R (R Z7764 u28 28) u44 44) u108 108),(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,Z3741⟩,⟨⟨Z651,(R (R (R Z5121 u20 20) u84 84) u96 96),Z651,Z651⟩,⟨Z1821,Z6979,Z1821,Z1821⟩,(R (R Z2717 u84 84) u120 120),(R Z4014 u76 76)⟩,⟨⟨(R u65 Z849 65),Z5252,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z2055,Z7195,Z2055,Z2055⟩,(R u121 Z3047 121),(R Z4379 u102 102)⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),(R (R Z4852 u76 76) u102 102),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R (R Z1232 u96 96) u120 120),(R Z5732 u102 102),(R (R Z1232 u96 96) u120 120),(R (R Z1232 u96 96) u120 120)⟩,⟨(R u126 Z2390 126),(R (R Z7518 u44 44) u108 108),(R u126 Z2390 126),(R u126 Z2390 126)⟩,Z3521⟩,⟨⟨(R u65 Z422 65),(R (R Z5009 u102 102) u120 120),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u65 Z1695 65),(R Z6845 u28 28),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R Z2608 u122 122),(R (R Z7813 u44 44) u108 108),(R Z2608 u122 122),(R Z2608 u122 122)⟩,Z3795⟩,⟨⟨(R Z699 u94 94),(R (R (R Z5141 u20 20) u84 84) u102 102),(R Z699 u94 94),(R Z699 u94 94)⟩,⟨Z1860,(R (R Z7018 u44 44) u108 108),Z1860,Z1860⟩,(R u62 Z2786 62),Z4091⟩,⟨⟨(R Z940 u20 20),(R Z5282 u120 120),(R Z940 u20 20),(R Z940 u20 20)⟩,⟨(R u121 Z2117 121),Z7260,(R u121 Z2117 121),(R u121 Z2117 121)⟩,(R u62 Z3191 62),(R Z4523 u102 102)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4624,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1079,(R Z5588 u96 96),Z1079,Z1079⟩,⟨(R Z2187 u122 122),(R (R Z7303 u44 44) u108 108),(R Z2187 u122 122),(R Z2187 u122 122)⟩,Z3337⟩,⟨⟨(R u7 Z309 7),(R (R Z4911 u20 20) u84 84),(R u7 Z309 7),(R u7 Z309 7)⟩,⟨(R u91 (R Z1390 u89 89) 91),Z5794,(R u91 (R Z1390 u89 89) 91),(R u91 (R Z1390 u89 89) 91)⟩,⟨Z2463,(R (R Z7683 u44 44) u108 108),Z2463,Z2463⟩,Z3620⟩,⟨⟨Z500,(R Z5054 u120 120),Z500,Z500⟩,⟨Z1758,Z6906,Z1758,Z1758⟩,Z2658,Z3875⟩,⟨⟨(R u71 Z742 71),(R (R Z5167 u20 20) u84 84),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1949,Z7073,Z1949,Z1949⟩,Z2897,(R (R Z4154 u20 20) u84 84)⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R Z4748 u76 76) u120 120),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R Z1127 u94 94),(R (R Z5640 u96 96) u120 120),(R Z1127 u94 94),(R Z1127 u94 94)⟩,⟨(R Z2316 u61 61),(R (R Z7392 u44 44) u108 108),(R Z2316 u61 61),(R Z2316 u61 61)⟩,Z3388⟩,⟨⟨(R u71 Z333 71),Z4931,(R u71 Z333 71),(R u71 Z333 71)⟩,⟨(R u62 Z1504 62),Z6057,(R u62 Z1504 62),(R u62 Z1504 62)⟩,⟨(R Z2506 u108 108),(R Z7739 u28 28),(R Z2506 u108 108),(R Z2506 u108 108)⟩,Z3691⟩,⟨⟨Z621,(R (R Z5107 u20 20) u84 84),Z621,Z621⟩,⟨Z1793,Z6939,Z1793,Z1793⟩,Z2678,(R Z3963 u120 120)⟩,⟨⟨Z799,Z5227,Z799,Z799⟩,⟨(R u71 Z2018 71),(R (R Z7154 u44 44) u108 108),(R u71 Z2018 71),(R u71 Z2018 71)⟩,(R (R (R u121 (R Z2964 u89 89) 121) u122 122) u125 125),(R Z4211 u102 102)⟩⟩,⟨⟨⟨Z159,(R (R Z4773 u76 76) u102 102),Z159,Z159⟩,⟨(R u71 Z1169 71),(R Z5710 u102 102),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R u62 Z2356 62),Z7468,(R u62 Z2356 62),(R u62 Z2356 62)⟩,Z3451⟩,⟨⟨(R u71 Z365 71),(R Z4984 u96 96),(R u71 Z365 71),(R u71 Z365 71)⟩,⟨(R (R Z1628 u28 28) u64 64),Z6791,(R (R Z1628 u28 28) u64 64),(R (R Z1628 u28 28) u64 64)⟩,⟨Z2582,(R (R Z7772 u44 44) u108 108),Z2582,Z2582⟩,Z3760⟩,⟨⟨Z657,(R (R (R Z5127 u20 20) u84 84) u102 102),Z657,Z657⟩,⟨Z1828,Z6987,Z1828,Z1828⟩,(R u117 Z2752 117),(R (R Z4039 u76 76) u120 120)⟩,⟨⟨Z864,(R Z5260 u102 102),Z864,Z864⟩,⟨(R Z2078 u102 102),Z7201,(R Z2078 u102 102),(R Z2078 u102 102)⟩,(R u121 (R u91 Z3060 91) 121),Z4399⟩⟩,⟨⟨⟨(R u71 (R u65 Z232 65) 71),(R Z4869 u76 76),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R (R (R u90 (R Z1336 u89 89) 90) u94 94) u122 122),(R Z5738 u102 102),(R (R (R u90 (R Z1336 u89 89) 90) u94 94) u122 122),(R (R (R u90 (R Z1336 u89 89) 90) u94 94) u122 122)⟩,⟨(R u63 Z2404 63),(R (R Z7562 u44 44) u108 108),(R u63 Z2404 63),(R u63 Z2404 63)⟩,Z3534⟩,⟨⟨(R Z436 u89 89),Z5015,(R Z436 u89 89),(R Z436 u89 89)⟩,⟨(R u65 Z1703 65),Z6856,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2613,(R (R Z7823 u44 44) u108 108),Z2613,Z2613⟩,Z3827⟩,⟨⟨(R Z704 u94 94),(R (R (R Z5146 u20 20) u84 84) u102 102),(R Z704 u94 94),(R Z704 u94 94)⟩,⟨Z1867,Z7026,Z1867,Z1867⟩,(R u62 Z2792 62),(R (R Z4123 u20 20) u84 84)⟩,⟨⟨(R u91 Z961 91),(R Z5295 u120 120),(R u91 Z961 91),(R u91 Z961 91)⟩,⟨(R u121 Z2125 121),Z7264,(R u121 Z2125 121),(R u121 Z2125 121)⟩,(R u126 Z3201 126),(R Z4531 u102 102)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p23311 ok23311)
