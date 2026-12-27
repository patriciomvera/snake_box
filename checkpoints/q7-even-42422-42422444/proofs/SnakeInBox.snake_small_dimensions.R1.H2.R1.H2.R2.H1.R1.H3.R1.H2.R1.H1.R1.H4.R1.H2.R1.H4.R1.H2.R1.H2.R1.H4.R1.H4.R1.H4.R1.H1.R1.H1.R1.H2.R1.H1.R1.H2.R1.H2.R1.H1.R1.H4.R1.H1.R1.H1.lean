import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H4_R1_H1_R1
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
private def s23766 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 8412634126500250615852) (lf 155653) (lf 155653)) (node (lf 1466419) (lf 8560036937906308562980) (lf 1466419) (lf 1466419)) (lf 745555) (lf 1693419988130267224)) (node (node (lf 1204243) (lf 8265123241897275113548) (lf 1204243) (lf 1204243)) (node (lf 516151) (lf 7969876242132420296752) (lf 516151) (lf 516151)) (lf 6510321755) (lf 3162411)) (node (node (lf 6375596055) (lf 101166210138120) (lf 6375596055) (lf 6375596055)) (node (lf 113812943986883) (lf 8560289157077627813956) (lf 113812943986883) (lf 113812943986883)) (lf 9445746397715736690848) (lf 3187075)) (node (node (lf 1333122667527847972) (lf 6125039690877872898070) (lf 1333122667527847972) (lf 1333122667527847972)) (lf 44535388872717) (lf 66527500755017) (lf 1884262))) (node (node (node (lf 13221601413) (lf 102266795671606) (lf 13221601413) (lf 13221601413)) (node (lf 1499191) (lf 8560145024297365651492) (lf 1499191) (lf 1499191)) (lf 14295916741) (lf 1153058409375531192)) (node (node (lf 1745053) (lf 125358553464916) (lf 1745053) (lf 1745053)) (node (lf 175925887369248) (lf 1044939579503476798) (lf 175925887369248) (lf 175925887369248)) (lf 15101304989) (lf 3522881)) (node (node (lf 123705863938193) (lf 104465953177608) (lf 123705863938193) (lf 123705863938193)) (lf 57730333745223) (lf 107598678076773038304280644) (lf 100066027552796)) (node (node (lf 26941055082509) (lf 6051252716781923729434) (lf 26941055082509) (lf 26941055082509)) (lf 8707854109071898132676) (lf 136355080077512) (lf 8412535038512355262492))) (node (node (node (lf 774704907479523460) (lf 8043699252721969889338) (lf 774704907479523460) (lf 774704907479523460)) (node (lf 135802505322647) (lf 972878685722574886) (lf 135802505322647) (lf 135802505322647)) (lf 8120967257) (lf 3547567)) (node (node (lf 120407060603027) (lf 738667307118723080) (lf 120407060603027) (lf 120407060603027)) (node (lf 46734412161093) (lf 972888582535184458) (lf 46734412161093) (lf 46734412161093)) (lf 1008928926708908190) (lf 3342673)) (node (node (lf 15235113123) (lf 936856480001851400) (lf 15235113123) (lf 15235113123)) (lf 119311039013063) (lf 1892455) (lf 136350985551916)) (node (node (lf 1062944631225090188) (lf 6494001599448057430048) (lf 1062944631225090188) (lf 1062944631225090188)) (lf 7449862223) (lf 1941733) (lf 8412634117704157593628))) (node (node (node (lf 2214731789) (lf 9150539933640156676168) (lf 2214731789) (lf 2214731789)) (node (lf 105015911211163) (lf 891813892698193962) (lf 105015911211163) (lf 105015911211163)) (lf 12765570287955624935450) (lf 3293455)) (node (node (lf 10805813403) (lf 936836688792256520) (lf 10805813403) (lf 10805813403)) (node (lf 125908377215173) (lf 8560172060188781084734) (lf 125908377215173) (lf 125908377215173)) (lf 141302345490649) (lf 3506533)) (node (node (lf 127005875364007) (lf 8560027917512914272268) (lf 127005875364007) (lf 127005875364007)) (lf 120410416455883) (lf 131407143526567) (lf 123158993305676)) (node (node (lf 12819226795) (lf 8191210140623480274976) (lf 12819226795) (lf 12819226795)) (lf 12396644407632368042000) (lf 1666395640378834994) (lf 7822239236948668891180)))) (node (node (node (node (lf 1597573) (lf 9150566939844758159404) (lf 1597573) (lf 1597573)) (node (lf 1466531) (lf 828759099465662500) (lf 1466531) (lf 1466531)) (lf 14698569923) (lf 141303956299961)) (node (node (lf 1466515) (lf 8412724216084984234060) (lf 1466515) (lf 1466515)) (node (lf 105015911309487) (lf 8560181059691454447664) (lf 105015911309487) (lf 105015911309487)) (lf 6510321749) (lf 3457325)) (node (node (lf 12819112095) (lf 972868784883023880) (lf 12819112095) (lf 12819112095)) (node (lf 1035941177416278210) (lf 8191327255104513048646) (lf 1035941177416278210) (lf 1035941177416278210)) (lf 15504023779) (lf 3416479)) (node (node (lf 102816082665643) (lf 828753600967917590) (lf 102816082665643) (lf 102816082665643)) (lf 114912724082885) (lf 8121032805) (lf 7379472334386467536924))) (node (node (node (lf 1188989885118226436) (lf 8265060179407863906358) (lf 1188989885118226436) (lf 1188989885118226436)) (node (lf 105015777091763) (lf 8560289139485441769508) (lf 105015777091763) (lf 105015777091763)) (lf 990910679573217476) (lf 1711431637323710524)) (node (node (lf 100066162565266) (lf 8412724223781565628506) (lf 100066162565266) (lf 100066162565266)) (node (lf 5033746499) (lf 936856486981271620) (lf 5033746499) (lf 5033746499)) (lf 8265136760400524181660) (lf 3227973)) (node (node (lf 123156108132496) (lf 114361557975048) (lf 123156108132496) (lf 123156108132496)) (lf 57729796874309) (lf 128108474425541) (lf 119857237147676)) (node (node (lf 97318390292645) (lf 828759098794573850) (lf 97318390292645) (lf 97318390292645)) (lf 8707854107422429315212) (lf 16040878251) (lf 7822257242551085383708))) (node (node (node (lf 918828892453707908) (lf 8265096210403906191418) (lf 918828892453707908) (lf 918828892453707908)) (node (lf 9076653869361651925142) (lf 8191210143922015158310) (lf 9076653869361651925142) (lf 9076653869361651925142)) (lf 123709622493385) (lf 3227913)) (node (node (lf 837756402579759250) (lf 738672804676943880) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 97926090784102505085681668) (lf 972891881070067792) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (lf 53332690018385) (lf 3490133)) (node (node (lf 11611185315) (lf 972886377069330440) (lf 11611185315) (lf 11611185315)) (lf 128107132035269) (lf 61029808136231) (lf 1490998)) (node (node (lf 4228259887) (lf 6494019613846566944800) (lf 4228259887) (lf 4228259887)) (lf 16040730831) (lf 15906676909) (lf 8265096193911231774748))) (node (node (node (lf 3288473609) (lf 9150593976835685220424) (lf 3288473609) (lf 3288473609)) (node (lf 104466155389082) (lf 909828291610361904) (lf 104466155389082) (lf 104466155389082)) (lf 122610379350171) (lf 3195163)) (node (node (lf 10805813389) (lf 747687700647411720) (lf 10805813389) (lf 10805813389)) (node (lf 117111747289221) (lf 8560181067388035842110) (lf 117111747289221) (lf 117111747289221)) (lf 141302345490593) (lf 3285391)) (node (node (lf 126456052433063) (lf 7010555458514021908492) (lf 126456052433063) (lf 126456052433063)) (lf 14698520779) (lf 131407143297191) (lf 125358553464916)) (node (node (lf 16040583343) (lf 7969885240535582031904) (lf 16040583343) (lf 16040583343)) (lf 123709085556937) (lf 1859795) (lf 7822257251347178405932)))) (node (node (node (node (lf 106663500726404) (lf 126455380754476) (lf 106663500726404) (lf 106663500726404)) (node (lf 12282388627) (lf 8560081973902582349860) (lf 12282388627) (lf 12282388627)) (lf 102762974726248130400632900) (lf 141303956185305)) (node (node (lf 14161207443) (lf 126457528238156) (lf 14161207443) (lf 14161207443)) (node (lf 105015844192414) (lf 8560289146082511536176) (lf 105015844192414) (lf 105015844192414)) (lf 6241820701) (lf 3473719)) (node (node (lf 14966579355) (lf 101166881308680) (lf 14966579355) (lf 14966579355)) (node (lf 1646665) (lf 8191291228506517274698) (lf 1646665) (lf 1646665)) (lf 1892579) (lf 3539325)) (node (node (lf 12550774955) (lf 891813891356016662) (lf 12550774955) (lf 12550774955)) (lf 121509793849541) (lf 128108608659657) (lf 8264916049926136627228))) (node (node (node (lf 9887797112474236461060) (lf 123157516910646) (lf 9887797112474236461060) (lf 9887797112474236461060)) (node (lf 135802505339063) (lf 7305703377987562766374) (lf 135802505339063) (lf 135802505339063)) (lf 6376022087) (lf 17181802716)) (node (node (lf 100066162565266) (lf 126458870415456) (lf 100066162565266) (lf 100066162565266)) (node (lf 15235326147) (lf 1071964475802632260) (lf 15235326147) (lf 15235326147)) (lf 794719) (lf 3162443)) (node (node (lf 11208532131) (lf 130854232637448) (lf 11208532131) (lf 11208532131)) (lf 57729259970569) (lf 130307766132901) (lf 1277980)) (node (node (lf 130303739125925) (lf 972878684917268506) (lf 130303739125925) (lf 130303739125925)) (lf 5436465223) (lf 130857723248810) (lf 102265050841116))) (node (node (node (lf 1433745) (lf 8265123232001670463546) (lf 1433745) (lf 1433745)) (node (lf 16711622839) (lf 8560181054193896308774) (lf 16711622839) (lf 16711622839)) (lf 123159866671304) (lf 3195149)) (node (node (lf 981886983952621714) (lf 720660604922314760) (lf 981886983952621714) (lf 981886983952621714)) (node (lf 117111478853827) (lf 1044953873154637912) (lf 117111478853827) (lf 117111478853827)) (lf 53332287299617) (lf 3318163)) (node (node (lf 15369347237) (lf 1044949469739221000) (lf 15369347237) (lf 15369347237)) (lf 972891882211819716) (lf 128108608643271) (lf 116561655005256)) (node (node (lf 4228243495) (lf 855785095008075808) (lf 4228243495) (lf 4228243495)) (lf 14966972615) (lf 7449927727) (lf 119857237147676))) (node (node (node (lf 5436219409) (lf 126457259802696) (lf 5436219409) (lf 5436219409)) (node (lf 4094124061) (lf 1044936280431722544) (lf 4094124061) (lf 4094124061)) (lf 122610245001371) (lf 3178785)) (node (node (lf 1302559) (lf 855774093314916360) (lf 1302559) (lf 1302559)) (node (lf 7822338331541218279556) (lf 8560262132181328658494) (lf 7822338331541218279556) (lf 7822338331541218279556)) (lf 141302345441489) (lf 3252619)) (node (node (lf 7046750245) (lf 882806691430170636) (lf 7046750245) (lf 7046750245)) (lf 981897982156300482) (lf 8781695141208057757862) (lf 123159932829786)) (node (node (lf 401453) (lf 8560289137286418513952) (lf 401453) (lf 401453)) (lf 8265082710607389065360) (lf 991349) (lf 102266124582956)))) (node (node (node (node (lf 2483134469) (lf 7822257256844736544822) (lf 2483134469) (lf 2483134469)) (node (lf 1515699) (lf 1044936279626416164) (lf 1515699) (lf 1515699)) (lf 121510599237843) (lf 1153058410315186392)) (node (node (lf 14295474323) (lf 119860995244116) (lf 14295474323) (lf 14295474323)) (node (lf 4228259873) (lf 909831590682116158) (lf 4228259873) (lf 4228259873)) (lf 14832853197) (lf 3350935)) (node (node (lf 1318945) (lf 936845484885409800) (lf 1318945) (lf 1318945)) (lf 40136939708425) (lf 1859747) (lf 3441023)) (node (node (lf 1417261) (lf 7305766419586253045782) (lf 1417261) (lf 1417261)) (lf 114912724033677) (lf 136355080093924) (lf 6863008536317934354460))) (node (node (node (lf 95118293049477) (lf 8043681238323460374586) (lf 95118293049477) (lf 95118293049477)) (node (lf 105015642841255) (lf 882806693175001126) (lf 105015642841255) (lf 105015642841255)) (lf 6510288981) (lf 25636356158)) (node (node (lf 10404368998033204142098) (lf 136354877866086) (lf 10404368998033204142098) (lf 10404368998033204142098)) (node (lf 14161633475) (lf 999907981276201030) (lf 14161633475) (lf 14161633475)) (lf 123710025195679) (lf 3178833)) (node (node (lf 11476983971) (lf 972881979022753800) (lf 11476983971) (lf 11476983971)) (lf 57730333745161) (lf 1062977070778040484) (lf 123156845821996)) (node (node (lf 130303739076749) (lf 6493992592248802672672) (lf 130303739076749) (lf 130303739076749)) (lf 6375989323) (lf 1941613) (lf 109961632350236))) (node (node (node (lf 1695919) (lf 9150503904843137646664) (lf 1695919) (lf 1695919)) (node (lf 11584834534455804051498) (lf 8560289140584953397286) (lf 11584834534455804051498) (lf 11584834534455804051498)) (lf 1794139) (lf 3162383)) (node (node (lf 51129505521691) (lf 792721498568917000) (lf 51129505521691) (lf 51129505521691)) (node (lf 125908377182403) (lf 1071984267011932264) (lf 125908377182403) (lf 125908377182403)) (lf 12986944727638820388896) (lf 3514795)) (node (node (lf 1368103) (lf 1071984262045827080) (lf 1368103) (lf 1368103)) (lf 1044953874766045380) (lf 131407277777063) (lf 1638472)) (node (node (lf 11879702695) (lf 999900283084193824) (lf 11879702695) (lf 11879702695)) (lf 53331750395977) (lf 131407076245678) (lf 126454307012636))) (node (node (node (lf 11879587985) (lf 8412670172889455689804) (lf 11879587985) (lf 11879587985)) (node (lf 1564735) (lf 8191210149419573297200) (lf 1564735) (lf 1564735)) (lf 999920078253801626) (lf 3326241)) (node (node (lf 6375612447) (lf 999889283538255880) (lf 6375612447) (lf 6375612447)) (node (lf 8412670172896167501956) (lf 8560181070686570725444) (lf 8412670172896167501956) (lf 8412670172896167501956)) (lf 9445746397716005191888) (lf 3449251)) (node (node (lf 3288637449) (lf 972878683977744396) (lf 3288637449) (lf 3288637449)) (lf 44535388921869) (lf 1908841) (lf 1835104)) (node (node (lf 97318457409680) (lf 7305658340891777351716) (lf 97318457409680) (lf 97318457409680)) (lf 1008921229187940496) (lf 16712130743) (lf 9150485875051465343020))))) (node (node (node (node (node (lf 548869) (lf 112161729380396) (lf 548869) (lf 548869)) (node (lf 3959873587) (lf 7010528450110397169700) (lf 3959873587) (lf 3959873587)) (lf 14698586323) (lf 206716307144808)) (node (node (lf 1812127763) (lf 8412697194487219961932) (lf 1812127763) (lf 1812127763)) (node (lf 516143) (lf 8560172052492199690288) (lf 516143) (lf 516143)) (lf 6241869909) (lf 3195179)) (node (node (lf 6375858207) (lf 882796790993436680) (lf 6375858207) (lf 6375858207)) (node (lf 127007083520195) (lf 7969930297422576746566) (lf 127007083520195) (lf 127007083520195)) (lf 9445746396616225063072) (lf 3219847)) (node (node (lf 1400875) (lf 6125057705276382412822) (lf 1400875) (lf 1400875)) (lf 51132727140365) (lf 8121032807) (lf 2031736))) (node (node (node (lf 1351813) (lf 9150422830154240180278) (lf 1351813) (lf 1351813)) (node (lf 34638307581975) (lf 8191291207615796346916) (lf 34638307581975) (lf 34638307581975)) (lf 14832836821) (lf 893021)) (node (node (lf 1745029) (lf 9150611997831264501844) (lf 1745029) (lf 1745029)) (node (lf 1597507) (lf 1071961177267748926) (lf 1597507) (lf 1597507)) (lf 14832804045) (lf 3547567)) (node (node (lf 88521290514576) (lf 107764488110088) (lf 88521290514576) (lf 88521290514576)) (lf 48933166964745) (lf 107598678076773038304280612) (lf 109961632350236)) (node (node (lf 33538393350157) (lf 6125039693076896153626) (lf 33538393350157) (lf 33538393350157)) (lf 8117504253868195217548) (lf 16040960203) (lf 100066027552796))) (node (node (node (lf 918820095555379332) (lf 8412634134196832010298) (lf 918820095555379332) (lf 918820095555379332)) (node (lf 135801968320663) (lf 999900283486847014) (lf 135801968320663) (lf 135801968320663)) (lf 8120901705) (lf 3383707)) (node (node (lf 120409073885339) (lf 765688905285599240) (lf 120409073885339) (lf 120409073885339)) (node (lf 55530505183301) (lf 999910180299456586) (lf 55530505183301) (lf 55530505183301)) (lf 123160269275294) (lf 3375445)) (node (node (lf 8338730055520019054755) (lf 972885277557686280) (lf 8338730055520019054755) (lf 8338730055520019054755)) (lf 128107132035271) (lf 61029942616135) (lf 109963377180726)) (node (node (lf 1062946280693858444) (lf 828753601639006240) (lf 1062946280693858444) (lf 1062946280693858444)) (lf 14027448523) (lf 1941709) (lf 8486421093999130017820))) (node (node (node (lf 3288473613) (lf 8265123239698251857992) (lf 3288473613) (lf 3288473613)) (node (lf 102816351084699) (lf 855785096081817648) (lf 102816351084699) (lf 102816351084699)) (lf 12765561280206010400794) (lf 3326223)) (node (node (lf 121506840682651) (lf 972865486348091400) (lf 121506840682651) (lf 121506840682651)) (node (lf 117111478853765) (lf 7674737351848366751806) (lf 117111478853765) (lf 117111478853765)) (lf 123710025179297) (lf 3539301)) (node (node (lf 100067236438178) (lf 828753600296828940) (lf 100067236438178) (lf 100067236438178)) (lf 13893214411) (lf 127008828350631) (lf 1671244)) (node (node (lf 16040452267) (lf 7969876233336327274528) (lf 16040452267) (lf 16040452267)) (lf 114912858317001) (lf 2023651) (lf 8043600165833586163756)))) (node (node (node (node (lf 1335443) (lf 8412724198492798189612) (lf 1335443) (lf 1335443)) (node (lf 1466515) (lf 7010555471708161441828) (lf 1466515) (lf 1466515)) (lf 14698569875) (lf 136905775456473)) (node (node (lf 1728659) (lf 123158993305676) (lf 1728659) (lf 1728659)) (node (lf 105015911309471) (lf 7969930285327948841008) (lf 105015911309471) (lf 105015911309471)) (lf 6510321741) (lf 3359031)) (node (node (lf 14966595743) (lf 999890383049900040) (lf 14966595743) (lf 14966595743)) (node (lf 126457260597442) (lf 8560262136579375169606) (lf 126457260597442) (lf 126457260597442)) (lf 1876195) (lf 3441021)) (node (node (lf 11745468587) (lf 828759098526138390) (lf 11745468587) (lf 11745468587)) (lf 121510062301387) (lf 7047258185) (lf 7527046286976412385308))) (node (node (node (lf 1155085) (lf 112162400469046) (lf 1155085) (lf 1155085)) (node (lf 101717107957927) (lf 8781695104366632828964) (lf 101717107957927) (lf 101717107957927)) (lf 6376071239) (lf 2105581)) (node (node (lf 10604437650) (lf 123159932829786) (lf 10604437650) (lf 10604437650)) (node (lf 13356277955) (lf 972885284000301124) (lf 13356277955) (lf 13356277955)) (lf 1826911) (lf 3342661)) (node (node (lf 123156108116112) (lf 118759604551688) (lf 123156108116112) (lf 123156108116112)) (lf 44535120437257) (lf 128108474425509) (lf 123155772080156)) (node (node (lf 97318390292621) (lf 7010555466210603302938) (lf 97318390292621) (lf 97318390292621)) (lf 8707854109071898083468) (lf 16040681643) (lf 8043618171436002656284))) (node (node (node (lf 647199) (lf 8412670162993851039802) (lf 647199) (lf 647199)) (node (lf 9076626847213796245654) (lf 8560145025396877279270) (lf 9076626847213796245654) (lf 9076626847213796245654)) (lf 136904298930389) (lf 3260681)) (node (node (lf 981871590655615122) (lf 747680004065902600) (lf 981871590655615122) (lf 981871590655615122)) (node (lf 97926681079912863791333380) (lf 1044949475108126800) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (lf 53332690018337) (lf 3359067)) (node (node (lf 125905692565667) (lf 1044943972181000200) (lf 125905692565667) (lf 125905692565667)) (lf 128107668906181) (lf 13208337187768711561254) (lf 109963645616186)) (node (node (lf 7449485359) (lf 7231916398394055458848) (lf 7449485359) (lf 7449485359)) (lf 13893198023) (lf 15906480301) (lf 8412670146501176623132))) (node (node (node (lf 5435957257) (lf 8486529204579442917448) (lf 5435957257) (lf 5435957257)) (node (lf 102816283967642) (lf 936849889374634032) (lf 102816283967642) (lf 102816283967642)) (lf 121510733373595) (lf 3244315)) (node (node (lf 14832378013) (lf 765702099425329160) (lf 14832378013) (lf 14832378013)) (node (lf 125907840311429) (lf 7969930293024530235454) (lf 125907840311429) (lf 125907840311429)) (lf 123709890961617) (lf 3309935)) (node (node (lf 1035927981531652258) (lf 7969786150348663422988) (lf 1035927981531652258) (lf 1035927981531652258)) (lf 13893198019) (lf 135805189808295) (lf 126458065109076)) (node (node (lf 1450033) (lf 8191246169420499304480) (lf 1450033) (lf 1450033)) (lf 123709085556881) (lf 1859763) (lf 8043618180232095678508)))) (node (node (node (node (lf 872488965) (lf 136350985551916) (lf 872488965) (lf 872488965)) (node (lf 12550824099) (lf 8781442902787499622436) (lf 12550824099) (lf 12550824099)) (lf 12544308438262711230546) (lf 141303956185273)) (node (node (lf 12013756563) (lf 136353133035596) (lf 12013756563) (lf 12013756563)) (node (lf 105015844126878) (lf 8781695110963702595632) (lf 105015844126878) (lf 105015844126878)) (lf 6241755165) (lf 3522871)) (node (node (lf 12819095703) (lf 855780690384781320) (lf 12819095703) (lf 12819095703)) (node (lf 44535120453701) (lf 8191327260602071187536) (lf 44535120453701) (lf 44535120453701)) (lf 15504007363) (lf 3359103)) (node (node (lf 12550791339) (lf 972878684648833046) (lf 12550791339) (lf 12550791339)) (lf 112713566560397) (lf 136904835915977) (lf 8412490002516081475612))) (node (node (node (lf 9887797121270329483268) (lf 125356540198966) (lf 9887797121270329483268) (lf 9887797121270329483268)) (node (lf 101717107859607) (lf 7969786164642314584102) (lf 101717107859607) (lf 101717107859607)) (lf 5570617367) (lf 7449862207)) (node (node (lf 1269787) (lf 136354475212896) (lf 1269787) (lf 1269787)) (node (lf 13624729795) (lf 909835988728627270) (lf 13624729795) (lf 13624729795)) (lf 6510338079) (lf 3195211)) (node (node (lf 11476967587) (lf 882809985133166600) (lf 11476967587) (lf 11476967587)) (lf 57730333810761) (lf 128108474179749) (lf 109962706092076)) (node (node (lf 97318390243469) (lf 1044936278955327514) (lf 97318390243469) (lf 97318390243469)) (lf 6376005711) (lf 130857723052202) (lf 7822320292945868685340))) (node (node (node (lf 1695889) (lf 119859250413626) (lf 1695889) (lf 1695889)) (node (lf 16644513974) (lf 7969930279830390702118) (lf 16644513974) (lf 16644513974)) (lf 136354476007636) (lf 3244301)) (node (node (lf 1286173) (lf 101165404733448) (lf 1286173) (lf 1286173)) (node (lf 125907571876035) (lf 1071975470918910040) (lf 125907571876035) (lf 125907571876035)) (lf 12986944728738600517712) (lf 3408225)) (node (node (lf 125905692565637) (lf 999917870841004040) (lf 125905692565637) (lf 125905692565637)) (lf 1044949476249747652) (lf 128108608643239) (lf 119860189937736)) (node (node (lf 7449468967) (lf 882806692772347936) (lf 7449468967) (lf 7449468967)) (lf 16040714439) (lf 1648378493358686254) (lf 8412724189696705167388))) (node (node (node (lf 10805715085) (lf 136352864600136) (lf 10805715085) (lf 10805715085)) (node (lf 499757) (lf 1071957878195994672) (lf 499757) (lf 499757)) (lf 120410684874907) (lf 3211553)) (node (node (lf 2214846491) (lf 891802890870751240) (lf 2214846491) (lf 2214846491)) (node (lf 8412634141899923931268) (lf 8560289153779092930622) (lf 8412634141899923931268) (lf 8412634141899923931268)) (lf 123709622460577) (lf 3375481)) (node (node (lf 3288653833) (lf 891813890684928012) (lf 3288653833) (lf 3288653833)) (lf 1679437) (lf 9076843046387410583718) (lf 1785946)) (node (node (lf 401425) (lf 6494001601647080685604) (lf 401425) (lf 401425)) (lf 941365585509941392) (lf 958565) (lf 7822320301741961707564)))) (node (node (node (node (lf 4630618117) (lf 8043618185729653817398) (lf 4630618117) (lf 4630618117)) (node (lf 1466533) (lf 1071957877390688292) (lf 1466533) (lf 1466533)) (lf 119311307530437) (lf 1153058410315186360)) (node (node (lf 1745043) (lf 8412724220483030745172) (lf 1745043) (lf 1745043)) (node (lf 175926021685296) (lf 936853188446388286) (lf 175926021685296) (lf 175926021685296)) (lf 14832853149) (lf 3375425)) (node (node (lf 6509830173) (lf 972874282441244680) (lf 6509830173) (lf 6509830173)) (lf 48933703852103) (lf 1876069) (lf 3506559)) (node (node (lf 26941055131685) (lf 7969849206241004863510) (lf 26941055131685) (lf 26941055131685)) (lf 121510062301325) (lf 128108541542600) (lf 7527091322972686172188))) (node (node (node (lf 112710479093893) (lf 109963645616186) (lf 112710479093893) (lf 112710479093893)) (node (lf 105015642841239) (lf 891813892429758502) (lf 105015642841239) (lf 105015642841239)) (lf 5973385289) (lf 17249018081)) (node (node (lf 10404369013426501156891) (lf 999887086058979360) (lf 10404369013426501156891) (lf 10404369013426501156891)) (node (lf 15235375299) (lf 1044943977549987910) (lf 15235375299) (lf 15235375299)) (lf 123160269373646) (lf 3211601)) (node (node (lf 12013854883) (lf 999903577189629960) (lf 12013854883) (lf 12013854883)) (lf 114912455614661) (lf 1044961022799544484) (lf 125355869110316)) (node (node (lf 792728653582860428) (lf 7453223284083444187168) (lf 792728653582860428) (lf 792728653582860428)) (lf 7449731147) (lf 7315693645) (lf 9150485866255372320796))) (node (node (node (lf 113261375897744) (lf 8265096218100487585864) (lf 113261375897744) (lf 113261375897744)) (node (lf 11584834534455804051482) (lf 828759099868315690) (lf 11584834534455804051482) (lf 11584834534455804051482)) (lf 52232909840411) (lf 3211535)) (node (node (lf 33537051025421) (lf 101165807435784) (lf 33537051025421) (lf 33537051025421)) (node (lf 117111747322053) (lf 7305793463174249873470) (lf 117111747322053) (lf 117111747322053)) (lf 123710025212121) (lf 3391845)) (node (node (lf 6912663591) (lf 6493974566855176880140) (lf 6912663591) (lf 6912663591)) (lf 1663051) (lf 135805324288199) (lf 136352864600136)) (node (node (lf 12819243183) (lf 1044936279357980704) (lf 12819243183) (lf 12819243183)) (lf 101553310987325458780586000) (lf 811091) (lf 136349911810076))) (node (node (node (lf 14027071633) (lf 8486457149184428113996) (lf 14027071633) (lf 14027071633)) (node (lf 4228341815) (lf 8560145030894435418160) (lf 4228341815) (lf 4228341815)) (lf 990912328639266970) (lf 3424553)) (node (node (lf 2080595991) (lf 1044925280483049480) (lf 2080595991) (lf 2080595991)) (node (lf 1630279) (lf 7969930296323065118788) (lf 1630279) (lf 1630279)) (lf 8302034753247350751392) (lf 3473785)) (node (node (lf 7046832165) (lf 1044936278015803404) (lf 7046832165) (lf 7046832165)) (lf 42336231399437) (lf 66527500755045) (lf 136354475212896)) (node (node (lf 97318457409680) (lf 7674593222366639472676) (lf 97318457409680) (lf 97318457409680)) (lf 1728595) (lf 16577781943) (lf 7822338316140471222316))))) (node (node (node (node (node (lf 1204357) (lf 8412670155297269645356) (lf 1204357) (lf 1204357)) (node (lf 1499315) (lf 7969759141945038684196) (lf 1499315) (lf 1499315)) (lf 14295916739) (lf 206716307144792)) (node (node (lf 1237139) (lf 8486484170782192386124) (lf 1237139) (lf 1237139)) (node (lf 34638576148527) (lf 7674737344151785357360) (lf 34638576148527) (lf 34638576148527)) (lf 6241869901) (lf 3244331)) (node (node (lf 10805829787) (lf 891803990382395400) (lf 10805829787) (lf 10805829787)) (node (lf 127007486189767) (lf 8560226107782356140102) (lf 127007486189767) (lf 127007486189767)) (lf 1859683) (lf 3375485)) (node (node (lf 1342097980676988962) (lf 6493992586751244533782) (lf 1342097980676988962) (lf 1342097980676988962)) (lf 59928820162573) (lf 7047274569) (lf 6715389547731715719196))) (node (node (node (lf 1613957) (lf 109963377180726) (lf 1613957) (lf 1613957)) (node (lf 1396149973036711974) (lf 8560226089090658467876) (lf 1396149973036711974) (lf 1396149973036711974)) (lf 14564368581) (lf 892989)) (node (node (lf 116558702723204) (lf 126458065109076) (lf 116558702723204) (lf 116558702723204)) (node (lf 4765294659) (lf 891820490707484740) (lf 4765294659) (lf 4765294659)) (lf 14832803997) (lf 3178821)) (node (node (lf 1008894837821505680) (lf 108863999754248) (lf 1008894837821505680) (lf 1008894837821505680)) (lf 57729259986953) (lf 107598678058756990325784612) (lf 112160655638556)) (node (node (lf 90673421238059478307651620) (lf 7305631313796454940698) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (lf 8707800064226900869260) (lf 16040960171) (lf 7379535384781250838556))) (node (node (node (lf 918828891648401540) (lf 112162668904506) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 7010591510958326464662) (lf 1044936279760633894) (lf 7010591510958326464662) (lf 7010591510958326464662)) (lf 66526963769429) (lf 3178761)) (node (node (lf 120409073901723) (lf 792710503452475400) (lf 120409073901723) (lf 120409073901723)) (node (lf 55531042054213) (lf 1044946176573243466) (lf 55531042054213) (lf 55531042054213)) (lf 122610177917086) (lf 3391829)) (node (node (lf 1351717) (lf 1044942872669356040) (lf 1351717) (lf 1351717)) (lf 128107668906183) (lf 61029942616103) (lf 112162400469046)) (node (node (lf 1433647) (lf 7674593220167616217120) (lf 1433647) (lf 1433647)) (lf 14027448519) (lf 1941677) (lf 112160655638556))) (node (node (node (lf 5435957261) (lf 119860189937736) (lf 5435957261) (lf 5435957261)) (node (lf 104466155454634) (lf 882806693846089776) (lf 104466155454634) (lf 104466155454634)) (lf 12765570287405265141786) (lf 3162391)) (node (node (lf 10537361549) (lf 999887084514967560) (lf 10537361549) (lf 10537361549)) (node (lf 125907571875973) (lf 7969885257028256448574) (lf 125907571875973) (lf 125907571875973)) (lf 141302345490641) (lf 3424615)) (node (node (lf 126455515504802) (lf 7969759128750899150860) (lf 126455515504802) (lf 126455515504802)) (lf 120410282221763) (lf 135805726941383) (lf 136353133035596)) (node (node (lf 12819226791) (lf 7453376406470775062560) (lf 12819226791) (lf 12819226791)) (lf 123709085573325) (lf 2023635) (lf 100067101294636)))) (node (node (node (node (lf 1597587) (lf 123156845821996) (lf 1597587) (lf 1597587)) (node (lf 12550856883) (lf 7305703376888051138596) (lf 12550856883) (lf 12550856883)) (lf 981901281160872082) (lf 136905775456441)) (node (node (lf 10403111059) (lf 125358016593996) (lf 10403111059) (lf 10403111059)) (node (lf 860289795624386718) (lf 8560226095687728234544) (lf 860289795624386718) (lf 860289795624386718)) (lf 6510321693) (lf 3408183)) (node (node (lf 10671579287) (lf 1044926379994693640) (lf 10671579287) (lf 10671579287)) (node (lf 126457663258823) (lf 8560289158177139441734) (lf 126457663258823) (lf 126457663258823)) (lf 15369789635) (lf 3473789)) (node (node (lf 102815948431523) (lf 855785094336987158) (lf 102815948431523) (lf 102815948431523)) (lf 130306155323595) (lf 8121032777) (lf 7822194192156302082076))) (node (node (node (lf 42334217805837) (lf 116560447045686) (lf 42334217805837) (lf 42334217805837)) (node (lf 105015777091751) (lf 828755801064947750) (lf 105015777091751) (lf 105015777091751)) (lf 6376071191) (lf 2105565)) (node (node (lf 12215050386) (lf 9150593986731289870426) (lf 12215050386) (lf 12215050386)) (node (lf 13624713411) (lf 999906881764573252) (lf 13624713411) (lf 13624713411)) (lf 6510338139) (lf 3162439)) (node (node (lf 2885984291) (lf 122058139484168) (lf 2885984291) (lf 2885984291)) (lf 57730333745221) (lf 125909316706469) (lf 125354795368476)) (node (node (lf 130304007577771) (lf 855785094605422618) (lf 130304007577771) (lf 130304007577771)) (lf 1695823) (lf 15235375275) (lf 8264979100320919928860))) (node (node (node (lf 1216014783430770704) (lf 8486457139288823463994) (lf 1216014783430770704) (lf 1216014783430770704)) (node (lf 9076653869361651826838) (lf 7674728331454972461094) (lf 9076653869361651826838) (lf 9076653869361651826838)) (lf 136903762026697) (lf 3326217)) (node (node (lf 981886983952629915) (lf 792716001010696200) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 97926681115943860034904068) (lf 1071971072872398928) (lf 97926681115943860034904068) (lf 97926681115943860034904068)) (lf 53332689952801) (lf 3391835)) (node (node (lf 15369281699) (lf 1071965570347876360) (lf 15369281699) (lf 15369281699)) (lf 128107668971721) (lf 13208364209916567142438) (lf 112162668904506)) (node (node (lf 3154468903) (lf 7453277327278972731424) (lf 3154468903) (lf 3154468903)) (lf 14966972619) (lf 1957999) (lf 8486457122796149047324))) (node (node (node (lf 3288604689) (lf 125357748158536) (lf 3288604689) (lf 3288604689)) (node (lf 499771) (lf 972878686393663536) (lf 499771) (lf 499771)) (lf 122610245066955) (lf 3277083)) (node (node (lf 14832345229) (lf 792723697592205320) (lf 14832345229) (lf 14832345229)) (node (lf 125908377182341) (lf 8191291221909447508030) (lf 125908377182341) (lf 125908377182341)) (lf 123709890961569) (lf 3482023)) (node (node (lf 3288653861) (lf 8560081960708442816524) (lf 3288653861) (lf 3288653861)) (lf 14698537163) (lf 9076870068535266394310) (lf 1736788)) (node (node (lf 3288719405) (lf 8560181050895361425440) (lf 3288719405) (lf 3288719405)) (lf 123709085524113) (lf 1728691) (lf 8264979109117012951084)))) (node (node (node (node (lf 2483101701) (lf 7379535399074901999670) (lf 2483101701) (lf 2483101701)) (node (lf 12550824083) (lf 855785095276511268) (lf 12550824083) (lf 12550824083)) (lf 12544308438262509879364) (lf 141303956054201)) (node (node (lf 14161240211) (lf 8265123246295321624660) (lf 14161240211) (lf 14161240211)) (node (lf 105015575691422) (lf 882809992917844030) (lf 105015575691422) (lf 105015575691422)) (lf 15101305051) (lf 3359035)) (node (node (lf 14966579351) (lf 882802288551657480) (lf 14966579351) (lf 14966579351)) (node (lf 48933166964805) (lf 8560262142076933308496) (lf 48933166964805) (lf 48933166964805)) (lf 15504007331) (lf 3383707)) (node (node (lf 12550758563) (lf 1044936278686892054) (lf 12550758563) (lf 12550758563)) (lf 121510062301381) (lf 136904835899593) (lf 8486276978811053899804))) (node (node (node (lf 95118293082253) (lf 126456051843126) (lf 95118293082253) (lf 95118293082253)) (node (lf 135802102669479) (lf 8560081975002093977638) (lf 135802102669479) (lf 135802102669479)) (lf 6375923735) (lf 25636487262)) (node (node (lf 50031738724379) (lf 126459138850916) (lf 50031738724379) (lf 50031738724379)) (node (lf 14161600707) (lf 936857586492899398) (lf 14161600707) (lf 14161600707)) (lf 778331) (lf 3244363)) (node (node (lf 12013838499) (lf 891817184522125320) (lf 12013838499) (lf 12013838499)) (lf 48933703852041) (lf 130307497435301) (lf 112161729380396)) (node (node (lf 130304007577765) (lf 7969849208440028119066) (lf 130304007577765) (lf 130304007577765)) (lf 7449747535) (lf 129757540335786) (lf 8265042150715703230492))) (node (node (node (lf 1433759) (lf 123157785346106) (lf 1433759) (lf 1433759)) (node (lf 1531963) (lf 8560226090190170095654) (lf 1531963) (lf 1531963)) (lf 136354006204616) (lf 3260685)) (node (node (lf 18143888236557) (lf 738678302235164680) (lf 18143888236557) (lf 18143888236557)) (node (lf 117111747289283) (lf 1044957171689521246) (lf 117111747289283) (lf 117111747289283)) (lf 12986944728738600517664) (lf 3440993)) (node (node (lf 15369281669) (lf 1044953867785797640) (lf 15369281669) (lf 15369281669)) (lf 1044953874296258756) (lf 135805726957799) (lf 123158724870216)) (node (node (lf 7449600047) (lf 891813892027105312) (lf 7449600047) (lf 7449600047)) (lf 16040845519) (lf 16040911055) (lf 123155772080156))) (node (node (node (lf 11879456909) (lf 8043735291414593568844) (lf 11879456909) (lf 11879456909)) (node (lf 499741) (lf 7453340386469849055280) (lf 499741) (lf 499741)) (lf 999920078253867210) (lf 3244321)) (node (node (lf 2214846487) (lf 936838887815544840) (lf 2214846487) (lf 2214846487)) (node (lf 8412670170696942895236) (lf 7674737355146901635140) (lf 8412670170696942895236) (lf 8412670170696942895236)) (lf 141302345441441) (lf 3408249)) (node (node (lf 7046832167) (lf 909828289194442764) (lf 7046832167) (lf 7046832167)) (lf 44535388921925) (lf 9076870068535266164902) (lf 125359358771296)) (node (node (lf 97318457409680) (lf 828753601907441700) (lf 97318457409680) (lf 97318457409680)) (lf 1008921229322190992) (lf 958549) (lf 8265042159511796252716)))) (node (node (node (node (lf 1155205) (lf 8264979114614571089974) (lf 1155205) (lf 1155205)) (node (lf 1515685) (lf 7969849213937586257956) (lf 1515685) (lf 1515685)) (lf 14564368595) (lf 1153058410315055288)) (node (node (lf 1286277) (lf 123159530176596) (lf 1286277) (lf 1286277)) (node (lf 175926021685280) (lf 972881985465417790) (lf 175926021685280) (lf 175926021685280)) (lf 15101305045) (lf 3408193)) (node (node (lf 10625756950164884652048) (lf 1044931877552914440) (lf 10625756950164884652048) (lf 10625756950164884652048)) (lf 57729796874311) (lf 57731139018789) (lf 3539327)) (node (node (lf 26941055131661) (lf 8191210135125922136086) (lf 26941055131661) (lf 26941055131661)) (lf 130306155323533) (lf 1117020816129425608) (lf 8043600157037493141532))) (node (node (node (lf 112711552835717) (lf 9150485882748046737466) (lf 112711552835717) (lf 112711552835717)) (node (lf 105015642742935) (lf 909828290939273254) (lf 105015642742935) (lf 105015642742935)) (lf 8120901717) (lf 17249009888)) (node (node (lf 102815008792731) (lf 101166210785318) (lf 102815008792731) (lf 102815008792731)) (node (lf 8338874188302428700867) (lf 1071965575314260038) (lf 8338874188302428700867) (lf 8338874188302428700867)) (lf 1008928926708908190) (lf 3244369)) (node (node (lf 15235080355) (lf 1044939574134423560) (lf 15235080355) (lf 15235080355)) (lf 119310502125765) (lf 1062975421309026468) (lf 126455380754476)) (node (node (lf 1062946280693907620) (lf 8191093047033168429088) (lf 1062946280693907620) (lf 1062946280693907620)) (lf 6375989319) (lf 7315693613) (lf 7822338307344378200092))) (node (node (node (lf 1187857) (lf 8412670170690432434248) (lf 1187857) (lf 1187857)) (node (lf 105015911276715) (lf 7969786166841337839658) (lf 105015911276715) (lf 105015911276715)) (lf 12765570287955625001034) (lf 3244303)) (node (node (lf 51129505521677) (lf 891800691847462920) (lf 51129505521677) (lf 51129505521677)) (node (lf 125907840344261) (lf 7969876249829001691198) (lf 125907840344261) (lf 125907840344261)) (lf 123710025212113) (lf 3424613)) (node (node (lf 100617059360931) (lf 7010501415318493364236) (lf 100617059360931) (lf 100617059360931)) (lf 12175256455500821782594) (lf 128108608413863) (lf 116561923440716)) (node (node (lf 16040468655) (lf 7674701306558673305632) (lf 16040468655) (lf 16040468655)) (lf 12396576851988690042896) (lf 811059) (lf 7379517379178834346028))) (node (node (node (lf 14027202705) (lf 116561923440716) (lf 14027202705) (lf 14027202705)) (node (lf 4228341807) (lf 7305793455477668479024) (lf 4228341807) (lf 4228341807)) (lf 999919527894007962) (lf 3457321)) (node (node (lf 4228112411) (lf 1071946878649925640) (lf 4228112411) (lf 4228112411)) (node (lf 6912811079) (lf 8560226106682844512324) (lf 6912811079) (lf 6912811079)) (lf 9445746397716005191840) (lf 3506553)) (node (node (lf 7046733833) (lf 7969849200743446724620) (lf 7046733833) (lf 7046733833)) (lf 51132727140421) (lf 57731273498697) (lf 1867876)) (node (node (lf 11879694480) (lf 7969741127546529169444) (lf 11879694480) (lf 11879694480)) (lf 696403) (lf 136356019617974) (lf 8043699245025388494892))))) (node (node (node (node (node (lf 1335429) (lf 116559775957036) (lf 1335429) (lf 1335429)) (node (lf 1532083) (lf 8560054952304818077732) (lf 1532083) (lf 1532083)) (lf 14295916691) (lf 141303956299993)) (node (node (lf 1269907) (lf 119860458373196) (lf 1269907) (lf 1269907)) (node (lf 4228341815) (lf 7969885249331675054128) (lf 4228341815) (lf 4228341815)) (lf 6241869853) (lf 3391789)) (node (node (lf 10805829783) (lf 936839987327189000) (lf 10805829783) (lf 10805829783)) (node (lf 113263121064130) (lf 8781587036667273412678) (lf 113263121064130) (lf 113263121064130)) (lf 6913040483) (lf 3391869)) (node (node (lf 1342104577880981547) (lf 6494001593950499291158) (lf 1342104577880981547) (lf 1342104577880981547)) (lf 51132458639373) (lf 66527500738633) (lf 6862963500321660567580))) (node (node (node (lf 13221798021) (lf 8043699250522946633782) (lf 13221798021) (lf 13221798021)) (node (lf 1396149973036613654) (lf 8560262117887677497380) (lf 1396149973036613654) (lf 1396149973036613654)) (lf 14832804037) (lf 761917)) (node (node (lf 1252030385236402194) (lf 136353669906516) (lf 1252030385236402194) (lf 1252030385236402194)) (node (lf 5033730115) (lf 909834889216999492) (lf 5033730115) (lf 5033730115)) (lf 14832738461) (lf 3195205)) (node (node (lf 123156108132508) (lf 111063023042568) (lf 123156108132508) (lf 123156108132508)) (lf 48933703852101) (lf 107598678076773038304034852) (lf 116558702215196)) (node (node (lf 90673421238059478307602444) (lf 828753601236353050) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (lf 8707854109071898132620) (lf 15906463915) (lf 7527109337371195686940))) (node (node (node (lf 918828892453732493) (lf 8043735281518988918842) (lf 918828892453732493) (lf 918828892453732493)) (node (lf 9076653869361651925158) (lf 1071957877524906022) (lf 9076653869361651925158) (lf 9076653869361651925158)) (lf 66526426865737) (lf 3211529)) (node (node (lf 120409073868947) (lf 101164465094664) (lf 120409073868947) (lf 120409073868947)) (node (lf 55531042086981) (lf 1071967774337515594) (lf 55531042086981) (lf 55531042086981)) (lf 1843297) (lf 3424597)) (node (node (lf 6778363941) (lf 936857579513495560) (lf 6778363941) (lf 6778363941)) (lf 119311039013061) (lf 57731273252903) (lf 123157516910646)) (node (node (lf 3288719403) (lf 8560036935707285307424) (lf 3288719403) (lf 3288719403)) (lf 14966989007) (lf 15906676941) (lf 8043735265026314502172))) (node (node (node (lf 2214731785) (lf 123158724870216) (lf 2214731785) (lf 2214731785)) (node (lf 104466155454618) (lf 891813893100847152) (lf 104466155454618) (lf 104466155454618)) (lf 122610379350219) (lf 3162395)) (node (node (lf 14832345243) (lf 1044923081459761160) (lf 14832345243) (lf 14832345243)) (node (lf 125908377247941) (lf 8191246185913173721150) (lf 125908377247941) (lf 125908377247941)) (lf 123710025113761) (lf 3457383)) (node (node (lf 126456052375714) (lf 8560054939110678544396) (lf 126456052375714) (lf 126456052375714)) (lf 13758980291) (lf 135805726941351) (lf 123159530176596)) (node (node (lf 16040452263) (lf 7674737335355692335136) (lf 16040452263) (lf 16040452263)) (lf 123709085573321) (lf 2023603) (lf 7527109346167288709164)))) (node (node (node (node (lf 1597603) (lf 125355869110316) (lf 1597603) (lf 1597603)) (node (lf 12282388643) (lf 7969786163542802956324) (lf 12282388643) (lf 12282388643)) (lf 1744981) (lf 136905775325369)) (node (node (lf 12013723795) (lf 9150611993433217990732) (lf 12013723795) (lf 12013723795)) (node (lf 105015844192430) (lf 8560262124484747264048) (lf 105015844192430) (lf 105015844192430)) (lf 6241820749) (lf 3424567)) (node (node (lf 12819095707) (lf 792726996127137800) (lf 12819095707) (lf 12819095707)) (node (lf 126457663250626) (lf 8781695123058330501190) (lf 126457663250626) (lf 126457663250626)) (lf 15369789603) (lf 3506557)) (node (node (lf 11611234467) (lf 882806692101259286) (lf 11611234467) (lf 11611234467)) (lf 114912724082829) (lf 136904835916005) (lf 8043555121041219354652))) (node (node (node (lf 9887652997286160605188) (lf 119858981978166) (lf 9887652997286160605188) (lf 9887652997286160605188)) (node (lf 105015777091735) (lf 828759099599880230) (lf 105015777091735) (lf 105015777091735)) (lf 5973270551) (lf 1941725)) (node (node (lf 12215107735) (lf 125359358771296) (lf 12215107735) (lf 12215107735)) (node (lf 14161584323) (lf 1044942878038360132) (lf 14161584323) (lf 14161584323)) (lf 6510338139) (lf 3227975)) (node (node (lf 2886000675) (lf 127555697704968) (lf 2886000675) (lf 2886000675)) (lf 48933166948361) (lf 130307766132933) (lf 126454307012636)) (node (node (lf 95119232770189) (lf 882806692369694746) (lf 95119232770189) (lf 95119232770189)) (lf 5436465227) (lf 130857723248842) (lf 8412553052910864777244))) (node (node (node (lf 1302673) (lf 116560715481146) (lf 1302673) (lf 1302673)) (node (lf 9076653868811560468630) (lf 7969876236634862157862) (lf 9076653868811560468630) (lf 9076653868811560468630)) (lf 136904298930377) (lf 3178765)) (node (node (lf 981886983818403986) (lf 101165136265224) (lf 981886983818403986) (lf 981886983818403986)) (node (lf 112713432342723) (lf 999917876880851032) (lf 112713432342723) (lf 112713432342723)) (lf 53332555735073) (lf 3440987)) (node (node (lf 11611185285) (lf 972891874627551240) (lf 11611185285) (lf 11611185285)) (lf 8560262142083443769540) (lf 131407277777123) (lf 1523770)) (node (node (lf 4228243499) (lf 8560081971703559094304) (lf 4228243499) (lf 4228243499)) (lf 16040714443) (lf 7449927759) (lf 116558702215196))) (node (node (node (lf 5436088337) (lf 9150611991234194735176) (lf 5436088337) (lf 5436088337)) (node (lf 4094124077) (lf 999900284157935664) (lf 4094124077) (lf 4094124077)) (lf 122610245066907) (lf 3391773)) (node (node (lf 990879889489084556) (lf 101166075904008) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 8412670172896167502018) (lf 8191327250706466537534) (lf 8412670172896167502018) (lf 8412670172896167502018)) (lf 123709890896033) (lf 3391859)) (node (node (lf 2617548809) (lf 855785093665898508) (lf 2617548809) (lf 2617548809)) (lf 14698504387) (lf 9076870068535266394278) (lf 136353669906516)) (node (node (lf 401455) (lf 8560226086891635212320) (lf 401455) (lf 401455)) (lf 1008921229322191048) (lf 135255098540210) (lf 8412553061706957799468)))) (node (node (node (node (lf 4630585349) (lf 7527109351664846848054) (lf 4630585349) (lf 4630585349)) (node (lf 12416606373) (lf 891813892295540772) (lf 12416606373) (lf 12416606373)) (lf 12544308438262711230532) (lf 136904835801273)) (node (node (lf 1286291) (lf 8412697198885266473044) (lf 1286291) (lf 1286291)) (node (lf 4228358177) (lf 891817192172601406) (lf 4228358177) (lf 4228358177)) (lf 14832853205) (lf 3391803)) (node (node (lf 14966841503) (lf 891809487940616200) (lf 14966841503) (lf 14966841503)) (node (lf 57729259987013) (lf 8560289168072744091736) (lf 57729259987013) (lf 57729259987013)) (lf 1859779) (lf 3408255)) (node (node (lf 837765199746654370) (lf 1071957876451164182) (lf 837765199746654370) (lf 837765199746654370)) (lf 130306155323589) (lf 1117020816129425608) (lf 94568469331996))) (node (node (node (lf 112710479126669) (lf 7822320309438543102010) (lf 112710479126669) (lf 112710479126669)) (node (lf 135802102669463) (lf 855785095410728998) (lf 135802102669463) (lf 135802102669463)) (lf 1777753) (lf 25636487230)) (node (node (lf 10404224882845128286226) (lf 136354743648356) (lf 10404224882845128286226) (lf 10404224882845128286226)) (node (lf 15235342531) (lf 972886383511928902) (lf 15235342531) (lf 15235342531)) (lf 123710025195727) (lf 3342667)) (node (node (lf 15235063971) (lf 936853181466918920) (lf 15235063971) (lf 15235063971)) (lf 57729796874249) (lf 1062977070778040516) (lf 116559775957036)) (node (node (lf 130304007577741) (lf 6125057710773940551712) (lf 130304007577741) (lf 130304007577741)) (lf 5302214727) (lf 130857051963562) (lf 8486403079600620503068))) (node (node (node (lf 1695903) (lf 125356808634426) (lf 1695903) (lf 1695903)) (node (lf 34638576050203) (lf 8560262118987189125158) (lf 34638576050203) (lf 34638576050203)) (lf 136354476007624) (lf 3326221)) (node (node (lf 33537319477275) (lf 747685501624123400) (lf 33537319477275) (lf 33537319477275)) (node (lf 125907840311491) (lf 1071978769453793374) (lf 125907840311491) (lf 125907840311491)) (lf 12986944728738600452128) (lf 3490145)) (node (node (lf 1026915284114751620) (lf 1044957166320730120) (lf 1026915284114751620) (lf 1026915284114751620)) (lf 1044953874766045382) (lf 131407277777095) (lf 125357748158536)) (node (node (lf 11879702699) (lf 972878685319921696) (lf 11879702699) (lf 11879702699)) (lf 1712209) (lf 16040911023) (lf 125354795368476))) (node (node (node (lf 14026940557) (lf 8265096220299510841420) (lf 14026940557) (lf 14026940557)) (node (lf 4094009373) (lf 7969849220534656024624) (lf 4094009373) (lf 4094009373)) (lf 999920078253867162) (lf 3277089)) (node (node (lf 4228128799) (lf 972867685371379720) (lf 4228128799) (lf 4228128799)) (node (lf 8412670172895966150788) (lf 7969885260326791331908) (lf 8412670172895966150788) (lf 8412670172895966150788)) (lf 141302345375905) (lf 3424633)) (node (node (lf 7046750217) (lf 936849886958714892) (lf 7046750217) (lf 7046750217)) (lf 59928820162635) (lf 9076870067985174806694) (lf 126458870415456)) (node (node (lf 11879694508) (lf 7010510435711887654948) (lf 11879694508) (lf 11879694508)) (lf 1008921229322158224) (lf 16712130791) (lf 109962706092076)))) (node (node (node (node (lf 11074117765) (lf 8486340043499488362550) (lf 11074117765) (lf 11074117765)) (node (lf 12349489316) (lf 8191210142822503530532) (lf 12349489316) (lf 12349489316)) (lf 14832804051) (lf 1121531562716496056)) (node (node (lf 14295474309) (lf 9150593983432754987092) (lf 14295474309) (lf 14295474309)) (node (lf 175926021586976) (lf 999903583229689918) (lf 175926021586976) (lf 175926021586976)) (lf 15101305037) (lf 3440961)) (node (node (lf 123705863954589) (lf 1071953475719790600) (lf 123705863954589) (lf 123705863954589)) (lf 44535120453641) (lf 59930162274341) (lf 94568469331996)) (node (node (lf 24741897609229) (lf 8560145016600784257046) (lf 24741897609229) (lf 24741897609229)) (lf 130305886822541) (lf 136355080093896) (lf 8264961085922410414108))) (node (node (node (lf 112711552966797) (lf 7822338323837052616762) (lf 112711552966797) (lf 112711552966797)) (node (lf 135802505322663) (lf 936849888703545382) (lf 135802505322663) (lf 135802505322663)) (lf 6510288969) (lf 3514795)) (node (node (lf 102814874558611) (lf 101166881873968) (lf 102814874558611) (lf 102814874558611)) (node (lf 1613893) (lf 936859785516154954) (lf 1613893) (lf 1613893)) (lf 123160269373598) (lf 3293521)) (node (node (lf 12013887651) (lf 891820483057057800) (lf 12013887651) (lf 12013887651)) (lf 128106595147973) (lf 1062977070777794724) (lf 1409068)) (node (node (lf 1062946280693907596) (lf 8560027928508030550048) (lf 1062946280693907596) (lf 1062946280693907596)) (lf 7449731143) (lf 7315497005) (lf 8265060165114212745244))) (node (node (node (lf 1140957193) (lf 116561655005256) (lf 1140957193) (lf 1140957193)) (node (lf 105015911276699) (lf 8560081977201117233194) (lf 105015911276699) (lf 105015911276699)) (lf 12765570287955625000986) (lf 3260687)) (node (node (lf 10478164998020239958042) (lf 909815090625380360) (lf 10478164998020239958042) (lf 10478164998020239958042)) (node (lf 112713432342661) (lf 8191237178713918963774) (lf 112713432342661) (lf 112713432342661)) (lf 123710025179345) (lf 3457381)) (node (node (lf 127005875298467) (lf 7969732107153134878732) (lf 127005875298467) (lf 127005875298467)) (lf 1486230763086635074) (lf 131407143526599) (lf 119860458373196)) (node (node (lf 11745452199) (lf 7969849211738563002400) (lf 11745452199) (lf 11745452199)) (lf 12396644407632502259728) (lf 679987) (lf 7527091331768779194412))) (node (node (node (lf 936845490254913676) (lf 9150539935839179931724) (lf 936845490254913676) (lf 936845490254913676)) (node (lf 516155) (lf 7674728336952530599984) (lf 516155) (lf 516155)) (lf 1810525) (lf 3522857)) (node (node (lf 6375596059) (lf 792724797103849480) (lf 6375596059) (lf 6375596059)) (node (lf 12027736546106405347394) (lf 8560262135479863541828) (lf 12027736546106405347394) (lf 12027736546106405347394)) (lf 9445746397716005126304) (lf 3539321)) (node (node (lf 7046832137) (lf 6125012669280108625942) (lf 7046832137) (lf 7046832137)) (lf 59928820162629) (lf 7047274597) (lf 136354743648356)) (node (node (lf 11879678096) (lf 8191102056431446442020) (lf 11879678096) (lf 11879678096)) (lf 6107603027) (lf 2039929) (lf 8265060173910305767468))))))
set_option maxRecDepth 524288 in
private def p23766 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x70262ac1db03f9300e0ed81171805314e0528089043d31462ec85110b6930960898c24989f1c2417a4c4d87aa30ca625c3d10619312628585b4988f0f441834c45870200c2621c3c5060d3106268811c987f155c1874217842e17ba61ec3c507e130ee028804f05250e6e0dc863081db01dc076839b008530e615582f0986f003c1794b6b96d6055a61ac6b1177530ce0f485d898630aac1874c2f840e09aa25fc3d3097d30b603483350e0130ae1e2830e98530e740224c278b8a06f25fbc6a10c512fc60f4829297cf0aac19f82f496f7170c3184b73822602ba591c07707320112388c2ab05e91c2615882af0bdd1c1e00f81b9073e0112381c0ff0d611c061da83dc849b07a414a4245848a179c12646f980d62fda377c3b317cd1bb62bc8b7a8dd70ec45f846e9866a2dca292c5f30a49105e2fa8416882b17d420a44138bea104a208c5f508211b9e13a8b228a4f17cc29345218be61482291c5f30a451b9637c86e48d1f1be4347467b8df219ea36cc7090e0d1a1e38486868cdf1c2433746b18e021bba351c7010d611a8635186a08cff1a8c33f46d78db21b5a364c6d90d911b7e37686e68d831bb436f46998d321b02355c6990d551b4636886ea8cef1ba433b46a78e061a9a314c7110c511c3e38786288e0f1c1c314470b8e1618a2053c083014d2e8e2fb8ba296b301ec5ac4b6985662da2612c1e91779308e08380ae9843145c0084c1f810a02b260ec5cb0379306e2e583a089db13b427a86309833042c2718124982f042c2624c158b8a06fa609c07b07e5304613f881a8d6f1a6435b46678e02199a607c063034200640174c0d810e0042605c10700b530260988156980f013c02984c4980b0f442bb465f84fe2082026c65f0099300e03e83c700b52f165e2803298030a043cc4bef83ba07f232cc04d0cb21c045f74bff8d5a19125fec5f116651ace38186b297f7075c02d4bf980ea076402d4bf786560f6a5fac05303f92fce009803297e30c7c17f4bef8d720f72331c66300992fb6027805503f12d462668b5097d708bc35e46ef8cb201322f0c7090dde17825f4c017066200a25f3c4cd07bd2f96027805503f91bc608a80aa8d531bc43544bc5978a013232dc65b00992d4602683df16a219625f1c05f005e00a45f0c22f0ca52f7e2408401095a117a33ec603030219f437d46038be2180a5eec27303e20a825edc26d04fe0a6a34bc7090d2d2f6636086990cad2f5e03a81b303e92f1e03a81b3178d2f5637b869e97a707640b14bd18c0618a437a87090e0d19f6376867c8c7f18fc3644bcf83b22ec25e6c7170d9b1c24366471586860fca34dc08701a11a5612d86950e2a1a6a37bc6f90ded1986330804c8d8b1c2436246438536190c34a4bcb896218e25e4c57b0e19096e101828704b52efe0398bbe901312d44044bbd8792016a389c04f17691a0e0c2804d177a1a0a340c7010d01192633a822f8de21922054c113045e02a2328c7030ca11c1631c86290e0a1c4a5e3c01f00812f1632c87010c9d197632e804c9787013417f865d0d5f1bc43574bc18786016a5dfc0e9176919963808664976f01345db86448cdb1ba433640a781f6029a334c7030cd11ab638086ac977b1c0c32d4bbb8ce20472054c08501512ee604680d0976f1c0432c4bb5803a01025d9c1e5176304c40b14baf83ca2eb60988164975718dc598860085230f44262428f852201541474ba980ae0a4a5d3c2db0d27128c21446418c821a4a5d2c13b027a17ba5d1c44d1743164c30c463f8c7e1bf234dc69b05392e665cc86f29723045c5c9829289af18a426b8b910e0d2e7e2fc82510c392e765b580108c87190c34d4b9b8d362e6632187130c712e5e099801f02ad2e5634d868b8e2a1a2a5c9c05909852e4638486d28d8f1be436346cb8046055a361c6c30e2a1b2a5c7c4a7006e04840774b8d8946171c17383a09717112c31d86189713170c24c836907411b5630083f989a61bdc37c86d487df0fbc02983f8970f14dc3178428970b0a041124b83800a00341784b81826a04cc1354b4d85662d325bfc8930af622425bdcb7b129e0c744a44b7d8c7618825bdcb7312a20c844a34b79809e014c2604b7787a2045425e4b7580a6015c0924b7386660c6c4a54b7186122dbe2a8855b0bdd2db6103821e8dbb18a436e86f90e152dae09a81370bdd2da61e5830696cf18642fb830e96cb022c2064b63893e0e9a5b0c5f70c3d2d7e04280a48257127c1d541278256013c0934b5d889e18825adc5cb0c612d662738b57878e0fda5aac5a10b3617dc2f74b5380f207f25a8c7010d712d3e0ee85d8969b0f2c1b84b4b89ee13bc31844e589ca13743184b45855a2d125a4c3c5067612fe1558308897712fc02b84ba968f042c27383c709812d161c483c306e12d0e314829b0e0e1c2434e4b4182aa05340084b3f894e18c259ec45d0c521b2c382c7150e092cee09c81968e1b17c430185230dea1b6e38486da8d1318a434486ed0e192ce62e5849f0c612cde1f383ed00b52cd62f885730aee15e42e68b338c0618dc598c6f3165f1c543894b2d812a032a595c5e90bca15cc2b68b2983ce058a593c441087a2272302c5f10c092c9613682750f612c8e1398796964310142038010963f080c13d8b1d84da096258dc481095a100422e4b1982b60602300c5f10c01) (ReplayFast.packedGroup 6 0x37e62e1851706ce16ba6fbc113052937d60c881bc9be700840204df18b7614826bac5071aea180a6f7c5bb0e192cc624183ff0821243631a8b310c0923ee486891d02da23ea6f6c459097937ae23880ca9bd3137c2614de78d8a10426f2c40d0bdd378e2e38b3e9bc3378419583311609378657a833715f1377e0b78a0c9bbb06bc0204dc1863a37026edc4f109d618c26ecc1a10065375e6eb8925065e2a926ebc323062a248a6eac17314d9374e190832d127d374618f8ac89b9f0cd455a4b0b96162bdc19c8af896170cbc1988b0a9b9b0c64192832315fd372e191831f064a2c526e4cb990c05371e4a58315128937160b689169b2b030c6ca4d4d89063532683c6011a0e1bca6e1cdc3066a0cdc5854dc396060ce45824dc1862e25026dfc5090a7115d62d0859f0a1214f22b8c5750bc615c24d1c0f5134536f61918aba9b770c645544db986d216ba6dbc471098136d62e5803f075536ce13f86389b630aa41ae4daf9b522492369c6c50da636b624484d49b57005c01482cb0d4e191a6aec5bd1ab936a618f832b1549369e2e48630930710bc4c14bff854a2ffa4fcc9f902f228c26d2c16d02de246a6d1c6a70591368655c854915ad367e14086391b3b0a6c38ec6a10e3907d60d481f493f7126c31848f593f605dc47a4a0982e605bc5044cf18b920544678821e9b3705bc4a84d998a1215ca6cbc5e90bda050a6cac20d04cd364e08680aa9b23129421446a9875e0dd41ae82c90d521ad2184c3d30611363e02b8053025136362ea8d8b8a2215b26c4c2ad06e1361e0e580630cb9361623780d09b072e940b14d81857617ba6bfc2ad1afb00940084d7b88e22d326bcc02505e60bdc21283568d371a6c0774d77999213fa6bac6f50db61482615c35518560d625d3c44d174d13fe25084fe9ae704240f046c789121b1a6b8c369075135862848d609adf1204257845c9adb172c01f81be9ad70b4c17280109ad316f4139814703e2069a692c2811a49359e01080489acb2ac449883191579358e4808a39063228ea4c5c98b145e088c5314d618b2214da6afc5390bd6087a6aec1470a4d1c3e38784d49ab70fa42814d59891e32fa6abc4a7074d35562e686369aa71b646a8c6f50c01353e22484288cc31b443304b338be20a1c5994969833e066c4b4495d92ba06745054cbf997e1c2a6a6c3ff0825352e31780ee8a9f153c2f74d4998a216ca6a2cd451359351e34b868c8c83190437f49b5936a277c06a897c97c3004c0148be117e518fe31f841299a7334c3854d4592de03544e84d4383be04e40b24141827e05042f74d418986013c1fa44e389c6130a63ec2ab18f934fe03c81f49a7b05fc5224d3b847602c269cc10f04c2032269bc0790216016a69acaab06562b22699c3d3061934c61e283f29a5f075c0d48d2d8266065a695c00d1a1a2c840524d298b0e21c2693c5810af621b2692c2730539348e0138c4e979b2f3422f4d218b6e170c1b84d1f80260de40184d1d88b60d7268dc19d178902de07d8083016d34660ed82948e1f1b5c38741e183c2016a68bcb4d1a2b170c2d84d1383ca058a688c39d19e9343e01380109a1b144c0c2c5fb0bdd04b60e3812d03360612685c3bf0a860bfa684c10d011a02c217cc3cb05f106de0db81ff80ea01120fbc1ff00a207da683cb2f0c691ea613a87a89a0b141c2914d0387fa10e420946c787fa1b1a38dc6d70e351b1e21c8bcb08261b1c38c4d01893a10a267fc087019133f621485e90a6d33ee2018ba699f3078414a4cf7880610a217cc2b306110bbe177800905f133d603b804499e700841c982ad05e133c62f5853c99df18ec3184ced89021352617c0c3185d33ae36286db0a42176c2084465896a1192673c4990a160da423a8ce70b5d33a6258844109a9339e2e684ab0c693396173853c99c706441354ce1895611da66fc50b0b5d337613c826699b712641b4847499b3126c0618476970f0b845c34cd78a1e0042230c4af08c1335636486fd0c09334e363841299a307841494ccf8a1e14340084ccd880611d2231c48308c5332e5ea829c9993048408f805a998f06442d84cc583220992661c1911983081c1324cbf8dee1812231c3ff08c532f6039805a9977126423d4cb985560cf41834cb78042010a65ac5110b5d2f16031837b00362f125ffc01706320bfc5ff8028950f32d4543832f14f932d618c8323150132ce086808d019132c62e583a88a0311bc59644fb8a0218b427d4caf8126081c0644cad810e041407080c899570aac6234c498b823122654c0c9019a025423a4ca780b20fca652c1090251328e0428ca1822602aa64fc117098532762e281f8984314646104c9b878e130a64cc00d0112022c187855f8abe15942f74c97810a02aa64ac4590989324e04286f083f7076c0fd4c91856e0ad42f74c8f977e03a40db8c8d9696049a645c1db1901322638482f0990f0d041864c29836e30a2642c3ff08b9320e102821e990301f40fe4c7f87a20c3a63ec33f061131ee1d986b098f3044c02d4c7780ea07f263ac4e7025131ce29985a098e3004c195838118df00a4636cbe1006131ae08a80b098d3170c2da4b95972a0a6a5ddc6651775319e285853698cb12043854c6383ba07e2630c0550245317e0ed8b5298bb0ed43584c5b894618c262cc293052a08341354c57828a)) (q (ReplayFast.packedGroup 6 0x79c0b24a6f948624b40b98a6e912b12c444a4f0182f205b44804eff925e29c40b98a449c6712ac7194efd807e355a77dc5ed048d2c7613f8b1c912b12d444a4ef9896212d43b84eb188723ac277bca2f1412244277ac0251dea0bc2411c28104fe208a77ac2050e111c6634787189de712846774ef18112022c2f74eef8216130a70fce1f145e05dc4884eed894e32c2774c203170b056c5c24e098b8a05447744cc99992016c01a8e089dd7102c23b4ee9838206f401a8bee9c3f05d40bf89009ab317c421e8d5898b3142c2e281910b623ba4061849b1c3e09a40f4811718b13ba6774850b0b8a06442da85b1007e129c71a8d6d06ce07040ee814b03fa01e400880bf01dd3ba628585c5032216c42da83cf06e20ab40a8853c9c6738cc31a4ee787a20d5a772c3e9088710f4221885e8edf10f439b438d871a18c221dc76f08761d6a771c0c308f53b862f284289dbf014402782949dbb0aac185457d8afa22e276dca57151e05cc4aa4ed98bf615ba76bc899090a21f2767c2c71d9d3b56129821e9da71acc35d4ed18bee18ec2278ba09ab718ec2278d5a9d9f0b1442c4ecd87d60f9402d4e018a263802765ce8300213b26061826699bb12d437a86f30d9a2cbc66e845e8cb301bc32c488184e62202763c02716d506960d2829a9d8b2f641ed4ec38d46193a760c25316d93afe140829a979b09e45e64ebd84a2164c5b04bcd880212d45e68638915722ac241889c852f2f2c14b84d497ef09cc5fb8d249d77008c6044eb98912120444c4eb78912120444b4eb586020af20d2c69d0d0e0692759cc91061d3ac621f87509d5f10ec3aa4e4789060ffc723853c9d5b01ec0948eab80ae0fd2754c69d17b918fe31f86009d4f0afc5984ea5845a099267cc26b19f2099a751c5e508f53a86247888a910307c46cf453b8a1214ea43ac88110e90fe61fc860490ef001c00782f090eb21dc245848110e921de43b848511293a7e28481849d3b07c414d4e9b878e0d841d04e99879a130a44fc89f0872110474c4e4d842a099244fc89f1c9a3a6a44fc89f0886216a74dc43b10d137565208dd512553a6621f88609d2f02ac1224e958c5614da749c21504cd2bb6221875493bb277457684d113c1277626584c913b93a464ef8aeb099a2bba10ac213042a0042747c58f0c3d36766ce86369d1b12d431a4e8b82be3a262b9856f1d0f0f4c1834e4b8b8e392a683c4b10882341a22ec40108b91b4e21c86d281bf123406f4883891612044414e8585022f2a741c5fb0a2a17ba740c01d00ea010273fca3f02e624a273ec889090a22a273dc5eb04c939e601282f2997f17c465f4e77831a070273ac20d051209923e9cb9b05391b3e367848b091a1f02367c88909261f4a230c4af0d9e1c642308cdd8c7202cc66e4e738b7a1b6272fce5f0c0139c6241848f110533ae1638cea9103120c2478489110139be25886349793141c5e44cd78a7e14e41758cd69c4317ec125471b89621c6a6c0c4730bdd012600f80488f93126c71047bf857236023dec7bf1cde1ef424587c89cdf123424988768f7f123c24484910f7d39b600f80429cd70a0414e4e6983d606f2733c077008539966758d509a0716ec4b446d389621b4c6814e6384ca043c0654e618cde1a7272fc6f50d9a2c6a72ec5f70aed1dd608d87749cb70264008445d896a117272cc0570529303621482ad1819395e2ba853e9cab043c1494e5380160342728c0b301dd393e14086368dc302f407746c9882a1b243704e339c661c62726c44710cd392e16e8d608d872c6c3618d029c9301ec1fb4e47857e1052722c58f0a121bb62fb856c8dd31bb43744e43895e3722720c0710cb134d669a892a9c7f01540944e3d973218126d6c4b109a91c6e5e5871b1b5938ee1f4844f09f138e616e853c9c6f009c1d54e3585d6054c29e4e338dee180a718c6f50c0538be0eb81fc81bf046c06f4e2d869a0d042b8467d82b619f2704c4a10d35339e2e18ce69aeb01ac7044bbb80ce2eea4b4c57b1ae91aa615386a892bb25a44ae4df580ce04726a0c3c71a8132661e98c989b0b0f5c6c24dd98b8a37d26e6c0191bb137061928dc0961737345854d71893235c2694c57b1a5131160328c4489c7042c271446588021192230c48108c131c60328c708ddf01bc3774be380262f8a715cb7d0975353e24e8d4e9c47126c7114dfd875e37f26dbc1111b6d38a60888dea9b6b129c6da4e27820e02aa6c9c08d1b25389614086389a0712246814c2980ee30a25f9c05f17e52d7631d8b5c99bf170466f409582220252280c1110a0103b600e80ec9677077c59d4e23818611e2710c0c31c3f11dc2f6826a9c3b078c02d4e1b87a232e270cc44909f1385e22484031a0138562bf81470b7a3412709c1d902d1384609881669c1f142c2e085389a4334842d84e0d840e099a023c077008d1ea613687a89c171df43b182c70ed9372e03e807909f5370e2fd830a9b0b0c7c6f04d278bf614242b646ed9a4e1bb2374cd2712a21ba44aa4d279b96370a435c86f1a4e21aa04ac0951b09382619a84d107bd381e09981569c0b100c23b4e03822233fa700c515002137fe1558c429bfb0a9c1ba835c8613155c1844dfb8a66009c0ab85a1036218446ed8631072a0fba6efc09508e603424fcc9f902e6377a5ddc0fb1776029a6dbc3cd1b6d) (q (ReplayFast.packedGroup 6 0x40461d7900f854e0d7a048c08f01212d461d98b508d7f1afc2e9500d81ee07243584de9879237a2687c7091a1d402e02880530bb11b4603883de8d7f1b4435f500983662c8a2a7c5550a9d401e19f8308a00b40144a1831f15f540161898319129d400e10f900180460292513c17f02f2289a40fc28104fe207a7ffc4a70741342e1528d0a97c3017c5f04ffd87ba1aec359835e9f070dd47c14ffb80d60cd41ef8beb005128665ec83dc91df23bc50c8a4502de24ba477cffb02ee05c44774ffb93ea05f44804ff984d6043c1324ff79c3e3bfa47fc8ed11f726dc0bb88d491db05f40b888d6903b09fc140881c91d3024c06448c391f623fc46188e911f623fc46188ec9e1b0a0478648ff91f605ec0be817111fd23a60ba88e88f4b09d413687a49feb03746b44467863e0c4c4a243918722119c7d14ff3800e003c17a487b8922124c43d4ff1867614da209c3fd087a104a7f7c5c50c61378624a863093e7172c59f48c58af20c946f048c382ee05fc0be89f288bf100422f48c191863fbc460819b11893fbe0ce819f11d9243e06a811c91d7109417a48c3918623ac0d0890e99af171c66b4fed8bce087a7f5c5c70a6d06ae0d581db04d6043c02d4e938022031c7494fe985aa0d94658436186c212dc23a4fe7832237647f2c1c100ea010a7f1cb6d00463f527f0c3cf18653f6e1aa83571fb63f7e1cc8cb69e8f01ac7a34fdd822e13f27edc07706ad3f662e28fd78a2216c27eac191032a055a111ca45132a088c5504e6984da09ec58f829b030639a27e9c26d16853f460f28bb30277058c09d821e9f9f091c12581131e1602aa7e6ccbb1c0611d211cc5ef0aee2e9411c4c37800e30da11cc1e50472058a7e5c209043d3d6e0fb85c902a236fa79ec5c90a712a061958a809ccb128c17384289c470f5479e4a0186d2388a320c2870b0628043208602946b0b0424785bb0b0e39924b2c11112c928060ad8f5a91f723ec500817302de2842500ca0102f228d27e4c069038e013231ac4af0c691b5625686d49f8f125425080ca9efb12947be4fc5803e33d2548c5991f6e2a420d6c1ad03ed3f0e012842884b30a1c10182589b0336041354fc18b8a064413482650bd6024c71485b49f7f171c29f4eeb810e3baa77dc5e51df53ef60cf837b10053eee1e2830c8c872c7c13d86429a4b393c38e8d249f7313e403d84fc9f6f3edc2c1858911693ede45b857f11713ed62c588b69f6700540144fb182d2059411a8ba49f5f004c0174fad810602e27d5c141032d3ea61e684711b113e9e087826119513e9634c83de9f470f346c44fa188b2032a7cfc2ab060d3e7603e83f29f370cec6ff4f9985520edc17f4f97802600a27cac04f00ae0fca7c8c0051f213e4e00680050b8617041794f91801a0bca00cc0d5003200c27c7c5c51de53a4631d8502988301bc62049dd93ba3a427c6c5090b1e14e20efc13903be058a7c5c3cb05660c3a7c4c1dd17ea2d3a7b4c5c11ed13e1e1b48cba9f0b079c0b44ced895a33b27c1c3af07b918fe1fe843d0c7d3e061e683709cd709d47354f7f89460eaa7becb2108513dee1b784749ef309c436c4f778c76113c30c4f4d887a3d343024f758a92151455d4f738b9607da7b8c07107b93dbe07280ca9edb2e940b34d178566345c288830e99570cec6554c6f865e0dec63744cb899603e46fa4f6b811a38a27b4c50b0b61381624b8e049ecf14446634f658e3a3c627b1c98d086a2a5a7b0c48b0db13d7e5518549152d3d761ad85ae9eb7080c1124f598b9a24327abc31915f91b7636e8df09eab24042a489249ea7080c13d82249ea308346624f4f883a17ba7a6c6f50d8a105a73dccc7032239ea663c5c5198d3d2e1708d6081bf09d406f4e3b893e38ea776c03f1dd9356e24f8d5a9dc7126c7714e358b9638d2672c5c719c937360318dcc9ae3170c6b84f2989363ca2798c5c91e6133de24b8cf69e9302147134d2b801e34aa6fdc3491bf50e96109826487470e9431783a29e8f0cac00b80289ce717cc7394f458be61b627a1c4850e153d060128b8301493cfe01282f09997332c3014f3d83ba34da79dc11b091a13525cccb990c013c562578638967716c459d857696132c2c4a18f1512a9254e58b8b09064a254a79cc50d05b214da2b3c5670bdd3cde08b82929e6b17ec2b94f3399a2042408780ee9e63143c0a585389c7f014471f48ad896a12c44564f2f946e05bc4904f2d802202fc7494a57944e25540b78a569e3b0384729ce0d021233e252ec2051a1928160c18f1c92fb394c0cb496b943a29dc0d0897c92cb045c133495f92be29744b5819f141d257e4af819b034225924afc95f033a281226cc48909b104a603c81289e572da42b84f2981823baa793c1d703ba16c2792c0270a6d07ee61d81fa988b006c6224f23855a0042790c2b906e13c7e1258ca1048d38262858e089d3b09cc74e4f1d8b9a16c278dc1e502c9354e2f88d529e3309b413f829c9e2f09b412d4a85923229fc18c8a849e2b0c5c4a44f13953a2b3c3198ad29e23025c5a04f0f8bf63c042f74f0d84fe205277bc2ab0415282677b88ef141227d2576c44115d93c2e1258091812217ba784c31d066e2492783c5390a1a143c782c0970021082e104820b00213c061078f04964700845914ef79e023bda704ce090b613c1610880109e07) (ReplayFast.packedGroup 6 0x3eaa233c46712a23d5c5824d858b5e16d40f18faa88cf3614233894a99fb1654170844d0c3218ac3168cfc963315fc58c4b878bc617942268b86a16f12442094fb58a1e04c429c486d9f6a16242c6886c9f6b3ed44394b11876a0f041dd8b1085e30bd417885c71b7d42d66338fd4a16711b41e68f20a163301c27d4bc581ea2f125ecc5c11ac12f0e0f8881295df0ebc1bc83db17b200ca573cae7086a10b45724ae795ce10bc577438d877e2f0a1c5c38b071926462158990a15f17bc856c40b0812004252ec2b914b942ae1da83dea12f320402c9096a153140c08584f8a14f142c8428eb0a0df10845b243cfa06a0f3c66348a7964e22cc21c88a6934712c4457498180a641ba4bfc97f01e603ec4c0497f934625fa852c5c50a32063c2d850a383223052850c43d0ed923a684187c5091a222a12fc10f04be23a284fc04f00ae0fda2cbc57d0b2e2b427bacad91eea291284ec3b51c81426e24a84b708f142660e3865ca12f01f41fb475b95da1d6a4ccc42b085a26626f9c3a71be60e8284ac5bd0b76200a849c3692051424673385769ccb39942f48ce49dd3063c28c8142972b09ec5ca8ee89a8f096c6a38ee88d2b09ec34a508f9e4e3202846c4451a99422e13f8ccaa1130f3c1b84bd597aa180a843c1651a8607640dd50858bae32d27f8c3431fe12f9e013853317cd1f4e14087d2980309fc6004fb99f72048c27e50838916124c3ea508180c200ca83fc11b1cd507460dd8d431185073e0e881cf145941f63bc907b82361cc283cc921142a05e40b78a631c2628da3edc8b302361f6a114c229051d38f613f8e3c99c302cc6705013811e404a064c0c908f5243e079890e99d716ec6754649802e19226f4c1171bd1119e18e84668033018400c4c75821631d27b8c3b51ee1345e1e58d169a7b05cc69e4db1876e36c283bc37520212e5e0d78b96a00b0f442714fdf80fa318a1b0c49506c13c2e02f8f969c7718ec71d4ccd892e3332485c0e9121525b6070896c98cf17046334bb9821a2ee26fdc0771fbd110e0998dfa84230844785443b888610ea74dc4991d353a0e1078e8290c712c44314dff96d237fc1d34e1d8b5e16d41e98e1c987b0cec61e4b9d80462e72487c061121d3b4e1dc8375099a37f476986f89f5f06747d74d0b821a2cda0f0c10f03c111a6088808701ce11a257bc3171a1525264a4900506460c6c18a89409293252457b832f064e251a57bcaf5066a24fa4a4c94915ed36be6d78ab49c8b1274225863b09f107960f2816899db0d141844bdf8bee39146cc8dbf03ce2ec206bcbdf01ae33b283ac4450912181437a86c5082541ce1ac8c3106ad41c62268cfaa0df013c2614b0382362c0a836c15f028541ae2ee822499a717d46694b9b84fe2e6c5ed506996d2306a833c50919c933ae2478cea97a317c45e84b039c4a1c747354a35888e28d24a4c949160541960118b6aa0c73ee41f984f88d1303e407b8b98805b09dc01684930d12069a42ec5f30bea21727e6c3691f9a102c0529061804a00746b84eb18b6a16bc757c1e30bb11d9e7588eaf0ecd23ae01288eaa0bf06540a14ba58492092c0f28ba4a0bb077c660826b03ca043c14a505b84a2320a82cc21f0bce187282bc41f0c61407e2e08405080e2d04210901ea0ab170c59f50538b82407a38dc4390e3541462828d550b61413e7f485e91f0d413613f8bcaa0970d341f74f8581ea0472765c5591f091e1e139826d0f0d032606480cf022211d2733cc91060d37c6003800b014931860288c609b73002c007887719ae0bd26cdc09d012e380268ec025189d192619784cb0c92406252cc3b91a3929561028a2994ba3b2a512cccf02a240fa503c087019527fe00e8e6692db021c08280ca921701cc47dc01d008522de648830a842f085c30d486b881610245a04581841617ba2bec86b0afa161c2c088b48afb15f445b48d98b8636e246bc00f032e078c6fc48d591aa235c46c816f1381235e0bc816d11ad23564dc88d502e626da47cc00b000a055a47ac5c503220702476c96d11da23ec47c84cd11e923e64ff817711f123b6476817d02e2242c266890692db25b44df8a29099a28924b6c96d140e05bc4e384cd14b1281e47384cd12ad25b66cd8a5492cf0b1c6f849618c5a0eaa3b2c27504da1eaa0cdca0712da25840cd89668ec30fa4095475d8eba1d842228764a0933c0c2d8504780aa05924a4d00506562522822cd930491410e2e583f2a0830f4464f503f8b9214f281ec5cd1ed133762008cdc979b02cc5e64f2b8b423caa81dc5c10a6d40e61408e9ca06f33647718e9992ca3a6281ac5c5032216d27f4c36918d139de7f485cb014600440a48e76a06701dc0204efd8b963bf2818c5eb0bc6091a810c3b302061ac27b7c0871edd34a6036902094bf0a0432f4a07940e297c0cf8a10940f06840ce8a0698f701bc63d486b90d634a4439502f8bb20f3c2da502d80763cb2815c3632053170c65a50278262343a812c1a903ed11a623480caa0470dcc1af4ba5974a05920fac1d703e940860e5865ca03f142c29e50078556401a80ec5c503852ef603e8bbc8ad7158c2b585ee8acf15842b34b5181f22d4280dc34318852ef60ee8bbca033019c01446ef8d321bba80bc69907b50bfe014800305fd190e1368642a02b0f4c1875013822602c2605c0791815)))) (q (q (ReplayFast.packedGroup 6 0x9d43d74f4d89063d32745c0c319f107fe0d981fe9657003c15a8b2a997f42847168cbe905f121c4174143831a050a43dd12710f6447a716ce8b1c593b8677087cf091a2272770c48909221f52716c87d09261f3a126c10f049915c62b88e2d0ade3e6c770500199823fe414a4e718962446244bc5ff04a50316062889708f217b44b24897818a11ea425ce7110f2121444b48439096123c42147cba002446c3e5512790f61f32414c21f013a082a3cfc79f091a124c41450018922123c3e04d67843e23e4800479f8f36122c3cf4047808e359a892c11b17b906fe0df81bca16f173431a50498b96316a443c8870f8a12143e848878926121c4434feb9056124c3d1441b8a12106a7a5c2d91e6b082487f4dc1864224d2462c8c51b8224fc19489469e133c24494832515693afe55b832512553a860438cf8904f124c2438826904309b413987f084df1f9413788209d17124424787c49bcf07c475f40c9892a03223f7c26d04e61fba6acce010add30ae4ba84fa90bf0b5c7f547d99a863a2a3b5cef1014914fe16c904888370b9c7f542ed85da2274245887c85db122475042e5a20e15e4172876b08360bb417084491a9e1014615441b85ca1dac88385790a12170463387d91e7214fc20d8f0e8fb314242bc85c118ce3d2c79c8f3502be41223b5d10710be1dac2dc85c70b92160c4528811112209cc6ac476b90be0bb488385790b0622943b586050dea1b1485b87d9013a3c1c0a680971bcd33568178f6890bf441c2e0910710be15e46df8155029a142429b85fb1c96081485782bf0eda0ff421e8cd5166210447a6c48f110d217e2fd91070af236fc0a682050a1205548578537057e163442f886509063d32172c2e52249448e170853a974b1434891411382263faa486c059061d044e2f185eb0bd22e9404280ab00aa044c48651258b061e0277ac1f711853a2e0b281d9037922562bc8e0e90eb014402c83f485db16342c1887085cb441c2bc82ed05ca0b8463342e5a20e0bb45938e8b05ca0b4c15f8e4b0a1217ec2bc8f0f07f63bd42b785cd1c1e21ac43a88949deb17ec883850905da3a2c17282d302be3bc400842eda20e081477a82ed029a05545908e9e9deb081488385090bf615e477a814d02aa42bc74f8e8b0e1241ba745d1070a7715e463342ed8a1217ec2bc853b05da0b647458a769deb14242fd85390a76171c77a50498a120bb453b453f800a0bb4824853e910b121c2498884a09315e479c85370bd2178c5ce50319a8641226f3c5791ad6333c29b490d8a1e059481848958c0a243437a8de7112939b6397811b0eed06fe73681be8a7f15e429f853905da333a891c50f21fd3a6e74d84c2a24309cc13a87929acf359c1ac476b887a1daa88fc48f0f85396e1688e5a9ec316ec7b0511d801e00240ab43f989620fe288dc49310f1446625a88a8a22f100c24b80c9010e11ea88ac4030bdd29de5908f0e83ab07540e58a76a2270a24145805a98f3091c125828918f11fb613987ec9a57002469551119b263832606cfc31819443e261910d822211ea885c4b50f553cd62fd8e891e6a10141558d00a08b083482282668f0f09d43c34851890612244285109878a399a883c5890ef9441604380cea20711043bc5101859e0e82016c5bf005943fe051809b002143f60f88bdaa1f714442f750f9887a1da287bc15f1e6943d604d841d14a940860e49020a1e742b452a50f1810a092a42dc08701491ed613c90508f671ed442d87b2a1d70dbc81a41178186045a66cc207013a338c05f90ea822f432467c811719b140f60618207219240f408b8cf890b71ed4246885aa1df0dbc2d74863896a218a876c03f094e03ba848c63d167d38561298aa0996b17542eb805a994f17546c683cb196931de1e88e66957f18bc0e1497780a2329a48ec91d0532239a4bac05300ae048a26bc4d712ea0de41ba897092eb2a9c1c0897489af25dc55f837b155112b625684d68dab120436a4b19837a31dc0e047b783ee29c2048c091049d1b8e2f485ed212119fe0a38e1503e21b8c33f8b188f131edc70a8788a1d7308466347b5892212243da4ca9995211e2874c3b307b535466758d509677144459d50e7830616c2872c5cb007e0702871c213032a0992870c3d509853e9e2e183691fd216cc2888c4c9d9f336c50085e91d9d33660618cd9013a42ea767c49906d23fa47d3847890df2184767886e9ef742b47bd8010a1bf30842f750dd82361d5281ec09d21b932c60c1903c85730634253803f21be0abc15c8cb0a1bf022c00850dd8f9233640c690ac820b0414070812285ab0b5434940cd84c20332782c09d1e09436e2e290a3032240d42d985eb1ff22ef2717c0791c5d3b660af8ed88123024405550d9854a0b2286bcab71482152456950d58b763d0a869c5c50b61434610e9052930f05bc4c348ff91fe26fc473816f138d433e0fe821d11852b9e22c8370933b2b9c4ce50cd807e172c0e1471b85021c6a85fc43d19aa124485f46dd8b76141c36e50cb81f20472864c2071d91286e2128454942f286c50b50c782361c6a862cfd51981286e2a48a1a9c33127470c50c3893a13e2860c8d90bd2336a85fc43d082d42f60bc890893372b9c4cd50bb8bda42b485cc19504d509a60c88ce304d217ac10681171f5709346634f5788062cb2131c5ef04c6) (q (ReplayFast.packedGroup 6 0x1ffa827c1830166413a8d1cc212229468688d90de9eff0b6c7bf50c1891e205a446c48f11192e3e25585cd21811b2616386c912cd11a64b2846919f125f62e184a7009e00dc5c783a706d225f285fcc01111e42fc411519fa1421e0a8cec425232512fe17c84bf0b5d05ae02c816aa337310c58451999802121c1408c10a32f446c16a90fea32b128c5bd4e7d9cfa4654499832515b5465619883171269464e8af8a80a32316f44064123a152048c281517f8146460a8bed19122fe45f28c8cadb12660c8c56e517f865e0c5449a50858a22421469685b4902f0a0413f881693a716f43cb48db91b645fc4e94c3581ea30d28c7c2cf0b860d9c1f48ffe9cb3030c24d840906de11ea507c0591cb1144e2898a0f0ad9235e28b88d722ed2c062898b00a31b141c292487990f216ec2de87fa9fcb0dbc15e48a385660c04758487f9fca06f2160c87f0582228a43cc8050b7e21e28c5cc010922223a064c00d019146264118447111f09fc140881885830b04162888e90ff0b0c162887ea30f18b430e412b8b8604aa3b4c5f30bea1da28c2c51d0ee9460e59088488f3f0a043cf51818ec616ec3be517f863227528bdc2070416235c8bd4b739a122dcc133517d92720c64572511786de445a8bdc5eb22ee082a8bcc19715f503261b780c88b6f0f4c1e585b6a2ef0d9c6345095a12a203c2df888ca2eb1db43638778a2e71cfc2de877ca2e320a40a48f0494ff14cc2ce4885840a1dac5548884949f167c7fb4909804a3bda481c903121124665278919065e0cd453f491992320c9c48a4a4f949e246a8b7c50309fa01f48b6c3c707e545ae2c288b89c3b1df4162876c9ba710947a0494383b2360a199d16b12860ce4196833312812c2e28585c11c392c265848b0b1ba6371a397c15b0e5d29f6195831f14f945ae4a1916b065e0c9c4a8516b928a0cd457e5169801a0bd237dc6fb0c05459e0b488c2962b30dc8a9450f81421142286c50f0a1a3c124aac0e90751253e1e283f69287250c4a78329065625524a7c94f06622c528b2c4a5094e0bba174c2e907dd454e0b388c2a2232884525816f127942f682985a09b7736ec5684dcf9b2609126d2cdcf1b490f661ec8778a03f077c7658f6895ff407c74f4aed95fe2402179c02705e51d6e576875a85b30b6487f502f8b423fda1ecc3d90ec53c262fb84569baf077c7fb4aed95da454a55ec4a30751293642d826a941f179415e49078976283a420cdd71081151e48385450a8e2af2483ca3b0a86291a481c903120e0cbc5264903866a0c9c4814dd19c0e27f259dcb3b0ab223da6d2cab71ba224aa57fca3b063e28fa57dd02f0b6128ce5b4855719bd02a60549110941f218c56749fd984216c24a1caff15f60cdc4a148f793fa369447b8173141d27f651990bd13f92a2e012876a9503009417a4a4f95022a2a484ca4f1211294e7dd8f092035293e527832b14a5067e4fa8963033e28b28b1ca6714ca0c64488516195fe2554584832b1f762c528afc00d001202928aec85b1c19456e2ad8e66a2b3115421d8dd4a2af217c1f75155840e42ba7a6cc9100213c262ad8c90918b2454189891688cf23142334dc79616371a6dec3c709f936ee6de892e944f25545138a8e8ffb1ff46dd83370652248a6ddc92f06562aba6d7cf091e9936a66d78da91b7624a28a9c43f0ef5373e6e78929063624926e7c3231b9d454617383eea29f0e5c62d514d886a2af27a6c92f15960c7c55d4ed79e9e3ade289851521fd21064208aaa91270f644494da99b520c4c4914aa9843e22660118b5e910b158c125484192560c6455b48278c6214c42cd47fd959624a41988aa88f9f226424387ce8f873d3476b47ab910a1f0a3c6c78d09261fea3c7c7ab092612143c747ab8f16121c3fe479d8f3a124c24287aa8f3b210424387a68f37209c3cd84850f3935467c583a091531b6c36285210bb6105221ec43d1aa11fb613687ec9137226c75b84831151338679d8ce101bd452e7c58350831b084c0c68cd784d63fe4503485f90be2d0466b51498b8e15d47df4a2585c228928a3c5ff1d814516247841699e3082c10f4c5382a2314c6785143829a3b528a0d0cd1c5e439289fc59915a12ece5d981df198144f60b98a629e4736d47918efca27712346a9513984da09cc3f35137863224ba672c5c919c93ce601a805a9e0f09d4139878c99cb0274783479984ea09b43cc478584ea09cc3c24ba5974a3392512c09b01462892798c5c91e723cc487f47758eea1cb2855c30b056a10a2637c05f18dd351e1368d4680e301c48554faf80be3eba36ac4410da9335e42f8cd69db3145476c40cd821e03325c3c595170d41be157906e98eb01ec63a485f8a1a217a809c23b20253f3624c8fcc9cef126473b5003840a400a84ec1cb213931be00d8c6e97bf163c5ef4db9800e36e2806c06d201931ee07c8c7a9fcf17147f34e098b8a382289acf111051314e0128c52a26709cc13687e8a26309cc402512f84e609d43c5512d84da213a371c5e50dc52c3613a826d0f4d2c0615e85e50ae5255e5808b0d0632255a73ecae9127a0c645704883910639f217bc709004a0bda895c5ef0e12108479f512985022a82424d1271a9d20b641884891059211e42384811091226e75b889aa24f0b4487f511f8852446e20290fea2332fec13247af84da) (ReplayFast.packedGroup 6 0xafc1618403222e353c7418788975338b459d4b5196a203623d8c7b101b12d4671687b18b761d161728bd08e83144478740d981b217fc7608b2481b316242ff87b116a21d1430186f50dfe1a5c3508ec105021d0414e80d904b621125a8c7b10b1217fc5e8882b1d822d425c3c45916992d462c486030dfe1a8437a86970b72050c84a8e690e991ec65a884930b123fac30186f50dfe1a5c35087418e8217147f38e690f611d062ff8ec10e812d462dd858917a12c760c18b1c967716ec5e84889911216fc4054b358e3e124c39a478d8f1a123c248878a963305448624aff8a32417a3eac5c10fa9083e28a820e95df05446724a338a2e45da16ac40505a9289e5c38cfc82270b9c089490980de2d423eac059214d06ae03a81aa8fa340d41e783708f472594261463fa22e180c3798b2f0dea17c44748bd10faa1d3c7bc87a30c7e1f4244ac7c51ef2211241cc59906a5206e103809d018642ec86f47d983fa301c6e542b985721f62032c06515dd0db625b836d199920666de8502902b17347ae479d80b22ea2107c20f20d91e6e0ae8afa8c7f0a1c78a450d86d2236424c90351d620f5402b8ca888233f943cd42eb86d22364758900b079237ca0a1c5ff082214f417581430c7d0ae66a1815d1631050e102809d1906143481f809719ca02840a185910bf6295464482b921c9050e81f859f0fd6050c6b5463f88220bac102853d013a143481f85ff19ca02843ce863f0b2217ec644463f8bfe104429e850d207e025c672859f0c7e35aa3cec09d0a1a025c253803f219a38e4872914101de075c64081fd14aa3bf40278dde8c7f063c70442eb882214f4286903f0bfe025c67280a11daa450c8a3901f0bce35ac2cf82eb0c7e242459a42eb8a7a17fc208850d1daa339404b903f228635ac2cf82eb203e451c05088950c021bd436285e7057e027477b8b35102e4514447453d8a7a414a31fd1891e1914f62ff8411004a14f410391470c7e216c671463f8f8e0b642108e828a7b142c2ff8411004a172479e863f0b2214f45d291b705b114f66298f410bf614f231fc4110bfe1f1c85085ff082238e444a82bf0bfe1f1c30186f50d8a38b420b87a917a217fc3e386230c7d104682985ff08221e7440a850d040e3b542fd87091e0a057c82f481588221e7404b8b6d0a1a081c2ff88150fd6383c82f91c0902b451c3ce47e3900e43f4427479d88221f8c2ff80a11c1e164421d84110f3a1f8c70785910bf607dc2ff80a110291e763ce90528fc71f8c82947e9a1fa200a3f1c411014242843ce85ff1c1e1fa42cf479d882217fc1298d84882310443f185fb0f3a474240ac5c11c1e11545198b3a8fd7350c75247e3a0a61e7485087e308221fa62858e0f0b820d2c0fb88f71a8640c40ae8cd48fc71e7444a85ff03ee167c22a843b144d1e763ce90528fbb07dc2cf88c28f3b10443ce820515fd1e762ff82e10b3e383a3c7c79d1d3a1e3a3cec27f0f3910468a385ff0e82414c16e82bf174a225430186ff0d421fa43f58411088e205487e87dc8823180c37f86a10fd61bcc59786f50d8a142c598841117fa173446c87e321fa206a208cb31231610441fd8ce718211fae3f090fd10311fa62ff8741174a1e1c2859053057e0b7444a86030dea1a5c36285c70fd21fac2238f0d17fa173468a88d90306096472388388fd71e1c28587e90c061bfc35086f50d8a1a5c598828117fa173468a88d90306096474e87ea8fd3180c37f86a10dea1a5c4478bfd0b9a34540c182591bce1fa2411c44716611d068de910710460a3c1298a150efe051c3a05107a37a47648de8ed50412445c88351bd9daa179c8298e0f237a474a8ecc787212a32fa883c787212a221c8838bd0a39347243f84f2f9e5e28528ebc2e120a5475604b820502923c146878a5d1dd93aae0278eaa891320342448806a3a714a4545453d8b8e1424545853ca3a3142c5459052a39f2d048294e398b8e38e429c5191a3221d026e2c8751901159e2b38f02920b27e46e28904834b09cc0d24e399c72167a8e6cf8b202a16ca8e5c20719ad0bae72582eb05ae45228a1c209228507fe00f81fea39316fc4224f31912216ec45a47c7944a167c79844018fca16fc41543fd87fa10043e347d590aa09c43ea51c78b2228ca629c25318a53f2e0b38e111f9547162dd887c8dbb0b1c36e51c38b7621128e0cd6b0b3d46fe10f814921fd1a5608d8694a37b3d2c82951bb8b82059c80f8fb4a323110439c4d47816a351a6e8cb4b06a12a1647c8dd094fb464445748c5950a29f446251378322335a773cabb226e2aba175c5c70bd6082c175853c90df3b9c839447783d211da160c2c110dd395672a8010a3733eec58451b7831e21fa8dac90b13fe140a8d1c09b0146468a8d9c5b10b66145c1b851b1840e338c07288f49fcf3f9c00e88f487b30f643ac463f8c7e1db28b6cfb9180e45b40914fe5963e1e726f2c7091bc9361628585c1226a087c15682af0bce36127dcd06300ae3ee279bc01d0149373e6e782669cab42b47f244779caa3cdc23b50ef984243bc00851af8b7a1e2a8d6c09b01460044384911ea22f445c87f51ab80aa3a5a898cd4d226146a681983a08f9f1f3c24884830fa1452e8a583a0905f20bc3d151a790ae16f43f84eb990aa122442748ab9d7222aa4e9c9d3023646428d2c5bb0b7a))) (q (ReplayFast.packedGroup 6 0xf8c75885e91f0e336c0888c9a89db063c3b242398bf608148018aa90116388412485590aba154c11c43ab9cb63df20eac5c30092129c2ff851b0f0a075401f841107560fa42d08b4b01de008c0438c21211e35b43868dd687573bf41b3825322e107560ea836d814201220eac1d50f0a3b942ff85c300921e541b6803b894e00ec71b436d8bfe012412987850f2a0db4090811f0a3607dc2e18c09150a32d42cc8ff686db146c2ff80490f0a1e540ea84370b8613ec0118a850b120db20eac785009217fc0ea83ab04a61e648c79170875701240ea84110f0a170c27684a7007e03bc04380230292376c79141d5809202842ff825303ee1e14024851b07561e6418883e90aaa047c09081d51f6e44fa0eacac914da0dcc2a08511196a40a468a8ad306c635cc0ea83b50d7e3dc22aac7850bfe094c1d5879907d2012428d84fb0aaa1e523ccc5ff0a3616842c48ad08f2b3b5404e917a8aab12ac2e180231eb22a121d5c3ab0f0a170c3ca8048875717fc12987850092146c2aa87590b420eac6d787fd00761c422aac7850bfe094c2e180490a36463c59f882909c223e40118a85183e30848bd8e071fd2103486f85fd0aaa15942c4899515aa10d455d479589e22cfa3c7c18f21c90eae2e184a716c60eac1b38a808f0b170c02485ff2121104601f85c3094e450487290cd01de062c0c78c81010e355c6bf83aa818b10442f480c48ecb126c7948f7a8ebb170c1b183c91ffd1d3618188a28e1b0874866463f9bf234540ca801088230da477140c5894e0da446c8a01018a43821b0c5ff0eb90b7e3d48f2c83072eac5c78b98809316242ff80490a360b7c0c187bd0bfe14443da8fe883070b7c28885ff0092180c3798b2f06c218fc31e841120921d243b286030dea1b140c1878f0e1918fe59282df0a22012431f81830e9d18fe20886030dfe1a842ff828f05be01241b9851b0cbe332c14d8bfd1b9203e42e690291fb2077c795831107d2094c84e8a9a88230d8416f85110092146c3c384110306469c5e891991b92442c243885288230d84417863e86c3180c3798b2f05be14442ff804911b210442e6840317fa223c85f82c5057e39bc3ac8b8907d2207216fc2df00920d84103874d226d0d863c285ff051e146c2cc83608f0b17fc147851b0b32197c70a42df8dce01242ff82df0c7a2dec23f863f17a20a044e98cca8c7f1e1431f42df8bfe146c16f87bd0bfe146c2cc828f06c21e1c16f882f0c7d0d86129912885bf012424f85ff0b860bac2f485170a32336c2558dc904f20d841f4879517120afc16f8e93217d0d8602485c30bfe127c17585e919b612ac1b08517061e17f47b6850503ee180c3798b2f0dea1b6c28d85990eb238943c2863f0c46148415f8b8909be371c76d47658f3209d4136876505023c543d647c584a646fa3ded1cb0f6b094c7f1479599f611243ca41ab8322376447a8a33007a08547268a0f03551ec67278b8f1c491eae0c890008f530654726479f807a0b7c6b846358c6a20546b7479586d2170c20182db199a3e1c0888e9a8f1f214c846884e8e1b1c3442a474d8322330c7d38ece8e1b060c3208511116118fe30186f51ce61f92208c8d919b60db62e68e328307180c37a8697166609642e681831a2901262c485f30a36104402486030dea18fc06c81450c4a1c343798b2f06da189c44a40498a3601243a6851b23011b0615f918c8c7f162428d8411225e146c84a80490e9910462c480490c7e1b0406c81450b76180c6f786f3165e0db420846c1809216ec30186ff0d421b043c4c6e717a11b0624584930f3e3a743c8463f809216ec06c81450f7a2f443c785bb1bde180c37a86f30db62cbc29382c706da1ea2208c0d9029218fa1b6c5c5040e33140c887b48093162402480d9028a0db42e286030d821e5437a86f317fa1a5c59785cd23021e245e4870d0f5641447b3818308211e5606c836d0292053c24a80490b8a1b045fe8dc90b9a12ac77590ee8f1303640a28bd10e1a2c34282875e8df70b1441146c1829e09e458c881686db036484a8049225e2f4430186f50db638b444381450a4e0afc88e85ff06da100c6a7821d060e1d642d08ee68093162402480d9029e05242dd81450f12460c3ac82c30a4e1b0437d478981b2053c2dd81450c0637bc37a85050db6149c1638e2d17a21ea4103819116323fe47d5404981b201243c785bb028a180c37a86db0a4e0afc1618759089233dc011821d1c0e472c3c387888f1f16ec06c81450c061bd436d8527058e3c1c5d44789851e16ec5e8860309261bd460086db12de0e1c293475f840e064467187d11ff2003406542718f9a09c4426441584262bfa06cc0d902861df206cc0d9164a3f9c37340dd858e105206cc0dd0f2a0364172874d91d22f4206ec7b101ba3f9c3ca80d905ca17fc5e888870146026c5b682050f1d03763c487c50f2a1ec406c878905ca2f4424380dd0146171443f818f222e1d7a06ec2e50c061bd43438bd10e9a422c06e8d6916691ec63ca80d905ca38b45e84795828646023c4c78921061ec23c4cb510f621e245a880d9110e028c04d8fe716da08142ff878f8806468c514823515fe45fc3ee478981b21e242e280a310fe063c88b88868f130b9430186ff0d421bd436d8493040a16ec3c7878912d2149c2908505222a17ec0a387948f13) (q (ReplayFast.packedGroup 6 0x12845bd85f70142347425083a5129231dc27c43a5a2121284779809d0bee3e3c67a85110bde15dc2ea85a50bae418c6099001012b02546a541ad816a028412980430bee08642c78d1d0c2607dc34a89f31cce06b47ce8948835b02d4021821d1b36094c0fb80a10bee08642c78d1d013a025c0d681df1d963f620d6c5f70d2a399c0fb8e5d17de013c76f91b11dd23e3c72a8f0d0982147a05ac21d0432094c02185f7016a185c76b81ac83a307dc640807d074906b60d6915f1be217dc461816303ce01641838d8a835b457c6f885f717a61444744419b833625740e840b5843a086412980430bee02d430c862b0c5a18ec6df81ad1d6e46b42f79115001e108474481df19ae063450641ad843a010c12985f70c3218ac6df863b0432457c68e8721031b466c19940b584a6010c10e82190bee184c0c6809b014638042f79115223602d425b81ad232a0fba0d6c5f70136028c70091150bde446c2109057035a252448c855d120646540b687cc835b425c0d689490aba365a25bc25300860864309818d0bee026c0518e01232a17bc20f911522d902d625b80b5032a335a05ac7a5016912de20f919522d9063612986130086163c10e82190bee37c48af8d1d031a12dc3b387210e5e425c47b81df1a26330225bc2530086086410e8613096e1d621fece2d07fa1c9439686c90e4d12de0c6858f0bee1d0c68e915f096e310c7ca8cf9010e3f1c7dc83c707e63b7c8be82810e9112de4a484690aba15441838abd1f7111a624a846909f625b4729418d8b1e17dc68e915f096e1d9c0c6872f18861d2a397c9490aba0c1c47b869580b22fd20c6c767024e3c343d2885d0f660a3c4ef8a1d15ba24e43ba8179031912de2c785f70eb21d0c68e915f051e1cbc8b68fb9096e0c1c34a472fa2be1cba3a1c49f16f51cbe24a8b6521f51c863aa87230ea21d0c14090c68c1f278c4f4831911c514a639787208a3f218c0f2ca1f127605bc524418d8a3e2d0a021c21d008614a40c691650b36094c10c80a11a3a0bbc6dc86090c62059c41d418d808614a410e818c825304a402a8b52831b094c2cd80a10eb2162c0f28f8f03190e9602c904283cb1d9c2289160831b1d642cd82530432063430788b715be077c0f28167074a230652f8e7c8377077c70981ba83a323040be8a0280870874294875903a2010a459c00522d1074676e859b04a6464c8ce84270dd237ec5778af303a222cc1f78c81072e070a0e8c59b0c7641240e84af39dba166c8ce9193084e07dc57988b322cd2bce0fb8edd0b361ba4677839716292bbe093897516960e5c6094043843a010a3dcc26503b64002021c04315de14a43dc458b8b0a162c45a47b988a2094c30786150b3608646f888b702ce1ee423384eb1fde2b7e2cd8ef48f7311442cd8ef516723f9c2e28de10f71283614784bb024e218c7868a0d143e2b7c8c28af295df094c021887f8c1e0864051841d10cf026c86f483b9ee6230a0c6d1b91075010e294859b04a60874577818d22be0c2c58480430c76219a021c59b22be0c2c584804310cf1d9c3ec81ab1fcd1f661478f0d15e228740be89388087166c30c85e31672219c43f862f092a1f640e1801d13fe42c402147d99e4e1f6243fcb390b3646d40e8d16f03a1219e4858c610b8a37843ec81c2831b14a4577821d0432166c1298cf710ce18b431d8609235a12ec45b818d16120a3c7868863143e2bcc0be893a90cf33dc0518aef043a08642cd82530c3241242f28d010852049c25d83ef0c5e20ec43f81df11da219a577c21d0432166c1298b2519ee2bbc2f288b717162c244318880964b07dc2cd8df122a52bbe10c8d010852128c1f7883b0eb128364de88e502fa27c2440c73311021d0a432cd8f1c9114a629480a121a2094c10e8a0d15de2192506c025043218343098de3191121960fb886490e3013c6574529843a142c86882531c1e1834438852892e31d9c47b48719e960b9c89548659b72454a294c0250c1a14a43b5483b8666252430688b68e970a3c34aca5f22f902d63a987230d2a02d43a54825920a28323dcc7b910e2209441d8d4710c91a563a187550e961a5439148c792e6231c18c897096330f041df8ab896270f242ec47a98bca1ea2586c41d20de0d4255ec3d518090ef651d83bd1485288e1728bfc94030b945e149d38b1e186a4b7c1f1101d25a60f48f6891b31d3472a485990b21eec3fc802d83e200b23e8c15119051a0e2fc82050fa2053464144d9823613620e6c2050bf2205404d8829190504be09781cd0d0522ce028805907ee1ba2458cd431e3609921b1c3e9093e112470c90a906c61312451c5f90c76186a44acf8b1999224e28588d8910f3a9c6334873826240c2429c51721d644da2aac5fb0aa9213e43685a1142120be2f98f608f5b057c3d64815840a20543e88149190520561028823102920a678f8baf175a092402a80aa90470814641809d012e302478f48159be21f463e88f1b0fbb43c478f47d18492091c8238c968f9b12ec77c83d914451ef60058005001a29dc228470d897622b41f7870d0eb6115c58947b586d60b4475a43638b86014c1b183e51be51eb62fc87a98bd217b47e747998be6123c36e479586ce3bb23c2c01f20650ea65b48dff07511c36459889310e51afe25191a91579155671080851e3d154e2e183691712) (ReplayFast.packedGroup 6 0xcbc80c8a090c8e19441178a2f00a6014404689a701aa03cc6378faf006200bc6c38a3d145a0dcc0cc8299077e42cc6968a37004628ec12e85ad0b4e381c1598ff116e214da046c6470ca219141768a3900fa28bc0e5890100ee258c009807b138601741b2900d0d6228dc07a8989011a190c1bd8a3d08e23dac5dc80d31f5e09845164643806600c40ce80d31a7228b21b2c04f00a20efc1dd8a3b147a35ec2388ecd16f10bb603e8a2f0396240403b8963002601ec4e1805d1f3628ec1df82ed14820c8c80c86450d6203cc07a89a71b262622176cf9b14760efc03e8a2f0396240403b896300ba0d1c176865b0ca2282417fc0131a7a14cc475911d033200cc1b984250f710bb603d89c301f20a1e52184df130109ee7da8b2884b71ae46ba40c5876201ac1ed86bd0d5e08bc17f40c19dc20bb406080c5115503061b287170182096c3138287113609ec0f886431962367238bc0c104420a3c1b2828704f60bb428d85c304b6066431381f1028e07dc6ce8a0b0b9a008c542436581820bb412d90390e3a1ec2060c82d11560bb477085c301820d9484844898d4243f21b2c5f904a20814641802306c9096e12d82ec84d3030c0c8826884b7096c24485cb21223b82205c2e51b91096e12d848886cb20a4128820514521eb487940c18182102c7c3425b91561c5c77082ed06ca40f475c80970b96104412d814f0292173487747179dc20bb44168365812e17e482d820504a20524687917106ca3bb2276c5c50386309c01c84ec8c6f045464d428790a2211a12dc627050e18dc38b869704b2413c12d453d968214f23cad0ad1e1d1e3e2fc825110290b5e2fb861882971f24876808705ae142c71a814b0f1e004216bc2d70f291f260a8914084d309a43e447f7818e217a3d5c7ab198a07a466c47d9871230dc7c88d7e8fab2b5c8a689968f9b2a7c54b842b15391ee629982ee8f67081c80047a5840e1ee22acc55903ce2eb20d2c1a511ed0e961d2899a8f370afc6338e0a8f3311c47c0475d854e0dec52c8ec300611d463398669010602e43a5c45909751d1e2fb8e8e8e87077c7b4473d8c3a17dc2cd473b8bee274a38cc2250e3218e2397cf6520991cb60a881428e43094402146ed9dbe31520a9c27f1079052e0a9814b00211b76434883d09622e6a364c921146e05dc55046358c5625820c4c2510311175e31581f717ca2fec0e045a58236202a28fc92d08b6234a286d1a511110f8e2208e5e85d712642e1850d05d50e8e2ee8b1d20a10e1e62487d51a59007e16e90530a16392c2e38eb11892337c02983e30eba0e8c00f8ddc834f17cc2df86db0d0e1b646ae8387034d13be2bf85070a9506e67e281b909c9137628885b1096f3f8c69743e78dea1bcc3668b2f0c6907f62ab8d3283cb0154640406380c642620ddcd430f3640c20dbc3af06ea1be20dac01700523d1c03389c4834b06940da81b702da241421788ca836f23cc21788c8836b27e40bc8173130506b60f8873e835707c4403419b85021d1a0c4c19b183e087410c86170c26183402185950b2641740c481ab012e02740dd91b10e7e2bfc7a681fc835741740d58127035906ae0fb86951d6606ac0db41898336086430b8613008606242508f1d1d2213f41f389651d1613120c4c2190336417460f821d0c2e184c30680430b2a164c2bc81e507d20d0c1f681891fce1b9c0da81fd91ee07c40d241e588d207920c4c1f7191607f40c48cc087fb041472941a5904a10bc4c289871199066e0d28c1f043a086430b86130c1a010c52f819b22e906ee0fb869513e63acc0dbc2f71b8a0d420cdc5950b2615e425081b70336356c3b687630efa1e043a7826d0f31066e1fe819a836f0cfc648901b036d066e074811914be0a3c0cd873f037626644b541bb90421f4c3a4419b81d212844f981bb05ee23dc0db8c7503350ff67c781f6874b26644ce41e5836e2dec17b41b786a213e41e88eb2836b1cf439d87370f321cd20d2cc1f043a086430b86130c1a010c2ca8593051e06941a482f71f9a2dec24f812714be12ec4ee8778834b06941478df102ce457c0938a5f0ef206dc1a181b4836f0d4463f89dc836b06d45bd8d411b8a07944cc88f6836b06dc24c81b4836f12ec77c81e4836b049c6e281ada0fa23520d2d15f0af2069463f830f203630aa0d2c351034a0d441f48fef0f0e38b43b4876d0ec61df436e8780834b0fa44ff828f1be2059c8af849509de13748828b650bde141452f83fd136a066e4cc81e4831b06d40fb41218242288453d817912790486090891302fa282a05ac33322122c2204ac1f10349010e12980430432087405a818d0c2e185404e80a10bee06b46cd85ef16560bc4228809516ca4174147819b221223020cdc3a508cd02562fb81ad03be3bcc04e905d051e3c3404a81b71f1e170c3fb8cf5033506de2fb81ad20ba02846cd85ef16562d940db83a596d2399c1e8909b195a13fa0dbc5f71b361bb40f38f8f1b1a35dc2558880824305ec0bf88f0812b3dcc4a181d9036e07f4029812100fa02546bb41ad9b3617bc5958e88831b02d4050821d0432094c02185f7035a1864315863b1b7e1d9c68e8d9b0bde2cac744905d031a1f620d6c253008602d410e82190b1e184c0d68759074a157425b44c1a0aa0fba25bc5f70142347482e874a874b1d64050858f12e2))))) (q (q (q (ReplayFast.packedGroup 6 0x2904480808d12c601cc4e18033147e134403a8a2f03fa018c15f825d036a193434c8071036e291c51e82b316d231fc2ab8358811b04ac51c80db00a607f4028808d138634dc5178901017629040318033147e3c2c5f086450c9a06743518699145a30b452385ab20ee28f2095c0db00a607f4028808d138634dc517890100c62f840cc81a1033a27d451680271c0e14cc69e40fd875e28f206dc05303fa014404689c31a6e28bc48084ab00c600cc51f805d117a0dcc1bc8383070a0e0451e8a39055a1e644d3812b148e0ed40e58f0b0c8a1ac407e87050346036c5f1412b86e607f40198a3f06f228f41c08a39055a1e644d38fa321660e440298051011a270c69b8a2f1202018c2d58a2d038e0674095818705da1a12095c25504ae11dc51b408d9202004c05d8a4103fa018c0198a3f09a24064323864b0c9a194433b8699121e269c0958a39011a0dcc1bc846c811b018c0198a3f00ba013c01883db075e0232095c9010176290400980632032193434c86470ca200cc51f84d103fa013c62281b7011902ee179812b147607f4029807f09c6270a03fc9631202004c0198a3f0762018c02e8119061201fc329866b0cea1ad435e81eb1e1619142218a3901760f6c487837306f212ce4d3846d9f5228f205dc033147e0ec402e88bd098e133c5bc845908da0de41c28a3d08e2269c06a80f301761ac413e8fd288db017402780311b620232221c3b107020f72179c1fd0256097451c80751fee018c1a5875884bb240451d806300ba005c014864d045e1a640198a3f00e6270c03a8a2f0762018c02e8f8307be28f42638db7134e03cc6949099088504ae0fe805304ba04ac143c96300ea3fda095c05303fa386c51c8063006628fc02e8381050e28bc48082f30e02291c5a78a39006628fc1c0802b03fa018c02e855f025628f41d783db098e2602179c3090d7904ae23690b302562de2143c1fd00a609740f58ff684bb0d148ad8c4a83fb00cc51f80531486097426684c91386290403c8901145e0a1c51d8d3d068a07f418686e316dd0aa61a282b3060d0a1e027805100a600cc51f8a43099a270c65e8963120201e451784c914820a1c51e82a906e60e0451c82ad1a7a2824299834b05e50aa61438a3d009e01440298033147e13344e18cbd12c601e451780630552067451685ab148e12cc84e42a9809e01440298033147e13344e18cbd12c624041d9806300ba28645f94287806628fc26689c3009e01440298cbd12c60ecc1548033147e0de4031805d1ff90976521825d050e28ea2d3cf4913110c2603182ed845e3c2a143c04f050d097652182ed04ba28f4184896300ea169a184ca43061224022d3ca2f0396071c221c717148d0c260198a3f0766018c02e83091f4a19321dfc0d5134d0c260318f0a84bb00cc51f83b300c60bfc35e86bb045e1acc1848a2f00ea09744b14309839607ac7fb8a47006628fc803907714710bfe0318033147e01741ed837912c601d43688a2e85db00cc51f8a4307660bb44b1807500e628bc17f89c3006628fc63d86b885ff018c01986d1147d0bb60198a3f14860ecc031805d00a60bb44c481010d621ae41ed8381147210b417cccb914810bb60198a3f14860ecc02e805300a20bb44e18c0b120228bc17c87031b26269a17cc063006628fc02e86b907b601c469e8381148e401c51c42ed806628fc5218c7b00c601743228f971201018e0198a3f00a60c440318a41064e0c6c51c8f9f147502363d68a3c80c7018c029808d197228e2046c033147e01de195890080c72bb4019c05d00fa01dc03d8a2f12c6270c4808013011a291c0198179005227d418883bf0b4e34f46ea80631476358c17f85330886194451687d9038e28f41db865a80c70234523807d145e240403b8963006634f4009805d00520c440fe4033811a291c480807b138601dc4b1807d145e01743228647045e1a8c32882ed06220efc2d38a410c86290c0198f9b14720cc4522855706120be41518a3d06f60ee41af4033862224040098a3b1ac60ef41928425004a40340318a45146e28b401989f51b9a303c1b980d301aa2e0c69c89a680671ee429983731c0e066401946439202169c520801309be190c51d8d63064a0094522904b06e6373401989f5033206742998e071459190e2d38a410622386c51c81fd066229122d3c32f06720c8c51c8a45200e28ea1dfc0f9077e290c520832f064628e46558a3a85db0bb452086470ca20234523890100ee258c03d89c300fa28bc02786430b4e28ec2158a430f5a3ebc38b47ad81a603544d380871bd51c765f0819d0e2f16ac51645a7811a291c03e82b30b4e01f438b464380fa28f43218a3b0eb21c5e1a18ff68c870bb452086450d5a0234523807b138601f451783b71f3240342158541146e313452145a786123fda176c2ed06821d621dfc0f901ee290c6f48a3685db28ec0468a4700f6270c03e8a2f009e0bb41de8de906cb0a6451b42ed8c8a403451b8de914860a1e21a8c97131102360468a41050e01ec4e180f900ee258c48083c100fa28bc0468a4105da361c117817f148a0d3412e8d631412406c7dd82b504362dba12ecf0b120102361768a3900fa28bc0e5890100ee258c009807b1386017419790190c8a023452183c101f21ac2046c05d00fa01dc4b1807b13860bb451c89010026) (q (ReplayFast.packedGroup 6 0x1cc51f840f011a0c4404c8a3b054a03fc480801700f23d1a07fc4251472026451d801506fa0e041ba837f12c6242c47d89c301a603944d3890101e601bc45e8f470c8a192c3338677023a13345218c93131210cc05b8fad04da2cf204cc4251472107400a89011e8e1914333876307020dd44b18a3d1216007447d8b4d05663e2c4e180d301ca026422c8741134e381463580f3027d023603983d9147d01e66d1864680e702340398cf700fd01ce039841d084601fc03c8ccc80e701cc065c015019501fe25d807e81970f0c1fa408d80e6005461e8a3b084a29042158a43078e0fd203cd10d193501ce03c808d019628ec8a783c505aa128c00a869319ee17942f485ed0c3a4424187901b1c9615c40398b77184a290c77d88ad03aa39c2065c08d1482032c06dc42b0c6e290a065c08d148202ee2178988812710b44c4408d86e6103c21289011472005c04680931476358c86c86ab0c9a3c2c014896300d2323c517409386820f14724408d9472240400a808d138501e61b9801500f2270c0498a4101760b6c065894f1475032e00a842b16ae290a05dc69319ee022c3d480ad00e72624520842d00e502c62178a3a8127103c00a8425120228e4046c067011a024c4a78d628127019c04680170052191c35390d9059228ec1518c42811b005c1888341005228ec32386a721b101e61b9840f00f20c4416d8a391e922624046834d068224045228a3b002e436435286ad086a2bdc521817f148e388c517408d99f62d1c03fcef9148501e62518079084a0e245208a3d16b2108423a8a4312da269c22d8771087e1d4a03cc62b1c920f0c4aa8b7480e712ec521407181d2270a031c3370eb101767a489c2809f0e0432986b50d7a2fcc7b8819d148e28b42d59011147900de5b7830a80670ed41d98a471c46290a017c0ad08a617e41234015802a04ac4b14021838e242200ac037148600544e18033147e13341d9806300ba00841ed86bb0ca200bc0188013120100be00a8135138500860198a3f070228e40108033147e014c1b983791b1228f200ac015043601e4504402188b2008401789a7009e258c06a89c300f201c40118a0880e3005422c8021005e00dc70280d30bd6179c3b5404f806e00542f68459005e11f400e836f041500be00a802101a621c2010c033147e00dc52183b3002a01740108963009e270c03c8901145e004c03980711312023c7d689a7011a01fc0178a372042193a047c0130cda195402681ed005d01fe00a80e104bd01ce01b8a43002a03fc0808103134e262451b823b1a1101c60478e26809f00844b18033147e00dc52183b3002a018c02e804f099a01cc51b8071131201fc51c80371486014c21a842d05f228ea03fc3811d8a3112039c037148603e40198a3f099a00844b1805d023a00dc52180f9006628fc26683b300c6017433886790d320f6c3198379148e28f42d581cf0d61008600a804f00ea01cc51789c300420d94038c08f1a7500860198a3f006e290c03989c3099a01d4517890100c6017402989891f0a19d433c822f086a1a640da8021147601c451c8c7d0aae291a01bc01500c600cc51f805d01b6270c096807f147224040da86450c8e192c33386510cee00dc4d38093188a04744b184c700ea2de45178459053202e451b80830161024e603818712c6036c00e801500fe28e412e8063006624040da86450d4628fc22c8dfd147a0acc105403780fe28e4031803301b624040da86450d4600dc00a8a3f009e024c0658e290175061e03f8a3900c600cc06d8901036a191435180371386005451f804f01aa1eb44d38a3d0126032c22c8dfc806f00dc4d380d300fe28e400a80db138604b40318033147e017448081b518e2191432589630cce19dc03a811d145e131c14c8b79146e1164809813f8172020c4c4403781a601fc51c801501b6270c09685eb0bce17b40318033147e01740288901036a31c4117896300ea097401a8037145e098c6bd8a2d147a0ebc84c407f80fe240209ac015009e034c06a8caf134d04b607b80f5146e02c6809898880ff036c4e18033147e014c02780b1131203d403f8a4109a210bc51d82ab060e0cfc010864b0c9a19dc34c8df5025a28f43d68286825b00cc51f83af05fd01fe06d89c31c3628ec03f812b80ea005410d8a0881630054027808f040a02c206dc0db1472014c0288d37145e013c65e8963120200542f385ed00c600cc51f8f0b0c8a1a040958379147a0ab4044802500222e7409f89f5025a28b2095c0631e16191c328801500a22f846e68199033a27d45168135040e065a06dc05300a234dc517804f197a258c48080150bce17b40318033147e01741c08be1033206844fa808900462e745b582a30a3636aa05dc4590175023600a85eb0bce17b40288199033a023205dcdfd147902361318a2c804324040318f0b050d005606d8a3901762904480808d12c601cc4e18033147e134403a8a2f03fa018c02e804f025628ec1d88021148e072c038842f1ff61ae44c48015201a1ac405789f5146e03cc0428241134e1c245ce846f1edd00860198a3f025628ec1d8808d12c6036c51c8021017629044808073138601d451781fd1a7a068c0c38a368347403412d418780a6013c6038c330a9e2fc423790ba8257036c51c808d12c601d402982ab060e0cfc7fb40db8176) (ReplayFast.packedGroup 6 0x28f403c831101a602644b18f0b00be0dec6364099812602143788a43147a000407680e5134e11e422d877280e300bc51c8901002e01e418880990162258c06d901900e2020206dc0b112c600540498901005e28e451e82a70c8a192c351867701b60454083810d1486270c4d384cb14b2034c1b988fa81b702c44b180730126036c04c8001005e10dc03c8355078a02c44b189011472034c07489c30c92130c52140db803a2d7a058c099148a01cc049802f00f2240451c8a3d054e0c44637805f06f6034c6d5851d113227d204cc093120200bc51c8a3d054e000403c8311068628ec1db809912c63c2c1bd864508561a8c521835d078e04546f64099947a01e4000834314760edc0178a39002a024c48080170622026406980e901ca270c4d3806720321924079864514861ac41e38115038a016a04cc01d00e62d7c049c00100f22624049834d068602c45204093931228f404c8093148102ee01188ee8133000403c834114760edc4808a45005e28e421a8a43078e026406980bb1dde270a05dc3c71476005403380f517d22ffc32285470cce1ac46f481c5146e016c13e8111016e269a04cc001078e01e41a08a3b076e00bc51c82a70622005404086450d46408c1fa409393120004039842d085e290c51d83c7012610dc8af88a716c20c3a049c901086e28f40178a39000201cc0698c6f12c603b407288a71c563a8c30f408192023c2c7fb88ef178e258a017c00100f20d1c19d8a41147602ec03c8001067628ec1a380db1481000651f802f1482000426889c31e9226240178a41016228fc000802f148213444e180930102290a000c0011e9226240498a43000200bc520842f147602061e88eee800328fc4e180811472009403c83111202000409a809912c504d6037801511f60dcc1c98a3d075e0f6c35e86bb045e1acc80c800380060d7a000c901147e270c0498a43010228e40178a4100f20c44069812b12c603944d380f3188200043a88988825701bc0098f0b0c8e192c32886770062347c48783730965000606989010126290c0178a41147e01e418880e5134e03cc62086750ce608bc3349019000202e422c8b770255024e0178a41147e01e404980d3120204d40cb89c2826b04d42d341978622132c3778678826b00bc092c42d1481024e0178a41010228e4012807316be024a04cc07310b60efc3954081805e290451f8081148613241d98099138624047a386490c9a034c34c813f0df102660408a43005e290451f8093002a041c04c4081802a02044e1810b147e026648081350249020615f802f00f202044c4811506a20f442614081920228fc0178a4109a201bc03c83111e8e192c32686770d323e14069813f07c1013652282fb12021abc1178f0b0052258c0018ff711de1bac2a381dd17ad00be51f8197120200bc51c89c300de01e41888f470c9a1a64026813f0102290c26690e88103020404c413f802a0dcc1c088fb12c5020607a8a391e8e193434c806f00f20c4400a8081027e258c47d811b06e60f8209fcf470c9a1a6403783110886035451d89a707a2044426140819e8e191433380730e4e1cac6388963003a029442d8081134e02e409f86c2809b00bc51c8f470c9a1a6432586770c8a199c4e1806f00f20c4403980d318e2258c07289a701e604742668a43192626247d6876d1f061b0a017c9c300f201cc1a581a3009a262404288ef0436328c017404d80f20cf451d83b112020d2c037831101ea10d4521804d0976116407a80d30cda3eb44d380870222030c5c88e9714be28da0d1c079067a28ec1d8834b004a270c037831100e60054052885b0102022c04289a712fe262421a8a43097611640d1866d017203544b18cb7072632ea0d1c901009b192c02681c51e16258c7fb81a197ae23ba0cbca3f00f20c440398015032e28e4012833d069628ec0d08c1916be290c21a8988834328fc480806b01a603a44b180131e16191c32880311a3e0dcc51e82ad226a35e20cbc901024e04d606980e90269061e86e8722827f1a8c83b413598e2258a03cc07900e61d9c520407980e6114201bc08b01120aac01b4077804a01dc38840198caa019c1b9801513ea36e400c8179200e258c5178a47073233cc0fc8b11038a013203bc2ab04162d0410f407380e628fc03b8a4100fe04d403c8754825b10b409f4079825a28ec03c82ab00e628fc03b8a4100fe132409fcc47148501e64808073147e01dc520807f025a28ec51c8cf700f23d1c3268699036e023209ac335120104b603b81018202290203fc077148201cc51f807f025a28e467b812b12023d1c326869900f206dc51e8f8b169a155c1b98a47076a1be2096c07f00ee290419f812a80ff01dc5208073147e04b403f8135060a04fc26884c913863bbc521413fa2061dea09aca4120e621bc02b8a43192e024a03fcb6100fe21bc44a412d80ee2904095ca3b020310ac2178a430133324c4c4407989a213244e18a4302160f4425e407780e628fc2078425083a28e404c807906e601dc48040ff8efa15ec3c1407780ee01ac00b8f470c8e1934353869921b20b241668a3b05460a9c1a28a3d148a3e2c380851d148e27d464c8565173902660398a3f01320dcc07f409980e628fc2128a3900ee103c48080171e8e191c35390d9059228ec153808d96d228f203cc4251472))) (q (ReplayFast.packedGroup 6 0x13cc4e180f9009a00dc00a89010042258c009805f00521ccc32281f10d6228bc0e281f880bb33b47ef8ff6809f0134025890100360ebc046404d806e005400c89010042258c009805f00960c441a0833d005228fc51c864d045e04fc34c804f0e0228bc6318a46806f00844b1804b120206640268a3f006e0c4419e8be1070228e201bc037147a2da40254037809a28fc0cc8001120200844b180130096131c1d7806500360c4419b8a39148a109401b8076809b0054000804b078a0d048218dda804300540008019176a23ec2e580211bb628fa010c001002a006447d849f176a012c1eb80210892109483440218002005400c88fb093e2ed448080211472006c1d98a4309c22d6a010c021003a012c155833d00ee3b7401b82f08043000400a801911f6127c5da85cb009624045e381af00e60e6c5178a2d1bb6290c27a8a3f0766270c00d802114720cdc2128be71489012e0008901098e28ec025805d147e2bb41d8806b003628e4212807106e603141ed85410d7a08bc0268f0b1f66258c4fa839f093e14cc677859c80e7136c270839a80e3006c51c806b003200042638015196e3cfc4b182ad1e1628f43268379202d0176025805d147200646fd8963084a009400084df148613cc4e184eb1ba6216c0528389134e3bac51e80d508b61ca202ec00109e6270c26f8a4301f2240403383bd14760c6400b8029045e10d44c48ca3146e0a0c32e404b94760004480844f009628fc279834709be0d344e18a39077a29140338bff18ce03fa025c0010622240426383b100d6006c51c834b009a1af41ef401b80320004263813f1e8e2fac37c40198002131c069801b12c603a407289c3134e03cc00c8a39009628fc037811d0cea08bc7a389008097006451c801b12c603a44e180e5134e03cc00080d3098e0054480801700ce047433a822f00520c441978d6314820f141f9839d1bb5006600d896301d2270c07289a701e600740698001002a00641cc8073120228ec2638067023a19d433b822f009627d47d98179064628bc5208c291bb5012e5918399201206bc0dc8a2f145a0ef47e440198036258c07489c301ca269c07980d30002131c51f806f023a19e434c801914760ec457683de8033240400d896301d2270c07289a701e6000426380d3147e01bc08e86790d3219d411784a1002a00647d989f50e0e33bc01881ff1fee0cfc639403186e60e4c07e83da80330aac00d896301d2270c07289a701e6000426380d3147e01bc08e8677003a0c4402e8337066a2914520842509c23cfc5f3803721da0064008401b8002034c263801b1472240402589c3006228fc038831115da0cd41558a41226a23aa038c05f1e1604ac3258a430cee432a018c071134e012c4e18901003628e40008031148210941a38ddb072e0bbc297853511dd00c602f80d3098e0054018807314760c8c78586470c96194433b811d099603dc5218a37078e07846018a2d1f5e28ba039c33b1a6100c6009805f06e60e5c01884e50caa290c33b84ca80e3012c01580010942394202ec4a10a0613fc70d8aec8097006c51c80d30002038408f89a70b4e012c27384f3024a290a025c90100be131c51f802f148a017402583b1075e28ec51e833f16d1017651f890100be193c3228d1f1e1628f41888b6915d9012e07d86650cce1ac405380b7038a0a141108255051a28da017c0fb0026017c19b80991e160dcc1bc86450c9a28f433386991f5a11646c483ad07bd006e00d805f1201006e000802f148201744c4801b057e034c2638015120231c451f84f31386012c7c2405d805e290400d82bf0002034c2638015010a1bc4521890118e228fc27989c301f20474025c6750ce608bc3288f0b17d200c46b18a4506e60f1438a402f80e226240178901134e0004263832f1e16192c33b890f00b900be0388989010a034c00a810d01c2270c0178a3b062a02c41c0837b147e28f45e089010c92290c23880d1032639d4057402f81c2270c03889890036034c00084c7005e0dcc01886550cee047407b8ca3146d00be07089c30036034c00084c7005e00c432786550d4619dc08e804b01f2290c6bd900f147900be1bd802f147901c621b801b01a60004263842f085a28ec521807101c2270c7c286730ca200c41b9837b1af628f2038c3d10036034c00084c7134e03ec041807106e601ca038c9a7010603ec1e880010036034c263807100e700c432786550cce19dc05c8f8508b2305c4e14071857e0e041bd8a3f147a0acc5a6901b19ee1e6a017c0d31af6038452189c30c922402000c079062200040178a3900e201cc069809306e60e3c4b180b18036240404ccf0b00be31b2049c001019601c2039c07100020054039838f11f501ce4808963000201c41e1802f147201e41888015012615e41a18a3b054a02641fa8023028a01e41888f0b0c8e194402f802f1472006c03980c1117a0dcc5f080311b56066413b851b0b7a381c516819d030219ec385409980be00544fa83f506e62f840a38daa812701e44b1800100e20f0c04c8093000a002c03c8311005e000403883c3002a0fd41b98be10332319c0ab409980e602c2049c31112c63c2c3238651002a27d41fa837317c237340cc819f145e2fb45fd4071800201e40398093010a01c4520834d013202c605d80a4813300bc51c8901002e) (q (ReplayFast.packedGroup 6 0x2974648843b08aa2b0455b89b112f229b44958993076e03ec05b805f011d044603a82071c42167c21d845514da165c56887d11401041e08382071946373a083c23d04864112038c22116da04cc1039159116217ec68782490876115403882611362275c4958993098e2eea080c0a1040e417407ec07522b103de03a82071ff209ac66b8f6f014203dc21d8455035a29b207bcc1500eb081c0fb8be500ea2db40d981a902a209ac3d285a110da03dc497897b159603f40808a0701a602841778c71155d04065b680230292021c00882070186214a07ec20704d6021c5b6814900463c8c0198e7719ad01d610e81f7040e2f9434a825301fa01d447a40fda226446207bc69517ca01f46408bfb1ce9035e34a8f9c80f301e4226878280f310dc07b80fd0efa448c30086f50dfa19bc36b80a10e6201e43b98731086e10742118ce080f3180437e86d70dea1b3403c86d51636035c3b18377227503fe1b980d881fb10dc07b80fd0c021bf436b844901421cc483e848d1b5903f6172836c81ef11243bc40f585c22f62072c58f05ad036e4b98ab313aa2ae45308a67154a0ee407c8d1a81ab17942f684071051034679285388197032c19c832315d1032e6e0893c818b12e423c40bba27a248205cc5471ee902c642f82f4814f2a245288173129502660b78a1681271444873408d889233ec1b14089814645fc007814919e1020e2398b2c81030ffc1f3407985ce14ec36a83e307ae0d6c5c640778a1214dc65c8bde80e707d43d24071913e030410d821d00e20f5c03b890700e6181437a86c508260fe444e407792562aac42083311f76310c15a8b6f15a101ce43088690da61b1c08d827900ee054a038c21d113e2aac495801704362b2469a890700e201cc430886903e21b4c36386dd023609e403bd0c90f7501ce48384590182181437a86f30d8a2cbc209889d0d5212c48268ac1159e3a6441b407180e205443fa87f920ea1fca038c21d155601c4160886110d21fe46da81870da501c606086050dea1bcc3628b2f082622743f98bcb0962413413c8acf106e43247e04067926205cc53940659eaa24c202ecfcb0001013e13f8a22809b09cc0f882811b39012e19f8edc806f3c3c6c14031806200dc4ac8179145500de0bf817b11f900c6549891f02fa284a017cc3b049d00861e983c9069d006e0a881f680330cbc0338bb7005d005688784ba80270e541f8849d05dd000e22c8b448003000400c8021000628e40098a3b003626240428015147e04fc01b890100623cdc4b1403799ee3d2427d81150521005600a8003147200845208901065e00bc02e89c2802b004c51d83c5002a0c1c0098a3b0006008400c8001056a34048af40158c8e1a9c0098a3b000628e401080190002005418883e90686240447d8a4516fa005c4b1803705460acc1818a3d06f62dfc1654037802628ec1a1801b1312021401b85ed0bce2e744774037802628ec00a801900020fa447d89630c9619dc11783c5003626242638f491386243c4d38cb3006e342463f85fb18f100de00d89890002342c0e28019196600547a489c312020fa447d896300be290c07c865d03260f0473a8265049a291a00dc0131476008452080190002131c00a804b001a02240458087134e00dc00d8a3f009a02043258677085a04b452183e909ce23ec4e1890f12c501361e2834316e1006e480804b002628ec0018a3900360ed464c8a46806f022c044800d002628ec0018a39004229041888327065a00da025c00314720084520804b065e2402025c04b134e013448089c3000628e401080190002131c00a802f0c9619dc4878963003a2ed447d80a505aa3cd48df404d800628e400c8001002a013452184e909ce28fc09f89010062013c4b1405d800628e400c8001002a3d1c7858a3f12c613dc027cbb5167223ea025c04b1486013601081248097000c0108019000214047018d01006702940118b6c805f005c80c4003800628ec009c0210201000e48080031f3628fa001c00312c6004c01782ab0042290400084c700620dcc1bc8a3d07962d347fd801507660ed45218a47097232d418740318042290419a8f0b0c9a1a64325867700be006400084c707b60ecc1da83af1486291c51e8e290e3a269c517890f0066270a001c0211482006400a88fb1bf60e4c1b98a3f147a0ebc480806b066a00c435e86bb045e1acc0018028805f0aac0108a41003200042638015010a021c4c489a701f600bc4b188fb1bf628fc025812c806300646fd8a3f002a23ec0108a410002131c03583350061012e1c98a3d075e0c4419f8901148a01ac01886b90d6207140d08e1e805f02144c48087134e03ec155802114820004263801500960c4419f833b1202291451f805f1e1600bc32280d5138610b4521810b07a2326402d8a47038a3172025c085131200840968a40806f28fc52283c516e10086000804b0042013401b8a39004a109415587111e7e127c2e383a8806f00dc00a8001120200844b1801300be012c0278a3f09e6137c1e289c3148603e402e8a3d07720a9c1bd8065134e01cc35b865700e2198a039ca3d00320d7422c8a07021e28dc14c8bed145d01c684081c503da016c0f28a2e80cb03543ae405d8002013c51f84df1486012c1e2803712020acc02e8a470782019419882a91489019600084df1486) (ReplayFast.packedGroup 6 0x2aa05ac009001602d4055cf9f00ae02aa12ac25108a902d67cf80b10556370c102879d049e057c18540b1816214647cf81950b6d02c61558d7d000a3e4c05884bf14ee3e7c08e8c388163142c04d88b28123002c00380b110ed0026048800f001a081415a8009016a28a4186805902ca015c74b8053219e02441028255192102d604882b50012003410280b5192228a47dd82550ff902d61028231192102460488057060d024612d809104a20c1c02c805f052502466e18205060e0c2c02b825f016a15742a8809084bf0c1c02b8c9704b6094422a830b1b860814127841d0ad509763c188c30a7a168212dcc4306161ff46e1820516de15442ae82111df6328471042558bf2156c2cf41bd9c2206f209dcbb1027509365078c9e84830a3c76f8072847f0d9c00f423d96da12dc660423b80a2014c664418f8292057c0c78d9683630e2479f412d94da299c1548a6881eb056c3a440cb8362381a03fc5990b3e14cc1a8401585c2026c00a8405239d00561708d4f002a22b400a84ab092e11d41b782e10136473a00ac09b05c2473c04d807f0146333c1708d4f092e028c065836f057a0c0400a40cb801e125c7bd407f85c2028c66791cf01ea475c1708d4f0976087410d85ef117217f42e0812d0376041c758807f1572152456b85d91fc246aa053cedb014e1d640658323123908e61298000845739645a042158bf63bc452e80108417081c0c885c519c6331423582791aaa16ca08bc207022d07fe197875883fb00348df88f883f316fc408417d8b8e42420a9c0490142162430180c102a61bcc59780ff167607540be8049033a07f41b086ff0d42205c71e8bdb17fa12ac0f585cd214a07e477c41fd83aa205c5e5885482fb1ffc74287de82a703040ea804901fe180c37a86f30dfa2cbc36b815302fa22740fe819d111e2f2a0fece850fc1054e13681530ffe067442a415384da07f40ce8153107d07f60a987fa82fb16ec0be41f989da008c3b241e5840e41720cec2070f5503fe0ce80ff0a3607940cc85ff005a1c940fac63d232907b60f48d2083cb02840ce41a78806396481b809f0429067606085bd0b1209cc5e840ff81a6012417286030dea1bfc350819d17b900b60f280ff028a00b402482e504e607c407d81a70de9079601680490bfe07943c880fb09161bf436b81a10962464426a41e5809216ec24982750e8900b61b991210d9e00b43c985a512de0dcc2f882a10d3a425436c402d8b7e0dcc367912101fe05142f886290db21a8437a802d207203ec3d0402d8be200b20f0cda50eb107765128598837f3b7c0df41cf8b6242242da41c79a86159c2d941c58f0215fc3be41b98372311a0dec1df1c2606f20dcc3d118fe164c5b340dd92ce176c06e41b78a66348a0dac6e91dba0cca010c0211d5d05ae185830d001e05aa0d9c151043d06a62c78f5a834707c440641718d0604d20b6c1a302da27040bd89c682db05c40b689ce834726e44db8175137d068638f811b0e71067e2ae8e10833b09cc2de86871fea3d120cbc5f71741061e893911e830316ec247817d858e22a20b7c63b08961c8430e41538c4e12c421c8296828f0544707413f8c021bf436b8dad1a0e12c434485d10b9e1964269413584a20732097cecb04f504b620287b481bb123c06e40c988120322095c22103a904962418c84818b1254062411f8a2a43da08ec5d5205504561f5897c8227106c089411184561faa083c5170e99040630d82511da2010a07ec27f074503ee172860281ef17e41288822819b08e43c7406d80da04ba03bc6170bee17046538076816f0b4c6b0408f80b20dc2046c173000101d616d83e91a9e1124046863508062ed45df90b080e30da42e190850932424c0aa917b10d6153c3fb847a80d313cc432405f80be01d410380691bb205240a7819119c630bc0438853002101a602f8075040e01a404781430a161704038802310d605348aa80cd1fee167c2998b6f016d03362e0850b040e0332047c06900be01d42d0808f16da3aec7fb408f840e094c10e88c3046a08b43f5815f1b2a14448aa906101b101a64098bc300be01d410380690a1617040388b6d10d6023c7fb80cd97663a7c439408f8a16081c02f807116da21ac2f7814d004605145e18075117e17042cf853316de153c72a808f1126025c42c40718a16017c129821d1c1e414c2cf80250bf645540ca820e80d316844368a71043a213c0a3877e80bf081c02f806904a617ec03885a1019a3a7c04585091bca017c10e90bd00e1033602f821d00e216840a1806904a6081c74f80a120ce108420e841f0e1a395c315916c80e3017c12980690bf6087403a82070a22383c6ec85ef10da17ec10e82071186057c88d8d1d035a28445418e1d0eae051c399406980be094c10e8075040e167c3f588c280bf081c02f905d01fa017c5b680f70266008c103911b00d23adc2f7807105b217045b690b5238e02de3ac808f908236a46ed8f0880e3081c82e8075205d01a6103805f20ba01d4527405f820e01d4103805f1c42293a02fc05f16da03dc099802300ea081c45885410bf634ac12490ff019a08e4442876b0a1215844368c4f15b229c44978995155e2aec77389b3039601a415280fb0719017e5b680f7026601d4103825501a6028404b8f050202041c038896d01d2099c08888b1047e)))) (q (q (ReplayFast.packedGroup 6 0x254396889703a2180c37a86c500e23c1c02f86030dfe1a8444781ab83560a6a038c5ff0e5a050c0e88759088e073403881ca83a344d402f88d6839b142c175859f110e1dca0e5cd4d0ee507260f888028367050c4358ce6812b1df402480a10eb21df42c386030dea1b140ea85ff0b42012417781b310fa0b1437d8773022e0a3c04a41b38b0e180c37a86db0bfe16ec1618a350a4e2abc0a28ed5040e08a44478ae0812b0bbc40b8ae0809b0a040268a05012906c66dd8ebf06420ce4492412f8bf2186a06bc5c1025e035a0d0cabb02ee24920b2cda90eb104062fb863b020105762ca903a829700d447a408f8a1617040e78d2d011e0e1a049c6030dea1a5c599809304b102de28585c118923da40e780b71fc23302049c5cd012504fe12881cd027b081412880db089a359a021c0050085047607d84890dfd04562a6854b0c6641aa088d1af0f81043628c800b032a084c0488fe91cc503e6024877c81ef04cc06c40df8782174c07c866081b73af400240d783be3f5a069c3270eb103461e98c3e819b41fc73080de8073081c5b68eb71b36008c0658a4c806b00d401c8f51041a444c67183cf017e3082062c1c91c8102d6220813e8163056c11c4091842642e2042c14509d901a61ec8e7f14d5018624386d8807f14243a1856e806f094c53840318286001410e80268057063c88d4027804e00ac2c885090bf60c0c2b482111682383a015c5910a1217ec2b78d271db2058418185090b2215bc72585c119be034401b90ad1699009e2c88509023e17ec6338ef11ad5004e4d48a5b04ae298a004c097105100163ac802704a200fc0428009005601a46ed81d109be087400980050b3e255c2e28061118600c411686331cf901861e48060810b17ec013802b04a208142888f4f08a901a6013821d04a2004c00284670b4215d40a185c9178607dc462406183ee17640f388c28057009c0098251000a2524584802b00d208742ba862b0c5e0744030891480d3004c0028b091292009c128821d0aea18ac31781d1150e01862d081431b4e2f0a015c013000a009c12880611612252410e802b0aea168406b85c902862f0c543891680c3004c0028b091292009c1288319062a087401585750b42035c2e481431786246a01fc02704a2018401f81270eb641f4034403f80c2004c0028027007e252412883ef16121684298909080d3004c002860e807f018400980051292009c12880610026001401f8b0880c3009c1288456807f0fbc015d1490b41009e00980051b522104013806911b5009e6418023002600144208da90056231c0768061004e143c3c240279906004c0028da9108200ac4638085007e009a042c02301da0fbc030c4f11bb60e6c688402b8122021400980051b52210464180911bb607448b180270056046425080ef09be131c04b80a101a6018401182050196364c22a85f9114603dc09a8f1f033205246cd82150ab235940e58b1901b602c449188cf178a249a058c319186a263a048c0270142004c00284511081009e83e8027010b004c0028da9108217046ed4027800a004c01385f9114605bc06640278b4221b477340138026001410280270bf60214284809104a208cc6cc85770a6614bc74f870900be44ac2108a8b02964244782820f0b56078c08e811500b60434062906e812314242fd82051d3e08143848421226a2a2a042c0270bf6004c1028025010a02d468e4027804e04d4013859b0b16004c00282050122090c1198709157624bc47580b08123009c2cd858b000a024455d892f0646286c2cb40918026009c2cd8005040a08dc10e87091a3a23ac73c80a10dd20e5c62d8dfb0c7a0f941f585d71185009e0138091043a383a048c005004e004c0488009157624bc1918a1b15a102460028251114636bc0429156804f167c299905a8027004c12880910b3e004c0138111040a02842fd82511a3a050c3c14111804a17ec0889193014a14247784111804a081404d80b5884228a2055c7db014f068407f87748123009c0028205012217ec08f8709004a43fc178409181221094048825500250246013801304a2001410286e9012208c41168111016a02842f482b1004a026c87f8141199e026c1588dfb1cf20e5c0e0805f03f60972048c0050dd2009c00982510156024405381118876383c2be8a56814f02848cb80d90f05024600780910142383c6fd857d1cf20e5c6468c5b014e1a5403e85d68157004c102823501560594007813d012202d621085ee8157350c0098111046a009400286e9004e0944102805500b207640ae87091e0a43fc0088dfb19fe2a04644843b0362022c8438cbb0286257c262880912a5009e10e8013840a004c2fd8e2102be087c81380ab004e22cc0db852d0e8e228c3de40ab82be17ec0028205204e009c0db843b08aa3afc5684027840a14fc0fe4013800a08140558249048a17e46a18fed004e29fc5d6805100b2079c0098f69181102ae055859f040a02d2055c205015602d62fc824b175e416a055c2050156087a058c32315a102ae02f8205175e001461d879d002607ec7fb40139b5e06cc821857d002618c455d892f06462b44278845680130b948b54005801202d405580050556370c10280251e99001615580b11b8608140028f9f1dba2da402980570f3a093c2b18a7716160bd2055c009010a) (q (ReplayFast.packedGroup 6 0x172c63481af16c5017e1f4849f06ce4402015c1d5040a17ec28885ef009e172c2ff90910056330c81a805f19c500ae02785cb0bfe424401781d5040a17ec28885ef031e02b425d801d0ee60fec07d845307ce00aa056c79f215d029e2f182ea812711d43b9404f809e024c07b811d0e9d02567028772809f024c07f84c703aa013a049c093012a09fc2c486030dfe1a840d6829a812b03dc3f8404f809e025405080fb0dfe1a8437a858901ee029c0c087e2814f1fa442240958b12028471880a7012617c436c80f7051e146c04b81110bfe094c04a8aa11b922ff425585cd015a263421684351e260d1454b4111a182223a053c51b212a03dc28d81d501f61bfc35091a700c306b45ed404f814e0124049851b005e04fc095801d0892001c06c8e07028a04dc08880610b76013a030c0fb0dea1b6c17285f10a4e0afc67b80610ee5013e07b85b90b7a16c43f385cd009d0446017813f003a146c08b85bb0221045e2f8809300920b9407d86f70dea1b6c09f802f003a03640a280f70a4e055c091827f0f4d029e02482e501ee024c28d8855014e422a07bc0f701fe045c06081b102721e4424981ab0ffd04e607b815301fe045c060862301f61bdc04985f1034e1dcc0d58138836303042458481091a1dcc0d381ab0f15045e08b851b22e5045e07b815305ca024c5e840f78b1203dc08b80fb041a02443b98cdd01ee06c408b80910ee603ec3798b2f0dea1b341068483090a21f4017918f0b86128425a863904f2383413280b3017a06540c98465166e0d6c81683a68123030c72c80911e09045e07b81b1022e180c37b851b03aa425404985f10ee63d0c5e8848310f906c605080f6830742543a240f7827e03dc0c181ab803a00ba0c1c4030092146c06c814520ca17ec07d86f50db60b9401787810d82353a07bc13f005e04ac8e5801d01ed055e15f82c31e861d6470b8772827f04fc0ab85bd009203ec37a80930be238b436c415780920b9407d86f50126146c3b7878d02ae33ac39a415790f2354a09fc13f02ae1cdc248879682af012417280930a3645cc5e8413f809203ec37a8093005e0fa4739804901f61bd436d82e50f9e357415f8b88827331947a187fe8127208437380930272055c118809701f60814313881b027d055e04980fb040a189c764813f99ba1dca09cc09d01260814312851b190605140ab8131179215543c040938a3617fc02482530126081c08b8b6d1fc644740118157026e4004726805903d9024e049826e825745fc01741238b1244e45ea813e8127162428d82210256012409186030dea1bfc36d86a10126028484a8527050204e41639139027f072414d4139a26606aa049c2810a3617fc2c4812b044202540a980490c061bd436d86f30d16048c2e281390292053c0d8828f044a056c09f80930a4e0afc04b821d1e0a2a8446c8599030602ea049c625238616ec04988908363177410191c30a45060e2e28be509ba08ec65a413f8a3614142888f310a4504e6110828f0502094c50a41238b120a042ff8221028a3b5410086030de61a2c147822502b2225c797411385a63c42086c01d00460eac0078519036103461038cc3179a338a01ec03d000902d605a888a815710845404083955a2a9c22d89ae80eb25241a8875880bf0a2c041402f800a017a015c74f005e1e0c017802b003a0b9407d86ff0d4201d4453827f1c7a060c77c407587d213ec08c8f18805f00ac28d802e805701243c18e3b0ef1007603a80ab1c7600740509071174e10140158773021a12bc1478a5f024e0342086c28f024e207477c80d1a0fa2782055c0750142113483884a30976301c31d83e9024501d600e80750f06054c3be80a1003a0b6c72585c70f8e2e942fe814d02aa43fc59086bf0576086c2f7407585b6353c2f6844905aa028400e87c500e900ae08690fe803b0284055802b027e00741f481f481570074055821d01a103564de89a108b626ea068c2db1cca0d347df40ab9c96007416d84a302260d3421480d51cc900ae00e83e9005600f6512844d005f036c09a402b8c7a412200ec01d0b960b6c251802b2296072c1a9844d03b900ae00e85cb1efe00f425182db21ea00ac214401d803a0b6c5c4401d8b8600bc09c82db09460e8400e8f691fae345c41c401d8b863dfc00e802f02720b6c25183a106ce034458683530e8202aa068c0d11f160d6420e874082730b6c25185c307420d9c5d3844d0bd22c340e78d148157026c8e78598805f0b6c25185c307423dfc1b3801d177e00bc5d38d4f0e82350c0508e8121fe026c09991cf01562352017c5c31efe007416d84a3074216b42d58367039a17942038b210c7e04e4050801d00821c4c64b802e839f03441ac41cd803a3c020e5c2db09460d046a841b18266073a06fc4990ee5017e04a807100be06c42ff87590b3e050c8e385410e5a07dc2ff80a10c061bcc37f8b2f0d42072c0f781f103e61f943cb8e251c9e037c73541cb8a66094c8b141b180e2017c04a8143029a0b6463340718b1a1d6202fc05f112e02540a185ff039601c40e6859e80e305542e0875918ce01c461c8ddb0361073604a81cb112e050c2e087590a66471c0e68ddb1081073604a8143238e14cc44b81648397025402f8897028605542ff875907de01c4299859f238e36a2038c75918ce30e46d7405f8bfe) (ReplayFast.packedGroup 6 0x7a01ac01f0056181437a86c51a9a081c050889d0de62cbc37b846106b642dc66f402d8056007c62c81f6805700b40fb8021006217fc7db8599005a00ac4b78036805b00ac0ce801e8057007c018820d009a00ac02680310bfe007c016859905ca00bc010803512de07dc0ca803b1e0a463c07f404d806217fc2cc82e5004217142e1896f03ee03fc01dc21d14e100b600f8021005a17142e180911106060c139880e805b007c018802d006a065401d8e591e0900ee010801f01f61bd4366820d1ce2102c13c826701660284081403581f61bfc35086f50d9a0084106801f04d6099405980bf018609e43b98a230b9a16cc4fe835b013e118c74e8804805b0834015c2690322052c01a8ce31cea428c05f8afb1f121a546408c21007646ca00fc01f005a1cb43738084803f0134016801f01b20534015862500c20124017918301f61bfc35080a7053609e48ae40a7805a1cb40d64061809a00b4396801f01f61bfc35080a700c24722053c02d0e5a1e1c042c02d0092007c06c814d005e00ac8c18cbe80bf01546688968805700ac00f802d0e5a013417288e90f1100ae018802d009a007c39680fb0dfa1b5c172802f0622188c01585bf016a2242015c79700562032016c05f003e013417280fb0dfe1a8401086cf0de62cbc01680d70b8a17fc31e8631010a46045e8408581b2052401087af04161d7c25485e3018d017e010804d01f61bd42f8805f015a021489086d8810b00c402680a70bfe166400f8205005e17140428f5103220a241458afb166e178c28b82f7239a0d4a056c01f2301029e02f8021003e013407d86f50be21ebc8c086d880bf00c42ff8599003e036402682e500421f2c042896f043a1eda016c021019200b42868801224a1f0200fc01f00831cb407e401f8b8600bc00e804d01f60814018801f00be03f428581430092053416e8761008201448bc87730f9e337202fc5c303ee00bc1f4804d01f61bcc5978205006217fc17581b306d2029c5c485e90a3216640e38ec71185007e017801d06e6013407d86f3165e0c44010801f036622bc3eb805f1141007e3b9802f003a013401080b106b6007c45780ad114102c63b980fb0dea1b34058889d1df20492058c2e507c5013e20086412391013607c872d006202c440880f90e5a02c40a181450222142c2e08031009a40e40fc869f11221bdc0278602822300c441a40b181f200c48dd85ff0162044407c872d03e21f92088c0f9028605143a485830cf9031e0108191040e330c13591a104f2031c7388dc882071dcc0608e7108bd0326010912101910316062884281ff03ec37a86c500420364050809121f21dcc4259131030500c601880fd80421df207bc5cd1d1903ce2f783cf206a3c8481a81911b01035e04e814f01b100c6017803101ae164439685ff03ee094c7fb40dd843a3a5a064c6cf17a102160178089003a0212062c02104da2f4444688a0815b111430286f50d8a4232038c0970455013e29d82dd00e101260aa81428043013c0108049015a031406c8149223503160508048815b01241b680c50b760124010851b0bfe0b9407d86f50db600bc10280a101b205142918d050a4e141415f8d4f015a06140938e6d0b32276a056c04901420084042c21d01b101b668687408093162404280ad0092013c01081991056180c14086f50de61bfc5fe8dc90d2e1a2c35083c1033a211478b8f531e322c7c5ed80f300d902160568049009e06740428589087902163a780ad111e1624056826d0be2180c37a86f30dfe1bdc34b8b2f0d42435414d877303d6012402785c501fa36cc6f784ab010902b605680fb0dea1b1436d82e501ba03160108762815b008443e802101f6013c05680c5041a09a43b987c319b9031689680ad009e03ec37a85f10dee43543b98205013a00bc01091c50db60b942e280c50a82340c68282bf028a025c15c8c211dd2236478240c5815a03ec2f886f721aa1dcc452804f013a025c879818f14a902b601091c501f61bd436d86f705ca013c2f880d9028a148c6828505015a053c0a480c521aa20bc36c8773113a21ec0648794818b008406c804f029e02b48e282e501f61bd436d81450a46141468282710bf61daa056c2e50042471407d86f50db603640a285230a0a3414027814f02921e042fd91550ebd017e13a86ff0d421bf436b844502363cec26c829d05420ecc08180c48057046c6744021805e007402781d501f61bd436d82e50bfe00ac02f8021032202b415f80f706b60da48cf8773005e00740ea80fb0de62cbc37a86cd0d8a1a5c36d82e5009e172c59880ff0a0e03f442640ff8a42188c22e40f7809e172c017801d03aa03ec37a86c50db60b942d785050a42188c85084170ed902b628d8599015a03dc24f83e9183503de00e88a708a6154c3bc84bb09622c5a056c01d1f1603da010c5cb0a361664010801d239a434c2d98505015a03de07b863d08a60e2c1a740f787d20d4a056c5cb057e0e4c62b852480bf172c28d85990042007436d8f89202a017c60e8d6d182a05147ed845307d20d4c15f83930a4a1414634405f8b963e2400e851b0b3200840568f03202a062c2d485ab16260d5c22980f71185008600e8df914660b3c02f8453004102b60a484111be100ae027802f03aa08142e585fb0a2217bc0c780ad003a00ac02f8b6481ef))) (q (ReplayFast.packedGroup 6 0xac00281e5005a17dc186805300e63fda016cc91116e399c74380571d423562015c021040e00b430b821f0046182c0158005006201a401d85ef16de3adc01c816510b6376c84f8cf880d30084018858f005a185c103821f0c16184400281e50142366c2f780690c6203dc3d98cc100b207a43714031804200b430b8207043e184401880a1104e01a62508450806300b4018859a807717a420e876a806300841038617043e008c30586110a6214ac31885ef08321daa016c04300d200b4010803b040e087c2cd8b550bee3adc0db402d804201a40168207000a07940008dd5006205cc49180d3010a249473f83c50b3617dc7334069840e087c00281e502a214cc0fb81ad1baa00c648881ff14c900b6103821f000a090411e402b884a06da009c0210c5a128c24e84a5009e004c30c85e50bf21d2c083802b07ae041484a907d024e1b9c25a88bb0fa600c4418402b8c5a004c081842706b1004e010862d005a18742f28107004218b4016861d0bf2013c252802b144e416404d80a30d96381c07c806f051e004a025c21910cd00b60108427093a00ac31681970946107c10e8107005a01d47558875192e3ec4088402d8042128c0278b87094a00ac20f810703ee183410e849d0c5a065c82d821901361d2c7598057141e3e841338a5f035a00b2015c0430042044c24e84a3020a18b4072861d0bca17e4025802b00ea07dc0b5806880970084089862d093a128c08280e500960782089c0210c5a010c39e411183ee0692083c427005710a43178d010d26364401589ff020e3714086c21d0385041e01089ff009e18b4317861d0bce17dc2fc81bd0136000429481271d5621d47d0829519f2297c6a241058042289c1f7402b804210a4027862d0d26364401581050c3a00842fb85f91c2201d45c380010ec6135c47d8bc7035e3b7c05d8cc114bd041610e802b804210a431681050c3217dc1ac802a820b0084214862d020a010c82c4105804210a43498d910c5a065c08388fb00a601d418782b7020a0082083c021085218b40cb8abf0d2a01d418782b7020b416410c860d0bdd040e01086190bee00aa049c01f012503fe02a8b9281f73f7406e401383ee06b4009874e8193032405580bf12510326064892e81f3002c1098b8102663fe47d040f78046032a06ec4fd10323252053c0a713ce27bc05588e0814f029c05a80bf11cd029e46e806313d9000e2bc80a7004217dc5c580dd014203dc2bc8021014e17dc5c580f9003a0d1c19d819710ea18ac07d85e9003e2c842b685730006047c0ef83c918a103ee07c8021014e03dc2fb82d10a22160207cc0f9078e15e401080a70bee2e2c84f84c281f33e6c2bc8021014e17dc5c5812701f215e401080a70bee2e2c83e40f981f2025400180fb01fe02ac4f2845b134903fe468845b11bd03e62bc8021014e17dc5c5909f01f203f60438fa081f7239405589ea81f315e401080a70bee2e2c84f8f570fb2326c04940f78af2008405385f717160b8c1744093809e024a06ec2e122a1029e3c080a705c2071206cc8350afe20ca06bc4e700f6033e0828094819302d456540c787862b9a062c31107b900a6188802881870c4c3ac40bf863a1d6205ec31b0eb102de18c8758816b0c7c3ac40b186461d62056c32b0eb102ae1928758814f16143ac409f86521d62048c3170eb1023e1988758810b0c543ac4081866a1d6203fc2fd0eb101c622c840c80df1164067406788f21dca030c47d0ee5017e061877280b7126c3b9404f892e1dca026c4950ee5012609e8004808b09b45ca40398a1200e2020c34114a500ee15780aa806f142c0ae4035878a321a006ca27001900c624084ac805f2bc4217899e805b29d44d5845b14f100ae0da8758802b1e940df400d801a0052010c00d0f05007e2018772801b0104006802d004220cc0068031004222d4006802b0042190442b400d806e007c01a84a1006200b40a1850b0b8200ac2ff802f00920534089863122f2014402a804504a644d400688d9020e1a6c27a8dd0806f00b400f802b0bfe235c1299134806b007c2ff817d0bfe00b400f8143005e044c29d86030dea00ac31e85c113f61dcc05080c10a1600d47218081111d00d6016802b006217c43f686d91116013c0fc402d806a00dc84a802d05ca00ac01087ef018a060a01bc021006a00c42ff8599005a03ec37f86a105ca00ac00f83730b8600bc59f83110fde07dc4b79091098e0fa454690f9151e13d427089cf152201bc1d983db0d7231ec141829a806b050c015803511ae3c4400f4035805600c40a185c10a1606ec01a808f001e00348bc805500be037201ac02b02860e1c00f836f1e2100b6050801e8057007c017802b02860534016823f1e0900b6015802f0286007c0a6802d012e35aa016c02b0b8200c428585ff003e00dc0298eb106b600d401783ed2016319c0a1814d005a21cc10e8f050f020004033810700fe01942a4843702e604b201bc02b003e00bc62c8143006a012425085c1008a025c5a08e59016e064c01b8b3716961b8201bc02b0b8200bc00f8c59028600d42508049008a025c5a081070c6200dc07784f506a100de00f802b005e050c04b8b411cb202dc0c987730a76180c3798b2f017a016c1b580f719bd00d600f802b006e1dcc01a85c1005e050c21b810d164d00de015814300e2) (q (ReplayFast.packedGroup 6 0x40348849043a079420a402b80263b74855402992ea042c64a402780461d24013802104ea1134009801d0052367c3bc8021000208740f5863b236a40740d64029896a0084255844d0ef20084009863b2186035c27e4027960612ac257809501660332011c02104a2000200dce731d5100665e08092802f023c0488946800b0014031809f017e24fa002c005128a030c4a54009960a02dc4a84005815a02d457c4001800a320c0004005804200040b880210002001410285f90012164c00b82491542248464b817f17ca298a00bc021000200142c9812f0c56006409880270d96008c3168161002e08142fc80390036029470090270022475410a83030a260d4c1e48c511d563ce40798f32803700040118205011601b200cc021000208142fc87dc802f00840008005014200f451380490269000600b800116da0a3a000c021005a2ec400b8001052a0a3c12082071ff23fdc01185951fa9005e00c80170f0100660108001005a00242c9813b0d910006016813b00560024490802d0002006454a80bb19021a5454d8f9f0109006600c802b0012248401680b7015a023c54b8a9b154232042ae808d14c50066004802b1242006c00c8a96803700b40b480010056002449080b51536320405d40199dba3eec01d8a94802f005c015802d0a8205a4000800900322a8c2a28aa10b363cbc00d80ba8033150400c83d30bb1006600489210a822a5c05a8b131535005e2a0802d0012005c00c85d9141e0f541e987cc8033005c016854102d20004004803900523e2c019824d07a2130c7778aa3153a2a6461880f113a2074c1dd8a9500322482019c0210a82005c0148f8b005a00240198d091bee26b454c8a9f08b6018403385e5230d00ce00b80290a8200240198035153a26342168a9e806b00b40b4800103a63e2c5078295061e30c4078810f02120ad40308083096a2b3c56189d90776006428f4033932e2b5c2168ad2805300b42a081690002002401c8f5f1bee09340194017805a15040b480010072013460f8037006a02e41a5834d00ca01443a58c9f075a0f3400b8ab1159a2b1c03583751bfa1a8c35c80c4802f152455a8aa5156601ac00b8dfd0d6a08bc0144051805a15040b480010faa15240b980990482299a01ac0370072410401a4037800200245518f5f0a8a00dc01a404d805a1504004804d0bb2015c1ea83d3015e3d8c54f404d805a150450785d8806f002401c9041068a2a8201ac5411f160004004833d068a00d401b804d15461514550404d800201342a289db18be3fda026c04d15b100de01b8545009b05dc498403795aa2abc562892f159612d476940338002435c6d0842d132100b6010802d00563f4400081db007203fc01980f51fee164c02f402b80560a3a016c03700b20144004803900ba2484026800103b2298c016817f1c222a842ae83f7152e02d454d404d804201640288009007201f405d83f7009a07dc54d8a9d07b2037c3088b5a810b02d454b405d8042002402e8593154201f400081d914c605fc490407d82b21b2202ec009007203fc54f805f01ea017202fc4b10eed013602c8051001200e41fb892101022a6a01dc0ad153500de02a8059007237b425a803380122a7c7e881db14dd00260108279006617e41028005048e0924004803701b6057c2c98161089a04bc6c9862b0c5a416c5548f49192e3c14077805714ba2e5c6a44037804200cc10282790bf2092401081350013008400282050bf2009c2ca8a27025e18ac6af8009155100ce52f802104f238346608b6d040e00ac04381df0266008c008804d16e6113401980e7006e08f406586310c0e18446488d0f0f7e2c0401d80d91dfd00ee01d8222806f00840158d6b006d01360108b6d004609e466081331c1a021c015804d1ad616546678e950c41013613c8fe3198100ee0008175131500e60108039007609e40268b5d0b2a017c7068cc1010e04cc01191830022032c779915e80bf0084026806900723b44708803b103e00040ad865e809b00ec034802b14bd0106020804d126a07fc572404d810a02dc49c404195ba24cc0588ada8077008403480390c7600ec1478edf040e00ac2278b5d0c3a16542f280411ab601cc1a48d0100be128402680ed1ace457c06390da80bf0084011863b0c6203ec065826b00be216a039c0210056113c10380690c7611a42814041840e0ff201dc02100d200e431d803b179e01cc03e844b04360084364860b124206dc54a80b7015a2a5c0208a9a80fb008430e85f712422a7405881ff152e3b7454a4073804200e4034803b0c76113c7688be50d2a06340fb80891de618c454e915f009a0c3c64a8a9708562a7a034c0210c762e7c2278004807700e401d815100d100ee010803b0c762ce40108039043602ec000805d176217dc0808ed112ee05bc17b819f02c901a60d68a62807700e436581310176000201cc0210c7600e4227905880732db40028a5f0042001431d80390bee187422581010e762db41478f2f005a15740ec8bd319023fcc0b24039800a2db452f800516da0a3c83c402d924228540bc8a6280570084002803b0e4217dc02e8039005a00ac0f281a11fee032403e8072807700e4010802d005600140f2821d0c3618ec00081a11fee425c064403980862db2016c043005900c60708126805b0084103821f0046) (ReplayFast.packedGroup 6 0x500060002002c023000e00e452f828f000a000c011803914be1d3c0ef81eb0d2a2f940fb8e13179e2fe4010808b038203043b485b91fa5001e011803d0d2a2f94376800914be33040038e2f03ae2fec6408073033626044764009807a002c01186ed17ca1a5401b9111038a0144004802111fe130c3bc907d11da027404b8bbd1ab1002e0a381f6800f008c81287a4800b00dc0904003800e000c0348032800700cc002800f005a000a002c033000a003c0058003000e01e4009806508523f0c02982d1001a0044839400d801e01e4009842905a2001c005806500a63f0c0028003001a004602b8a0f05be03f40058079000e01940298a0f1c1a000a006c00d00f2001c00580650bce014c00e80031d5633e2006c00f00f2004c21482d1000e002c03280531f8600740018087001a0042002c00f0016000c003804f000a02540498f8b006601e400e8065181a0d5c0298019001b0fd476f90e2800b0284002800b001a0f4400c83d5002e029c736807f002a2c3c58380631299005e005807910dd003600182070f4500160038009002e003401d80791b1e130418684250009003600b84a5001e003200bc00f002e006c006c429001a00ca00dc03b024d005e24e8126801f001c00585e5006a0192005c00b0842005c0018025006600dc168833f004600e401490ff02821e940d2400b802e004c00180370072105488f40038046000c3a7872f014241ea001ca5f051e002c0078033183e007403c8003068635041d2400380f2004c00380650bca10a419d8003005e2ba2007c28f093a00ec007809f0036007c0018027069200ca013c03b15d2307c017401f80761274147800f013e006c0038d01183e007c06e80551902009c0b48030804f00ec00380690081006e01d80071f3602342028d00801f00ec00484e718460e941e2808e8017002c007803b0012127400384f9012200cc00680aa801f002c14780350012308c007800d00560202007c013001210a400f8d8f0e96023c1d2400b801600cc05080270e55002e003849d0076140a003c03300c2003c0038355013600cc171803f0036108486f400780c2003c003808f00461a54051803c800f00cc182830300120074011806100be006c007800703ee3adc021800b041217bc00f874b15ce10840508047006e01140ef803900de41f406a804902f6272c4e6895b1f7a2722024c74b096a27c2022c1f7001241f40b64043806618b40078186800f00cc181801d0c56028487f8007029246da00ac01500461d22018c0370349005600a827303320a042a085cd03e207dc6cf829b0cfe056c34f868f0dca00c42a1877d044246ec66f8f8b146100c60ad8281044e10d408a40158e7e00c42bf80150b8a056c14082210a8206f452586ed007b00dc4614031802a00f414082210a82173440785c502b606f401b8031051e215c52589f702f6011201ec0371c1d005600a8049006500563be85f30a0e00f4021820300c208843a7873f1fde067466181910b8a11fc00a80d101bd010e2f0868d170900f614085df02b62e1438c86910dbe10c427740319bb239ec66381911a3217ac7fc400d85a20024006830f169231fc0418d8e80030214000402981520002012c05d0001006e02c8000802f010c000400f807a0002006c033003a0b440068421004a003c00b8d7900f631d40674017800201740258000801f00cc00e82d1001a004c0078d79002e000402c805300f60024050821d18c218c464e9166802f01ac756400f86920284093802901050026004804d0065002600d8009086e0464010812700da003c23f84a5094e016c07180230132383441090950ed21b64018869d103a005a018d095095e1c3a007c023000201b400480211c7e00f421b8051011200c401c81631762001c00785150b0218c42dc83fb0182026471f8d3f0242223c4108cd2806300cc000800900a214442b99005007a008409386310ade168c71f806d011234fc1818031012e019c038807d118501b60008009004200f409380eb1fdd00fe10c800080370024000802300ed0026000800900a2019402f862b024e04a4074810c80130024028806500be0284093400980a2019402f803f01820464004880704e6006c450400980a2019402f80090046030408c806d04e61cfa036c05100ca017c01f806d0e361f92036c1f105421a7473989a3014900fe000862b043a01b2004c05100ca017c01180c1023222742fa8831101a0144032805f1a4a2fdc2e6803f14f9001600080750086001400440ab800201d40218352814b25bc6cf88328147059c0b4800f1219027e02f84fc81333b7c6524081813e026404080bd1269027e49b8ae301622baa04cc939016a2b92030c0610001005e0d1829e8013026400b80088133250457e80ab15e902461e8808f80260c3c6188405085100860808020811b06e4010408b83520082044c87f004101de03b8020810b062401040839c8a008203ec217004101b67c6802080d73ddc010406997460082032c61900410186309802080bf18ec010405d8c1a008202cc6090041014e2fc802080a317dc010404d8b260082024c5950041010e30b8020807b1854010403b8896008201cc02303c900de10e80008033015c0298059078e006201ac021089a00ce0218000805b))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok23766 : (runProg 6 (evenMask 217) (s23766,get4 s23766 0) p23766).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H4_R1_H1_R1.H1 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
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
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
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
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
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
  have Z440 := (m.sepC 9 (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z655 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z656 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z660 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z667 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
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
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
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
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z989 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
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
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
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
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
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
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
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
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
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
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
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
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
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
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2163 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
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
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2469 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2486 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2488 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2490 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2499 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2500 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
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
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2579 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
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
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2638 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2640 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2644 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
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
  have Z2666 := (m.sepC 51 (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2676 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2682 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2686 := (m.upC 51 0 [59, 35, 19] (by decide))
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
  have Z2748 := (m.upC 52 1 [53, 54, 36] (by decide))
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
  have Z2789 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2790 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2792 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2803 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2806 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2807 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2815 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2843 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2864 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2946 := (m.upC 56 0 [48, 24] (by decide))
  have Z2947 := (m.upC 56 0 [40, 24] (by decide))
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
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3103 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3104 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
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
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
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
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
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
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4037 := (m.poolC true [11, 55] [2] 0 0 (by decide))
  have Z4038 := (m.poolC true [11, 55] [2] 1 0 (by decide))
  have Z4039 := (m.poolC true [11, 55] [4] 0 0 (by decide))
  have Z4040 := (m.poolC true [11, 55] [4] 0 1 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [11, 21, 50] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [11, 50, 55] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z6337 := (m.poolC false [15, 46] [57] 0 0 (by decide))
  have Z6409 := (m.poolC false [18, 27] [57] 0 0 (by decide))
  have Z6493 := (m.poolC false [23, 27] [57] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 36] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 30] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 30, 46] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 23, 27] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [12, 23, 30] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 27, 33] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 36] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 46] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 20, 23] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 23, 36] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 36] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 30] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 46] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 43] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 30, 46] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 30, 51] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 46, 51] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 27, 34] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [23, 30, 36] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [23, 30, 46] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [23, 46, 51] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [27, 36, 46] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [27, 36, 54] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 46, 54] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [30, 33, 46] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [30, 46, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [36, 39, 46] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  intro h12 h20 h28 h56 h63 h64 h68 h74 h76 h84 h90 h94 h96 h107 h117 h120 h127
  have u12 := negOk (f:=f) (i:=12) (fun eq => h12 ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mp eq))
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u68 := negOk (f:=f) (i:=68) (fun eq => h68 ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mp eq))
  have u74 := posOk (f:=f) (i:=74) ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mpr h74)
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := posOk (f:=f) (i:=117) ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mpr h117)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u10 := (R u74 Z440 74)
  have u53 := (R u117 Z2719 117)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u3 := (R (R (R (R Z4037 u12 12) u56 56) u76 76) u120 120)
  have u67 := (R (R (R (R Z4038 u12 12) u56 56) u76 76) u120 120)
  have u5 := (R (R (R (R Z4039 u12 12) u56 56) u76 76) u120 120)
  have u69 := (R (R (R (R Z4040 u12 12) u56 56) u76 76) u120 120)
  have u32 := (R (R (R (R (R Z4835 u12 12) u56 56) u76 76) u96 96) u120 120)
  have u43 := (R (R (R (R (R Z4873 u12 12) u56 56) u76 76) u107 107) u120 120)
  have u122 := (R u126 (R u121 (R u90 Z2998 90) 121) 126)
  have u59 := (R u63 (R u57 (R u43 Z3030 43) 57) 63)
  have u61 := (R u63 (R u62 (R u57 Z3125 57) 62) 63)
  have u125 := (R u126 (R u121 (R u117 Z3155 117) 121) 126)
  have good : Claims4 f s23766 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z5262,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z1235,Z7499,Z1235,Z1235⟩,(R u57 (R u43 Z2095 43) 57),(R (R Z3092 u59 59) u64 64)⟩,⟨⟨Z387,Z5725,Z387,Z387⟩,⟨(R u63 (R u32 Z1560 32) 63),Z7708,(R u63 (R u32 Z1560 32) 63),(R u63 (R u32 Z1560 32) 63)⟩,(R u62 Z2351 62),Z3517⟩,⟨⟨(R u7 Z723 7),(R (R Z6808 u28 28) u68 68),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1792,Z7815,Z1792,Z1792⟩,Z2505,Z3866⟩,⟨⟨(R (R u20 Z992 20) u28 28),Z7189,(R (R u20 Z992 20) u28 28),(R (R u20 Z992 20) u28 28)⟩,Z1937,Z2674,(R (R (R (R Z4895 u12 12) u56 56) u76 76) u120 120)⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R Z5428 u56 56) u120 120),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1341,Z7537,Z1341,Z1341⟩,(R u74 Z2171 74),(R Z3123 u122 122)⟩,⟨⟨(R u90 (R u74 Z485 74) 90),(R (R Z5776 u56 56) u120 120),(R u90 (R u74 Z485 74) 90),(R u90 (R u74 Z485 74) 90)⟩,⟨(R (R u32 (R Z1632 u28 28) 32) u64 64),(R Z7739 u28 28),(R (R u32 (R Z1632 u28 28) 32) u64 64),(R (R u32 (R Z1632 u28 28) 32) u64 64)⟩,(R u126 Z2390 126),Z3619⟩,⟨⟨Z799,(R (R Z6839 u28 28) u68 68),Z799,Z799⟩,Z1826,Z2581,(R (R Z4736 u12 12) u76 76)⟩,⟨⟨Z1088,Z7293,Z1088,Z1088⟩,Z1971,(R (R Z2718 u84 84) u120 120),Z4960⟩⟩,⟨⟨⟨(R Z294 u69 69),Z5534,(R Z294 u69 69),(R Z294 u69 69)⟩,⟨Z1386,(R Z7593 u28 28),Z1386,Z1386⟩,(R u43 Z2248 43),Z3339⟩,⟨⟨Z632,(R Z6717 u68 68),Z632,Z632⟩,⟨Z1723,(R Z7755 u28 28),Z1723,Z1723⟩,(R Z2451 u127 127),Z3696⟩,⟨⟨(R u65 Z856 65),(R Z6858 u68 68),(R u65 Z856 65),(R u65 Z856 65)⟩,Z1849,Z2613,(R (R Z4782 u12 12) u76 76)⟩,⟨⟨(R Z1127 u94 94),Z7412,(R Z1127 u94 94),(R Z1127 u94 94)⟩,(R u7 Z1997 7),(R u126 (R u117 Z2803 117) 126),Z5006⟩⟩,⟨⟨⟨(R u7 Z336 7),Z5670,(R u7 Z336 7),(R u7 Z336 7)⟩,⟨Z1487,(R Z7645 u28 28),Z1487,Z1487⟩,(R Z2319 u61 61),Z3388⟩,⟨⟨(R u74 Z679 74),(R Z6788 u68 68),(R u74 Z679 74),(R u74 Z679 74)⟩,⟨Z1752,Z7774,Z1752,Z1752⟩,Z2486,Z3782⟩,⟨⟨Z961,Z6957,Z961,Z961⟩,Z1899,Z2652,(R (R Z4852 u12 12) u76 76)⟩,⟨⟨(R u71 Z1169 71),Z7458,(R u71 Z1169 71),(R u71 Z1169 71)⟩,(R Z2056 u56 56),(R (R (R u57 Z2948 57) u59 59) u61 61),Z5212⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z5290,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u121 (R u90 Z1270 90) 121),(R Z7512 u28 28),(R u121 (R u90 Z1270 90) 121),(R u121 (R u90 Z1270 90) 121)⟩,(R u121 Z2126 121),Z3104⟩,⟨⟨(R u74 (R u65 Z421 65) 74),Z5732,(R u74 (R u65 Z421 65) 74),(R u74 (R u65 Z421 65) 74)⟩,⟨Z1590,Z7716,Z1590,Z1590⟩,(R u62 Z2360 62),Z3531⟩,⟨⟨(R u71 Z739 71),(R Z6814 u68 68),(R u71 Z739 71),(R u71 Z739 71)⟩,⟨(R Z1814 u67 67),Z7827,(R Z1814 u67 67),(R Z1814 u67 67)⟩,(R u121 Z2535 121),Z3875⟩,⟨⟨Z1051,(R Z7217 u28 28),Z1051,Z1051⟩,Z1951,(R u20 Z2681 20),Z4925⟩⟩,⟨⟨⟨(R (R Z163 u3 3) u12 12),Z5457,(R (R Z163 u3 3) u12 12),(R (R Z163 u3 3) u12 12)⟩,⟨Z1368,Z7564,Z1368,Z1368⟩,(R Z2183 u122 122),(R (R u62 (R Z3194 u61 61) 62) u64 64)⟩,⟨⟨(R (R Z540 u67 67) u76 76),Z5817,(R (R Z540 u67 67) u76 76),(R (R Z540 u67 67) u76 76)⟩,⟨(R u1 Z1672 1),(R Z7743 u28 28),(R u1 Z1672 1),(R u1 Z1672 1)⟩,Z2396,Z3635⟩,⟨⟨(R (R Z809 u76 76) u96 96),(R (R Z6843 u28 28) u68 68),(R (R Z809 u76 76) u96 96),(R (R Z809 u76 76) u96 96)⟩,Z1830,Z2589,(R (R Z4743 u12 12) u76 76)⟩,⟨⟨Z1103,(R Z7343 u28 28),Z1103,Z1103⟩,Z1975,(R u117 Z2758 117),Z4969⟩⟩,⟨⟨⟨(R Z298 u69 69),Z5544,(R Z298 u69 69),(R Z298 u69 69)⟩,⟨Z1390,Z7602,Z1390,Z1390⟩,Z2279,Z3353⟩,⟨⟨(R Z646 u69 69),(R Z6750 u68 68),(R Z646 u69 69),(R Z646 u69 69)⟩,⟨Z1734,(R Z7759 u28 28),Z1734,Z1734⟩,Z2459,Z3713⟩,⟨⟨(R u90 Z895 90),(R Z6865 u68 68),(R u90 Z895 90),(R u90 Z895 90)⟩,Z1856,Z2632,(R (R (R (R Z4810 u12 12) u56 56) u76 76) u120 120)⟩,⟨⟨(R u7 Z1137 7),Z7423,(R u7 Z1137 7),(R u7 Z1137 7)⟩,(R u71 Z2013 71),(R u126 Z2816 126),Z5014⟩⟩,⟨⟨⟨(R u7 Z340 7),Z5691,(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R (R Z1497 u94 94) u125 125),(R Z7691 u28 28),(R (R Z1497 u94 94) u125 125),(R (R Z1497 u94 94) u125 125)⟩,Z2325,Z3443⟩,⟨⟨(R u74 Z689 74),(R Z6793 u68 68),(R u74 Z689 74),(R u74 Z689 74)⟩,⟨Z1756,Z7780,Z1756,Z1756⟩,Z2490,Z3823⟩,⟨⟨(R (R Z968 u67 67) u84 84),Z6983,(R (R Z968 u67 67) u84 84),(R (R Z968 u67 67) u84 84)⟩,(R u117 Z1905 117),Z2658,(R (R Z4862 u12 12) u76 76)⟩,⟨⟨(R u71 Z1175 71),Z7470,(R u71 Z1175 71),(R u71 Z1175 71)⟩,Z2067,(R u121 Z2961 121),Z5225⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u67 67) u69 69),(R (R Z5304 u56 56) u120 120),(R (R (R u65 Z34 65) u67 67) u69 69),(R (R (R u65 Z34 65) u67 67) u69 69)⟩,⟨(R u121 Z1277 121),Z7520,(R u121 Z1277 121),(R u121 Z1277 121)⟩,Z2157,Z3114⟩,⟨⟨(R u65 Z428 65),(R (R Z5744 u56 56) u120 120),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R (R Z1602 u96 96) u127 127),Z7730,(R (R Z1602 u96 96) u127 127),(R (R Z1602 u96 96) u127 127)⟩,(R u62 Z2367 62),Z3577⟩,⟨⟨(R u71 Z746 71),(R (R Z6829 u28 28) u68 68),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1818,Z7834,Z1818,Z1818⟩,(R u121 (R u117 Z2544 117) 121),Z3879⟩,⟨⟨(R u117 Z1058 117),(R Z7250 u28 28),(R u117 Z1058 117),(R u117 Z1058 117)⟩,Z1955,Z2695,Z4930⟩⟩,⟨⟨⟨(R Z269 u5 5),(R (R Z5491 u56 56) u120 120),(R Z269 u5 5),(R Z269 u5 5)⟩,⟨Z1374,Z7581,Z1374,Z1374⟩,(R u43 Z2200 43),(R u126 (R (R (R Z3210 u94 94) u122 122) u125 125) 126)⟩,⟨⟨(R (R Z545 u67 67) u107 107),(R (R Z5844 u56 56) u120 120),(R (R Z545 u67 67) u107 107),(R (R Z545 u67 67) u107 107)⟩,⟨(R u65 Z1695 65),(R Z7747 u28 28),(R u65 Z1695 65),(R u65 Z1695 65)⟩,(R u63 (R u43 Z2407 43) 63),Z3661⟩,⟨⟨(R u65 Z840 65),(R (R Z6847 u28 28) u68 68),(R u65 Z840 65),(R u65 Z840 65)⟩,Z1834,Z2599,(R (R (R (R Z4748 u12 12) u56 56) u76 76) u120 120)⟩,⟨⟨Z1109,(R Z7358 u28 28),Z1109,Z1109⟩,(R u7 Z1984 7),(R (R u117 Z2767 117) u125 125),(R (R Z4976 u56 56) u120 120)⟩⟩,⟨⟨⟨(R u71 Z321 71),Z5559,(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R u90 Z1424 90),Z7616,(R u90 Z1424 90),(R u90 Z1424 90)⟩,(R (R Z2290 u76 76) u107 107),Z3373⟩,⟨⟨(R Z651 u69 69),(R Z6764 u68 68),(R Z651 u69 69),(R Z651 u69 69)⟩,⟨Z1740,(R Z7764 u28 28),Z1740,Z1740⟩,Z2472,Z3756⟩,⟨⟨(R u90 Z908 90),(R Z6876 u68 68),(R u90 Z908 90),(R u90 Z908 90)⟩,(R Z1866 u68 68),Z2642,(R (R Z4839 u12 12) u76 76)⟩,⟨⟨(R u7 Z1146 7),(R Z7444 u28 28),(R u7 Z1146 7),(R u7 Z1146 7)⟩,(R u71 Z2021 71),(R u63 Z2843 63),(R (R Z5033 u56 56) u120 120)⟩⟩,⟨⟨⟨(R u7 Z344 7),(R (R Z5699 u56 56) u120 120),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R u62 Z1510 62),(R Z7695 u28 28),(R u62 Z1510 62),(R u62 Z1510 62)⟩,Z2336,Z3469⟩,⟨⟨Z705,(R Z6797 u68 68),Z705,Z705⟩,⟨Z1760,Z7792,Z1760,Z1760⟩,Z2497,Z3854⟩,⟨⟨(R u20 Z974 20),(R Z6993 u28 28),(R u20 Z974 20),(R u20 Z974 20)⟩,(R Z1919 u69 69),Z2662,(R (R Z4876 u12 12) u76 76)⟩,⟨⟨(R u32 (R u20 Z1193 20) 32),Z7486,(R u32 (R u20 Z1193 20) 32),(R u32 (R u20 Z1193 20) 32)⟩,Z2078,(R u62 (R u57 Z2966 57) 62),(R (R Z5232 u56 56) u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z41 1),Z5421,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u90 (R u74 Z1317 74) 90),(R Z7529 u28 28),(R u90 (R u74 Z1317 74) 90),(R u90 (R u74 Z1317 74) 90)⟩,Z2163,(R Z3118 u122 122)⟩,⟨⟨(R u74 Z473 74),(R (R Z5765 u56 56) u120 120),(R u74 Z473 74),(R u74 Z473 74)⟩,⟨(R u32 Z1614 32),(R Z7735 u28 28),(R u32 Z1614 32),(R u32 Z1614 32)⟩,(R u126 Z2382 126),Z3613⟩,⟨⟨Z758,(R Z6834 u68 68),Z758,Z758⟩,Z1822,(R u121 (R u117 Z2551 117) 121),Z3883⟩,⟨⟨Z1076,Z7258,Z1076,Z1076⟩,Z1963,(R (R Z2714 u84 84) u120 120),Z4952⟩⟩,⟨⟨⟨Z290,Z5524,Z290,Z290⟩,⟨Z1378,(R Z7589 u28 28),Z1378,Z1378⟩,(R u43 Z2243 43),(R (R u63 (R (R Z3234 u59 59) u61 61) 63) u64 64)⟩,⟨⟨(R Z621 u5 5),(R (R Z5866 u56 56) u120 120),(R Z621 u5 5),(R Z621 u5 5)⟩,⟨(R u65 Z1703 65),(R Z7751 u28 28),(R u65 Z1703 65),(R u65 Z1703 65)⟩,Z2431,Z3689⟩,⟨⟨(R u65 Z849 65),(R Z6852 u68 68),(R u65 Z849 65),(R u65 Z849 65)⟩,Z1838,(R Z2608 u122 122),(R (R Z4777 u12 12) u76 76)⟩,⟨⟨Z1121,Z7400,Z1121,Z1121⟩,(R u7 Z1992 7),Z2772,(R (R Z4999 u56 56) u120 120)⟩⟩,⟨⟨⟨(R u71 Z332 71),Z5661,(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R Z1469 u61 61),Z7630,(R Z1469 u61 61),(R Z1469 u61 61)⟩,Z2295,Z3382⟩,⟨⟨Z656,(R Z6782 u68 68),Z656,Z656⟩,⟨Z1746,(R Z7768 u28 28),Z1746,Z1746⟩,(R Z2480 u64 64),Z3763⟩,⟨⟨Z917,(R Z6883 u68 68),Z917,Z917⟩,(R Z1870 u68 68),Z2646,(R (R (R (R Z4846 u12 12) u56 56) u76 76) u120 120)⟩,⟨⟨(R u71 Z1161 71),(R Z7450 u28 28),(R u71 Z1161 71),(R u71 Z1161 71)⟩,Z2041,(R (R Z2876 u120 120) u127 127),(R (R Z5048 u56 56) u120 120)⟩⟩,⟨⟨⟨(R u71 Z368 71),Z5711,(R u71 Z368 71),(R u71 Z368 71)⟩,⟨Z1553,Z7702,Z1553,Z1553⟩,(R Z2345 u125 125),Z3475⟩,⟨⟨(R u7 Z714 7),(R Z6803 u68 68),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨Z1764,Z7801,Z1764,Z1764⟩,Z2501,Z3861⟩,⟨⟨(R u20 Z982 20),(R Z6997 u28 28),(R u20 Z982 20),(R u20 Z982 20)⟩,Z1928,Z2666,(R (R (R (R Z4886 u12 12) u56 56) u76 76) u120 120)⟩,⟨⟨(R (R Z1231 u84 84) u120 120),Z7494,(R (R Z1231 u84 84) u120 120),(R (R Z1231 u84 84) u120 120)⟩,(R Z2082 u120 120),(R u121 Z3048 121),Z5256⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R (R Z5265 u56 56) u120 120),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u57 Z1248 57),Z7503,(R u57 Z1248 57),(R u57 Z1248 57)⟩,(R u121 Z2115 121),(R (R (R Z3093 u28 28) u59 59) u64 64)⟩,⟨⟨(R u1 Z398 1),Z5726,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u63 (R u32 Z1562 32) 63),Z7710,(R u63 (R u32 Z1562 32) 63),(R u63 (R u32 Z1562 32) 63)⟩,(R u62 Z2354 62),Z3519⟩,⟨⟨(R u7 Z725 7),(R Z6810 u68 68),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1794,Z7823,Z1794,Z1794⟩,Z2506,Z3868⟩,⟨⟨Z1023,Z7202,Z1023,Z1023⟩,Z1939,(R u20 Z2675 20),(R (R (R (R Z4901 u12 12) u56 56) u76 76) u120 120)⟩⟩,⟨⟨⟨(R u74 (R u65 Z69 65) 74),Z5429,(R u74 (R u65 Z69 65) 74),(R u74 (R u65 Z69 65) 74)⟩,⟨Z1358,Z7558,Z1358,Z1358⟩,(R u74 Z2175 74),(R u62 Z3191 62)⟩,⟨⟨(R u90 (R u74 Z486 74) 90),Z5777,(R u90 (R u74 Z486 74) 90),(R u90 (R u74 Z486 74) 90)⟩,⟨Z1659,(R Z7740 u28 28),Z1659,Z1659⟩,(R u126 Z2391 126),Z3620⟩,⟨⟨(R (R Z805 u76 76) u96 96),(R (R Z6840 u28 28) u68 68),(R (R Z805 u76 76) u96 96),(R (R Z805 u76 76) u96 96)⟩,Z1827,Z2582,(R (R Z4739 u12 12) u76 76)⟩,⟨⟨Z1090,Z7294,Z1090,Z1090⟩,Z1972,(R u117 Z2748 117),(R (R Z4963 u56 56) u120 120)⟩⟩,⟨⟨⟨(R Z295 u69 69),Z5536,(R Z295 u69 69),(R Z295 u69 69)⟩,⟨Z1387,(R Z7594 u28 28),Z1387,Z1387⟩,(R u43 Z2250 43),Z3341⟩,⟨⟨Z635,(R Z6719 u68 68),Z635,Z635⟩,⟨Z1724,(R Z7756 u28 28),Z1724,Z1724⟩,(R (R Z2452 u107 107) u127 127),Z3707⟩,⟨⟨Z859,(R Z6859 u68 68),Z859,Z859⟩,Z1850,Z2619,(R (R Z4801 u12 12) u76 76)⟩,⟨⟨(R Z1128 u94 94),(R Z7413 u28 28),(R Z1128 u94 94),(R Z1128 u94 94)⟩,(R u71 Z2007 71),(R u126 (R u117 Z2806 117) 126),Z5007⟩⟩,⟨⟨⟨(R u7 Z337 7),Z5680,(R u7 Z337 7),(R u7 Z337 7)⟩,⟨Z1490,(R Z7688 u28 28),Z1490,Z1490⟩,(R Z2320 u61 61),Z3390⟩,⟨⟨Z682,(R Z6789 u68 68),Z682,Z682⟩,⟨Z1753,Z7777,Z1753,Z1753⟩,Z2487,Z3783⟩,⟨⟨(R (R Z964 u67 67) u84 84),(R Z6961 u28 28),(R (R Z964 u67 67) u84 84),(R (R Z964 u67 67) u84 84)⟩,(R u117 Z1900 117),Z2655,(R (R (R (R Z4856 u12 12) u56 56) u76 76) u120 120)⟩,⟨⟨(R u71 Z1171 71),Z7464,(R u71 Z1171 71),(R u71 Z1171 71)⟩,Z2057,(R u121 Z2955 121),Z5214⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z5292,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u121 (R u90 Z1271 90) 121),Z7513,(R u121 (R u90 Z1271 90) 121),(R u121 (R u90 Z1271 90) 121)⟩,(R u121 Z2128 121),Z3105⟩,⟨⟨(R u74 (R u65 Z422 65) 74),(R (R Z5735 u56 56) u120 120),(R u74 (R u65 Z422 65) 74),(R u74 (R u65 Z422 65) 74)⟩,⟨Z1591,Z7723,Z1591,Z1591⟩,(R u62 Z2362 62),Z3572⟩,⟨⟨(R u71 Z740 71),(R Z6815 u68 68),(R u71 Z740 71),(R u71 Z740 71)⟩,⟨(R (R Z1815 u67 67) u107 107),Z7828,(R (R Z1815 u67 67) u107 107),(R (R Z1815 u67 67) u107 107)⟩,(R u121 (R u117 Z2538 117) 121),Z3876⟩,⟨⟨(R u117 Z1053 117),(R Z7238 u28 28),(R u117 Z1053 117),(R u117 Z1053 117)⟩,Z1952,(R u20 Z2682 20),Z4926⟩⟩,⟨⟨⟨Z247,(R (R Z5461 u56 56) u120 120),Z247,Z247⟩,⟨Z1369,Z7566,Z1369,Z1369⟩,(R u43 Z2194 43),(R u126 Z3201 126)⟩,⟨⟨(R (R (R Z541 u67 67) u76 76) u107 107),(R (R Z5820 u56 56) u120 120),(R (R (R Z541 u67 67) u76 76) u107 107),(R (R (R Z541 u67 67) u76 76) u107 107)⟩,⟨(R u65 Z1689 65),(R Z7744 u28 28),(R u65 Z1689 65),(R u65 Z1689 65)⟩,Z2401,Z3641⟩,⟨⟨(R (R Z810 u76 76) u96 96),(R (R Z6844 u28 28) u68 68),(R (R Z810 u76 76) u96 96),(R (R Z810 u76 76) u96 96)⟩,Z1831,Z2590,(R (R Z4744 u12 12) u76 76)⟩,⟨⟨Z1105,Z7344,Z1105,Z1105⟩,Z1976,(R u117 Z2761 117),Z4971⟩⟩,⟨⟨⟨(R u7 Z315 7),Z5545,(R u7 Z315 7),(R u7 Z315 7)⟩,⟨Z1391,Z7603,Z1391,Z1391⟩,Z2280,Z3355⟩,⟨⟨(R Z647 u69 69),(R Z6751 u68 68),(R Z647 u69 69),(R Z647 u69 69)⟩,⟨Z1735,(R Z7761 u28 28),Z1735,Z1735⟩,Z2461,Z3733⟩,⟨⟨Z897,(R Z6867 u68 68),Z897,Z897⟩,Z1858,(R Z2637 u59 59),(R (R Z4814 u12 12) u76 76)⟩,⟨⟨(R u7 Z1139 7),Z7436,(R u7 Z1139 7),(R u7 Z1139 7)⟩,(R u71 Z2016 71),(R u126 Z2818 126),Z5015⟩⟩,⟨⟨⟨(R u7 Z341 7),Z5693,(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R (R Z1498 u94 94) u125 125),(R Z7692 u28 28),(R (R Z1498 u94 94) u125 125),(R (R Z1498 u94 94) u125 125)⟩,Z2330,Z3445⟩,⟨⟨(R u74 Z691 74),(R Z6794 u68 68),(R u74 Z691 74),(R u74 Z691 74)⟩,⟨Z1757,Z7787,Z1757,Z1757⟩,Z2491,Z3824⟩,⟨⟨(R Z969 u67 67),Z6988,(R Z969 u67 67),(R Z969 u67 67)⟩,(R u117 Z1909 117),Z2659,(R (R Z4863 u12 12) u76 76)⟩,⟨⟨Z1182,Z7471,Z1182,Z1182⟩,Z2071,(R u121 Z2962 121),Z5227⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),(R (R Z5310 u56 56) u120 120),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u121 Z1279 121),Z7521,(R u121 Z1279 121),(R u121 Z1279 121)⟩,(R Z2159 u10 10),Z3115⟩,⟨⟨(R u65 Z430 65),(R (R Z5750 u56 56) u120 120),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R (R Z1603 u96 96) u127 127),Z7732,(R (R Z1603 u96 96) u127 127),(R (R Z1603 u96 96) u127 127)⟩,(R u62 Z2368 62),Z3579⟩,⟨⟨(R u71 Z748 71),(R Z6830 u68 68),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1819,Z7843,Z1819,Z1819⟩,(R u121 Z2547 121),Z3880⟩,⟨⟨(R u117 Z1064 117),(R Z7253 u28 28),(R u117 Z1064 117),(R u117 Z1064 117)⟩,Z1957,Z2700,Z4931⟩⟩,⟨⟨⟨(R Z270 u5 5),(R (R Z5496 u56 56) u120 120),(R Z270 u5 5),(R Z270 u5 5)⟩,⟨Z1375,Z7584,Z1375,Z1375⟩,(R u43 Z2204 43),(R u63 Z3231 63)⟩,⟨⟨Z599,(R (R Z5850 u56 56) u120 120),Z599,Z599⟩,⟨(R u65 Z1698 65),(R Z7748 u28 28),(R u65 Z1698 65),(R u65 Z1698 65)⟩,(R u63 Z2411 63),Z3663⟩,⟨⟨(R u65 Z843 65),(R Z6848 u68 68),(R u65 Z843 65),(R u65 Z843 65)⟩,Z1835,Z2602,(R (R Z4772 u12 12) u76 76)⟩,⟨⟨Z1114,(R Z7360 u28 28),Z1114,Z1114⟩,(R u7 Z1986 7),(R (R u117 Z2769 117) u125 125),Z4992⟩⟩,⟨⟨⟨(R u71 Z322 71),(R (R Z5563 u56 56) u120 120),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R (R (R Z1445 u76 76) u84 84) u96 96),Z7623,(R (R (R Z1445 u76 76) u84 84) u96 96),(R (R (R Z1445 u76 76) u84 84) u96 96)⟩,(R (R Z2291 u76 76) u107 107),Z3375⟩,⟨⟨Z652,(R (R Z6769 u28 28) u68 68),Z652,Z652⟩,⟨Z1741,(R Z7765 u28 28),Z1741,Z1741⟩,(R Z2475 u64 64),Z3759⟩,⟨⟨Z909,(R Z6878 u68 68),Z909,Z909⟩,(R Z1867 u68 68),Z2643,(R (R Z4841 u12 12) u76 76)⟩,⟨⟨(R u7 Z1148 7),(R Z7445 u28 28),(R u7 Z1148 7),(R u7 Z1148 7)⟩,(R u71 Z2022 71),(R (R Z2848 u53 53) u56 56),Z5036⟩⟩,⟨⟨⟨(R u71 Z362 71),(R (R Z5705 u56 56) u120 120),(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R u62 (R u32 Z1515 32) 62),(R Z7696 u28 28),(R u62 (R u32 Z1515 32) 62),(R u62 (R u32 Z1515 32) 62)⟩,Z2339,Z3470⟩,⟨⟨(R u7 Z707 7),(R Z6799 u68 68),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1761,Z7794,Z1761,Z1761⟩,Z2498,Z3858⟩,⟨⟨(R u20 Z976 20),(R Z6994 u28 28),(R u20 Z976 20),(R u20 Z976 20)⟩,Z1924,Z2663,(R (R (R (R Z4880 u12 12) u56 56) u76 76) u120 120)⟩,⟨⟨(R u32 (R u20 Z1199 20) 32),Z7490,(R u32 (R u20 Z1199 20) 32),(R u32 (R u20 Z1199 20) 32)⟩,(R Z2079 u120 120),(R u62 (R u57 Z2970 57) 62),Z5248⟩⟩⟩,⟨⟨⟨⟨(R u1 Z42 1),Z5423,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u90 (R u74 Z1322 74) 90),(R Z7530 u28 28),(R u90 (R u74 Z1322 74) 90),(R u90 (R u74 Z1322 74) 90)⟩,Z2164,(R Z3119 u122 122)⟩,⟨⟨(R u90 (R u74 Z476 74) 90),Z5768,(R u90 (R u74 Z476 74) 90),(R u90 (R u74 Z476 74) 90)⟩,⟨(R (R u32 (R Z1628 u28 28) 32) u64 64),(R Z7736 u28 28),(R (R u32 (R Z1628 u28 28) 32) u64 64),(R (R u32 (R Z1628 u28 28) 32) u64 64)⟩,(R u126 Z2384 126),Z3614⟩,⟨⟨(R u32 Z774 32),(R Z6835 u68 68),(R u32 Z774 32),(R u32 Z774 32)⟩,Z1823,Z2560,Z3885⟩,⟨⟨Z1077,Z7261,Z1077,Z1077⟩,Z1965,(R (R Z2715 u84 84) u120 120),Z4955⟩⟩,⟨⟨⟨Z291,(R (R Z5529 u56 56) u120 120),Z291,Z291⟩,⟨Z1379,(R Z7590 u28 28),Z1379,Z1379⟩,(R u43 Z2244 43),(R u126 Z3302 126)⟩,⟨⟨(R Z623 u5 5),Z6337,(R Z623 u5 5),(R Z623 u5 5)⟩,⟨(R u65 Z1704 65),(R Z7752 u28 28),(R u65 Z1704 65),(R u65 Z1704 65)⟩,(R (R Z2448 u107 107) u127 127),Z3690⟩,⟨⟨(R u65 Z851 65),(R Z6853 u68 68),(R u65 Z851 65),(R u65 Z851 65)⟩,Z1845,(R Z2610 u122 122),(R (R Z4778 u12 12) u76 76)⟩,⟨⟨(R Z1123 u94 94),Z7405,(R Z1123 u94 94),(R Z1123 u94 94)⟩,(R u7 Z1993 7),(R u62 Z2789 62),Z5000⟩⟩,⟨⟨⟨(R u71 (R (R Z333 u67 67) u69 69) 71),Z5665,(R u71 (R (R Z333 u67 67) u69 69) 71),(R u71 (R (R Z333 u67 67) u69 69) 71)⟩,⟨(R Z1470 u61 61),(R Z7633 u28 28),(R Z1470 u61 61),(R Z1470 u61 61)⟩,Z2310,Z3384⟩,⟨⟨Z660,(R (R Z6783 u28 28) u68 68),Z660,Z660⟩,⟨Z1749,Z7769,Z1749,Z1749⟩,Z2481,Z3776⟩,⟨⟨(R u20 Z926 20),Z6935,(R u20 Z926 20),(R u20 Z926 20)⟩,Z1871,Z2647,(R (R Z4847 u12 12) u76 76)⟩,⟨⟨(R u71 Z1163 71),(R Z7451 u28 28),(R u71 Z1163 71),(R u71 Z1163 71)⟩,Z2052,(R u57 Z2945 57),(R (R Z5054 u56 56) u120 120)⟩⟩,⟨⟨⟨(R u71 Z369 71),Z5712,(R u71 Z369 71),(R u71 Z369 71)⟩,⟨(R u32 Z1554 32),Z7703,(R u32 Z1554 32),(R u32 Z1554 32)⟩,(R Z2346 u125 125),Z3510⟩,⟨⟨(R u7 Z716 7),(R Z6804 u68 68),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1765,Z7808,Z1765,Z1765⟩,Z2502,Z3862⟩,⟨⟨(R u20 Z983 20),(R Z6999 u28 28),(R u20 Z983 20),(R u20 Z983 20)⟩,Z1931,Z2668,(R (R Z4887 u12 12) u76 76)⟩,⟨⟨(R (R Z1232 u96 96) u120 120),Z7496,(R (R Z1232 u96 96) u120 120),(R (R Z1232 u96 96) u120 120)⟩,Z2083,(R u121 Z3059 121),Z5258⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z5271,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u121 (R u90 Z1265 90) 121),Z7508,(R u121 (R u90 Z1265 90) 121),(R u121 (R u90 Z1265 90) 121)⟩,(R u121 Z2117 121),(R (R (R Z3094 u28 28) u59 59) u64 64)⟩,⟨⟨(R u74 (R u65 Z415 65) 74),Z5727,(R u74 (R u65 Z415 65) 74),(R u74 (R u65 Z415 65) 74)⟩,⟨Z1564,Z7713,Z1564,Z1564⟩,(R u62 Z2356 62),Z3521⟩,⟨⟨(R u71 Z733 71),(R Z6811 u68 68),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨Z1797,Z7825,Z1797,Z1797⟩,Z2507,Z3873⟩,⟨⟨(R (R Z1046 u5 5) u53 53),Z7204,(R (R Z1046 u5 5) u53 53),(R (R Z1046 u5 5) u53 53)⟩,Z1940,(R u20 Z2676 20),Z4922⟩⟩,⟨⟨⟨(R u74 (R u65 Z70 65) 74),(R (R Z5451 u56 56) u120 120),(R u74 (R u65 Z70 65) 74),(R u74 (R u65 Z70 65) 74)⟩,⟨(R (R Z1363 u28 28) u59 59),Z7559,(R (R Z1363 u28 28) u59 59),(R (R Z1363 u28 28) u59 59)⟩,(R u74 Z2177 74),(R u62 Z3192 62)⟩,⟨⟨(R (R u74 Z488 74) u76 76),(R (R Z5780 u56 56) u120 120),(R (R u74 Z488 74) u76 76),(R (R u74 Z488 74) u76 76)⟩,⟨(R u1 Z1663 1),(R Z7741 u28 28),(R u1 Z1663 1),(R u1 Z1663 1)⟩,(R u126 Z2393 126),Z3632⟩,⟨⟨(R Z806 u76 76),(R (R Z6841 u28 28) u68 68),(R Z806 u76 76),(R Z806 u76 76)⟩,Z1828,Z2584,(R (R Z4740 u12 12) u76 76)⟩,⟨⟨Z1098,Z7300,Z1098,Z1098⟩,Z1973,(R u117 Z2749 117),Z4967⟩⟩,⟨⟨⟨(R Z296 u69 69),(R (R Z5539 u56 56) u120 120),(R Z296 u69 69),(R Z296 u69 69)⟩,⟨Z1388,(R Z7595 u28 28),Z1388,Z1388⟩,Z2254,Z3351⟩,⟨⟨Z641,(R Z6720 u68 68),Z641,Z641⟩,⟨Z1726,(R Z7757 u28 28),Z1726,Z1726⟩,(R (R Z2453 u107 107) u127 127),Z3708⟩,⟨⟨Z864,(R Z6861 u68 68),Z864,Z864⟩,Z1852,Z2620,(R (R Z4802 u12 12) u76 76)⟩,⟨⟨Z1129,Z7418,Z1129,Z1129⟩,(R u71 Z2010 71),(R u126 (R u117 Z2807 117) 126),(R (R Z5009 u56 56) u120 120)⟩⟩,⟨⟨⟨(R u7 Z338 7),(R (R Z5684 u56 56) u120 120),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R (R Z1495 u94 94) u125 125),(R Z7689 u28 28),(R (R Z1495 u94 94) u125 125),(R (R Z1495 u94 94) u125 125)⟩,(R Z2321 u61 61),Z3422⟩,⟨⟨(R u74 Z683 74),(R Z6790 u68 68),(R u74 Z683 74),(R u74 Z683 74)⟩,⟨Z1754,Z7778,Z1754,Z1754⟩,Z2488,Z3787⟩,⟨⟨(R (R Z966 u67 67) u84 84),Z6978,(R (R Z966 u67 67) u84 84),(R (R Z966 u67 67) u84 84)⟩,Z1902,Z2656,(R (R Z4857 u12 12) u76 76)⟩,⟨⟨(R u71 Z1172 71),Z7468,(R u71 Z1172 71),(R u71 Z1172 71)⟩,Z2058,(R u121 Z2956 121),(R (R Z5219 u56 56) u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R (R Z5295 u56 56) u120 120),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u121 Z1274 121),Z7515,(R u121 Z1274 121),(R u121 Z1274 121)⟩,(R Z2131 u107 107),Z3106⟩,⟨⟨(R u65 Z424 65),(R (R Z5740 u56 56) u120 120),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R Z1600 u96 96),Z7725,(R Z1600 u96 96),(R Z1600 u96 96)⟩,(R u62 Z2364 62),Z3574⟩,⟨⟨(R u71 Z742 71),(R Z6816 u68 68),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R (R Z1816 u67 67) u107 107),Z7830,(R (R Z1816 u67 67) u107 107),(R (R Z1816 u67 67) u107 107)⟩,(R u121 Z2541 121),Z3877⟩,⟨⟨Z1054,(R Z7248 u28 28),Z1054,Z1054⟩,Z1953,(R u20 Z2686 20),Z4927⟩⟩,⟨⟨⟨Z267,(R (R Z5470 u56 56) u120 120),Z267,Z267⟩,⟨Z1372,(R Z7568 u28 28),Z1372,Z1372⟩,(R u43 Z2196 43),(R u126 Z3202 126)⟩,⟨⟨(R (R (R Z543 u67 67) u76 76) u107 107),Z5821,(R (R (R Z543 u67 67) u76 76) u107 107),(R (R (R Z543 u67 67) u76 76) u107 107)⟩,⟨(R u65 Z1692 65),(R Z7745 u28 28),(R u65 Z1692 65),(R u65 Z1692 65)⟩,(R u43 Z2402 43),Z3642⟩,⟨⟨(R u1 Z817 1),(R (R Z6845 u28 28) u68 68),(R u1 Z817 1),(R u1 Z817 1)⟩,Z1832,Z2596,(R (R Z4745 u12 12) u76 76)⟩,⟨⟨Z1106,(R Z7353 u28 28),Z1106,Z1106⟩,Z1977,(R u117 Z2764 117),Z4972⟩⟩,⟨⟨⟨(R u7 (R (R Z317 u3 3) u5 5) 7),Z5546,(R u7 (R (R Z317 u3 3) u5 5) 7),(R u7 (R (R Z317 u3 3) u5 5) 7)⟩,⟨Z1392,Z7607,Z1392,Z1392⟩,Z2282,Z3359⟩,⟨⟨(R Z649 u69 69),(R Z6753 u68 68),(R Z649 u69 69),(R Z649 u69 69)⟩,⟨Z1738,(R Z7762 u28 28),Z1738,Z1738⟩,Z2463,Z3735⟩,⟨⟨(R u90 Z899 90),(R Z6868 u68 68),(R u90 Z899 90),(R u90 Z899 90)⟩,Z1861,(R Z2638 u59 59),(R (R Z4815 u12 12) u76 76)⟩,⟨⟨(R u7 Z1141 7),Z7438,(R u7 Z1141 7),(R u7 Z1141 7)⟩,(R u71 Z2018 71),Z2825,Z5016⟩⟩,⟨⟨⟨(R u7 Z342 7),(R (R Z5695 u56 56) u120 120),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R u62 (R u32 Z1504 32) 62),(R Z7693 u28 28),(R u62 (R u32 Z1504 32) 62),(R u62 (R u32 Z1504 32) 62)⟩,Z2332,Z3446⟩,⟨⟨(R u74 Z696 74),(R Z6795 u68 68),(R u74 Z696 74),(R u74 Z696 74)⟩,⟨Z1758,Z7788,Z1758,Z1758⟩,Z2493,Z3830⟩,⟨⟨(R u20 Z971 20),Z6990,(R u20 Z971 20),(R u20 Z971 20)⟩,(R u117 Z1911 117),Z2660,(R (R (R (R Z4865 u12 12) u56 56) u76 76) u120 120)⟩,⟨⟨(R u20 Z1183 20),Z7472,(R u20 Z1183 20),(R u20 Z1183 20)⟩,Z2074,(R u121 Z2963 121),Z5228⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z5419,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u121 Z1280 121),(R Z7522 u28 28),(R u121 Z1280 121),(R u121 Z1280 121)⟩,(R Z2161 u10 10),Z3116⟩,⟨⟨(R u65 Z431 65),Z5761,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R (R Z1604 u96 96) u127 127),(R Z7733 u28 28),(R (R Z1604 u96 96) u127 127),(R (R Z1604 u96 96) u127 127)⟩,(R u126 Z2377 126),Z3589⟩,⟨⟨(R u71 Z749 71),(R Z6831 u68 68),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1820,Z7844,Z1820,Z1820⟩,(R u121 Z2548 121),Z3881⟩,⟨⟨(R u117 Z1067 117),(R Z7255 u28 28),(R u117 Z1067 117),(R u117 Z1067 117)⟩,Z1961,Z2706,Z4932⟩⟩,⟨⟨⟨Z287,(R (R Z5500 u56 56) u120 120),Z287,Z287⟩,⟨Z1376,Z7586,Z1376,Z1376⟩,(R u43 Z2207 43),(R (R u63 (R (R Z3232 u59 59) u61 61) 63) u64 64)⟩,⟨⟨Z609,(R (R Z5854 u56 56) u120 120),Z609,Z609⟩,⟨(R u65 Z1700 65),(R Z7749 u28 28),(R u65 Z1700 65),(R u65 Z1700 65)⟩,(R u63 (R u43 Z2413 43) 63),Z3665⟩,⟨⟨(R u65 Z845 65),(R Z6849 u68 68),(R u65 Z845 65),(R u65 Z845 65)⟩,Z1836,Z2605,(R (R Z4773 u12 12) u76 76)⟩,⟨⟨Z1115,Z7366,Z1115,Z1115⟩,(R u7 Z1987 7),(R (R u117 Z2770 117) u125 125),Z4995⟩⟩,⟨⟨⟨(R u71 Z330 71),(R (R Z5569 u56 56) u120 120),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨Z1447,Z7625,Z1447,Z1447⟩,(R (R Z2292 u76 76) u107 107),Z3376⟩,⟨⟨Z654,(R Z6779 u68 68),Z654,Z654⟩,⟨Z1743,(R Z7766 u28 28),Z1743,Z1743⟩,(R Z2477 u64 64),Z3760⟩,⟨⟨(R u90 Z910 90),(R Z6879 u68 68),(R u90 Z910 90),(R u90 Z910 90)⟩,(R Z1868 u68 68),Z2644,(R (R Z4842 u12 12) u76 76)⟩,⟨⟨(R u7 Z1149 7),(R Z7446 u28 28),(R u7 Z1149 7),(R u7 Z1149 7)⟩,(R u71 Z2023 71),(R u117 Z2863 117),(R (R Z5039 u56 56) u120 120)⟩⟩,⟨⟨⟨(R u71 Z363 71),Z5709,(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R u62 (R u32 Z1516 32) 62),Z7699,(R u62 (R u32 Z1516 32) 62),(R u62 (R u32 Z1516 32) 62)⟩,(R Z2342 u125 125),Z3471⟩,⟨⟨(R u7 Z710 7),(R Z6801 u68 68),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1762,Z7798,Z1762,Z1762⟩,Z2499,Z3859⟩,⟨⟨(R u20 Z977 20),(R Z6995 u28 28),(R u20 Z977 20),(R u20 Z977 20)⟩,Z1925,Z2664,(R (R Z4883 u12 12) u76 76)⟩,⟨⟨(R (R Z1229 u84 84) u96 96),(R Z7491 u28 28),(R (R Z1229 u84 84) u96 96),(R (R Z1229 u84 84) u96 96)⟩,(R Z2080 u120 120),(R u62 (R u57 Z2971 57) 62),Z5251⟩⟩⟩,⟨⟨⟨⟨(R u74 (R u65 Z66 65) 74),Z5424,(R u74 (R u65 Z66 65) 74),(R u74 (R u65 Z66 65) 74)⟩,⟨(R u90 (R u74 Z1328 74) 90),Z7535,(R u90 (R u74 Z1328 74) 90),(R u90 (R u74 Z1328 74) 90)⟩,(R u74 Z2166 74),(R Z3120 u122 122)⟩,⟨⟨(R u90 (R u74 Z483 74) 90),(R (R Z5771 u56 56) u120 120),(R u90 (R u74 Z483 74) 90),(R u90 (R u74 Z483 74) 90)⟩,⟨(R (R u32 (R Z1629 u28 28) 32) u64 64),(R Z7737 u28 28),(R (R u32 (R Z1629 u28 28) 32) u64 64),(R (R u32 (R Z1629 u28 28) 32) u64 64)⟩,(R u126 Z2386 126),Z3615⟩,⟨⟨(R Z780 u12 12),(R Z6837 u68 68),(R Z780 u12 12),(R Z780 u12 12)⟩,Z1824,Z2576,Z3886⟩,⟨⟨Z1079,Z7262,Z1079,Z1079⟩,Z1966,(R Z2716 u84 84),Z4958⟩⟩,⟨⟨⟨Z292,Z5530,Z292,Z292⟩,⟨Z1384,(R Z7591 u28 28),Z1384,Z1384⟩,(R u43 Z2245 43),(R (R (R Z3315 u96 96) u120 120) u127 127)⟩,⟨⟨Z628,(R Z6409 u28 28),Z628,Z628⟩,⟨Z1706,(R Z7753 u28 28),Z1706,Z1706⟩,(R Z2449 u107 107),Z3691⟩,⟨⟨(R u65 Z853 65),(R Z6854 u68 68),(R u65 Z853 65),(R u65 Z853 65)⟩,Z1846,(R Z2611 u122 122),(R (R Z4779 u12 12) u76 76)⟩,⟨⟨(R Z1124 u94 94),Z7408,(R Z1124 u94 94),(R Z1124 u94 94)⟩,(R u7 Z1995 7),(R u62 Z2790 62),Z5002⟩⟩,⟨⟨⟨Z334,Z5666,Z334,Z334⟩,⟨Z1484,Z7639,Z1484,Z1484⟩,(R Z2316 u61 61),Z3385⟩,⟨⟨Z667,(R Z6786 u68 68),Z667,Z667⟩,⟨Z1750,Z7772,Z1750,Z1750⟩,Z2482,Z3778⟩,⟨⟨Z954,Z6950,Z954,Z954⟩,(R Z1893 u5 5),Z2649,(R (R Z4849 u12 12) u76 76)⟩,⟨⟨(R u71 Z1165 71),Z7456,(R u71 Z1165 71),(R u71 Z1165 71)⟩,(R Z2053 u56 56),(R u57 Z2946 57),Z5210⟩⟩,⟨⟨⟨(R u71 Z370 71),(R (R Z5714 u56 56) u120 120),(R u71 Z370 71),(R u71 Z370 71)⟩,⟨(R u32 Z1555 32),Z7705,(R u32 Z1555 32),(R u32 Z1555 32)⟩,(R Z2347 u125 125),Z3512⟩,⟨⟨(R u7 Z719 7),(R Z6805 u68 68),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R u43 Z1773 43),Z7810,(R u43 Z1773 43),(R u43 Z1773 43)⟩,Z2503,Z3863⟩,⟨⟨(R u20 Z986 20),Z7005,(R u20 Z986 20),(R u20 Z986 20)⟩,Z1935,Z2669,(R (R (R (R Z4891 u12 12) u56 56) u76 76) u120 120)⟩,⟨⟨(R (R (R Z1233 u84 84) u96 96) u120 120),Z7497,(R (R (R Z1233 u84 84) u96 96) u120 120),(R (R (R Z1233 u84 84) u96 96) u120 120)⟩,(R u57 (R u43 Z2086 43) 57),(R (R Z3069 u107 107) u127 127),Z5260⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z22 65),(R (R Z5274 u56 56) u120 120),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u121 (R u90 Z1268 90) 121),Z7510,(R u121 (R u90 Z1268 90) 121),(R u121 (R u90 Z1268 90) 121)⟩,(R u121 Z2119 121),Z3103⟩,⟨⟨(R u74 (R u65 Z418 65) 74),(R (R Z5729 u56 56) u120 120),(R u74 (R u65 Z418 65) 74),(R u74 (R u65 Z418 65) 74)⟩,⟨(R u63 Z1566 63),Z7714,(R u63 Z1566 63),(R u63 Z1566 63)⟩,(R u62 Z2358 62),Z3528⟩,⟨⟨(R u71 Z736 71),(R Z6813 u68 68),(R u71 Z736 71),(R u71 Z736 71)⟩,⟨(R (R Z1813 u67 67) u107 107),Z7826,(R (R Z1813 u67 67) u107 107),(R (R Z1813 u67 67) u107 107)⟩,(R u57 Z2509 57),Z3874⟩,⟨⟨(R (R Z1047 u5 5) u53 53),Z7216,(R (R Z1047 u5 5) u53 53),(R (R Z1047 u5 5) u53 53)⟩,Z1942,Z2680,Z4923⟩⟩,⟨⟨⟨(R u65 Z71 65),Z5456,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R (R Z1366 u28 28) u59 59),Z7562,(R (R Z1366 u28 28) u59 59),(R (R Z1366 u28 28) u59 59)⟩,(R u74 Z2180 74),(R u62 Z3193 62)⟩,⟨⟨(R (R Z514 u3 3) u12 12),(R (R Z5786 u56 56) u120 120),(R (R Z514 u3 3) u12 12),(R (R Z514 u3 3) u12 12)⟩,⟨(R u1 Z1666 1),(R Z7742 u28 28),(R u1 Z1666 1),(R u1 Z1666 1)⟩,(R u126 Z2394 126),Z3633⟩,⟨⟨(R (R Z807 u76 76) u96 96),(R (R Z6842 u28 28) u68 68),(R (R Z807 u76 76) u96 96),(R (R Z807 u76 76) u96 96)⟩,Z1829,Z2586,(R (R Z4741 u12 12) u76 76)⟩,⟨⟨Z1102,(R Z7322 u28 28),Z1102,Z1102⟩,Z1974,(R u117 Z2755 117),Z4968⟩⟩,⟨⟨⟨(R Z297 u69 69),Z5543,(R Z297 u69 69),(R Z297 u69 69)⟩,⟨Z1389,(R Z7596 u28 28),Z1389,Z1389⟩,Z2256,Z3352⟩,⟨⟨Z644,(R (R Z6721 u28 28) u68 68),Z644,Z644⟩,⟨Z1729,(R Z7758 u28 28),Z1729,Z1729⟩,Z2454,Z3710⟩,⟨⟨(R u20 Z877 20),(R Z6864 u68 68),(R u20 Z877 20),(R u20 Z877 20)⟩,Z1855,Z2623,(R (R Z4806 u12 12) u76 76)⟩,⟨⟨(R u7 Z1132 7),Z7421,(R u7 Z1132 7),(R u7 Z1132 7)⟩,(R u71 Z2012 71),(R u126 Z2815 126),Z5013⟩⟩,⟨⟨⟨(R u7 Z339 7),(R (R Z5690 u56 56) u120 120),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R (R Z1496 u94 94) u125 125),(R Z7690 u28 28),(R (R Z1496 u94 94) u125 125),(R (R Z1496 u94 94) u125 125)⟩,Z2323,Z3441⟩,⟨⟨(R u74 Z685 74),(R Z6791 u68 68),(R u74 Z685 74),(R u74 Z685 74)⟩,⟨Z1755,Z7779,Z1755,Z1755⟩,Z2489,Z3789⟩,⟨⟨(R (R Z967 u67 67) u84 84),Z6980,(R (R Z967 u67 67) u84 84),(R (R Z967 u67 67) u84 84)⟩,(R u117 Z1903 117),Z2657,(R (R Z4861 u12 12) u76 76)⟩,⟨⟨(R u71 Z1174 71),Z7469,(R u71 Z1174 71),(R u71 Z1174 71)⟩,Z2061,(R u121 Z2957 121),Z5224⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),(R (R Z5300 u56 56) u120 120),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u121 Z1276 121),Z7518,(R u121 Z1276 121),(R u121 Z1276 121)⟩,Z2136,Z3107⟩,⟨⟨(R u65 Z427 65),Z5741,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R (R Z1601 u96 96) u127 127),Z7728,(R (R Z1601 u96 96) u127 127),(R (R Z1601 u96 96) u127 127)⟩,(R u62 Z2365 62),Z3575⟩,⟨⟨(R u71 Z745 71),(R Z6818 u68 68),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R (R Z1817 u67 67) u107 107),Z7832,(R (R Z1817 u67 67) u107 107),(R (R Z1817 u67 67) u107 107)⟩,(R u121 Z2542 121),Z3878⟩,⟨⟨(R u117 Z1056 117),(R Z7249 u28 28),(R u117 Z1056 117),(R u117 Z1056 117)⟩,Z1954,Z2694,Z4929⟩⟩,⟨⟨⟨(R Z268 u5 5),(R (R Z5485 u56 56) u120 120),(R Z268 u5 5),(R Z268 u5 5)⟩,⟨Z1373,(R Z7578 u28 28),Z1373,Z1373⟩,(R u43 Z2198 43),(R u126 Z3207 126)⟩,⟨⟨(R (R (R Z544 u67 67) u76 76) u107 107),(R (R Z5840 u56 56) u120 120),(R (R (R Z544 u67 67) u76 76) u107 107),(R (R (R Z544 u67 67) u76 76) u107 107)⟩,⟨(R u65 Z1694 65),(R Z7746 u28 28),(R u65 Z1694 65),(R u65 Z1694 65)⟩,(R u63 Z2404 63),Z3645⟩,⟨⟨(R u1 Z823 1),(R (R Z6846 u28 28) u68 68),(R u1 Z823 1),(R u1 Z823 1)⟩,Z1833,Z2598,(R (R Z4746 u12 12) u76 76)⟩,⟨⟨Z1108,(R Z7354 u28 28),Z1108,Z1108⟩,(R u7 Z1981 7),(R (R u117 Z2766 117) u125 125),Z4973⟩⟩,⟨⟨⟨(R u71 Z320 71),(R (R Z5548 u56 56) u120 120),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨Z1393,Z7608,Z1393,Z1393⟩,Z2285,Z3372⟩,⟨⟨(R Z650 u69 69),(R (R Z6754 u28 28) u68 68),(R Z650 u69 69),(R Z650 u69 69)⟩,⟨Z1739,(R Z7763 u28 28),Z1739,Z1739⟩,Z2469,Z3737⟩,⟨⟨(R u90 Z907 90),(R Z6874 u68 68),(R u90 Z907 90),(R u90 Z907 90)⟩,Z1865,Z2640,(R (R (R (R Z4823 u12 12) u56 56) u76 76) u120 120)⟩,⟨⟨(R u7 Z1143 7),Z7442,(R u7 Z1143 7),(R u7 Z1143 7)⟩,(R u71 Z2019 71),(R u63 Z2842 63),(R (R Z5018 u56 56) u120 120)⟩⟩,⟨⟨⟨(R u7 Z343 7),Z5696,(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R u62 Z1509 62),(R Z7694 u28 28),(R u62 Z1509 62),(R u62 Z1509 62)⟩,Z2334,Z3452⟩,⟨⟨(R Z702 u94 94),(R (R Z6796 u28 28) u68 68),(R Z702 u94 94),(R Z702 u94 94)⟩,⟨Z1759,Z7791,Z1759,Z1759⟩,Z2495,Z3835⟩,⟨⟨(R u20 Z973 20),(R Z6992 u28 28),(R u20 Z973 20),(R u20 Z973 20)⟩,(R u117 Z1914 117),Z2661,(R (R Z4866 u12 12) u76 76)⟩,⟨⟨(R u32 (R u20 Z1187 20) 32),Z7481,(R u32 (R u20 Z1187 20) 32),(R u32 (R u20 Z1187 20) 32)⟩,(R Z2077 u120 120),(R (R (R u121 Z2964 121) u122 122) u125 125),Z5229⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z5420,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u90 Z1316 90),(R Z7524 u28 28),(R u90 Z1316 90),(R u90 Z1316 90)⟩,(R Z2162 u10 10),Z3117⟩,⟨⟨(R u90 (R u74 Z472 74) 90),Z5762,(R u90 (R u74 Z472 74) 90),(R u90 (R u74 Z472 74) 90)⟩,⟨(R u32 Z1609 32),(R Z7734 u28 28),(R u32 Z1609 32),(R u32 Z1609 32)⟩,(R u126 Z2380 126),Z3591⟩,⟨⟨(R u71 Z751 71),(R Z6832 u68 68),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1821,Z7849,Z1821,Z1821⟩,(R u121 (R u117 Z2550 117) 121),Z3882⟩,⟨⟨(R Z1070 u69 69),(R Z7256 u28 28),(R Z1070 u69 69),(R Z1070 u69 69)⟩,Z1962,(R Z2713 u120 120),(R (R Z4934 u56 56) u120 120)⟩⟩,⟨⟨⟨Z288,Z5522,Z288,Z288⟩,⟨Z1377,(R Z7588 u28 28),Z1377,Z1377⟩,Z2242,(R (R u63 (R (R Z3233 u59 59) u61 61) 63) u64 64)⟩,⟨⟨(R Z620 u5 5),(R (R Z5860 u56 56) u120 120),(R Z620 u5 5),(R Z620 u5 5)⟩,⟨(R u65 Z1701 65),(R Z7750 u28 28),(R u65 Z1701 65),(R u65 Z1701 65)⟩,Z2429,Z3670⟩,⟨⟨(R u65 Z847 65),(R Z6851 u68 68),(R u65 Z847 65),(R u65 Z847 65)⟩,Z1837,(R Z2607 u122 122),(R (R Z4774 u12 12) u76 76)⟩,⟨⟨Z1118,Z7398,Z1118,Z1118⟩,(R u7 Z1990 7),(R (R u117 Z2771 117) u125 125),Z4997⟩⟩,⟨⟨⟨(R u71 Z331 71),(R (R Z5574 u56 56) u120 120),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨Z1461,Z7628,Z1461,Z1461⟩,(R (R Z2293 u76 76) u107 107),Z3380⟩,⟨⟨Z655,(R Z6780 u68 68),Z655,Z655⟩,⟨Z1744,(R Z7767 u28 28),Z1744,Z1744⟩,(R Z2478 u64 64),Z3762⟩,⟨⟨(R Z913 u84 84),(R Z6881 u68 68),(R Z913 u84 84),(R Z913 u84 84)⟩,(R Z1869 u68 68),Z2645,(R (R Z4843 u12 12) u76 76)⟩,⟨⟨(R u71 Z1158 71),(R Z7449 u28 28),(R u71 Z1158 71),(R u71 Z1158 71)⟩,Z2030,(R u117 Z2864 117),(R (R Z5044 u56 56) u120 120)⟩⟩,⟨⟨⟨(R u71 Z364 71),Z5710,(R u71 Z364 71),(R u71 Z364 71)⟩,⟨(R u62 Z1520 62),Z7701,(R u62 Z1520 62),(R u62 Z1520 62)⟩,(R Z2344 u125 125),Z3472⟩,⟨⟨(R u7 Z713 7),(R Z6802 u68 68),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨Z1763,Z7799,Z1763,Z1763⟩,Z2500,Z3860⟩,⟨⟨(R u20 Z980 20),(R Z6996 u28 28),(R u20 Z980 20),(R u20 Z980 20)⟩,Z1927,Z2665,(R (R Z4884 u12 12) u76 76)⟩,⟨⟨(R (R (R Z1230 u84 84) u96 96) u120 120),Z7492,(R (R (R Z1230 u84 84) u96 96) u120 120),(R (R (R Z1230 u84 84) u96 96) u120 120)⟩,(R Z2081 u120 120),(R u121 Z3046 121),(R (R Z5255 u56 56) u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z67 65),Z5426,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R (R (R u90 Z1336 90) u94 94) u122 122),Z7536,(R (R (R u90 Z1336 90) u94 94) u122 122),(R (R (R u90 Z1336 90) u94 94) u122 122)⟩,(R u74 Z2169 74),(R Z3121 u122 122)⟩,⟨⟨(R u74 Z484 74),Z5772,(R u74 Z484 74),(R u74 Z484 74)⟩,⟨(R (R u32 (R Z1631 u28 28) 32) u64 64),(R Z7738 u28 28),(R (R u32 (R Z1631 u28 28) 32) u64 64),(R (R u32 (R Z1631 u28 28) 32) u64 64)⟩,(R u126 Z2388 126),Z3616⟩,⟨⟨Z788,(R Z6838 u68 68),Z788,Z788⟩,Z1825,Z2579,(R (R Z4734 u12 12) u76 76)⟩,⟨⟨Z1082,Z7263,Z1082,Z1082⟩,Z1969,(R (R Z2717 u84 84) u120 120),Z4959⟩⟩,⟨⟨⟨Z293,Z5532,Z293,Z293⟩,⟨Z1385,(R Z7592 u28 28),Z1385,Z1385⟩,(R u43 Z2247 43),Z3337⟩,⟨⟨Z631,(R Z6493 u28 28),Z631,Z631⟩,⟨Z1712,(R Z7754 u28 28),Z1712,Z1712⟩,(R (R Z2450 u107 107) u127 127),Z3694⟩,⟨⟨(R u65 Z854 65),(R Z6856 u68 68),(R u65 Z854 65),(R u65 Z854 65)⟩,Z1847,(R Z2612 u122 122),(R (R (R (R Z4781 u12 12) u56 56) u76 76) u120 120)⟩,⟨⟨(R Z1126 u94 94),Z7409,(R Z1126 u94 94),(R Z1126 u94 94)⟩,(R u7 Z1996 7),(R u62 Z2792 62),Z5005⟩⟩,⟨⟨⟨(R u7 Z335 7),(R (R Z5669 u56 56) u120 120),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨Z1485,Z7641,Z1485,Z1485⟩,(R Z2318 u61 61),Z3386⟩,⟨⟨(R Z675 u10 10),(R Z6787 u68 68),(R Z675 u10 10),(R Z675 u10 10)⟩,⟨Z1751,Z7773,Z1751,Z1751⟩,Z2485,Z3780⟩,⟨⟨Z958,Z6955,Z958,Z958⟩,(R (R Z1894 u5 5) u53 53),Z2651,(R (R Z4851 u12 12) u76 76)⟩,⟨⟨(R u71 Z1167 71),Z7457,(R u71 Z1167 71),(R u71 Z1167 71)⟩,(R Z2055 u56 56),(R u57 Z2947 57),Z5211⟩⟩,⟨⟨⟨(R Z386 u68 68),Z5715,(R Z386 u68 68),(R Z386 u68 68)⟩,⟨(R u63 (R u32 Z1557 32) 63),Z7707,(R u63 (R u32 Z1557 32) 63),(R u63 (R u32 Z1557 32) 63)⟩,Z2348,Z3515⟩,⟨⟨(R u7 Z720 7),(R Z6807 u68 68),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R Z1788 u3 3),Z7813,(R Z1788 u3 3),(R Z1788 u3 3)⟩,Z2504,Z3864⟩,⟨⟨(R u20 Z989 20),Z7175,(R u20 Z989 20),(R u20 Z989 20)⟩,Z1936,(R u20 Z2670 20),(R (R Z4892 u12 12) u76 76)⟩,⟨⟨(R (R (R Z1234 u84 84) u96 96) u120 120),Z7498,(R (R (R Z1234 u84 84) u96 96) u120 120),(R (R (R Z1234 u84 84) u96 96) u120 120)⟩,(R u57 Z2089 57),Z3071,Z5261⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p23766 ok23766)
