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
private def s34265 : Store4 := (node (node (node (node (node (node (lf 548869) (lf 3473755) (lf 8191327250706466537534) (lf 548869)) (node (lf 1400875) (lf 8412634117704157593628) (lf 1400875) (lf 1400875)) (node (lf 13758980291) (lf 9150611993433217990732) (lf 13758980291) (lf 13758980291)) (node (lf 1062977070778040484) (lf 828753600967917590) (lf 1062977070778040484) (lf 1062977070778040484))) (node (node (lf 7526974222789667537028) (lf 1026906486276390940) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 97318457409680) (lf 9150503889449974857772) (lf 97318457409680) (lf 97318457409680)) (node (lf 123709085573321) (lf 1044912086343319560) (lf 123709085573321) (lf 123709085573321)) (node (lf 130857723052202) (lf 6494001599448057430048) (lf 130857723052202) (lf 130857723052202))) (node (node (lf 819742003734659206) (lf 119852807749643) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 4362575917) (lf 119858981978166) (lf 4362575917) (lf 4362575917)) (node (lf 8120967257) (lf 891809487940616200) (lf 8120967257) (lf 8120967257)) (node (lf 136905775325369) (lf 7969849213937586257956) (lf 136905775325369) (lf 136905775325369))) (node (node (lf 8191210140627843104918) (lf 15301640203) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 7822338331541218279556) (lf 1026937269984591936) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 123160269373598) (lf 8191075021639542636556) (lf 123160269373598) (lf 123160269373598)) (node (lf 3522857) (lf 1044936280431722544) (lf 3522857) (lf 3522857)))) (node (node (node (lf 1597579) (lf 3539301) (lf 7969903275824812474438) (lf 1597579)) (node (lf 26941055082509) (lf 8412697168098940895260) (lf 26941055082509) (lf 26941055082509)) (node (lf 121510062301387) (lf 125358553464916) (lf 121510062301387) (lf 121510062301387)) (node (lf 135805726957799) (lf 891813891356016662) (lf 135805726957799) (lf 135805726957799))) (node (node (lf 1433759) (lf 94567328825388) (lf 1433759) (lf 1433759)) (node (lf 1515699) (lf 119858310889516) (lf 1515699) (lf 1515699)) (node (lf 14698586323) (lf 747682203089190920) (lf 14698586323) (lf 14698586323)) (node (lf 1648378493358686254) (lf 891813892027105312) (lf 1648378493358686254) (lf 1648378493358686254))) (node (node (lf 120407194837147) (lf 1026930675263766600) (lf 120407194837147) (lf 120407194837147)) (node (lf 105015575691422) (lf 1026922976333267002) (lf 105015575691422) (lf 105015575691422)) (node (lf 12765570287955625000986) (lf 882809985133166600) (lf 12765570287955625000986) (lf 12765570287955625000986)) (node (lf 1941725) (lf 8191120071929467584550) (lf 1941725) (lf 1941725))) (node (node (lf 1335331) (lf 8264916049926136627228) (lf 1335331) (lf 1335331)) (node (lf 8486430125394151096454) (lf 15301640256) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 123710025179345) (lf 7453250294686092181516) (lf 123710025179345) (lf 123710025179345)) (node (lf 3506491) (lf 8560262124484747264048) (lf 3506491) (lf 3506491)))) (node (node (node (lf 13221798021) (lf 3449251) (lf 13221798021) (lf 13221798021)) (node (lf 1062946280693907596) (lf 7527091331768779194412) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 8707854109071898132620) (lf 123159932829786) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 9076870067985174806694) (lf 8191246163922941165590) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 11879456909) (lf 981884783385329718) (lf 11879456909) (lf 11879456909)) (node (lf 101717107859607) (lf 8264979114614571089974) (lf 101717107859607) (lf 101717107859607)) (node (lf 14564368595) (lf 936836688792256520) (lf 14564368595) (lf 14564368595)) (node (lf 1859795) (lf 7969885240535582031904) (lf 1859795) (lf 1859795))) (node (node (lf 10478164998020239958042) (lf 13690830859) (lf 10478164998020239958042) (lf 10478164998020239958042)) (node (lf 15235326147) (lf 8412670162993851039802) (lf 15235326147) (lf 15235326147)) (node (lf 6510321755) (lf 1044943972181000200) (lf 6510321755) (lf 6510321755)) (node (lf 3383707) (lf 1071957877524906022) (lf 3383707) (lf 3383707))) (node (node (lf 11611185315) (lf 7379535384781250838556) (lf 11611185315) (lf 11611185315)) (node (lf 57729796874309) (lf 13422477384) (lf 57729796874309) (lf 57729796874309)) (node (lf 9445746397716005126304) (lf 7305766414088694906892) (lf 9445746397716005126304) (lf 9445746397716005126304)) (node (lf 3227975) (lf 1071964475802632260) (lf 3227975) (lf 3227975)))) (node (node (node (lf 1155211) (lf 3441023) (lf 1155211) (lf 1155211)) (node (lf 12819243183) (lf 954857684640202796) (lf 12819243183) (lf 12819243183)) (node (lf 16040730831) (lf 972865488294707232) (lf 16040730831) (lf 16040730831)) (node (lf 1117020816129425608) (lf 7453232287984164061210) (lf 1117020816129425608) (lf 1117020816129425608))) (node (node (lf 12013756563) (lf 102263641784378) (lf 12013756563) (lf 12013756563)) (node (lf 34638576115739) (lf 109963377180726) (lf 34638576115739) (lf 34638576115739)) (node (lf 1777753) (lf 792724797103849480) (lf 1777753) (lf 1777753)) (node (lf 7986798647) (lf 8560036937906308562980) (lf 7986798647) (lf 7986798647))) (node (node (lf 2080595991) (lf 1106006) (lf 2080595991) (lf 2080595991)) (node (lf 117111478853827) (lf 109956934729792) (lf 117111478853827) (lf 117111478853827)) (node (lf 15101304989) (lf 7453160222693544607756) (lf 15101304989) (lf 15101304989)) (node (lf 3424537) (lf 8560289140584953397286) (lf 3424537) (lf 3424537))) (node (node (lf 1035927981061849222) (lf 1026906483658850332) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 119311039013061) (lf 9150539935839179931724) (lf 119311039013061) (lf 119311039013061)) (node (lf 1876069) (lf 7453178242589612261398) (lf 1876069) (lf 1876069)) (node (lf 3293521) (lf 1044953873154637912) (lf 3293521) (lf 3293521))))) (node (node (node (node (lf 548899) (lf 3342687) (lf 8781650082664010203198) (lf 548899)) (node (lf 11745468587) (lf 954848888681562140) (lf 11745468587) (lf 11745468587)) (node (lf 14698504387) (lf 1008922871206690900) (lf 14698504387) (lf 14698504387)) (node (lf 1892455) (lf 8191102048734865047574) (lf 1892455) (lf 1892455))) (node (node (lf 81605370723245044590002182) (lf 837764092583575563) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 3959873587) (lf 8486457131592242069548) (lf 3959873587) (lf 3959873587)) (node (lf 123709085524113) (lf 747680004065902600) (lf 123709085524113) (lf 123709085524113)) (node (lf 7315693645) (lf 8560036935707285307424) (lf 7315693645) (lf 7315693645))) (node (node (lf 819742003734659206) (lf 125353654517824) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 35738356244535) (lf 123157516910646) (lf 35738356244535) (lf 35738356244535)) (node (lf 136904298930389) (lf 999895880608120840) (lf 136904298930389) (lf 136904298930389)) (node (lf 136904835801273) (lf 7674737337554715590692) (lf 136904835801273) (lf 136904835801273))) (node (node (lf 6509830173) (lf 15436177510) (lf 6509830173) (lf 6509830173)) (node (lf 8412670172896167501956) (lf 123151745466432) (lf 8412670172896167501956) (lf 8412670172896167501956)) (node (lf 1843297) (lf 7453223273088327909388) (lf 1843297) (lf 1843297)) (node (lf 3326251) (lf 7969849220534656024624) (lf 3326251) (lf 3326251)))) (node (node (node (lf 7158066364012550996100) (lf 3457383) (lf 8781587036667273412678) (lf 7158066364012550996100)) (node (lf 90673421238057828838834188) (lf 8412724189696705167388) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 130305886871749) (lf 1026940568519524438) (lf 130305886871749) (lf 130305886871749)) (node (lf 128108608413863) (lf 1071957876451164182) (lf 128108608413863) (lf 128108608413863))) (node (node (lf 1187857) (lf 1026915279751708683) (lf 1187857) (lf 1187857)) (node (lf 1499191) (lf 9150593961442522431532) (lf 1499191) (lf 1499191)) (node (lf 14698569875) (lf 891797393312530440) (lf 14698569875) (lf 14698569875)) (node (lf 958547) (lf 1071957877122252832) (lf 958547) (lf 958547))) (node (node (lf 120409073901723) (lf 13422362635) (lf 120409073901723) (lf 120409073901723)) (node (lf 1441187619047702576) (lf 8043681238323460374586) (lf 1441187619047702576) (lf 1441187619047702576)) (node (lf 122610379350171) (lf 999903577189629960) (lf 122610379350171) (lf 122610379350171)) (node (lf 210014640652350) (lf 7674638259462424887334) (lf 210014640652350) (lf 210014640652350))) (node (node (lf 11208532131) (lf 9150359765465805717532) (lf 11208532131) (lf 11208532131)) (node (lf 1646665) (lf 7822338331533634011208) (lf 1646665) (lf 1646665)) (node (lf 123710025113761) (lf 8781415867995595816972) (lf 123710025113761) (lf 123710025113761)) (node (lf 3375425) (lf 891817192172601406) (lf 3375425) (lf 3375425)))) (node (node (node (lf 319495) (lf 3187075) (lf 319495) (lf 319495)) (node (lf 3288719403) (lf 100067101294636) (lf 3288719403) (lf 3288719403)) (node (lf 5436465227) (lf 9150612001129799385178) (lf 5436465227) (lf 5436465227)) (node (lf 7047274597) (lf 8191327228716233981974) (lf 7047274597) (lf 7047274597))) (node (node (lf 14027202705) (lf 1008906378532012043) (lf 14027202705) (lf 14027202705)) (node (lf 105015642742935) (lf 9150422830154240180278) (lf 105015642742935) (lf 105015642742935)) (node (lf 14832836821) (lf 747687700647411720) (lf 14832836821) (lf 14832836821)) (node (lf 991349) (lf 8191291205416773091360) (lf 991349) (lf 991349))) (node (node (lf 121506840682651) (lf 1008922873824018516) (lf 121506840682651) (lf 121506840682651)) (node (lf 14161633475) (lf 1026922976333447226) (lf 14161633475) (lf 14161633475)) (node (lf 6510321749) (lf 999913472794427400) (lf 6510321749) (lf 6510321749)) (node (lf 3260685) (lf 8560145025396877279270) (lf 3260685) (lf 3260685))) (node (node (lf 15369347237) (lf 8043618171436002656284) (lf 15369347237) (lf 15369347237)) (node (lf 57729259970569) (lf 123158724870216) (lf 57729259970569) (lf 57729259970569)) (node (lf 6913040483) (lf 7453376395475658784780) (lf 6913040483) (lf 6913040483)) (node (lf 3162443) (lf 999907981276201030) (lf 3162443) (lf 3162443)))) (node (node (node (lf 1155085) (lf 774704907143184412) (lf 1155085) (lf 1155085)) (node (lf 16040452267) (lf 1026915279751872556) (lf 16040452267) (lf 16040452267)) (node (lf 14966972615) (lf 104465953628222) (lf 14966972615) (lf 14966972615)) (node (lf 136355080093896) (lf 855785094605422618) (lf 136355080093896) (lf 136355080093896))) (node (node (lf 1745043) (lf 1026922976333217803) (lf 1745043) (lf 1745043)) (node (lf 11584834534455803985946) (lf 8412634131997808754742) (lf 11584834534455803985946) (lf 11584834534455803985946)) (node (lf 5973401685) (lf 891803990382395400) (lf 5973401685) (lf 5973401685)) (node (lf 16577781943) (lf 828759099465662500) (lf 16577781943) (lf 16577781943))) (node (node (lf 6375596055) (lf 1008926172627337306) (lf 6375596055) (lf 6375596055)) (node (lf 125908377182403) (lf 1117002666804314176) (lf 125908377182403) (lf 125908377182403)) (node (lf 8265136760400524181660) (lf 6125012663782550487052) (lf 8265136760400524181660) (lf 8265136760400524181660)) (node (lf 3326235) (lf 8560081977201117233194) (lf 3326235) (lf 3326235))) (node (node (lf 2617548809) (lf 7527172387765978988572) (lf 2617548809) (lf 2617548809)) (node (lf 8560262142083443769540) (lf 13690912844) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 107598678076773038304280612) (lf 6493974572352735019030) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (node (lf 3424597) (lf 1071984267011932264) (lf 3424597) (lf 3424597))))) (node (node (node (node (lf 1204357) (lf 3490145) (lf 8191246189211708604484) (lf 1204357)) (node (lf 11745452195) (lf 116558702215196) (lf 11745452195) (lf 11745452195)) (node (lf 44535388921869) (lf 1117009263874195540) (lf 44535388921869) (lf 44535388921869)) (node (lf 61029808365607) (lf 828759098526138390) (lf 61029808365607) (lf 61029808365607))) (node (node (lf 1433745) (lf 900814488306286603) (lf 1433745) (lf 1433745)) (node (lf 1466531) (lf 1008900880974135340) (lf 1466531) (lf 1466531)) (node (lf 1008921229322190992) (lf 882787994900283400) (lf 1008921229322190992) (lf 1008921229322190992)) (node (lf 1941709) (lf 7010555469509138186272) (lf 1941709) (lf 1941709))) (node (node (lf 5972959241) (lf 524299) (lf 5972959241) (lf 5972959241)) (node (lf 4228341815) (lf 126456051843126) (lf 4228341815) (lf 4228341815)) (node (lf 123159866671304) (lf 107764488110088) (lf 123159866671304) (lf 123159866671304)) (node (lf 1121531562716496056) (lf 8191327236412815376420) (lf 1121531562716496056) (lf 1121531562716496056))) (node (node (lf 87046201075363972919820304) (lf 6715389547731715719196) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (node (lf 98530627489893313900199942) (lf 1008926169741606976) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 53332689952801) (lf 828753600296828940) (lf 53332689952801) (lf 53332689952801)) (node (lf 3359031) (lf 7674728336952530599984) (lf 3359031) (lf 3359031)))) (node (node (node (lf 2483134469) (lf 3342703) (lf 8781650087062056714310) (lf 2483134469)) (node (lf 130304007577771) (lf 8486529180390187106332) (lf 130304007577771) (lf 130304007577771)) (node (lf 130306155323589) (lf 15033172054) (lf 130306155323589) (lf 130306155323589)) (node (lf 135805726941351) (lf 7969849206241004863510) (lf 135805726941351) (lf 135805726941351))) (node (node (lf 5435957261) (lf 837769595309211702) (lf 5435957261) (lf 5435957261)) (node (lf 11437512784544503578646) (lf 126455380754476) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 51133264076869) (lf 738678302235164680) (lf 51133264076869) (lf 51133264076869)) (node (lf 974899) (lf 8560145022098342395936) (lf 974899) (lf 974899))) (node (node (lf 8043618172539944263818) (lf 954875276826345483) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 1597507) (lf 8043699252721969889338) (lf 1597507) (lf 1597507)) (node (lf 122610245001371) (lf 909834881834975240) (lf 122610245001371) (lf 122610245001371)) (node (lf 17249009888) (lf 855785095410728998) (lf 17249009888) (lf 17249009888))) (node (node (lf 11476983971) (lf 7822239228152575868956) (lf 11476983971) (lf 11476983971)) (node (lf 40136939708425) (lf 9150503904843137646664) (lf 40136939708425) (lf 40136939708425)) (node (lf 123709890896033) (lf 8560081960708442816524) (lf 123709890896033) (lf 123709890896033)) (node (lf 3506497) (lf 999903583229689918) (lf 3506497) (lf 3506497)))) (node (node (node (lf 1630343) (lf 3416479) (lf 1630343) (lf 1630343)) (node (lf 3154468903) (lf 7822257251347178405932) (lf 3154468903) (lf 3154468903)) (node (lf 5302214727) (lf 9150612004428334268512) (lf 5302214727) (lf 5302214727)) (node (lf 66527500738633) (lf 7305631313796454940698) (lf 66527500738633) (lf 66527500738633))) (node (node (lf 5570224147) (lf 12214919222) (lf 5570224147) (lf 5570224147)) (node (lf 9076653869361651925158) (lf 100061330014262) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 52232775721031) (lf 855774093314916360) (lf 52232775721031) (lf 52232775721031)) (node (lf 991351) (lf 8560289137286418513952) (lf 991351) (lf 991351))) (node (node (lf 14832378013) (lf 1035944471588290644) (lf 14832378013) (lf 14832378013)) (node (lf 46734412161093) (lf 8412697184591615311930) (lf 46734412161093) (lf 46734412161093)) (node (lf 6241820701) (lf 1044953867785797640) (lf 6241820701) (lf 6241820701)) (node (lf 3244303) (lf 7969876236634862157862) (lf 3244303) (lf 3244303))) (node (node (lf 1368103) (lf 102265050841116) (lf 1368103) (lf 1368103)) (node (lf 57730333745161) (lf 9150611991234194735176) (lf 57730333745161) (lf 57730333745161)) (node (lf 1876195) (lf 7969903243938975268876) (lf 1876195) (lf 1876195)) (node (lf 3391821) (lf 972888582535184458) (lf 3391821) (lf 3391821)))) (node (node (node (lf 81000834017446539126980612) (lf 85766202163211) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 1450033) (lf 9150485875051465343020) (lf 1450033) (lf 1450033)) (node (lf 1712209) (lf 765688905285599240) (lf 1712209) (lf 1712209)) (node (lf 16040960171) (lf 8191210137324945391642) (lf 16040960171) (lf 16040960171))) (node (node (lf 1745029) (lf 1116994971498381370) (lf 1745029) (lf 1745029)) (node (lf 104466155454634) (lf 8486457137089800208438) (lf 104466155454634) (lf 104466155454634)) (node (lf 8120901719) (lf 1044926379994693640) (lf 8120901719) (lf 8120901719)) (node (lf 1693419988264583272) (lf 7969786163542802956324) (lf 1693419988264583272) (lf 1693419988264583272))) (node (node (lf 12819112095) (lf 14630469643) (lf 12819112095) (lf 12819112095)) (node (lf 125908377215173) (lf 1008918473160097856) (lf 125908377215173) (lf 125908377215173)) (node (lf 6510338135) (lf 7453178237092054122508) (lf 6510338135) (lf 6510338135)) (node (lf 3490077) (lf 7969903260431649685546) (lf 3490077) (lf 3490077))) (node (node (lf 7046750217) (lf 8412616103305648078876) (lf 7046750217) (lf 7046750217)) (node (lf 1044953874766045382) (lf 8486484170782192386124) (lf 1044953874766045382) (lf 1044953874766045382)) (node (lf 128108474425541) (lf 8191075027137100775446) (lf 128108474425541) (lf 128108474425541)) (node (lf 3359063) (lf 8560172060188781084734) (lf 3359063) (lf 3359063))))) (node (node (node (node (lf 1204359) (lf 3391845) (lf 8560226106682844512324) (lf 1204359)) (node (lf 1417261) (lf 1035913683047989276) (lf 1417261) (lf 1417261)) (node (lf 51132458639373) (lf 119860995244116) (lf 51132458639373) (lf 51132458639373)) (node (lf 108203214782563847118569510) (lf 8191147084731138834454) (lf 108203214782563847118569510) (lf 108203214782563847118569510))) (node (node (lf 1695883) (lf 954857684640038923) (lf 1695883) (lf 1695883)) (node (lf 12282388627) (lf 1116987273641639980) (lf 12282388627) (lf 12282388627)) (node (lf 5839167571) (lf 999881586956746760) (lf 5839167571) (lf 5839167571)) (node (lf 15906480301) (lf 8191147090228696973344) (lf 15906480301) (lf 15906480301))) (node (node (lf 50031738724379) (lf 954873081225707592) (lf 50031738724379) (lf 50031738724379)) (node (lf 860289795624386718) (lf 954865381221597242) (lf 860289795624386718) (lf 860289795624386718)) (node (lf 1117015867454554312) (lf 118759604551688) (lf 1117015867454554312) (lf 1117015867454554312)) (node (lf 761917) (lf 828755801064947750) (lf 761917) (lf 761917))) (node (node (lf 1008894837821505680) (lf 7527046286976412385308) (lf 1008894837821505680) (lf 1008894837821505680)) (node (lf 113812943986883) (lf 1026943867054456896) (lf 113812943986883) (lf 113812943986883)) (node (lf 12986944728738600452128) (lf 6494019602851450667020) (lf 12986944728738600452128) (lf 12986944728738600452128)) (node (lf 3522871) (lf 8191246178216592326704) (lf 3522871) (lf 3522871)))) (node (node (node (lf 11074117765) (lf 3252619) (lf 8560289168072744091736) (lf 11074117765)) (node (lf 130304007577741) (lf 136349911810076) (lf 130304007577741) (lf 130304007577741)) (node (lf 130305886822541) (lf 15435874390) (lf 130305886822541) (lf 130305886822541)) (node (lf 9076870068535266394278) (lf 7674728322658879438870) (lf 9076870068535266394278) (lf 9076870068535266394278))) (node (node (lf 3288604689) (lf 900819990092513334) (lf 3288604689) (lf 3288604689)) (node (lf 101717107957911) (lf 7527109351664846848054) (lf 101717107957911) (lf 101717107957911)) (node (lf 12544308438262509879364) (lf 855771894291628040) (lf 12544308438262509879364) (lf 12544308438262509879364)) (node (lf 13651122103079349665842) (lf 8191237162221244547104) (lf 13651122103079349665842) (lf 13651122103079349665842))) (node (node (lf 18143888236557) (lf 1008918476045942860) (lf 18143888236557) (lf 18143888236557)) (node (lf 5570617411) (lf 9150503897146556252218) (lf 5570617411) (lf 5570617411)) (node (lf 999920078253801626) (lf 909835981346619400) (lf 999920078253801626) (lf 999920078253801626)) (node (lf 3350935) (lf 936849888703545382) (lf 3350935) (lf 3350935))) (node (node (lf 15235113123) (lf 8486322014807327686684) (lf 15235113123) (lf 15235113123)) (node (lf 57730333745223) (lf 116561655005256) (lf 57730333745223) (lf 57730333745223)) (node (lf 141302345375905) (lf 909828289194442764) (lf 141302345375905) (lf 141302345375905)) (node (lf 3227973) (lf 909834889216999492) (lf 3227973) (lf 3227973)))) (node (node (node (lf 106507) (lf 3539325) (lf 106507) (lf 106507)) (node (lf 7449468967) (lf 102266124582956) (lf 7449468967) (lf 7449468967)) (node (lf 7449862223) (lf 136354743648356) (lf 7449862223) (lf 7449862223)) (node (lf 136904835916005) (lf 6272640667264605274138) (lf 136904835916005) (lf 136904835916005))) (node (node (lf 1728659) (lf 102263910039610) (lf 1728659) (lf 1728659)) (node (lf 9076653868811560468630) (lf 1035927976698970166) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 65427317907527) (lf 972867685371379720) (lf 65427317907527) (lf 65427317907527)) (node (lf 974951) (lf 7305658340891777351716) (lf 974951) (lf 974951))) (node (node (lf 2214846491) (lf 123154362794070) (lf 2214846491) (lf 2214846491)) (node (lf 97926090784102505085681668) (lf 9150611983537613340730) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 14832853197) (lf 6124994649384040972300) (lf 14832853197) (lf 14832853197)) (node (lf 3211543) (lf 7969930279830390702118) (lf 3211543) (lf 3211543))) (node (node (lf 127005875298467) (lf 954848888547180572) (lf 127005875298467) (lf 127005875298467)) (node (lf 128106595147973) (lf 8265096220299510841420) (lf 128106595147973) (lf 128106595147973)) (node (lf 15504007363) (lf 8191327223218675843084) (lf 15504007363) (lf 15504007363)) (node (lf 3178833) (lf 999913478834339920) (lf 3178833) (lf 3178833)))) (node (node (node (lf 112710479093893) (lf 85770967367708) (lf 112710479093893) (lf 112710479093893)) (node (lf 4362477585) (lf 8265060173910305767468) (lf 4362477585) (lf 4362477585)) (node (lf 12396644407632502292496) (lf 891789696731021320) (lf 12396644407632502292496) (lf 12396644407632502292496)) (node (lf 16040681643) (lf 7453223284083444187168) (lf 16040681643) (lf 16040681643))) (node (node (lf 3691241495) (lf 116557292929088) (lf 3691241495) (lf 3691241495)) (node (lf 855786745484361882) (lf 1026920777310191670) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 66526426865737) (lf 936842186350477320) (lf 66526426865737) (lf 66526426865737)) (node (lf 141303956299993) (lf 855785095276511268) (lf 141303956299993) (lf 141303956299993))) (node (node (lf 14966579355) (lf 1035951068658057312) (lf 14966579355) (lf 14966579355)) (node (lf 117111747289221) (lf 1117004865827602496) (lf 117111747289221) (lf 117111747289221)) (node (lf 123710025195727) (lf 6493974566855176880140) (lf 123710025195727) (lf 123710025195727)) (node (lf 3227943) (lf 909828291610361904) (lf 3227943) (lf 3227943))) (node (node (lf 7046832137) (lf 7822338307344378200092) (lf 7046832137) (lf 7046832137)) (node (lf 12175202411205714526218) (lf 8486511192379956658252) (lf 12175202411205714526218) (lf 12175202411205714526218)) (node (lf 130307766132901) (lf 6493992586751244533782) (lf 130307766132901) (lf 130307766132901)) (node (lf 3178841) (lf 8560181067388035842110) (lf 3178841) (lf 3178841)))))) (node (node (node (node (node (lf 155659) (lf 3490139) (lf 8560262132181328658494) (lf 155659)) (node (lf 10994466657705893576714) (lf 8486421093999130017820) (lf 10994466657705893576714) (lf 10994466657705893576714)) (node (lf 14698520779) (lf 126457528238156) (lf 14698520779) (lf 14698520779)) (node (lf 1044961022799544484) (lf 7010510428015306260502) (lf 1044961022799544484) (lf 1044961022799544484))) (node (node (lf 7527046280383705464964) (lf 10469212171) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 11879694480) (lf 954857684774584364) (lf 11879694480) (lf 11879694480)) (node (lf 123709085556937) (lf 693636807732150280) (lf 123709085556937) (lf 123709085556937)) (node (lf 129757540335786) (lf 828753601639006240) (lf 129757540335786) (lf 129757540335786))) (node (node (lf 86871553228934) (lf 119856096297024) (lf 86871553228934) (lf 86871553228934)) (node (lf 4362575901) (lf 9150566945342316298294) (lf 4362575901) (lf 4362575901)) (node (lf 8120901705) (lf 909823886718533640) (lf 8120901705) (lf 8120901705)) (node (lf 141303956185305) (lf 8191210142822503530532) (lf 141303956185305) (lf 141303956185305))) (node (node (lf 1318945) (lf 15301959780) (lf 1318945) (lf 1318945)) (node (lf 8412634141899923931268) (lf 14227767360) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 1008928926708908190) (lf 8560009903114404757516) (lf 1008928926708908190) (lf 1008928926708908190)) (node (lf 3195179) (lf 1071957878195994672) (lf 3195179) (lf 3195179)))) (node (node (node (lf 1335443) (lf 3359079) (lf 7969930297422576746566) (lf 1335443)) (node (lf 90671650296583557193433100) (lf 8486484144393913319452) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 130306155323595) (lf 9150611997831264501844) (lf 130306155323595) (lf 130306155323595)) (node (lf 131407277777095) (lf 972878684648833046) (lf 131407277777095) (lf 131407277777095))) (node (node (lf 1695903) (lf 981879282806915083) (lf 1695903) (lf 1695903)) (node (lf 1466533) (lf 9150566939844758159404) (lf 1466533) (lf 1466533)) (node (lf 14295916739) (lf 792718200033984520) (lf 14295916739) (lf 14295916739)) (node (lf 16040911055) (lf 972878685319921696) (lf 16040911055) (lf 16040911055))) (node (node (lf 102814874558611) (lf 1035937874518523976) (lf 102814874558611) (lf 102814874558611)) (node (lf 860289795624386718) (lf 1035930175722225722) (lf 860289795624386718) (lf 860289795624386718)) (node (lf 12765570287955624935450) (lf 891817184522125320) (lf 12765570287955624935450) (lf 12765570287955624935450)) (node (lf 17181802716) (lf 828759099599880230) (lf 17181802716) (lf 17181802716))) (node (node (lf 2617548835) (lf 8412490002516081475612) (lf 2617548835) (lf 2617548835)) (node (lf 1035937878814244998) (lf 1117018059967332416) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 141302345490649) (lf 7969759128750899150860) (lf 141302345490649) (lf 141302345490649)) (node (lf 3522875) (lf 8560289146082511536176) (lf 3522875) (lf 3522875)))) (node (node (node (lf 1105927) (lf 3473785) (lf 1105927) (lf 1105927)) (node (lf 1062944631225090188) (lf 7822239236948668891180) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 8707854107422429315212) (lf 9150593986731289870426) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 1908841) (lf 8560181045397803286550) (lf 1908841) (lf 1908841))) (node (node (lf 14026940557) (lf 981884780365135883) (lf 14026940557) (lf 14026940557)) (node (lf 135802102669479) (lf 8412553067204515938358) (lf 135802102669479) (lf 135802102669479)) (node (lf 14832804051) (lf 972865486348091400) (lf 14832804051) (lf 14832804051)) (node (lf 1859763) (lf 8191246169420499304480) (lf 1859763) (lf 1859763))) (node (node (lf 85837127663781805736280076) (lf 116557292945492) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 13624729795) (lf 8486457139288823463994) (lf 13624729795) (lf 13624729795)) (node (lf 6241869909) (lf 1071965570347876360) (lf 6241869909) (lf 6241869909)) (node (lf 3178765) (lf 7305766428382346068006) (lf 3178765) (lf 3178765))) (node (node (lf 125905692565667) (lf 7527109337371195686940) (lf 125905692565667) (lf 125905692565667)) (node (lf 44535120437257) (lf 1117002666804428872) (lf 44535120437257) (lf 44535120437257)) (node (lf 9445746397715736690848) (lf 7453340366678639755276) (lf 9445746397715736690848) (lf 9445746397715736690848)) (node (lf 3260743) (lf 909835988728627270) (lf 3260743) (lf 3260743)))) (node (node (node (lf 1269899) (lf 3506559) (lf 1269899) (lf 1269899)) (node (lf 16040468655) (lf 94563771875372) (lf 16040468655) (lf 16040468655)) (node (lf 13893198023) (lf 999887086058979360) (lf 13893198023) (lf 13893198023)) (node (lf 136355080093924) (lf 8191102050933888303130) (lf 136355080093924) (lf 136355080093924))) (node (node (lf 14161240211) (lf 102260353220619) (lf 14161240211) (lf 14161240211)) (node (lf 34638576050203) (lf 918834385313693750) (lf 34638576050203) (lf 34638576050203)) (node (lf 53332287348821) (lf 101166210138120) (lf 53332287348821) (lf 53332287348821)) (node (lf 7986667575) (lf 7010528450110397169700) (lf 7986667575) (lf 7986667575))) (node (node (lf 4228112411) (lf 704523) (lf 4228112411) (lf 4228112411)) (node (lf 125907571876035) (lf 1008916274136809536) (lf 125907571876035) (lf 125907571876035)) (node (lf 14832804045) (lf 7969669056758351577100) (lf 14832804045) (lf 14832804045)) (node (lf 3522841) (lf 8781650069469870669862) (lf 3522841) (lf 3522841))) (node (node (lf 1035927981531652230) (lf 1035913683047809052) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 128107132035269) (lf 981896874993303628) (lf 128107132035269) (lf 128107132035269)) (node (lf 57731139018789) (lf 7969687076654419230742) (lf 57731139018789) (lf 57731139018789)) (node (lf 3342673) (lf 1071975470918910040) (lf 3342673) (lf 3342673))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3375457) (lf 8781695118660283990078) (lf 77978150488493595035746308)) (node (lf 102815948431523) (lf 8265096193911231774748) (lf 102815948431523) (lf 102815948431523)) (node (lf 8043708269824413548682) (lf 1026937269984608340) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 61029942616135) (lf 8560036930209727168534) (lf 61029942616135) (lf 61029942616135))) (node (node (lf 1187979) (lf 837764098019508268) (lf 1187979) (lf 1187979)) (node (lf 3691405347) (lf 116559775957036) (lf 3691405347) (lf 3691405347)) (node (lf 1008921229322191048) (lf 792716001010696200) (lf 1008921229322191048) (lf 1008921229322191048)) (node (lf 7315693613) (lf 6494019613846566944800) (lf 7315693613) (lf 7315693613))) (node (node (lf 2214780937) (lf 126452897726528) (lf 2214780937) (lf 2214780937)) (node (lf 4362592315) (lf 9150593966940080570422) (lf 4362592315) (lf 4362592315)) (node (lf 136903762026697) (lf 1044931877552914440) (lf 136903762026697) (lf 136903762026697)) (node (lf 1153058410315186392) (lf 7969885242734605287460) (lf 1153058410315186392) (lf 1153058410315186392))) (node (node (lf 35736342732817) (lf 16644104312) (lf 35736342732817) (lf 35736342732817)) (node (lf 1630279) (lf 125351037157440) (lf 1630279) (lf 1630279)) (node (lf 53332690051105) (lf 7969732107153134878732) (lf 53332690051105) (lf 53332690051105)) (node (lf 3391789) (lf 8191210149419573297200) (lf 3391789) (lf 3391789)))) (node (node (node (lf 872488965) (lf 3539303) (lf 8191327255104513048646) (lf 872488965)) (node (lf 90673421238059478307602444) (lf 8486511165991677591580) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 112713566560397) (lf 14630469718) (lf 112713566560397) (lf 112713566560397)) (node (lf 131407143526567) (lf 7231979443291280621590) (lf 131407143526567) (lf 131407143526567))) (node (node (lf 1140957193) (lf 11543085063) (lf 1140957193) (lf 1140957193)) (node (lf 34638307581975) (lf 8486529189186280128556) (lf 34638307581975) (lf 34638307581975)) (node (lf 981901281160872082) (lf 909811792090447880) (lf 981901281160872082) (lf 981901281160872082)) (node (lf 958515) (lf 7674701306558673305632) (lf 958515) (lf 958515))) (node (node (lf 120409073868947) (lf 13422911560) (lf 120409073868947) (lf 120409073868947)) (node (lf 1441187619047702560) (lf 109963645616186) (lf 1441187619047702560) (lf 1441187619047702560)) (node (lf 121510733373595) (lf 1044939574134423560) (lf 121510733373595) (lf 121510733373595)) (node (lf 210014640521278) (lf 7969786164642314584102) (lf 210014640521278) (lf 210014640521278))) (node (node (lf 11476967587) (lf 6863008536317934354460) (lf 11476967587) (lf 11476967587)) (node (lf 44535120453701) (lf 8043699260418551283784) (lf 44535120453701) (lf 44535120453701)) (node (lf 141302345490593) (lf 7010555458514021908492) (lf 141302345490593) (lf 141302345490593)) (node (lf 3408193) (lf 909831590682116158) (lf 3408193) (lf 3408193)))) (node (node (node (lf 581639) (lf 3219847) (lf 581639) (lf 581639)) (node (lf 3288719399) (lf 9150404810258172526636) (lf 3288719399) (lf 3288719399)) (node (lf 5436465223) (lf 126458467762266) (lf 5436465223) (lf 5436465223)) (node (lf 66527500755017) (lf 8560262110191096102934) (lf 66527500755017) (lf 66527500755017))) (node (node (lf 1204243) (lf 1035927978913873974) (lf 1204243) (lf 1204243)) (node (lf 135802505322663) (lf 900819985864589366) (lf 135802505322663) (lf 135802505322663)) (node (lf 14564368581) (lf 765702099425329160) (lf 14564368581) (lf 14564368581)) (node (lf 958565) (lf 8560226086891635212320) (lf 958565) (lf 958565))) (node (node (lf 10537361549) (lf 1026937272333533268) (lf 10537361549) (lf 10537361549)) (node (lf 15235375299) (lf 12482953274) (lf 15235375299) (lf 15235375299)) (node (lf 6510321741) (lf 1044949469739221000) (lf 6510321741) (lf 6510321741)) (node (lf 3326221) (lf 8781505954281794551846) (lf 3326221) (lf 3326221))) (node (node (lf 125905692565637) (lf 8264979100320919928860) (lf 125905692565637) (lf 125905692565637)) (node (lf 57730333810761) (lf 9150593976835685220424) (lf 57730333810761) (lf 57730333810761)) (node (lf 6913024067) (lf 7969885229540465754124) (lf 6913024067) (lf 6913024067)) (node (lf 3195211) (lf 1044943977549987910) (lf 3195211) (lf 3195211)))) (node (node (node (lf 42334217805837) (lf 819740903148535836) (lf 42334217805837) (lf 42334217805837)) (node (lf 12819226791) (lf 1035922479140831276) (lf 12819226791) (lf 12819226791)) (node (lf 16040714439) (lf 675616911396012040) (lf 16040714439) (lf 16040714439)) (node (lf 136355080077512) (lf 909828290133966874) (lf 136355080077512) (lf 136355080077512))) (node (node (lf 1286277) (lf 1026922978950807610) (lf 1286277) (lf 1286277)) (node (lf 11584834533905444192282) (lf 112162400469046) (lf 11584834533905444192282) (lf 11584834533905444192282)) (node (lf 66526963769431) (lf 936839987327189000) (lf 66526963769431) (lf 66526963769431)) (node (lf 136356019617974) (lf 7010555471708161441828) (lf 136356019617974) (lf 136356019617974))) (node (node (lf 6375858207) (lf 1026940568519524363) (lf 6375858207) (lf 6375858207)) (node (lf 117111747322053) (lf 954875276826345536) (lf 117111747322053) (lf 117111747322053)) (node (lf 1826911) (lf 6272586616372495335436) (lf 1826911) (lf 1826911)) (node (lf 3375389) (lf 1044936280029069354) (lf 3375389) (lf 3375389))) (node (node (lf 7046750245) (lf 7822320292945868685340) (lf 7046750245) (lf 7046750245)) (node (lf 972891882211819716) (lf 1117004865827684428) (lf 972891882211819716) (lf 972891882211819716)) (node (lf 107598678058756990325784612) (lf 828750302432985110) (lf 107598678058756990325784612) (lf 107598678058756990325784612)) (node (lf 3473749) (lf 7305793463174249873470) (lf 3473749) (lf 3473749))))) (node (node (node (node (lf 1335429) (lf 3514795) (lf 8560181070686570725444) (lf 1335429)) (node (lf 12550791339) (lf 9150539909450900865052) (lf 12550791339) (lf 12550791339)) (node (lf 59928551710789) (lf 8265123246295321624660) (lf 59928551710789) (lf 59928551710789)) (node (lf 61029808136231) (lf 7010555464011580047382) (lf 61029808136231) (lf 61029808136231))) (node (node (lf 1695889) (lf 900814492802809900) (lf 1695889) (lf 1695889)) (node (lf 1466515) (lf 1026915279752052780) (lf 1466515) (lf 1466515)) (node (lf 1008921229322158224) (lf 891795194289242120) (lf 1008921229322158224) (lf 1008921229322158224)) (node (lf 1941677) (lf 7231916398394055458848) (lf 1941677) (lf 1941677))) (node (node (lf 153937533648904) (lf 136348502523968) (lf 153937533648904) (lf 153937533648904)) (node (lf 96111964126363120197550110) (lf 136351656640566) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 136354476007636) (lf 108863999754248) (lf 136354476007636) (lf 136354476007636)) (node (lf 1153058409375531192) (lf 8560262117887677497380) (lf 1153058409375531192) (lf 1153058409375531192))) (node (node (lf 123705863954589) (lf 6862963500321660567580) (lf 123705863954589) (lf 123705863954589)) (node (lf 98531217785703672605851654) (lf 1026940568519524416) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 53332287299617) (lf 7453232280287582666764) (lf 53332287299617) (lf 53332287299617)) (node (lf 3408183) (lf 7969876242132420296752) (lf 3408183) (lf 3408183)))) (node (node (node (lf 4630618117) (lf 3482023) (lf 8781695123058330501190) (lf 4630618117)) (node (lf 95119232770189) (lf 125354795368476) (lf 95119232770189) (lf 95119232770189)) (node (lf 114912724033677) (lf 1117015860944044118) (lf 114912724033677) (lf 114912724033677)) (node (lf 131407143297191) (lf 8191210135125922136086) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 2214731785) (lf 837769595577647158) (lf 2214731785) (lf 2214731785)) (node (lf 11437512784544503480342) (lf 136350985551916) (lf 11437512784544503480342) (lf 11437512784544503480342)) (node (lf 102762974726248130400632900) (lf 747685501624123400) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 811091) (lf 7305793446681575456800) (lf 811091) (lf 811091))) (node (node (lf 8043618171440365453450) (lf 112159246434380) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 4765294659) (lf 8265060181606887161914) (lf 4765294659) (lf 4765294659)) (node (lf 120410684874907) (lf 936856480001851400) (lf 120410684874907) (lf 120410684874907)) (node (lf 3162371) (lf 882806693175001126) (lf 3162371) (lf 3162371))) (node (node (lf 12013854883) (lf 8043600157037493141532) (lf 12013854883) (lf 12013854883)) (node (lf 48933703852103) (lf 954873077937373256) (lf 48933703852103) (lf 48933703852103)) (node (lf 141302345441489) (lf 855785093665898508) (lf 141302345441489) (lf 141302345441489)) (node (lf 3522881) (lf 1044939579503476798) (lf 3522881) (lf 3522881)))) (node (node (node (lf 139273) (lf 3441021) (lf 139273) (lf 139273)) (node (lf 4228243499) (lf 8043618180232095678508) (lf 4228243499) (lf 4228243499)) (node (lf 6375989323) (lf 126458870415456) (lf 6375989323) (lf 6375989323)) (node (lf 8121032805) (lf 7453205266386399789082) (lf 8121032805) (lf 8121032805))) (node (node (lf 1237139) (lf 12214255627) (lf 1237139) (lf 1237139)) (node (lf 9076653869361651925142) (lf 981884780365217846) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 52232775720983) (lf 891802890870751240) (lf 52232775720983) (lf 52232775720983)) (node (lf 8121147495) (lf 6494001601647080685604) (lf 8121147495) (lf 8121147495))) (node (node (lf 14832345229) (lf 14228185172) (lf 14832345229) (lf 14832345229)) (node (lf 55530505183301) (lf 119859250413626) (lf 55530505183301) (lf 55530505183301)) (node (lf 6241755165) (lf 1044957166320730120) (lf 6241755165) (lf 6241755165)) (node (lf 3260687) (lf 7674737338654227218470) (lf 3260687) (lf 3260687))) (node (node (lf 6912663591) (lf 9150422815860589019164) (lf 6912663591) (lf 6912663591)) (node (lf 99135754527527676485861384) (lf 126457259802696) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 15369789635) (lf 8191264172823892541452) (lf 15369789635) (lf 15369789635)) (node (lf 3457357) (lf 999910180299456586) (lf 3457357) (lf 3457357)))) (node (node (node (lf 95118293082253) (lf 900805696441352220) (lf 95118293082253) (lf 95118293082253)) (node (lf 3288719405) (lf 7822338316140471222316) (lf 3288719405) (lf 3288719405)) (node (lf 53331750395977) (lf 792710503452475400) (lf 53331750395977) (lf 53331750395977)) (node (lf 15906660523) (lf 6125057710773940551712) (lf 15906660523) (lf 15906660523))) (node (node (lf 116558702723204) (lf 109960223064128) (lf 116558702723204) (lf 116558702723204)) (node (lf 104466155454618) (lf 116560447045686) (lf 104466155454618) (lf 104466155454618)) (node (lf 53332287332425) (lf 792726996127137800) (lf 53332287332425) (lf 53332287332425)) (node (lf 1693419988264583256) (lf 8191147092427720228900) (lf 1693419988264583256) (lf 1693419988264583256))) (node (node (lf 14966595743) (lf 14630871130) (lf 14966595743) (lf 14966595743)) (node (lf 117111478853765) (lf 1026932871938015296) (lf 117111478853765) (lf 117111478853765)) (node (lf 6510338079) (lf 8191048000041778364428) (lf 6510338079) (lf 6510338079)) (node (lf 3522845) (lf 855785096081817648) (lf 3522845) (lf 3522845))) (node (node (lf 3288637449) (lf 8486403079600620503068) (lf 3288637449) (lf 3288637449)) (node (lf 1044953874766045380) (lf 119860458373196) (lf 1044953874766045380) (lf 1044953874766045380)) (node (lf 128108474425509) (lf 8560009908611962896406) (lf 128108474425509) (lf 128108474425509)) (node (lf 3408215) (lf 7674737351848366751806) (lf 3408215) (lf 3408215))))) (node (node (node (node (lf 1597575) (lf 3424613) (lf 8191327254005001420868) (lf 1597575)) (node (lf 26941055131685) (lf 10469687324) (lf 26941055131685) (lf 26941055131685)) (node (lf 100344827939107644646129676) (lf 8412724220483030745172) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 131407277777123) (lf 8560081966206000955414) (lf 131407277777123) (lf 131407277777123))) (node (node (lf 1302663) (lf 954857688331354156) (lf 1302663) (lf 1302663)) (node (lf 12550824099) (lf 8265123224305089069100) (lf 12550824099) (lf 12550824099)) (node (lf 6107603027) (lf 1044917583901540360) (lf 6107603027) (lf 6107603027)) (node (lf 1957999) (lf 8560081971703559094304) (lf 1957999) (lf 1957999))) (node (node (lf 85231410240267290920763402) (lf 954873077803057163) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 105015844192430) (lf 102260353269818) (lf 105015844192430) (lf 105015844192430)) (node (lf 1794139) (lf 122058139484168) (lf 1794139) (lf 1794139)) (node (lf 1711431637323710524) (lf 7010528451209908797478) (lf 1711431637323710524) (lf 1711431637323710524))) (node (node (lf 123156108132508) (lf 7822194192156302082076) (lf 123156108132508) (lf 123156108132508)) (node (lf 127007083520195) (lf 1035951066443415616) (lf 127007083520195) (lf 127007083520195)) (node (lf 12986944727638820388896) (lf 828755799320117260) (lf 12986944727638820388896) (lf 12986944727638820388896)) (node (lf 3359035) (lf 7969930285327948841008) (lf 3359035) (lf 3359035)))) (node (node (node (lf 13221601413) (lf 3375481) (lf 8781695136252470034526) (lf 13221601413)) (node (lf 130303739076749) (lf 6863008545114027376684) (lf 130303739076749) (lf 130303739076749)) (node (lf 8707854109071898132676) (lf 1117019159478976598) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 8781695141208057757862) (lf 8191237156723686408214) (lf 8781695141208057757862) (lf 8781695141208057757862))) (node (node (lf 5436088337) (lf 954863185621057590) (lf 5436088337) (lf 5436088337)) (node (lf 105015777091751) (lf 7822257256844736544822) (lf 105015777091751) (lf 105015777091751)) (node (lf 12544308438262711230532) (lf 882793492458504200) (lf 12544308438262711230532) (lf 12544308438262711230532)) (node (lf 2023651) (lf 8560172043696106668064) (lf 2023651) (lf 2023651))) (node (node (lf 51129505521691) (lf 1026932874287022156) (lf 51129505521691) (lf 51129505521691)) (node (lf 13356277955) (lf 954865381355978810) (lf 13356277955) (lf 13356277955)) (node (lf 990912328639266970) (lf 936857579513495560) (lf 990912328639266970) (lf 990912328639266970)) (node (lf 3449251) (lf 972878685722574886) (lf 3449251) (lf 3449251))) (node (node (lf 8338730055520019054755) (lf 100066027552796) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 48933166964745) (lf 9150539933640156676168) (lf 48933166964745) (lf 48933166964745)) (node (lf 9445746397716005191888) (lf 936849886958714892) (lf 9445746397716005191888) (lf 9445746397716005191888)) (node (lf 3342661) (lf 936856486981271620) (lf 3342661) (lf 3342661)))) (node (node (node (lf 221195) (lf 3359103) (lf 221195) (lf 221195)) (node (lf 7449600047) (lf 9150422824656682041388) (lf 7449600047) (lf 7449600047)) (node (lf 14027448523) (lf 136354877866086) (lf 14027448523) (lf 14027448523)) (node (lf 128108608659657) (lf 828753601236353050) (lf 128108608659657) (lf 128108608659657))) (node (node (lf 10403111059) (lf 918836583665713163) (lf 10403111059) (lf 10403111059)) (node (lf 16711622839) (lf 12214337590) (lf 16711622839) (lf 16711622839)) (node (lf 52232641372183) (lf 999889283538255880) (lf 52232641372183) (lf 52232641372183)) (node (lf 974935) (lf 7674593222366639472676) (lf 974935) (lf 974935))) (node (node (lf 2214846487) (lf 123151745466379) (lf 2214846487) (lf 2214846487)) (node (lf 97926681079912863791333380) (lf 126456320278586) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 14832853149) (lf 6272568601973985820684) (lf 14832853149) (lf 14832853149)) (node (lf 3227927) (lf 8560226090190170095654) (lf 3227927) (lf 3227927))) (node (node (lf 127005875364007) (lf 85767678853148) (lf 127005875364007) (lf 127005875364007)) (node (lf 119311039013063) (lf 8412670172889455689804) (lf 119311039013063) (lf 119311039013063)) (node (lf 15504007331) (lf 8781650055176219508748) (lf 15504007331) (lf 15504007331)) (node (lf 3211601) (lf 1044949475108126800) (lf 3211601) (lf 3211601)))) (node (node (node (lf 112711552835717) (lf 85767678558219) (lf 112711552835717) (lf 112711552835717)) (node (lf 97318457409680) (lf 8412634126500250615852) (lf 97318457409680) (lf 97318457409680)) (node (lf 12396644407632502259728) (lf 909804095508938760) (lf 12396644407632502259728) (lf 12396644407632502259728)) (node (lf 15235375275) (lf 7969732118148251156512) (lf 15235375275) (lf 15235375275))) (node (node (lf 5838725143) (lf 116553870213131) (lf 5838725143) (lf 5838725143)) (node (lf 4362575931) (lf 12214517814) (lf 4362575931) (lf 4362575931)) (node (lf 5973385289) (lf 101166881308680) (lf 5973385289) (lf 5973385289)) (node (lf 141303956299961) (lf 891813892295540772) (lf 141303956299961) (lf 141303956299961))) (node (node (lf 12819095703) (lf 15033491552) (lf 12819095703) (lf 12819095703)) (node (lf 125907840311429) (lf 116554004594752) (lf 125907840311429) (lf 125907840311429)) (node (lf 123710025195679) (lf 7010483400919983849484) (lf 123710025195679) (lf 123710025195679)) (node (lf 3260711) (lf 936849889374634032) (lf 3260711) (lf 3260711))) (node (node (lf 1333122667527847972) (lf 918820091662532636) (lf 1333122667527847972) (lf 1333122667527847972)) (node (lf 120410416455883) (lf 123158993305676) (lf 120410416455883) (lf 120410416455883)) (node (lf 128108474179749) (lf 7969732112650693017622) (lf 128108474179749) (lf 128108474179749)) (node (lf 3359067) (lf 8781541996272953114686) (lf 3359067) (lf 3359067)))))) (node (node (node (node (node (lf 286731) (lf 3539291) (lf 8781623061066245931070) (lf 286731)) (node (lf 10994520702000933650442) (lf 112160655638556) (lf 10994520702000933650442) (lf 10994520702000933650442)) (node (lf 13893198019) (lf 136353133035596) (lf 13893198019) (lf 13893198019)) (node (lf 1062975421309026468) (lf 7305658333195195957270) (lf 1062975421309026468) (lf 1062975421309026468))) (node (node (lf 7527046286980976582794) (lf 1116978478555529244) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 11879678096) (lf 8043735273822407524396) (lf 11879678096) (lf 11879678096)) (node (lf 114912724066449) (lf 720658405899026440) (lf 114912724066449) (lf 114912724066449)) (node (lf 130857051963562) (lf 7969741125347505913888) (lf 130857051963562) (lf 130857051963562))) (node (node (lf 100065692762246) (lf 123151745286155) (lf 100065692762246) (lf 100065692762246)) (node (lf 4094009373) (lf 8412724203990356328502) (lf 4094009373) (lf 4094009373)) (node (lf 103972048137830297584173128) (lf 936845484885409800) (lf 103972048137830297584173128) (lf 103972048137830297584173128)) (node (lf 141303956185273) (lf 8560145024297365651492) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 35736342749213) (lf 15436144742) (lf 35736342749213) (lf 35736342749213)) (node (lf 8412670170696942895236) (lf 1117009263874179136) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 123160269275294) (lf 8781370831999322030092) (lf 123160269275294) (lf 123160269275294)) (node (lf 3244331) (lf 7305766433879904206896) (lf 3244331) (lf 3244331)))) (node (node (node (lf 1597587) (lf 3408231) (lf 8191291226307494019142) (lf 1597587)) (node (lf 90673421238059478307651620) (lf 119857237147676) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 114912724082829) (lf 126458065109076) (lf 114912724082829) (lf 114912724082829)) (node (lf 131407277777063) (lf 999900282413105174) (lf 131407277777063) (lf 131407277777063))) (node (node (lf 1695919) (lf 1008900880973791243) (lf 1695919) (lf 1695919)) (node (lf 1515685) (lf 8412724198492798189612) (lf 1515685) (lf 1515685)) (node (lf 14295916691) (lf 101165404733448) (lf 14295916691) (lf 14295916691)) (node (lf 16040911023) (lf 999900283084193824) (lf 16040911023) (lf 16040911023))) (node (node (lf 120407060603027) (lf 13422362631) (lf 120407060603027) (lf 120407060603027)) (node (lf 35738356260897) (lf 12482773050) (lf 35738356260897) (lf 35738356260897)) (node (lf 12765561280206010400794) (lf 936853181466918920) (lf 12765561280206010400794) (lf 12765561280206010400794)) (node (lf 7449862207) (lf 7010555472807673069606) (lf 7449862207) (lf 7449862207))) (node (node (lf 2885984291) (lf 8486276978811053899804) (lf 2885984291) (lf 2885984291)) (node (lf 1035941177416278150) (lf 15435874368) (lf 1035941177416278150) (lf 1035941177416278150)) (node (lf 123710025179297) (lf 8191120057635816423436) (lf 123710025179297) (lf 123710025179297)) (node (lf 3309887) (lf 8781695110963702595632) (lf 3309887) (lf 3309887)))) (node (node (node (lf 73735) (lf 3506553) (lf 73735) (lf 73735)) (node (lf 1062946280693858444) (lf 8043600165833586163756) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 8707854109071898083468) (lf 8486529214475047567450) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 66527500755045) (lf 8781541974282720559126) (lf 66527500755045) (lf 66527500755045))) (node (node (lf 11879587985) (lf 981884783653765174) (lf 11879587985) (lf 11879587985)) (node (lf 135802102669463) (lf 8486340043499488362550) (lf 135802102669463) (lf 135802102669463)) (node (lf 14295916741) (lf 999887084514967560) (lf 14295916741) (lf 14295916741)) (node (lf 1728691) (lf 8560181050895361425440) (lf 1728691) (lf 1728691))) (node (node (lf 10478164998020239958028) (lf 116554004594699) (lf 10478164998020239958028) (lf 10478164998020239958028)) (node (lf 14161600707) (lf 116560715481146) (lf 14161600707) (lf 14161600707)) (node (lf 6241869901) (lf 936859778536783880) (lf 6241869901) (lf 6241869901)) (node (lf 3195149) (lf 7969849215037097885734) (lf 3195149) (lf 3195149))) (node (node (lf 15369281699) (lf 7822257242551085383708) (lf 15369281699) (lf 15369281699)) (node (lf 57730333745221) (lf 8265123239698251857992) (lf 57730333745221) (lf 57730333745221)) (node (lf 9445746396616225063072) (lf 8191210129628363997196) (lf 9445746396616225063072) (lf 9445746396616225063072)) (node (lf 3342663) (lf 936857586492899398) (lf 3342663) (lf 3342663)))) (node (node (node (lf 1400971) (lf 3539327) (lf 1400971) (lf 1400971)) (node (lf 11745452199) (lf 981879282807078956) (lf 11745452199) (lf 11745452199)) (node (lf 14966972619) (lf 101166881873968) (lf 14966972619) (lf 14966972619)) (node (lf 128108541542600) (lf 828755800259641370) (lf 128108541542600) (lf 128108541542600))) (node (node (lf 1286291) (lf 981886979388424203) (lf 1286291) (lf 1286291)) (node (lf 11584834534455804051498) (lf 8043699250522946633782) (lf 11584834534455804051498) (lf 11584834534455804051498)) (node (lf 48934106603593) (lf 855775192826560520) (lf 48934106603593) (lf 48934106603593)) (node (lf 16712130791) (lf 7969759141945038684196) (lf 16712130791) (lf 16712130791))) (node (node (lf 6375596059) (lf 136348502523990) (lf 6375596059) (lf 6375596059)) (node (lf 117111747289283) (lf 1035937872303685696) (lf 117111747289283) (lf 117111747289283)) (node (lf 14832803997) (lf 8781325796003048243212) (lf 14832803997) (lf 14832803997)) (node (lf 3195163) (lf 7010555475006696325162) (lf 3195163) (lf 3195163))) (node (node (lf 8486322024707295297670) (lf 10469507100) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 128107668906181) (lf 1008918473160179788) (lf 128107668906181) (lf 128107668906181)) (node (lf 59930162274341) (lf 8191048005539336503318) (lf 59930162274341) (lf 59930162274341)) (node (lf 3375445) (lf 1044957171689521246) (lf 3375445) (lf 3375445))))) (node (node (node (node (lf 1106053) (lf 3408225) (lf 7674737355146901635140) (lf 1106053)) (node (lf 11611234467) (lf 8412670146501176623132) (lf 11611234467) (lf 11611234467)) (node (lf 1679437) (lf 1035944469373567060) (lf 1679437) (lf 1679437)) (node (lf 61029942616103) (lf 6494019608349008805910) (lf 61029942616103) (lf 61029942616103))) (node (node (lf 1187975) (lf 94567328645164) (lf 1187975) (lf 1187975)) (node (lf 1499315) (lf 9150539918246993887276) (lf 1499315) (lf 1499315)) (node (lf 8265082710607389065360) (lf 101165136265224) (lf 8265082710607389065360) (lf 8265082710607389065360)) (node (lf 7315497005) (lf 7453250305681208459296) (lf 7315497005) (lf 7315497005))) (node (node (lf 5972959255) (lf 126453166161984) (lf 5972959255) (lf 5972959255)) (node (lf 4362592311) (lf 125356540198966) (lf 4362592311) (lf 4362592311)) (node (lf 136904298930377) (lf 1071953475719790600) (lf 136904298930377) (lf 136904298930377)) (node (lf 1153058410315186360) (lf 7969930278730879074340) (lf 1153058410315186360) (lf 1153058410315186360))) (node (node (lf 53330676293661) (lf 16643981323) (lf 53330676293661) (lf 53330676293661)) (node (lf 56630687899719) (lf 704576) (lf 56630687899719) (lf 56630687899719)) (node (lf 53332690018385) (lf 8560027917512914272268) (lf 53332690018385) (lf 53332690018385)) (node (lf 3457325) (lf 8560145030894435418160) (lf 3457325) (lf 3457325)))) (node (node (node (lf 2483101701) (lf 3285391) (lf 8560262136579375169606) (lf 2483101701)) (node (lf 97318390292645) (lf 123155772080156) (lf 97318390292645) (lf 97318390292645)) (node (lf 121509793849485) (lf 1117012562409111638) (lf 121509793849485) (lf 121509793849485)) (node (lf 127008828350631) (lf 7305766419586253045782) (lf 127008828350631) (lf 127008828350631))) (node (node (lf 2214731789) (lf 11543830572) (lf 2214731789) (lf 2214731789)) (node (lf 11437260579116744491030) (lf 125355869110316) (lf 11437260579116744491030) (lf 11437260579116744491030)) (node (lf 1744981) (lf 936833390257324040) (lf 1744981) (lf 1744981)) (node (lf 974947) (lf 7969849211738563002400) (lf 974947) (lf 974947))) (node (node (lf 6862900449933387776138) (lf 1117002667811340360) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 1441187619047604256) (lf 7822338323837052616762) (lf 1441187619047604256) (lf 1441187619047604256)) (node (lf 122610245066955) (lf 1071961172301299720) (lf 122610245066955) (lf 122610245066955)) (node (lf 210014103650366) (lf 8560081975002093977638) (lf 210014103650366) (lf 210014103650366))) (node (node (lf 12013838499) (lf 819740898383806492) (lf 12013838499) (lf 12013838499)) (node (lf 48933166964805) (lf 8486421118188385828936) (lf 48933166964805) (lf 48933166964805)) (node (lf 123709890961617) (lf 7453277316283856453644) (lf 123709890961617) (lf 123709890961617)) (node (lf 3440961) (lf 936853188446388286) (lf 3440961) (lf 3440961)))) (node (node (node (lf 1237127) (lf 3375485) (lf 1237127) (lf 1237127)) (node (lf 4228259887) (lf 837764092986343468) (lf 4228259887) (lf 4228259887)) (node (lf 6376005711) (lf 136354072559706) (lf 6376005711) (lf 6376005711)) (node (lf 8121032807) (lf 8560289131788860375062) (lf 8121032807) (lf 8121032807))) (node (node (lf 1812127763) (lf 1035927979182309430) (lf 1812127763) (lf 1812127763)) (node (lf 135801968320663) (lf 918834384642506806) (lf 135801968320663) (lf 135801968320663)) (node (lf 14832804037) (lf 792723697592205320) (lf 14832804037) (lf 14832804037)) (node (lf 958549) (lf 8191327234213792120864) (lf 958549) (lf 958549))) (node (node (lf 14832345243) (lf 1026937269984591883) (lf 14832345243) (lf 14832345243)) (node (lf 8338874188302428700867) (lf 1116994970223034426) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 6510321693) (lf 1071971067906097160) (lf 6510321693) (lf 6510321693)) (node (lf 3162383) (lf 7305793449980110340134) (lf 3162383) (lf 3162383))) (node (node (lf 15369281669) (lf 8412553052910864777244) (lf 15369281669) (lf 15369281669)) (node (lf 48933703852041) (lf 8486529204579442917448) (lf 48933703852041) (lf 48933703852041)) (node (lf 6913024035) (lf 8191246158425383026700) (lf 6913024035) (lf 6913024035)) (node (lf 3244363) (lf 1071965575314260038) (lf 3244363) (lf 3244363)))) (node (node (node (lf 80999653353768227677749252) (lf 819740897712504843) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 16040452263) (lf 11543248940) (lf 16040452263) (lf 16040452263)) (node (lf 16040845519) (lf 738667307118723080) (lf 16040845519) (lf 16040845519)) (node (lf 16040960227) (lf 972878684917268506) (lf 16040960227) (lf 16040960227))) (node (node (lf 14295474309) (lf 1035930178205564986) (lf 14295474309) (lf 14295474309)) (node (lf 105015911276715) (lf 8043735279319965663286) (lf 105015911276715) (lf 105015911276715)) (node (lf 6510288983) (lf 972868784883023880) (lf 6510288983) (lf 6510288983)) (node (lf 2039929) (lf 7305703376888051138596) (lf 2039929) (lf 2039929))) (node (node (lf 10805829787) (lf 1026940571136852058) (lf 10805829787) (lf 10805829787)) (node (lf 125907840344261) (lf 112155958018112) (lf 125907840344261) (lf 125907840344261)) (node (lf 53332690034775) (lf 828747003226963980) (lf 53332690034775) (lf 53332690034775)) (node (lf 3391773) (lf 7969849217236121141290) (lf 3391773) (lf 3391773))) (node (node (lf 3288653833) (lf 900805693153017884) (lf 3288653833) (lf 3288653833)) (node (lf 1044949476249747652) (lf 8265123241897275113548) (lf 1044949476249747652) (lf 1044949476249747652)) (node (lf 107598678076771388835266596) (lf 7010483406417541988374) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (node (lf 3490133) (lf 7969876249829001691198) (lf 3490133) (lf 3490133))))) (node (node (node (node (lf 1597573) (lf 3539297) (lf 7969930296323065118788) (lf 1597573)) (node (lf 12550758563) (lf 1008892084881113116) (lf 12550758563) (lf 12550758563)) (node (lf 42336231399437) (lf 8412697198885266473044) (lf 42336231399437) (lf 42336231399437)) (node (lf 108203214782563847118798886) (lf 7305703369191469744150) (lf 108203214782563847118798886) (lf 108203214782563847118798886))) (node (node (lf 1302667) (lf 918828887084204043) (lf 1302667) (lf 1302667)) (node (lf 12550856883) (lf 1035922479141011500) (lf 12550856883) (lf 12550856883)) (node (lf 1008921229187940496) (lf 936831191234035720) (lf 1008921229187940496) (lf 1008921229187940496)) (node (lf 15906676941) (lf 7453277327278972731424) (lf 15906676941) (lf 15906676941))) (node (node (lf 153937533730824) (lf 918844284206678088) (lf 153937533730824) (lf 153937533730824)) (node (lf 105015911309487) (lf 900822184887844922) (lf 105015911309487) (lf 105015911309487)) (node (lf 136354006204616) (lf 111063023042568) (lf 136354006204616) (lf 136354006204616)) (node (lf 893021) (lf 8560289139485441769508) (lf 893021) (lf 893021))) (node (node (lf 123705863938193) (lf 774704902110019612) (lf 123705863938193) (lf 123705863938193)) (node (lf 98531217821735768226848774) (lf 14630469696) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 12986944728738600517712) (lf 8191102043237306908684) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 3424567) (lf 7674737344151785357360) (lf 3424567) (lf 3424567)))) (node (node (node (lf 4630814725) (lf 3359091) (lf 8191327260602071187536) (lf 4630814725)) (node (lf 130303739125925) (lf 9150611967044938924060) (lf 130303739125925) (lf 130303739125925)) (node (lf 121510062301325) (lf 15301640278) (lf 121510062301325) (lf 121510062301325)) (node (lf 135805189808295) (lf 8560145016600784257046) (lf 135805189808295) (lf 135805189808295))) (node (node (lf 3288473609) (lf 100064618348598) (lf 3288473609) (lf 3288473609)) (node (lf 105015777091763) (lf 837769590544482358) (lf 105015777091763) (lf 105015777091763)) (node (lf 12544308438262711230546) (lf 792721498568917000) (lf 12544308438262711230546) (lf 12544308438262711230546)) (node (lf 811059) (lf 7674728328156437577760) (lf 811059) (lf 811059))) (node (node (lf 8043618172539877081226) (lf 981896874993221643) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 5033730115) (lf 8412634134196832010298) (lf 5033730115) (lf 5033730115)) (node (lf 999920078253867210) (lf 972885277557686280) (lf 999920078253867210) (lf 999920078253867210)) (node (lf 3227907) (lf 891813892429758502) (lf 3227907) (lf 3227907))) (node (node (lf 15235080355) (lf 8264961085922410414108) (lf 15235080355) (lf 15235080355)) (node (lf 57729796874311) (lf 8265096218100487585864) (lf 57729796874311) (lf 57729796874311)) (node (lf 123709622460577) (lf 882806691430170636) (lf 123709622460577) (lf 123709622460577)) (node (lf 3547567) (lf 1071961177267748926) (lf 3547567) (lf 3547567)))) (node (node (node (lf 598025) (lf 3473789) (lf 598025) (lf 598025)) (node (lf 7449468971) (lf 8264979109117012951084) (lf 7449468971) (lf 7449468971)) (node (lf 6375989319) (lf 136354475212896) (lf 6375989319) (lf 6375989319)) (node (lf 7047258185) (lf 6125057707475405668378) (lf 7047258185) (lf 7047258185))) (node (node (lf 1269907) (lf 12214951990) (lf 1269907) (lf 1269907)) (node (lf 9076626847213796245654) (lf 1008906378532094006) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 48934106488855) (lf 909817289648668680) (lf 48934106488855) (lf 48934106488855)) (node (lf 8121147479) (lf 828753601907441700) (lf 8121147479) (lf 8121147479))) (node (node (lf 990879889489084556) (lf 14227767307) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 55531042054213) (lf 123157785346106) (lf 55531042054213) (lf 55531042054213)) (node (lf 15101305051) (lf 1071984262045827080) (lf 15101305051) (lf 15101305051)) (node (lf 3293455) (lf 7969885243834116915238) (lf 3293455) (lf 3293455))) (node (node (lf 88859811120685952352403462) (lf 900805692213428252) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 114912455614661) (lf 136352864600136) (lf 114912455614661) (lf 114912455614661)) (node (lf 15369789603) (lf 8560199054298754662412) (lf 15369789603) (lf 15369789603)) (node (lf 3490125) (lf 1071967774337515594) (lf 3490125) (lf 3490125)))) (node (node (node (lf 112710479126669) (lf 954848888546885643) (lf 112710479126669) (lf 112710479126669)) (node (lf 4362477615) (lf 918828887755554860) (lf 4362477615) (lf 4362477615)) (node (lf 101553310987325458780586000) (lf 101164465094664) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 15906463915) (lf 6493992592248802672672) (lf 15906463915) (lf 15906463915))) (node (node (lf 1237015) (lf 109955995140107) (lf 1237015) (lf 1237015)) (node (lf 104466155389082) (lf 9150539923744552026166) (lf 104466155389082) (lf 104466155389082)) (node (lf 66526963769429) (lf 101166478606344) (lf 66526963769429) (lf 66526963769429)) (node (lf 1693419988130267224) (lf 8560081973902582349860) (lf 1693419988130267224) (lf 1693419988130267224))) (node (node (lf 10671579287) (lf 1117012563684425818) (lf 10671579287) (lf 10671579287)) (node (lf 125907571875973) (lf 1035940071326974016) (lf 125907571875973) (lf 125907571875973)) (node (lf 6376087639) (lf 8781343810401557757964) (lf 6376087639) (lf 6376087639)) (node (lf 3178785) (lf 882806693846089776) (lf 3178785) (lf 3178785))) (node (node (lf 7046832165) (lf 109961632350236) (lf 7046832165) (lf 7046832165)) (node (lf 1663051) (lf 9150566957436944203852) (lf 1663051) (lf 1663051)) (node (lf 125909316706469) (lf 6125057705276382412822) (lf 125909316706469) (lf 125909316706469)) (node (lf 3424599) (lf 7969885257028256448574) (lf 3424599) (lf 3424599))))) (node (node (node (node (lf 1204363) (lf 3457381) (lf 8560262135479863541828) (lf 1204363)) (node (lf 26941055131661) (lf 1116978477548617756) (lf 26941055131661) (lf 26941055131661)) (node (lf 100344827939109294114897932) (lf 8486511196778003169364) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 128108608643271) (lf 855785094336987158) (lf 128108608643271) (lf 128108608643271))) (node (node (lf 1433735) (lf 94567060389932) (lf 1433735) (lf 1433735)) (node (lf 12550824083) (lf 8412697176895033917484) (lf 12550824083) (lf 12550824083)) (node (lf 6107619411) (lf 720660604922314760) (lf 6107619411) (lf 6107619411)) (node (lf 7449927759) (lf 855785095008075808) (lf 7449927759) (lf 7449927759))) (node (node (lf 85232590831888008332066826) (lf 109960223178824) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 105015844192414) (lf 981886979388473402) (lf 105015844192414) (lf 105015844192414)) (node (lf 52232909840411) (lf 127555697704968) (lf 52232909840411) (lf 52232909840411)) (node (lf 2105581) (lf 7231889380094826070054) (lf 2105581) (lf 2105581))) (node (node (lf 123156108132496) (lf 774704903586414620) (lf 123156108132496) (lf 123156108132496)) (node (lf 127007486189767) (lf 15033172032) (lf 127007486189767) (lf 127007486189767)) (node (lf 123710025212121) (lf 7010528436916257636364) (lf 123710025212121) (lf 123710025212121)) (node (lf 3391803) (lf 8560226095687728234544) (lf 3391803) (lf 3391803)))) (node (node (node (lf 1351813) (lf 3408249) (lf 1351813) (lf 1351813)) (node (lf 792728653582860428) (lf 819749694476828716) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 8117504253868195217548) (lf 16643981398) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 9076843046387410583718) (lf 8560172038198548529174) (lf 9076843046387410583718) (lf 9076843046387410583718))) (node (node (lf 5436219409) (lf 954863182198259723) (lf 5436219409) (lf 5436219409)) (node (lf 105015777091735) (lf 837769592020877366) (lf 105015777091735) (lf 105015777091735)) (node (lf 121510599237843) (lf 891800691847462920) (lf 121510599237843) (lf 121510599237843)) (node (lf 2023635) (lf 7453376406470775062560) (lf 2023635) (lf 2023635))) (node (node (lf 51129505521677) (lf 13690830855) (lf 51129505521677) (lf 51129505521677)) (node (lf 13624713411) (lf 8043735281518988918842) (lf 13624713411) (lf 13624713411)) (node (lf 999919527894007962) (lf 972886377069330440) (lf 999919527894007962) (lf 999919527894007962)) (node (lf 3514795) (lf 999900283486847014) (lf 3514795) (lf 3514795))) (node (node (lf 1351717) (lf 9150404801462079504412) (lf 1351717) (lf 1351717)) (node (lf 57729259986953) (lf 981894675970048072) (lf 57729259986953) (lf 57729259986953)) (node (lf 8302034753247350751392) (lf 972878683977744396) (lf 8302034753247350751392) (lf 8302034753247350751392)) (node (lf 3162439) (lf 972885284000301124) (lf 3162439) (lf 3162439)))) (node (node (node (lf 352267) (lf 3383707) (lf 352267) (lf 352267)) (node (lf 11879702699) (lf 900814488306450476) (lf 11879702699) (lf 11879702699)) (node (lf 14027448519) (lf 108859503460360) (lf 14027448519) (lf 14027448519)) (node (lf 136904835915977) (lf 7010510430214329516058) (lf 136904835915977) (lf 136904835915977))) (node (node (lf 12013723795) (lf 918836587893719098) (lf 12013723795) (lf 12013723795)) (node (lf 16644513974) (lf 1116992771199598646) (lf 16644513974) (lf 16644513974)) (node (lf 103367511432038939215151174) (lf 1044925280483049480) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 974903) (lf 7969741127546529169444) (lf 974903) (lf 974903))) (node (node (lf 4228128799) (lf 125353386082390) (lf 4228128799) (lf 4228128799)) (node (lf 97926681115941660810297348) (lf 136351925076026) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 15101305045) (lf 6493929530858903093260) (lf 15101305045) (lf 15101305045)) (node (lf 3277079) (lf 8191327237512327004198) (lf 3277079) (lf 3277079))) (node (node (lf 819750800901554310) (lf 981870486714056732) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 128107132035271) (lf 8486457149184428113996) (lf 128107132035271) (lf 128107132035271)) (node (lf 1859779) (lf 6125012669280108625942) (lf 1859779) (lf 1859779)) (node (lf 3244369) (lf 1071971072872398928) (lf 3244369) (lf 3244369)))) (node (node (node (lf 112711552966797) (lf 981870486713761803) (lf 112711552966797) (lf 112711552966797)) (node (lf 11879694508) (lf 8486421102795223040044) (lf 11879694508) (lf 11879694508)) (node (lf 114912858317001) (lf 936825693675814920) (lf 114912858317001) (lf 114912858317001)) (node (lf 130857723248842) (lf 8191093047033168429088) (lf 130857723248842) (lf 130857723248842))) (node (node (lf 5838921751) (lf 9060401216) (lf 5838921751) (lf 5838921751)) (node (lf 4094124077) (lf 1116992771199778870) (lf 4094124077) (lf 4094124077)) (node (lf 8120901717) (lf 855780690384781320) (lf 8120901717) (lf 8120901717)) (node (lf 136905775456473) (lf 936849888569327652) (lf 136905775456473) (lf 136905775456473))) (node (node (lf 14966579351) (lf 15033171979) (lf 14966579351) (lf 14966579351)) (node (lf 125908377182341) (lf 981901273039798336) (lf 125908377182341) (lf 125908377182341)) (node (lf 123160269373646) (lf 7453205258689818394636) (lf 123160269373646) (lf 123160269373646)) (node (lf 3424553) (lf 972878686393663536) (lf 3424553) (lf 3424553))) (node (node (lf 1333122666856742920) (lf 8043699236229295472668) (lf 1333122666856742920) (lf 1333122666856742920)) (node (lf 13893214411) (lf 8486529206778466173004) (lf 13893214411) (lf 13893214411)) (node (lf 130307497435301) (lf 8560027923010472411158) (lf 130307497435301) (lf 130307497435301)) (node (lf 3391835) (lf 7969930293024530235454) (lf 3391835) (lf 3391835)))))) (node (node (node (node (node (lf 286739) (lf 3318163) (lf 8560289153779092930622) (lf 286739)) (node (lf 102816082665643) (lf 9150503880653881835548) (lf 102816082665643) (lf 102816082665643)) (node (lf 14698537163) (lf 981901273039814740) (lf 14698537163) (lf 14698537163)) (node (lf 1062977070777794724) (lf 7969741119849947774998) (lf 1062977070777794724) (lf 1062977070777794724))) (node (node (lf 7527046286980775231620) (lf 819749693805658123) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 1466419) (lf 8412670155297269645356) (lf 1466419) (lf 1466419)) (node (lf 123709085556881) (lf 738672804676943880) (lf 123709085556881) (lf 123709085556881)) (node (lf 1941613) (lf 8191102054232423186464) (lf 1941613) (lf 1941613))) (node (node (lf 100066162565254) (lf 125351036977163) (lf 100066162565254) (lf 100066162565254)) (node (lf 1564735) (lf 8486511180285328752694) (lf 1564735) (lf 1564735)) (node (lf 123709622493385) (lf 972874282441244680) (lf 123709622493385) (lf 123709622493385)) (node (lf 141303956054201) (lf 7674728330355460833316) (lf 141303956054201) (lf 141303956054201))) (node (node (lf 4362346525) (lf 15435874315) (lf 4362346525) (lf 4362346525)) (node (lf 8412670172895966150788) (lf 119852807929920) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 122610177917086) (lf 7010501415318493364236) (lf 122610177917086) (lf 122610177917086)) (node (lf 3309867) (lf 7453340386469849055280) (lf 3309867) (lf 3309867)))) (node (node (node (lf 1597603) (lf 3424615) (lf 8560226107782356140102) (lf 1597603)) (node (lf 90673421238059478307651596) (lf 9150566931048665137180) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 121509793849541) (lf 136353669906516) (lf 121509793849541) (lf 121509793849541)) (node (lf 135805324288199) (lf 1044936278686892054) (lf 135805324288199) (lf 135805324288199))) (node (node (lf 7600842271574581133446) (lf 1008900883859898412) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 12349489316) (lf 123156845821996) (lf 12349489316) (lf 12349489316)) (node (lf 14698569923) (lf 882790193923571720) (lf 14698569923) (lf 14698569923)) (node (lf 131407076245678) (lf 1044936279357980704) (lf 131407076245678) (lf 131407076245678))) (node (node (lf 120409073885339) (lf 13422878792) (lf 120409073885339) (lf 120409073885339)) (node (lf 35738356162593) (lf 1116994970222854202) (lf 35738356162593) (lf 35738356162593)) (node (lf 12765570287405265141786) (lf 972881979022753800) (lf 12765570287405265141786) (lf 12765570287405265141786)) (node (lf 210014640652382) (lf 7305703377987562766374) (lf 210014640652382) (lf 210014640652382))) (node (node (lf 2886000675) (lf 94568469331996) (lf 2886000675) (lf 2886000675)) (node (lf 1035941177349128326) (lf 16643981376) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 141302345490641) (lf 8560054939110678544396) (lf 141302345490641) (lf 141302345490641)) (node (lf 3350935) (lf 882809992917844030) (lf 3350935) (lf 3350935)))) (node (node (node (lf 188423) (lf 3539321) (lf 188423) (lf 188423)) (node (lf 1433647) (lf 8412535047308448284716) (lf 1433647) (lf 1433647)) (node (lf 1695823) (lf 125358956118106) (lf 1695823) (lf 1695823)) (node (lf 57731273498697) (lf 8191291199919214952470) (lf 57731273498697) (lf 57731273498697))) (node (node (lf 14027071633) (lf 1008906381149601846) (lf 14027071633) (lf 14027071633)) (node (lf 105015642841255) (lf 102266795671606) (lf 105015642841255) (lf 105015642841255)) (node (lf 121510599237829) (lf 1044923081459761160) (lf 121510599237829) (lf 121510599237829)) (node (lf 135255098540210) (lf 8560199065293870940192) (lf 135255098540210) (lf 135255098540210))) (node (node (lf 10805813403) (lf 981901273039798283) (lf 10805813403) (lf 10805813403)) (node (lf 15235342531) (lf 9150539925943575281722) (lf 15235342531) (lf 15235342531)) (node (lf 6241869853) (lf 972891874627551240) (lf 6241869853) (lf 6241869853)) (node (lf 3244301) (lf 8191210143922015158310) (lf 3244301) (lf 3244301))) (node (node (lf 11611185285) (lf 837755298369716252) (lf 11611185285) (lf 11611185285)) (node (lf 48933166948361) (lf 119860189937736) (lf 48933166948361) (lf 48933166948361)) (node (lf 1859683) (lf 7453367388276404027404) (lf 1859683) (lf 1859683)) (node (lf 3490121) (lf 972886383511928902) (lf 3490121) (lf 3490121)))) (node (node (node (lf 1663115) (lf 109960223064075) (lf 1663115) (lf 1663115)) (node (lf 12819226795) (lf 1008900880973955116) (lf 12819226795) (lf 12819226795)) (node (lf 16040714443) (lf 855780694075883568) (lf 16040714443) (lf 16040714443)) (node (lf 1117020816129425608) (lf 7010555466210603302938) (lf 1117020816129425608) (lf 1117020816129425608))) (node (node (lf 14295474323) (lf 981886982677020730) (lf 14295474323) (lf 14295474323)) (node (lf 11584834534455804051482) (lf 8265060179407863906358) (lf 11584834534455804051482) (lf 11584834534455804051482)) (node (lf 66526426882133) (lf 882796790993436680) (lf 66526426882133) (lf 66526426882133)) (node (lf 16712130743) (lf 8560054952304818077732) (lf 16712130743) (lf 16712130743))) (node (node (lf 4228112407) (lf 1008926169741606923) (lf 4228112407) (lf 4228112407)) (node (lf 125907840311491) (lf 13422362688) (lf 125907840311491) (lf 125907840311491)) (node (lf 14832738461) (lf 5903651734897633214476) (lf 14832738461) (lf 14832738461)) (node (lf 3277083) (lf 7969786166841337839658) (lf 3277083) (lf 3277083))) (node (node (lf 3288653861) (lf 1116978477548437532) (lf 3288653861) (lf 3288653861)) (node (lf 128107668971721) (lf 1035940071327055948) (lf 128107668971721) (lf 128107668971721)) (node (lf 107598678076773038304280644) (lf 6125039690877872898070) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (node (lf 3391829) (lf 1071978769453793374) (lf 3391829) (lf 3391829))))) (node (node (node (node (lf 1138821) (lf 3440993) (lf 7969885260326791331908) (lf 1138821)) (node (lf 12550774955) (lf 8486457122796149047324) (lf 12550774955) (lf 12550774955)) (node (lf 44535388921925) (lf 14227783764) (lf 44535388921925) (lf 44535388921925)) (node (lf 57731273252903) (lf 7453250300183650320406) (lf 57731273252903) (lf 57731273252903))) (node (node (lf 1302673) (lf 900814492534374444) (lf 1302673) (lf 1302673)) (node (lf 1532083) (lf 981879282807259180) (lf 1532083) (lf 1532083)) (node (lf 941365585509941392) (lf 855766396733407240) (lf 941365585509941392) (lf 941365585509941392)) (node (lf 1941733) (lf 828759099197227040) (lf 1941733) (lf 1941733))) (node (node (lf 5972877321) (lf 1105984) (lf 5972877321) (lf 5972877321)) (node (lf 4362592303) (lf 9150611981338590085174) (lf 4362592303) (lf 4362592303)) (node (lf 1117015867454554312) (lf 104465953177608) (lf 1117015867454554312) (lf 1117015867454554312)) (node (lf 1153058410315055288) (lf 8560226089090658467876) (lf 1153058410315055288) (lf 1153058410315055288))) (node (node (lf 6510092321) (lf 16644137080) (lf 6510092321) (lf 6510092321)) (node (lf 56630687948871) (lf 136347495612480) (lf 56630687948871) (lf 56630687948871)) (node (lf 53332690018337) (lf 6494001588452941152268) (lf 53332690018337) (lf 53332690018337)) (node (lf 3522861) (lf 7305793455477668479024) (lf 3522861) (lf 3522861)))) (node (node (node (lf 4630585349) (lf 3309935) (lf 8560289158177139441734) (lf 4630585349)) (node (lf 97318390292621) (lf 9150593952646429409308) (lf 97318390292621) (lf 97318390292621)) (node (lf 121510062301381) (lf 1026943867054456918) (lf 121510062301381) (lf 121510062301381)) (node (lf 135805726941383) (lf 7453340372176197894166) (lf 135805726941383) (lf 135805726941383))) (node (node (lf 3288473613) (lf 11543085067) (lf 3288473613) (lf 3288473613)) (node (lf 11437512784544503578662) (lf 9150611975841031946284) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 51132995625029) (lf 972862187813158920) (lf 51132995625029) (lf 51132995625029)) (node (lf 974931) (lf 8191210140623480274976) (lf 974931) (lf 974931))) (node (node (lf 8043492070650799079562) (lf 954875280248963148) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 1441187618913386528) (lf 918836584336949306) (lf 1441187618913386528) (lf 1441187618913386528)) (node (lf 122610245066907) (lf 891820483057057800) (lf 122610245066907) (lf 122610245066907)) (node (lf 17249018081) (lf 8781442903887011250214) (lf 17249018081) (lf 17249018081))) (node (node (lf 15235063971) (lf 7527091322972686172188) (lf 15235063971) (lf 15235063971)) (node (lf 57729259987013) (lf 112163608428616) (lf 57729259987013) (lf 57729259987013)) (node (lf 123709890961569) (lf 7969786150348663422988) (lf 123709890961569) (lf 123709890961569)) (node (lf 3473729) (lf 972881985465417790) (lf 3473729) (lf 3473729)))) (node (node (node (lf 1368199) (lf 3391869) (lf 1368199) (lf 1368199)) (node (lf 7449485359) (lf 7527109346167288709164) (lf 7449485359) (lf 7449485359)) (node (lf 7449747535) (lf 125359358771296) (lf 7449747535) (lf 7449747535)) (node (lf 7047274569) (lf 6051252716781923729434) (lf 7047274569) (lf 7047274569))) (node (node (lf 3422740499) (lf 12214255623) (lf 3422740499) (lf 3422740499)) (node (lf 7010591510958326464662) (lf 954863182198341686) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 990910679573217476) (lf 101166075904008) (lf 990910679573217476) (lf 990910679573217476)) (node (lf 2023543) (lf 8560262115688654241824) (lf 2023543) (lf 2023543))) (node (node (lf 10805813389) (lf 1026937272601968724) (lf 10805813389) (lf 10805813389)) (node (lf 1613893) (lf 8265123232001670463546) (lf 1613893) (lf 1613893)) (node (lf 6241820749) (lf 999917870841004040) (lf 6241820749) (lf 6241820749)) (node (lf 3211535) (lf 7674728331454972461094) (lf 3211535) (lf 3211535))) (node (node (lf 1026915284114751620) (lf 8486340029205837201436) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 57729796874249) (lf 125357748158536) (lf 57729796874249) (lf 57729796874249)) (node (lf 15504023779) (lf 8781541968785162420236) (lf 15504023779) (lf 15504023779)) (node (lf 3342667) (lf 936859785516154954) (lf 3342667) (lf 3342667)))) (node (node (node (lf 81000833945388945089052676) (lf 837755296490422283) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 16040583343) (lf 109962706092076) (lf 16040583343) (lf 16040583343)) (node (lf 8781650092566125297862) (lf 747674506507681800) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 16040960203) (lf 1044936278955327514) (lf 16040960203) (lf 16040960203))) (node (node (lf 1745053) (lf 12482723851) (lf 1745053) (lf 1745053)) (node (lf 105015911211163) (lf 8412670160794827784246) (lf 105015911211163) (lf 105015911211163)) (node (lf 5973401673) (lf 999890383049900040) (lf 5973401673) (lf 5973401673)) (node (lf 13872496543863466164312) (lf 7453277329477995986980) (lf 13872496543863466164312) (lf 13872496543863466164312))) (node (node (lf 10805829783) (lf 1035947770123173978) (lf 10805829783) (lf 10805829783)) (node (lf 112713432342661) (lf 981896874993221696) (lf 112713432342661) (lf 112713432342661)) (node (lf 6510338139) (lf 7010456379322219577356) (lf 6510338139) (lf 6510338139)) (node (lf 3440925) (lf 8560145027595900534826) (lf 3440925) (lf 3440925))) (node (node (lf 7046832167) (lf 8265042150715703230492) (lf 7046832167) (lf 7046832167)) (node (lf 1044953874296258756) (lf 8412697194487219961932) (lf 1044953874296258756) (lf 1044953874296258756)) (node (lf 107598678076773038304034852) (lf 7969714098252183502870) (lf 107598678076773038304034852) (lf 107598678076773038304034852)) (node (lf 3539285) (lf 8191237178713918963774) (lf 3539285) (lf 3539285))))) (node (node (node (node (lf 1138823) (lf 3375461) (lf 8191291225207982391364) (lf 1138823)) (node (lf 6862972516324592599178) (lf 1026906483659030556) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 44535388872717) (lf 8486484175180238897236) (lf 44535388872717) (lf 44535388872717)) (node (lf 108203214755541699262988326) (lf 7969786155846221561878) (lf 108203214755541699262988326) (lf 108203214755541699262988326))) (node (node (lf 1433739) (lf 954857688062918700) (lf 1433739) (lf 1433739)) (node (lf 12282388643) (lf 11543429164) (lf 12282388643) (lf 12282388643)) (node (lf 1728595) (lf 972859988789870600) (lf 1728595) (lf 1728595)) (node (lf 15906676909) (lf 7969786161343779700768) (lf 15906676909) (lf 15906676909))) (node (node (lf 1269787) (lf 918844280247222283) (lf 1269787) (lf 1269787)) (node (lf 105015911309471) (lf 918836583665762362) (lf 105015911309471) (lf 105015911309471)) (node (lf 136354476007624) (lf 114361557975048) (lf 136354476007624) (lf 136354476007624)) (node (lf 892989) (lf 8781695104366632828964) (lf 892989) (lf 892989))) (node (node (lf 88521290514576) (lf 7379472334386467536924) (lf 88521290514576) (lf 88521290514576)) (node (lf 98531217821735768159698950) (lf 1117012562409111616) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 12986944728738600517664) (lf 8560036924712169029644) (lf 12986944728738600517664) (lf 12986944728738600517664)) (node (lf 3473719) (lf 7969885249331675054128) (lf 3473719) (lf 3473719)))) (node (node (node (lf 1155205) (lf 3391859) (lf 8560262142076933308496) (lf 1155205)) (node (lf 97318390243469) (lf 126454307012636) (lf 97318390243469) (lf 97318390243469)) (node (lf 130306155323533) (lf 1117018059967332438) (lf 130306155323533) (lf 130306155323533)) (node (lf 9076870068535266394310) (lf 7305793441184017317910) (lf 9076870068535266394310) (lf 9076870068535266394310))) (node (node (lf 5435957257) (lf 100059853537291) (lf 5435957257) (lf 5435957257)) (node (lf 101717107957927) (lf 7379535399074901999670) (lf 101717107957927) (lf 101717107957927)) (node (lf 12544308436063486623812) (lf 101165807435784) (lf 12544308436063486623812) (lf 12544308436063486623812)) (node (lf 679987) (lf 7969876233336327274528) (lf 679987) (lf 679987))) (node (node (lf 1286173) (lf 981896878281670732) (lf 1286173) (lf 1286173)) (node (lf 5033746499) (lf 112162668904506) (lf 5033746499) (lf 5033746499)) (node (lf 999920078253867162) (lf 1044942872669356040) (lf 999920078253867162) (lf 999920078253867162)) (node (lf 3326211) (lf 909828290939273254) (lf 3326211) (lf 3326211))) (node (node (lf 12013887651) (lf 8412535038512355262492) (lf 12013887651) (lf 12013887651)) (node (lf 44535120453641) (lf 8412670170690432434248) (lf 44535120453641) (lf 44535120453641)) (node (lf 141302345441441) (lf 891813890684928012) (lf 141302345441441) (lf 141302345441441)) (node (lf 3178821) (lf 891820490707484740) (lf 3178821) (lf 3178821)))) (node (node (node (lf 1138699) (lf 3506557) (lf 1138699) (lf 1138699)) (node (lf 4228243495) (lf 8412553061706957799468) (lf 4228243495) (lf 4228243495)) (node (lf 7449731143) (lf 126459138850916) (lf 7449731143) (lf 7449731143)) (node (lf 8121032777) (lf 6493992588950267789338) (lf 8121032777) (lf 8121032777))) (node (node (lf 1466515) (lf 102258876825611) (lf 1466515) (lf 1466515)) (node (lf 9076653869361651826838) (lf 1026920777310011446) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 52232641470535) (lf 936838887815544840) (lf 52232641470535) (lf 52232641470535)) (node (lf 8121147447) (lf 7010510435711887654948) (lf 8121147447) (lf 8121147447))) (node (node (lf 1302559) (lf 119852807929867) (lf 1302559) (lf 1302559)) (node (lf 55531042086981) (lf 125356808634426) (lf 55531042086981) (lf 55531042086981)) (node (lf 14832853205) (lf 6051207673089068548108) (lf 14832853205) (lf 14832853205)) (node (lf 3326223) (lf 8191246172719034187814) (lf 3326223) (lf 3326223))) (node (node (lf 100617059360931) (lf 918820090991345692) (lf 100617059360931) (lf 100617059360931)) (node (lf 119310502125765) (lf 8043735291414593568844) (lf 119310502125765) (lf 119310502125765)) (node (lf 1892579) (lf 8781559983183671934988) (lf 1892579) (lf 1892579)) (node (lf 3539277) (lf 972891881070067792) (lf 3539277) (lf 3539277)))) (node (node (node (lf 95118293049477) (lf 954848892238331932) (lf 95118293049477) (lf 95118293049477)) (node (lf 4362477613) (lf 8043699245025388494892) (lf 4362477613) (lf 4362477613)) (node (lf 12396576851988690042896) (lf 882782497342062600) (lf 12396576851988690042896) (lf 12396576851988690042896)) (node (lf 16040878251) (lf 7010501426313609642016) (lf 16040878251) (lf 16040878251))) (node (node (lf 5838659603) (lf 112155286831115) (lf 5838659603) (lf 5838659603)) (node (lf 102816283967642) (lf 1008906378532274230) (lf 102816283967642) (lf 102816283967642)) (node (lf 6510288981) (lf 891806189405683720) (lf 6510288981) (lf 6510288981)) (node (lf 141303956300009) (lf 8781442902787499622436) (lf 141303956300009) (lf 141303956300009))) (node (node (lf 12819095707) (lf 1026943869671735392) (lf 12819095707) (lf 12819095707)) (node (lf 125908377247941) (lf 13690830912) (lf 125908377247941) (lf 125908377247941)) (node (lf 105784551419033653416149022) (lf 6272613637970259607564) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (node (lf 3277089) (lf 891813893100847152) (lf 3277089) (lf 3277089))) (node (node (lf 7046733833) (lf 9150485866255372320796) (lf 7046733833) (lf 7046733833)) (node (lf 99739700883462732043010058) (lf 8412724216084984234060) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 130307766132933) (lf 6272631657866327261206) (lf 130307766132933) (lf 130307766132933)) (node (lf 3490135) (lf 8191246185913173721150) (lf 3490135) (lf 3490135))))) (node (node (node (node (lf 1335435) (lf 3506533) (lf 8560289157077627813956) (lf 1335435)) (node (lf 24741897609229) (lf 8265123215508996046876) (lf 24741897609229) (lf 24741897609229)) (node (lf 114912724082885) (lf 123159530176596) (lf 114912724082885) (lf 114912724082885)) (node (lf 128108608643239) (lf 882806692101259286) (lf 128108608643239) (lf 128108608643239))) (node (node (lf 1695879) (lf 94563771711499) (lf 1695879) (lf 1695879)) (node (lf 12416606373) (lf 8486484153190006341676) (lf 12416606373) (lf 12416606373)) (node (lf 5839151171) (lf 738675003700232200) (lf 5839151171) (lf 5839151171)) (node (lf 7449927727) (lf 882806692772347936) (lf 7449927727) (lf 7449927727))) (node (node (lf 102815008792731) (lf 1008916276754251848) (lf 102815008792731) (lf 102815008792731)) (node (lf 105015844126878) (lf 1008908577555349562) (lf 105015844126878) (lf 105015844126878)) (node (lf 12765570287955625001034) (lf 130854232637448) (lf 12765570287955625001034) (lf 12765570287955625001034)) (node (lf 2105565) (lf 7453250308979743342630) (lf 2105565) (lf 2105565))) (node (node (lf 123156108116112) (lf 8043555121041219354652) (lf 123156108116112) (lf 123156108116112)) (node (lf 927851487757353094) (lf 1117015860944044096) (lf 927851487757353094) (lf 927851487757353094)) (node (lf 123710025212113) (lf 7305676342096147333132) (lf 123710025212113) (lf 123710025212113)) (node (lf 3440955) (lf 8191327243009885143088) (lf 3440955) (lf 3440955)))) (node (node (node (lf 1613957) (lf 3424633) (lf 1613957) (lf 1613957)) (node (lf 1062946280693907620) (lf 7379517379178834346028) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 8707800064226900869260) (lf 8412724223781565628506) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 9076870068535266164902) (lf 7969885235038023893014) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 10805715085) (lf 100064618528822) (lf 10805715085) (lf 10805715085)) (node (lf 135802505339063) (lf 8043618185729653817398) (lf 135802505339063) (lf 135802505339063)) (node (lf 119311307530437) (lf 909815090625380360) (lf 119311307530437) (lf 119311307530437)) (node (lf 2023603) (lf 7674737335355692335136) (lf 2023603) (lf 2023603))) (node (node (lf 10478020867438799962124) (lf 13691314252) (lf 10478020867438799962124) (lf 10478020867438799962124)) (node (lf 14161584323) (lf 8265096210403906191418) (lf 14161584323) (lf 14161584323)) (node (lf 1810525) (lf 999907975236206600) (lf 1810525) (lf 1810525)) (node (lf 3547567) (lf 1044936279760633894) (lf 3547567) (lf 3547567))) (node (node (lf 6778363941) (lf 837755296893321244) (lf 6778363941) (lf 6778363941)) (node (lf 48933703852101) (lf 1008916274136924232) (lf 48933703852101) (lf 48933703852101)) (node (lf 9445746397716005191840) (lf 1044936278015803404) (lf 9445746397716005191840) (lf 9445746397716005191840)) (node (lf 3211591) (lf 1044942878038360132) (lf 3211591) (lf 3211591)))) (node (node (node (lf 614411) (lf 3408255) (lf 614411) (lf 614411)) (node (lf 11879702695) (lf 918828887084367916) (lf 11879702695) (lf 11879702695)) (node (lf 14966989007) (lf 792710508083281932) (lf 14966989007) (lf 14966989007)) (node (lf 136904835899593) (lf 7305658335394219212826) (lf 136904835899593) (lf 136904835899593))) (node (node (lf 14161207443) (lf 954865381221548043) (lf 14161207443) (lf 14161207443)) (node (lf 1531963) (lf 900819986804178998) (lf 1531963) (lf 1531963)) (node (lf 103367511432038939215151126) (lf 1071946878649925640) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 7986798679) (lf 8191102056431446442020) (lf 7986798679) (lf 7986798679))) (node (node (lf 6375612447) (lf 126452897726550) (lf 6375612447) (lf 6375612447)) (node (lf 112713432342723) (lf 954873077803057216) (lf 112713432342723) (lf 112713432342723)) (node (lf 15101305037) (lf 7010438364923710062604) (lf 15101305037) (lf 15101305037)) (node (lf 3326231) (lf 8560262118987189125158) (lf 3326231) (lf 3326231))) (node (node (lf 1035923583015338118) (lf 1008892084880932892) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 128107668906183) (lf 116561923440716) (lf 128107668906183) (lf 128107668906183)) (node (lf 1859747) (lf 7010456384819777716246) (lf 1859747) (lf 1859747)) (node (lf 3260753) (lf 999917876880851032) (lf 3260753) (lf 3260753)))) (node (node (node (lf 6346382602072256233604) (lf 981870490002604060) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 97318457409680) (lf 112161729380396) (lf 97318457409680) (lf 97318457409680)) (node (lf 123709085573325) (lf 972854491231649800) (lf 123709085573325) (lf 123709085573325)) (node (lf 130857723248810) (lf 8560027928508030550048) (lf 130857723248810) (lf 130857723248810))) (node (node (lf 84023517546408279781031942) (lf 5771886603) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 4094124061) (lf 8412697182392592056374) (lf 4094124061) (lf 4094124061)) (node (lf 6510288969) (lf 882802288551657480) (lf 6510288969) (lf 6510288969)) (node (lf 136905775456441) (lf 1071957877390688292) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 14966841503) (lf 15301640199) (lf 14966841503) (lf 14966841503)) (node (lf 8412670172896167502018) (lf 1008922871206674496) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 1008928926708908190) (lf 7969714092754625363980) (lf 1008928926708908190) (lf 1008928926708908190)) (node (lf 3457321) (lf 999900284157935664) (lf 3457321) (lf 3457321))) (node (node (lf 1333122667527847944) (lf 8265060165114212745244) (lf 1333122667527847944) (lf 1333122667527847944)) (node (lf 120410282221763) (lf 125358016593996) (lf 120410282221763) (lf 120410282221763)) (node (lf 1062977070778040516) (lf 6494001593950499291158) (lf 1062977070778040516) (lf 1062977070778040516)) (node (lf 3440987) (lf 8191291221909447508030) (lf 3440987) (lf 3440987)))))))
set_option maxRecDepth 524288 in
private def p34265 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x13c0f241e1809e07820efc04f03bd078e02781e2842f019410b507980ca41e21d0c05107410426026810881030184040407f80c201fa042c0610109040e0268102a0b7018c82d412f80c604ba096c063025904ce0318132874701441d143a580a20e92853c343214d410e0279042a31f1a54391518d82de041a082c04d0209462e2ee8028a3131cc4391478d90661e328c3c04d01a604128c2c0bf032d460e34c823ea3031a6421d517f8b5e45f62db8722874f01441d3517b82e6161a8bcc693048145de063848e8f4b201c3d25175957e0c2c56951738ae22a3a3e7c7a70f9d45c602c80af044200c4036516f81aa00a28b6c16f014d45ae0d481ce8ef3023c0498586840b1de4102516988d219023a9c30b158d02263a98088a237446c038516793560c344df515384c60a0a3a6c0890e9a21248a9413580c604d28b2c04500be44648aa474f81121f2c3a751638d920c72425c7bf0f97212c3e5516180ca0974053515f878611d28aec2ab1165456e22f8586a2b3024c1415157805601c28aac449008a0cdc1db8392a2a71f6423b5151a23601b23abc7570111453e2658518a29b023c8a5c0a104fd42462c89090906f1d3404446b990a220dc35c4abd861a2af28a4c08f01420a0a3c3c8070f0d451e026817d02051ee641c87b88f8b1e9c3e2511ba23602228a2c74f01111d9617180890eca046a848c08908f642443a65143a2620cba8a0c541093a15b42905107809e441a89fc17704c20c7a89ed12903f61dfc42151298d9244a289dc30104ee0cba89cc2fb06160ca289bc85f0f3b21443ce51358fc61e9c3a55133818208dc13d511f80c2030411b911ea26320fc3d647398e721f8a897c25f03b944b6378871b107a2144427477f90661dfa379c6c9093613f42a186f28e7b1cf43f6510784be441a895c4950b2d44a636886f0a1d3217c3fec8510ff904d606a8134907f210441f47558eaa02223fbc7f71026218a3f3c8510fcd1e6e19490e90f35449e36d85710e5544963229076a2230a2418882e6a20302fc8884aa3a2022a8a885c461014d1e0e047809522151dee101877981121dec3c142bd90721de2083c04d020d0406026817b057a04023adc04701121d6c07f512390ba1e6a3a2c84b0e89448642d872aa0f71b2486f885b8e3641ec42d48358bd21ae441a8816a23f00e403f511d90961e0a88dc74d10921d0a88cc7c50e73022439c87568ea31d44044511781120e4c3a887c190721f0288ac33709b60e5a889c06708b6029a3adc75b10721d42888c061029e442a3b3c82d0ecd1ef642487bc8ecb1d943bdc84b0e9d04c603181308203034c080475d8eba20b43bd483590ba20d2887c0c104fd443603180db0269442e01b807ea213013c135910783520772882c04f04d606a40ef51038da21ca483086eea20315d454c506580c604d218ec6d120c90c6e18e80a1063543fe051831ea1fb0dac3ccc563099d1cfe39f8798a1f706cc0da86c6a1f303f40e98e06a1ef142c87ac65d0e151bce25a87ed0de61cf639e8844a1e715340c48596a1e304640a0474190761d0442d90df8da21caa39dc83f0e761eb419450db82fe437c18f45998e36166486d884ea1df1b9c16d870ea1db204439e87b1065543ae0d68028a1d31d043d450e78f521d0442d90e2a1cb06ac01c81cea1c71b7439550e18f521e4642e8790a1bf02942c250dd8fce436e428880ca1b31b2437950d78ab21c8a86ac0fd05611dbe3b787e990821fa23fdc7fb10ba1daa869c03d039d1e8640188130f41434642e87faa19f1cec3ca82b0a19b1374865c7e50fe321743f850c98ace01d40ca8154a18f1b8c27690c581fa137a861c267042d4306284872f0e1542fe3488559080610ea407c595092b20fc420880e8917122c0498494a17b17fc39084cea1771b7418682aea17300440128380a11b0d0c84650b5a16a351c1da8d3ca16f1cbc38950b5a166352c1dc8d3aa1670f2c1d98d40873f01441cf47c38f8620b43ae50b18c3a189c36350af851e0a9a856c099013e00a2855c6cb0bde42a638d881b1082214a0d6c1ad035e1b1a853c05108c60e7a852c0510e161b941d350a381b212aa850c55f0881427e3728710a13b15bc2cc509b81a603ca0cfc55f0889066e0cf808f033542662868712a12f1a6439150958cd6199437286c6a1270314141509190921f62847c2630d4d423603384630815422e2dc85b10e4542262d3859f0e45421e033833d210d160622e805107aa0cec1d0457d8b02028c2be5087883e116c20550858e360ca442788510f55420e0e681c5005142062b38722a0ff147c83ec71b0ff641ee42e884ca0f306c410b50778d921bc42f4883d1033214440c5075844a41ce38d878d10662152838c69920df157c391506d8d8a1af40ba817705a541ae2a08520a0d3120424480a6a0cf1b24368863d0c82190c34d90658de2418e39490619076417e42e885aa0bb1b2436a84f10de5416e071812ea0b31b0435e863d0c6e09b40ee5057a0ae307c2738c30a0af13ac27a8c0ea0ab1b2436b86f2a0a34144829c2fb06062742828c9e505fe2c92827cb8306022a2a826c303060a29b2825c9e50602269a824c4a3094a00a2823c2890612411617d82e4a01340247fb86131e8d410e0d8826503c941062a0856d207f127428f503d83a607ea377c6c90ddd) (ReplayFast.packedGroup 6 0x16140478490a57716942c252b98192124295bc0c504f50e563098394a56b07e479f52b382ee0bbc09652b182e2029a957c55f08521c8a956c0c502e6029a955c46b07494aa612e822d254f06ac10b52a5804a4a2c82480f2a54719445e952a18c9619145e74e4586020caa49dc04123592456722891506aa24ea722c35706a22482721d0e90a411ac634286910815002e3e7800a8567390c722860d1c090ab615686b105654a7e28e83f682370584066811aa53b0984190529b9022215294cc06504ce029a94bd08d252b1a4433f529384d60772948c43724c94a3e0709064a51b0104014528b8bb24a2637486c6a50f09240d2821b04054a160ba80db02110e262318388a1870bbc861428584020bc211cc2390182020a13ec285012209f2941c31120aa41843955281a0be1c9a93fc1d31e6127164e28303163149f62e485e89047126427184b4902f208c40b5277893249da41ac5c9106949ee2cb92799022218a93bc4e3224e12d493ac7e910c149ce2ae84cea4e31b44379526f81aa04b2929c68924a549b626786c10bfd49ae25090fca4d3099c19052678942133a927c2fb249d0e261a183a086ff0dfc00a8388a4cb030c04152638d861812930c7ed10a9497e2df845b22ed49763978722a4b715bc2a08596a4b3049c8ca52578fce20642f386b3096549562a7925386ae106a928c5750a4d493e18582e8a497156436885d1080614d4925867ca49b15c42758596a4971a6c2b58726a4930ddc3025247851e491610782f6a487174433e5241860e0bca91fc559080614d291ec55b024e14da85ec371217948ee2ea80288a4715bc29152398fda211486c52378ffe48d63f484b4a4671b4486c523184ce0c7a917c18f0b3548b62ea85d30051485e2a69216a457128429a52138a86484a914d1310655489e0ca8193014d48963438722a447448c3b55221841e19fa90fc20f05e14876107921b851e0bc290cc1bf0451485e02d8059060606340a15141a2821ffc90ac83f21b1484e24d8524a423018405f80a6a41f156429d43d786760f5c1cf4e71807602026f2cde502c2483a6f2cde51bbe05a47384de582ce058c0b58de4a41f05940b18e32a41b1d143df4837808e136c41b87c301fd1e962eb867c8627093419387550f4a0c4a905c0af082a00cc4244f939f263e5c1e38f8e9f270ec41dd8f92a41305d406d812ca40f1a6422145c38a5e416a2dec5c30e3e16f2902c0d502da051c0965203816200cc20b8070a3531a3c8d45201825a04c40718534a3ff029424751fd8b661c8a8fdc171033947e606991f782f6040a8fac17f0b0947ce349827ea317177c8c551f188be16128f7c0d3020547b628d8586a3d71594391514781a6451a8f4c2610501479e1a383450d8d4796880814f0472478a102c05d04a608143ab80090f8a0e423b2c05d04a61d92102c05d04a60b8c10251e3a116066a8f0c26123b1477e1a08380a3bb126c28f51db851a0a9a8ecc0c90505475e23483a6a3ab11343e451d381820a0a8e8c5a90339473e3488682a39b438419451cb8ba217fa8e4c5410e6d45b6026916ca38f00dc03f51c58142065a8e1c26121254706062848ea37f158c39151bd863e0c848ddc29505ed46e60de8242a36f098414151b581e6035c15351b38d4e46c62eb8682a35f0ccc1c851ad86820e128d5c46d233146a62e88682a34f175c31e51a588d20e7a8d1c41700dd468622e839ea33f188c1d3429f853e1b1a21ac091011e0c7a11dc23b0e45054e0618153086a02028cec33b0701466e0138382835b06b40e7519984de1a9a3bac7750321465e19d83a6a32b0a3c17b519388d60cec1d0519188ba0e9a8c2c693047d45963d9871aa2bf05c40cb515784de0c7a88dc33b07b20e1288ac6910e4542d62fd8384a16705ec083504d818610cc041504b86760e1242ec71b0f660caa1a0c341067e1b1a42cc1650f91215e137832090a321544088594909f1c2433442d7829e4612167c2cf0d7e0b5a424c059223521062289164907302dc8af483788a64452419c643216920c602c9156905f0f3485945eb8d9617aa2f6c6cb0bd9046e02d811a80e30164038420380ba080a08ec05b02390e4e025839280db016403643f980be0fe21c8c04b07210e5e0258396872b012c1ca41d58092075207fc04701fd0fde02f83f680df016403744b78d9a12da25dc6cd097512e636684b8896b1b3425a46f18d921bc237ac6c90de912ce36684b2905b413482545ef8d9617ba2f3c6cb0bcd17a636585e8904f210441347f590821fd23cac8410f291df6420877c8ec321043b0481b9082206a409c851109d1f4642887d08f1721443c5476d90a21db239ac8390e691f2642488368e67212439947b590921f223d9c7b50f651e8e3da87a28f1f1ed43c747818f6a1e023b9c7b50ee51d8e3da87629023204c40848039026200a3f6c8130fd91f5640987d48f8f204c3e3477190261dc2414c83310511f4e41987d2903b20cc40e482390ba208a3d3c7a7106120263d388088fc71e9c3f147bb8f4e1eea403c807105d1dde41687768e37216438d485590ae1c6a427c84f0e352136426871a90a7215438d473790a61c6a005c73700151cd639a800a8e671ccc005512f809e44ba87bc6e521ed430e03290c28817019c205408780c2021a041c0610105077602781dc83cb)) (q (ReplayFast.packedGroup 6 0x4e543718499264a12da6f8c09f013601346f848b5813602340ce809f009a22d46f8c5851be13266743804d0136027c2c28c989d0f4ebc07e88fd12b23a1c9cd53af813602340ce809f116a161466248b5a07622d29d4c09b1196027c2c293a8a6371a2c98d53ada07622e29d5c3b707863eda906d20d00dd4ea602893a9205e0f3c69f53a9876e0ed46a953a78d2e1c8a642ce87013602340ce93a7190a0134724810b1d994e9e6428e871a9d40c60288d4f076e40aa6f3c499096532166f38c8503da04440879030a0771b9c16d9380a063026c046819d013a01341418de8990b379c465847101360234028804d20620b6c0ce903b192632141d9859311e625e432e83f0a077026c046819d1bce027481d810d054a32c40f382831969379e04d808d009e01340ce8de7191204346594de7809e013408781111bcd37d626a8df49db33b640f98f269e53014402783b3079a33a276dc04f19d63b6c0f98f28a74b079c0f48d0691973a1c46553a3860e0b6273dcdfb19b2042c73d5393809e01346768e859c0e042c7424e19809e0134664810f1be9232e4658e19206a4e4c9ce804f1eba02740f693a1a3b23e7a70cc8cb272601349d08e47273a01340278e09013a07b48ec8e1892f3231c0e98978a74301449c984d5204a232c9ce804f00a23d5c04e81ed1f3347647cc539d80a201346a78c9909aa34fa9c9c959272623f49cdc09b011a063c0ce8cc4a727256447e939301360234026818f033a37c29c9c8cb11fa256404d808d033a063c0878ecca7173d7426a8e08a62b257c0e988bea077027c04d804d206240ec08785851c4940ee04f809b0b0a3f7a818c09f0136161468d4f639a32043464648cb9d0e232a3aec1d50eba03fa743c09f01361612726c10b1d49232e46593a11196027c04687091d0e39342498d489c9b3934085938a9c9b01440268e4d1c8237c41de88f29d0f026c046819c9197026c04f8585274601347b18e8727364e74465931512bd3a1e04d809f0b0a4e8c743804d206232640f88e4ca063026c04f8585274640c46a9809b013e1614743809d011a0a0c9c9503181360234085819d27153a1e04d808d009e01346778e09021606747434f63813e0274028804f0c121a9c8188f611eae182c7b15031a07640bc3069030a077183c309903aa7471c241f38fd8a7434dcc7ec539f9f92184c7f3539d80a2013c37291a6a737027404d804f009a0b3c37382d5052a0c7a9ccc30d21c64e5e19493758f66219245ac8c7031e22d248fd375218d23ce48f818f11e54e564ac818f11f94e4e0f581ef054a33329c8ccb303de32d29c7c09d011a0a0a9c6c1f103f23a029c5c04f1d0e33140f88ed0a71308b413d49498ab61c8a47cc949031e23e29c3cedb03e2335a9c2c051009a3884689810b1d414e0e66781e719f53ba60f681e91dd1498e34b81c924c60a9a9c0c04f009a0a3416a537f83d2352a9bec5cf0c794dee0288d1303d23bea9bcc0511a264dde0f68f76a6eb1fc44055373813e02342495371a196431a9b7c6c10d8a06ea9b6c29505e54dae0ba8102a6d30ccc1d68390a6cf159426743a188d60e829b2c5d70d094d8e74d81ed1d114d86051809303394d7e35187858bae18da0d2c42b067a102a018c03104aa069410f87350f0a080a297c52f20c94d7687d81dca6b7011c0b48754a6b30d2c3635357811a022c19e803f00514d5601f8383070e132c1f8478984061e243d386a0a5db4bb43505353831e4d4691486f4a69f1fa43d6534d826a05529a5d22726894d2602781df003e029a9a3c83d1032179a3fdc7fb028546461f7919107e543f628590fca68b15842e0534382e24a6293bc54924ed4d06390933f82aa00dc041533d8806110a98fc5cf263d4cee03588530fa6107299cc5410ade147a99bc69900fa090299ac36306ea00a2999c68b060206fc13b822aa6630c34722532f8076021a8d8c06700ca46c2996cfc11a3e0ec47e6532b99c63ccc1d88f34a653384479182ab1ee54c9e7b58dbf043a3e02992c7e50fe2137a991c099012e019c03286bb0dca4c02990c55125bd4c7e32d85fea63b180436182a6a63706fc2f7531980ce01943408099012e019c03291b2a62f019c031855b0a714c5607e8e24a62702640458492a623025c987c01f03b94c3604c809500ce018c35e85850a794a6e94d8596a617120c2e252f580ce01948d480610042003c34892f4a6131b0c0e782a6a60f1fb425953058a9e4baa981c56708814c063538684a5ff1a6c39452fd80ce01948d452fb90264be641e86f4a5ef1f9c25a52f5888611042418384a5e71c6c3d19110a59f01840328697259d4bc628384cea5df139c97552ed900e1d5218ec6c906220c72975d2150e6d36ae10f821b1b554ba604c809500ce018c2c285389b0f361c10e8eeaa5cf1cdc972c83f24654b8e27b92e1893612d296dc06700c6155c96d50d58dc6435296fc49909d212d296ec01d001e03ca96dc4a10a754b663908154a5af03d4158461b8c361b1a96ac853103a179a969c24125a3025c0458282a59f072412152cda3661a0242dc85b0e514b2636b92c8a5971e743c950cfa19e2182964c2b121b24b1e39f8846a58b15bc29052c3803a02540845235a46a1cda930d261096506e613281b103bd06de0db81b90d8d4b063fe880d0b2d4afe0d481dea57b) (q (ReplayFast.packedGroup 6 0xedc1dd8d490b4e4e3c7cd4d49a74240d267cc04f19f20edc1dd81ed1eba169c7ac4cf980a2013c0f68f570b4e3c1a497c2a51e15184600580510c2224bc67c8f07054a334c9c786e2909308846a4884899f324bc67c82a51a8b351466c4d4981f622726a2c04f19da4e3c0f38d0699f324bc02783b319d60a9466b938f03ce3412656c7412251326600d800d1c75317600d800d099a157c1c0492f80a2344c68c83b31a2d18461d4809f011a184424748859a820eb469b46118c7e002c30885a70b3e4452371c1e71a0118469ce89608b3b006c006842f099a0e020d1c72301ef10c4247400b8c7e0ea400585ad01a316cc067c09f011a44542474031899600c2005cc990016346c152938f0dc5002e31f8c99019e18441d4859d0b46002c1d5801b001a03447238d10806300c485a40d18e4600c469b8709006b1a3c335403189963ad2005c63f0b46167439180cf193218fc68b86111a961c241d48e37019e326431f8d170c22352c44284cb1a660ccc0268c95009e33ac0468043001a034428d80ef054a020466b8c7d006a068c02c800b1a8a14c4656866f0cea03346a6803119f1002e02c83330086114420a893307ee03dc0054913824e4db2442c7090752145239ac915125e0d4c4a546118752006c00683b5075e34cc6a484cb07023ad42d190b4819f326431f83a900a2006c0068d3b1a7e168c06783c11c8e34ba067c0cf193201440688d3e893f150c97040d1813e026c2c340cf993201446898d410e1218fc69f85a5197a02ec0268c9302b6013c6748c5d0086390424f89650da244a441e883b20be1cac39382570556113c3ad8751000e033c06882bd0d7218440ea449f99320144689863f1a7e169465e8d410e120ea428a849f1226061c0778884893f326402884e11a2618fc69f85a5197a350438483a90a2a132c69786d50dde20ec82f87f109ba127c028804f19d21cd412c87268e6b01440268c9301ee014469f8e4101761c9c22787349c83014402f805b1a7214c4654473580a20134649815b009e33a468980430ea20a94669803503461cd264cc63f19320ec41e1834f00a2013475985a10b6a39040858ec29d6701440278eb31ea63b2615281e91e113ae61d48051009e0edc1e78fcb1e6a37c49bd4c99993218fa75ac01b001a0e1434a83809c8f132c71dc38507021a5485a4e39891e38de34a866a99330ea4028804d003600640068c9909960e141c080f30d2a42042db85b30b4638dc0858e41076e391a71bcec9076e3b0a64cc051009a38e41db90111c6e169464c4e399c76405c71c85a502163ad271dc5a10b6a38ec0858eb8a6f30ea428b53738b0a353a940c6ef250220ea31fc63f12f53ca615290309e0f01440278f551e523d4a47ec8fd079a0f3c81648fda0460f44813463f8b1218fc47e83a9013e02340288f07092634ea992c3af1a653c1e99288fd0c7e3c1c1d4809f011a124c1528cd6a64b027c04683a90c7e23f42498d169e0f18fc1d4809f011a124c783514f8b9e180285ac019001a42040794f0791fa3c1c27f8d469e9f184c3538d4c9e0f23f40de83a901f2453c69983af1a963c1c6828f4f206319ac33485cf0c093d3e04e808d0cd61a5c13f4f07809e079c675463f91fa0ea431f8f0720620ec407c914f013e0234027849303d23d3a818c09f011a0144027849303d23d4a783c3a9206223f478383b1054a027c046805109263c22783c63f075203e48a788fd1e0e0a948184f07813e02342498f069e1b17242f3463f8c7e0eec81888fd0752027c046804f09263d6415281e91e1918fe27f88fd0752027c04680510926408a31dc63f0d7618ea818c8fd216a23f41d4809f011a40c402888fd0752027c04683bb09263f1298ac3bb1f9542d61d480f900a2146426593731d65387e70f810b1d3d40c62498fd69d673f14743c3b11f7537c600d800d216923f647e83cd075203e404f809b0a2e16148184c9982163aca642c69b12f31b443934953880619f247ec4ff00a223f469e83a912f1242e34c807d088923f607c83b3076a0eac4c586f5107a1f9c47e89530a9212ea47ec8fd01f20ecc239893f07560edc1d48979121634d24bcc0f90a2d242e1bb866a91fb03e41da83b307560edc1d48d51229e34da479c30b21bd232e19b83f6918f155c39146e3809e33bc66d81e71a1103e604d808d11963214371870901f2231c0ce88f3076e0eac2658d1091e71c249c248c7813a0234028804f118e3cd41419378918f0ea404e808d009e006c00683b70756338c68883850bf60a0c9c14867a756344a07cd03b190a1b8c38480f90cba2344027804d10ce23f448580fd03a63802433c09b011a0674027804d10ce4e540c780fd12f23802433c04f009a3a0c6f580fd262903e604d808d033a3214371870911960144027804d0086219c47988b91d423a0c65b8deb08960aac05b80f901fa3a7442b8ea904b244641ca48b580a2344c1da8d1c8dc732149d486e3116a03f4463850b2759231e37188b501fa32640858c8509c2232c23880510a220fb41a788c71be240ec45d4df1893212dc4acc7e7101a23e2463d03b118d23e62a48596916b3264371810b2752321427088cb08e2014448e89590a160fb44a1834f0a92165c86e84ba8dc74ea404d808d033a321427088cb08e2014445a8df111e6142c1f688f9069e) (ReplayFast.packedGroup 6 0xe52878c645254542d605891a2a13b05cc95d5099893a4942291c5410a4541e62a0909ca0c315749784f978ab63e5a67ac44919e916760bc859c9217159c485502d8abe4bd2812c16f0205408606d936aa0370c34871501782fe215a411c549104520c60558830a0231cbc84c4f9b8d1e490a071c17901c5170e0bc85c282a700dc0a94f9984ca41e27cbc1270a713d760938f598a6e1b1417b4f5788da3bbe13480a699ab3d5c66a81ed1ddd3d5e0f381e91a053d4e39e905c9e9f141c2dd4f4d83520772794c5090e1d3c2e36d87269e13141c25092729e0f19240df868b24f93bf612f81e29db306a40f04ec98ba21a3c30046b18d6219fa75cc6c505a93ad614782f29d67030c04249c5938a0bec17f89d89c8f0bec17f89da9c83032406285bc979b1ba41d148fd876e02b2419c6e90b9e18da016c02d106520be0168d4b105e3542016c02d11f914be5e892a11799038e071852e9c7f06ac0e74e3b894214da71cc17924dd38de2a390f09c2b176c0144e058da24a026f8c33b234133d619a840f07ed0c8e17b83228743188c1d04cf181c614cc83240359db207b401a4ce782de0b5a65dc6910bba100433e4c9982f60c8264ac20f047d324601d807e98fb016c02584d102ca44649b44c798d12179a49fc6d30b924d1c37849338d1241da497c1e7190d21262a1849b09651cee393906121b11ce66788d0b03ce33722e0c73b0de915fe28d857e8b3b14c409745198fce12ca23cc4ab0d8d092e34a908081a31af436282d8819f107c24740ad815a0f0c1e49026815b40341e79012806b07a47764031846601fa005c3a9013e0234005849300aa00c402880351a2634441d58d16806b00c402a803500161464424403580a200d46978d3b0782350201ac95d1a6e0eac6a5400b80aa00c4424800b013a026c028804d0086162467380ad019e00d46978cbd192616d40b48d3b05ae113463c80590162105c8498d01049611e201ac92f075201340688c911976136c2da917d12ba24cc01a8d3681a303442da83af198e1c242d9892f07521c8c2b5873881a30ccc1d58455013e027404d8043192a33040b484db05ae31f48498d0501a21f141cb86091e9d034602c824b015e1d5a067c0ad00aa00c442480511a26344465b83ab0b6a345a056cce700aa00c4424800b075201440af80cf1a26344422a83ab0666345c2d680d1015a326463a40ad8e96027c04680430032016405680330eae095c128848f1a1e33d4206806f026e04e49598ca481a30144689804d191a136c22a809f013a1f141cb86090c261a9c68f40cf80aa00c4424800b07520144497859d1a5e033c6a08df1030615ac068805118f234bc2e08d3b0e3a105c222893e9be31c240c1856b1932170438e8f28993316cc6f88722819f01441e08d3b0b66033a2cec84900620154005859d193137c604f808d086e123a64ac04d19220eac64a495d876a4c9239ac3a90e691ce638e87210e721702499c019001a1c2439785091a6e250c079835506a215844ae918f126532661d4804d19220eac1d78c951932326a673c055006221241d48051009e33a46718ce707560ebc6758cf1193316b42d987090e721c8a45ac5b30b5a1c8a39cc09f011a38e228cc70926f103de2e785fe806321241d4801b001a00c42658380806303dc42483a9099600c223cc73908f100c601887070a29131e39e86f481ef14641d484c71092027c046849301ee47f228cc84909960ea40278c990a32345c79c83bd1fb637c40f48efc8a33002c64c83a9098e21242b583b7116a381428c85c10e06145228cceb50a321c8a64cc05119323f12702c01b001a0e0401885b70a331c0c28c4c9980a23ae468944c787522124263871f1931372e6e58d13078e3eda6e5c3bb075a34426a6c6d521b124be00c800d0ac215740794849a71e002c0268849125e0eec6a68dcb03da385a6e5c00b0b3a24ba6a6c04f009a1674703492f80160144027804d1a9a3d544978e049a9b4e3c4248051009a35340f68e149a9b002c9c780511a9a24bc7cb4d4d83da21226a4c09d01360c8267cc1ed1ef921260058051009a212469e859d192d317668381ef1aa12126424800a92c30ee41e28d2e909301440268849192624be2698960909313444b0463f876e3f5a308c3cd1f89167626d8960887310e480783d1202510e61e383c92059068e1d883bd07764072016c3bb076e0ef481b400b8752027431f800b0c2233e401683b707620eec21c81a30b3a424c2e2459d87520edc1d883bb087233e404f809d011a3534247443998ba406c2cf901483471844016863f001633e40d180cf8752033a0d1c3bb076e013c7ac81ed1f3500b631f800b0c2233e402881a31e0e00b41e68ec91f8900b6783805111fa0ea404e804d0086006c0068fc71c7e408c1e180b7201e317415285c51e1600b439185f721260e0c7cb840d255e1a6421c824b2042372c22488488347184400580510346013c7aa8fc703d224ba07bc09f011a03da0d1c611078e18fc00581a30b3e33e41d4809f013a0234028848f0b3a35247c98d4da12e09fa6a4c051009e07b47a6459d811a0ea404f848f0c7e002c30881a30b3e33e42188722834733e41d4809f011a014481583c7079a4044812859d034533e604e805119f235246a685a71f313536028938f1f2a0f347cb4d49813a)))) (q (q (ReplayFast.packedGroup 6 0x530e1aa8bb0a9830d5432a931aa807126ca0154bf890e11fc05353a389e230ba70ac5d91c29137ea17802881eb1fc482f849d0aea137c39580f5274552f609382f2a97715d492054b9804e073a3fbc6db01fa406c3fb84dea96f1adc2905241907a20ec3fe905f24821482a5ac7e725bd52ce05d874ca6c71b449b152e5a24e4b94430546d860251b28a0c4eb228152c602081ac903f207c19454af85ba42baa56c35706aa2ebaa55c6cd0a86501aa54c30d0651529e16d865d213d5296429878d037e09dca3e9404a9471b6c24e85751c861caaa50c57517c9527e6208543183d50161809404a93706fca4d549d8ad644821e9c65500aa0f4c98d527ba4f61caa192d127064a165aa4dc27704494b062a084ed25824102a4cc30122ca4cc2a4bc03d22d552562b78571185545ce2b79172a92749940aa54918a92150460c548f8a92150460a548d81fa386aa45c3990699207e3d5878b04491f1e3b087ac87a7207c3e383d2a91306fc5325487a3ce0e9a5d9c4ff09da2ecaa42c4fb09d22efa831d06321b1450636a9140a737150c24d939b0c09520e13b871b210a1e3ca3ec30728fa089248fc91f0b295206063819d28ff028c248547d8402486a8c7c7ab22751fd63fa9040905f20bc3ff87e9231d4fb6180818f27da1c6a962c571185948562b785490da213d490a87ff10c24b1486f8117060e3ad2a3dc49b25ed51e60a68722a8ef43442905475970e0c0454750c7893a15b48635473869e2122a38c2bb05e149a617b926905e551be2a78bfaa8db09dc9cc546b84ba0bc2a34c26d03b91cce39987b706b5180e2e78602a5df1b5497753f5831e0cba5ebd3f517ad519e1a88848901f203c86c54658026009c1c04bd7a8ca152c2a08bd6a8cb2f642a28c12a4c31abc93054638b9e4a22962c49b2589131e26384b6a8c309dc194545f8a92150c5c8545d88be0fec21d545b88ca1612a2cd44905e1515e1cf863a99f33cec67c8d18a8ab040c16752eb8d924baaa29c71d0bfd443e12e910ea8a30bcc17a80652891513e2768a98a89b018c03282f49fff13c42818bbe9d573aac7ff85931d5d3aae2c7858d1d55512e7568ffd0b224002a24c29b053a00a2a23d0d90dae1b545685445833a0552a21c6590e214e5e9cb87289e1715d478554418aea25e2a1fc1d9287b18f431c943b88d60e7a9d0c695274150e69d7830d272d38162b884eb1c094f0624e93c0a86f204c3d5832e92b3138c4ac54358ae243ca3fac7f50ffd4a062a69280985315bc61454338a9615045f75431861a449aa17c6e90bb61b1aa16c037018201faa15c5750ade30caa14d4291886151c51754298a821534513542780aa0452a0dc6c10d7a506aa12c56300f2508e1bc8444a8433ce40f68d16a83f2fdc2a28c3ea83b27742a089dea837076432054198aea30baa0bc6c305e1505601f8382a827152c51552e78d924b9aa08c20b0485503e14a831505e1439e873832aa817502c2a5854d14015036a068b710aa6277aa06c54b0a9a275aa05cbf70aa628a2a04c56f0ffe21842919241a1be045c9205407861a4212a02c2772109305e60b854517b9500e24e8a82a8031a2c4095307a60e207a9e2d3c50ddd4ffe2a1854f17dd4ff618093b8a7f71a241ab92609037206c3d653f9893649829fbc35724ad4fd62a1854f0a922fb29ead3d5103d4fce2b88726a7e3153c42951258b921b4c892523b8c0e18041bd923aa7df1ba416a53ed8f6644ea9a3c571268d4fae29986c6a4c31b3493053e980d205129f3c7ef0ec604529f2c18722754f8e01c80869ebb156c7ae535986924d629f0c4970969282e83982288fab01ac42a87d5083527e69f093e313f2152c50553e38a9a154c5ec53e18a9e15242a889fea7bf00e40404a139426154c5f04b6b96d6154c4ec53dd831a21729edc30d06554f66138823ea7af030c04053d58fda12ea9e9c4a9025614da9e8c6890c8925662b889591045314662884e3186d4f3e2b8929aa79b0a5418b82f0a7970bc40bb812ea7931db43d553c7a15217a29e2c83d0ffa41029e1c6e50c81039e0738028a78315d428f53bf8db615d489053bd831227829ddc0a3064112562cb84950ddd45be03384cf067a45ba614c571185124b6005892ca7730c3497153b7a062181a9dac177063d4ece0119064a763060c1955143a28643629d7c6dd061a1ca29d6c11f02a94ea63f6881ea0fb41f490952bba57621829d0c36d263d4e760638492a7370d3c25c53958cb2173c9c140f78cb203da9c6c709196d4e0e37286369ef73dec74785911efd4dee2b78571180d20be24d9338805b00b441753798ade32b29b6c0bd0e994dae050819ca6d3125437a53638e8243629a9c5710b2d4d1e893927911f14cf632086390cba0e7a992c4830a1a16ea97ac36d0c094bc60208444a5c748a482a52e186f64af60e58604a57720fc89452b390264abe41e9128a547097414152a1907a1bba439c00b10e54a0e0058918a50306340a0513d83a644f2928c18d174d492e1889111226e1ca2921c561269947f62809352a3471b749414c7d8d22492a3b2c1630ec924fe22a8c7c8c8b191449f4daba71a4d8a6c3cdab1b0d38de22f92bc906f05a441b4841816e210247ec47111f9325617f8e3692bb1a4c64a4439877a25720d1c1a30871463e2a192e2a2fb156499e439588ae) (ReplayFast.packedGroup 6 0x57ae02e805b1ad557a601283828f771eec3a555e78d265412af2ca2b031e278aa25c72f0b893aae755944aabc7173c32c860084cb06c413281dcabc3118c1a183a6abbf15c4aeec18f0312276a847c26322b2423a427c3e5109d56de34795b6abb7100c90755d984da078a39ec73d1a994b9627592e4abaf154425d53e7a7ce12ea9edc30327b52a36a738a8cabab158c22255d3a092133aae8c4090a69573e17f8812ab9b1b2417f855325654bee364855306064beaae5c0411b5d5726397850d0e15571e3d08520ab2b139caca9232aa2b4aeca8a55c58c2618347e550cf8dba433c87155c38d3209f2ae0c0bd08ed56fe0a5812eab7b43ec0f0529786864a5c2eb83a6ab77114419b8390ab73036c2ce55b78ba219fa71dc5571c7537ee0858dfaab6b175c91055b38db6433c89355b1a6ea54faad7ce1d09b63ea2726c54b102538967128e4d1a3556b67da86131f5156ae1fa867cab530a2415755a789321372ad2c69b0e75568e1d89018ab4315c445f50a9a15231e2acfc04f009a1b0c35d82d4ab3b338c3098d12902f205c30b559b85120c241575599852a487aacbc4c10d8d565641e95938fce379aac8c6e92701505e910820f282d48863499220ab1f0dc498f528186064a02992c55f2649540603e9500a617157c98554e18ab65382970c69925c1492634a9248a2fb1a448be55558ab65552ab4c6972ad1499e2ab9266a04b034c81252a5804e4a92102c163040910fe14d82f086270574189443d887e1c8421e54018d965002ac6c6cb1025562e2a28736a17300fc85c80f2ab131b5427886eeab0f00fc1c05585837a17ba914d2290de14ab613192acab0706342a685968e831d0437a55818ade438aabfc67f1f321902772c06300c23b92abec06100ce110aabdc06300ce14eaa9ec1a31a6a54f46a85579a07240ac1de8d4eaaef0afc36355758ba60da42ff53f98a864fe261dc6d1187518c631886c6aae7126c25c55718ad616faab7c17f063d55b6374863caad748c40b8817702a955a62ea81c30c014dae048936aa58b0a648324c43a8564b1462155679e6207a468755658052048ca2855639e2635440f48f5eaac315bc920555f828e557675a817124d1552e0aa80e52a95513e146928a97b314045ec4aa9a89e2aa2174c201022e0ba2aa5c063005155160b88435033951161009544a767018c03282f69ecf4ecc10b4ee581160254a224daf80ce552a6d1c17f05e5362e6c58f671b5e087c7784d8b9b16086c1108da29b17362c10e8ee49bb33c446ec82211f3d28ee186830b1475166e2a4859aaab7022c04b827aaab303140ce5557a14e18eaaaac12529e5554e12e82630cfd554602085feaa9f10d48f450b5806642d2aa6c17720c9552e19e8028aa930d24205554785aa47dc16853058ba24c12a98c3012a6151861809460aa8b1a6c33f4c3b8db630eaaa1c26b03bd550636492faaa7f0bec185832a9f2b0bec8884f9187fe10ea682cd051f220ec47ca553d875e34f2a9dcfaf1fbe1c947f14121824214daa9cc0e521055476374950d0d8d2b26564951caa6f0c2c55b55358d1a08aaa99c33b2a4953be0c7913a9dd353bc6678ee91da93ffe2808ffeaa6309dc1114f6d9f123c0410d8f6caa5f0b54a96c0df0d8d54ae1da83cf1a2554a630085d30baa549e0728028aa4b0a441498028aa1b0a5ca9254f7809e0274a7b504d80764132a77d4ef2a194c16982867eaa4b0a64014552384da077aa90c4fd0a022ed2831c6d120c51cee368873aaa3f3cf468d81ed1efd5476593831115b94dee7d685931d39304e9bd8c12aa370bec9cc551986160bec395913705d153be0f981e719c52e16a778b84aa2f3474a8acf8103da3cfa5b0c56b16c1544e0e48244aa2301f4981550f8d8a0b4255ec30b157941161859044982730242ba8c12976713dc5d9550d9e463ba467d5509807e54241c0550b96320c445674ac9861a0c2c5645509851a0d02a83c79510c154162b0925c81af035c06c86c6a99b1b44a66550382e6161295dd2bb1e4607c467d55018ace481aa7fcbd30c9a2f52a7ec30b1ee553ee14490bb83a642ea982c69303924c12a7cc545277d53de026809b063e0b3aa7ac07302a9490e91380a700e6490aa79c4a90a6d4c16121823f00e6454a95dc1ef03f2338a8dec6c909ce4c125c7c5d10d26083c33f8b8f024e156c7ac82f504de05fc8de4b8f971e1744349820f0d06019c33f807d0ace4b8499b84010486098c0e18283011a0314014812302a92e3e2e88693041e19fc341846708160cf40e4860496c34aec4bc4b5f96be13ec5b04b5f96f613bc5af4b85971e2e12a77c4fd29dd2d862748b60a9e311a41f854ef89e22deaa76cc2709d230f25c7c4e9171d53ae24194e98a0613f45dc54e789fa13c4541442388461c8aa72d4e509f613a45e054e5982213bc5dd4a8d951a13a454c54e38016223aa70c1270a7530ee36c8c3aa9bf02440478320a9bb0cec1d146478c8e316aa6dc545294503d636d80f4a9b33d7c7d081ed1aa143162ba90c4a98b126ca6254d781fa388aa6ac6e90c71534e60c854517bd534624d8499170d431624e90c4a9870d5ca615477a8ee2132a67c2dd054d533636d86dd15f9532e9ba8728a9931f2c3ed54c78dca1cbc28690f49c871b6c2ba849d1c861c9a985c72f0a1a4c2aa62c4991855)) (q (ReplayFast.packedGroup 6 0x397e34688129cbb33246f2ce7303e232c2664c1f703d632ca560c49b246e147a504c30b061a2b0239cc7391bca3b4c66487391bca3b4c66649ed9cba282427d89ec9cbb13bc27489ea9cb30c34a9b4de58e7207d40fb81eb19c133260f78cc884531a3411449c186060bec4e0413d827a4cca6eec3010606265a6b4d27510912f761db83ab1a6d262600980270709260e2a8855317b925d693c907892d31e3411349398daa46f249bc49909ce12d200bd2fd002d242634a8908921b21543b881409213158c1bb957c91db23b449c8541126d23b62a2854b12d1231638d88a18f6654fa00bc9830ca6005a44dc6930e45005e00b898e85f301840329178802f0be404c8021002e0e9a446c71f1dc9005e04c802105f2005c1cf427b80c2019438e8242802f1b94476809701160184032801f0c86226c28580170e421c7c38682db03ba0a94121827b111a3b4c4c4401791da226c0308095003a022c0ce850b002e0084007801f2a9603ca44dc64312122312446c88d114e228444d818f12b124263728099012e019c032870b0e3a46ca476c2f9013200844c7839f298e0e9a473c5550e45236634991b0919b1a6484048c580ce01949b2441d80d61072459ce9d02163872191c30b116502b632183bd01590be617c8643131e0c8c46286e7012e022c030806505b60a0c4ba870c918b0c8c3738099012e022c033800f00ca007c321827b051a0b6c153870d22ba073c38e81df236620ca191c8f1012e02540fc80170132022c9878643118a15ac191890911b2469c466890d2a3623b246cc6430c9e0c8c4848099012a1614ae4892a918b005c033801f00c6190c462853d0d82416466548c5802e025404c808b012e4c3c0f88e630642019c032806311b2396478f8f1b0a3a239c48183091189236600b80950132022c04b930f03e2398c961806306423794022806700c2015c46c8e611cbe35a46ee8e5d08a60ef405584db04a64464add48d9812e025419081f903e2005c04c808b261e23641418f249cc7025c04a832100ca018c7908f4711b2398a8aec6432a293b4e0f881f903ee3b4a475c097012a23aa67bc49d0a4131c6032806323752626030806506330c644c48c6d043631ca4c4c21d043e333217cd2fd05f1242603380630d7a4c342aa853a91d723c418f42f998e226244788c7105f2183c3248097012a007c475831f12120c2c0ef8ce491b30b8c46c88b3861a22ca665c099012e019c0329300906f033441b4c9389960e12638c98f0c8631c43729311234d31c63728099012e022c0338061001e019400f864305b61c3438e91b305064e0c120930892eb1c7412048f180ca018c8ca431998e2332c1108cf285f3190cafb83191a260be439091b085f325d417c957b0647026404a858685f3025c04a806500c61af436086c50c7a0c8c0318ca900ca33dc69182f911e10c8e15d832292eb018c654806712e923c617188f08633190c37283190e1a1c748d8431985b61b9404b801f0c86077431e86c3012e007c0ee8ce900c632a40328cf7012a007417b81090632324c69182e322b957de4c48649130525d629c95f712e948ee34a923aacb31afc15356578d2a17fab2ac22f04c20bdc0bb80a6a83b50742a685471721594eb28820b28b13e46250836524e616cc7c85651805204aca28564f86ca0ffc90343fb87f615e429a564d8a96154c4e5429d8ba20094107829d244246a417b84670256102a95ec69706fa4af2b25c20f12ba592612180c10101532e18594cb2a7d591e857803d2c655916182854d1025590e2339198ac8315ac91f482b8c2e0ab439f882a9ce30fbc1f8963b086710cc738563f82fe16fab1ec6d7245130762808c1cac77030c1f856398dd20b62b1bc6932c6b175c33f5633841e08540e756319e7e389c1558fb2a7b30bec1849047065208049ec562f85f64212b16c3f50f4958ae1359109036707740d982a6ac530b4416a817b2a5e040a71cd20f1c7214d2b13d25725410b1e363864121f60b1a8cdc01323350b1e13582c703b9589601b8086ac470c04194562185220a9ab0fc6970392453ab0ec6970c01586e2b18377099d4ab623692acac33100c7cb55a986221b5c963c64d1dc24b1c8944da382f2368a770c1d32b511ce639c8ee103da07a477a4ee19dc207cc7964f2f84aa09441248f2e832316440c856178ade25e2b0ac5550ac204baae9c5652ba53e8e33196031f4508c6118827ca7d700fc26750cd9bce126486642e586220a24172459da7d60bda070c693041e0bd417886c301c2167434156138d2a181ab08c425006e4992a79c0d529e5583e7d4860f1e61543e35e950e96472c8c1888ad8ac1b087c20a8a7eac1711741d2479ba08e0c243cd5331a75e4dd499856098b76031c2df56078d9a15444095603ac065816326865318ad580e62c864918b5580632a8c58a61f4c3c0534d9783da365a7b1cf630222042c71155ffabfe04440858e16abff58046454dfbabfe04446fd5601821a341aaffccd9021a321aafec1e303be0b0c87d42118d4a084433f55fb836e085aafcc17705de4802afbcd3f0a3a34e26f1c51b025d32be19d839e9907320c657810b1bc557d6064848e9be30f546f84c838222043464155f3811e028c24740df81be0422af4c0112bd157c601280110d221a3c1c155ef85120b9aaf6c17d020d) (q (ReplayFast.packedGroup 6 0xeb46994d3d9a7a403c1e383bf1a75403e80683cd1a5d34f669e900e90cf219c7e256c18aba142439785baad0b157c34a848306da10eab13c26b03c54fe62a5835709ea589a9b4c50126d243ca209c85527f2200c209851ea25754fc89896848e671e5415745cd8b9217343994ee18dc23b821d0c3df074135368958d4ca72b1b949ca937d229e09b47a656bf8daa13d42a490d9107a1f9c49b56bd87e6465c1f856bb8a1649aa811c18d20455ae6783881b227523e60c784f711f15ade0ec81baad6b1ad415756b38512435291ac6cd246951de2a3811928ed5ac62e79248ad5f061ca9f53f78a9e4fda6d3c6cd1b4d4ace36492b2a8cf13e4a3354d789e2535ab56d34f2a7d3d4e2a88f53126d5aae0c3905d2d5344c4a9f5023a0364dd49ed4d3d9a7a408ab53c4a1035b00f40d656a5ac12123c2dd56a390321f9c2f496a18e2a4b7a459c8b31a1d5a7e7548e290216347a0aec15f02ba1d02839c30500d6154c839822a976f1b2c3668bb6ad3b100c71c84a901e6521601f803722f937de341867d181309a43534bb3976652145da84ef18111dee02e877a992700fc6494d5d9bee35746ad537ba6f63ebab4dc215037543ee16982d504d643eab4cce831c02042c671569784ca486c17b826b02ee0c82b4ac31b1ee5488e16d91da992b046417f81870612325491195eead2703f470e5691854e1afc387568f89861c8a85bc509216d49e634784a3094a420c2629278ad1b1c0c39150e1a1c20abab45c69121015a263479278a68f138c9a347bb80660d643dd806ead0f171c35692ff0cfd2286a8a86c12bb5162e18592e724664d8c423858b11415a162809232ad07138ca9b56818616449aa56d4ad17720d4c5ef4c7f8216043463f567f8c4a5762a5bd0df10be1e743fe94b705cd264eb3f899505f6264ab3fc30105fa26faa99c3050606299a906c30505fe296a706c0512a6504b6096813302f214d26fbc0691aba37dc1108e0ca2ab02c4015920d22a959f68f3839eacf7004c01180f2a38b02448e256798046009ca32923b070959de07580e51c29214601f91ac810b02fc0424413881e104c428529f88a64a7a9ebc03702a9137e146944f09bd4e1e91681c92cbd4dfe06a812e9b07360c20a8eba9ec300dc9eb4f5b81aa05b40974f15817e3c3e01b808095a3479c1d1429f853e1c32328c4a9094e420a325d5250d8d191e55e8ad0834b1a0c1218467034914be29786470ca2192c62b46478c8e3162090c57b0241254e34889529dbf009c10b8269197532ce2ef9514996332c46598cb503d23a02659c1f303ce32ca658ce75196207b47394de5804600440e74ceb8d26083c1214cc99e1e33246f28ceb0b224e1a675cedf03e2336a664ccc903ee07ac677859119d53c3e7ad8e7f1e2a16447874f5b9eb64dfc0f48e890b223d829bfccc70b22354a7add37f1eb559d61ab8c78ace71c7c2225671830e0cac3d985530e3559be0c39350a583120c4854f6b9f663dac1718e6e9b630c0c17d89c89b4f154491a4c1d89fa30726c6c56d2581087e10f8db11b1a086c6d3419f8906067ab36cbf30d12311ab35d49518814b1614a92c4acd3548c33f56678142077a69ed195078634f2b32d02105a5598e34c848ea623013c9884f6388d247d2751cf631d451f56182868d0fa9282e182868d00d6154c5055661852a516ab2fc6970c09597634d95b6a9771274a5d565b8d2219f2aabc66b2aad593e34785fea8f7150ca3d55f786224b2614480fd09e24b22adfc30d28c155ee273953789320d5c2a784b2a8b748f4a708da328b554b61809400aa431a4c1078682aa370afc19055158806473aa88c8f12c9e1a64078802928230704a0852b18e3e1c7421d8443251b030c03f51d58d3254427b4c6c30d760b42773c44d02d61f223b4c26f25610fde06a95be823b02e49464001889a02c4208851d023a1da43b387cf0e920fdc000806e843f3b9c7b4821f1de93b9e110821d1dcd43c605d91d48a5f14bc8788bd4a8371a9c2338682a723018403c9564a7130ff49b2c6910f494c460d491baa61b08b413e530989d613d45bd45298a5204ba87dd0fb03bd4c0612e9388a51b093c3a852798ba218121ecc33b07b146be349824484c7032413146358c5a18d436347c381fe1f0cadd46318c5618c2848c15f212145b61ee91a0a2170a5ca0d942e84c7098c885479b875646ba3aec2fb0f350af629686b083ab11ac1d34007818a45b2002c449066a0fe2001c167008e0aac00187510eb60af400381d48007000c002875ca46f0374a965091889a42423f0c7e10d4146f60ae824d0f9146ee1a0928ca34f024404986a68f1302f423d425584aa1e223f0c8070fc10e5e309833308ae0e5a30dc6210c350f661ec83a0a32b465469a83b7202946561d583b11a8d45762819520a2330a9c83cc03d01e53c8627e850118353c7e5cc84f517013c4e0fc81f31e252c8e5c0830b16812b0e5618ad706222c82561c30d06162b0a562cb23061a0c2c5624a3b947628f41888a4c9d473a8c769ccb7021e37aa56acad506222c7a6aeced3043e086c6ae4ed39aae08746fc41218ab60482731c5670875387e70f8d109b2f11dc3ed87cb07f1363e89a847699030bdc0bb82f098e732046c78c7303de31ba6c7c1f103f2363a640cdb11b2e3202730d2bb2a2d36ae6d59391198d) (ReplayFast.packedGroup 6 0x2340cb81470306006c487804f009a23441679381051a56448ed83070d9e53dc43584fd09e2250a435d0d9107a211c3f387b30656391438b871910d624dc922889c90d706f44a88897224a07244a542ab809a0c3470e401b8136023400d80ef032d006e00d80f9121e027c04d804d1d464e1428380ef12f6063c6f582ab12ca136c2c28e24855701344bd818f1bd63a8c2709385009e5a6404f82ab10d60b3c9c083070d9e43648fa88471c4a1ecc26d832b060621e2435d5a321b2211440888bf10d6136c87942ab81fa0aac43c830325c5006e07c890f009e0134005892d0036248407788730606061cb4c8deb1da6223c45c82ab25c52486026891d8a2a3a8a39ac61320c5006e00d80f9125a243c04d808d033a065c077818300164a0c27e888f11721cd49fe94e28e6b0d3c93187350d32422c485488f8016013c02682cf2b3e0c1c48e87170602223cac891db0392248c0de9125124124760058051009e0cac9a887ad0c8620fcab690d90da6248a00dc91d01f23bec496809b011a006c006819701de4a0c1c284fd0a2a3ef248ec0f91df6026c046819701de243c07c8efb009a002c04e8051130a247428a90931c213bee0268ea31df63bfe26585149df7013470f498584e2002cb9f82770392223a48cc321061a22ca07cd03b01f1245677f8efa81f303e44934735922a1cd448c40f9921e03e432e809d01360c8402788d1130a0c3493f40f9921e027404d808d009e01341908927202225ec07c95a1033a063cb4c88b3055637aa493c00b124d5d06b19921aae7f013c7744eff8c263bfa7a7c55d1e9d5cf62ae85ba8b9b254c360923e8b97172c2e6573b89ce379ab9cc04f009a0b741469638ae6f079cb9ac1f319d95cce7fb8e30ae631b14b8d972f842a0bda17ac20f248a0bd4361829502fe215e42b9220abf7128482d55a38daa1b5c45f49a985fa0bfc4d448fd91fa352cad1902697bb19f434182692bf523f647e8bdd1a815cb61b69656a4db197c1b8850b0e161c7438f926cae57192481e50bd8d761af428590bcae53154449b57278baa06a430052c786124b1ab00d6010ca6195c5e75601ac022f521c0c38507021a548a752c5a39658ca832c53120c935c602c805f1ae114b629684652a91419696282f120c9528e08c94a2acd71de42de520b8aea59aa0adc15b24153b1e347931e9b07360c763572584ee2aca89ac6cb0d9a308a038c449082211d489a8070ae470c445924f859f1213547c24ff79fee136c2698ff49fef3fdc26a90009c2338447be51179be638d41938e1a8847012c22b9116884310842115721893a2df2b8fc4d11c415c76363971b8952129c01457198692513ab8bc699033d5c562eb80d69c233ddc26a8e10ae270c34181885cae232e843298ba688f7113c23d4d9fa3b202946cf56eb8cbe5baab87c5c502e616eab86c5d12dae37dab85c4c521455c26a90846724415c1e5ab88f317415c1682b8c55187a138c6135703989e15c461a5701834e094410156ff8d26177c106867eadfb083c8bc56d1ada228142a68bfaa25b1b248964f5780ca3d5a42cc05b10b15bee04780a309255be62a9854f13d5198629786611fc157167f495c51e7d284e50985510a9e281a9b6c44f26d95bde18d944924d155dea869576ab7715542bc8538a997017412487509b3f03242494bcb9ffe13b45e548cb80ba01646cf484b9196212cadd53d5830e532a716c54f06ae4f54b3a490d860624325e1cfff178613fc6194c9189a2134c7164aaf8882324421d4a81950230043468aae95031a2c3448a80adeb1a2c3448a7eade7100c9b256f1acfa1902b0dd61b0d824922b65c20d0bbe06eaa7dc6d90ade1caa870d0e106554b2e18491cd29f541aeb6592cb29f50b9e3ce87fd05ce1adc83547a18f42148ab77d55323b15bb656b868915995bae1b691caadd313d424f56e78da6193437856e586165b7aa5bc56f296d5b8e233840aadc3061c19556df865644c68989128adbb077c0dc825f04795b6e59b868916ad5b664df854716395b5e35287a4ab8f571caf754b78232151ca5b511b808217ec88d50e7861a439a8b3d1672dab0c2c18889acada758240cb85beaae3060cab853dd8a9a4f72599cb330a9a270ab68c54b0aa628b2b67c28304795b360c693daad970c24af756c9831a54fa5ecc4fd17b15b1e11e81b90e715aa6b549232ad8b063c0c389ca84a7095c1298f18ad87343c77c81f303d23dcc77e8f30a4a331549288a38856b0ad418d55eb86164d8a096c12d0a75137624e857509b957061889126a7ef1a249fb512b831e44aa9f9c6db27e52b062a18ac097bb0ed45ee51d182e64742a97c44f2b814a5e2319296a56b07b495a48cb88a2232aa72c40f00091e6e225879aa21f1a6486b422f845e443a872c23321c95326234909c87f715541fd42118bb60842992c72f264948ae2ab922a9e2b053c78a4f5b828e3d6a8e5c68f2395443602c95ea886705d488640c3818610ca952c02125494bbe36692ee840b012c1024299853254ba99ec6e526790c4e05c8312a18b1b6c862545da9d25392a17c55928b92f1614b942e977b2ef42b88bc4a53316347d64eef8cfa1a0c2358eeea1d700f4875519588a6103c2c88cf5299220e2067c45b019d403e0bb92988a5305e406a814d0a513ae635e8eb89a7b34f48ca83bb0766))))) (q (q (q (ReplayFast.packedGroup 6 0x48c52e54518e625a2aa24c86b24d205fc4b253fd824e0a3c43588ad02fe49a2173c2ff062256042b7811905ce217a9fcc85d2ae244829f6c2ff296d2ed64f7854d17694ea62af85c4a72705549eb9264977f102433e4bbd977a15bc2ba8bbea72301f42b38154a71f4d0c5ea538581fa0a24188938521a94dce188905f22464dcc871538781fa56ca9c2c793219e1e749b9c56b26e657ba9c0c0fd0aea433a9b9c1171c754bce08c854725e54d2e3989080a6872b8459595f717814cd62eb9294a61f0b747d94cef99de2f3a72cc6a30d4a029a58ace59159639641888b14a60f1a8c9af84630f494be67188d2702163ab296ac6cb25a94b8e34593eca3ff11a4b3e4fcf8ad61cf23fdc7fb0a493ee618391fc9abb357408783189b771c841224ce1812247fa4e0c9c119c22c526dcc0930146065a425c51d1095105620a8db90822103c6da4db99f72105c6dc44159b763f3c20a8fbaa55b49942e245998ada166274bd5ff1d2d4a9611f91d304854a8e13e8f80a5430e5416c48218d821b14b784781837e3c1c13b88210f025caa4cbc9f31e0e265a005c00b2e613d5e0058f56a507002cb8e527f80165c6a875c00b21d549e60059576a487002cb7b4eef80163bba91dc00b24f1403e005900e8ca3002c328523780164e1a916c00b2cf1489e005934a9c2b002c70a5211801659da325c00b0c95137e00584dea40f002ca88520180164e42889c00b222546ee00591baa357002cae5476980161da28ccc00b2ca9462e0059652a2e3002ca8e516f801659428b0c00b2459435e00595d2a153002ca2c508380164c3a834c00b255941660059564a093002ca944daf801636ba81dc00b2a95402e005953881cf002c0734ffb801654927fbc00b297d3e66005950c9e97002c9214f0d8016512277dc00b28a13b6e005923a9da7002c8b74eb980164cd272ec00b2685391600591609c33002c9524e11801648426f7c00b244d37ae0059082814f002c0534de9801641a2014c00b0051377600590489a9b002c82c4d49860635160c3832e99e70c0cb384a5d924e48824eacddd13aa0c1452e4cef8d1629ba4f4c35713d1338617d82ff13a9336e2a8854f13d127be2a8854913dd31e69008538813f153c1ab809f0d5a1abc9838c7899af4fdc9504bcb89fa2f2a66ac5d72afd32d6100867e98df1a6403e824297974fdc97c4bc38cf60bda5ddc29b13170854178498592de0bbcaed497b88da16124b7c6910806545434085d72355257e91f96190d82257a4b2c00b024e48f4075973092bf156420195152bf214e24a8cbbb29862f4249bc00b2e365744014492f8d8e249e005918a915b03ac4564923acea4ea4a9b490f97962f0a470c2012cb9230634890d69163082c2b3807d11620cfc1a492069163002c06c8028915b002c7ae923d04165c6a43cc16d028e065a3e1c3650f3104c617781308ebf002c075952684c7002c34996fd041e548434086c31902098a3adc0c525451d660ec94d4872b48dc08143598bae1a4c3428f99278503fe1998358813b072434b931c81373f1c79d86131fc50236344958a80a32064ac2404f89b64dca026c6930cfd00363248f0c80170034460800b0e12262c02685d700160134460800d0e125ce418382dd0dd201440279066809b2304006800b0e12198c427800d00870a94b44400b801a0a940058d45008607b49c789228087002c04e804f27263b7484988791e55002e04e895111c2424c005892303da07cc70c400b813a25444709093009e01340058c8b125e3222005c09d12a2026c4709093011a065c0a78147026e24dc4878051009e010c0058ce119d232846378e1904f209d402d816122e21d0c3e4844b116216a476d400b813a254404d88e1212602340cb814f028e249c460800d00a21d6c0f38d011946135400582a903a60b7432e895e801703340b080511a02002c07f87c30eb21d7c66a911d0f8a0e54686867906325c04679475b813a254404d88e1212600340468197028e24dc487805119a6333464f84d504f209d413b805b02c2033445682dd05521d6c22a844b19b616a466b48adaa0a1a4c4564951801a0a949c7804f009a252e65895ff022204346fd894383ce322249bc90f01360234027897b033a063c470938f196124b665a8de9021e3a5a491c04f1246043c77881e91e55248e027804d1bf224860f48dfe92330c646c5810f1ab92386152800c91a3397473f8cc703d23a22460c00d009e027404688bf85060a9439c48bb851e49a245cc51b081522c6028804f19de1154674489d81fa37ba44bd00b1e96183c7fd488f89fa12ea43cc04f2e6d21ce7fb8e328e7b13ac6a6473580fa0aae34c824481f30c349a3409f8d124fe200dc4e70e7a1544b9d40198d121724854400d921e027404d804f009a006c1558ea32d324e1427080f9001a006448c88ba8033013c02682cf2b220c1c39a8950801b0aac026809f01f2006400d800d01e63a8c270890f26c6013c0268307059e49c4af5830d11622304435c28f2979027e02682ab121e027c6a488b3061a234204fc56b01f2006400d800d055603cc9c2804d009e5a6404f82cf1d724e04ac894f70d9e466491e86f32d3e184c4b740f981f2262a155c0f9131621ac154809b011a065c0a381830036243c04e83211d6a0aac07e894311c213f4b54486b8136) (ReplayFast.packedGroup 6 0x4e8aad1c5432b455d7e618854b17d15d7601383451a995c6eba496f125cd51de2a38b00a7d312742ba9476a28743648a1883d04e21db49f4824497df5c6c2a98beeae9f082c0dd574989e213f460755658a8227fa4c1d74f13065592b78d6f12e915d6e5748553136d5d6617f92f2aeaf13743298b0caeab5d54508854d183d5d562a4855114595d4e36a86d715f15d4670e810f1a1d5d265ef85531421506690d8c81064130a66149418aba71bb416e53ff823e084c053412982524ffc29c86c51b454ffe094853a9c9b368c9344b41a7fe2f6c2a28c14966b2d042a78b3494af295c7264a0dae92574c506574f9306283ab83d5f92e0e2782535ca6b134a0c044f14a6b86060c145354b07960e13d4578574d85fa2c7aba5c2a701d63fea573d6bf163526d64da854d0aa62b9a5b5cb6b0aa2153c4eb57498aa2153c5005747ad7e276a83cc2a71bca41e22f6c6b30bd926d64d7854b13695d165b9855313c14cbe759932eae87063489d54138aa6504a9efd3df047d5cfe34d9616ae772ebc2a989f4ae7313c45e057378d3246fab98d731140a151451257318aa6151c5f9572b95d6154c4dd4c1d8b9e307221cc36905225492056c0ad087234bc1e08d3aaa5754ac68b83bd1f895ca67e383bd1a315c7606a926895cb154c2a38ae4ae3728842a28a00ae0f0c145344bef8a8e2fbab80d70105f60c0452c570194da0bf459256f994920bf456356f18aa2153c502569f84ee52a2096c5550259295e17d830114ad563e70a8638aaef36e42de554b86ce595aa37c1b92de14c2606b80f2a1d70da48754c1d86ee595a606cb770d1a29b2303c71d2a95146628c8c1f0a962f7a28cc54928dd137626e86430a323034303943f06e2141c83084a32321181e28c8c0d09ba005c32185cf0d1e472c60e95750c0e12fc8b84c1d8b9e005c321868f2396563caba957703b243aa606c4dd183a303434386950d2e19346128c391562300c49c83011749303660e943f09ba005c32186d10c9a309461c8c0d21b220f43f39729146e03ac82481c501ca4c22a62d41b2b6d307626e868f09ba3074321914f039a07142e785ff0dd24e84146801725060d3cb0f86d1298a2f7c6078a8b18321a34278857520ba12742a292eb05fa49045a254c58da2531427e9239109212ccad1c54f17e5307637484dd0c86453c0e2828d002e173c0e692830bfe0d3c32b8bb9178e2f042a1959497af0c1ca30451989ba190c28c943f17ae146426e8c1d2b465a7aa89c6972a25594e2e996529827304cb2b50fb814a0e9a609c6bb0d861b0487d80d3020602840bd8c12ab4707243268c5315621b445d282770602568ab7bc27d0e715bc60ef825f047d5a7e26e96798c863b22a84c091014a1242a1fc6570c9a2f4a28cc4dd0c8650fc28c8bd786e2472a28cc4dd287e415c00b967906ea0d8c1a793a10b9e1ba43219171092e542431c869b1d9219445eb8518aa131ba426e85cf287e59e41ba801706c6076406b8028a87f137400b828d2a1250fc0e281cd1bba518aa84c28d09ba173c37480170c8654240e281cd2506518cb3c83412e1559e626e96778c86472aa1fc5cf0dd2005c321860306fa0da4a1f95a0aa13173c37486010c061a54a8450eb8b9e0df4ad0460780220df48758606ace3151c2a98bf0a1d7190caba80170bfe1b0435d90eaacd306e4b34566594ca0c144ee5309802e190c75c91610bfd304e2ea81df1ed11cee9848b8909ce2dfa28cd2330e7620f428c8c12acbb578421e5655830e57928abc17722ad4f7e9ef82408c0f005c32186070c020df48b056538baa5492a17d42f0b09594608182d2ac0f13c427e8c0aabf30c0418189a2a65f4cbc1f94c0d89fa13c460655658a9e280a726ca6905fa2c82073c36101cd29363448e4c9327264cab282ff060a2932af7c027002a073aae9c55317b55066a0c8c3e983b193460e55d18942155c09680d50a75572e3608534938f0c0c4e355b389421b1aad1c18f228556866ee9170ab27564c42f425b84b6093c7c4559f862a0c5c0534a558602295270cc0151c3156468108eb49da74fac76955858b0a05e429d557f938e15d44e455778dd250f4ab684a3067649caab8c2952cca0bcaab2c30313252d3e2a18549169d552e39085c4901f1b442a0856f101d54e622e967c89bb194c26e552981aa04caa93c57511e5137637684dd2c05513e1af843aa0e71a3483944dd89ba30d400b8a3317425aac5ab82951ea6308482e944f188e151ca5d544f8942513c5e2952581e254760748028aa2309dc89c4da78932369aa51c5d70d8d1fc62a394a289bb1bb4b018c350daa1ba400b864309e2417441d905f0fe25444623857509ba4d8c39d970707160c1c34d82950c6e0bcc360812301d6137aa88cba120ba211c3d984f1002e5444489830726c651842b588ad155954465d086e9002e190c5ab830b20c61a6c14680eb24221d64941550d852a0bcc81082d8a9ef0764ab654e381d2130426f54d5a4fe137aa61c0d305a91cf60c685710e7952fe1819606a56303540794cdb88024ac25dac3072d0d27be4f78bb513d52ea666d96f9175152de2049520a8b3099439c538f96ce5804570938f2252211c3d989f52893061c9ed538fa71e23c41479459024e5122a2cd60116ce2b845e391291076417c80d85751781297614780eb248a)) (q (ReplayFast.packedGroup 6 0x3832bf2c5c50b7e0324bf1c45f091d54f63278c5aaa6b132c85c4e8584be4d726a3c30500d654d21e5ce7b03d23a121e2d7e31a8e0f441e283cb1a6525862e8868f1ddd068ea9e81a312c2221212ac1a704a93e3e1e183b71f1d5f8e6a397e3078e0efc6a557e39a6e0f3480c5037804a0e1276ec84322513aee0f187389c7b466cbee4d7f9d7634dc0858e3c84d709acafe4d6381de144263fcd6318fe35fa6a8c5d50ba61d7a6a3cedd1a8e0f041e18d509a8f351c1e49036afc315942b3837eabef2d5c58695f718695f7e1bc848aafbb078439c538186220a249c057dbad1219aa98ad3151fc118fe81082ce8c23122c308863eafb3429c9558f9aab230994b3f95b6a47748eca31490fab22338a1c1c041070513fe27f890eafaf0da4a9257d58cd63982be9c6e50a2d3ffe1328e6089ff3ffc27f57d18ac6110abe7d2b105ed3f3635e834c9f7b3cec0878e009b97372c7de460faf9e18343078fccaf9f3cd43058f40af9b3f6c7df84171b7d5cd671f901499ab33543128cd88c7f3f1c31f8d18ab233cd41db8f38a837506c33f53a5a14e188c7cd41018202564280ac67f0d02019c4934ef19d9e35440858e4a9dbb407480a83cf1a69336676e93a519b207b47784edd9e565cd476e57cb807e4c22be4c03f070954aeb05952b22d952e62fd94b89ea33d4467657c79eee3dd41d88cfaa97352e41c257c5a03a3544a9e83c32c1640dabe1c025002a03ca9f0c2a127c13d569588eb49ea33d441d88f54af831454a2e8cf8a627122c9898edaaf7f23c41479282a297452c0cc57b9a3ce42b4b3e552b8c4e479a47eccff07563402056c0ad11f922160d18884a757117c2df5315a62a3472789cd511e263e827ddcfbb27560f3c1e08d10a75734741e18fbe986f30dc2ba8c489d0f54acbdc486790ce4eac7438d1689ff13fc2778c328c23184468b83b31a2518461dd8610af7b0ddc24557bb89b63f32bdccd1d1fb60edc7e55495af66565a905d49524155ece2ec85db2a493ef6bd98fbc88e711cc602520ba41630c29d5d3ab07563442bdbc0c70921426e153803d21355ed631682d4af6734641d88fc6ab471c8c2fc86649f773f6c68b83c91f754e36663938d1985534e60c854714212f8ead194d293f72f8c2a389faace359c45014a1f8a9615142a98a1eaf63266c2a98a72966337bc9eb4a7794ee154c2a2899e94ef26642a38a7693932cc42a9854513912cc65988547138530fe61f8b6f0a8e275abd7c9d90a8e2df24b6d2db1102151c4b657ad8a8e15144ff57aba51638548b84ae595ca26bc2a289b2956b2b342a989ac94c7578421d49ab93562ad24c8c99114c54b4e032806125a55ea609582f6ae9b20643f385e70d6612e266bc4e719ad523e2a897a8987f154c2a289dc94ab5d3417d8a549837306ca478543187d23b696d88ecaf53150c4ee526383924b3c93182a706c60dd47fd5721abc20faaa68d4d12e415e9e14d820b2f4b0bdc640937e9db74e546f58edaaf471a548189612ae9b5d3453357a19d72597abcfc371246d5e7637694aeaf37153c25d57999ff60a9abcbc18914cd391e0e48e4724c55e560c39568af27015467d579184ee2a5abc7c0fd152d5e360e294ceaf171cd43ad8c6e8eeb0d243ba57898cc63f82b37c3032cdd4426884826524355e060f68f729b5f242c6d791d4ae170bec1808a4ead3b297c17e8b16aca70ec468e5049a59e1a5c824557580e6029aab2c3030602266a824c0eb209126ae18182fb1355264618183011321492692489092ca527f6ab289fcaad327940c78a2ca46f03a40789236a77b4b3c34b95752ad25492514ca29030e4ef45cc538f87460d1426753178dda4e3a52ec8f114b941ae17d906a92cb4c5c4b248ada62e22b204fc4f5013d11ee05e847aa58f1b4c96350f1803e43c212bc46504ad3e462aa8f90832302ec0c84edba72a3b6a3acc5db0eb104c60bb8130a17b197c85e554b867e5c2a8e8c0c723a14e562e9954a9ae3016c6b851358d9244d20d2c1a50cfd4db62ac969c8fab154c3ea52078ab2481a88cc28d223148b6127936ca33301848cc51bd8cb24e528aac41122a943c6009922c869302e48de42bd82be43c212bc3490579000e12b8002800305940004f918e3a3e428b7d44d22dd592e349964a9c73156471c419182be0642982c693260948ee97e923aa46f4b3c91b518ba89a462a854d44d215146d6805974a945327840c78a289c8f00fc8da49c79c8e271cbc05787af0e298417e8b18af0f0c0417d8a50af0b2a1c1808b8094c726b41828a3c93b7298c18289da956b2ad417f89acaf07277c17f8b1eaf03391c58d52f789324bdabbfca61060a2762bbed77d13ae0c1452f577d86020c0c4cc5433a8662c5c17f89d6aef72d1417d8b8290431af4410543386060bec4e1502f86be067a80fc34d0d7a18f26a9d01f205e0ec46a94ff19ff234ac1d88ff0a83f50cca0f577986820e1e01f8386aeef1b1c1a084c52b0d5dd61868fb2aee75dc48304b3f9612152457949b1936215442a189b293632bb42a389b0967b2cf42a08b3e9837523c60d56b386225acab90d72116f55dc61b09524aedf133cbb6c4a32a495daea5d830710d62df2bb4c30117095d9e72282f0aecb194c5ab576394224b7c50d5761aec227341818b20a7c34f84363576185f60bfc4f053a38a02) (q (ReplayFast.packedGroup 6 0x205e40b8a589ecb559c77c4f1b9eca3b8c0f38f1a85cf28745a682e715f962a61b89688b14f039414681c10ebe46ecb8c95009e5707c4795547f811e51fac52caa70a922a2a9a4c0950116025c04c93490e71628e2f897cab14326549b48a66b13f022c04b828305f1627634a85cf2f961812c4cc5d12f965a22b67c06500c2022c04b96ce9d674bf46f5968895531a54c4c860095232a445544ce9aa124762318c6312a4502160428eb30b891b8e01a86e319d14f7618193dcb1375c945d3481f8602207ac4cd2f50cd1625eaf081d50d01625614797a49ff74e847fd83672f455e36148978cb1272f7c3468a8a902f1a3459b46d38da6550204ed2630cd20272370c6e103a6192440b8f068da71b4c896589196aa4da44e8588f98061a2462b53bdaf3e19a49de588d94921a34575588b83ce0aba5facbf5144e15145034bf58aa6151c5fa58898cb6587a516cb5505fe28b2c43c65b27494f1e0df93c6b10b2bf499089bc9c8f0b74723562183c23b64b104c519bd21712611cc511845620e3448bdeb1031b0433e401986ae0062c3fc68915d561f63448b36b0f73ae43345879854e0704a925877a5fa10e4b4458758d1e0784ac89726952314042788a9099bb39fc6fe810b19b9213eb44884f19b161ce9c2941d2259619e08c906ab04f422c1f557359bca5cd2593d8611565279ec3389e705fe2c9a7c7d827189d341607e8c3491fb34147c788fc9fef3fdc8505871841e5e92616c0fd1859594e9ac8442a9e33f2cb298fbe9ff71a543618ffb06f618125f0d4f12d792e063668b8092a32f844a8586fa6b21a0ac0dd81b005161b6b0581a2b0d70834b2458699e2a3d842e2586786060bec4e9584181d203c4c20586585425ddac31c67f0d02177420558618d1a3012c2fc28f248a052c675585dac9600dc675585b989e1a245fd57e3b0ae1de4bf19824b0b327248238c3e88f30d0423c4bdd8ba21a3c97e91b5054e0cf419f86bf17b9615eb5280a32da518fe31f82f2b03749fcc0d5855861630fa5dfd01500ca249c5df8028b0a71a2c4cc585181d203c401483412edd613eae89524b09b0284a2a54ed831e53b2c20d2db30815e1624f9784982f305c2a1854f17e11ab635693c68c2b172430a584ba51a10eaa69d4d30aa2150c5125845b08a15442a38a84ae435c8421d58498a3e40fcc23c49b181551dea3b89ba960f2d5c3458a588da71b4c36b8b06b08b266c2a1899ea93f2d542a48b44963f2c7c2a48b18a9235244a4f4cdb91e203c4a92869119b505060c38140b063601c0c69826a9db061c4d0538594da1a2c5d04b5996b22ce434494ec95334e1454c56e18f665b82b76c6890e352b56b7682e516421a2458b4a0994122b52600c6890d1629e2450c201022e22825d1cc01174628d4c188cf2b0871a243458a5eb083249cad9583faeda24baaeac36b2ba960f62a78ab8b0770c2c1868ac6b073153c5ff4e4d8ad61a6c2e64965824e39344b2583786022e62294cda30a5249a29fdc54f27f560d603e835f2e2d37b66f68111021a323a6f6ccb9021e37b2a76c9d3164e33cc59c4beb97d6153c6084f678d22159c0478075219211042018f668037459ca85864700362b22a35d74929d947a60858e34a327132cc1443898712464c33e41e5814a0792140c0c923d251ac14058338ad62592c18cba3061a2c3ac17d1a103455b668b3854722ea0c3418896d898ff31fc73d82211d2d60b6bb687c32a495fbebf78ab2b05744ac5d04ff18ac644524dac9b5281927c63468a0093d760ac7f849e993d627a44f8582bb05634841de8feab0570f241d78d22b0535f0cbe458278d162a9ac12d70f032e1712c11c0f1301519b62ef866cb00b6094c119804b04b3fac69083bb1fd9608e1e383ad1a455b5e2eb96d7254e1a0ac10c1871385607e9b98b1695732ae4c09c311061a2c5a55ccab906162b32c03c68b134d19b6493866d00ca4052856d1e7215a521a74fccb7300e3a7a717ce2f0a3a377abfcc35f0d2210042418e62a777049c2ad84a7081214ea7e6c0a527753d0e306860b1e8517662ec8fcd0c6d5c2e35e86bb06995a765d382fb16b9407ec098c589dbf177476f97f68cdb249c33b866d012e5fe258dc5d9203d2af6b85969c8e671b74394873310c1191e3238311157a2c6ac0ec5c90bd52f6e5ed86890d1629cac0dc409069960661a183991bed604e3448c04ac93592411f4be197c2604c6114bdb950e1a345ed5817a2ce1544a8557afa91e5eba096c0250259605656484f92a17542c185830d1575604e1a8835518012f861a9835517c15dfe38f870ea7a715549e95565aaca5dfac08d4cd10b5603e8018f8903de3d12ba8d7511f5d60362f18a28b0173774bb949b5861a26d2571cae3061a2db2c04c72f0e1d601e1d88ea097db15345f65803851e3fec76f9802a78f1b2c9e34cdb86ca336c8df50b3a50a42cc17958059a4e0ec47fa55d188125742c01c6c32fee3feac00cab3060a28e2bffc217283504b6204812caffb11acbfdc4630d095fe62ee9015215a1a9abfbc401239d5fd636586cd18415fce610849f188d5fc668e8ea70216389ab7ad6f5155a1a345ff57ef8d163162bf6d74b241b07043af4293852604224d4c9a9241a274abacca3518922d64bac8b0eafd717ec33357b5851a4c2484d97b4afd319a473057e7807e) (ReplayFast.packedGroup 6 0xc34158832b0276444459b49af8dda26bc89494af108e2ae4b704ab5937e21a432986ed22524acc42387b315d60c3419594af0ca644a442387b3107a1e74343809d2dea4f64c1049bf90d2194c3768acd225226fc41d8b6b187e52bcc0f49bf90d22b34329809d22524acc41e98430f3a617458b8ad5063a56a4100869b2c6e2dd2434d0450aa626fc329972b0dae1bc441e88470f3a1ecc158c30d28c20ac4349985d27b22742158c6ed10d252bc15849bf8ca61bb455a86d7208a154c5b58c3f0de252bc41d9373137d4116344865325652ad63448653156a4aca599c2012089062e34492b2830b1b24b89830d210a06140c58b3320f6093c22c92ec97ef2fdc3468aa493e327c44d1523baf62153c2a88998a3330724ba046e18b921b828bac5df2d3527f650f89fc92c34bf44b050678d1e419a14bc5db052d43fe2a097aca093072482442578d82095a85ec5dd2fed1f0e25187c2a17342f49364c1386ee304a848c8f127f9369e2748da68ff7151c3fd458b85f6162a66ac0bb212122c603288b0926f335449b435986b21e924c2c98512bd419e052970c9ff703048cc4f13aa425c242054efb9b461612516d84f225220ec82f883d0d925b449598a2d1df6573c4dd8af514493bee5a9856f3121391e3688b530de62d12720c66307d91ab6356912c80170a3c0758127001624ba706c3570bdd335603180670a7131e614187791c812b2e2e792bd06d2304456590ea98234b6c250917086a3153c27c835118212aa6554946e80e302c40384c518af2101c9154c49a756171261bc69b2b5530b63468bf298231b24409883d24c21bba5fac0a521fd2f7601a86e319a52e8e0ec82d896b3141c6284b4dacbe0f94b0e4297852e5ada599c6c90da2216a594c1d728352c3e1ba836320b1048609393bb007e3bec005812124852c0e5a9884916892bd618895808a07140cb9c4ae58806254c2ac95211bee11b40518c78834b083c0d24acb841a5bfc8d486a308152afe3238b15071a2b1251fd64b007633aa20dc5530835284e77c8f3103ce3dca427d85915c91bd620189531bee469c2308aae813b1bb4509809d0dea28fc4274abb81de5d22554c1b903ae4a9251fc28d01d6476c9678d512cbe039482480ef147e196c37484df23be22c46374a3facbe19a455b974f1d71213e50986f5051a027407592cf1aa2597c376904901de28fc427865b0dd2477a427c6ed142602749678d512cbe03948248669109e3ae251fc0eb259e3544072856700fa1cd45548c6f2f16055412e91d90506137c8ea808f19e1213e10693048deb284c967809d1aa2597c37680e5209203bca67978d2f3a564435f8eb90cd21bd442797e720cd1bd604e86ed14264b3c6a894cf20920394b2f978d1d7219a47fd95912f3a03bcb3c86f5107a1f9c35f834f259e03ac706906715725e6ca85409d813a5a22427d815162902762e886ed142600fc34b92cf2c3a027432d884f249261acbeb484f9c8e42e4374989c813b284c37693bd2e921bb4509803f013a587434b8aa92c9259e40dc834f109e09c437693bd0da21bc441e87e72de212ec37686d10de2211c3d993bd142235245c14a13ad121bb45098a3f157623c46a8828f299e1ba41a0875f03b25a6a55dca13147e039485788f11aa20a3c3768abb156e3b24b4d987a95775e7451f4a51951654445a24a3f9426294437680ef1d92196ca2e8a13147e2944764865b0dd209f437680ef157528fe51f968894a32944b444a53aa2229fa528ca1301de5d2451f86ed1d92294c3344a3f94261bb416e8bdc9427284c52886e9147e626255dc68f1d9214549d28cd4956f06e4a384a51ad1228fcba48a511426294e2e88ec90d1e0f9413e8cd9037259a40eb94c494a328fcb3c86ed04fa19a428a945d1e2528fe51f9688949709f43348738947f284c51f828d247528fe37683710cd23b2251acc3f146a518453b4a35b0aa2722509d79d0dda4bf4158968906da0d3c92496792252211c3d98a13146a292c27c8acb156e544451f4a4ba252211c3d98a351076417c41e87e70ba2212452591630d36254c5698a452a222afa525c849302e12cc24b8c7d22e928d65678a432a222aea509c6ed25fa0ac492489930ba25a241a7836d2cf244a441e879d0fce1a545098a3509f22c548b1869b252a254c10082e527362ca251ac9930ba2284c89488470f6620ec82f883d0fce1e744248a3522c61a6c94a895304020b945299461163928d6424981706220c342598b1d092e31f2509d129108e1ecc41e879d2a16458c34d929504020b9458c969f14a1274e2b793688563287457a8a4b299e26a489a8a81142621543f689d30d861b144d491351502284c42a87ed0e361e8c39f94cd056228d4c42831105ca4444890885b0402045c2b5869b0a6e1c8433f49d393a62d1c9908b4c953313b4a1a4a4b95ea2874564831b150226a416e8c691df22e8c5ac81bf05622a645254afda25a4bac32993a2943b2bd450e8af5299e0a44c27956695eb533c35f96891d9261dcc514a3598225acc57a4a1d93265bd4b8d4a078d963162354d64d16650ac65fa82b1146a289c4de8a1d140e1b2c18894f88563533435486cb109a1e441588afd27d22c0a158c28906224bcc61682b08d535d645878c49186e1aa418881192b8d559e4c996f52e621b4489686532bed)))) (q (q (ReplayFast.packedGroup 6 0x2b6616e987895ab625455ac2dd2c8d2a4e7fc86131e9128f656c8f071479278e935850713c5292e107895d19d642f4030807b1e1a42a47e68ffa945b459c4ee9581135928ae03d838494474ebc726901a943b083ca0c4a17842a42a2242d0bf22fa12148e34a0fa9762a5a4fdd321152d27e603d836f22f927c6b0b8c372671278e201869109420dac91595db02f250ba4eacb532dd22d124b7c9d516a9257e107921d12de257a4eac9b92b52175c629499f933e15042a389a0933f2a6c2a6899e93a72c044dd89d31611273e894883d280229224e6c4a11393254c91f89c78d362d824dcd129107a1e7418e82e50d36080494a485789425902427c6530bc2215c4279129108a20445028bfb15322fa24dac34f3039215e3298856918f083cada86a52831215e42789b9136a271c349813b0dda06f434491250da244a4499883b0b8e417c4d78731118e066c16e88572b9a0c0c4e489d31639272618d978314120becb628e9c938f1a4c376813b037a1a24356853f231126d6427813b037a1a2489488470f6626d441686ac936b152c2a9940d136a51844d049b9909e1a2409d81bd13f21ab44e386d10d1224cc378883d1076206482f85ef06ae26bc4e24857a25220ec82f813b0382215c46c8a2c90af332cc278856935f1a4c147921f041e2ed242bca2b1372288c57a89ce909f194c42b813b037a26bc34986d1225227244ea883d1076211c8b1879d20be1ecc34d89e3139a449483b96712d0e56d4100884e93c7215cc3f8a0528922dda4eac13b135e07040e3855510ae1a4c4e49163195a1a6c2b594f3177d273609d81bd0da24acc83b94330b8e04ba4e4c1c7060e466455c49af827606f4b7a88572efa1ab4894883d10325bc4b9881bd0bde0d3caf786ed18a2128483082a5073e4c5c33594f090af194c4d7813b038e627c0e08689037a215cc05931706a617bc40e8edc90af04ec0e38689037a1b448948933107a171c40c85ef06ae5bc435689c5051e083c8cc8c8110ad26be09d93e3138e1a240de86d1225220f440c85ef069e0d4c98b850724ce00f41528e3f312a264c4d749c78d1204ec0de9129107a20642f783572aca2ad24d7c31b0d121ab43788553107a459c40c8db3083217ba097c28f041e49147898c81004a04ba4ceca0f05fe2d0a476d4bb150521a6b2398948277027409d8bff092b027409d849511da21a4a0589bf02760274476886928161254ba98afc91db027409d976130ba5c1a434c09d027621a42a98a3290d321a447686ed027602744ce975b0aa652bc1868a1725922d5a4cec09d027612543768c350d924bbc95980172c023084a578a1d1586604434d96ff304523b604e813b174121a626e849525651cf614d9174892b1a3443488ed0276027438a8495051a137434387170da21cf49d18a2926a25aa48a18307243e273224ac4dd17162e6436a84eb0ae228a424a48ed90d204ec04e8ba1013a267447696f4933b04ec04e8a332db65aac61a473d8e2a04ec04e89f1154a1cf4549499787ea080434148698dda52bc09d809d2bed09ee57c92e5160904ee09d827b16ee0c0c502413b938e23c413d813b051a21a407880e913920c0c18091db0e3261744ce905d2976267c4d785570942610430482c3132e45d4bb9893729da3f3c4d049c99392271c478827b02760a3443480f101d2476c38c84dd30ba249c4ed9589297620f4b3288190aae1284ad984df058629ac8ba8f07301624dc2b598a09393271c478827b02760a3443480f101d21c6426e985d124e265c4ed9589297638646089664938f414413d486990d209ea4cbc9d514d60d4c9e8486982761374434985d17965592434cbcb13891aa636a8cd68c8b0d5c25c427b84f6271c09d84dd2da24aca13dc9e304f661744e3813b09ba1bb4959973101e203a447890af051a265a13dc9e30aba191450289c713c604ec146864509ba4acc35480f10d261c8cb24827b041a613c4e489fb2d5630fa354c4dd2252211c3d9883d10324acc43486a927ca293a434cc3f14be06fc78385e910d22dd251ac6c922c9278e4e3813b09ba5bc495949c78c8a04ec04e8a05138e6174b7a49c789ba02745bb86a92db523b614a8ceb2c96491490f895d1ff600440bb812f2c2a5c242bc84072b951aa60c396e48c8b04ec26e8645138e44a441e881913c6287c250854b0aa623b414686a930ba03c407489a12f563c1ca0946a9a252211c3d988ed281a1aa4ae8830b2dca54448b194ed0d3603c4b7f951c8c8b278c4e3864513c604ecb9880f101d2617447890af051a1bb44cbc4a130825eac16191753046292a322c13b0c8a1a4c07896492d9e0834c2797308c8b137489488470f6620f440c8553051a1a2451a89970c8a17bc2f385c72b661ba40df89a4932f0d3c1a992db0942613c8308bc5132d2ad6b78818a93c7278c09d49c7938e04ea4f1d6f1138f1a244dfc4dd256526be14a985d133e269437485d72b6521a62e386e92b650bae2eb91708563154c356413b82760ac4bbe985d28650ac609d86ed056252bc82942b18dda52bc09d89930ca60ac436b86f1107a1e7443489c5164a0bfc14496d5063a56a44f18cad0d3615acb1b820105d6045c71d89dd0aea271a434c6530dae335c4e342b1932261744d5413b8ca61bb443489bf156a26bc36b86f1107a211c3ce87b3295e) (ReplayFast.packedGroup 6 0x3f2286bc4610d4d432e260954b07d525b6236916888ab3cd422a8f3c929f13748b14881910215444b6894ea0f71374c4d50778b9e1ba414686592886414c7e791db0e3a2dac8dd80f6a0a71964386505184ee2ab25d8c26f2b6d29c64d5981a93ef2ec44fb8a71209709dc83950458392476a81ac6e7051a2dfc0e291da8b3706342cd4251851a1b9c5da80e917da476a0d3c1a704a21dea7ffc091014a124c0164ffb8372550c17845d58d2e17540e186049fef5edc1f54f4f8906157c2838f4f2e1e2abc2c34b598aba2d627e7c6e70e5e1c32665c6e719953d5e34a85d10de93ca6865849e9e271b6493d4ef5a1e628e2777c5d112a53b76a3991ca9cc7118c7774e4d835259a2723c187142936ce2ee94b730e1285e3748a169b6309f466bd6010cd63bd2526c6cb1499332e3978f2892f71b9c4bd4afd83b22bf25dac28d176a2dfc0e091da98a349dc5c64c379046437454c4bb5851a2f145da4bedaa8e441495f82d30142040a5e2c28d23b603ac072916b2a8d2ed6b3d8b7f96fe550c5c5d4c32a8d2dfe16982d12cce47ba5bac5d71cb2029cbfd864096d7008c00880252b4214425b0cc3b0e5511ce2be8c43091611cc27f851720692c76202836129152abe348809307fa11fc5574b0598aa152c6024afd8dce1b04362962895eb100c7fb40198d96153c00c4ad58802540251ed59327e528b601c928c88e731542398bd4943f158cc2597d093fb287c4fe48358d9620d24fec9fd21fe2fb250bd3ef01a6551a4e4d45f1391274e3488403217e11f46fb86c12bb648fc0bc91f0939f396494a436583820d94a9249c7841a27124bdc28d003a02544759650858f1ba41469119213603649f782d30c4a18a430f82c68fc301ec1b797168c5f23ac30f8f688c4358dc34186a32a910d962b190bd06ca1004119844281cf039c86b425b8d225094427869106ca100473140038d22006c2b386ed0bc2273c001807d313e1cd412d84830cd6422c0aa803d01aa249cb77933712f63ffa12dd89f23aa100416e97ec8007000c108c0ef0035000e00189cf29d61bb44e7902d0d22006c310821100f3159c03c92f084231bb400d82dd139e40b43108211032a064c2f0827d0d2245acb9a8e590cc63982108c5e10dda006c4e7902d0c42000c27086910b7a00f4b9a8653138d000e4e7801b0dda000cc4f821105ba18bcbfc97ec8423006c0018735139e1a448bf856700fa055406a803d038222d46d74003803603bc37682dd04fa273c00d85e1205a000c31783a9090608440c9819504b6580cbc4425b9fae3df420686090bae39649b292951fc60ff472e825b089e1f84a974211939e1bb416e80030c5e120c816801b0bc216f410886208c5f1bb42f0866b0ca63f82310d4cf01d6600a108c56b0d2200f4ad297348007273c348801b0422000c2db90808423273c3488a170035000e37682dd139e006c2f08003262e19ac4e98e871f7601e48254003939e40b437682dd04fa1a4400d85e12ff24204ba585a31bca00f40e79735230e249cc018e3f22d65454255892f0dd6188431786090422506418d86531f023a9c7ed8e271fca3cfc7e58fb30172113426d8002942f16cc84049d5841a31ba4e9c6910ace428422284012f9101d634890a10cfa473c03a8f56939f1a4400d86ed2695272e20080288e6b01f434885672f1631bc39a8155041208348ec80d505064c0c9ab844493932df42a08b7e910b233c3608884938b156caaa893693731a441fe84611cc526ae1cd9818932319ac331839d07d525ee152873492df32ec94a82150051233e20194e0910b159c20189532c3204a44bd484f942e41623a0c3e307ce133a369c68b278d0fee8818e4d0e81006e32986ed109e17841fd801b15aa1bb42eb8ab52a29006e1fd85d70dda213c3489129107a20ec3fe905f0036221439886d32e6e274c46789ab138a5e0c51682ff163a126c4f848cfa25220f43f389b913aa25ba442d0510da6006c894883b20be0fec2eb884f0dda178444289b9164a4ebc186901b2c7a1a6c2b5818326ca58dc1329557090616f42838e46910b1b4c89488470f661bb418d83fb109e10342f08adb0ea65b7c1949163195a057c34d93652c6e0994aab83a909060b747d688cf11a648b2369c01b07f6175c42785e113261b4c4dc8b0725665b64656957f0a8e2d4a369c01b28ee221200dd1291076417c1fd85d70dda213c4a989c90d3612848b1950b0036191c1aa834f27e64d0c85f848314110fee1fd884f0da60a3c460c95f30e11b4e36986ed0636178433189cb174a56a459246d38dda0c6c2f0866315b61d4c98743fb905a213c37683fb0e62445429f88851fe2230436885e130e61b4c18698312c7922164c889ce87f71bb42f083fb15aa221437685e10cc60c6c4e5899307f651dc4e749cb85ba5dd2442c3fb0dda1b442f0938515aa264c89689e50a8e2e521fdc84f0abe1bb434886f50d8217742ef923f0ad632b418383fb0906278c85f834f06de45bc00d43fb909e1a44376855f0dea1b0491f856b195a0fec2ee83a70dd656f42e3827d0da21bc441d905f107a20642f08663262e272c80d8991139e1c542f3834f217e168444294d893970c1c42786910dda157c37a86c12bb64a1437595bd0da21bc441e88190bc2198c51e82dd2c6126ae4d5830305f636c418695811395)) (q (ReplayFast.packedGroup 6 0x31fc2e18ef11cf608bc0fa8e96845f367c2228037045e5f3a040c2dd0086461c15282a10dca1c1404080e901e2385436395b32eda123c294890d1fe2122a486c6e501d203c470a86c72eda1314b47890d0336128c69e89ef0c52250a486cd9f046234f4314936e8a530b7402182a10e0a020437280e901e238547f886c7098656ccbf1448f891e2ef42be8529042a5e92294c19b162a0c6c6f69000891f130c7f897e281030b7438280430cb2461c15282a10dca59ecbe188510102123c5d9852913de367c66c82652526486a294cbb30336010c16e86590dca0a8442882a52cf61c148c385c30a5209f45378e9704ee2d9a294d097221e14a45de8ecd1a9e042c72445c39766066c73d85c3079607cc8978e968b8734d46618b6313d1123e16e804305420a948c387050102123c04086590dca376442897c3121a57cc93480d52c2a615c8e885c32fca1b1c30f894319b1243669e8ead0c5218741cf896d30ad123e15282dd0e0a010c15086e5091e3764af9926901aa5854c2b91d10b865f94363861f19b232c45af818713d9123e16e870505423ab488a82a100860b7432c8ead2896557408b82a52cf647140ee81830e0a1c8c3438bb71752123c66c8b5f121a27b2756c5550a5216f46bfcf5b2ab9123e16e87050542123cbf28d5da38a424a247c5550a525e943ad85bc8103196437288512f86123c0cd8bb3010227bc8d08cdd063660148b38189141127be69e8629073e33644e0c0a522b102065d9819b162a27045db89ef06363ab47808b671fda349c51481f30101123e32c86e51afe376442897c32cf60c6c6ae97e330ae15e41cf8d3d300a474424786471586542cbf2809109de0d540ee8e971ea207b469a4d5daf8635726bfcd7f1bb3157c88a4d7f93822d9c5db8b152f862ea46bf87230d0e21543f6976319e62eba6bfc6e51abb155485194a280870a94021809701160a0c9a492fd0cc9337675b8ec10762330a664cbbd04412b7e6f683cb1a4d08867818d2903d23d1a043cb5f04ee51b47098f8515bd02062f2908480870a940408043010e5f8433282dd054203bc428837f21e21bec39181e11991021e0408043054a021a0ced5590142424a043c2dd0cca03bc0ce8db70442579c043443f814a598a110cbb30a225f12043c19d1b6e03bc33282dd0542461c04387010a222b4405685b522860994b1381e1087e27aca858ac306aa35fa0cec19d01de199416e82a12bce2ecc288985f044131fe5d9851118f109ae1328efd0479067613e80ef0cca461c537873904ca078cb1381e10122028421f8b1504d606746f685111ed909ae13e866505ba29bc39c81e104ca589c21f81e3014202440da95d905425414135870118fe56f4348868519e24d0210dccdd1ede086c7c64c7f84fa19940a38193029e49a458a831b1b0e1ce4132821f06330c640fb8ee284d70b743979187054209f4332870b0d7a31fc39c826504d6078421f8221162a37b263fc2dd14de461c150827d0cca051c0c9814f24d20884a2c8d5c81030a940218c7f1bb202027ffc72f20e138f600890369bb3537433282dd3052464c266802d0186459471e8dd91ffe122c8ec843104893766332872f2e6e376271ed4dd0cca464cc1484cd04fa38f47ff8eba9c7b09f4a6e8665005a49742188e3ca2cb066c6dc908b086245da63fc081008660a4152804301020b741509193007e03a426684c518fe24bc37d889a98ff020426291870086199413e8a6f22ca1ce413295fd0122471c6ae8c7ea2cb19948e28eba81030a940405119a6b2102a2d6c2f104c25062040c0812232010c2d64db78c9e195462b45ad8a220b7438087070cca0a84b3d8ad103c236dc05685ad1136450e33296f6a22f445c193810b1a1536de28886652dee41c4c2e869311ce36dc5b34fef863615f40cd8bbd162a450c7818fef301a401a88cc2dd01021c0415080f1098237ee074892e9993570c39c422198f2021ec3691188103010c33282dd054a021c11097c30746068c040872f1991020633297c30746068c0408cc9976631e4525985c98f30c6c58a90031e0207dc69340818cca1c2c35d9071199237ec390855518f2091401b8f612cd6020263cd55318f137ee838866530d23766bf296c699933c548e2869311ce31e412242218086021c15282a10cca0b7493382210e3e1cbc37d98510afa2b44bd381a306362c545de8f03200e07dc6944221a4ce03c404382a50542199416e870b2e6e1af493984cf033615f42458721223259241328cc91791021e8c382a50542199416e822124ce021c35e8ad12182068c0cd8bbd0afa29bc8a18a29037e37ea110c27d0cca59ecbee408784fa0a94150866501e249cc93384cf0ac6066c2be8087091644645378bbd1bb208848a1ce7d198a07dc76845f1a6c24e72021c5f101de010c16e82a522ca41248a15165807e0a8437f87050496477a8a1c27d228517c615285d100860b7476486ff22ca17c28b4cbb319b1459621c83772eed450e87897dc8be300fc37f85f1261144661e28d3d0dfe2b42881c31b300a43fe48c8a3aa0df1a548374943996201540868dfb128657fa635cc7f19620886088810d1bf657fc1108c6a9ddb1b8c7764db793ea2f4c5708b2b30ce2f1a5b1c189030e2d8a6dac6e7301131d66db8c75076236d286ec0450096344a22bc45908ae) (q (ReplayFast.packedGroup 6 0x27c6a6f91b693df41445d049ed8d8a1af45d149e984ee2a824b6c1cb038600a24a5cd0f1e6207c47d94943928607e40f88f24928733f40f78ce4927f1c74b39404f85b6013a490d5e52caa06245cd49199f123c040f38f44921b55a40c497951739233e38e827d2292391412148b1954a063453448939a361474652487389ba1ab2429c10d021e331a40fcc0117ed1fae01e8e3e8f0b13ac9e2407580ea221237ac5590d222b9437a46e3a48a1b0ca9041298d6a2cccb4340758ab61a4420188cf2c3204a4360908900e911f68d49067254d00c61b696890ba24e8434a8df723523e6c049847d137210f401c80308c0752d442f45c38d9a4fc220cc6cb0d1a20643c588132636106411545b19aa2167e34a92f48b070bec429452d8ab2049c91e8f591f2e05549eb88b12c21123e32485c90c2d11262eb867f088b591c954443f907a20ec3fe905f13e110de31192aa815f02bca65435983722ca4b34423984ca515a029c449081e20e201ac053006a08e40f386e309aa322211cccd309aa321a01ac03503e607b46fa4217951609dc5c1404f809e461c15282a10e121c1437f80430cbe19741ac82170472557c21b4217842e066c21bd6970301085e13e89c1290e292c10b43598542013c38487050dfe010c32f865d06b2010c8c3843686b33ab41ac443785425a5c15287090912095c0c0827d23c20a0c103921a84af21e4aae40539dda13546fc89211915013e0299187054a0a8438487050dfe013c021423984fa27044669487042f5de467483ea809f0c6c32f865d0c86085c11c825707962b1456186472a1628242e486df09d2208c0c08e7b1d2e1fac0e881e303e620a405080a5192e013c30b43cb9bda4be212bc14f26c2521c12b88cd2a060f2a12bd7791fed08e632e865f042e158411c85bf03020994b3f81e12b7a06d412b8684847315840a7823906b20f748e883cb86360f2c66c82651b1628ecb998a9687970c6c1e584e92a160f4e648887287970c6c07186471c26043c67e435984424454bbc4239829e46ba110c3eb0b7611a4a43421784fa270446694872ef20facaf392b88303252c66c4053a30e0a9415087090e0a1bfc021865f0cba0c6cb3d81e100a65de488a855f0301014e96e8053063659ec0f081818302066c8b386472a1628240c484e90796330a0c0c19b15bd014ebe1864300a6475c1d3916d2aed014e18d967b03c20fac241818100a62b1456186472a1617242748e2d1571014e1f584812cf6226c13e8adf238a48148e886a7042e336478d823904423cbc0878053006a38ac49f8dde8303120c7b0831b2cf6078439085550b62167ca9481811bd20d6413e8adf18d628ea1acc209048508e667e8c8f1a4634a426d80e2845f08bc7828f8d03e634aa117c43f19fa07dc775421f886e171210dc3c52a72068a071d7911719021e13b881e810344ec537404385ba010c15082a5230e020404387090e0e03ac07786e5045e08e4363975d07021444270860301c6428cb4b831b043611c4a9c89eb1586542caf3835507a628ea10dc3590159038e372822f04ca5414075969706362c54071821b2bce1a445379265043d086e37280eb2a0a08bcb4b80e3162a0c6c07782390d8e5d74851821b06b3429cb3e84692b7648149a2421b8dca08e413293831a9a09b400f95e714de4d7c6f7821b06b210fe0fa81f919a10d667488e13021633f211cc6c12422025c9ae40e3a5a2570c742825f04720a0c04981950192038c913422f845e10fc908422f8d8e5d74a1e4087810203bc15282a105ba010c37280870e161c7438f872f229e3b945d9885124221b1cbae943d2d2e111463c408785ba010c04080ef230e0a9415086e50cb21c14428822f010e123cb3f86290c3e34f41ac8529ad16122a1acc6e50d8e03bc4288d3d04ca54141ac88cd086e0994b4b9102891f021c077865922d2158488a86e501de21442b0848f1a7a47fc2dd40878cb203bc04382652cfe18a430f852917665a5c58a831b1f123c040f98d268a531b9436380ef10a254141ac88cd14de14a421b89188a5315849d485bb029e095c21e43598ac20d64342852d24bd0d662b0944b0b76051c296955d06b1021e07791690ac244543728087091f54e42b0950501d61b94af392650bae1b1c32086a30ce21a94b5291772832038e07192d8810f1584a8286e5289616ec0a3814f0ad6557404380270bb606ec4b686712679021e18d8b1519b203ac07280ef0dca5ee404391af14dd08be04080ef05ba010c37282a10cb22144382827d13822334b3e822f2bea34f2117c08100860a94968921105ba09f407786e50542196442880eb01ca08bc132967f2c6d08be37289c12cfa4b4413e93c322a6023ca6f985f2d96579cc0d8b150b063322040d187054a0b74040801f0116025404b819703ba08bc384843fa5a21ce2117c01f012e077404596cf050633644a1806118d6224a040c2a505420b7402186e501021c24a4a822e863309f48ec80c9087d08be11797c32cf61b9439c81dd04da02941cf8784845f5f0cb3d86e5225e175ca1e421f843e361c18c4081854a0a8416e80430dca0204385871d0e3e1cbc8a7822f2f66614436395b3004e1314a1e82652f4a11147f7422f854a010c16e86e50e161c748a7872f0e3e0a84b3d97c310a208bc222d82f078908be5d9819b230e) (ReplayFast.packedGroup 6 0xffc58f95bf26ea288a092cb3f292214fc97485192eaa1a440928ae526952d3e3d995109037206c7834b3d9dd60a947b94ae58dce0b6c14691db007a2b92595c295024e244c17b83070402021a1ffc3ff0a310bd6093820f05e90ffe1ff98a50d324d2cbaa4afd89ba32b21ffc3ff31492b965f682db051a5eac57e94d4824b049425495da87ff524457297550a3214fc97483ff2122527c07286990e6a22840e381c10d362efa572d7550a3214fc9748b3f07ff03943739223051a0b6c0e091bb2fda0ffca8049c78d2609148c28077138d2b865a78b3c91431b7438c83110e52217c3ce82e51142444256ad27f22e12abe37382db176929be372851493ab29bc9c880d5155e174497092fd12da27540144aaf86ce2b52537c1c92f150bd617a8f5c943b319cb1749f582563b6a4f9cd692b0124ae50e921f04de2972067c41f019e466caf4935692533f9cbdd8e28924b2b240018ac2921746c472c46679f623ea42688fae8c4b17ec1bf45b9851e50622d6c28f0b5914b6312826d257d00d601a8cd887a70f4cb9945278a1a4c942418be08a0743fc1e543658a3615f20c2c0ed1bb90486372944281030d945ea9739155e2ee41b28bd50102137498b818513ea140c5b3864323960d3c57086d71256436441e88470fce1ecc4248bc7162a048453795111655140e040850306ca2f5426e93170d1e06144fa873123d5140e5e480810c860d945ea84dd262e472c1a78bb90a9256545e0408196ce0d945ea91291076417c41e87fd0102140c183818513ea0c2c595830d15c20a54179811712262f1c1b28bd517821274a20869b0e4a3e6c1fa85268a0702041b28bd52252211c3d9836517aa518458a8a6e810302041b28bd52252211c3d9883b20be24a449293170a062cac89c96e511e60c2c13a827902be253c22c87570f4e1a8430486668a070d945ea818513ea2f3c0409129108e1ecc495852d2566140c53781bf04ee51846d88307007a57bc427450386ca2f540c289f5262e0a342dc8307297a140a2dcc36517aa06144fa8cad0ad622b4281cbc70a86140a296c36517aa06144fa931719de27cc52e869b129d0206040836517aa44a441e86d1030a27d438b871916ca0c045958a6f162a2f3c5578bb929d2495c1a794ad121641c42dc85a70a5a1bcc5e34aaf830a03bc4fa408186ca2f540c289f517921cc4040830114de5a2c58a8baf179e027c281c0ef177102061b28bd5225220f42818bc9108e1ecc1b28bd5162a063c040450386ca1cc45e4818513ea2f3c526968b175d06161b28bd516ce0c0c0c28bc90a9a063428192b315ca5b7c4f98cee8a072d9c0c28bc9031a0d945ea83031256190c26e96011d92472c57081c527725f5c8ae418586ca2f545b38303026e24a44928aaf0a06190c26e960129fe193457081850aa25cec60e8bb88a072abc1b28bd516ce0c0c09b91292566211c29f85510a8e5cec3d98bb9178e2f0428196ab030e59bc5958081060e425c0788f9123152abe1b28bd516ce0c0c5578ae519de27cc0c396de95cb0d945ea8b672252211c3d98b15030e0202557c36517aa1b445b38303026e190c26e960129fe2b8458a830d14de1a3413b8baf272e157c9ca8aaf0d36515c509c2652b6d0d965d689f516ce2ea45d98b6317922b945098bcf0d9624ac5d193dd15c21a1c677828d05b60d941534ba997722d8c5e48ae516ce063c5d44bb394262f3c5d7868915ca1b2c5b38bad19e627d25d6cb6317922d9c0c78ae501de2ee45d4d34717812e8e5b18bc9031a15345098bcf0d96408c9ed97130ade1ea43448bc720be288c5d74b6396ce2d8c4fa872f06062ea42848bb91782369c5d1922497531cbc5d490ef15c12ea65b189f506061cbc57282a9030e439c2b58ba90aba16fcb698bc10086461c0b8969297532d8c4fa830315ca061c19587ab14262f3c5dc94bf0d1233bc7ff8bae97472d8c4fa830315ca284c5e786cb0abe15545d78bc70d1253e25bfc0fd21aa433c3ca856b0f5a4ec42df4b638e5e5a2c5b14b6585f62d9a5b1c0ef1782284c5e78baf177212645b184e927f52d8e5b383012bce29ba572cae515c20c345b34ae5860e2b9459582db0dce55c2572c30b16cd28fe3729052834b1a5c2e88b8f041e5a240d29515147d284e56f8b6715ca2b84509828f215e5a5c0e48a6f04fa09dc7308f230cb2074c5e94a1395ca2b845b38b2b06360bec509827104fa4b2c0e486972bc62f4a509cb6715ca2b841868adf1ee609dc53781c90d2e578cb108a1295cb2d9c56f892b208a29bc13e827716c62cac5728bc9031e3a3caa294fc96c70a3437390af038a41dc5bf4b5f8dba0abca8390e2965356c4b404ae596522b945dc4b2996ce0bec5e08b2913ea2cce99081872d592ca616d8bc109321cbc87784e10dce1c3414691db007a03945f695472a0a19648b58699179e4fec5d74ae585b6332a333c6ed0d3619a4a7f866715c92c560e4809c8ccf1bb4a7f89f3195a15ac5e08575178e17345b386ed29fe19a4281966f13ea41243338bce95cb1b445b386f1108e1ecc13e8a6f04ee5444b11913b16560c1c0c18eb52042445a4f9cb67060e0c2c90e8b2a8ccf2f0429786db0cce27cc0778ae493e704ec0de89f30b9224cc5d749f396ca2eb44f9868925f52b9628a837f295a407256fc2db0085292e14a8ab72a19)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xf94044d0251f7900ce0038ce300123a0c04480331f79022695d8f3f000a3ccc77485fb232500ce0b78196800b2d8c6c88417069e11c40048e83000a02248e1803281130024741807119c6105c044821924061d2c3f188390b120672044c0091d06470c798807119c601140588059000e022409b90b50e861ed413f914d048e09743e48ee702ce058c79e94e51c02396c79b80db20ca4a12044c0091d06470c798807119c6011420b80b100b2001c04487db0fb21f2c13f82470f923b9c0b381631e7a53947008e5b2b723cda044c8390b12452a019cf3100c60194033944d1cb63c6421e82e311b900166718d911e4600143dc8ce31e4636440198005882e1d1c3e687dd106254bc10e8f411e3219e40028f3680673c8c6718045082e00cc02c80091d061f0495a81f91dd207cc01e8089015e3cd481280451c023ef41ef80b3245a10dc7a040b381f62f02057c0091d060ccc225839301fe1e6c1ad86df095a172407990252d46051c70088251cb6058491686148113011401280cb01a603547008fbd1cb605849168f4107423cd4199844b072603fc3cd835b0dbe172c30a96a3104901c6227844d1e8241a479e40098012338a017c4170f7500260c181112d323cec0698a231e7a002401781050206408450b80a31cb6465caf083a51e663cdc1ed851d232a3ce2017c0090306044479d8a231e7a5a6479a845500e20224057909b095a132c799932b005e05ec7988e5b00b6057c06980b3008a3ad415381bd017e447c8a692a91b220864129813922a102fe199802f00b6057c05980451e4609341a487510f6e1f0495d80ff06ba0e441c9868909ae1364082883505520b8418940af82f6028422a8f3d02be034c0598045054e03bc05781050a261b9c16840af826e3cc472d805b030616242b0815522663c8c19387748113060c450407183064084b4c400983065a641469186800f023c0038009000e0a8c0628ee880db00ac02280590ece1d24044827300d90026004969880a703f44d6400981ba0a34084400799c6001c04791ef1f79001e00380930012427474140098306288a003c9c91e72024c79e80070b2216347418f3b018a338c79180091e6a4ad41ef8437074a2084858403b87be0d0c1cf4009811e024404989c91e723cf42c88e831c22364467180c51e46163479d80091e6e00ec20684171e660cf495a8ee90bf60f941c1403b80123cdc04780910126272479c85911d0638446c8805919c601140628f23167e00ec10e8f190cf23d042b9922c8077023c048809313923ce42c88e831c223644671844d167e02a46c788308013272479c85911d06023c04880931c223644226833713923ce42088b3f0152365a003c9c91e723cf459f80071e6a00ec6c880bf1d0603146718f230056002479b8b6504e601c2004cce3018a3c8c02989c91e72113459f80a9001211d43ed8745163e20c2004c0c51e46016402589c91e72113459f80a9011e105c33c8f331e320924004911d0f0e45149ad81651c02396c06d810280130874124804b04064a1c0d080091daa46ac1ec80af02ca05a472d80db1c010f663e0839109b6409470040bf83062382029cf411012016402589c91e72113459f80a9049e11ec3ec87c910b205a41ff403b800e3cd40258f3d167e272479c80c1017e3c8c74183d91e6e017c01d8f41049e335201dcf3719c6272479c8f3d00a600ec799405380a61f6c28cc7cb29c900ee79b80bf1d06057c0608f2319c6272479c803b1e32092428c8840807700ec0608ee9046638fc2fd8e6087b3030479189c91e72113459f83d90f11146630491a687b302fc02589c91e72113405487d90aee030428c40079e7a0f6400345198a323c8a1ecc3d91e6e1464404cf23018a238228cc24f04922b847a043d993923ce4226808f0a321f6c3e583d91e46031445043d9849e09c47308f4113923ce41ec94e51e65146659f89c91e7202a423a84111b2203043c48f22800f272479c8f3d089a001c6c880c1017e3c8c28c8ce3008a272479c844d01521f642bbc85917465a6228ccb3f13921e2479c400793923ce479e844d167e02a40498059000e380402381690f921d5c3ec880908ea103420b84111e663cdc846851b0aee134c1eb8f3a800f272479c8f3d089a02a4049809101161464741800719c63c8c0228b6710b22e8e8108e5a96cf2cfc4e48f3901521f6423a847b256a105c7a083d91e652d96671802b008a3c8c02c89c91e72113459f80a9012210440388475043208743ec8ee91e32216477392a71cb60bbc798451980b2272479c8f3d089a146415e804519c5146659f89c91e7202a404987d908ea105c79983d70a323cea59fc9c91e72024c1d48b3f1e760efc1d98f33195e3cd259fcb3f01262d941eb8f3296cb272479c8b638786338a59fc9c9121d2c7e10e8ae18cf23c62511d1472d31272606388e1811e22868f796988a33044467143ff9cb640847004311ae4e51a2184c913115a0c1c2b58afc824b5d5428c8125110a5242092c519024a0c44450812507fe1c644e48ae118360c2436e82770eba23849cb48a1824a0aa418d88a113922b8418481250a32272436e85e10d220ffc10c871904ee06fc13e93971dd61a6c01e97349143049428c83119446100c34887190622228434d85cd0d0215ac10090e3226e0b92511c1250a32) (ReplayFast.packedGroup 6 0xe4e02094b886634e1c35b87f685971c3416d94c7008504a618581288593137489442c78dce0b6c5e24237858e2aba116c2db2ae10816b548b54834f02e40d341a5837a24ca0b3c7090dca1a3c983816682f705ec50589970fa906661b1931e82630294205411b83da000205ac199034902ae1b5848320c2141c102893f0942471c880966a8153100c34896d70ab25bcc0e698030ca2186c4fa853a80db16d42f8402f80da00bc14788f1015225740e081c7041e491492c80d51b6600a2054c06d005e0a3c47880a9016a02742e8868f015600f432881c52f7e046c73086690bf642c409841c391e24eec8da416181de336a08dc68f0ba20a3c08d40b5815201b4017866b016a42bca4b8e60816b0a3c16e82a50e720b0c15d8ab703b2244c2eb97bf290a04ea054cab3313600bc05a8b6900aa02a40558cfa816b626c036802f051e23c405485d10d1e02ac8578651016a398408dd10928c6393205ac5d1051e01b447880ab215e194436381c5007a06f4c4d802f18ca1a3c33485fb2162186cc0d811b1dde03944fb40ab8ba201b416e82a51d925a24334803f0dd25efc10a8296815319acb008d0b1f020a9466b81bf00aa2f42036c28f00da02a416e86e9015619ac05a946301b2173c23c806d054a5f6c05540b580da0a94055866b013a02a416e828f28c603bcb5884c50982130c23993b70e3a5f8a055c06d05ba02a437482a5005e0a3c2eb8ec912ba1b1cb0080b5092e0a9414788f10e720b0415d81d905e65db47ad80ab042e27bc27e84c701830d5404040ab9a1602ac70d40b580da0a94764960105ba0a3c017895d3136342c39c82c10576070c1798f5b0157042c74d40a980da0b74152802f051e19a455b873880db0a3c0369697018201b485780a9035600f414788f12eda02acbd986c7016a5f5c34790af258a621c098c0810237372c43388b52fa502d61479697005e5f52055c28f00da5a5c01797e880db08dc017828f00da4fbcbf4406d80da42bc05481ab007a00bc14788f11ff618243748e1905a6549409882c72f6a4c242e7862b2c0243948d68fe91f0234746df8e271f7e3f2ca788e6f049e02d402c833302c2108a036d0af015206ac017828f11e20b7c09b80ef0ebe08b411b891d1eb6053c17982c91ff60b2cb8c91e728ba14547e88fc71cda36f47be8d191c4611440b0811b015601b2164c02f051e4fbc334945d0a2a3df43308fe1208a41ea11bc237051e47e431f423785920b34ab8422d81de0a3cb4b80c1805e5f02054c28f19020bdcbd28f5b01de14548f78ea2805f0a3c478827d2292270406090af007a08dc11681c903820bc417b85ad0cd65804acf80d5071e36fc05480291fb60cc41c983a126fe04dc077837f1f7e5f347dd8951005e49c45d543a1a15e00f447881c101aa00a414781271b650e4e14782f701aa42bc0e0803d1b5e001c90397a481830a9413e88f1051e45244e082dd072603046754393ab3e5d9a1c7c9c1229203248ec8e45281d0e0e4e095f484bb0c1412e435dac4205a21adc6592c3d0d261fa93c086871b9c1468850867b0c2c5d343358a9e48d2193c7f5218d0c4e206849485c70dc476342e1aaa6474a15cc6bd0d8a12945f6429d8572041213fd5510c0109ce2e9860484bb154c346873684a715ec29c4249af02343a123c60f2b89090676d838483d307a448a421d8bae32d2102c50724d63d3a101c0f13046009c0e09798839714cc82d41c39bfa07cc70d41a18dbe0e3cad341998ba254840e181cb053a1024014417b869e59da0b7c30b07f505b624d843e82d3074c00041678b9e17fc1eb91bc82cb4c042d6416380ee09020abc55f24b904e668f81ed1f050426ace8d1e81ff588400040db9a5647a475840cd8616253a065c30104ee0c349cb40c5993e39540f68e56817f45c49ae40b3816602fc6aa81f31e2d02fe0fc81f519bd02ce7d28d0d03ee3bda058c43505b102be235846107d102260e4827c80e3583c7d9406f98ba33b2019d5850af900ae217848d0aba0dfa004c51b210d001e079803d215d00060048e8319c602240048e8300023ce42da819b00123a0c0008f390b6a00cc6c88ce3005602ac003813700e2124c245844708ba116c2068f351e6e01bc19b87430f6a0fe2038c0011e720f9c0048e830b6a338c95a8f2300120674741403380123a0c0a780011e720024741800719c600cc0cc85b519ce3ef2019cce3008a000479c80c31e660024741815702da05cc0b88e5b1e7a3cc402d91e51e2a3c8c2068425016a093479b833508a61d3c94f4001800e00cc0048e8300e2065c0048e8302de00046718fbd0b6e3c54838910080e30024741819b00670004004814f1d0500161e780808003001479980af0002028c6718fbd07ae36440048e83000205b472d81731e7a3cd4238890f015e380426d80bf1e6e05c47988033012a01c405880b31e62396c33c82051e3102fe208884a800302bc0008fbd19c502ce3928f40800300cc0578e01008e364405880091d06001c8e18f31032e556443c813702a216942db8e5b0e463cf4066844d00021d9479b86751e3100ce0048e8319c600cc04440af801240947414033806604dc0028f331cc2132c057911b1dd102be1f28ce31b223cd40578c930cca0cf430491551e6d02be2fd8ee8806700147998ce300123a0c95d8f3f0066)) (q (ReplayFast.packedGroup 6 0x4f6142813d12260c1cc198afc827b04f45d28a950592211c3d9831327ca28c2189c2c9108e1ecc41e831314310a1609e8285152910660c7925a850b2e94164828d050a315c09e883d060250042a18547184a03bc50c413d85922e941468325091a04f414294bb182e15140779670827b123419282c9108e1ecc41f8ba50daa1064278813c88331a243458a7c827b2e9426e813d14fa1aa497d8a8901de269209ec2c9108e1ecc41e84dd04ee44ec18081bf027a2cac20c8a028dab1b245558bfd28c20974183886b1461123619282c9174a0a342468a6b0daa0a14146869108061bd436086bb0bbe26143188a4b1ed11b5641e878b0a3652ecc4a87150a8e08044d2949b1461123619282c91076417c41e87fd174a0a3403a8285288215d434d8afd060e0bc475a81b9022e543484c86bb07ea596a142c8470f6620f43c58a9f188a09dc1809461037e1a2c183828504490c96192895f059220ec82f86ed243a0c1c5b0857518950c9662b82c91076417c36884dd0dda083c4d7921d0d260c1c9728b61129e15ac2ba869b14ba04ec0de81c7126640545f893d317f1062e34a934a813f062c108873b013e000c1589447107a20ec82f86d5091a297c1928a60891b1ff4001801b0dc62b3424695c1162d123617a848d16dd1b8e3fe801b064a2b3cae08b1905ea12345be46d58422027c0c5800316e20c9460f448da2821b8c820409f8316000c00d8b6d01de2e2404f8b7a8317006c077865303150c9636a957b09ce48e20c5c6d10de20494192883b20be0ac40c58003091a006c17e87bb17b2211c3d98ab92bd644e48b1856b04e21a6cb7f878924151eee0018ab916aa449c597448d94f22904a188a74864b0494001801b05620bec36886f1107a20ec422905f10220c942468c1f0f760bf4a85912716751eee521943115050c9617d832514f20bf45aa432585f61eec17e8b2d064a2cba3ddca73064a29d2371c11707ea1b8a246c6890919027e329809e8f13271c01e89c48d5b0a3cb4b42fd851e24aa158c2fd05621784356801b0592211c3d982190dda051435989d729de27fa359c7311fe11ac613786b08d5b03bc17e430589424eeca2d80ed1e190bf61588219060a0c0417e86b30d5a2d5457397868d67277cba389d88d5b0a3c18283010e7648cc41e87e7024a1ab460f8b892a6e52ec5b8888517211ab618283010e7648cc09282190d5a2dec90a865328ea027c4428b6c8d5b0a3cb5f976b25c90c1618284dd024a1a2c9594305824a1a2c10c8653037e000c3568301209e2e7404f8b76856306fc09b82190bc20ac400d84dd060a1a2c3568125027644a441e884710321ecc2f485c706262734a0e42b1860a1a2c00d84dd0d5a4494af791290a9a0494345883d108e20643d985e90b8e0c4ca0e82b117350c4e09e913a856300f46084145862606f40a2801b0d1213743c486b3060a0ac2359c789062606f40a2801b09ba1acc4ef830104ee0b2420c883c8d670c4c0de8689224a006c26e828d0a96027c439956513260c0453586d105921ba449996a70d6655844ee4789862606f40a2801b09ba1bb434491250f1226844d286d10592152c04f86e9225a2114ab288112d4e15ec8b98a910b2d1e2600d8689062606f42a988732a660c0c164884510222a644ed4145881a1bb4b83940b028a268c53488b113de1034364832f0f565bd440941458d1a1034a059707062606f436488550e36204c3b887b3107a1f2403590730f76051413b8f1f25cd0516b83813b2d4e1b3c37884dd0f1205123e4c9e12b7e0b244db47bb8d9241cc5058201312a09dc5c98b9916424fb41648ac28f73120c9d447b7a5fa1a5c4b6986b00511e6e19d94148f13494400d8a288f0f314c0e98b088f0b5e7c3314775804e1a4c2ef820d0ea11d9ea6f93de8ecb019c4e547518cfe5b8c3414631837218c4340466d9de2214c336474f802e018403280631ed64c9c44546d38b92192436947438e8646923a5c1e300691d268c695ed0b7d1d1e1ee965c8e8b099477e823e8e8711a48eb865d214919b664d81111be51916b3a86b3083918fe3448b0c8c5717ec49d43c5805a53741e240af815e30220f2c3a3074a009c0f2461b89e230d230ac55d0abe0e1a062c0c51946079c6504053abba0624029460f81aa48140a380068c03072415345ff8a162b7a2f8c277154d174e81a843c8b9713b444e458d8b1a172c74081f51d11172e0f581e71d35163673a8e7303de39fa2bdd4ed2f2e26522bbc6cb170115ce276891e8a6718a476c413d86021a2c3c5813d2b19149e37290f489b3197c82444c78aba1256bb8976e89271a242a7848d86ae5d3223dc02908f3070412244739036518222ac1c924451146397850908a1114e35e845195be1c3a192c7190ae2138c192444f8cbe10ba225c0eb22c1057636a86ef108a20449a98e050ae2057434f869d2966165221ec2db04a110de0c78b28816b4bf405a40cb8dba032a217d4c70a4d0c46b3f8310884b1b543c2426b9db209aa211c4a3163910762a7864487b3154c1ec412d894e04b214ec2a90005037606e829c882f150c8ee42538aaa094a208c5db29ed05f62a1957281bf05f406f43ff8d464e221fdc4871ecd002e478800a87f33074609437786ee2b2a1ecc68d08390ade15b8ab682830c0c0a043cf8bba26aa1d0c5d70cd9) (q (ReplayFast.packedGroup 6 0x1a4c4c6872f1136055c2ae89350612251a192c98d0e5e10cc09a805b00be0164192862311fe0c0c231889b0aba253424d83f688c70c0c2a3805b00b2118c2f146238a8e2634397805b00be016484c88010fa6226c2ae848d120e494c47d448d80b6017c24e805906060fde0c387fa864b0c942a3805b00b20c0c1fb880508c71dcc20dc18702850fde02d805f24261a4c4c6872f1136055c2ae893085ff3f34c31421f80b6017c84c887a826b02d407b805b00be04d4438887d0a46087c402886d0f460fdc05a898d01ee106a09ac0b501ee04d417f830311ae0a3cc3841358a9a02d402d805f00b204d44808523100a1dcc0c48142826b02d44c680f700b6017c90b818d0ed61dc4868848d0f62148c09a841b88aa0b6c4344135826a0caa05ac0b512210c2602f80590d120d5c2e187d3083502d6184805b00ba10cc181854d242e1dac3b99123249e118c4a085e311de02d44c045e38d965bb2298c28f0a57083c3499245243e14ac18392ff0d01118e02d805d061210cc90b876b2246493c4af88ee886703dc44143098d26263418488e712f9102e02d805d11de493c48843f781ee016c02e886f249e21c2192c98d11ee3ffc48243098e5e25f2177c50701cd0ad602d805d249d05e692c80eb041649fcb3040f7931a05e407b421f861a016c02f852321d2560209ac30d118503de184813500b2017414780f70dce0b6cab88317043e0bdc1fb8d9a843f1b9c16d957100b6017c177821f1cd503de09a8325023e0a3c18482b501ee557c1fb805f00b201742be840b031e35dc6c08d7d05de19e46bd87251b09102e45288c912b6259c2ba946c864b04d414790b32d2e0ad407b805700b6017c02c8eb52aba0bdca6f821501ca03ac3af840b064a394c6b3876501050c96372898700b6063c64187010649102e02d805f26b23784655810b1ca50c2609a80570a620f5a15ac135056a0c2448083d7851e2592184c2b5116e241402f832711fd0ad6482813500be1b9c16d82b5120203bc41788fa856b0a5402b805b00be01642ad94bd024e0c5c18a8e6b1ada0bdc2038e11042a19ec9eb9282843f1b9c02b805b00b2039416d828d244635b49ac8deb21c904d602d805d026a244447795190db6258a09ac97d0ae2258a07bc21f0d5204d46b8805900be01746d0873b01ee370c21a900e81ef017c09a80590d5203dc15a8dd681ef1aa402c805f026a1cec6b891571b86087c18484331ac21f346e986d509b6134c6e48dd107ae371c231840b18521a5c07b446380b2017c02e8c091b41102e02c805f00ba368431986231b2637542f18d89255207bc6d642b58f9a1d1a10fc3090e761aa409a87cd00b2017c0528d71086635846e993b51b86087c23587bb1b91087e02f80590f4104d63e6873b06121aa402c8135014a028c2338463063e102c3718433251e33c433d86c70dce1b943ea898720861f7410f41358f9a1cec18486a9056a102c886805900ba455c6ce87c9266e452409a47c980ba016488684331ab6369484688cb0f77136c36a440b8d52443439d840b227e45e2205c6a90f9a1eea15ac7cd0e760c2435480590cf20ad437386e50636261caf090430dc6087c219840a8dc71f34354805b00b235cc3e48d74856b19e402b96ff056a13c665d875e88171f743ea42b58f9a1cec18486a9211a102c88c8025056a10ccaa687d509e21b8c48247dd8daa01643928dcf09b635923eac0591b8a37046af84db12b615bc4ab42b58f9a1cec354805b00b235cc6ba87251ade0ad46b647cd861215f23e4c7251add1eee02c805d1b5236943928d9c8f43375c3a3c7251ba51cee354805900ba33ac10782a51b351b8e1858b548dab23fc18588e28d53052c184805b00be25f4488897109e2148c2b7880310c6406c46985fd852a4912184c97d1222016c02e82f5061114c60728ae489e3016c02f805d122223bc4b887a1249d123602d805d22461234480924f11c91236868805b00be148a214c3a12a410c26477924f06160c2216bd24f11b505e6af38178843f36546ed86131b9905e6a82872f05ae12342868179043e1ee421481471ae1123616b80ef2a0a1cbc246968b06fd123639785f70bfa2b7cb2c870c85af03bca82868705ae1234278814b0a621b5413e86a88dab0164347821713de01541aa8c768d53017c02c805d1b5a19d46cc453180b2017447a88911236245c180827712d2170a278c2d72a0a2b7c02d805d09e219d473244f180b6017c735448d8e5e5a2a10fc561029e087a1e3c3c701010b5e2b0872f298e14340bc84830f7210bcb8783eb05ae1d1a0bcc72f0a1a158407595050d5213c40a385c50b7e12340bc853122b51aa678a92ac89e3016c02c805d1ad619d46b8448d80be01646e88d7d022231ea192c16911910c263d18865224e258a142c01d004a61e46f2413d827a316c21e813d18b6488c37382db051a07147fd8b8a827b0a145588ba50592211c3d98bd7174a0c04142813d013a06f418482c9107a1e2c14682f110d6080461c8c4b297609dc38a822486130c2416443138d1a2ac2184ca37050a2e94184827715610c2642387b3050a29ac6a28ba4850b1b4426e8285061204ec0de83130de220ec82f8b15064a2f9c4d7893286272c5462b4309850a0a34460428581de0c241648c4b184a20f427e947a834b1b444d781a530bd) (ReplayFast.packedGroup 6 0x1b1a020c1b900420adc161803f002200b401582db051a025c05080a504be075c1a0875f2a4a00a4061926f2f92477ca2e810d01b25b74907809d1b16161c551957880570a94010c28d00421ba49f782d303b223ac1539311008200ac71e862b0bea04847e78b6a808307643748011051a4c44015862b28ba1454b948fe080570a34875828480430044146802b05a60b3c37381b92cb20104bf592bf0122029413680212b6e45aa015c02b0cd20a3410d402b851a00ac10dc6e705aa4414911402b851a00ac153410387763f82015c02f051a4414008843517ea0084aa78e6080433a1c30096630a5e00ac3918fcb1a3a0eec7f085b30a2d007626e953c802300841cf810300220cec5e6828d007e5ee2008c33b04362f34146801d002232bca6e90a70126028c5fa82d90c5a56844b08384820700840698102873f0084011839f020732bc051810287470b6c28a439f995e086c19d8bcd051a2fd416c81d907450e26aff892c8437086c2ef8caf042a5ff210dc8f10676086c00895f1073e0e24ad08caf07fe46721cfc5d101d238f2120c02300260904a32421b91e200fc01440218436009c012828d00420d1400a839f2f560e9405281df0146515404988bf04360a341fb91e6873f086c1a28015004a0084146839f23ce5eacb0583f71f750e7e146831f857e479a10dc21b01460e7a10dc40b04360b6c1cf80a5005e0c7a10dcbcd051a0e7c1d180a30836086c314861d2541106e1cf80a323de102c16d851507462f3414682d9098218d2205d1a107463eec5e6828d2162187431482992a1e47dc9f743f78dce189c33443999db21d120d9cf4d03650c967e691f486130c6ca6f816485ff100401842e3a15e111490d42d78d961b3457742b58e5e14242299272846b15bc2ba8af6845329940c78a9a844f06240c38b90843f27a45ca41ff8122024c7a541a583820764106936e827f04fc0f681f91ebd04fe7958fa0821b107cac3403b9efa3ddc01d8f78816b08d471f4075ac3a5e84334405f8cc619a42fd83ea80bb1b749254033a5fa0dc4074803309463aca019c37120c200cc62180330ad6155c29a840906e203a4759403381d20dc475980e900ba03c48b0837120c2155c078805f08120d341cc803280bf009c2ab893680bb0dc407891611d660b8cc54837120c215f415282a30d8e316c375868f08460d641e78df700023f243098fe70d4e590cc26405b86021b4a022c049008a07fa02bc0b500ae20f4192405985ba000202bc79d0816016402b830880b302d402c828f00ae231c1fb40598f16016402b80b50dda027408682c9295d015e02b805f0f1603bc02d4059837a244402c805d2a6222ba02dc911016a016402e821f105a22bc4c0809d04ee06f4111405780b6083c02f80b50dda015c90e828f248a03c46408075295e617c85780e9057e57ec497407580b6017c0e0828f00ae03bc6d9952480b7017c3b6891100b6016403a80ef10de0c0c0c3813e821b1e74086878b1222016403a933311110436488805b00ba0bfa03ac79d00e903de34883fd137219f203ac2b51221017e4aa81a500ea1ff43ce805b00be484c07b8227128204344b58911016a015c02d805d0382071c329924f00062394acc8295041e0c1c92290bd0052048c43e84fd2cdd043634980b50dda015c4af81c1038e443c93f95db247e08a49048731247e100c02f805d0b46169c2d590a121ca3dc4707810d1d1908a62018693016a1bb48ea90892695089e02f805b0ffa484c3ce8911016a0174113813b126a0bd416b422780be016c3fe92130f3a244405a805d044e25ac927800311ca0a54107985f2f49089e4af873526d903de03a8b15016901d63fe805700b6017c11385d101ee06f411492130836225445185591dde545413492a700ea02a47ab441b837a1e2c488805900ba54c2114c78b1222016402e95311131089e4c0878b043f244402c9333115d069605a89110d920694113854f0452087c04e88a90602397a10fc78b037a087c45742ffa49e23a2114c0b5162a2602113c78b016a253404e81bd043e2c5444c421f9222016402e830104510696206883b20be1f443ce878b122202d402c805d0d12089c0d2801b117a411c9d788df0d36087c44c83012431087e349820f282e0bd417f41a5816a13743e882270d121ff43ce891100ae016c02e924f11be0a540d2821f2566154c43a93bb024e0bdc10a875e843f2444180830311320bd443a41a5816a1374344883b20be20fc48886c9128e562c18083031132069410f43f7adce261a192d05d12c50c2616480b4844f017c02c868924a9050e9dd8dea826b1ba406b9719005103de04e80b5922203dc05a84330606016c02c8187026a221c9ed87ab0eda04fa09ac433016a03dc0c38303131a016c02c82db026a22946658db51132138444f8551093212d43b78142826b02d407b8433242e1dcc40a8a99113d03de219830300b6016402e8277026a03dc113871502861dc43d8913a826b061c21940f78f1a1ebc89d40b5826a02d402d805f01ee259c184876b21a242644ad4309826a03dc05a843312ce151c482830300b6016420d40f792220c242198325091a03dc4c6872f113615744a240f7931a0c942e8872f016a03dc02d805f242620143d1906f025e102a192c0b512e10c2621980b5064a25ac05a89010606)))) (q (q (ReplayFast.packedGroup 6 0xc0c1bb802d2036439c811936310be21840c1879d0f2a580c4f78c4f0d2602e4b1a8379202e038436b81ef2b365d9205cc201041e411c5ab402d87020aa400d8319049e0ddc186833b06d24f6c05c83030dae1bb4b0189ef2b6a25fcbb281ef04ea0a2401643818552006c186824f06760da49ed81832d9a15ac1bb869b20c627bc62783798dda580427080170552006c2de848302760704263960686ef0aa419d830329520da63d6883f20aa0aa400d861a868706ac09d433b803628ca127c319061a0aa400d86d70de2458c656883b108e1a6c3c887b3049e0ca4afc9761060656d4518424f9466093c22c830d27b6057c05c86a1015b1e9c4038041015a012415643198552006c18686090dae1bb4b018a330606061c914402d8e6643845af84590d42057c403802c85b300cc00e42398bae0ffc65d823925290b56a53801c859f0994b1a42cd877e0202162c46b233d0b0e7908c2285830824aa99178857b0bec46242998d1e06643af42978102007402a8ac90636343a142d6cd27924a02126c18726424d3c9ed40bd91e20a3c85797b3242200f405a97ce80ef0c345bf407380e601dcacc82952b3e4914b848123124d01b612680bd00d9015e275805680b3074c02c427f80ca019c8e7426d85365cba129c417207e303a120cb83291e5344259423b837a271a11bc5471025086e321972d287d077e1a0965283af25d4a7d41a3912e05d67a18a9282bb1cbc56f8a3e82b7173c5098638827f0b747c0411da00e163c758406f827e01ba081c36904e5035e04e801d054a00aa062c1a52ed9030e45382b112ed015e02b815c817f015c08e40b380ae0af2056c05726b501b602b874c8083015c3ab402d80ae1d52015c02b005a196c2e786e9073618cc14c92fd1bd63b22016c65b0b9e1ba431c88330eb2076c1cd85cf0cb618e49d0868f25fa3e6c13f80bf24fe4232015c65b0b9e104437492fd2396035c75c402181ca2fb200ec081002300ac16d80410186007401680ad116a0c642d082a5004200443348d530d2601b439c80b305761c944f5406d88c201b2061c6e9005600b416d828d0bae565c28a40ad80560a9416d8021002202b43359031013a1a5cc4d827d11f901b613e86a704da1ce2016c02b00420b6c0088d3d034600b406182a520621c74390831900da33fa061c0210022068c69e802b05b60a94818871d0e420c647c9806d8cd602749d3989a805b0084008802b05b601b40d18d3d054a00b4818866b07061a5c04e989b1f263402036c0210022068c69e802b05b60ec41d682a5005a40c433583830d2e0274c4d8d06808300ac16d806d0082066c27f890d018501060368021002200ac0208d3d05b6122c0d1866b0bf24d2a061c02100223372020c06d0042004469e802b05b601b401080110082068a036c02b05b6145a020c48b005b5e8c335402b804200444338dcb005601b474f402ba3b600f401080111b96219c0168c7502a601040158d63145900ae8ed80210022219c6e5802d18ea030c03e802a818700f40a9848b008316cc45a823b252100b6020802d004200444338dcb23b6010445a83192f8e00ac03481830ac2055403185a101ca03bc01e90dd051a408428a86e71f9e0b1c21e95470432070490881350a5a4cb4127845700aa3444646815b1a29010601580ef004200442888dca80572434015802d804200444338dcb0d1e22d2015c011004200ac3738fcf08a208da015c66b2c0253c2010c02100220a3401586e9005a173c02082db05824df432085fb0bee518c1a0802f2eee1314be589d526964bf43af82970cf209a41ff83fb014e05d4129954a8083173c374828d28c60a341a09045098a5f2c8ed91b50bf623c4475955b0e9d00b601586e900420a340168041007e034c42884c50d8e18bcbd54041805a0b6c335402d805600b400886e900420a34b00834100820b042eb956c805b1ba414682db0686427c4bd84bf2f661b1a015c02b087a00ac3328db700420044146802d059a0b041a080419f9634746498102805b00ac3328db7002200b47e58d1d07763bfc330402d804200ac3328011051a0b14152834110a2324ca0a80ef005a10c48df80c30e6211fc24388cf0e7100ae0158041054a3b22020c01100560084020801d1f9634741dd8eff1fc1010600882db1f9e3a1c0699312805719a42fd92228043008416d80410cd20104015802105b60a3437480c503be58e40ec861f007e0a3433596cf2fae075a0efc2db007e1ba414688eb057619ac2e796cb06ee075e1a0875f2611031613e8011004200ac02081d7051a03bc374860905b60aa41a0885128c60274017989b25fa1d7c0ec910b052e27b4137867922ae55bc02a8bdd1916340c68488370189075e01f86e903ae60a407985cf01ad075e01f86e9051a03a426281d705b223acbd541d78dd20a3430f86c6836b4944090c57b056228a2086c3791bb901060158011051a01043748411021a0d0401f838101de132ca92808b012a065c336410d80821ba4015802105b658048a785cf0d2a6192020c041099601041d1802080830044016802b00420b6c020810d005a0484a2e8ec90a5e558a090c0ef02424b449a44121afae60b4297866d1b72470439c410d803e009c12080ef1d9214bca0a843123c619b2020c021051a0b0c02081df003e009c0da8241098a) (ReplayFast.packedGroup 6 0x1a6403e95e703be3b94bf64255822a2c02116c11507520044580411585320c0408a821f058209543658015045a501a160c11515421b2c10d8115002a03bc12a830d28da56fca028c190ad61eac09293251032530404042999542045600a821b061a04545f98299188203bc60c818f268e30aa14cc5670e5e425a08ac40d022a0054116c0ef17c5045600a80ef045a005418686dd055230641ab811505f60bf45a9422d802a0c343218655045a0204077821b0dca57246208c191856449c93a9682845316245479173045213b493d42558d162a82112c07319d5086e11292fd0436313400a8b9516020c6455083012b7e1eb441f809d06765b9c0e280810532312a112c21b189a00545ca8c471602194c36b86f1107a20ec423879d20be1e443d993af203656fc22c8aa105fa2d4c963904704aa566a10dcc4d0582086c58a8c4684370b04626821b013a311a10dc21f1542313416488470f6620f43c581bd04362e5489c962306020c1c1c182250402486c5a9421b8582087c550801d002a313416488470f661a449a593192ff2120c03c831d060e213c805821a863b588c5ca42c185820c740df8aa0863b313426e82c9107a0b0400a81bd0e6a0c72177c0ed05dd0c7600a8bf301de124c60c42c18bc23134164883d1032137400a801d0582172489285eb063a1a1cb36834f25824d2a160c28d002a3134164883d09ba25cc62586e90bae1b1c18e869301d603140d28c1909262fcc2b3934b00fa0ffc0ef903b058237ba18ecb95108e1ecc41e878b043e2a8489c868b2c460c04a3e8b52826317443478751254e04c423e4319962a3132089d129107a1e7418e811305c909462e8868f235256dc3a881992c86486a113c2952b3e0bc49ff82f2843b020400894ce82f7197c37395c882271a6c10e410386ae17b420e4015802a0de40898a250206531c113819b04fa087c2be920b1d31040e0818c47189605ec00a8aa116021e045ca422d8c92312a0ddc2db04a2065e14682db05aa142c83c4015972a05ec00a837906322894580818721ce3ffc905417b86f2040c21e837905b6044ca63819b121a15f49058ea4802b040c6238379020605ec21e801513fa0c646208a2517e62c042f187b32d9a2e5200ac3790e5e00542ae889a802b0054321817b06322fcc6258019183100561bc81130a1a05ec081819701e200520cbc3790e5e044cae4822d0e461aec35f86bd20221434877817b032e49cc15280e930d20d84b67802904d606ec1188738832f044c1bc850d02f6040c0cb422d82260de4286817b020615740cbd7c3032d005600a8197870e46420bdc3790226531c4fe8bf302260de4a6383190bc61ecc6208b950d121b2c1bc86e5144a5b349ee96c916020c1c1168b52822705ec040801d0226289c5cb82dd00aa061c14b8cb7051e35fa08ac6cb0d12178c84292d521561cfc35a988a8227065c00e80810206044c5108aff172630540c3805509f604543e393da8227065c00e808100aa0c8c4ee8b8315a60d5427d95d70fde1d8c08980fd170d0c8e040819700aa007419189b313622bb40c3835509f64f9a191c323030e2892191c19701020c8c27d84ef180d0c8e18c830d06561eb43b094270101065e0cb808104fa087c0219792832f065c0818323003a02046db86e52182066c021857d06ee482c7124323832e0c8c0cd8db91ffe1cbc2ae850922f6615a191c01d06460dde074810486475fc42ff866c832f0074040864306ee022c04a88eb11e24b0c481887f032e0c8c02a81871bda4e321bbc10306ee1c7434c866515be1b94bd984510e1e15f40cd801d0102461ca9a84c10d8e0a3c18d8e251166387c614835315710dde1bb84c92d190dde081837703820a9415183810e3e1bdcc284381803a1c8c8c3855d03363a8a1bbc043054e0a44a9283770f861c0cb9b4377854e1afc228837707021324381889a87030a9c14896910e3e5dba1bbc08109961e6c3084043803a010a081c37703921a5c1c0924901d2040c07887b687030ddc1bc8455144a30646158b01049a2e521bcc17b18990dde0bd8c4d06ee5bac1bb90b9063228941c18c191b4e30aa1bbc3772e620ddc00e827d15422fcc5128b01172a27a41c1806b061a5014b128c5e86ef2e54550817b003a313434a8b0128da055c905421b96a22a74a888b9282f70e040bd837904362d4c1c2801b1602311cad48376870b2d4c55082c9108e1ecca888b9482f75cc41c2813b037a0de43648319137e4acc00d8c4715422fcc512868f0ba205ea1c2c379070730b4550438186f20c64040801d06750de61bc82c9108e1ecc10d8b53172a5abc5124379962a006c623421b851e61c410d801b059220f43c5801d06326254100837907021c541c1821f04490e0e4cf8a77015661121c0c21b00360b2441e831928022a821bcc21b312a085400d82c9107a1f9c26e8319037a522409d816106f24acca9685e5111e2a121bcc1bf30890dde9d08c4a8437086c00e837701c22bfa1bbc01d01020c6458a833a86d3186430b87252d690cee5ca89e91602195c89894a88437311c04e81bd0ba22c543648aa1144a2e544f4904b17e64e8410d9129108e1ecc6a44319944a0c0c5ca429bb0a62802127c1452ef90386154801b005a2e8205cc5df0046085414d826d2a2a4f2a016c30d0552006c376824f0676)) (q (ReplayFast.packedGroup 6 0x177c14c43778036038456b4205840a2e621b5c4e501010d76154835d18b50d6e055802e86ab0c04bf7948286a3473486a41798ab6049c92c886b212222b410381790af237bca7a959e82c7048c10784292a421a040b185d7211d0d2e24d8549082508e634d8238858b0b1400e4057927a015c5fd40118752004219dc4c52f910c9e147860f2ab90c8e653851d1a610b9e69e83eb01010ae6055812483770c5c0e541b9a98e30e2054c01d015106c636592e282c306c405880ab037205840dd832282c31784af68160837302c486d819b0bc206e4af682b8836302c45aa81b10abe120c05582e70f725c3c8e28db922f63844348902d15e90b9e3978b5c8363000c164883d0fce02ac19340b1815602c40d882e716ba0b2441e87e7064f2d144e8932116950b9e0d880ab05ce0c8c24185bd03062e9ca9f87ab184e28e43f3932118790c8e60f8a2f18662ccc5cf42e781620b2442387b3036202ac0dd84830b7a060c173953f17190b9e2de81830592211c3d9883d0fce54fc5c1932113c906ee16488470f6620f4b828125183e4bdc50a96af171106c605885e1037102c62f080b082c30c6c0b040b18636461c058932502c30b7449297508163461c17340ab8156142c0b0932501620dac8c380ef2d7643f425181b10d2206ea18cc19b145227bc74c41b1802a0b9c2b7831b033606c48b38647031213b476641b1833606c2173c31b03360ae650483ca836324347574161815603bc28596bb0ac615f43bc872f09066092055c0b1015606c404f81612bee03bc058836b12124e8434a93bd24921bac0e281cd2a4a377450f834b05461b1a0d8c0ab01de05844f1801501620dac2b194290066310c15c82e709da0b9c18c86870d3226a450381b08633127418c83f5087611c42b98b1286330c9c6c68189137902ae348856306d655f483086c50a0e1f0c07780b115b202aa15ccb5516164e04619416181de1a440b041b1902620340d84161851e0dac0dd80271b6605820ddc5632afa02e4a9241b59c663abc0858d28816303bc15c81b5037602c424186b2857302c415c82a506310c7673e8e4f0a3a39e218cc36b2c360f9cb0942b9a74202c41b5856307f20f9c26782b92c3506d60588483036a0b16bcf850b03730b5421e41b58e625cda058c0b10d320dac2b181b52e420c641f6850b0f0906d605886992baa01ec2b1836b2afa538c06284ce83633bd462a40b181620dac85f40b18d2202c40da836b0ac610ec0d895b72c6a4a5c72041b18d22575401b80b1036a0dac2b1843b080255f40dc90cb07da0bac0d841b9858a57841f984c105d506d61b585630d2210ec20090fd0a161b048658323252906c60748eb30cc502c61b585630d2210ecabe95d5080200dc88080b121fa418417581b901de50b4a9280e903563acc0da8cb081631a44aea803706d6158c21d867b0cf255f4200831d0d7a12946ee896f036203bc01b807f0f0647bc0584323858a0fca18ec0371f310c661b5856307b6298a14cc1ab0ea109d6c4397d8815b156400a40a9858e070c05482990dda0204334809d310e182458a827d0dda03bc36886f11076211c82f87910f660c6418e827504ee09e452489a7061a406c9d793db08b21a840af80ac863b17ec16e97c686331b44378883f162a20b404e81c50d1e1b245368adb13ca044c12e8b2502c22dda14cc1c301520b1c04e81c525fa5f5c8e541c38cae0202054c0a92ba60b1c04e86ed0632070c18e86688387073434780812396070c8ce88b505310c7616383192ba6027434780810bf6621c18e88b51b950c76163809d310e17ecae9811486330b1c05495d3013a073437680810916070c2fd8669310e219a0e1c0812396467474340a98dda0b1c58a92fd2ba60c8c0e186d10de220f43f380a92aca00bc37888470f66542c10b832881531bb458a809d0646020427c831901520c420e1d5d3058e027497e8b150dda02043688b8309f21bbc41e87e703860c74191d1b5005e3b7a18ecb83063202a4a6897af09690c662e886f50cd23b7400a4311893e00520e1c6d101020b1c5c184f90dde20f43f395d3162a02046068b77162a519c1a88015105a070cb8042cf84ee29fa165c09d0ca231f2163c6ed05ba0204b0080550cd63472160d1a31691021e18680cb288a021a14cd3152e520ee41e88d1284ab1b9c38642298d1e0c44167421f931645ba10dcfcb03e2344a08ac867010100565ca8115002a311a0efc6e50e5e0b2a00ac21b043e057400a80ef03be0c3436e812506b609541148a9a84ab482ca3641df83be2c020aed4c702b9087e0ef8b0118960c3410d825503be00540e982991542087c13e80cb0d3661d42e8868f0cfe3c94a8294df1f9a3974620818f1d010a6610d8255002a077c07f8697209213641cc8709010203bc02a8c1909f633b212ac115188d077e10d86e7022a0054911828d003a03940ef422d8cbe593a0efc21b188e25cc32f81c52376472a08ac21b002a077c08a82550dce488c14681c701ca25cc5a9920d041e1a4c1d0986e822b045458080150436178416341df8436178400a81df058e04540ef830b05be0c6c5228277037e09f459e41df802a086c116808101de0954373828d05b630640ef8299024a14346da429984360a6491181bd05f61b2c2c18737103a1fa40818bf285331784b3641df8ace) (q (ReplayFast.packedGroup 6 0x2c6001828d0dd2175c36380110d321bb49a580b1243a54840dd92448163004434c86ed269602a4001828d26321ba42eb86c7034a04842be80ab002a125c1648513087e02c2090c9f92505044e1068cb2820b1aec37a40c38ac6508a028c5350029004609082c9107a1f9c40c810505621624061868b015202ac329816f0022014495981ad168a4c6c08984fd095e093c00a42379c7600520b7c105056208dc00a816f02420b2441e87e70dda2e3405480ab170a2e0c24c824f890642fc1a784b6846f05bc09080510bc20d0c1c3416f820a0ac42c480c28243041415885890006030a082c01100a21bb436480a9049e04842c4809f059220f44238a4d0f66041411b80ab024a204cb6486872696601a082c1210b12194c05480510bc24e1408282b92565048653680c300a2093c32980a901562a2c00184fd0242044c0b78014849f004452c410580a2027c1588a670592297c526883c8187030c08280ef0592211c3d9883d0ca6093c5c1849316ed093e3298011049e124c528424f94a62cda11bca4f06160e12082c65301de4abc09080510d92204c008831b0bc2039411b827d0dda0b741638f731f6632b48b1856b0d3604140718e1d09a6136ca9d83df1f5108dec1e950a82431784b7a80110bc2000c16488470f662c1c9c280a90da244e40558121042e06be37980148187030c00d80510bc202a4157800f0156141c009813b1c7e06f40d7824f046e1a2412d4237859220f440c84dd0d9217bc1a79267046e005212dc0110d0e1a2cc21867f149e1a6c066424f81520abc05585e1049e1a2414d424f8d92014400d84dd059220fc41e8819055e02a4055824f027606f400885ef059e0a7418589c2849f2654c2189d7059e4c6a0d6c2c9169e211a090c2c91076417c06688f30d3615ac2e696f48187006c26e801100a217841588a6716aa0484b724011835a0ac4008812504b6030c4d08553068629e2061c5e1035a027c158801104b6030c0928715059220fc02886c9060a00541a1824e84b704942a585410a9a005496d830506862662008c1ad013e0b2442387b3108a204426e85e1056201441c0868904b60e7cc03938511564fd428090f3245e47f4226816b002201b21cfc1ad05622a9a12dc1ad05622a9c1c0839f002a06b404f8c7105922114408883d0fce137428083a33086203c9bc8471093e0c1c12d8b828747140420c439f835a027c26e8051110a244c6008fb930850e060d6809f09ba0144959435395d6535c5f441ad8ca606b402888f107020b2414a883d070600541a99401141d0d4e0d6835311e20e041c18015059220ec82f883d0ffa0a542a1854517be303c05497f90d2215842ba90df060e3ad41788117023e085410990991bd20fd49008440870f4e140898b828707049c9dd826d0ebd0e060d683530da20f5c378883f0bc2000cb7a80510d920054ac5912d0a862f7a1a9c0ef03590c46b7a89be835b0abc18881ad068702ac05441ad8942006c2f0813b037a06b437482c9107a206426e80a9027a26d48304311855e1784054800f312a02ac1a142cf869e0d4cac580811e120052157c2af059e1a2c00d82c9107a014436496f110250b3e00d84dd059220f402885e129ce48ec16793f713323d4c53a42cf97b65502157c2af00360b2442387b3059e0c442a889a686232e0c1c0899a859f006c16488470f66014418882cf17060e0610b8d488623006c26e980725650b3e164883d0fce27ea157c01b059220f402880a90906500400d82c9107a206426e94d326360d3c85f424fa392562c53c41138a8626fa028d70100a2093cab284fd0e2e044c26e82c9107a1c6402895652e9a0d3c249977d0fce02a42428310849f044c1278381057e039402880eb11e20b2441e87e7051a1c6437682af124e002c9f082cf00290e060288113059220f43f3828d0e321bb4a5e8015055e127c167cb83060223b2157d7691519093e0758113051a1c5c2f091db037a073c0d49125142e04f2089c5e10dda006c16e8113051e0f5c85796472bde00f40e781af283242a405286b08227044cb7c40518bc202a4055805101de093a028c6d1015202ac38b85e10a0e003c32982af0de2499c077883d069e014409d400f8152141c05584c7001e03bc0e7813a855f02a405585e1002603bc09d8e3f312a264a14ec34f0ca6178455e829d2dea0abc167913107090b3e0548b8320c24acc07784a1187d0abe55e82b114f2297c527858b2dbe163c656429d957a194c2f096f516ee0b3c1c285c1096228d2089c6530bc20aa436b829d00360e04378883d108e20643d9811301de5bd42f782af07060d5c55e8b77070b0b3c1944383af0e085c1948b82855f0aa4a8583573025044e36b86530552006c378883d10320e0414e80ef0706178437686530dae0a7415482c7013e006c378883d103220ec3c883810d26627c07783850382071c1d1831b055e074c1c381130bde0d3c07282a50ebe3ecc5388663073e0922089c71730fa1a240898c0287471ad4144987d0bd10e7e3499149089207fc48543878bc2171c2eb988f0bd10e16154831b070a0b7477c438585520e0ea8598130d1238321c0c6530552006c14e80ef0702542c5e5981287031bb415481bd299e0a1c36b86f110761e4418d82af03a2574c7b2437986c60a6697e900a81cf02ac01e80e7004e) (ReplayFast.packedGroup 6 0x25e2086d6f3214503162b580a90186120c2af80d70006175c13f86e90d8e253c1838c350aea005420190bf0a720dbc93f902113d9030e06b8003059220ec82f85d70186254c34d970312f1030e348807b01ae000c376857d185209f49a5831880f7175c37486c70592210c3bf84dd01ae1bb434988d9018a0ffc08984a50156128c040866b2cfa50f4208863703a260fc086807b01865f44b778679047a06f402a81fc8227071c06280a911b21a4c2eb86e90d8e05bc08982290955044e0898120818b23642eb86e90d8e035c00181ff034a0314b0341ff81ae07fa108c93916e507fe46c85d70dd21b1c00180c503fe2d020d2c8d90d26175c37486c7059220ec82f883d0fce035c00180c503fe00540d287a50d3608448ed93e12882302a108c693034a1e9435185d70dd21b1c0ff8621041207340e388d901ae439410885611e9637bc0aa82a520d908462eb86e90d26035c0d287a50d360734001821084531ba4b8a421196ae28cc5d086d127a906962eb86e90d8e23640d681a50269073636397092a420844aa441c78d26175c37486c7092e0b2406b81c7039a04940ff81d484235484107859c83ff175c37486c7095223640d281ad29a9075641d905f107a1ff400180151852147c1fa8c850f49073646c85d70dd2031436341c781ae23642eb86e90d8e125c164883b20be20f43fe8003015206940628121024a0054614851f07ea32149b241c38bae09fc04880a10412273a0ddc2c9000615bc9208a56835f035c0019837154906b607581c70275035e05480d70452196c58a86ed04fa0b7473041a7854a51520bcd40b256503360548203015603320b5c6f3184105665d0814380060bec9599839184104b60018b56811b13d4919883d0fce5ba2032c0e525fa050a00dd67706da070a008c1cd0139000e0088003011a006c36084a3094204b409d8693038201943a8412d81de023200dc08d00360842094c693047e0b84121401b80361a2404680030bc21bb426e82c9107a2064054828d01de04ec0de85e924fa17bc2e3834f20c204a4944819b1242198c7534129811a03bc00180cd854a04ea032c0652ed9027e94582ea8037006c0018b768037027c001808d002244a441d884720be1ecc00d830b22c61a6cb7f80cd227209c4479856b2d5e44ac4ff8be50f12549c00a40cda27209c4054850705f2131a00dc179013e000c04680110d26083c00d82952b32491418391630d365bfc91086810d8203345f492e517f503362ae8ed30a0e02a200dc01105fa006a04fc003011a178437684dd058e027c28382dd230e0d4a046c653011a033400d8011000608643688aeb127a2ddc378830d107a20ec4239163195a1e743c887b308b20bf459b8f952b3654fc823913902b2069a046c0cd0036004417e812d02d60334a858653019a2e0c17d86c9225220f441d8847107e1e7482f87b3011a0ca400a82710036004434986d1025223cc499856b047505ae5a2812d8ca62f2a066c4dd025a2f2c066812d02d605e60018b3682d71b440088693059220ec82f883d0ffa000c14a9599041e49141838117129e2bf434d856b2dfe1a041fa9213002a0bd4295812b0276071c49b40cd825a0b2441e87e710321374322812d0592211c3d9800316ee0334b578a04819b0b2406688470f6644e441d905f11e6004434d96ff04e215ac3688789035d04b60018bdf00060b24008812d02d60a540bc801517c652ec607417998e205e20b5d77b025a0044164883d0d9220fc0468015051a03ac05480033106206426e8693313e05ac30493d124fa0d3c0de80e51552249cb658a710ebd05ae09682c90d9220fc0468015184a0044075989f01ca53540d284de825b000cc4182c9107a206441f84dd00221b2409d81bd0bd249f42e3816b038e07040d6808d149a204c00a8c1f0aa6260c096887715a906b6001813b0022071c0b5988309ba0b2441e8819037a17a42e3927d133a1ba4984416b89ba000cc4182c9107a206409d81bd0bd2171c93e8011038e070409e86e92f7e04ba036c303108e1ecc422881109ea0634ac1859b06560cbc226816b00d9058604781fe8163063492640af8d321104515843a800702a4055801100060b2441e881909ba1a642f086ed263202c433180af037606b40ea8209041e05841a7836f049e0fd41fe8403084e10ac84b873128d609046f7903a8483005405480ab00060b2441d905f107a1ff43f3879d1032137400886990482212412d85c902522d0a12dc5e70e2a094c2ba8c0e849f004434c80a90156000c16488470f6620f43f3881909ba19f436085c70bd6179c0de87152e921cd471c84bb16060904b578a1082c31784331824f2a0205842af848323010586055819b2e0a144c4e98ecf02c215f4aef9038849f02acaf0824e83ab1a642f08663015e02acc4b804d0d02171c0ea824f849e1cc4289842107d1093e24183ec83ab1a641a7842b237217aa0d6c6990bc2198c05780ab1032423c0ea81ad23064cdc8bc81bd1ce2144c24183ed069e10ac2f585c7239d06b634c908f0156178433180af0376548c0ea82090cee19e486b83f10a2606b439c40af815632ec85e835f02de144c05741bb83821cd4b3d40b1802202a4001828d0d324c6437485d70d8e069409080ab016205bc85141ad8d32473c11990a082df120c2af8401289d))))) (q (q (q (ReplayFast.packedGroup 6 0x15c03f800b0dda003c02c866318e21374054800300da27bc13e821500f21d7cbfc80c480ff002c376866318e2137400186930d2227bc13e80c500f30a947c04059801e000c02c86930d2201e4a0f8311155a0c045d0407998e20e0a02cc00f18e2002c02c806d042a01e49dd875e80f3000c00782c9107a1ff414a8c2915fa0c1c179811701de030a036c2c9108e1ecc41e87fd00060a5400782f705e2045c0918127060e00544a7869b0d0240541fa80ed24262a1ca308b8280b331c414a805785ea083c1128073248a503cb7e81232836423c4e091d9074201e4c31401b90ae0052007c01b001e2c54416807e8037021c00d800f0d1e174458a80590276071497e8057002202a4c0582c9108e1ecc41e87e7107e0a343648715181a624c046946100da0c1ca5d84e71bce3ad400a834f043e04ac538408d8036003c58a80590276071497e8057181a1c5c04380110152602c16488470f66023419483071ea9023602c800f162a4bf4008813b038a02a402b980b3126269c7a980e2810f006c0078b1500b20b2442387b3010e303440b95112a7e061c4d34087801e2c544c9807f801e4bf4008805902760714054805730165c6a03dc0a124622ec202bc05700b2003c58a801b09ba5b4441692b280af002c007801b00b22c541648845102220fc26e80a907521b2438a8c0d00da01ec3468057180501ee4d380b1154d01b654b8be904ba286a007c07f00b2006c26e82c9108e1ecc001940b1076417c03681ad0d264b4c37687310e46003c959985b0da201ec2988b57000660aa03dc0032816137400a9379060e566403d400f8276070400197610da214c409785690d76003a03fc00300360b2441e86c900fe021c046970710250236005801b011a23c4376866300b20a340548693019a56641078315062e506c6f486bb0bba5de4c4b83ec810f0234478805900360a3400586872dea06b40669599041e0c54a0d83a12f52021a046c00316ae28cc61a96ab174101fe00586ed0cc6016409d801b09ba000c50688812e8a033482882a5254501ee00182c9108a204451493a31852165c102406d800604340a2881f14f62804ba18b7280b302a4055840d00360b241d4800300b22c5403d8c4f12fe28cc610806d174101ee36880a901560164005967b0dda2c5433180030d224c643f0907100f605ac00a407b8abe120c201927f0a6a168c5f040598d2202a4055801b05920a34005805900f6021c2e8809d002207141b681bd033e01a403f80912ffe506c1008015107a1e2ca69882d2976038c1118a96810f0054368800302d501ee348827d0152120c98c801b059220ec82f828d00161bb437a82cb0806041485f86c10bbe198c31894b10e7101663489319015202ac206801b059220ec82f883d0752000c364805905962ab4627897f14663084b22806d2709016600a80a90156006c001805907ea00c4627808d1841016600a82c9107a1ff402c8c1f2416105a02cc4dd011a1094607402db11a56a440b401b80f62c54005802d156201ec58a800b005a02740de8059174a1744347800b010e56fc18987ad180620fc00d912880b3002c588402d80f6002cc3a86ed00b200b403d8b151492035e13b8ada805b01ec04e81bd005a5b9c42387b31376352456d402d8c9a44f2007c003041e0a3c90e82f7307e0c1c0958c291959002e06b80030016003c0779607246620f43f3802d07ae5fca016c0d70006002cafb400f81ae002c007802d027606f400186c901c20ddc5238ae9209626da016c0d70006002c01695f6818700540928c290a4233dcc23402d805a035c00586ed156a16e2016c5d704fe02440508213139d003e00795b50d4a083c00585b8801f035c001800b0d922b0c0078015005a030c5f780e12ec22ba457c863f277d030e016800f01ae000c005877502422b0c061869b1576418a061c0c300065d4c3ba801511b21a4c16385d7009a19f410083f5211a18ec32186f1107a1e743fe82ef168261242ba811315f1030e0018ac30d261bb439891eb018504862eb826503ba1a9402640c38006507c00a86ed018630a416182c1246612740ea402d801e002c06b82c70dda02ac01688cd0e6201f40e183ff11b21a4c3f08def02de05849c8828301aa11ea016c015000603849388aee801f035c005800315861bb4007869b20c6458cb888121005a5d5a090c00301de581a089cb8d208e2d22061c00304f5003e00580d70006003c2eb86930cfa1024b7f88d90ebd01ee001800f81c22c32005c28d0dd2035c2eb80030186003c00581252b66507a005c07b01ae030cb7a800f00061ba426e810d0bae1b1c24b8311035e295c0dd80150952002a086c0032e0e05e2007c0d7000601ec06196f50bae1ba436382c910861dfc41e84dd0d9227bc08988f1018a04340de8de52bde1c740fd81d1024223c405486e9070612aca86800f062a0c5c10a8b59032a2dd2089c0032dea0b2441e84dd0d92295c409811301de2cd40a18b8d04222e0a089c003022656cc506410da362000c03d80d7018602a4b7a85d70dd21b1c164883d0d9203146f295ef021a0486b8381132b662834409411380065c1c5f78310821b0e0c255850701cd0316164883d0fce000c09d80ef0706581c00a8b412f0a0c42061c0a901561a442eb86e90d8e0b2441d905f018605bc086869b018a) (ReplayFast.packedGroup 6 0xc8415491d903c619244a1830d17490b3e1b897bc856f0adc03b825b01560f841b8864928fe520461a8c4f174213b40c791f12e063b3215bcb1100ee190c61c82b70a16007215bc6e70e22314c5d2818f09da2ca45ad82b7071e01ba03bc2cf07c20dc4177960300ee0bd43248ba485eb01dc17a830301de192451b42f580ee0c3436586432b921b3c39780ab0aba1924c478c0301de4fe42a98a3680ef1cbc055855d17fe30d45d080ef061a49745198687060633cc355807685df0b3c1b882e18c86580cae486e705b32c443248b0c859f190c1618adf216d0b2e2d480c7059321e411b42c384b604ea12ec37d2c0108ee161823b1a3209cc6f88fc684770b0c11d825d1be2344a161c2c31a3a132c7f0827f1be23f2a161cfdb1a3a08f414b8fe11f960b0ca6e42c7852e3f6a161c4cb0a2a1cbc28a8a6f0e190b0622d88b8857302b4108822285630ea423b40b3875202ca157c3a9072102061d58080853b0ed4040429b8766020214cc3b101010a5e1db808084ff0eec040427b87860202139c3bd010109761dc808080ab0154040425b8c9e0202128c6550101093e1e0808084870ebc04042418792020211fc3ad010108f61e6808084770f44040422d89de0202114c38d0101089628d84aa8267146c09940158a6e0052111c5390029087e29d8014842714f400a421188060052102c407002907fe204801483fb15e400a412b82560052093c127002907ee253801483ab12a400a41d18ab600520e3c5570029070e2aa8014832f065c00e41038d12040a0ddc2fb259501ce0308072817b173c05e41af87b654aa0c4c4e3031106b619f833a82df1a440b741a78ba208b2019d0b9006506962a085988313152451e416b803a0332046d4bf0f56352203cc08d031201e4055801d02d506261ad8078811b02442a9808680f3015c2a8808680b3020402c80790152023418180e121cd01662798059031201fc1819583031a43b20c4c4f3095a049436e818924f5016627984ad024a016436e80e124f5067e80184d51c6906469c584db09a2381a0c5cf871cce14747c54179878a02020b6c5ad0ecd05ae16e81428007000c1ae416180060d520acc00318b1051600182d88287000c14b4033800600ca09fc003067904f60018b048277000c62d413780065c92098c00313cd04be0019860825b000c593412180065a72089c003203d04360018bea820b000cbf740ed80066002073c00331350386001925081a3000c54040cd80062b22062c0032855030e001898e8167000c28240b1800630f2054c003173d029e0018ba6813b000c5bc409180063012046c003145d021e0018a3880ff000c56e407b8006315203cc003161501d60018b3880db000c52d406580062d7202fc003168d016600189bc80af000c613404580060d3c1ab8c59039262242ea8d5100e900ee0018b12805b000c55940258d2a0d9c1394011aaaa0052007c4a10029002e14a86c68007004458a800b001e000c5d0400b80165814894400f801e03bc012800b0006315a012c83b20be000c016830b11e615ac9638025161900b601d812c804b004400780eb107a1f9c001894f0d363084b7f84fd138a5fca008c011008a000c58680110016000c62b80110076000cad48b568023015c007802d0ac2002c022809d0ba21a3c97e803b0dda02a400881c506f21c8cbff80910142020c16e91b5004a29c41e7934d0b6e609a02bd2fd008a003c01d86ed1dbe0b748da402d801e1bb40c586ed008a003c04e80a906f259dc894883d00761cc43478949002a03bc09285d1005a4de40b6950a805b011401d800b0d9229544098bfb005a0c4a022c059008a5bd402b84dd0076000c52b831102b22cd2022c00300b2002c376866300ae0b2442387b310861dfc26e803b001e04dc2068691015242041d48a5704fa27bc9a580450b12120c7ce96071f4216dc2d18e9b1f4602ec22684750fb21f7c059877703220c3c1944059813a00ec02c8edf0532003a02cc03b0016027434785d106b201640988027004a5ffc050807b034d016601d809d08fa4bf400784092015015e077800e8077003c054805725fa02740e2803b05fe1d7a01dc0570152027400792fd038a00ec0728eb88077003c02b8b8f01de1744347800b0d9259dc894883d107e1ff403680931bee0fd401d8117024e0054909989317062f7c2a2958b0a4a0c04a01403b80ae1a3c00585d10dda003c97e806d012637dc1fa8065015212248d3808f239602740e2828f00b2393493482a50ebe04f40008139079e017c084861309c207b401d406d80ae003c0548b8f25fa027403280110ac21a3c04180e51bd64eec128821300da37a484593ac80db015c34780a9001e2e3c97e809d00ca1584008808301ca37ac1e7872300da05542db83ea80db1bb40078057171e4bf4054809d0022020c0728deb2776094410980150d1e0f3c0059677225220ec82f81c500b21744726811f2186029c2028f9b069a5c2c34d839501a20b740008249082a51045714065801e015c97e8065002a01b434780a9013a1384073905680cb015c04e8065001d01b60078057246620f43f3849f051e03bc60f883b20be20fca0483f52e7e3e6a02cc057001e2e3c13e405780b209f4001800b0dda580c331805900ae27bc09f405980ae0bf40074057801e002c14a8c7100fe)) (q (ReplayFast.packedGroup 6 0x3140e840738e42000c09040118a7e1c8483f872d0d3658b2005c0030d1e002a001c16100220c04039807f00160a3ca6781c526321d7c152802f0332000a008c0a700e64c640058161002204bc01d828f299e0714065869b09e10046039803b009a039c00880ef2956015a039c29500e60bcc18380ef00ae00440b080770602150c5c685750db6180c395407780e6004407780570a864c64005816100ee04bc2e8824b0e62432405882270aea1b6c1fe83ff01ee5a1409d834f04520dac866407781de015c36680110a860a5403982f3060e013405380e7210901ce00880ef00ae150c366800b02c201dc039801d06c618140de80a70602520c17f812e80ef048c98c844b001501ce0919319001601cc00e8deb0b3d01ce0918011263203ac03b400b81d601cc026800b11e20434008808f039e03bc289970501050436026800b0e420654073827d01de0d9406285132e0a3e7a047c023004e177c03b4083801605840ac801106ca03140df8f1080e7002ca28406780ce087a005c08f0d2203bc005810d0105002e0fd857502c205640df808f0d2207ec147800b023e0134073827d02c603bc09180731de63e8caf785d70dd208943634073827a023c348828f00164084026827d01ce045c0fd85a500e6064c6fc8e75021633320c9c03d016901ce039921a82c70b74b238f7f24363f348f6413d8ac2023c348828f0016047c0fd871d028e03d60b185be80e70c1c039408f802204f404780f50326045c091854501d60e8433e869b1c86020a09ec35b014e0134008813d02c1064e008804d02c20274077813d80ae150c09e408f811e03d6147800a811f0fd40fd816102b21a2c365811701de015c0478301014d023e2a1907c80ef00a410a90150d06119c45c400b83f61584026800b0e46023c03b85ab1b4607f2047c00b0ac21c8c02682f70fd60bcc133826d276607ec27085b7267e023ca6f82a7043a608c15d951b00ae150c24f80f5010501de026800b03fe0bdc179826704da4ecc2de81931bde01dc2ee875e80ef013417b87eb00ee0bcc17b826704da4ecc153821d0ebe546c1f88341132107fe2b0908b2725002e2b0804d05ee1fac179871d0cea19c400580eb03fe58242dd85bf1cba3f34240801c83ff013417982f704ce4ecc2b081ff040616d4a49420388de489a0ffc2f304da4ecc15394cf063e1d7a005d3b305e60bdc133804d03f609b46d181ff1bde11a419085a90b4a002c35e81852ef20b9a005c67300160afcb2341ff8ac207f699f809323d907ee2b08195824e050c136828f27661d7a041c1590d96058402680831719058e62491ec81eb03d43f24161809a00b209ec159226a020e0df81608023049c47881d10e46004409e826d0286020c36281d505e60bdc01482671661020e0e88163028609b40268015043e168c2d5821102aa4f5c04190590052537c06992791d45058e36086c31786087a09ec1fd040a04f2008c1d10022081409e821f08da6202008c1d1028609b40758f0d00523bec008414383f607fc10f406180c255d2026d21d060e01340938117028623c410180738162536c048404d9d6a17f40a18073032a058c47892691f9a1b0c1768769009901ce0b181430ac2055403988ba82c7050c0c98317028615840aa828f05ee08cca67414382860744398889a8287491c03d856f02861ff440680ef014e23e402b4143822e148c1fa869302c504f609381d1044501f634c934b00ca04fc09080c30286448c11d81c100fa1a6409e423baf1631bc1749390840701f434c80e501d65044014902f005d050e3d4807d0d32029c0618065227254fc138818f055611e403d813d8ebe0a948178142819f434482f85d700f602c417783f50cfa1a6c9f940778146024c04c8e6280db01b40358074802f005c75f8ecb04e6330200bc017052e0a746634017997a001476240098c8601dc09e86e521820b3c07782030c8604f403b86e52182005c06780ab07c20f5429395090e3a08ec360800f1bba18dc31e80090822099423091b28477033c09e807704061b941b080170bae192a067c0cf08be190c09e80770dca4304b7d8584819f37c4321813d00ee1b94860819b019e190c09e80770dca430448640cf819e08dc004823b058609cc75e851d1ca10b0e64e851d197d033e321813d00ee1b9486096fb019e097606a8de2847733141398ec2819f190c09e80770dca4304b7d95fb019e47c415b42038c8604f403b86e521820dccbef413d827a0dcc12e413d84060dc400e813d0c860b7411d4203827a01dc00b86432c020f5416197710406104416e42c3815602440ac8471069e413401681bf058603bc04342c38c860f6403587d70f1e351c13881f918e645ac636413d859e580403b8471002e02ac1b9836100f604f405882c3098a15b424e82eb0ae600ea161c0ef07c2190c05583d5059e0564161947f02260be409e8091092258ec95c86cb05ea5bf493742f99c6e08da17ac08708e20d3c01680ed26750b0e03b864308ba0b0c374935e85df01ec82080b08587116c22e80770c86118431d80a503ba09942ed8684856f071c028423b899608ea03bc07705860dc4b0141a389da15c4186833080ef01dc16781a304b6094462b41a380ee0b3c15b82a90b02190c055947f2a12435c19082ef18ae2e8418681e303450bbe154947f2a12) (q (ReplayFast.packedGroup 6 0xc340eb401b8e3e00dc00d84cd07e500de001871f00721c3c373855d0aca00da022c2a11bf500e600184cd0aca15740cd80390e3e149c2b184c3054a00bc13e804505ce51fca8491ef2bfa0602022c0030dfe1c7c01c8527008a03748f780a3290d01160018563038e159401c84c3005e589413e86ff054a15740cd871f0a4e488c15080e901e2521c85680a31f9a06dc6f182f30a0500e602180030aba1c7c2b28038805f1334267872124e61e649b3802f1ec201146748051854a0912022c0030e3e00e201dc0032172122a017c003099e1c7c9399367005e00e638780030dce00de0cd91871d4500be1528003099e1c7c017870b0dca0fcc0bc402f8006133c38f802f00865a42017c003099e1e649b3871f0a4e00dc787809305ce0e9c1a3802f000500de00184cf0e3e149c6dd89c105ce0e9c1a3802fad220a8437f86c68037000c38586e502f1000e001801b005e4b3c01992370872010c300402f8006006c019814501ce09f401782dd02d65a52016c06300cd00960bf91ec8037000c07780250036029c01b808700ca04c408981590d9601e438d87b32d5d009600d802d014e0344076807902b2021c3658024803701e401c80ed007604140ac86cb000602c436d93bf0036448201dc03901da01e40ac86cb020a04fc03b8064807300e400180ab2c0100e601c8003015619aa01cc037000602ac00e80cd0636010c7d94031801e0ada00ad63f01e900462748f292189002e96f857126e1000e001800b00f2015c05380870d9a004401b803100c90046001800b00ae021c05381370119002e02b86cd014e030c01c801100060074005812100ca04fc00a809100fa00b4073940528c204942a187ab09061e2c01d81bd037e16c40ac403b845601a43488211088100560058065027e048405386cd0186153cb1782bd04e204dc0c7807b00761b342a788550fda170c40e80e5008a040c00a403b84e21b342a788550fda170c40e81f501ca01143228015802a05640a59512807300e400580648073029c01d803900a202442a7805680a30a2417d82df0636033400182dd18d2204c42e879303061b7496b88b280730b7c18d80cd000600e402880e704fa2872028c2df00f900e616f831b019a049401c869913aa4b4c16e97ed306a19acb008fb28073039c01680cb03761d7434d813b04024cd200ac4b902fa125c35781c3293a0052018c1870579009638d878f10261eac0df95112666520c0364003800604b40018717022600dc053806500620c6c01d86dd061617440e4812904020b943ae879f0f2a0094acd4031800600dc03280a70616044c2e880c30d0e072400e988924c60a340949689169a0dd41ac96cb04120d8c75c946b19b2034c06c927921260f2a012c1e703da3342001c003020a015c0128687014e00dc032807d027e021c00e866b007600c408b8119057215ac02c82110572157c0a19089015d00c638b906b00ba08e409d4025800602c4082803700ca00e4018807d027e009201cc0b10006041416f806500f6029c03e80e1165100c60018211015a02c436d810502de1f8401b80a700fa019404380310d364f52018c0c32dfe02a406a8028804b1fc404340038e2a1a1c2e8802500ae02c424c80390abe00c402886050aea017c34d8f0b10be1ff428f83f5088610ec001847c80bf009402b80b1007200c42ba85d10e2a1a1c33e83f504a6015c05887ff0fd25a82028c02500ae02c401c80310e2a0d3c1b6836b1bce1f9486883490e2a02c41a7805706da0dac6f387e520be009401c80311f361a6c78540318abe174497e87150d0e0844018807f1f361a0c1b5834f06ce0dec36d869b1bce1f9482f87270e5215ac02881d50052085409f8064807302c402b80250d0e01ec02f82111f361a6c01c807f84223e6c2e8868304d202b4302807f08864a9c001c003145900c6108803080bf5c1403d80570162126420687150ada017c9d0813b018a068405c8de70fca434428f83f5006102e62b680bb0172203205dc5970b2a02ec15887db0f96539456040c58fe602e63f3882280bf01ec058856d2e0a015c2e887150d0e143c02f834f2cae09d433480cf1016165404080b880bf01ec058856d1bce1f94067805e817303141b2902a804b4bf40e485d125c200942cf80432f3102a60a1821f03aa00a204ec26d1bb9023e2ba8c38809b0134139829d1a2d01361638d1c80730d3c0c44037809a00e414a9245006e33ac06a803d011d00de01c804d006d023e14a9245041e503c9e686932632249c214941b0396027a01bc295248a083ca078693263203546d980370052249c05c941b0dd2073201cc08f243a537c026820f0d264c6404e895d27be00e405c90bd1e1a00a406a9244813b083c2d6408fa43a537c8db96fc81070a4c859407f815a084421d4073851e01ca03bc02d294a029a03ac107116501ce6408de305ed017e09d86df04524332008c0110e42000c2b285610ace074402f868902b24bf42e8812d00ae029c032807b03924c14072830b2d120834bd0834f003a13dc4f9803a80bf159c048401183a2159c2b0856500e601dc02f80111706027403f80a880bf01dc039856103a21c8400185650ace01d45aa805f00ff1b3427b834a80230c2c03b807303a2159400886cd00ad004629f9121187614fc426905f22421abc00840778ac2) (ReplayFast.packedGroup 6 0x9643098e211f8a3edc7e180b719ea1f3c07d804080f700dc30481e3000224a430981ed03d20c247bb40778002001c03c95ac80eb01c401b8609000e01d435380a308da11ac08395af1f6101d601b860900f501c601b860903c601d403b807100f73f3435340718c12001c35390d7088e119c2358fad1f563ea4038833707ca0abc7d385190f7d01de01b8007002a1a9c61890d71f9a11b40414075a30e00dc30481e30002001c00a807500f601f47da8e291ec601da03ec0010c1a184c03e8e2100ef0424085807680fb001c00a8f6307be3eca03dc0370c12078c0008007002a0c946188fb52b5a18342348fb32a060f749bd4075806e18240f18001002a01d403c8c3100f601f4306807f1fbe3f942c983dd1fb101fe2c785911fc20f747eb407d9fc6163c7f3407b806e001c03e8fb500f63aa203ec0370c12078c00080070c1a01f41ee807f01073ec494c8fae80ff00dca6f8321050605c47bd81ed196d01f601b80071f663a9c03dc171064101e6000800707be01e403d8fb50c1a3eca03dc00100f6183475391c31cc101ee03d8fe880f301e4306807b83e2347a03cc1832fe101d601b860903c600040038015048e4e7c61895ad00ea0f9c08480770b223f143098fdc80ef001cad680771d42470c9bb40778c263aa48e1813880eb000404d858f064205c475086131d51017e000809b273e134cb8f40378006017c03680a1006e00549b5831b215e0a3c9348083025600f409380f30a163a8a036c02f063501a614b8fa880bf0054050805e80cf09ec7d640378142005401b805fa6d6019a01bc00300be00dcb158001063600bc13081d31cc2197404740378142029400a857f006d019e003807480bf028405280150afe08d401bc0071f6258ac130951e8043023c0e98234800f000c1838015000e1b9c146801d05a20b4c010803705aa076432e81db0a160954810871d0e3e488c84d902523de22343af815501465c6487292cc806f000c003828d060e1b9c1698003087a0086001801d051a1b9c015865f2172095438e931d0042426a003c0070c8e00dc1869722806f001c00a8a0915b610dc563400780060c1c75a921b215e0a3c478802f01aa09940d5803d0052017c859850b000e053403382e3016a1c8c37c870323ce46ec9ac8b1b006e0b64a8b4037806e58c2033c003005e23c475c81a680bf000c857803d060e486c0d58eb501aa00bc478805f1d72197c8b094530e25017e1839647243500de00081ef265100560018037002a0c1c02f90110cbe019c75a921b11e203540d5803d301600a405a95052f85019e001805f00ae00dca638ed9002a2b1400081d300cb1d4c56d405f8006005402b80370e5e00bc323822d00aa3464284950b00be2b0c12880c11a3a34441c990710c49017e001801500ae00bc02a80370392057413e8a3b1db22b1467d816901ad0136026805f1a460f1c7fa405f847e0a64693404d9fda348413f8fea802b000c02b80370e5e013418d88eb29be0a3c017850d20221c3c32f86bd00b24c2c02e83e324e600542b081c302a641e4be182c104c50056001803d0e5e1c8c00a80b505ee049c958405d800600bc286828f00ae1cbc75685c480b30a3c12b404d8006015c01b872f009a441c02c805d0a120a8c001894b0dfa343c3158fa7053209ec7d481af1f590176001870f0dca343c7d7827f078e3ea4a6e8fa680b3000c02b804d0a1a4524083975080af000c39790ef0a1a0072026c003006e1cbc026815d1db2461cba888b30b5e1c8c2fc8e60809b000c026872f20e2000c01b82a30492000407f8f4d0dca077ca638ce108a25de42998114809b00dc86981a90492000201bc0030e5e00dc2869690806f000c857872f003a01343728a3f0e1e142401b950b158601540608ccf1a2206fc1bf9071147500de001801d0e5e0134372870f0a12077c51f90af06363d9401b862904be44bc8ec89890229013600e90af009a2afc02a8d1303ca0e944e08ee8809b0074857831b2d8500ee13e83d301c6062a01bcd0f1df207cc7b9402f8006007402b8adf0dca03fc01d8037005e1ab410d8e61009a03240b240578076000c01b802f003a1ab4152870d0e5e000410d8e611b3e013201dc043215d00de02180368073051c0cd403780060a3c153803d005e007435688f1006e1b941d2809302ca398201bd1e715a259f4a1d80a32e3a563a017c003051e00dc38482a7007a1bf401788f1003a00e402b803b0d8e42c4bd980bd022a4ac445a96fb24d1015e00180390cb200dc384828f054e1bf4381801d0d5a23c407792110d8e015c39181930b72486c052826f104100e600180370e120a3c1538703007203bcad180578ac2144201cc0370072199201dc6c109824c2201cc003051e1c24153803d0dfa1c0c2fc85f30e461b1c25e9308806f0a3c00e90b3008600dc01c8003035a0a3c15388f10cca425437297b30c5500e6001803700720a3c00e86ad000233e401d81ed1a220b3411f8d132842117433286e52cf900de14782a70bf600dc751403b99f60f1c7ba4039851e0a9c00e830905c500de001801d064e03bc15a819a805f132c315401b80061c7c2b1855d0aca071c01b870b0d7a1b943738365005e006c238803b2dea243401c819b105a15d402b8c63034a2e7202bc57518c6439c0d28b0880732e3461c8c3115f6)))) (q (q (ReplayFast.packedGroup 6 0x9e00080b9003a03749b5819b00fe138404480d31dca00e403b81dd1e9a004c01385db0c961c8c3438497024a03c49b592b7045e542cb8092348073010c000801d0112175c31e94c900fe03740cd87230c7219bc9b580b901a64adc1cd803901ca088c11280bb0e7102e6000801d01ba01fc0cd8151113501be150800080a30074000804901a10076000801d0112027c049871d033606740a78050803b0074044809f012600f6077819a803b00745c18089013e024c05c810b26d64adc02480f114da2b6c5d084f7037e01bcb91980f1e9a3c0200ec089013e024c05c8125030600745458301007a308200ec089013e024c0858049024a060c081936b256e03c427b830105f601bc00e8a3b1f1101be356806e8207022404f80930172040c07cca4901f22a5a081c277065e1eaca009703020502e6000871d054a02e2085c089013e024c02481250306307c366810b16122a9c044809f01264cc4a4c869b02b63e3a085c089013e024c5ce40c3821626ec061806916122bcc61b8afa821701d439a401d84ee296200ac00105ce020400a801c82130004173808107d904165c695dd1c8d040e4f78b0d27322e8207fc1e103c6009c87d40fb8ad615d40e180f7812616fa079cb9d061a2c22012cfcd004903c6a6f91fa81db03c4076823d0536348a078cd251fe609fc7fe40ed9a4e0a5c7fa409b81360002010c5f1065900760768021003903b6699901904e64032073c46901c3006c1d391970946133a001c17b000503760ef800281b31d0c00140d38bfe000a068c1670005033e2278002819b055c00140c5885e000a061cfff0005013e027800281835bac00140bdad82000a05dc29f000502e6af18002816f430400140b5abce000a058d5c9000502bea828002815b531c00140a9a646000a053d0f7000502962868002813f1c2c001409b8e0a000a049c72f0005024637f8002811f1bec001408d8dce000a044c6e50005021e2858002810b197400140838cbe000a040c709000501fe383800280fb1424001407b8372000a03cc5710c8d01de02486ac80eb0a94000405980920c6ca6f80588057028c04980a508be00aa038c0030a16010e021800080d7000c00085ff0035015e00080572ee60a94356873c80d3000c00080ab15bd019e00d94dd271d01866dc817323d9017e024805f00062b6c2859187171a01840cd890d0b962e72030cadb171a03f4001872f15b6142c8c3806100ce006c0558ba503a6226c0018b770e5e021453681bf00d6355c76c8d5880cf000c85c8ba080c3000c28594c7173a066c5c6890d0b95017e00190b900be018403386cb1619019e033818700d1019e00190b90156019a034c303015601a42a98aea80d3000c85c885d057a0c1c5868b0911aa2b1c01e98232436082c52440618006017c18190b90156142c2c4818d0a9a066c030806715f613b49e740678c7e61fc57440618d9631842768af880bf017c1818061030e439a030c0030ad60c34285801b217202ac030857500d21b2c038806717c901c6001850b00361cbcb0485bf00b232545a54069800630bc64a872f2c122d2402c85be80c3000c2b5850b217202ac11b811700c201a4a058a2902824f249ed4069861a1b2c5fd80678d1233ca030c00300361cbcb9e82cb0b7d017e811856b0ade08dc08b82848093000c16d8000807b50048c740379a7e34e428e8ca88057444c01840218482090c69d4015802a0014127829d1a5d005600a8d370102350200ed0270532352a00ac27b052e404a003c12705e5000600391db0001001e00180010ba6000c000801d051a1b9c003865d002a0b4c7d98d0f23de07e48a48f72802b000c000801d0cba095438e8037035200ac86992d3007a1c7c0ed8021051a1b9c00a804901e638549888029314e04d41cd85d907da11848d9947f00c20734ab540498006000400e865d04aa1c7401b81a90056434c969803d051a036404f40378006000414686e7171500860018001003a03bc16290b9032e10f2000c021000242bc18d4001800600dc7a6802100020c8418d8309051e3204730803d0cbe58ca010c05f000e00848c38e1c8043000c02480211872000400384ed01fa3ebc285927715e1017e0248021002a314a024c003000200dc003865d0366252a000c037036601b40038d0f006e00040248fa7049247644e08fad195e01a2024c04900da001c6878037053209ec1208fa91f5a3ecc8ec862902363dca024c00700da343c02f80491f51017e01b81e3000201b40038d0f052e3eb48ec824880935374b0580671f4d0086010806d006e18240f18001000e01247da860d1f6619947b2808904910126304804908d61a9a024c0071a1e18247d4829721ae3eb2010c609006e001c038804900421a9c7e6846d08d6199a010c04900e2001c00a805f00420c9423495031f5e3a740888d0e8043000c30480710092017caf08037000e00849428c991cd23eac7d8851d0426088c35e977e804301c4024805f0c12001c0108faf1c3a134c7d84021806e078c00095e1002a3f3419083a702ee05c41a2821300423f7c7e98ea50222224a02fc0370c12078c0008007002a56b464c832500bd012603880370c12078c000801500ea461c03b8079048e0f941f3810900f60d948fa844708ca01247e08fdd1faa02dc2078cf50f6a1f6415840498092) (q (ReplayFast.packedGroup 6 0x216a01dc05b186100de043801b009a008c0538c3901560c6c256805507c60f743a08c31001e128c8c3848905820f2c43c85a91e2a03bc03a803b238a357413590d72012246405987f90f7a38bc087832319ca00dc1cb8d2c80ab021c00d8023013e1af42679187004e002406d404d863601540268043230e02ac043805f07ba38dc1e9405f810e006c011809f0d7a133c1ea8009033e3fe2026c31b0aba01f402f80f700ca0134004806707c6010a033c07d1ff2461c0cf404d80fa157418d805f01ee01940119273230e003c07a80a123b2013401ac1e30069013603e8023014e0132032c07d004637c406c84a324e5017e03e801d0b5246341e9845d01c10156027805500b701f400e855d004616ec0738043004e042202ac04f063601c400e918d00aa009c03380ec80ab006c00e84cf001e4d841b280e107a5013e18d8071230e0f2a025c0230aba01f42e24045ae462b6a011c043013600e401183ef0e3a03a4021837300de011426283a10d8d008e04d80390046038402489c101fe0212011c0430092026c049801d073a008c0458095012e03bc9689083008f24346d5402380860e741cd801d0156012404d8093008a00e4023827d2f66012c01182910d8e003c1b288b9098a03bc997807500aa099403b8133121a0c7402781f51d263a546bc960d1d15013e1b28ed11b06013a02ac27d003a24342c6404b80861c7c01c8494808f010c1cd80ab0e3a03bca928013038261aa00cc69b00420154321803f0092010c0418adb161a016c0238ac706160bec2398a4900962bcc00c80c315d5011e56d828f008e42cc1408a4901ae57fcb5c405b8d960124010805515b6026c34d805b2d722924023889b158e14fc18582fb10ba030cc3f405b8042012402a8adb007e060c0c3818f13762c2430380ae80ab0104010805b04b60124017806d00aa2b1c1858d2a80b7017c010869b00b6012457995b71d92472c06086cd040206f4575854f03920de4524988d105a035c83a405b80ca192402d406580420124586405b80be00842e4805b016202345798afb09d2248c0628aea80b7017c0208021024a01245798b0900d2016c524818f09ee3c4c183921d00c901a62b88afa80bf01240108043009703bc02f89ba808300840248ada8043010c01082a90db2182434d81d300820c6cb918b2505123b843c98819009601a4c3a81e117425bfc7838a6c80d3182434d8f4902ea19245d095e11f35012e40c8609007e014404d808317421b2c2e48f070d7229b424b86930e4656f40358f45170613dc24d81c317390106154869b051e01dc8598041007e020c0238ba114da09f4370838b171a00d603a80348083074c304869b008219243058ba11f362e34af080fd05650106705802581fa2e32010c0250602086418686090d3609dc13e939906521e040e987ad0efa1e5441382ad0042182c68282a930ea3e6caf08f268043074c18682ad04fa0aa436c8609207a0da40de84db186a61d47648f2501060082012c30d0d36010417d804b03a601a43478aad0c920092034c82d015e0202012c2a92e020a3c8598077105a1c840ca80690552023c07e85751c0600947044069af1e382a025c69b00820bec18182a90096068c5a58a5d1435012e02389d1016a2d52020c041061a0aa4025807f012202ec05c8069151602f40668aa6817b063c07c40b98c921b2c53f96f5017102ee32486cb0d0e1a4453f80b999e600644d380ef1515024603f864900821a4c0e9830d055218241cc8f4913e2021603a873880ff0104025830d0552182434d8aad0d26074c1cc807500fe0c6c5ab8f491dae07d40dd4081954e068c54b404b80ea3b22020c0410106010a020c69b00821b640e9809b007e0c341548609155a5bfc0f0889b00d63084023831b16ae3d1414484f721c2313c0c380b51465011e03a807e80831724321830d0db2074c0208047009620aa020c6cb0b920204042828903a60c34154869b00820ab407e808f81362a5c5a58693282e083c39185ad14ba45e4340842d02d9010636585c901020214144828b050e074c2f0830d0d3a1a7c36c87970e7e1e5441488650f5a123c80d8329065609e40af80410ef61f1434e86090d36023c3608091152e48845a54091a03615d40078000811f060c80d856b00a200fc154808f286203ec5aa95bd00c20642047c09b00a256f43638665152e2d2c15786930bba297410787230666041430a8f1c810b1b6435c879321750206186869d0db21adc0e990bb16be43843cb879502be20a43d6848f0652012c19c84d7017e1f04157804280ff2574a0b9221041e4a743618c80809f15bca50402786c2007401383a70b02475c05e93608003013c000406182020002028c091000101160478000807f0204000403980fe0002013c04301560d8401984c5007e009c01c9355018e474416440398002024400d802d008a0002013c04301560d84019801b004e4d5401c8001011e0234063801d01de0a948e2872323e63aea01cc0b12901009e1f180ef0336018405e4021809201b200ec01d010a010a00ec051003a13840c180dd033602e4013853f0aca159c0e88149009203c475a97012dea034401c88130176126c3d58a0900422dc49fd8b9881a31b2c36686ab0aee0b5c4f78b2306a2302a05dd6f50ade4a6a013c049004d00e65c18217286d) (ReplayFast.packedGroup 5 0x60ec022400380920014001800d001e2bcc5248afb008612642748301019e2bacc468334801f000c0218005001a0294056827d00ee018400980fd001e13a48278217184a0064a1c4013952e01ec00c80ca801f392c70b81ef1c0d00360028b83171a012402180dd00ee01842748adb014a43e45d24003800a010c05280ad00060c6c0068b8315b62e345d280412e46074c27490052bb23d12006c043000660ec021800304fa0c6c004c075045d00160118005014e010a002c043000a003c00680b7001202a402b400580860014007800d0012008c043801b013e133c9f5808d06c2004c00a96bc8027003c043801b099e0d84011800d013e02349f580050012004c00ac09901463f34427825d001a021c011809f011a3f3475a80088027004c0438023001a027c35f808d01560024a3f92688027003c043801b099e0d84011800d013e02349f580ab0012018c06a801300510016007800d0012008c0e38005046e00c4af08043010e02ac04f8ed307e2023401580138922537c5dd400581de004c006801508d200ac236801f002e04144908229003240cc81480051a85007e006808717c10056004828f1df5004e011801d0026007c03e808726c214a41d284cb0029007e0098565001e0082009c00f0026007c010c4cf004e010a00fc07d0335004e2ae819a801f008c00686bd00e2027a006c00f098a00fc00d8013005a0024028804300ea00341b0804900ee0184a9281b70b5a0602009c043001e014407784c506c20024478952501d206dc039400f807e006c004807500ee23c439e976e801b010c01180a7007e006c0288027099e1b14251800d021208849b083a6801b00fc00d8043004e133c00480c710f20034009801f01390036021803f0036009c0638879099e1b14004800d22be0bca006c00911e20612004c0490042162401e80210b12008c0218033014e021c055801b00120d9400784cf069e00d40278ac3158a2ae4344801927e6217c40c800c806b010c8c3831b0c8e021c1e540098086021c00d8021063600d401b8eab00121d042b7800e806f00d403c8020806b010c18d8021010e461c0da864709da3b34724818f01de014a004ceab0036008c04f80350d7a00242674035823a400a010c0430042282401b804b00fa008c01a809f0d7a461c83080090cd900d601086470046029c504855d006e012c03e80f700ca1d0400780df01ea02848a48034806f0084504807d0aba191c011801d231a010c01384cf0d7a1b14251809f01de01d411091c51aba45b43a54021808601345c680230066029c0558c39006e00ec0258b55185e2bdc5f282fb0d961a2436e80212ebe))) (q (ReplayFast.packedGroup 4 0x3c0c78b0916aa0bec14483511861001e002804915b62e0c0218b8d01fa004427480070126003405281c30636003c3a48e30800f00145c18499024a002c5ce4003800a000c10b8049002e0a3c009800d15b62e740718c51186e0044183800713c9004e0028003002e085c13b8a97009229241869277049a004455381fb134d000e13e80030092005c0178013014a007a009c27d000601d400b88f100ee01bc02480131d36243407580e5002a0224908873d125e18f41a2875e802f012400d401584fa000c03a8049002e01dcb138014802f004c74d8f2d0f0e063c00c8ada802700749b58eba800700140018013002e2e846278c21031e256461a40178006004c024827d00360a3c03b90b3002e00840128ada804300140928021000a063c0d88a8b12b22a5a010c005024a5fd45538b091f1e0c04a034013809209f4001804301ba0294170802100262e32010c0fd004213a48c38e16804300145c180ad05c2029413e8049230e0e2402c830d1c25007e7d091871c36043c6854019a30e52345c640179bfe386c03a81eb1bf1000e02480170006006c00c830700ee09f400f819b008d007e47891cb17762c3a00cc003002e006c03b801904fa03c46d5890d23960de4764401b8636005200cc27d0011005e024802f00da005613e8009001f) (q (ReplayFast.packedGroup 2 0x1dc0038049010a4c343ad91d911a201740c780f280170024024828f216601dc04289c1229227c42d682311c8a1d6c93480c9001a0f2c02e803928f22432004c0490636003c004914904e2010c00380030016556405a8d5c80170124007831b001a002c05281070795003665c8eb100ea07dc73b400b8092) (ReplayFast.packedGroup 0 0x180050001000e0018009051e002c18382f1040e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok34265 : (runProg 6 (evenMask 217) (s34265,get4 s34265 0) p34265).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H4_R1_H1_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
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
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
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
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z401 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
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
  have Z493 := (m.sepC 10 (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z553 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z564 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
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
  have Z656 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z667 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z673 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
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
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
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
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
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
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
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
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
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
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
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
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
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
  have Z1459 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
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
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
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
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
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
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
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
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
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
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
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
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2163 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2206 := (m.upC 42 0 [46, 34, 58] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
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
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2257 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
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
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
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
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2458 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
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
  have Z2521 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2522 := (m.upC 48 0 [50, 56, 16] (by decide))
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
  have Z2626 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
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
  have Z2746 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2748 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2749 := (m.upC 52 1 [53, 54, 20] (by decide))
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
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3102 := (m.upC 59 1 [58, 63, 51] (by decide))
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
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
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
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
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
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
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
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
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
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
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
  have Z3927 := (m.poolC true [35] [2, 4] 1 0 (by decide))
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4062 := (m.poolC true [13, 26] [2] 1 0 (by decide))
  have Z4063 := (m.poolC true [13, 26] [4] 0 0 (by decide))
  have Z4067 := (m.poolC true [13, 28] [4] 0 0 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4074 := (m.poolC true [13, 35] [2] 1 0 (by decide))
  have Z4083 := (m.poolC true [13, 41] [4] 0 0 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4086 := (m.poolC true [13, 42] [2] 1 0 (by decide))
  have Z4087 := (m.poolC true [13, 42] [4] 0 0 (by decide))
  have Z4091 := (m.poolC true [13, 44] [4] 0 0 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4100 := (m.poolC true [13, 49] [4] 0 1 (by decide))
  have Z4111 := (m.poolC true [13, 55] [4] 0 0 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4195 := (m.poolC true [21, 26] [4] 0 0 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4204 := (m.poolC true [21, 31] [4] 0 1 (by decide))
  have Z4206 := (m.poolC true [21, 35] [2] 1 0 (by decide))
  have Z4207 := (m.poolC true [21, 35] [4] 0 0 (by decide))
  have Z4208 := (m.poolC true [21, 35] [4] 0 1 (by decide))
  have Z4211 := (m.poolC true [21, 37] [4] 0 0 (by decide))
  have Z4214 := (m.poolC true [21, 41] [2] 1 0 (by decide))
  have Z4215 := (m.poolC true [21, 41] [4] 0 0 (by decide))
  have Z4216 := (m.poolC true [21, 41] [4] 0 1 (by decide))
  have Z4218 := (m.poolC true [21, 42] [2] 1 0 (by decide))
  have Z4219 := (m.poolC true [21, 42] [4] 0 0 (by decide))
  have Z4220 := (m.poolC true [21, 42] [4] 0 1 (by decide))
  have Z4223 := (m.poolC true [21, 44] [4] 0 0 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4228 := (m.poolC true [21, 47] [4] 0 1 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4241 := (m.poolC true [21, 55] [2] 0 0 (by decide))
  have Z4242 := (m.poolC true [21, 55] [2] 1 0 (by decide))
  have Z4243 := (m.poolC true [21, 55] [4] 0 0 (by decide))
  have Z4314 := (m.poolC true [26, 28] [2] 1 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4318 := (m.poolC true [26, 31] [2] 1 0 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4331 := (m.poolC true [26, 41] [4] 0 0 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4338 := (m.poolC true [26, 44] [2] 1 0 (by decide))
  have Z4339 := (m.poolC true [26, 44] [4] 0 0 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4343 := (m.poolC true [26, 47] [4] 0 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4352 := (m.poolC true [26, 50] [4] 0 1 (by decide))
  have Z4357 := (m.poolC true [26, 55] [2] 0 0 (by decide))
  have Z4358 := (m.poolC true [26, 55] [2] 1 0 (by decide))
  have Z4359 := (m.poolC true [26, 55] [4] 0 0 (by decide))
  have Z4360 := (m.poolC true [26, 55] [4] 0 1 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4372 := (m.poolC true [28, 31] [4] 0 1 (by decide))
  have Z4379 := (m.poolC true [28, 37] [4] 0 0 (by decide))
  have Z4380 := (m.poolC true [28, 37] [4] 0 1 (by decide))
  have Z4383 := (m.poolC true [28, 41] [4] 0 0 (by decide))
  have Z4386 := (m.poolC true [28, 42] [2] 1 0 (by decide))
  have Z4387 := (m.poolC true [28, 42] [4] 0 0 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4400 := (m.poolC true [28, 49] [4] 0 1 (by decide))
  have Z4404 := (m.poolC true [28, 50] [4] 0 1 (by decide))
  have Z4411 := (m.poolC true [28, 55] [4] 0 0 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4423 := (m.poolC true [31, 35] [4] 0 0 (by decide))
  have Z4427 := (m.poolC true [31, 37] [4] 0 0 (by decide))
  have Z4430 := (m.poolC true [31, 41] [2] 1 0 (by decide))
  have Z4431 := (m.poolC true [31, 41] [4] 0 0 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4435 := (m.poolC true [31, 42] [4] 0 0 (by decide))
  have Z4439 := (m.poolC true [31, 44] [4] 0 0 (by decide))
  have Z4440 := (m.poolC true [31, 44] [4] 0 1 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4447 := (m.poolC true [31, 49] [4] 0 0 (by decide))
  have Z4448 := (m.poolC true [31, 49] [4] 0 1 (by decide))
  have Z4450 := (m.poolC true [31, 50] [2] 1 0 (by decide))
  have Z4452 := (m.poolC true [31, 50] [4] 0 1 (by decide))
  have Z4458 := (m.poolC true [31, 55] [2] 1 0 (by decide))
  have Z4459 := (m.poolC true [31, 55] [4] 0 0 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4470 := (m.poolC true [35, 37] [2] 1 0 (by decide))
  have Z4471 := (m.poolC true [35, 37] [4] 0 0 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4475 := (m.poolC true [35, 41] [4] 0 0 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4501 := (m.poolC true [35, 55] [2] 0 0 (by decide))
  have Z4502 := (m.poolC true [35, 55] [2] 1 0 (by decide))
  have Z4503 := (m.poolC true [35, 55] [4] 0 0 (by decide))
  have Z4504 := (m.poolC true [35, 55] [4] 0 1 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4514 := (m.poolC true [37, 41] [2] 1 0 (by decide))
  have Z4515 := (m.poolC true [37, 41] [4] 0 0 (by decide))
  have Z4518 := (m.poolC true [37, 42] [2] 1 0 (by decide))
  have Z4523 := (m.poolC true [37, 44] [4] 0 0 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4528 := (m.poolC true [37, 47] [4] 0 1 (by decide))
  have Z4530 := (m.poolC true [37, 49] [2] 1 0 (by decide))
  have Z4541 := (m.poolC true [37, 55] [2] 0 0 (by decide))
  have Z4542 := (m.poolC true [37, 55] [2] 1 0 (by decide))
  have Z4543 := (m.poolC true [37, 55] [4] 0 0 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4555 := (m.poolC true [41, 42] [4] 0 0 (by decide))
  have Z4559 := (m.poolC true [41, 44] [4] 0 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4566 := (m.poolC true [41, 49] [2] 1 0 (by decide))
  have Z4567 := (m.poolC true [41, 49] [4] 0 0 (by decide))
  have Z4568 := (m.poolC true [41, 49] [4] 0 1 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4578 := (m.poolC true [41, 55] [2] 1 0 (by decide))
  have Z4579 := (m.poolC true [41, 55] [4] 0 0 (by decide))
  have Z4591 := (m.poolC true [42, 44] [4] 0 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4595 := (m.poolC true [42, 47] [4] 0 0 (by decide))
  have Z4598 := (m.poolC true [42, 49] [2] 1 0 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4610 := (m.poolC true [42, 55] [2] 1 0 (by decide))
  have Z4611 := (m.poolC true [42, 55] [4] 0 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4628 := (m.poolC true [44, 49] [4] 0 1 (by decide))
  have Z4630 := (m.poolC true [44, 50] [2] 1 0 (by decide))
  have Z4639 := (m.poolC true [44, 55] [4] 0 0 (by decide))
  have Z4640 := (m.poolC true [44, 55] [4] 0 1 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4652 := (m.poolC true [47, 49] [4] 0 1 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4662 := (m.poolC true [47, 55] [2] 1 0 (by decide))
  have Z4663 := (m.poolC true [47, 55] [4] 0 0 (by decide))
  have Z4681 := (m.poolC true [49, 55] [2] 0 0 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4684 := (m.poolC true [49, 55] [4] 0 1 (by decide))
  have Z4698 := (m.poolC true [50, 55] [2] 1 0 (by decide))
  have Z4699 := (m.poolC true [50, 55] [4] 0 0 (by decide))
  have Z4700 := (m.poolC true [50, 55] [4] 0 1 (by decide))
  have Z4722 := (m.poolC true [55, 59] [2] 1 0 (by decide))
  have Z4723 := (m.poolC true [55, 59] [4] 0 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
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
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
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
  have Z4993 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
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
  have Z5255 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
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
  have Z5440 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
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
  have Z5717 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z6001 := (m.poolC false [3, 34] [57] 0 0 (by decide))
  have Z6057 := (m.poolC false [5, 23] [57] 0 0 (by decide))
  have Z6333 := (m.poolC false [15, 43] [57] 0 0 (by decide))
  have Z6337 := (m.poolC false [15, 46] [57] 0 0 (by decide))
  have Z6493 := (m.poolC false [23, 27] [57] 0 0 (by decide))
  have Z6497 := (m.poolC false [23, 30] [57] 0 0 (by decide))
  have Z6533 := (m.poolC false [27, 30] [57] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 12, 23] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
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
  have Z6800 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 23, 46] [] 0 0 (by decide))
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
  have Z6855 := (m.poolC false [3, 30, 54] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 10, 30] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 10, 54] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 18, 46] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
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
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 30, 34] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 30, 46] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 36, 46] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 46, 54] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 36] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 43] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [10, 18, 30] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [10, 23, 30] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [10, 30, 33] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 36] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [10, 33, 46] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 54] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 36] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [12, 17, 18] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [12, 18, 30] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [12, 18, 46] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [12, 23, 30] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 36] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 46] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 46] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 20, 23] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 20, 36] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 23, 36] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 36] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 36, 51] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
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
  have Z7516 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 43] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 30, 46] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 30, 51] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 46, 51] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 20, 30] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 20, 33] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 20, 46] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 23, 30] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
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
  have Z7598 := (m.poolC false [18, 30, 34] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 54] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 54] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [20, 30, 43] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [20, 30, 51] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [20, 36, 43] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [23, 30, 34] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [23, 30, 36] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [23, 30, 46] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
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
  have Z7758 := (m.poolC false [27, 36, 54] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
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
  have Z7781 := (m.poolC false [30, 34, 54] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 43, 54] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [30, 46, 51] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [30, 46, 54] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 54] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 36, 43] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  intro h12 h20 h28 h56 h63 h64 h68 h74 h76 h84 h90 h94 h96 h107 h117 h120 h127
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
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
  have u122 := (R u126 (R u121 (R u90 Z2998 90) 121) 126)
  have u61 := (R u63 (R u62 (R u57 Z3125 57) 62) 63)
  have u125 := (R u126 (R u121 (R u117 Z3155 117) 121) 126)
  have good : Claims4 f s34265 := ⟨⟨⟨⟨⟨⟨(R u1 Z7 1),Z3738,Z7791,(R u1 Z7 1)⟩,⟨Z1023,Z5006,Z1023,Z1023⟩,⟨(R u117 Z1903 117),Z5741,(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨(R Z2608 u122 122),(R Z7217 u28 28),(R Z2608 u122 122),(R Z2608 u122 122)⟩⟩,⟨⟨Z295,Z4100,Z295,Z295⟩,⟨(R (R Z1232 u96 96) u120 120),Z5266,(R (R Z1232 u96 96) u120 120),(R (R Z1232 u96 96) u120 120)⟩,⟨Z2061,(R Z6729 u68 68),Z2061,Z2061⟩,⟨(R (R u117 Z2769 117) u125 125),Z7412,(R (R u117 Z2769 117) u125 125),(R (R u117 Z2769 117) u125 125)⟩⟩,⟨⟨(R Z540 u76 76),(R Z4439 u96 96),(R Z540 u76 76),(R Z540 u76 76)⟩,⟨(R u62 Z1515 62),(R (R Z5485 u56 56) u120 120),(R u62 Z1515 62),(R u62 Z1515 62)⟩,⟨(R u12 Z2261 12),(R Z6832 u68 68),(R u12 Z2261 12),(R u12 Z2261 12)⟩,⟨Z3107,Z7535,Z3107,Z3107⟩⟩,⟨⟨Z754,(R (R Z4683 u56 56) u120 120),Z754,Z754⟩,⟨Z1760,(R Z5611 u96 96),Z1760,Z1760⟩,⟨(R (R Z2450 u107 107) u127 127),Z6943,(R (R Z2450 u107 107) u127 127),(R (R Z2450 u107 107) u127 127)⟩,⟨Z3515,(R Z7695 u28 28),Z3515,Z3515⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3783,Z7819,(R u65 Z30 65)⟩,⟨Z1088,Z5030,Z1088,Z1088⟩,⟨Z1952,(R (R Z5776 u56 56) u120 120),Z1952,Z1952⟩,⟨Z2644,(R Z7250 u28 28),Z2644,Z2644⟩⟩,⟨⟨(R u71 Z330 71),(R Z4220 u107 107),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R u90 (R u74 Z1317 74) 90),(R (R Z5289 u56 56) u120 120),(R u90 (R u74 Z1317 74) 90),(R u90 (R u74 Z1317 74) 90)⟩,⟨(R u121 Z2115 121),(R Z6766 u68 68),(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨(R (R Z2848 u53 53) u56 56),(R Z7446 u28 28),(R (R Z2848 u53 53) u56 56),(R (R Z2848 u53 53) u56 56)⟩⟩,⟨⟨Z629,Z4490,Z629,Z629⟩,⟨(R (R Z1604 u96 96) u127 127),(R Z5515 u96 96),(R (R Z1604 u96 96) u127 127),(R (R Z1604 u96 96) u127 127)⟩,⟨(R Z2318 u61 61),(R Z6848 u68 68),(R Z2318 u61 61),(R Z2318 u61 61)⟩,⟨(R u126 Z3207 126),Z7575,(R u126 Z3207 126),(R u126 Z3207 126)⟩⟩,⟨⟨Z811,Z4930,Z811,Z811⟩,⟨Z1814,(R (R (R Z5640 u56 56) u96 96) u120 120),Z1814,Z1814⟩,⟨Z2485,Z6976,Z2485,Z2485⟩,⟨Z3595,Z7728,Z3595,Z3595⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3861,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R Z1126 u94 94),Z5211,(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨Z1974,(R (R Z5820 u56 56) u120 120),Z1974,Z1974⟩,⟨Z2665,Z7275,Z2665,Z2665⟩⟩,⟨⟨(R u71 Z363 71),Z4338,(R u71 Z363 71),(R u71 Z363 71)⟩,⟨Z1375,Z5424,Z1375,Z1375⟩,⟨(R u74 Z2166 74),(R Z6788 u68 68),(R u74 Z2166 74),(R u74 Z2166 74)⟩,⟨(R u121 Z2961 121),Z7470,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R Z675 u10 10),(R (R Z4543 u56 56) u120 120),(R Z675 u10 10),(R Z675 u10 10)⟩,⟨(R u65 Z1695 65),Z5545,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R u62 Z2351 62),(R Z6867 u68 68),(R u62 Z2351 62),(R u62 Z2351 62)⟩,⟨Z3341,(R Z7596 u28 28),Z3341,Z3341⟩⟩,⟨⟨(R u90 Z895 90),Z4967,(R u90 Z895 90),(R u90 Z895 90)⟩,⟨Z1830,(R (R (R Z5677 u56 56) u107 107) u120 120),Z1830,Z1830⟩,⟨Z2504,Z7002,Z2504,Z2504⟩,⟨Z3645,(R Z7747 u28 28),Z3645,Z3645⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),Z3883,(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R u71 Z1163 71),(R Z5237 u96 96),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R u71 Z2013 71),Z6333,(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨(R Z2713 u120 120),Z7326,(R Z2713 u120 120),(R Z2713 u120 120)⟩⟩,⟨⟨(R u65 Z430 65),(R Z4386 u107 107),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1459,(R (R Z5451 u56 56) u120 120),Z1459,Z1459⟩,⟨Z2242,(R Z6807 u68 68),Z2242,Z2242⟩,⟨(R u57 Z3033 57),Z7499,(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨(R u7 Z716 7),(R (R (R Z4610 u56 56) u107 107) u120 120),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1740,(R (R Z5589 u96 96) u107 107),Z1740,Z1740⟩,⟨(R u126 Z2390 126),Z6911,(R u126 Z2390 126),(R u126 Z2390 126)⟩,⟨Z3434,Z7630,Z3434,Z3434⟩⟩,⟨⟨(R Z967 u84 84),(R Z4985 u96 96),(R Z967 u84 84),(R Z967 u84 84)⟩,⟨Z1855,Z5715,Z1855,Z1855⟩,⟨Z2560,Z7182,Z2560,Z2560⟩,⟨Z3694,(R Z7764 u28 28),Z3694,Z3694⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3757,Z7795,(R u1 Z17 1)⟩,⟨(R u117 Z1053 117),(R Z5012 u107 107),(R u117 Z1053 117),(R u117 Z1053 117)⟩,⟨(R u117 Z1914 117),(R Z5754 u107 107),(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨Z2613,Z7224,Z2613,Z2613⟩⟩,⟨⟨(R u7 Z317 7),Z4199,(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R u57 Z1248 57),Z5272,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2074,(R Z6751 u68 68),Z2074,Z2074⟩,⟨(R u62 Z2789 62),Z7421,(R u62 Z2789 62),(R u62 Z2789 62)⟩⟩,⟨⟨(R Z545 u107 107),(R Z4448 u96 96),(R Z545 u107 107),(R Z545 u107 107)⟩,⟨Z1554,(R (R Z5491 u56 56) u120 120),Z1554,Z1554⟩,⟨Z2280,(R Z6836 u68 68),Z2280,Z2280⟩,⟨Z3117,Z7547,Z3117,Z3117⟩⟩,⟨⟨(R u12 Z771 12),(R (R Z4700 u56 56) u120 120),(R u12 Z771 12),(R u12 Z771 12)⟩,⟨Z1764,(R (R Z5618 u96 96) u107 107),Z1764,Z1764⟩,⟨Z2454,Z6953,Z2454,Z2454⟩,⟨Z3525,Z7701,Z3525,Z3525⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3789,Z7826,(R u65 Z34 65)⟩,⟨Z1101,Z5036,Z1101,Z1101⟩,⟨Z1956,(R Z5790 u107 107),Z1956,Z1956⟩,⟨Z2649,(R Z7256 u28 28),Z2649,Z2649⟩⟩,⟨⟨Z334,Z4231,Z334,Z334⟩,⟨Z1341,Z5296,Z1341,Z1341⟩,⟨(R u121 Z2128 121),(R Z6772 u68 68),(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u57 Z2936 57),(R Z7452 u28 28),(R u57 Z2936 57),(R u57 Z2936 57)⟩⟩,⟨⟨Z641,(R (R Z4503 u56 56) u120 120),Z641,Z641⟩,⟨(R (R Z1628 u28 28) u64 64),Z5524,(R (R Z1628 u28 28) u64 64),(R (R Z1628 u28 28) u64 64)⟩,⟨Z2325,(R Z6853 u68 68),Z2325,Z2325⟩,⟨(R (R u63 (R Z3233 u61 61) 63) u64 64),Z7583,(R (R u63 (R Z3233 u61 61) 63) u64 64),(R (R u63 (R Z3233 u61 61) 63) u64 64)⟩⟩,⟨⟨(R u65 Z840 65),Z4935,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1818,Z5653,Z1818,Z1818⟩,⟨Z2489,Z6981,Z2489,Z2489⟩,⟨Z3614,(R Z7734 u28 28),Z3614,Z3614⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3866,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u7 Z1132 7),(R (R Z5219 u56 56) u120 120),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u7 Z1981 7),Z5826,(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R u20 Z2670 20),Z7287,(R u20 Z2670 20),(R u20 Z2670 20)⟩⟩,⟨⟨(R u71 Z370 71),Z4343,(R u71 Z370 71),(R u71 Z370 71)⟩,⟨Z1384,Z5429,Z1384,Z1384⟩,⟨(R u74 Z2175 74),(R Z6793 u68 68),(R u74 Z2175 74),(R u74 Z2175 74)⟩,⟨(R u62 (R u57 Z2966 57) 62),Z7480,(R u62 (R u57 Z2966 57) 62),(R u62 (R u57 Z2966 57) 62)⟩⟩,⟨⟨Z682,Z4562,Z682,Z682⟩,⟨(R u65 Z1703 65),(R Z5553 u107 107),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R u62 Z2360 62),(R Z6875 u68 68),(R u62 Z2360 62),(R u62 Z2360 62)⟩,⟨Z3376,Z7603,Z3376,Z3376⟩⟩,⟨⟨(R u90 Z908 90),Z4971,(R u90 Z908 90),(R u90 Z908 90)⟩,⟨Z1834,(R (R Z5690 u56 56) u120 120),Z1834,Z1834⟩,⟨(R u57 Z2509 57),Z7016,(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3661,(R Z7751 u28 28),Z3661,Z3661⟩⟩⟩,⟨⟨⟨Z247,Z4056,Z247,Z247⟩,⟨(R u71 Z1171 71),(R Z5241 u96 96),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R u71 Z2021 71),(R Z6533 u28 28),(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R (R Z2717 u84 84) u120 120),(R Z7353 u28 28),(R (R Z2717 u84 84) u120 120),(R (R Z2717 u84 84) u120 120)⟩⟩,⟨⟨(R u90 (R u74 Z476 74) 90),Z4399,(R u90 (R u74 Z476 74) 90),(R u90 (R u74 Z476 74) 90)⟩,⟨(R Z1471 u61 61),Z5458,(R Z1471 u61 61),(R Z1471 u61 61)⟩,⟨(R u12 Z2246 12),(R Z6811 u68 68),(R u12 Z2246 12),(R u12 Z2246 12)⟩,⟨(R u121 Z3059 121),(R Z7512 u28 28),(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨(R u7 Z723 7),Z4624,(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1746,(R Z5596 u96 96),Z1746,Z1746⟩,⟨Z2396,Z6919,Z2396,Z2396⟩,⟨Z3449,Z7641,Z3449,Z3449⟩⟩,⟨⟨(R u20 Z973 20),Z4991,(R u20 Z973 20),(R u20 Z973 20)⟩,⟨Z1865,(R (R (R Z5722 u56 56) u107 107) u120 120),Z1865,Z1865⟩,⟨Z2582,Z7191,Z2582,Z2582⟩,⟨Z3710,(R Z7768 u28 28),Z3710,Z3710⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3762,Z7800,(R u65 Z21 65)⟩,⟨(R u117 Z1062 117),(R (R Z5018 u56 56) u120 120),(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨Z1928,(R Z5759 u107 107),Z1928,Z1928⟩,⟨Z2626,(R Z7238 u28 28),Z2626,Z2626⟩⟩,⟨⟨(R u71 Z321 71),Z4207,(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R u121 (R u90 Z1270 90) 121),(R Z5278 u107 107),(R u121 (R u90 Z1270 90) 121),(R u121 (R u90 Z1270 90) 121)⟩,⟨(R Z2080 u120 120),(R Z6756 u68 68),(R Z2080 u120 120),(R Z2080 u120 120)⟩,⟨(R u126 (R u117 Z2806 117) 126),Z7435,(R u126 (R u117 Z2806 117) 126),(R u126 (R u117 Z2806 117) 126)⟩⟩,⟨⟨(R u12 Z564 12),(R (R (R Z4459 u56 56) u96 96) u120 120),(R u12 Z564 12),(R u12 Z564 12)⟩,⟨(R u63 Z1566 63),(R (R Z5500 u56 56) u120 120),(R u63 Z1566 63),(R u63 Z1566 63)⟩,⟨(R (R Z2290 u76 76) u107 107),(R (R Z6840 u28 28) u68 68),(R (R Z2290 u76 76) u107 107),(R (R Z2290 u76 76) u107 107)⟩,⟨(R Z3121 u122 122),Z7561,(R Z3121 u122 122),(R Z3121 u122 122)⟩⟩,⟨⟨Z782,Z4922,Z782,Z782⟩,⟨Z1787,(R Z5625 u96 96),Z1787,Z1787⟩,⟨Z2463,(R Z6961 u28 28),Z2463,Z2463⟩,⟨Z3572,Z7707,Z3572,Z3572⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3825,Z7831,(R u1 Z41 1)⟩,⟨Z1106,Z5042,Z1106,Z1106⟩,⟨Z1962,(R (R (R Z5799 u56 56) u107 107) u120 120),Z1962,Z1962⟩,⟨Z2657,Z7261,Z2657,Z2657⟩⟩,⟨⟨(R u7 Z338 7),Z4314,(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R Z1364 u28 28),(R (R Z5304 u56 56) u120 120),(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨Z2147,(R Z6779 u68 68),Z2147,Z2147⟩,⟨(R u57 Z2941 57),Z7459,(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨Z649,Z4515,Z649,Z649⟩,⟨Z1659,Z5534,Z1659,Z1659⟩,⟨Z2336,(R Z6857 u68 68),Z2336,Z2336⟩,⟨(R (R (R Z3315 u96 96) u120 120) u127 127),(R Z7588 u28 28),(R (R (R Z3315 u96 96) u120 120) u127 127),(R (R (R Z3315 u96 96) u120 120) u127 127)⟩⟩,⟨⟨(R u65 Z849 65),Z4956,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1822,Z5661,Z1822,Z1822⟩,⟨Z2495,Z6990,Z2495,Z2495⟩,⟨Z3618,(R Z7738 u28 28),Z3618,Z3618⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3875,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R u7 Z1141 7),Z5225,(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u7 Z1990 7),Z5841,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨Z2680,Z7300,Z2680,Z2680⟩⟩,⟨⟨(R u1 Z402 1),(R (R Z4358 u56 56) u120 120),(R u1 Z402 1),(R u1 Z402 1)⟩,⟨Z1389,(R (R Z5434 u96 96) u107 107),Z1389,Z1389⟩,⟨Z2194,(R Z6797 u68 68),Z2194,Z2194⟩,⟨(R u63 (R u57 Z3019 57) 63),Z7486,(R u63 (R u57 Z3019 57) 63),(R u63 (R u57 Z3019 57) 63)⟩⟩,⟨⟨(R u74 Z691 74),Z4570,(R u74 Z691 74),(R u74 Z691 74)⟩,⟨Z1723,Z5560,Z1723,Z1723⟩,⟨(R u62 Z2367 62),(R Z6879 u68 68),(R u62 Z2367 62),(R u62 Z2367 62)⟩,⟨Z3385,Z7608,Z3385,Z3385⟩⟩,⟨⟨Z917,(R (R Z4976 u56 56) u120 120),Z917,Z917⟩,⟨Z1838,Z5696,Z1838,Z1838⟩,⟨(R u121 (R u117 Z2538 117) 121),Z7023,(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩,⟨Z3672,(R Z7755 u28 28),Z3672,Z3672⟩⟩⟩,⟨⟨⟨Z270,(R Z4071 u96 96),Z270,Z270⟩,⟨Z1182,Z5256,Z1182,Z1182⟩,⟨Z2030,(R Z6719 u68 68),Z2030,Z2030⟩,⟨(R u117 Z2749 117),Z7367,(R u117 Z2749 117),(R u117 Z2749 117)⟩⟩,⟨⟨(R u90 (R u74 Z486 74) 90),Z4416,(R u90 (R u74 Z486 74) 90),(R u90 (R u74 Z486 74) 90)⟩,⟨(R (R Z1495 u94 94) u125 125),Z5468,(R (R Z1495 u94 94) u125 125),(R (R Z1495 u94 94) u125 125)⟩,⟨(R u12 Z2252 12),(R Z6816 u68 68),(R u12 Z2252 12),(R u12 Z2252 12)⟩,⟨(R (R Z3093 u28 28) u64 64),Z7518,(R (R Z3093 u28 28) u64 64),(R (R Z3093 u28 28) u64 64)⟩⟩,⟨⟨(R u71 Z739 71),(R (R Z4639 u56 56) u120 120),(R u71 Z739 71),(R u71 Z739 71)⟩,⟨Z1752,(R Z5601 u96 96),Z1752,Z1752⟩,⟨(R u63 Z2407 63),Z6926,(R u63 Z2407 63),(R u63 Z2407 63)⟩,⟨Z3456,Z7674,Z3456,Z3456⟩⟩,⟨⟨(R u20 Z980 20),Z4996,(R u20 Z980 20),(R u20 Z980 20)⟩,⟨(R Z1869 u68 68),Z5727,(R Z1869 u68 68),(R Z1869 u68 68)⟩,⟨Z2589,Z7199,Z2589,Z2589⟩,⟨Z3716,Z7774,Z3716,Z3716⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3776,Z7810,(R u65 Z25 65)⟩,⟨Z1076,(R Z5024 u107 107),Z1076,Z1076⟩,⟨Z1942,(R (R Z5765 u56 56) u120 120),Z1942,Z1942⟩,⟨Z2638,Z7245,Z2638,Z2638⟩⟩,⟨⟨(R u71 Z326 71),Z4215,(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R u121 Z1277 121),(R Z5283 u107 107),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R u57 Z2086 57),(R Z6761 u68 68),(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u126 Z2818 126),Z7441,(R u126 Z2818 126),(R u126 Z2818 126)⟩⟩,⟨⟨Z609,Z4474,Z609,Z609⟩,⟨(R Z1600 u96 96),(R Z5511 u96 96),(R Z1600 u96 96),(R Z1600 u96 96)⟩,⟨(R Z2294 u76 76),(R (R Z6844 u28 28) u68 68),(R Z2294 u76 76),(R Z2294 u76 76)⟩,⟨(R u62 Z3193 62),(R Z7568 u28 28),(R u62 Z3193 62),(R u62 Z3193 62)⟩⟩,⟨⟨(R Z806 u76 76),Z4926,(R Z806 u76 76),(R Z806 u76 76)⟩,⟨Z1792,(R Z5632 u96 96),Z1792,Z1792⟩,⟨(R Z2478 u64 64),Z6971,(R Z2478 u64 64),(R Z2478 u64 64)⟩,⟨Z3579,Z7715,Z3579,Z3579⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3854,Z7849,(R u65 Z67 65)⟩,⟨Z1118,(R (R Z5054 u56 56) u120 120),Z1118,Z1118⟩,⟨Z1969,(R (R (R Z5808 u56 56) u107 107) u120 120),Z1969,Z1969⟩,⟨Z2661,Z7267,Z2661,Z2661⟩⟩,⟨⟨(R u7 Z342 7),Z4322,(R u7 Z342 7),(R u7 Z342 7)⟩,⟨Z1370,Z5420,Z1370,Z1370⟩,⟨(R Z2161 u10 10),(R Z6784 u68 68),(R Z2161 u10 10),(R Z2161 u10 10)⟩,⟨(R (R u57 Z2948 57) u61 61),Z7465,(R (R u57 Z2948 57) u61 61),(R (R u57 Z2948 57) u61 61)⟩⟩,⟨⟨Z654,Z4528,Z654,Z654⟩,⟨(R u1 Z1674 1),Z5540,(R u1 Z1674 1),(R u1 Z1674 1)⟩,⟨(R Z2345 u125 125),(R Z6863 u68 68),(R Z2345 u125 125),(R Z2345 u125 125)⟩,⟨Z3328,(R Z7592 u28 28),Z3328,Z3328⟩⟩,⟨⟨(R u65 Z856 65),Z4961,(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1826,(R (R Z5669 u56 56) u120 120),Z1826,Z1826⟩,⟨Z2500,(R Z6995 u28 28),Z2500,Z2500⟩,⟨Z3635,(R Z7742 u28 28),Z3635,Z3635⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z3879,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u7 Z1148 7),(R (R Z5232 u56 56) u120 120),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u7 Z1997 7),(R (R Z5860 u56 56) u120 120),(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨Z2694,Z7320,Z2694,Z2694⟩⟩,⟨⟨(R u74 (R u65 Z422 65) 74),(R Z4372 u96 96),(R u74 (R u65 Z422 65) 74),(R u74 (R u65 Z422 65) 74)⟩,⟨Z1393,(R Z5438 u96 96),Z1393,Z1393⟩,⟨Z2206,(R Z6802 u68 68),Z2206,Z2206⟩,⟨(R u63 (R u57 Z3029 57) 63),Z7494,(R u63 (R u57 Z3029 57) 63),(R u63 (R u57 Z3029 57) 63)⟩⟩,⟨⟨(R u7 Z707 7),(R Z4594 u107 107),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1734,Z5575,Z1734,Z1734⟩,⟨(R u126 Z2382 126),Z6904,(R u126 Z2382 126),(R u126 Z2382 126)⟩,⟨Z3424,Z7623,Z3424,Z3424⟩⟩,⟨⟨Z958,(R Z4981 u96 96),Z958,Z958⟩,⟨Z1847,Z5710,Z1847,Z1847⟩,⟨(R u121 Z2547 121),Z7031,(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3689,(R Z7760 u28 28),Z3689,Z3689⟩⟩⟩,⟨⟨⟨Z291,(R Z4086 u107 107),Z291,Z291⟩,⟨(R u20 Z1199 20),Z5261,(R u20 Z1199 20),(R u20 Z1199 20)⟩,⟨(R Z2054 u56 56),(R Z6724 u68 68),(R Z2054 u56 56),(R Z2054 u56 56)⟩,⟨(R u117 Z2761 117),Z7405,(R u117 Z2761 117),(R u117 Z2761 117)⟩⟩,⟨⟨(R u12 Z499 12),(R Z4430 u96 96),(R u12 Z499 12),(R u12 Z499 12)⟩,⟨(R Z1499 u125 125),(R Z5475 u107 107),(R Z1499 u125 125),(R Z1499 u125 125)⟩,⟨Z2256,(R Z6824 u68 68),Z2256,Z2256⟩,⟨Z3103,(R Z7522 u28 28),Z3103,Z3103⟩⟩,⟨⟨(R u71 Z746 71),Z4654,(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1756,(R Z5606 u96 96),Z1756,Z1756⟩,⟨Z2429,Z6935,Z2429,Z2429⟩,⟨Z3501,(R Z7691 u28 28),Z3501,Z3501⟩⟩,⟨⟨(R u20 Z989 20),Z5002,(R u20 Z989 20),(R u20 Z989 20)⟩,⟨(R Z1894 u53 53),Z5733,(R Z1894 u53 53),(R Z1894 u53 53)⟩,⟨Z2599,Z7204,Z2599,Z2599⟩,⟨Z3725,Z7780,Z3725,Z3725⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z3739,Z7792,(R u1 Z12 1)⟩,⟨(R Z1046 u53 53),Z5007,(R Z1046 u53 53),(R Z1046 u53 53)⟩,⟨(R u117 Z1905 117),(R (R Z5744 u56 56) u120 120),(R u117 Z1905 117),(R u117 Z1905 117)⟩,⟨(R Z2610 u122 122),Z7218,(R Z2610 u122 122),(R Z2610 u122 122)⟩⟩,⟨⟨Z296,(R (R Z4111 u56 56) u120 120),Z296,Z296⟩,⟨(R (R (R Z1233 u84 84) u96 96) u120 120),(R Z5268 u107 107),(R (R (R Z1233 u84 84) u96 96) u120 120),(R (R (R Z1233 u84 84) u96 96) u120 120)⟩,⟨Z2067,(R Z6748 u68 68),Z2067,Z2067⟩,⟨(R (R u117 Z2770 117) u125 125),(R Z7413 u28 28),(R (R u117 Z2770 117) u125 125),(R (R u117 Z2770 117) u125 125)⟩⟩,⟨⟨(R (R Z541 u76 76) u107 107),(R Z4440 u96 96),(R (R Z541 u76 76) u107 107),(R (R Z541 u76 76) u107 107)⟩,⟨(R u62 Z1516 62),Z5486,(R u62 Z1516 62),(R u62 Z1516 62)⟩,⟨(R u12 Z2262 12),(R Z6833 u68 68),(R u12 Z2262 12),(R u12 Z2262 12)⟩,⟨Z3114,Z7536,Z3114,Z3114⟩⟩,⟨⟨Z758,(R (R Z4684 u56 56) u120 120),Z758,Z758⟩,⟨Z1761,(R (R (R Z5614 u56 56) u96 96) u120 120),Z1761,Z1761⟩,⟨(R Z2451 u127 127),Z6944,(R Z2451 u127 127),(R Z2451 u127 127)⟩,⟨Z3519,(R Z7696 u28 28),Z3519,Z3519⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3784,Z7823,(R u65 Z31 65)⟩,⟨Z1097,Z5031,Z1097,Z1097⟩,⟨Z1953,Z5777,Z1953,Z1953⟩,⟨Z2645,(R Z7253 u28 28),Z2645,Z2645⟩⟩,⟨⟨(R u71 Z331 71),Z4223,(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R u90 (R u74 Z1322 74) 90),Z5290,(R u90 (R u74 Z1322 74) 90),(R u90 (R u74 Z1322 74) 90)⟩,⟨(R u121 Z2117 121),(R Z6768 u68 68),(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R u117 Z2863 117),(R Z7449 u28 28),(R u117 Z2863 117),(R u117 Z2863 117)⟩⟩,⟨⟨Z631,Z4494,Z631,Z631⟩,⟨(R Z1605 u127 127),(R Z5516 u96 96),(R Z1605 u127 127),(R Z1605 u127 127)⟩,⟨(R Z2319 u61 61),(R Z6849 u68 68),(R Z2319 u61 61),(R Z2319 u61 61)⟩,⟨(R u126 (R (R (R Z3210 u94 94) u122 122) u125 125) 126),(R Z7578 u28 28),(R u126 (R (R (R Z3210 u94 94) u122 122) u125 125) 126),(R u126 (R (R (R Z3210 u94 94) u122 122) u125 125) 126)⟩⟩,⟨⟨(R u1 Z814 1),Z4931,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R Z1815 u107 107),(R Z5641 u96 96),(R Z1815 u107 107),(R Z1815 u107 107)⟩,⟨Z2486,Z6978,Z2486,Z2486⟩,⟨Z3596,Z7730,Z3596,Z3596⟩⟩⟩,⟨⟨⟨Z88,Z3862,Z88,Z88⟩,⟨(R Z1127 u94 94),Z5212,(R Z1127 u94 94),(R Z1127 u94 94)⟩,⟨Z1975,Z5821,Z1975,Z1975⟩,⟨Z2666,Z7276,Z2666,Z2666⟩⟩,⟨⟨(R u71 Z364 71),Z4339,(R u71 Z364 71),(R u71 Z364 71)⟩,⟨Z1376,Z5425,Z1376,Z1376⟩,⟨(R u74 Z2169 74),(R Z6789 u68 68),(R u74 Z2169 74),(R u74 Z2169 74)⟩,⟨(R u121 Z2962 121),Z7471,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨Z676,(R Z4554 u107 107),Z676,Z676⟩,⟨(R u65 Z1698 65),Z5546,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u62 Z2354 62),(R Z6868 u68 68),(R u62 Z2354 62),(R u62 Z2354 62)⟩,⟨Z3372,Z7598,Z3372,Z3372⟩⟩,⟨⟨Z897,Z4968,Z897,Z897⟩,⟨Z1831,(R Z5678 u107 107),Z1831,Z1831⟩,⟨Z2505,Z7003,Z2505,Z2505⟩,⟨Z3647,(R Z7748 u28 28),Z3647,Z3647⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),Z3885,(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R u71 Z1165 71),(R (R Z5238 u96 96) u107 107),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R u71 Z2016 71),Z6337,(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R (R Z2714 u84 84) u120 120),Z7329,(R (R Z2714 u84 84) u120 120),(R (R Z2714 u84 84) u120 120)⟩⟩,⟨⟨(R u65 Z431 65),(R Z4387 u107 107),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1461,(R Z5455 u107 107),Z1461,Z1461⟩,⟨Z2243,(R (R Z6808 u28 28) u68 68),Z2243,Z2243⟩,⟨(R u57 Z3034 57),Z7503,(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨(R u7 Z719 7),(R (R (R Z4611 u56 56) u107 107) u120 120),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1741,(R Z5591 u96 96),Z1741,Z1741⟩,⟨(R u126 Z2391 126),Z6913,(R u126 Z2391 126),(R u126 Z2391 126)⟩,⟨Z3439,Z7631,Z3439,Z3439⟩⟩,⟨⟨(R Z968 u84 84),(R Z4986 u96 96),(R Z968 u84 84),(R Z968 u84 84)⟩,⟨Z1856,(R Z5717 u107 107),Z1856,Z1856⟩,⟨Z2576,Z7184,Z2576,Z2576⟩,⟨Z3696,(R Z7765 u28 28),Z3696,Z3696⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3758,Z7796,(R u1 Z18 1)⟩,⟨Z1054,Z5014,Z1054,Z1054⟩,⟨Z1919,(R Z5755 u107 107),Z1919,Z1919⟩,⟨Z2619,Z7225,Z2619,Z2619⟩⟩,⟨⟨(R u71 Z318 71),Z4200,(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R u57 Z1250 57),(R (R Z5274 u56 56) u120 120),(R u57 Z1250 57),(R u57 Z1250 57)⟩,⟨(R Z2077 u120 120),(R Z6753 u68 68),(R Z2077 u120 120),(R Z2077 u120 120)⟩,⟨(R u62 Z2790 62),Z7423,(R u62 Z2790 62),(R u62 Z2790 62)⟩⟩,⟨⟨(R u12 Z551 12),(R Z4450 u96 96),(R u12 Z551 12),(R u12 Z551 12)⟩,⟨(R u63 Z1557 63),Z5492,(R u63 Z1557 63),(R u63 Z1557 63)⟩,⟨Z2282,(R Z6837 u68 68),Z2282,Z2282⟩,⟨(R Z3118 u122 122),Z7548,(R Z3118 u122 122),(R Z3118 u122 122)⟩⟩,⟨⟨Z772,(R (R Z4722 u56 56) u120 120),Z772,Z772⟩,⟨Z1765,(R (R Z5619 u96 96) u107 107),Z1765,Z1765⟩,⟨Z2458,Z6955,Z2458,Z2458⟩,⟨Z3528,Z7702,Z3528,Z3528⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3792,Z7827,(R u1 Z36 1)⟩,⟨Z1102,Z5037,Z1102,Z1102⟩,⟨Z1957,(R (R (R Z5793 u56 56) u107 107) u120 120),Z1957,Z1957⟩,⟨Z2652,Z7257,Z2652,Z2652⟩⟩,⟨⟨(R u7 Z335 7),(R (R Z4241 u56 56) u120 120),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨Z1358,Z5298,Z1358,Z1358⟩,⟨(R Z2131 u107 107),(R Z6773 u68 68),(R Z2131 u107 107),(R Z2131 u107 107)⟩,⟨(R u57 Z2937 57),Z7456,(R u57 Z2937 57),(R u57 Z2937 57)⟩⟩,⟨⟨Z644,(R (R Z4504 u56 56) u120 120),Z644,Z644⟩,⟨(R (R Z1629 u28 28) u64 64),(R (R Z5529 u56 56) u120 120),(R (R Z1629 u28 28) u64 64),(R (R Z1629 u28 28) u64 64)⟩,⟨Z2330,(R Z6854 u68 68),Z2330,Z2330⟩,⟨(R (R u63 (R Z3234 u61 61) 63) u64 64),Z7584,(R (R u63 (R Z3234 u61 61) 63) u64 64),(R (R u63 (R Z3234 u61 61) 63) u64 64)⟩⟩,⟨⟨(R u65 Z843 65),Z4952,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1819,Z5655,Z1819,Z1819⟩,⟨Z2490,Z6983,Z2490,Z2490⟩,⟨Z3615,(R Z7735 u28 28),Z3615,Z3615⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3868,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R u7 Z1135 7),Z5220,(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u7 Z1984 7),(R (R Z5829 u56 56) u120 120),(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨Z2674,Z7288,Z2674,Z2674⟩⟩,⟨⟨Z387,Z4350,Z387,Z387⟩,⟨Z1385,(R Z5431 u96 96),Z1385,Z1385⟩,⟨(R u74 Z2177 74),(R Z6794 u68 68),(R u74 Z2177 74),(R u74 Z2177 74)⟩,⟨(R u62 (R u57 Z2970 57) 62),Z7481,(R u62 (R u57 Z2970 57) 62),(R u62 (R u57 Z2970 57) 62)⟩⟩,⟨⟨(R u74 Z683 74),Z4566,(R u74 Z683 74),(R u74 Z683 74)⟩,⟨(R u65 Z1704 65),(R (R (R Z5556 u56 56) u107 107) u120 120),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R u62 Z2362 62),(R Z6876 u68 68),(R u62 Z2362 62),(R u62 Z2362 62)⟩,⟨Z3380,Z7604,Z3380,Z3380⟩⟩,⟨⟨Z909,Z4972,Z909,Z909⟩,⟨Z1835,Z5691,Z1835,Z1835⟩,⟨(R u57 Z2521 57),Z7018,(R u57 Z2521 57),(R u57 Z2521 57)⟩,⟨Z3663,(R Z7752 u28 28),Z3663,Z3663⟩⟩⟩,⟨⟨⟨Z267,Z4062,Z267,Z267⟩,⟨(R u71 Z1172 71),(R Z5242 u96 96),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R u71 Z2022 71),(R Z6714 u68 68),(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R (R Z2718 u84 84) u120 120),(R Z7356 u28 28),(R (R Z2718 u84 84) u120 120),(R (R Z2718 u84 84) u120 120)⟩⟩,⟨⟨(R u90 (R u74 Z483 74) 90),Z4400,(R u90 (R u74 Z483 74) 90),(R u90 (R u74 Z483 74) 90)⟩,⟨(R Z1473 u61 61),(R (R Z5461 u56 56) u120 120),(R Z1473 u61 61),(R Z1473 u61 61)⟩,⟨Z2248,(R Z6813 u68 68),Z2248,Z2248⟩,⟨(R (R Z3069 u107 107) u127 127),Z7513,(R (R Z3069 u107 107) u127 127),(R (R Z3069 u107 107) u127 127)⟩⟩,⟨⟨(R u7 Z725 7),Z4627,(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1749,(R Z5598 u96 96),Z1749,Z1749⟩,⟨Z2401,Z6920,Z2401,Z2401⟩,⟨Z3451,(R Z7650 u28 28),Z3451,Z3451⟩⟩,⟨⟨(R u20 Z974 20),Z4992,(R u20 Z974 20),(R u20 Z974 20)⟩,⟨(R Z1866 u68 68),(R Z5723 u107 107),(R Z1866 u68 68),(R Z1866 u68 68)⟩,⟨Z2584,(R Z7192 u28 28),Z2584,Z2584⟩,⟨Z3712,Z7769,Z3712,Z3712⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3763,Z7801,(R u65 Z22 65)⟩,⟨(R u117 Z1064 117),Z5019,(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨Z1930,Z5761,Z1930,Z1930⟩,⟨Z2632,Z7239,Z2632,Z2632⟩⟩,⟨⟨(R u71 Z322 71),Z4208,(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R u121 (R u90 Z1271 90) 121),(R Z5279 u107 107),(R u121 (R u90 Z1271 90) 121),(R u121 (R u90 Z1271 90) 121)⟩,⟨(R Z2081 u120 120),(R Z6757 u68 68),(R Z2081 u120 120),(R Z2081 u120 120)⟩,⟨(R u126 (R u117 Z2807 117) 126),Z7436,(R u126 (R u117 Z2807 117) 126),(R u126 (R u117 Z2807 117) 126)⟩⟩,⟨⟨(R (R u12 (R Z570 u10 10) 12) u28 28),(R Z4462 u96 96),(R (R u12 (R Z570 u10 10) 12) u28 28),(R (R u12 (R Z570 u10 10) 12) u28 28)⟩,⟨Z1574,(R (R Z5506 u56 56) u120 120),Z1574,Z1574⟩,⟨(R (R Z2291 u76 76) u107 107),(R (R Z6841 u28 28) u68 68),(R (R Z2291 u76 76) u107 107),(R (R Z2291 u76 76) u107 107)⟩,⟨(R Z3123 u122 122),Z7562,(R Z3123 u122 122),(R Z3123 u122 122)⟩⟩,⟨⟨Z788,Z4923,Z788,Z788⟩,⟨Z1788,(R Z5626 u96 96),Z1788,Z1788⟩,⟨Z2472,Z6965,Z2472,Z2472⟩,⟨Z3574,Z7708,Z3574,Z3574⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3830,Z7832,(R u1 Z42 1)⟩,⟨Z1108,(R (R Z5044 u56 56) u120 120),Z1108,Z1108⟩,⟨Z1963,(R Z5800 u107 107),Z1963,Z1963⟩,⟨Z2658,Z7262,Z2658,Z2658⟩⟩,⟨⟨(R u7 Z339 7),Z4316,(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R Z1366 u28 28),(R (R Z5310 u56 56) u120 120),(R Z1366 u28 28),(R Z1366 u28 28)⟩,⟨Z2157,(R Z6780 u68 68),Z2157,Z2157⟩,⟨(R u57 Z2945 57),Z7461,(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨Z650,(R Z4518 u107 107),Z650,Z650⟩,⟨(R u1 Z1663 1),Z5535,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2339,(R Z6858 u68 68),Z2339,Z2339⟩,⟨Z3317,(R Z7589 u28 28),Z3317,Z3317⟩⟩,⟨⟨(R u65 Z851 65),Z4958,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1823,(R Z5663 u107 107),Z1823,Z1823⟩,⟨Z2497,(R Z6992 u28 28),Z2497,Z2497⟩,⟨Z3619,(R Z7739 u28 28),Z3619,Z3619⟩⟩⟩,⟨⟨⟨(R u20 (R u12 Z158 12) 20),Z3876,(R u20 (R u12 Z158 12) 20),(R u20 (R u12 Z158 12) 20)⟩,⟨(R u7 Z1143 7),Z5227,(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R u7 Z1992 7),(R (R Z5844 u56 56) u120 120),(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u20 Z2681 20),Z7301,(R u20 Z2681 20),(R u20 Z2681 20)⟩⟩,⟨⟨(R u74 (R u65 Z415 65) 74),(R (R Z4359 u56 56) u120 120),(R u74 (R u65 Z415 65) 74),(R u74 (R u65 Z415 65) 74)⟩,⟨Z1390,(R Z5435 u96 96),Z1390,Z1390⟩,⟨Z2196,(R Z6799 u68 68),Z2196,Z2196⟩,⟨(R u57 Z3020 57),Z7490,(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R u74 Z696 74),(R (R Z4578 u56 56) u120 120),(R u74 Z696 74),(R u74 Z696 74)⟩,⟨Z1724,(R (R Z5563 u56 56) u120 120),Z1724,Z1724⟩,⟨(R u62 Z2368 62),(R Z6881 u68 68),(R u62 Z2368 62),(R u62 Z2368 62)⟩,⟨Z3386,Z7613,Z3386,Z3386⟩⟩,⟨⟨(R u20 Z926 20),Z4977,(R u20 Z926 20),(R u20 Z926 20)⟩,⟨Z1844,(R (R Z5699 u56 56) u120 120),Z1844,Z1844⟩,⟨(R u121 Z2541 121),Z7024,(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3675,(R Z7756 u28 28),Z3675,Z3675⟩⟩⟩,⟨⟨⟨Z287,Z4074,Z287,Z287⟩,⟨(R u20 Z1183 20),Z5258,(R u20 Z1183 20),(R u20 Z1183 20)⟩,⟨Z2041,(R Z6720 u68 68),Z2041,Z2041⟩,⟨(R u117 Z2752 117),Z7398,(R u117 Z2752 117),(R u117 Z2752 117)⟩⟩,⟨⟨(R (R u74 Z488 74) u76 76),(R Z4422 u96 96),(R (R u74 Z488 74) u76 76),(R (R u74 Z488 74) u76 76)⟩,⟨(R (R Z1496 u94 94) u125 125),(R (R Z5470 u56 56) u120 120),(R (R Z1496 u94 94) u125 125),(R (R Z1496 u94 94) u125 125)⟩,⟨Z2253,(R Z6818 u68 68),Z2253,Z2253⟩,⟨(R (R Z3094 u28 28) u64 64),Z7519,(R (R Z3094 u28 28) u64 64),(R (R Z3094 u28 28) u64 64)⟩⟩,⟨⟨(R u71 Z740 71),(R (R Z4640 u56 56) u120 120),(R u71 Z740 71),(R u71 Z740 71)⟩,⟨Z1753,(R Z5602 u96 96),Z1753,Z1753⟩,⟨(R u63 Z2411 63),Z6929,(R u63 Z2411 63),(R u63 Z2411 63)⟩,⟨Z3458,(R Z7688 u28 28),Z3458,Z3458⟩⟩,⟨⟨(R u20 Z982 20),Z4997,(R u20 Z982 20),(R u20 Z982 20)⟩,⟨(R Z1870 u68 68),(R (R Z5729 u56 56) u120 120),(R Z1870 u68 68),(R Z1870 u68 68)⟩,⟨Z2590,Z7200,Z2590,Z2590⟩,⟨Z3718,Z7777,Z3718,Z3718⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3778,Z7812,(R u65 Z27 65)⟩,⟨Z1077,(R (R (R Z5026 u56 56) u107 107) u120 120),Z1077,Z1077⟩,⟨Z1949,Z5768,Z1949,Z1949⟩,⟨Z2640,Z7246,Z2640,Z2640⟩⟩,⟨⟨(R u71 Z327 71),Z4216,(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R u121 Z1279 121),Z5285,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R u57 Z2089 57),(R Z6762 u68 68),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨Z2825,Z7442,Z2825,Z2825⟩⟩,⟨⟨Z620,Z4475,Z620,Z620⟩,⟨(R (R Z1601 u96 96) u127 127),(R (R Z5512 u96 96) u107 107),(R (R Z1601 u96 96) u127 127),(R (R Z1601 u96 96) u127 127)⟩,⟨Z2295,(R (R Z6845 u28 28) u68 68),Z2295,Z2295⟩,⟨(R (R u62 (R Z3194 u61 61) 62) u64 64),Z7569,(R (R u62 (R Z3194 u61 61) 62) u64 64),(R (R u62 (R Z3194 u61 61) 62) u64 64)⟩⟩,⟨⟨(R (R Z807 u76 76) u96 96),Z4927,(R (R Z807 u76 76) u96 96),(R (R Z807 u76 76) u96 96)⟩,⟨Z1794,(R Z5633 u96 96),Z1794,Z1794⟩,⟨(R Z2480 u64 64),(R Z6972 u28 28),(R Z2480 u64 64),(R Z2480 u64 64)⟩,⟨Z3589,Z7723,Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3858,Z7852,(R u65 Z68 65)⟩,⟨Z1121,Z5208,Z1121,Z1121⟩,⟨Z1971,(R Z5809 u107 107),Z1971,Z1971⟩,⟨Z2662,Z7269,Z2662,Z2662⟩⟩,⟨⟨(R u7 Z343 7),Z4330,(R u7 Z343 7),(R u7 Z343 7)⟩,⟨Z1372,Z5421,Z1372,Z1372⟩,⟨(R Z2162 u10 10),(R Z6785 u68 68),(R Z2162 u10 10),(R Z2162 u10 10)⟩,⟨(R u121 Z2955 121),Z7466,(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨Z656,Z4530,Z656,Z656⟩,⟨(R u65 Z1689 65),(R Z5542 u107 107),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R Z2346 u125 125),(R Z6864 u68 68),(R Z2346 u125 125),(R Z2346 u125 125)⟩,⟨Z3333,(R Z7593 u28 28),Z3333,Z3333⟩⟩,⟨⟨Z859,(R (R Z4963 u56 56) u120 120),Z859,Z859⟩,⟨Z1827,Z5670,Z1827,Z1827⟩,⟨Z2501,(R Z6996 u28 28),Z2501,Z2501⟩,⟨Z3641,(R Z7743 u28 28),Z3641,Z3641⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),Z3880,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u7 Z1149 7),Z5233,(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R u71 Z2007 71),(R (R Z5866 u56 56) u120 120),(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨Z2695,(R Z7322 u28 28),Z2695,Z2695⟩⟩,⟨⟨(R u65 Z424 65),Z4379,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u90 Z1424 90),(R (R (R Z5440 u56 56) u96 96) u120 120),(R u90 Z1424 90),(R u90 Z1424 90)⟩,⟨Z2207,(R Z6803 u68 68),Z2207,Z2207⟩,⟨(R u63 (R u57 Z3030 57) 63),Z7496,(R u63 (R u57 Z3030 57) 63),(R u63 (R u57 Z3030 57) 63)⟩⟩,⟨⟨(R u7 Z710 7),(R Z4595 u107 107),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1735,(R (R Z5578 u56 56) u120 120),Z1735,Z1735⟩,⟨(R u126 Z2384 126),Z6905,(R u126 Z2384 126),(R u126 Z2384 126)⟩,⟨Z3425,Z7625,Z3425,Z3425⟩⟩,⟨⟨Z961,(R (R Z4982 u96 96) u107 107),Z961,Z961⟩,⟨Z1849,Z5711,Z1849,Z1849⟩,⟨(R u121 Z2548 121),Z7035,(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3690,(R Z7761 u28 28),Z3690,Z3690⟩⟩⟩,⟨⟨⟨Z292,(R Z4087 u107 107),Z292,Z292⟩,⟨(R (R Z1229 u84 84) u96 96),Z5262,(R (R Z1229 u84 84) u96 96),(R (R Z1229 u84 84) u96 96)⟩,⟨(R Z2055 u56 56),(R Z6725 u68 68),(R Z2055 u56 56),(R Z2055 u56 56)⟩,⟨(R u117 Z2764 117),Z7407,(R u117 Z2764 117),(R u117 Z2764 117)⟩⟩,⟨⟨(R u12 Z500 12),(R Z4431 u96 96),(R u12 Z500 12),(R u12 Z500 12)⟩,⟨(R u62 Z1504 62),(R (R (R Z5478 u56 56) u107 107) u120 120),(R u62 Z1504 62),(R u62 Z1504 62)⟩,⟨(R u12 Z2257 12),(R (R Z6829 u28 28) u68 68),(R u12 Z2257 12),(R u12 Z2257 12)⟩,⟨Z3104,(R Z7524 u28 28),Z3104,Z3104⟩⟩,⟨⟨(R u71 Z748 71),(R (R Z4662 u56 56) u120 120),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1757,(R (R Z5608 u96 96) u107 107),Z1757,Z1757⟩,⟨Z2431,Z6937,Z2431,Z2431⟩,⟨Z3503,(R Z7692 u28 28),Z3503,Z3503⟩⟩,⟨⟨(R (R u20 Z992 20) u28 28),(R Z5003 u107 107),(R (R u20 Z992 20) u28 28),(R (R u20 Z992 20) u28 28)⟩,⟨Z1899,(R (R Z5735 u56 56) u120 120),Z1899,Z1899⟩,⟨Z2602,Z7211,Z2602,Z2602⟩,⟨Z3733,Z7781,Z3733,Z3733⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z13 1),Z3741,Z7793,(R u1 Z13 1)⟩,⟨(R Z1049 u53 53),(R (R Z5009 u56 56) u120 120),(R Z1049 u53 53),(R Z1049 u53 53)⟩,⟨(R u117 Z1909 117),(R (R Z5750 u56 56) u120 120),(R u117 Z1909 117),(R u117 Z1909 117)⟩,⟨(R Z2611 u122 122),Z7220,(R Z2611 u122 122),(R Z2611 u122 122)⟩⟩,⟨⟨Z297,Z4114,Z297,Z297⟩,⟨(R (R (R Z1234 u84 84) u96 96) u120 120),Z5269,(R (R (R Z1234 u84 84) u96 96) u120 120),(R (R (R Z1234 u84 84) u96 96) u120 120)⟩,⟨Z2069,(R Z6749 u68 68),Z2069,Z2069⟩,⟨(R (R u117 Z2771 117) u125 125),Z7419,(R (R u117 Z2771 117) u125 125),(R (R u117 Z2771 117) u125 125)⟩⟩,⟨⟨(R (R Z543 u76 76) u107 107),(R Z4443 u96 96),(R (R Z543 u76 76) u107 107),(R (R Z543 u76 76) u107 107)⟩,⟨(R u62 Z1520 62),Z5488,(R u62 Z1520 62),(R u62 Z1520 62)⟩,⟨Z2263,(R Z6834 u68 68),Z2263,Z2263⟩,⟨Z3115,Z7537,Z3115,Z3115⟩⟩,⟨⟨Z761,(R (R Z4698 u56 56) u120 120),Z761,Z761⟩,⟨Z1762,(R Z5615 u96 96),Z1762,Z1762⟩,⟨(R (R Z2452 u107 107) u127 127),Z6945,(R (R Z2452 u107 107) u127 127),(R (R Z2452 u107 107) u127 127)⟩,⟨Z3521,Z7698,Z3521,Z3521⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3786,Z7824,(R u65 Z32 65)⟩,⟨Z1098,(R (R Z5033 u56 56) u120 120),Z1098,Z1098⟩,⟨Z1954,(R (R Z5780 u56 56) u120 120),Z1954,Z1954⟩,⟨Z2646,(R Z7254 u28 28),Z2646,Z2646⟩⟩,⟨⟨(R u71 Z332 71),Z4227,(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R u90 (R u74 Z1328 74) 90),Z5292,(R u90 (R u74 Z1328 74) 90),(R u90 (R u74 Z1328 74) 90)⟩,⟨(R u121 Z2119 121),(R (R Z6769 u28 28) u68 68),(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R u117 Z2864 117),(R Z7450 u28 28),(R u117 Z2864 117),(R u117 Z2864 117)⟩⟩,⟨⟨Z632,(R (R Z4501 u56 56) u120 120),Z632,Z632⟩,⟨Z1609,(R (R (R Z5518 u56 56) u96 96) u120 120),Z1609,Z1609⟩,⟨(R Z2320 u61 61),(R Z6851 u68 68),(R Z2320 u61 61),(R Z2320 u61 61)⟩,⟨(R u63 Z3231 63),Z7579,(R u63 Z3231 63),(R u63 Z3231 63)⟩⟩,⟨⟨(R u1 Z817 1),Z4932,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R Z1816 u107 107),(R (R (R Z5644 u56 56) u96 96) u120 120),(R Z1816 u107 107),(R Z1816 u107 107)⟩,⟨Z2487,Z6979,Z2487,Z2487⟩,⟨Z3611,Z7732,Z3611,Z3611⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3863,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R Z1128 u94 94),Z5214,(R Z1128 u94 94),(R Z1128 u94 94)⟩,⟨Z1976,Z5823,Z1976,Z1976⟩,⟨Z2668,Z7277,Z2668,Z2668⟩⟩,⟨⟨(R u71 Z368 71),Z4340,(R u71 Z368 71),(R u71 Z368 71)⟩,⟨Z1377,Z5426,Z1377,Z1377⟩,⟨(R u74 Z2171 74),(R Z6790 u68 68),(R u74 Z2171 74),(R u74 Z2171 74)⟩,⟨(R u121 Z2963 121),Z7472,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R Z678 u10 10),(R Z4555 u107 107),(R Z678 u10 10),(R Z678 u10 10)⟩,⟨(R u65 Z1700 65),(R (R Z5548 u56 56) u120 120),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u62 Z2356 62),(R Z6869 u68 68),(R u62 Z2356 62),(R u62 Z2356 62)⟩,⟨Z3373,Z7601,Z3373,Z3373⟩⟩,⟨⟨(R u90 Z899 90),Z4969,(R u90 Z899 90),(R u90 Z899 90)⟩,⟨Z1832,Z5680,Z1832,Z1832⟩,⟨Z2506,Z7006,Z2506,Z2506⟩,⟨Z3651,(R Z7749 u28 28),Z3651,Z3651⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z232 65) 71),Z3886,(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R u71 Z1167 71),(R Z5239 u96 96),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R u71 Z2018 71),(R Z6493 u28 28),(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R (R Z2715 u84 84) u120 120),(R Z7333 u28 28),(R (R Z2715 u84 84) u120 120),(R (R Z2715 u84 84) u120 120)⟩⟩,⟨⟨(R u90 (R u74 Z472 74) 90),Z4391,(R u90 (R u74 Z472 74) 90),(R u90 (R u74 Z472 74) 90)⟩,⟨(R Z1469 u61 61),Z5456,(R Z1469 u61 61),(R Z1469 u61 61)⟩,⟨Z2244,(R Z6809 u68 68),Z2244,Z2244⟩,⟨(R u121 Z3046 121),Z7508,(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨(R u7 Z720 7),(R Z4614 u107 107),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1743,(R Z5593 u96 96),Z1743,Z1743⟩,⟨(R u126 Z2393 126),Z6916,(R u126 Z2393 126),(R u126 Z2393 126)⟩,⟨Z3443,Z7634,Z3443,Z3443⟩⟩,⟨⟨Z969,(R (R (R Z4988 u56 56) u96 96) u120 120),Z969,Z969⟩,⟨Z1858,(R Z5718 u107 107),Z1858,Z1858⟩,⟨Z2579,Z7185,Z2579,Z2579⟩,⟨Z3707,(R Z7766 u28 28),Z3707,Z3707⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3759,Z7798,(R u65 Z19 65)⟩,⟨(R u117 Z1056 117),Z5015,(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨Z1924,(R Z5756 u107 107),Z1924,Z1924⟩,⟨Z2620,Z7227,Z2620,Z2620⟩⟩,⟨⟨(R u71 Z319 71),(R Z4204 u96 96),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R u121 (R u90 Z1265 90) 121),Z5275,(R u121 (R u90 Z1265 90) 121),(R u121 (R u90 Z1265 90) 121)⟩,⟨Z2078,(R (R Z6754 u28 28) u68 68),Z2078,Z2078⟩,⟨(R u62 Z2792 62),Z7428,(R u62 Z2792 62),(R u62 Z2792 62)⟩⟩,⟨⟨(R u12 Z553 12),(R Z4452 u96 96),(R u12 Z553 12),(R u12 Z553 12)⟩,⟨(R u63 Z1560 63),(R (R Z5496 u56 56) u120 120),(R u63 Z1560 63),(R u63 Z1560 63)⟩,⟨Z2285,(R Z6838 u68 68),Z2285,Z2285⟩,⟨(R Z3119 u122 122),Z7557,(R Z3119 u122 122),(R Z3119 u122 122)⟩⟩,⟨⟨Z774,(R (R Z4723 u56 56) u120 120),Z774,Z774⟩,⟨Z1773,(R (R (R (R Z5622 u56 56) u96 96) u107 107) u120 120),Z1773,Z1773⟩,⟨Z2459,Z6957,Z2459,Z2459⟩,⟨Z3531,Z7703,Z3531,Z3531⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3823,Z7828,(R u1 Z38 1)⟩,⟨Z1103,(R (R Z5039 u56 56) u120 120),Z1103,Z1103⟩,⟨Z1959,(R Z5794 u107 107),Z1959,Z1959⟩,⟨Z2655,Z7258,Z2655,Z2655⟩⟩,⟨⟨(R u7 Z336 7),(R (R Z4242 u56 56) u120 120),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R Z1362 u28 28),(R (R Z5300 u56 56) u120 120),(R Z1362 u28 28),(R Z1362 u28 28)⟩,⟨Z2136,(R Z6774 u68 68),Z2136,Z2136⟩,⟨(R u57 Z2939 57),Z7457,(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨Z646,Z4506,Z646,Z646⟩,⟨(R (R Z1631 u28 28) u64 64),Z5532,(R (R Z1631 u28 28) u64 64),(R (R Z1631 u28 28) u64 64)⟩,⟨Z2332,(R Z6855 u68 68),Z2332,Z2332⟩,⟨(R (R u63 (R Z3235 u61 61) 63) u64 64),Z7586,(R (R u63 (R Z3235 u61 61) 63) u64 64),(R (R u63 (R Z3235 u61 61) 63) u64 64)⟩⟩,⟨⟨(R u65 Z845 65),(R Z4953 u96 96),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1820,Z5658,Z1820,Z1820⟩,⟨Z2491,Z6986,Z2491,Z2491⟩,⟨Z3616,(R Z7736 u28 28),Z3616,Z3616⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3873,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R u7 Z1137 7),(R Z5222 u96 96),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u7 Z1986 7),(R (R Z5835 u56 56) u120 120),(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R u20 Z2675 20),Z7290,(R u20 Z2675 20),(R u20 Z2675 20)⟩⟩,⟨⟨(R u1 Z398 1),Z4352,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1387,(R Z5432 u96 96),Z1387,Z1387⟩,⟨(R u74 Z2180 74),(R Z6795 u68 68),(R u74 Z2180 74),(R u74 Z2180 74)⟩,⟨(R u62 (R u57 Z2971 57) 62),Z7483,(R u62 (R u57 Z2971 57) 62),(R u62 (R u57 Z2971 57) 62)⟩⟩,⟨⟨(R u74 Z685 74),Z4567,(R u74 Z685 74),(R u74 Z685 74)⟩,⟨Z1706,(R Z5557 u107 107),Z1706,Z1706⟩,⟨(R u62 Z2364 62),(R Z6877 u68 68),(R u62 Z2364 62),(R u62 Z2364 62)⟩,⟨Z3382,Z7605,Z3382,Z3382⟩⟩,⟨⟨(R u90 Z910 90),Z4973,(R u90 Z910 90),(R u90 Z910 90)⟩,⟨Z1836,Z5693,Z1836,Z1836⟩,⟨(R u57 Z2522 57),Z7019,(R u57 Z2522 57),(R u57 Z2522 57)⟩,⟨Z3665,(R Z7753 u28 28),Z3665,Z3665⟩⟩⟩,⟨⟨⟨Z268,Z4063,Z268,Z268⟩,⟨(R u71 Z1174 71),(R (R (R Z5244 u56 56) u96 96) u120 120),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R u71 Z2023 71),(R Z6717 u68 68),(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R u117 Z2746 117),(R Z7358 u28 28),(R u117 Z2746 117),(R u117 Z2746 117)⟩⟩,⟨⟨(R u74 Z484 74),Z4404,(R u74 Z484 74),(R u74 Z484 74)⟩,⟨Z1484,Z5465,Z1484,Z1484⟩,⟨(R u12 Z2249 12),(R Z6814 u68 68),(R u12 Z2249 12),(R u12 Z2249 12)⟩,⟨Z3071,Z7515,Z3071,Z3071⟩⟩,⟨⟨(R u71 Z733 71),Z4628,(R u71 Z733 71),(R u71 Z733 71)⟩,⟨Z1750,(R (R Z5599 u96 96) u107 107),Z1750,Z1750⟩,⟨Z2402,(R Z6922 u28 28),Z2402,Z2402⟩,⟨Z3452,Z7656,Z3452,Z3452⟩⟩,⟨⟨(R u20 Z976 20),(R Z4993 u107 107),(R u20 Z976 20),(R u20 Z976 20)⟩,⟨(R Z1867 u68 68),Z5725,(R Z1867 u68 68),(R Z1867 u68 68)⟩,⟨Z2585,Z7193,Z2585,Z2585⟩,⟨Z3713,Z7772,Z3713,Z3713⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3764,Z7808,(R u65 Z23 65)⟩,⟨(R u117 Z1067 117),(R Z5022 u107 107),(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨Z1931,Z5762,Z1931,Z1931⟩,⟨Z2635,Z7241,Z2635,Z2635⟩⟩,⟨⟨(R u71 Z324 71),Z4211,(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R u121 Z1274 121),(R Z5280 u107 107),(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨(R Z2082 u120 120),(R Z6759 u68 68),(R Z2082 u120 120),(R Z2082 u120 120)⟩,⟨(R u126 Z2815 126),Z7438,(R u126 Z2815 126),(R u126 Z2815 126)⟩⟩,⟨⟨(R (R u12 (R Z572 u10 10) 12) u28 28),Z4470,(R (R u12 (R Z572 u10 10) 12) u28 28),(R (R u12 (R Z572 u10 10) 12) u28 28)⟩,⟨Z1590,(R Z5509 u96 96),Z1590,Z1590⟩,⟨(R (R Z2292 u76 76) u107 107),(R (R Z6842 u28 28) u68 68),(R (R Z2292 u76 76) u107 107),(R (R Z2292 u76 76) u107 107)⟩,⟨(R u62 Z3191 62),Z7564,(R u62 Z3191 62),(R u62 Z3191 62)⟩⟩,⟨⟨Z799,(R Z4924 u96 96),Z799,Z799⟩,⟨Z1790,(R (R (R Z5629 u56 56) u96 96) u120 120),Z1790,Z1790⟩,⟨(R Z2475 u64 64),Z6968,(R Z2475 u64 64),(R Z2475 u64 64)⟩,⟨Z3575,Z7713,Z3575,Z3575⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3833,Z7843,(R u1 Z45 1)⟩,⟨Z1109,Z5045,Z1109,Z1109⟩,⟨Z1965,(R (R (R Z5804 u56 56) u107 107) u120 120),Z1965,Z1965⟩,⟨Z2659,Z7263,Z2659,Z2659⟩⟩,⟨⟨(R u7 Z340 7),(R Z4318 u96 96),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨Z1368,(R Z5418 u96 96),Z1368,Z1368⟩,⟨(R Z2159 u10 10),(R Z6782 u68 68),(R Z2159 u10 10),(R Z2159 u10 10)⟩,⟨(R u57 Z2946 57),Z7463,(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨Z651,Z4523,Z651,Z651⟩,⟨(R u1 Z1666 1),Z5536,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R Z2342 u125 125),(R Z6859 u68 68),(R Z2342 u125 125),(R Z2342 u125 125)⟩,⟨Z3321,(R Z7590 u28 28),Z3321,Z3321⟩⟩,⟨⟨(R u65 Z853 65),Z4959,(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1824,Z5665,Z1824,Z1824⟩,⟨Z2498,(R Z6993 u28 28),Z2498,Z2498⟩,⟨Z3620,(R Z7740 u28 28),Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R u20 (R u12 Z161 12) 20),Z3877,(R u20 (R u12 Z161 12) 20),(R u20 (R u12 Z161 12) 20)⟩,⟨(R u7 Z1145 7),Z5228,(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R u7 Z1995 7),(R (R Z5850 u56 56) u120 120),(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u20 Z2682 20),Z7307,(R u20 Z2682 20),(R u20 Z2682 20)⟩⟩,⟨⟨(R u74 (R u65 Z418 65) 74),(R (R Z4360 u56 56) u120 120),(R u74 (R u65 Z418 65) 74),(R u74 (R u65 Z418 65) 74)⟩,⟨Z1391,(R Z5436 u96 96),Z1391,Z1391⟩,⟨Z2198,(R Z6800 u68 68),Z2198,Z2198⟩,⟨(R u57 Z3021 57),(R Z7491 u28 28),(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨(R Z702 u94 94),(R (R Z4579 u56 56) u120 120),(R Z702 u94 94),(R Z702 u94 94)⟩,⟨Z1726,(R (R Z5569 u56 56) u120 120),Z1726,Z1726⟩,⟨(R u126 Z2377 126),(R Z6883 u68 68),(R u126 Z2377 126),(R u126 Z2377 126)⟩,⟨Z3388,Z7614,Z3388,Z3388⟩⟩,⟨⟨Z943,(R Z4979 u96 96),Z943,Z943⟩,⟨Z1845,(R (R Z5705 u56 56) u120 120),Z1845,Z1845⟩,⟨(R u121 Z2542 121),Z7025,(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3677,(R Z7758 u28 28),Z3677,Z3677⟩⟩⟩,⟨⟨⟨Z288,Z4083,Z288,Z288⟩,⟨(R u20 Z1187 20),(R Z5259 u107 107),(R u20 Z1187 20),(R u20 Z1187 20)⟩,⟨Z2052,(R (R Z6721 u28 28) u68 68),Z2052,Z2052⟩,⟨(R u117 Z2755 117),Z7400,(R u117 Z2755 117),(R u117 Z2755 117)⟩⟩,⟨⟨Z493,(R Z4423 u96 96),Z493,Z493⟩,⟨(R (R Z1497 u94 94) u125 125),Z5471,(R (R Z1497 u94 94) u125 125),(R (R Z1497 u94 94) u125 125)⟩,⟨Z2254,(R (R Z6819 u28 28) u68 68),Z2254,Z2254⟩,⟨(R (R Z3097 u28 28) u64 64),Z7520,(R (R Z3097 u28 28) u64 64),(R (R Z3097 u28 28) u64 64)⟩⟩,⟨⟨(R u71 Z742 71),Z4644,(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1754,(R Z5603 u96 96),Z1754,Z1754⟩,⟨(R u63 Z2413 63),Z6931,(R u63 Z2413 63),(R u63 Z2413 63)⟩,⟨Z3469,(R Z7689 u28 28),Z3469,Z3469⟩⟩,⟨⟨(R u20 Z983 20),(R (R Z4999 u56 56) u120 120),(R u20 Z983 20),(R u20 Z983 20)⟩,⟨Z1871,Z5730,Z1871,Z1871⟩,⟨Z2596,Z7202,Z2596,Z2596⟩,⟨Z3719,Z7778,Z3719,Z3719⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3780,Z7813,(R u65 Z28 65)⟩,⟨Z1079,(R Z5027 u107 107),Z1079,Z1079⟩,⟨Z1950,Z5769,Z1950,Z1950⟩,⟨Z2642,(R Z7248 u28 28),Z2642,Z2642⟩⟩,⟨⟨(R u71 Z328 71),(R Z4218 u107 107),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R u121 Z1280 121),Z5286,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R u57 Z2095 57),(R Z6764 u68 68),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u63 Z2842 63),(R Z7444 u28 28),(R u63 Z2842 63),(R u63 Z2842 63)⟩⟩,⟨⟨Z621,(R Z4478 u107 107),Z621,Z621⟩,⟨(R (R Z1602 u96 96) u127 127),(R Z5513 u96 96),(R (R Z1602 u96 96) u127 127),(R (R Z1602 u96 96) u127 127)⟩,⟨Z2310,(R (R Z6846 u28 28) u68 68),Z2310,Z2310⟩,⟨(R u126 Z3201 126),Z7570,(R u126 Z3201 126),(R u126 Z3201 126)⟩⟩,⟨⟨(R (R Z809 u76 76) u96 96),(R Z4928 u107 107),(R (R Z809 u76 76) u96 96),(R (R Z809 u76 76) u96 96)⟩,⟨Z1797,(R (R (R Z5635 u56 56) u96 96) u120 120),Z1797,Z1797⟩,⟨Z2481,Z6973,Z2481,Z2481⟩,⟨Z3591,Z7725,Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R u74 (R u65 Z69 65) 74),Z3859,(R u74 (R u65 Z69 65) 74),(R u74 (R u65 Z69 65) 74)⟩,⟨(R Z1123 u94 94),(R Z5209 u96 96),(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨Z1972,(R (R (R Z5814 u56 56) u107 107) u120 120),Z1972,Z1972⟩,⟨Z2663,Z7270,Z2663,Z2663⟩⟩,⟨⟨(R u7 Z344 7),Z4331,(R u7 Z344 7),(R u7 Z344 7)⟩,⟨Z1373,(R Z5422 u107 107),Z1373,Z1373⟩,⟨Z2163,(R Z6786 u68 68),Z2163,Z2163⟩,⟨(R u121 Z2956 121),Z7468,(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨Z667,(R (R Z4541 u56 56) u120 120),Z667,Z667⟩,⟨(R u65 Z1692 65),Z5543,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R Z2347 u125 125),(R Z6865 u68 68),(R Z2347 u125 125),(R Z2347 u125 125)⟩,⟨Z3337,(R Z7594 u28 28),Z3337,Z3337⟩⟩,⟨⟨Z864,Z4964,Z864,Z864⟩,⟨Z1828,(R Z5672 u107 107),Z1828,Z1828⟩,⟨Z2502,(R Z6997 u28 28),Z2502,Z2502⟩,⟨Z3642,(R Z7744 u28 28),Z3642,Z3642⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),Z3881,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u71 Z1158 71),(R Z5235 u96 96),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R u71 Z2010 71),(R Z6001 u68 68),(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨Z2700,Z7323,Z2700,Z2700⟩⟩,⟨⟨(R u65 Z427 65),Z4380,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R (R (R Z1445 u76 76) u84 84) u96 96),(R Z5441 u96 96),(R (R (R Z1445 u76 76) u84 84) u96 96),(R (R (R Z1445 u76 76) u84 84) u96 96)⟩,⟨Z2210,(R Z6804 u68 68),Z2210,Z2210⟩,⟨(R u63 (R u57 Z3031 57) 63),Z7497,(R u63 (R u57 Z3031 57) 63),(R u63 (R u57 Z3031 57) 63)⟩⟩,⟨⟨(R u7 Z713 7),(R Z4598 u107 107),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨Z1736,(R (R Z5584 u56 56) u120 120),Z1736,Z1736⟩,⟨(R u126 Z2386 126),Z6906,(R u126 Z2386 126),(R u126 Z2386 126)⟩,⟨Z3427,Z7627,Z3427,Z3427⟩⟩,⟨⟨(R Z964 u84 84),(R Z4983 u96 96),(R Z964 u84 84),(R Z964 u84 84)⟩,⟨Z1850,Z5712,Z1850,Z1850⟩,⟨(R u121 (R u117 Z2550 117) 121),Z7175,(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,⟨Z3691,(R Z7762 u28 28),Z3691,Z3691⟩⟩⟩,⟨⟨⟨Z293,Z4091,Z293,Z293⟩,⟨(R (R (R Z1230 u84 84) u96 96) u120 120),Z5263,(R (R (R Z1230 u84 84) u96 96) u120 120),(R (R (R Z1230 u84 84) u96 96) u120 120)⟩,⟨Z2057,(R Z6726 u68 68),Z2057,Z2057⟩,⟨(R (R u117 Z2766 117) u125 125),Z7408,(R (R u117 Z2766 117) u125 125),(R (R u117 Z2766 117) u125 125)⟩⟩,⟨⟨(R u12 Z503 12),(R (R Z4434 u96 96) u107 107),(R u12 Z503 12),(R u12 Z503 12)⟩,⟨(R u62 Z1509 62),(R Z5479 u107 107),(R u62 Z1509 62),(R u62 Z1509 62)⟩,⟨(R u12 Z2258 12),(R Z6830 u68 68),(R u12 Z2258 12),(R u12 Z2258 12)⟩,⟨Z3105,(R Z7526 u28 28),Z3105,Z3105⟩⟩,⟨⟨(R u71 Z749 71),(R (R Z4663 u56 56) u120 120),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1758,(R Z5609 u96 96),Z1758,Z1758⟩,⟨(R (R Z2448 u107 107) u127 127),Z6940,(R (R Z2448 u107 107) u127 127),(R (R Z2448 u107 107) u127 127)⟩,⟨Z3510,(R Z7693 u28 28),Z3510,Z3510⟩⟩,⟨⟨(R (R u20 Z994 20) u28 28),Z5004,(R (R u20 Z994 20) u28 28),(R (R u20 Z994 20) u28 28)⟩,⟨(R u117 Z1900 117),Z5738,(R u117 Z1900 117),(R u117 Z1900 117)⟩,⟨Z2605,Z7213,Z2605,Z2605⟩,⟨Z3735,Z7787,Z3735,Z3735⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z3756,Z7794,(R u1 Z15 1)⟩,⟨Z1051,Z5010,Z1051,Z1051⟩,⟨(R u117 Z1911 117),(R Z5753 u107 107),(R u117 Z1911 117),(R u117 Z1911 117)⟩,⟨(R Z2612 u122 122),Z7223,(R Z2612 u122 122),(R Z2612 u122 122)⟩⟩,⟨⟨Z298,Z4195,Z298,Z298⟩,⟨Z1235,Z5271,Z1235,Z1235⟩,⟨Z2071,(R Z6750 u68 68),Z2071,Z2071⟩,⟨Z2772,Z7420,Z2772,Z2772⟩⟩,⟨⟨(R (R Z544 u76 76) u107 107),(R Z4447 u96 96),(R (R Z544 u76 76) u107 107),(R (R Z544 u76 76) u107 107)⟩,⟨Z1553,Z5489,Z1553,Z1553⟩,⟨Z2279,(R Z6835 u68 68),Z2279,Z2279⟩,⟨Z3116,Z7541,Z3116,Z3116⟩⟩,⟨⟨(R u12 Z770 12),(R (R Z4699 u56 56) u120 120),(R u12 Z770 12),(R u12 Z770 12)⟩,⟨Z1763,(R (R Z5617 u96 96) u107 107),Z1763,Z1763⟩,⟨(R (R Z2453 u107 107) u127 127),Z6950,(R (R Z2453 u107 107) u127 127),(R (R Z2453 u107 107) u127 127)⟩,⟨Z3524,Z7699,Z3524,Z3524⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3787,Z7825,(R u65 Z33 65)⟩,⟨Z1100,Z5034,Z1100,Z1100⟩,⟨Z1955,(R (R Z5786 u56 56) u120 120),Z1955,Z1955⟩,⟨Z2647,(R Z7255 u28 28),Z2647,Z2647⟩⟩,⟨⟨(R u71 Z333 71),Z4228,(R u71 Z333 71),(R u71 Z333 71)⟩,⟨(R (R (R u90 Z1336 90) u94 94) u122 122),(R (R Z5295 u56 56) u120 120),(R (R (R u90 Z1336 90) u94 94) u122 122),(R (R (R u90 Z1336 90) u94 94) u122 122)⟩,⟨(R u121 Z2126 121),(R Z6771 u68 68),(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R (R Z2876 u120 120) u127 127),(R Z7451 u28 28),(R (R Z2876 u120 120) u127 127),(R (R Z2876 u120 120) u127 127)⟩⟩,⟨⟨Z635,(R (R Z4502 u56 56) u120 120),Z635,Z635⟩,⟨Z1614,(R Z5519 u96 96),Z1614,Z1614⟩,⟨(R Z2321 u61 61),(R Z6852 u68 68),(R Z2321 u61 61),(R Z2321 u61 61)⟩,⟨(R (R u63 (R Z3232 u61 61) 63) u64 64),Z7581,(R (R u63 (R Z3232 u61 61) 63) u64 64),(R (R u63 (R Z3232 u61 61) 63) u64 64)⟩⟩,⟨⟨(R u1 Z823 1),(R (R Z4934 u56 56) u120 120),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R Z1817 u107 107),(R (R (R Z5650 u56 56) u96 96) u120 120),(R Z1817 u107 107),(R Z1817 u107 107)⟩,⟨Z2488,Z6980,Z2488,Z2488⟩,⟨Z3613,(R Z7733 u28 28),Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3864,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z1129,Z5216,Z1129,Z1129⟩,⟨Z1977,(R (R Z5825 u56 56) u120 120),Z1977,Z1977⟩,⟨Z2669,Z7284,Z2669,Z2669⟩⟩,⟨⟨(R u71 Z369 71),Z4342,(R u71 Z369 71),(R u71 Z369 71)⟩,⟨Z1378,(R (R Z5428 u56 56) u120 120),Z1378,Z1378⟩,⟨Z2173,(R Z6791 u68 68),Z2173,Z2173⟩,⟨(R (R (R u121 Z2964 121) u122 122) u125 125),Z7477,(R (R (R u121 Z2964 121) u122 122) u125 125),(R (R (R u121 Z2964 121) u122 122) u125 125)⟩⟩,⟨⟨(R u74 Z679 74),Z4559,(R u74 Z679 74),(R u74 Z679 74)⟩,⟨(R u65 Z1701 65),Z5549,(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R u62 Z2358 62),(R Z6874 u68 68),(R u62 Z2358 62),(R u62 Z2358 62)⟩,⟨Z3375,Z7602,Z3375,Z3375⟩⟩,⟨⟨(R u90 Z907 90),(R Z4970 u107 107),(R u90 Z907 90),(R u90 Z907 90)⟩,⟨Z1833,(R (R Z5684 u56 56) u120 120),Z1833,Z1833⟩,⟨Z2507,Z7010,Z2507,Z2507⟩,⟨Z3658,(R Z7750 u28 28),Z3658,Z3658⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z233 65) 71),Z3927,(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R u71 Z1169 71),(R Z5240 u96 96),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R u71 Z2019 71),Z6497,(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R Z2716 u84 84),Z7344,(R Z2716 u84 84),(R Z2716 u84 84)⟩⟩,⟨⟨(R u74 Z473 74),Z4392,(R u74 Z473 74),(R u74 Z473 74)⟩,⟨(R Z1470 u61 61),Z5457,(R Z1470 u61 61),(R Z1470 u61 61)⟩,⟨Z2245,(R Z6810 u68 68),Z2245,Z2245⟩,⟨(R u121 Z3048 121),Z7510,(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨(R u7 Z722 7),Z4623,(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1744,(R (R (R Z5595 u56 56) u96 96) u120 120),Z1744,Z1744⟩,⟨(R u126 Z2394 126),Z6917,(R u126 Z2394 126),(R u126 Z2394 126)⟩,⟨Z3446,Z7639,Z3446,Z3446⟩⟩,⟨⟨(R u20 Z971 20),(R Z4989 u96 96),(R u20 Z971 20),(R u20 Z971 20)⟩,⟨Z1861,(R Z5720 u107 107),Z1861,Z1861⟩,⟨Z2581,Z7189,Z2581,Z2581⟩,⟨Z3708,(R Z7767 u28 28),Z3708,Z3708⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3760,Z7799,(R u65 Z20 65)⟩,⟨(R u117 Z1058 117),Z5016,(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨Z1925,(R (R (R Z5758 u56 56) u107 107) u120 120),Z1925,Z1925⟩,⟨Z2623,Z7232,Z2623,Z2623⟩⟩,⟨⟨(R u71 Z320 71),Z4206,(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R u121 (R u90 Z1268 90) 121),(R Z5277 u107 107),(R u121 (R u90 Z1268 90) 121),(R u121 (R u90 Z1268 90) 121)⟩,⟨(R Z2079 u120 120),(R Z6755 u68 68),(R Z2079 u120 120),(R Z2079 u120 120)⟩,⟨(R u126 (R u117 Z2803 117) 126),(R Z7434 u28 28),(R u126 (R u117 Z2803 117) 126),(R u126 (R u117 Z2803 117) 126)⟩⟩,⟨⟨(R u12 Z555 12),(R (R (R Z4458 u56 56) u96 96) u120 120),(R u12 Z555 12),(R u12 Z555 12)⟩,⟨(R u63 Z1562 63),Z5497,(R u63 Z1562 63),(R u63 Z1562 63)⟩,⟨(R Z2289 u107 107),(R (R Z6839 u28 28) u68 68),(R Z2289 u107 107),(R Z2289 u107 107)⟩,⟨(R Z3120 u122 122),Z7559,(R Z3120 u122 122),(R Z3120 u122 122)⟩⟩,⟨⟨(R u12 Z777 12),(R (R Z4724 u56 56) u120 120),(R u12 Z777 12),(R u12 Z777 12)⟩,⟨Z1782,(R (R Z5623 u96 96) u107 107),Z1782,Z1782⟩,⟨Z2461,Z6960,Z2461,Z2461⟩,⟨Z3534,Z7705,Z3534,Z3534⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3824,Z7830,(R u1 Z39 1)⟩,⟨Z1105,Z5040,Z1105,Z1105⟩,⟨Z1961,(R Z5796 u107 107),Z1961,Z1961⟩,⟨Z2656,Z7259,Z2656,Z2656⟩⟩,⟨⟨(R u7 Z337 7),(R (R Z4243 u56 56) u120 120),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R Z1363 u28 28),Z5301,(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨Z2141,(R Z6775 u68 68),Z2141,Z2141⟩,⟨(R u57 Z2940 57),Z7458,(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨Z647,Z4514,Z647,Z647⟩,⟨(R (R Z1632 u28 28) u64 64),(R Z5533 u107 107),(R (R Z1632 u28 28) u64 64),(R (R Z1632 u28 28) u64 64)⟩,⟨Z2334,(R Z6856 u68 68),Z2334,Z2334⟩,⟨(R u126 Z3302 126),Z7587,(R u126 Z3302 126),(R u126 Z3302 126)⟩⟩,⟨⟨(R u65 Z847 65),Z4955,(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1821,(R (R Z5660 u56 56) u120 120),Z1821,Z1821⟩,⟨Z2493,Z6988,Z2493,Z2493⟩,⟨Z3617,(R Z7737 u28 28),Z3617,Z3617⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3874,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R u7 Z1139 7),Z5224,(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u7 Z1987 7),(R (R Z5840 u56 56) u120 120),(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R u20 Z2676 20),Z7293,(R u20 Z2676 20),(R u20 Z2676 20)⟩⟩,⟨⟨(R u1 Z401 1),(R (R Z4357 u56 56) u120 120),(R u1 Z401 1),(R u1 Z401 1)⟩,⟨Z1388,(R Z5433 u96 96),Z1388,Z1388⟩,⟨(R Z2183 u122 122),(R (R Z6796 u28 28) u68 68),(R Z2183 u122 122),(R Z2183 u122 122)⟩,⟨Z3018,Z7484,Z3018,Z3018⟩⟩,⟨⟨(R u74 Z689 74),Z4568,(R u74 Z689 74),(R u74 Z689 74)⟩,⟨Z1712,Z5559,Z1712,Z1712⟩,⟨(R u62 Z2365 62),(R Z6878 u68 68),(R u62 Z2365 62),(R u62 Z2365 62)⟩,⟨Z3384,Z7607,Z3384,Z3384⟩⟩,⟨⟨(R Z913 u84 84),Z4974,(R Z913 u84 84),(R Z913 u84 84)⟩,⟨Z1837,(R (R Z5695 u56 56) u120 120),Z1837,Z1837⟩,⟨(R u121 Z2535 121),Z7021,(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3670,(R Z7754 u28 28),Z3670,Z3670⟩⟩⟩,⟨⟨⟨Z269,Z4067,Z269,Z269⟩,⟨(R u71 Z1175 71),(R (R Z5255 u56 56) u120 120),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨Z2024,(R Z6718 u68 68),Z2024,Z2024⟩,⟨(R u117 Z2748 117),(R Z7360 u28 28),(R u117 Z2748 117),(R u117 Z2748 117)⟩⟩,⟨⟨(R u90 (R u74 Z485 74) 90),(R (R Z4411 u56 56) u120 120),(R u90 (R u74 Z485 74) 90),(R u90 (R u74 Z485 74) 90)⟩,⟨Z1487,Z5467,Z1487,Z1487⟩,⟨(R u12 Z2251 12),(R Z6815 u68 68),(R u12 Z2251 12),(R u12 Z2251 12)⟩,⟨(R Z3092 u64 64),Z7516,(R Z3092 u64 64),(R Z3092 u64 64)⟩⟩,⟨⟨(R u71 Z736 71),Z4630,(R u71 Z736 71),(R u71 Z736 71)⟩,⟨Z1751,(R Z5600 u96 96),Z1751,Z1751⟩,⟨(R u63 Z2404 63),Z6923,(R u63 Z2404 63),(R u63 Z2404 63)⟩,⟨Z3454,Z7658,Z3454,Z3454⟩⟩,⟨⟨(R u20 Z977 20),Z4995,(R u20 Z977 20),(R u20 Z977 20)⟩,⟨(R Z1868 u68 68),Z5726,(R Z1868 u68 68),(R Z1868 u68 68)⟩,⟨Z2586,Z7198,Z2586,Z2586⟩,⟨Z3715,Z7773,Z3715,Z3715⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3775,Z7809,(R u65 Z24 65)⟩,⟨Z1070,(R Z5023 u107 107),Z1070,Z1070⟩,⟨Z1937,Z5763,Z1937,Z1937⟩,⟨Z2637,Z7244,Z2637,Z2637⟩⟩,⟨⟨(R u71 Z325 71),Z4214,(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R u121 Z1276 121),(R (R (R Z5282 u56 56) u107 107) u120 120),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2083,(R Z6760 u68 68),Z2083,Z2083⟩,⟨(R u126 Z2816 126),Z7440,(R u126 Z2816 126),(R u126 Z2816 126)⟩⟩,⟨⟨Z599,Z4471,Z599,Z599⟩,⟨Z1591,(R Z5510 u96 96),Z1591,Z1591⟩,⟨(R (R Z2293 u76 76) u107 107),(R (R Z6843 u28 28) u68 68),(R (R Z2293 u76 76) u107 107),(R (R Z2293 u76 76) u107 107)⟩,⟨(R u62 Z3192 62),Z7566,(R u62 Z3192 62),(R u62 Z3192 62)⟩⟩,⟨⟨(R (R Z805 u76 76) u96 96),Z4925,(R (R Z805 u76 76) u96 96),(R (R Z805 u76 76) u96 96)⟩,⟨Z1791,(R Z5630 u96 96),Z1791,Z1791⟩,⟨(R Z2477 u64 64),Z6969,(R Z2477 u64 64),(R Z2477 u64 64)⟩,⟨Z3577,Z7714,Z3577,Z3577⟩⟩⟩,⟨⟨⟨(R u74 (R u65 Z66 65) 74),Z3835,Z7844,(R u74 (R u65 Z66 65) 74)⟩,⟨Z1114,(R (R Z5048 u56 56) u120 120),Z1114,Z1114⟩,⟨Z1966,(R Z5805 u107 107),Z1966,Z1966⟩,⟨Z2660,Z7265,Z2660,Z2660⟩⟩,⟨⟨(R u7 Z341 7),(R Z4319 u96 96),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨Z1369,Z5419,Z1369,Z1369⟩,⟨(R Z2160 u10 10),(R (R Z6783 u28 28) u68 68),(R Z2160 u10 10),(R Z2160 u10 10)⟩,⟨(R u57 Z2947 57),Z7464,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨Z652,Z4524,Z652,Z652⟩,⟨(R u1 Z1672 1),(R (R Z5539 u56 56) u120 120),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R Z2344 u125 125),(R Z6861 u68 68),(R Z2344 u125 125),(R Z2344 u125 125)⟩,⟨Z3327,(R Z7591 u28 28),Z3327,Z3327⟩⟩,⟨⟨(R u65 Z854 65),Z4960,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1825,Z5666,Z1825,Z1825⟩,⟨Z2499,(R Z6994 u28 28),Z2499,Z2499⟩,⟨Z3632,(R Z7741 u28 28),Z3632,Z3632⟩⟩⟩,⟨⟨⟨Z194,Z3878,Z194,Z194⟩,⟨(R u7 Z1146 7),Z5229,(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u7 Z1996 7),(R (R Z5854 u56 56) u120 120),(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u20 Z2686 20),Z7309,(R u20 Z2686 20),(R u20 Z2686 20)⟩⟩,⟨⟨(R u74 (R u65 Z421 65) 74),(R Z4371 u96 96),(R u74 (R u65 Z421 65) 74),(R u74 (R u65 Z421 65) 74)⟩,⟨Z1392,(R Z5437 u96 96),Z1392,Z1392⟩,⟨Z2200,(R Z6801 u68 68),Z2200,Z2200⟩,⟨(R u57 Z3022 57),Z7492,(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨Z705,(R Z4591 u107 107),Z705,Z705⟩,⟨Z1729,(R (R Z5574 u56 56) u120 120),Z1729,Z1729⟩,⟨(R u126 Z2380 126),Z6903,(R u126 Z2380 126),(R u126 Z2380 126)⟩,⟨Z3390,Z7615,Z3390,Z3390⟩⟩,⟨⟨Z954,(R Z4980 u96 96),Z954,Z954⟩,⟨Z1846,Z5709,Z1846,Z1846⟩,⟨(R u121 (R u117 Z2544 117) 121),Z7026,(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,⟨Z3679,(R Z7759 u28 28),Z3679,Z3679⟩⟩⟩,⟨⟨⟨Z290,Z4084,Z290,Z290⟩,⟨(R u20 Z1193 20),Z5260,(R u20 Z1193 20),(R u20 Z1193 20)⟩,⟨(R Z2053 u56 56),(R Z6723 u68 68),(R Z2053 u56 56),(R Z2053 u56 56)⟩,⟨(R u117 Z2758 117),Z7402,(R u117 Z2758 117),(R u117 Z2758 117)⟩⟩,⟨⟨(R u12 Z497 12),(R Z4427 u96 96),(R u12 Z497 12),(R u12 Z497 12)⟩,⟨(R (R Z1498 u94 94) u125 125),(R Z5474 u107 107),(R (R Z1498 u94 94) u125 125),(R (R Z1498 u94 94) u125 125)⟩,⟨(R u12 Z2255 12),(R Z6822 u68 68),(R u12 Z2255 12),(R u12 Z2255 12)⟩,⟨Z3102,Z7521,Z3102,Z3102⟩⟩,⟨⟨(R u71 Z745 71),Z4652,(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1755,(R (R (R Z5605 u56 56) u96 96) u120 120),Z1755,Z1755⟩,⟨Z2423,Z6934,Z2423,Z2423⟩,⟨Z3472,(R Z7690 u28 28),Z3472,Z3472⟩⟩,⟨⟨(R u20 Z986 20),Z5000,(R u20 Z986 20),(R u20 Z986 20)⟩,⟨Z1893,Z5732,Z1893,Z1893⟩,⟨Z2598,Z7203,Z2598,Z2598⟩,⟨Z3722,Z7779,Z3722,Z3722⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3782,Z7815,(R u65 Z29 65)⟩,⟨Z1082,Z5029,Z1082,Z1082⟩,⟨Z1951,(R (R Z5771 u56 56) u120 120),Z1951,Z1951⟩,⟨Z2643,(R Z7249 u28 28),Z2643,Z2643⟩⟩,⟨⟨(R u71 Z329 71),(R Z4219 u107 107),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R u90 Z1316 90),Z5287,(R u90 Z1316 90),(R u90 Z1316 90)⟩,⟨(R u57 Z2097 57),(R Z6765 u68 68),(R u57 Z2097 57),(R u57 Z2097 57)⟩,⟨(R u63 Z2843 63),(R Z7445 u28 28),(R u63 Z2843 63),(R u63 Z2843 63)⟩⟩,⟨⟨Z628,Z4486,Z628,Z628⟩,⟨(R (R Z1603 u96 96) u127 127),(R Z5514 u96 96),(R (R Z1603 u96 96) u127 127),(R (R Z1603 u96 96) u127 127)⟩,⟨(R Z2316 u61 61),(R (R Z6847 u28 28) u68 68),(R Z2316 u61 61),(R Z2316 u61 61)⟩,⟨(R u126 Z3202 126),Z7572,(R u126 Z3202 126),(R u126 Z3202 126)⟩⟩,⟨⟨(R (R Z810 u76 76) u96 96),Z4929,(R (R Z810 u76 76) u96 96),(R (R Z810 u76 76) u96 96)⟩,⟨(R Z1813 u107 107),(R Z5636 u96 96),(R Z1813 u107 107),(R Z1813 u107 107)⟩,⟨Z2482,Z6975,Z2482,Z2482⟩,⟨Z3593,Z7727,Z3593,Z3593⟩⟩⟩,⟨⟨⟨(R u74 (R u65 Z70 65) 74),Z3860,(R u74 (R u65 Z70 65) 74),(R u74 (R u65 Z70 65) 74)⟩,⟨(R Z1124 u94 94),Z5210,(R Z1124 u94 94),(R Z1124 u94 94)⟩,⟨Z1973,Z5817,Z1973,Z1973⟩,⟨Z2664,Z7274,Z2664,Z2664⟩⟩,⟨⟨(R u71 Z362 71),(R Z4334 u107 107),(R u71 Z362 71),(R u71 Z362 71)⟩,⟨Z1374,Z5423,Z1374,Z1374⟩,⟨Z2164,(R Z6787 u68 68),Z2164,Z2164⟩,⟨(R u121 Z2957 121),Z7469,(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R Z673 u10 10),(R (R Z4542 u56 56) u120 120),(R Z673 u10 10),(R Z673 u10 10)⟩,⟨(R u65 Z1694 65),Z5544,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2348,(R Z6866 u68 68),Z2348,Z2348⟩,⟨Z3339,(R Z7595 u28 28),Z3339,Z3339⟩⟩,⟨⟨(R u20 Z877 20),(R Z4966 u96 96),(R u20 Z877 20),(R u20 Z877 20)⟩,⟨Z1829,(R Z5673 u107 107),Z1829,Z1829⟩,⟨Z2503,(R Z6999 u28 28),Z2503,Z2503⟩,⟨Z3644,(R Z7746 u28 28),Z3644,Z3644⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),Z3882,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u71 Z1161 71),(R Z5236 u96 96),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R u71 Z2012 71),Z6057,(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨Z2706,Z7325,Z2706,Z2706⟩⟩,⟨⟨(R u65 Z428 65),Z4383,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1447,(R Z5445 u107 107),Z1447,Z1447⟩,⟨Z2212,(R Z6805 u68 68),Z2212,Z2212⟩,⟨(R u57 Z3032 57),Z7498,(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨(R u7 Z714 7),(R Z4602 u107 107),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨Z1739,(R Z5588 u96 96),Z1739,Z1739⟩,⟨(R u126 Z2388 126),Z6908,(R u126 Z2388 126),(R u126 Z2388 126)⟩,⟨Z3430,Z7628,Z3430,Z3430⟩⟩,⟨⟨(R Z966 u84 84),(R Z4984 u96 96),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨Z1852,(R (R Z5714 u56 56) u120 120),Z1852,Z1852⟩,⟨(R u121 (R u117 Z2551 117) 121),Z7179,(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,⟨Z3692,(R Z7763 u28 28),Z3692,Z3692⟩⟩⟩,⟨⟨⟨Z294,Z4092,Z294,Z294⟩,⟨(R (R Z1231 u84 84) u120 120),(R (R Z5265 u56 56) u120 120),(R (R Z1231 u84 84) u120 120),(R (R Z1231 u84 84) u120 120)⟩,⟨Z2058,(R Z6727 u68 68),Z2058,Z2058⟩,⟨(R (R u117 Z2767 117) u125 125),Z7409,(R (R u117 Z2767 117) u125 125),(R (R u117 Z2767 117) u125 125)⟩⟩,⟨⟨Z519,(R (R Z4435 u96 96) u107 107),Z519,Z519⟩,⟨(R u62 Z1510 62),Z5482,(R u62 Z1510 62),(R u62 Z1510 62)⟩,⟨(R u12 Z2260 12),(R Z6831 u68 68),(R u12 Z2260 12),(R u12 Z2260 12)⟩,⟨Z3106,(R Z7530 u28 28),Z3106,Z3106⟩⟩,⟨⟨(R u71 Z751 71),(R (R Z4681 u56 56) u120 120),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1759,(R Z5610 u96 96),Z1759,Z1759⟩,⟨(R Z2449 u107 107),Z6942,(R Z2449 u107 107),(R Z2449 u107 107)⟩,⟨Z3512,(R Z7694 u28 28),Z3512,Z3512⟩⟩,⟨⟨(R (R u20 Z995 20) u28 28),Z5005,(R (R u20 Z995 20) u28 28),(R (R u20 Z995 20) u28 28)⟩,⟨Z1902,(R (R Z5740 u56 56) u120 120),Z1902,Z1902⟩,⟨(R Z2607 u122 122),Z7216,(R Z2607 u122 122),(R Z2607 u122 122)⟩,⟨Z3737,Z7788,Z3737,Z3737⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p34265 ok34265)
