import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H4_R1_H1_R1_H1_R1_H2_R1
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
private def s34440 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3539325) (lf 7453340366678639755276) (lf 57349)) (node (lf 26940786663433) (lf 136352327729216) (lf 26940786663433) (lf 26940786663433)) (node (lf 1062970472097464516) (lf 8486529189186280128556) (lf 1062970472097464516) (lf 1062970472097464516)) (node (lf 1958125) (lf 1130514566540247052) (lf 1958125) (lf 1958125))) (node (node (lf 221195) (lf 85771235967004) (lf 101165404815386) (lf 221195)) (node (lf 11215841098488869093392) (lf 7822194192156302082076) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 121510330671253) (lf 1008911876090232890) (lf 121510330671253) (lf 121510330671253)) (node (lf 2056413) (lf 1130507971483648042) (lf 2056413) (lf 2056413))) (node (node (lf 1204243) (lf 1008911878707740736) (lf 909828290939273254) (lf 1204243)) (node (lf 4094124061) (lf 1116978477548650524) (lf 4094124061) (lf 4094124061)) (node (lf 12765570287405265141786) (lf 1116998268757950528) (lf 12765570287405265141786) (lf 12765570287405265141786)) (node (lf 3490077) (lf 666607514057605128) (lf 3490077) (lf 3490077))) (node (node (lf 14832345229) (lf 123155772080156) (lf 1071978769453793374) (lf 14832345229)) (node (lf 125908377247941) (lf 125351037190184) (lf 125908377247941) (lf 125908377247941)) (node (lf 13134604257418382426148) (lf 8486511196778003169364) (lf 13134604257418382426148) (lf 13134604257418382426148)) (node (lf 3342675) (lf 855758701360300040) (lf 3342675) (lf 3342675)))) (node (node (node (lf 1138823) (lf 11543830572) (lf 747678906701889556) (lf 1138823)) (node (lf 95668988559498) (lf 13691076684) (lf 95668988559498) (lf 95668988559498)) (node (lf 7449862223) (lf 7379562420672666271798) (lf 7449862223) (lf 7449862223)) (node (lf 2023651) (lf 137998775910422) (lf 2023651) (lf 2023651))) (node (node (lf 95118293049477) (lf 123154631229480) (lf 8191210137324945391642) (lf 95118293049477)) (node (lf 12282388643) (lf 9150404801462079504412) (lf 12282388643) (lf 12282388643)) (node (lf 122610110881943) (lf 112157300195386) (lf 122610110881943) (lf 122610110881943)) (node (lf 2105537) (lf 16845832262) (lf 2105537) (lf 2105537))) (node (node (lf 1243008891726479364) (lf 112156226453515) (lf 7010555475006696325162) (lf 1243008891726479364)) (node (lf 105565935485086) (lf 1026915279751708712) (lf 105565935485086) (lf 105565935485086)) (node (lf 14832803997) (lf 8265096218100487585864) (lf 14832803997) (lf 14832803997)) (node (lf 3375405) (lf 7231799291609604079624) (lf 3375405) (lf 3375405))) (node (node (lf 14966579355) (lf 15435874344) (lf 972885277557784644) (lf 14966579355)) (node (lf 98531217821735768159698950) (lf 954857684640153644) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 16040911075) (lf 1117015860944044122) (lf 16040911075) (lf 16040911075)) (node (lf 3318163) (lf 8191264170624869285896) (lf 3318163) (lf 3318163)))) (node (node (node (lf 1409392645) (lf 14362402902) (lf 1071938082557263892) (lf 1409392645)) (node (lf 96768634470540) (lf 15301640282) (lf 96768634470540) (lf 96768634470540)) (node (lf 12396644407632368042000) (lf 7822338321638029361206) (lf 12396644407632368042000) (lf 12396644407632368042000)) (node (lf 8121147479) (lf 138001058578458) (lf 8121147479) (lf 8121147479))) (node (node (lf 385055) (lf 954857688331354156) (lf 101166881308708) (lf 385055)) (node (lf 11437512780695877238806) (lf 8412580074508629049372) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 53332287332425) (lf 1026943867054456890) (lf 53332287332425) (lf 53332287332425)) (node (lf 3178761) (lf 1130534361105285182) (lf 3178761) (lf 3178761))) (node (node (lf 963857191810515078) (lf 1026938369496236039) (lf 101166881570864) (lf 963857191810515078)) (node (lf 1153027620231119024) (lf 109955995090984) (lf 1153027620231119024) (lf 1153027620231119024)) (node (lf 123160269340830) (lf 9150611991234194735176) (lf 123160269340830) (lf 123160269340830)) (node (lf 3506491) (lf 972852292208590856) (lf 3506491) (lf 3506491))) (node (node (lf 123158188490896) (lf 12214288438) (lf 1071978764487606352) (lf 123158188490896)) (node (lf 118760746287240) (lf 9150449846254446313516) (lf 118760746287240) (lf 118760746287240)) (node (lf 61030211084363) (lf 16845283398) (lf 61030211084363) (lf 61030211084363)) (node (lf 3539303) (lf 828747003226963980) (lf 3539303) (lf 3539303)))) (node (node (node (lf 581639) (lf 85771235426332) (lf 101165136658454) (lf 581639)) (node (lf 11879702699) (lf 85765799608348) (lf 11879702699) (lf 11879702699)) (node (lf 51132995625029) (lf 1026920777310224438) (lf 51132995625029) (lf 51132995625029)) (node (lf 206716307161204) (lf 138002265882660) (lf 206716307161204) (lf 206716307161204))) (node (node (lf 1695903) (lf 112155286781963) (lf 972885277557686308) (lf 1695903)) (node (lf 9076653868811560468630) (lf 7896161312436369653788) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 9150593986187843240136) (lf 8412634137495366893632) (lf 9150593986187843240136) (lf 9150593986187843240136)) (node (lf 3326223) (lf 138004682096720) (lf 3326223) (lf 3326223))) (node (node (lf 86871888846986) (lf 1117015862219309152) (lf 909831590682116158) (lf 86871888846986)) (node (lf 46734412161093) (lf 1008916274136809512) (lf 46734412161093) (lf 46734412161093)) (node (lf 15101305049) (lf 1008918473831350348) (lf 15101305049) (lf 15101305049)) (node (lf 3211591) (lf 7231916385199915925512) (lf 3211591) (lf 3211591))) (node (node (lf 55528357437477) (lf 14362001466) (lf 55528357437477) (lf 55528357437477)) (node (lf 44535388921925) (lf 954857685043019820) (lf 44535388921925) (lf 44535388921925)) (node (lf 7315693613) (lf 1130511267736879112) (lf 7315693613) (lf 7315693613)) (node (lf 3252619) (lf 765688907164893196) (lf 3252619) (lf 3252619))))) (node (node (node (node (lf 548869) (lf 3441023) (lf 7969876222341210996748) (lf 548869)) (node (lf 58826892337187) (lf 13422510152) (lf 58826892337187) (lf 58826892337187)) (node (lf 8707854107422429315212) (lf 1116987273641803820) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 2105521) (lf 1130534357749841932) (lf 2105521) (lf 2105521))) (node (node (lf 1269899) (lf 94560953106443) (lf 828755800259641370) (lf 1269899)) (node (lf 11879702701) (lf 8412490002516081475612) (lf 11879702701) (lf 11879702701)) (node (lf 990909030104334484) (lf 1116998268757737530) (lf 990909030104334484) (lf 990909030104334484)) (node (lf 140754267504860) (lf 138000118448170) (lf 140754267504860) (lf 140754267504860))) (node (node (lf 3422773267) (lf 918844280247222283) (lf 1071957877524906022) (lf 3422773267)) (node (lf 1564735) (lf 9150593952646429409308) (lf 1564735) (lf 1564735)) (node (lf 6241869901) (lf 1026926275271098432) (lf 6241869901) (lf 6241869901)) (node (lf 3227941) (lf 7010429355525432049672) (lf 3227941) (lf 3227941))) (node (node (lf 2080595991) (lf 136349911810076) (lf 8191237178713918963774) (lf 2080595991)) (node (lf 8412670172896167502018) (lf 1035953265466703912) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 15906676963) (lf 9150621005030519259220) (lf 15906676963) (lf 15906676963)) (node (lf 3473749) (lf 7453367386077380771848) (lf 3473749) (lf 3473749)))) (node (node (node (lf 1204363) (lf 12214951990) (lf 792714903646765076) (lf 1204363)) (node (lf 26941055131661) (lf 123159530176596) (lf 26941055131661) (lf 26941055131661)) (node (lf 130856783569098) (lf 864791190053584950) (lf 130856783569098) (lf 130856783569098)) (node (lf 2056403) (lf 138001058545686) (lf 2056403) (lf 2056403))) (node (node (lf 7526974222789667537028) (lf 136348502523944) (lf 8191237158922709663770) (lf 7526974222789667537028)) (node (lf 12349489300) (lf 954848888547131420) (lf 12349489300) (lf 12349489300)) (node (lf 999917878962176150) (lf 1008922871206674490) (lf 999917878962176150) (lf 999917878962176150)) (node (lf 3195139) (lf 138003206307928) (lf 3195139) (lf 3195139))) (node (node (lf 14295408787) (lf 112157300195339) (lf 101166478917674) (lf 14295408787)) (node (lf 35738356260913) (lf 100059450884136) (lf 35738356260913) (lf 35738356260913)) (node (lf 53332690034775) (lf 963880277460566088) (lf 53332690034775) (lf 53332690034775)) (node (lf 3178801) (lf 8191029983444245594120) (lf 3178801) (lf 3178801))) (node (node (lf 12953313437) (lf 11543199788) (lf 118753162035270) (lf 12953313437)) (node (lf 40136939708425) (lf 1035922479140782124) (lf 40136939708425) (lf 40136939708425)) (node (lf 16577781927) (lf 126450951569498) (lf 16577781927) (lf 16577781927)) (node (lf 3440993) (lf 8191327221019652587528) (lf 3440993) (lf 3440993)))) (node (node (node (lf 4630683653) (lf 15033491552) (lf 8191048005539336503318) (lf 4630683653)) (node (lf 129754184654988) (lf 125359358771296) (lf 129754184654988) (lf 129754184654988)) (node (lf 5704933395) (lf 918834386655871030) (lf 5704933395) (lf 5704933395)) (node (lf 974903) (lf 1130514567479771162) (lf 974903) (lf 974903))) (node (node (lf 1187979) (lf 100059450884107) (lf 909823886718533668) (lf 1187979)) (node (lf 105015777091751) (lf 7822320292945868685340) (lf 105015777091751) (lf 105015777091751)) (node (lf 12691792317210438565960) (lf 1035953265466703930) (lf 12691792317210438565960) (lf 12691792317210438565960)) (node (lf 3293449) (lf 1130525565414785092) (lf 3293449) (lf 3293449))) (node (node (lf 1269787) (lf 123151745499147) (lf 855780691592855600) (lf 1269787)) (node (lf 5570601027) (lf 123151745237032) (lf 5570601027) (lf 5570601027)) (node (lf 1843297) (lf 8412670172889455689804) (lf 1843297) (lf 1843297)) (node (lf 3350935) (lf 7231871349203642138632) (lf 3350935) (lf 3350935))) (node (node (lf 2886000675) (lf 116560447045686) (lf 2886000675) (lf 2886000675)) (node (lf 58829979639883) (lf 8486403088396713525292) (lf 58829979639883) (lf 58829979639883)) (node (lf 61030076604459) (lf 138004682154094) (lf 61030076604459) (lf 61030076604459)) (node (lf 3457387) (lf 7453178237092054122508) (lf 3457387) (lf 3457387)))) (node (node (node (lf 1122313) (lf 864776894657298443) (lf 7969849206241004863510) (lf 1122313)) (node (lf 11745452199) (lf 954848888546983964) (lf 11745452199) (lf 11745452199)) (node (lf 102762974726248130400632900) (lf 8412724203990356328502) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 16712130745) (lf 1130496976098770982) (lf 16712130745) (lf 16712130745))) (node (node (lf 1140957193) (lf 9328869434) (lf 999917870841004068) (lf 1140957193)) (node (lf 136352328261814) (lf 8486457122796149047324) (lf 136352328261814) (lf 136352328261814)) (node (lf 1117015867454570696) (lf 954868680159297600) (lf 1117015867454570696) (lf 1117015867454570696)) (node (lf 3162391) (lf 5534653800828964536328) (lf 3162391) (lf 3162391))) (node (node (lf 15944730714125) (lf 126453166194790) (lf 107764488126532) (lf 15944730714125)) (node (lf 55530505150469) (lf 1008918473160097832) (lf 55530505150469) (lf 55530505150469)) (node (lf 7181475939) (lf 9150611993433217990732) (lf 7181475939) (lf 7181475939)) (node (lf 3342663) (lf 7969786148149640167432) (lf 3342663) (lf 3342663))) (node (node (lf 56628540153895) (lf 15435874362) (lf 56628540153895) (lf 56628540153895)) (node (lf 42336231399437) (lf 954857686116761644) (lf 42336231399437) (lf 42336231399437)) (node (lf 1941677) (lf 1130522262853320712) (lf 1941677) (lf 1941677)) (node (lf 3449251) (lf 8781415867995595816972) (lf 3449251) (lf 3449251))))) (node (node (node (node (lf 548883) (lf 1105931) (lf 909804095912099852) (lf 548883)) (node (lf 90067113590792198824411146) (lf 13422641224) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 5436465223) (lf 954863182198292534) (lf 5436465223) (lf 5436465223)) (node (lf 974947) (lf 1130500273425743892) (lf 974947) (lf 974947))) (node (node (lf 24740957921293) (lf 9328607272) (lf 8191120065332397817882) (lf 24740957921293)) (node (lf 12953460881) (lf 819740897981153308) (lf 12953460881) (lf 12953460881)) (node (lf 52232775720983) (lf 1026930672914726970) (lf 52232775720983) (lf 52232775720983)) (node (lf 210014640652382) (lf 138001058758704) (lf 210014640652382) (lf 210014640652382))) (node (node (lf 12013707411) (lf 1008916276754251848) (lf 882796791798988838) (lf 12013707411)) (node (lf 4362592287) (lf 94561892663336) (lf 4362592287) (lf 4362592287)) (node (lf 6510321693) (lf 7896125307828606435400) (lf 6510321693) (lf 6510321693)) (node (lf 3260711) (lf 666607517010395144) (lf 3260711) (lf 3260711))) (node (node (lf 6375596055) (lf 12885426216) (lf 972881979022901310) (lf 6375596055)) (node (lf 8412670172895966150788) (lf 7379517379178834346028) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 1892455) (lf 117654858448982) (lf 1892455) (lf 1892455)) (node (lf 3227993) (lf 8781532959386884407304) (lf 3227993) (lf 3227993)))) (node (node (node (lf 1597587) (lf 12886007872) (lf 882786896194338836) (lf 1597587)) (node (lf 59926403964941) (lf 136353669906516) (lf 59926403964941) (lf 59926403964941)) (node (lf 44535388905489) (lf 864791191127326774) (lf 44535388905489) (lf 44535388905489)) (node (lf 1728691) (lf 137998776270870) (lf 1728691) (lf 1728691))) (node (node (lf 139275) (lf 94561892663307) (lf 101166210138148) (lf 139275)) (node (lf 34638307680295) (lf 1035913683047759900) (lf 34638307680295) (lf 34638307680295)) (node (lf 1108007568553951382) (lf 1117009263874179130) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 3293443) (lf 138001460543550) (lf 3293443) (lf 3293443))) (node (node (lf 14295408773) (lf 116554273030155) (lf 7969849217236121141290) (lf 14295408773)) (node (lf 175926223011888) (lf 954863182198259752) (lf 175926223011888) (lf 175926223011888)) (node (lf 6510338079) (lf 1008916274136957000) (lf 6510338079) (lf 6510338079)) (node (lf 3326257) (lf 747672307484622856) (lf 3326257) (lf 3326257))) (node (node (lf 15100780689) (lf 116559775957036) (lf 1071975465952673862) (lf 15100780689)) (node (lf 48933703852101) (lf 7527136367765052981292) (lf 48933703852101) (lf 48933703852101)) (node (lf 2040039) (lf 9150621011627589025888) (lf 2040039) (lf 2040039)) (node (lf 3391845) (lf 666609716033650700) (lf 3391845) (lf 3391845)))) (node (node (node (lf 13221568645) (lf 15436144742) (lf 828753600967917590) (lf 13221568645)) (node (lf 4228259887) (lf 126459138850916) (lf 4228259887) (lf 4228259887)) (node (lf 14430150867) (lf 8486457137089800208438) (lf 14430150867) (lf 14430150867)) (node (lf 16712130775) (lf 1130534358689366042) (lf 16712130775) (lf 16712130775))) (node (node (lf 1695889) (lf 954863185889493046) (lf 12348604452) (lf 1695889)) (node (lf 135802102669479) (lf 900805694495195164) (lf 135802102669479) (lf 135802102669479)) (node (lf 136903762043093) (lf 136347495776314) (lf 136903762043093) (lf 136903762043093)) (node (lf 3244301) (lf 138003205521478) (lf 3244301) (lf 3244301))) (node (node (lf 50031738724379) (lf 126453166162010) (lf 7969876242132420296752) (lf 50031738724379)) (node (lf 13624713411) (lf 900825483422728232) (lf 13624713411) (lf 13624713411)) (node (lf 1585320401457348696) (lf 963882476483821644) (lf 1585320401457348696) (lf 1585320401457348696)) (node (lf 3473729) (lf 7969741112153366380552) (lf 3473729) (lf 3473729))) (node (node (lf 6644129827) (lf 125356540198966) (lf 6644129827) (lf 6644129827)) (node (lf 99740291233317385855918090) (lf 7896125292435443646508) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (node (lf 13355938164705535279146) (lf 1130485978969063432) (lf 13355938164705535279146) (lf 13355938164705535279146)) (node (lf 3285391) (lf 855760899175383052) (lf 3285391) (lf 3285391)))) (node (node (node (lf 79791760605864921497911300) (lf 954848892238331932) (lf 7969876227838769135638) (lf 79791760605864921497911300)) (node (lf 16040452263) (lf 1035913683047612444) (lf 16040452263) (lf 16040452263)) (node (lf 102762974726248130400518164) (lf 1026920777712959542) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 1153058410315055288) (lf 1130511269750145062) (lf 1153058410315055288) (lf 1153058410315055288))) (node (node (lf 5435957257) (lf 126453166161978) (lf 828755801064947750) (lf 5435957257)) (node (lf 34638576050203) (lf 8265105201110486532124) (lf 34638576050203) (lf 34638576050203)) (node (lf 51133398212635) (lf 954868681233039424) (lf 51133398212635) (lf 51133398212635)) (node (lf 3293463) (lf 6493884492663606050824) (lf 3293463) (lf 3293463))) (node (node (lf 10478164998020038557708) (lf 100066027552796) (lf 12348686406) (lf 10478164998020038557708)) (node (lf 117111747289283) (lf 1117004865827602472) (lf 117111747289283) (lf 117111747289283)) (node (lf 15369789603) (lf 963886875604074580) (lf 15369789603) (lf 15369789603)) (node (lf 3244363) (lf 101164197134344) (lf 3244363) (lf 3244363))) (node (node (lf 88859811120685952352403462) (lf 112163071557696) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 100344827939109294114947084) (lf 1008900880974168108) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 1957999) (lf 1130488178260787212) (lf 1957999) (lf 1957999)) (node (lf 3187075) (lf 792710504929165324) (lf 3187075) (lf 3187075))))) (node (node (node (node (lf 1138821) (lf 123154362793995) (lf 675621312663830548) (lf 1138821)) (node (lf 96218878664867) (lf 13690945612) (lf 96218878664867) (lf 96218878664867)) (node (lf 6375989323) (lf 1026920777309962294) (lf 6375989323) (lf 6375989323)) (node (lf 811059) (lf 137998642053140) (lf 811059) (lf 811059))) (node (node (lf 81000834017446539126980612) (lf 117656804573224) (lf 101165405175834) (lf 81000834017446539126980612)) (node (lf 3691405331) (lf 819740900128636956) (lf 3691405331) (lf 3691405331)) (node (lf 103367511432038939215151174) (lf 954875276826345530) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 2105593) (lf 138000521101360) (lf 2105593) (lf 2105593))) (node (node (lf 12013756563) (lf 109960491778120) (lf 999890383050162214) (lf 12013756563)) (node (lf 96111964126363120197550110) (lf 954857684640038952) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 15101305045) (lf 8486421118188385828936) (lf 15101305045) (lf 15101305045)) (node (lf 3195179) (lf 675614713312362504) (lf 3195179) (lf 3195179))) (node (node (lf 1564831) (lf 14362001448) (lf 107757508804676) (lf 1564831)) (node (lf 98530627489893313900199942) (lf 819749697295401004) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 61029808136231) (lf 9150611998930776129622) (lf 61029808136231) (lf 61029808136231)) (node (lf 3440987) (lf 999873890375745544) (lf 3440987) (lf 3440987)))) (node (node (node (lf 872488965) (lf 13691314252) (lf 1071938082557181972) (lf 872488965)) (node (lf 90673421238059478307651620) (lf 126458199326806) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 101553310987325458780586000) (lf 900819987072614454) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 958549) (lf 1130494776270176282) (lf 958549) (lf 958549))) (node (node (lf 253963) (lf 900814492534374444) (lf 792726996127137828) (lf 253963)) (node (lf 65424633159703) (lf 7527136358968959959068) (lf 65424633159703) (lf 65424633159703)) (node (lf 66526426882133) (lf 125351037190202) (lf 66526426882133) (lf 66526426882133)) (node (lf 3449251) (lf 138001460625470) (lf 3449251) (lf 3449251))) (node (node (lf 10256777031044682629126) (lf 116555346771979) (lf 8191327239711350259754) (lf 10256777031044682629126)) (node (lf 12953526449) (lf 1026920777309929512) (lf 12953526449) (lf 12953526449)) (node (lf 105784551419033653416149022) (lf 8412724213885960978504) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (node (lf 3522871) (lf 855758700152127496) (lf 3522871) (lf 3522871))) (node (node (lf 123155906789520) (lf 125355869110316) (lf 8781623067663315697738) (lf 123155906789520)) (node (lf 12101460473106039078920) (lf 8265006130714777223212) (lf 12101460473106039078920) (lf 12101460473106039078920)) (node (lf 1876169) (lf 16845283364) (lf 1876169) (lf 1876169)) (node (lf 3539301) (lf 693631310845132812) (lf 3539301) (lf 3539301)))) (node (node (node (lf 1105927) (lf 16644104312) (lf 7453250300183650320406) (lf 1105927)) (node (lf 7449468971) (lf 136354877866086) (lf 7449468971) (lf 7449468971)) (node (lf 14430134419) (lf 8412679167994082541622) (lf 14430134419) (lf 14430134419)) (node (lf 16577650871) (lf 16845832228) (lf 16577650871) (lf 16577650871))) (node (node (lf 1302663) (lf 1008906381418037302) (lf 972881979022753828) (lf 1302663)) (node (lf 9076653869361651925158) (lf 8412634117704157593628) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 123709622493385) (lf 900825485704495168) (lf 123709622493385) (lf 123709622493385)) (node (lf 3211535) (lf 1130525565817438282) (lf 3211535) (lf 3211535))) (node (node (lf 85231410240267290920763402) (lf 1026943869671735392) (lf 8191327243009885143088) (lf 85231410240267290920763402)) (node (lf 15235375299) (lf 1116998268757737512) (lf 15235375299) (lf 15235375299)) (node (lf 123710025212121) (lf 112157300310092) (lf 123710025212121) (lf 123710025212121)) (node (lf 3178821) (lf 7231889363602151653384) (lf 3178821) (lf 3178821))) (node (node (lf 12013887651) (lf 12885426234) (lf 12013887651) (lf 12013887651)) (node (lf 113263389532298) (lf 8486421102795223040044) (lf 113263389532298) (lf 113263389532298)) (node (lf 7315742821) (lf 1130496974085505032) (lf 7315742821) (lf 7315742821)) (node (lf 3359091) (lf 828753600296828940) (lf 3359091) (lf 3359091)))) (node (node (node (lf 900799099506311300) (lf 85771235835932) (lf 999881586957221910) (lf 900799099506311300)) (node (lf 35737416605737) (lf 774704901707366428) (lf 35737416605737) (lf 35737416605737)) (node (lf 117112149942421) (lf 918839882200645690) (lf 117112149942421) (lf 117112149942421)) (node (lf 761917) (lf 1130525563401519142) (lf 761917) (lf 761917))) (node (node (lf 11879456909) (lf 900825483422728203) (lf 7969786164642314584102) (lf 11879456909)) (node (lf 11584825526706189451290) (lf 1008892084881145884) (lf 11584825526706189451290) (lf 11584825526706189451290)) (node (lf 12765570287955625001034) (lf 1008911876090445888) (lf 12765570287955625001034) (lf 12765570287955625001034)) (node (lf 3244315) (lf 7453115184498247565320) (lf 3244315) (lf 3244315))) (node (node (lf 86322065875085) (lf 112160655638556) (lf 999910180299456586) (lf 86322065875085)) (node (lf 125907840344261) (lf 1026937269984591912) (lf 125907840344261) (lf 125907840344261)) (node (lf 1876069) (lf 1035944469373599828) (lf 1876069) (lf 1876069)) (node (lf 3178833) (lf 999900281473581064) (lf 3178833) (lf 3178833))) (node (node (lf 1035927981061849222) (lf 123158187999296) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 112713566560397) (lf 1116987273641672748) (lf 112713566560397) (lf 112713566560397)) (node (lf 7449927727) (lf 1130500272888872972) (lf 7449927727) (lf 7449927727)) (node (lf 3416479) (lf 882806691430170636) (lf 3416479) (lf 3416479)))))) (node (node (node (node (node (lf 90117) (lf 3359103) (lf 7969849200743446724620) (lf 90117)) (node (lf 26940786647049) (lf 112163608428616) (lf 26940786647049) (lf 26940786647049)) (node (lf 990904631520952460) (lf 1026915280154820652) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 2105583) (lf 137998105182220) (lf 2105583) (lf 2105583))) (node (node (lf 352267) (lf 1116978478823964700) (lf 6272640667264605274138) (lf 352267)) (node (lf 11215908654132681342992) (lf 7895981168451274506268) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 990910679573217476) (lf 1026926274868150330) (lf 990910679573217476) (lf 990910679573217476)) (node (lf 2105581) (lf 1130511270018580522) (lf 2105581) (lf 2105581))) (node (node (lf 1543675923) (lf 1008911876090232843) (lf 101166210482214) (lf 1543675923)) (node (lf 4362575917) (lf 8412724189696705167388) (lf 4362575917) (lf 4362575917)) (node (lf 1810525) (lf 8412724209487914467392) (lf 1810525) (lf 1810525)) (node (lf 3522845) (lf 6124985639985762959368) (lf 3522845) (lf 3522845))) (node (node (lf 121506572181645) (lf 125354795368476) (lf 882809985267433534) (lf 121506572181645)) (node (lf 117111747289221) (lf 7114276904) (lf 117111747289221) (lf 117111747289221)) (node (lf 13134604253569890156580) (lf 1008922871877861460) (lf 13134604253569890156580) (lf 13134604253569890156580)) (node (lf 3375445) (lf 7969849198544423469064) (lf 3375445) (lf 3375445)))) (node (node (node (lf 1204359) (lf 11543085067) (lf 747678907372978196) (lf 1204359)) (node (lf 1417261) (lf 136353133035596) (lf 1417261) (lf 1417261)) (node (lf 14966972619) (lf 7527136373262611120182) (lf 14966972619) (lf 14966972619)) (node (lf 2023635) (lf 1130494776001740822) (lf 2023635) (lf 2023635))) (node (node (lf 112711552835717) (lf 126450682626059) (lf 882790194058133530) (lf 112711552835717)) (node (lf 12282388627) (lf 864776894657544220) (lf 12282388627) (lf 12282388627)) (node (lf 135804250415255) (lf 1117004865827602490) (lf 135804250415255) (lf 135804250415255)) (node (lf 17248821441) (lf 138002266783818) (lf 17248821441) (lf 17248821441))) (node (node (lf 10182981046450943836164) (lf 112159514902604) (lf 7231916403891613597738) (lf 10182981046450943836164)) (node (lf 864796144030826654) (lf 1035922479140667432) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 14832738461) (lf 8412670170690432434248) (lf 14832738461) (lf 14832738461)) (node (lf 3391789) (lf 675614715594063880) (lf 3391789) (lf 3391789))) (node (node (lf 12819095703) (lf 868392) (lf 999906875724660804) (lf 12819095703)) (node (lf 1646665) (lf 963864884029112364) (lf 1646665) (lf 1646665)) (node (lf 15504007335) (lf 1035953265466703962) (lf 15504007335) (lf 15504007335)) (node (lf 3342687) (lf 972852292208951304) (lf 3342687) (lf 3342687)))) (node (node (node (lf 2483134469) (lf 14362435670) (lf 6272586621870053474326) (lf 2483134469)) (node (lf 129754184655018) (lf 15435874394) (lf 129754184655018) (lf 129754184655018)) (node (lf 1728595) (lf 918834385582129206) (lf 1728595) (lf 1728595)) (node (lf 8121147447) (lf 1130507970409906202) (lf 8121147447) (lf 8121147447))) (node (node (lf 647199) (lf 963864887586111532) (lf 855780690384781348) (lf 647199)) (node (lf 11437512784544503480342) (lf 8486367050803601473564) (lf 11437512784544503480342) (lf 11437512784544503480342)) (node (lf 66526963769429) (lf 1035951066443415610) (lf 66526963769429) (lf 66526963769429)) (node (lf 3211529) (lf 138001863196740) (lf 3211529) (lf 3211529))) (node (node (lf 963870385950048390) (lf 117654858416139) (lf 972878686393663536) (lf 963870385950048390)) (node (lf 1597507) (lf 112155286781992) (lf 1597507) (lf 1597507)) (node (lf 123160269275294) (lf 1035937872572366920) (lf 123160269275294) (lf 123160269275294)) (node (lf 3522875) (lf 1071931485487136776) (lf 3522875) (lf 3522875))) (node (node (lf 1335331) (lf 105565330604086) (lf 8781650096957661364312) (lf 1335331)) (node (lf 1663051) (lf 7527172396562072010796) (lf 1663051) (lf 1663051)) (node (lf 61030211084331) (lf 138002266234954) (lf 61030211084331) (lf 61030211084331)) (node (lf 3359083) (lf 7010456379322219577356) (lf 3359083) (lf 3359083)))) (node (node (node (lf 1122439) (lf 774704900767711243) (lf 909828289865531414) (lf 1122439)) (node (lf 11879702695) (lf 864776894657396764) (lf 11879702695) (lf 11879702695)) (node (lf 46734814781461) (lf 1035927976699183158) (lf 46734814781461) (lf 46734814781461)) (node (lf 1693419988264583256) (lf 16844980260) (lf 1693419988264583256) (lf 1693419988264583256))) (node (node (lf 1695919) (lf 117653516009483) (lf 5369282596) (lf 1695919)) (node (lf 12953526455) (lf 954848888949997596) (lf 12953526455) (lf 12953526455)) (node (lf 1008925627905638600) (lf 918839884214009920) (lf 1008925627905638600) (lf 1008925627905638600)) (node (lf 3178773) (lf 1130534362850115672) (lf 3178773) (lf 3178773))) (node (node (lf 85772310036618) (lf 125351439925259) (lf 104465953325118) (lf 85772310036618)) (node (lf 55530505183301) (lf 1026930672914726952) (lf 55530505183301) (lf 55530505183301)) (node (lf 17248821465) (lf 9150593979034708475980) (lf 17248821465) (lf 17248821465)) (node (lf 3227975) (lf 792708305905909768) (lf 3227975) (lf 3227975))) (node (node (lf 10773096719422698307588) (lf 737338) (lf 10773096719422698307588) (lf 10773096719422698307588)) (node (lf 51132727140427) (lf 8265096202707324796972) (lf 51132727140427) (lf 51132727140427)) (node (lf 7315497005) (lf 137997836664840) (lf 7315497005) (lf 7315497005)) (node (lf 3375481) (lf 7453250294686092181516) (lf 3375481) (lf 3375481))))) (node (node (node (node (lf 155659) (lf 3473791) (lf 909804095509413900) (lf 155659)) (node (lf 58827831877675) (lf 123158724870216) (lf 58827831877675) (lf 58827831877675)) (node (lf 1062970472097415308) (lf 864791188308705334) (lf 1062970472097415308) (lf 1062970472097415308)) (node (lf 140753462198448) (lf 1130485979774369812) (lf 140753462198448) (lf 140753462198448))) (node (node (lf 1400971) (lf 94567328481320) (lf 7010528444612839030810) (lf 1400971)) (node (lf 12953460911) (lf 8486276978811053899804) (lf 12953460911) (lf 12953460911)) (node (lf 990910679573102740) (lf 954873077803057210) (lf 990910679573102740) (lf 990910679573102740)) (node (lf 7986864191) (lf 1130522265135022122) (lf 7986864191) (lf 7986864191))) (node (node (lf 5570256915) (lf 954873077803057163) (lf 7969849215037097885734) (lf 5570256915)) (node (lf 35738356244535) (lf 9150611967044938924060) (lf 35738356244535) (lf 35738356244535)) (node (lf 6241869853) (lf 9150620994035402981440) (lf 6241869853) (lf 6241869853)) (node (lf 3162407) (lf 7231790284410349322248) (lf 3162407) (lf 3162407))) (node (node (lf 4228112411) (lf 11543085096) (lf 104458973921342) (lf 4228112411)) (node (lf 7822338331541218279556) (lf 136347495776296) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 15369789637) (lf 1117009263874359380) (lf 15369789637) (lf 15369789637)) (node (lf 3490133) (lf 882780299124572168) (lf 3490133) (lf 3490133)))) (node (node (node (lf 1335435) (lf 1105978) (lf 101165002440724) (lf 1335435)) (node (lf 59926672416811) (lf 125358553464916) (lf 59926672416811) (lf 59926672416811)) (node (lf 53331750412365) (lf 8265006136212335362102) (lf 53331750412365) (lf 53331750412365)) (node (lf 2056371) (lf 1130507970141470742) (lf 2056371) (lf 2056371))) (node (node (lf 7527046280383705464964) (lf 136348770959400) (lf 84667764621338) (lf 7527046280383705464964)) (node (lf 1458324) (lf 85767947239452) (lf 1458324) (lf 1458324)) (node (lf 9076798002144061571222) (lf 1026937269984591930) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 3227907) (lf 138003608961118) (lf 3227907) (lf 3227907))) (node (node (lf 10537312389) (lf 112159515033676) (lf 972878685991010346) (lf 10537312389)) (node (lf 1441187619047702576) (lf 864791188308672552) (lf 1441187619047702576) (lf 1441187619047702576)) (node (lf 6510338139) (lf 8265105225299742343240) (lf 6510338139) (lf 6510338139)) (node (lf 3211569) (lf 6272586614173472079880) (lf 3211569) (lf 3211569))) (node (node (lf 15100797085) (lf 105564659515436) (lf 122052099571782) (lf 15100797085)) (node (lf 48933703852103) (lf 94565114003500) (lf 48933703852103) (lf 48933703852103)) (node (lf 1108016365720846502) (lf 1117019159478976602) (lf 1108016365720846502) (lf 1108016365720846502)) (node (lf 3490145) (lf 8781623031379431981064) (lf 3490145) (lf 3490145)))) (node (node (node (lf 4630814725) (lf 15033171979) (lf 765694402843934742) (lf 4630814725)) (node (lf 1433647) (lf 126458870415456) (lf 1433647) (lf 1433647)) (node (lf 6107619411) (lf 9150503894947532996662) (lf 6107619411) (lf 6107619411)) (node (lf 7986798679) (lf 137999044706330) (lf 7986798679) (lf 7986798679))) (node (node (lf 1187975) (lf 100064886734902) (lf 972874282441244708) (lf 1187975)) (node (lf 105015777091735) (lf 900805693421453340) (lf 105015777091735) (lf 105015777091735)) (node (lf 12691900407449987498056) (lf 125351439925306) (lf 12691900407449987498056) (lf 12691900407449987498056)) (node (lf 3326217) (lf 1130534361507938372) (lf 3326217) (lf 3326217))) (node (node (lf 32437673631771) (lf 123154631229530) (lf 7969849220534656024624) (lf 32437673631771)) (node (lf 5033746499) (lf 125351036928040) (lf 5033746499) (lf 5033746499)) (node (lf 53332690051161) (lf 8486457149184428113996) (lf 53332690051161) (lf 53332690051161)) (node (lf 3375425) (lf 747672309632122888) (lf 3375425) (lf 3375425))) (node (node (lf 3422871587) (lf 117659958689846) (lf 3422871587) (lf 3422871587)) (node (lf 58829979607107) (lf 900814490588217388) (lf 58829979607107) (lf 58829979607107)) (node (lf 58830516477995) (lf 1130480481410842632) (lf 58830516477995) (lf 58830516477995)) (node (lf 3506539) (lf 7969687071156861091852) (lf 3506539) (lf 3506539)))) (node (node (node (lf 40134926016521) (lf 918820095219302428) (lf 8191210135125922136086) (lf 40134926016521)) (node (lf 12819226795) (lf 85767947091996) (lf 12819226795) (lf 12819226795)) (node (lf 102762974726248130400632852) (lf 8486511180285328752694) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 17249018073) (lf 1130500274633703462) (lf 17249018073) (lf 17249018073))) (node (node (lf 3288473613) (lf 125351036928011) (lf 1071975465952673828) (lf 3288473613)) (node (lf 34638710399003) (lf 954848890023739420) (lf 34638710399003) (lf 34638710399003)) (node (lf 1117015867454554312) (lf 8265096213702441074752) (lf 1117015867454554312) (lf 1117015867454554312)) (node (lf 3211543) (lf 5682227753418909384712) (lf 3211543) (lf 3211543))) (node (node (lf 33537051025421) (lf 136348770959466) (lf 909834889216999492) (lf 33537051025421)) (node (lf 97926090784102505085681668) (lf 1026932871938015272) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 7181492323) (lf 1117004865827848268) (lf 7181492323) (lf 7181492323)) (node (lf 3457353) (lf 8781442887394336833544) (lf 3457353) (lf 3457353))) (node (node (lf 88858040197222780681601030) (lf 868410) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 59928820162629) (lf 9150539918246993887276) (lf 59928820162629) (lf 59928820162629)) (node (lf 15906676941) (lf 1130525561388253192) (lf 15906676941) (lf 15906676941)) (node (lf 3473785) (lf 828759097855049740) (lf 3473785) (lf 3473785))))) (node (node (node (node (lf 548899) (lf 9060024331) (lf 8781559983183671934988) (lf 548899)) (node (lf 90068884478223274941366282) (lf 136352864600136) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 6376005711) (lf 963870381587251254) (lf 6376005711) (lf 6376005711)) (node (lf 974931) (lf 1130507970007253012) (lf 974931) (lf 974931))) (node (node (lf 42334217805837) (lf 109960223064104) (lf 8781415875692177211418) (lf 42334217805837)) (node (lf 864788446912544912) (lf 7084369465202851627036) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 48934106488855) (lf 1035937872303685690) (lf 48934106488855) (lf 48934106488855)) (node (lf 210014640652350) (lf 1130507971886301232) (lf 210014640652350) (lf 210014640652350))) (node (node (lf 14161191059) (lf 1008916277022687304) (lf 7969876236634862157862) (lf 14161191059)) (node (lf 34638576148527) (lf 864785690750451752) (lf 34638576148527) (lf 34638576148527)) (node (lf 6241820749) (lf 918844281186779208) (lf 6241820749) (lf 6241820749)) (node (lf 3309863) (lf 7969660047360073564168) (lf 3309863) (lf 3309863))) (node (node (lf 6375858207) (lf 13422362664) (lf 999903577189777470) (lf 6375858207)) (node (lf 8412670172896167501956) (lf 7527091331768779194412) (lf 8412670172896167501956) (lf 8412670172896167501956)) (node (lf 61029808365607) (lf 1117010363385856086) (lf 61029808365607) (lf 61029808365607)) (node (lf 3277145) (lf 909801896486158344) (lf 3277145) (lf 3277145)))) (node (node (node (lf 1597603) (lf 12885426187) (lf 909808493555925012) (lf 1597603)) (node (lf 33538393350181) (lf 14362034262) (lf 33538393350181) (lf 33538393350181)) (node (lf 53331750395921) (lf 9150449851752004452406) (lf 53331750395921) (lf 53331750395921)) (node (lf 1126035161941164210) (lf 1130525562327777302) (lf 1126035161941164210) (lf 1126035161941164210))) (node (node (lf 253969) (lf 94567328596012) (lf 855775192826560548) (lf 253969)) (node (lf 30239992635415) (lf 85769020981276) (lf 30239992635415) (lf 30239992635415)) (node (lf 1777753) (lf 117653784674362) (lf 1777753) (lf 1777753)) (node (lf 3318163) (lf 909831586185822270) (lf 3318163) (lf 3318163))) (node (node (lf 954848892909928580) (lf 116557561413716) (lf 8191210146121038413866) (lf 954848892909928580)) (node (lf 106115691389105) (lf 963870381587218472) (lf 106115691389105) (lf 106115691389105)) (node (lf 6376087639) (lf 1026930672914874440) (lf 6376087639) (lf 6376087639)) (node (lf 3359031) (lf 765686706262540296) (lf 3359031) (lf 3359031))) (node (node (lf 15101075613) (lf 117659287601196) (lf 999910174259544138) (lf 15101075613)) (node (lf 44535120437257) (lf 7822284272944942678060) (lf 44535120437257) (lf 44535120437257)) (node (lf 1892553) (lf 1117015860944126048) (lf 1892553) (lf 1892553)) (node (lf 3424613) (lf 5682272791614206427148) (lf 3424613) (lf 3424613)))) (node (node (node (lf 10000375941) (lf 15435874315) (lf 747680006884605974) (lf 10000375941)) (node (lf 7449485359) (lf 15301689444) (lf 7449485359) (lf 7449485359)) (node (lf 14295916739) (lf 954863183674900534) (lf 14295916739) (lf 14295916739)) (node (lf 16712130743) (lf 137999849668644) (lf 16712130743) (lf 16712130743))) (node (node (lf 1302667) (lf 100061598367755) (lf 12348686372) (lf 1302667)) (node (lf 135802102669463) (lf 7822338307344378200092) (lf 135802102669463) (lf 135802102669463)) (node (lf 123709622509769) (lf 7822320312737077985344) (lf 123709622509769) (lf 123709622509769)) (node (lf 3293453) (lf 138003608223814) (lf 3293453) (lf 3293453))) (node (node (lf 50029859659795) (lf 7114276875) (lf 96762392526896) (lf 50029859659795)) (node (lf 14161584323) (lf 918839882200645672) (lf 14161584323) (lf 14161584323)) (node (lf 1585320401457348688) (lf 1008918473160212556) (lf 1585320401457348688) (lf 1585320401457348688)) (node (lf 3506497) (lf 8191102041038283653128) (lf 3506497) (lf 3506497))) (node (node (lf 11476983971) (lf 126456051843126) (lf 11476983971) (lf 11476983971)) (node (lf 99740291233317385788735498) (lf 918828888023990316) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 13355929156955920744490) (lf 1130488177992351752) (lf 13355929156955920744490) (lf 13355929156955920744490)) (node (lf 3309935) (lf 909804095509135372) (lf 3309935) (lf 3309935)))) (node (node (node (lf 9740205152083120300038) (lf 963856091224653852) (lf 82468741365782) (lf 9740205152083120300038)) (node (lf 16040583343) (lf 85769020833820) (lf 16040583343) (lf 16040583343)) (node (lf 119311307530437) (lf 9150611981338590085174) (lf 119311307530437) (lf 119311307530437)) (node (lf 958573) (lf 137999849930790) (lf 958573) (lf 958573))) (node (node (lf 5436219409) (lf 7114014727) (lf 7453250308979743342630) (lf 5436219409)) (node (lf 11584834534455804051498) (lf 8412679153700431380508) (lf 11584834534455804051498) (lf 11584834534455804051498)) (node (lf 52232909905947) (lf 9150539929242110165056) (lf 52232909905947) (lf 52232909905947)) (node (lf 3326231) (lf 828739306377019400) (lf 3326231) (lf 3326231))) (node (node (lf 10537361557) (lf 10469457948) (lf 118759604551750) (lf 10537361557)) (node (lf 125907840311491) (lf 963886874261880872) (lf 125907840311491) (lf 125907840311491)) (node (lf 15504007363) (lf 9150548947436481200212) (lf 15504007363) (lf 15504007363)) (node (lf 3293515) (lf 909828288926007304) (lf 3293515) (lf 3293515))) (node (node (lf 127005875298467) (lf 116561118134336) (lf 127005875298467) (lf 127005875298467)) (node (lf 100344827939107644646129676) (lf 1026915279752085548) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 7449960551) (lf 137998104821772) (lf 7449960551) (lf 7449960551)) (node (lf 3219847) (lf 792710505600253964) (lf 3219847) (lf 3219847))))) (node (node (node (node (lf 1204357) (lf 10470121500) (lf 675621313334919188) (lf 1204357)) (node (lf 783720904639398026) (lf 123158993305676) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 7449731147) (lf 1035927976698921014) (lf 7449731147) (lf 7449731147)) (node (lf 679987) (lf 1130525562193559572) (lf 679987) (lf 679987))) (node (node (lf 95118293082253) (lf 9060433960) (lf 999900282681540634) (lf 95118293082253)) (node (lf 1499315) (lf 8264961085922410414108) (lf 1499315) (lf 1499315)) (node (lf 122610110882003) (lf 112156226453562) (lf 122610110882003) (lf 122610110882003)) (node (lf 17249018081) (lf 1130525564072607792) (lf 17249018081) (lf 17249018081))) (node (node (lf 14161240211) (lf 1117002667811340360) (lf 972868784883367974) (lf 14161240211)) (node (lf 864796144030826654) (lf 963864884028997672) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 15101305037) (lf 918844282260521032) (lf 15101305037) (lf 15101305037)) (node (lf 3244331) (lf 6124994647185017716744) (lf 3244331) (lf 3244331))) (node (node (lf 1826975) (lf 737320) (lf 972885277557702724) (lf 1826975)) (node (lf 98531217785703672605851654) (lf 864785690750566444) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 65427854647335) (lf 1026943867054456922) (lf 65427854647335) (lf 65427854647335)) (node (lf 3473755) (lf 1071931485487415304) (lf 3473755) (lf 3473755)))) (node (node (node (lf 1409359877) (lf 13691347020) (lf 909808493958610964) (lf 1409359877)) (node (lf 90673421238059478307651596) (lf 14362165334) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 12396576851988690042896) (lf 8265042165009354391606) (lf 12396576851988690042896) (lf 12396576851988690042896)) (node (lf 2023543) (lf 765696606900404250) (lf 2023543) (lf 2023543))) (node (node (lf 385035) (lf 900814488306286603) (lf 855777391849848868) (lf 385035)) (node (lf 11437260579116744491030) (lf 7822284264148849655836) (lf 11437260579116744491030) (lf 11437260579116744491030)) (node (lf 53332287348809) (lf 126450683035706) (lf 53332287348809) (lf 53332287348809)) (node (lf 3514795) (lf 1130522266477199422) (lf 3514795) (lf 3514795))) (node (node (lf 84023517546408279781031942) (lf 116557561544788) (lf 8781650071668893925418) (lf 84023517546408279781031942)) (node (lf 141300197695665) (lf 100062672109608) (lf 141300197695665) (lf 141300197695665)) (node (lf 123710025162911) (lf 8486511190180933402696) (lf 123710025162911) (lf 123710025162911)) (node (lf 3359035) (lf 882780298319003656) (lf 3359035) (lf 3359035))) (node (node (lf 123158188507292) (lf 126455380754476) (lf 8781650089261079969866) (lf 123158188507292)) (node (lf 14564270277) (lf 8412580083304722071596) (lf 14564270277) (lf 14564270277)) (node (lf 16711983305) (lf 137999850315814) (lf 16711983305) (lf 16711983305)) (node (lf 3408231) (lf 6125012663782550487052) (lf 3408231) (lf 3408231)))) (node (node (node (lf 73735) (lf 16643981323) (lf 7010555464011580047382) (lf 73735)) (node (lf 4228243495) (lf 16643981418) (lf 4228243495) (lf 4228243495)) (node (lf 963886882651390098) (lf 8486466144289054965814) (lf 963886882651390098) (lf 963886882651390098)) (node (lf 1117028512710705334) (lf 138001460477988) (lf 1117028512710705334) (lf 1117028512710705334))) (node (node (lf 1433735) (lf 1026920777309929483) (lf 999903577189629988) (lf 1433735)) (node (lf 9076653869361651925142) (lf 8486421093999130017820) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 136904298930389) (lf 9150485886046581620800) (lf 136904298930389) (lf 136904298930389)) (node (lf 3244303) (lf 1130534361910591562) (lf 3244303) (lf 3244303))) (node (node (lf 85232590957989897477251082) (lf 123152416636939) (lf 8781623053369664536624) (lf 85232590957989897477251082)) (node (lf 1017928978064244931) (lf 918844280247222312) (lf 1017928978064244931) (lf 1017928978064244931)) (node (lf 141302345490649) (lf 1117004865827717196) (lf 141302345490649) (lf 141302345490649)) (node (lf 3195205) (lf 765686708812726280) (lf 3195205) (lf 3195205))) (node (node (lf 15235113123) (lf 13422362682) (lf 15235113123) (lf 15235113123)) (node (lf 112163810721930) (lf 918828889097732140) (lf 112163810721930) (lf 112163810721930)) (node (lf 7315742797) (lf 1130500272620437512) (lf 7315742797) (lf 7315742797)) (node (lf 3391859) (lf 7453232280287582666764) (lf 3391859) (lf 3391859)))) (node (node (node (lf 109960827576454) (lf 1008892084880637963) (lf 8781623039076013375510) (lf 109960827576454)) (node (lf 26941055115281) (lf 7084324429206577840156) (lf 26941055115281) (lf 26941055115281)) (node (lf 121510599237829) (lf 954868679756480570) (lf 121510599237829) (lf 121510599237829)) (node (lf 1711431637323710524) (lf 1130534359494672422) (lf 1711431637323710524) (lf 1711431637323710524))) (node (node (lf 1187977) (lf 954868679756480523) (lf 855785095410728998) (lf 1187977)) (node (lf 11584834533905444192282) (lf 1026906483659063324) (lf 11584834533905444192282) (lf 11584834533905444192282)) (node (lf 12765570287955625000986) (lf 1026926274868363328) (lf 12765570287955625000986) (lf 12765570287955625000986)) (node (lf 3375389) (lf 630578719991365640) (lf 3375389) (lf 3375389))) (node (node (lf 121506572230797) (lf 116558702215196) (lf 118759604551760) (lf 121506572230797)) (node (lf 112713432342661) (lf 116555346772008) (lf 112713432342661) (lf 112713432342661)) (node (lf 59930162520133) (lf 116555346821204) (lf 59930162520133) (lf 59930162520133)) (node (lf 3211601) (lf 1071957875511640072) (lf 3211601) (lf 3211601))) (node (node (lf 1035927981531652230) (lf 125357211287616) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 130305886871693) (lf 8412724198492798189612) (lf 130305886871693) (lf 130305886871693)) (node (lf 13503516619794991923246) (lf 1130507969470382092) (lf 13503516619794991923246) (lf 13503516619794991923246)) (node (lf 3441021) (lf 909828289194442764) (lf 3441021) (lf 3441021)))))) (node (node (node (node (node (lf 155653) (lf 3383707) (lf 882782497476739084) (lf 155653)) (node (lf 1400875) (lf 116561655005256) (lf 1400875) (lf 1400875)) (node (lf 1062962225558880396) (lf 9150611975841031946284) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 1958065) (lf 1130522263121756172) (lf 1958065) (lf 1958065))) (node (node (lf 614411) (lf 94560953106439) (lf 828753601236353050) (lf 614411)) (node (lf 11215908654132681310224) (lf 774704903854850076) (lf 11215908654132681310224) (lf 11215908654132681310224)) (node (lf 990910679573217428) (lf 1035933474257109050) (lf 990910679573217428) (lf 990910679573217428)) (node (lf 2105565) (lf 138000118366250) (lf 2105565) (lf 2105565))) (node (node (lf 1812111379) (lf 105560230330379) (lf 972878685722574886) (lf 1812111379)) (node (lf 4362575901) (lf 8486511165991677591580) (lf 4362575901) (lf 4362575901)) (node (lf 6510321755) (lf 9150593972437638709312) (lf 6510321755) (lf 6510321755)) (node (lf 3178789) (lf 6493920521460625080328) (lf 3178789) (lf 3178789))) (node (node (lf 990878240020267148) (lf 126454307012636) (lf 882809985938522174) (lf 990878240020267148)) (node (lf 125907840311429) (lf 136347495645224) (lf 125907840311429) (lf 125907840311429)) (node (lf 107598678076771388835266596) (lf 9150593983432754987092) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (node (lf 3391829) (lf 8191210127429340741640) (lf 3391829) (lf 3391829)))) (node (node (node (lf 1335431) (lf 11543863340) (lf 828755799856988180) (lf 1335431)) (node (lf 26941055131685) (lf 117661971955796) (lf 26941055131685) (lf 26941055131685)) (node (lf 16040714443) (lf 7822284278442500816950) (lf 16040714443) (lf 16040714443)) (node (lf 2023603) (lf 1130496975025029142) (lf 2023603) (lf 2023603))) (node (node (lf 112711552966797) (lf 9060565032) (lf 7453367395972985421850) (lf 112711552966797)) (node (lf 12416606357) (lf 900805692213379100) (lf 12416606357) (lf 12416606357)) (node (lf 135804653068439) (lf 963886874261880890) (lf 135804653068439) (lf 135804653068439)) (node (lf 3162371) (lf 12348989520) (lf 3162371) (lf 3162371))) (node (node (lf 1243039678052057092) (lf 1008918476045942860) (lf 7969786166841337839658) (lf 1243039678052057092)) (node (lf 105015575691422) (lf 94565113888808) (lf 105015575691422) (lf 105015575691422)) (node (lf 1008927826794610844) (lf 8486457146985404858440) (lf 1008927826794610844) (lf 1008927826794610844)) (node (lf 3457325) (lf 675614716265152520) (lf 3457325) (lf 3457325))) (node (node (lf 14966579351) (lf 16643981352) (lf 111056043720774) (lf 14966579351)) (node (lf 44535120453701) (lf 94564040261676) (lf 44535120453701) (lf 44535120453701)) (node (lf 16577847527) (lf 125351439925338) (lf 16577847527) (lf 16577847527)) (node (lf 3375457) (lf 999873890375827464) (lf 3375457) (lf 3375457)))) (node (node (node (lf 4630618117) (lf 1106010) (lf 828747003898052630) (lf 4630618117)) (node (lf 1062946280693907596) (lf 868442) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 5839167571) (lf 8265060179407863906358) (lf 5839167571) (lf 5839167571)) (node (lf 974951) (lf 1130511268944838682) (lf 974951) (lf 974951))) (node (node (lf 647215) (lf 94567328858156) (lf 882802288551657508) (lf 647215)) (node (lf 101717107957927) (lf 9150449837458353291292) (lf 101717107957927) (lf 101717107957927)) (node (lf 66526426865737) (lf 123152416636986) (lf 66526426865737) (lf 66526426865737)) (node (lf 3227913) (lf 138001863278660) (lf 3227913) (lf 3227913))) (node (node (lf 963870386419851398) (lf 117657073172566) (lf 999900284157935664) (lf 963870386419851398)) (node (lf 4765294659) (lf 116553870164008) (lf 4765294659) (lf 4765294659)) (node (lf 1008928926440472734) (lf 954875277229064268) (lf 1008928926440472734) (lf 1008928926440472734)) (node (lf 3211583) (lf 6272640657369000624136) (lf 3211583) (lf 3211583))) (node (node (lf 2617548835) (lf 109963377180726) (lf 2617548835) (lf 2617548835)) (node (lf 50032947060803) (lf 900814489514475564) (lf 50032947060803) (lf 50032947060803)) (node (lf 59930564976683) (lf 16845283408) (lf 59930564976683) (lf 59930564976683)) (node (lf 3391851) (lf 7231817308207136849932) (lf 3391851) (lf 3391851)))) (node (node (node (lf 1237127) (lf 819740903416971292) (lf 101165136740374) (lf 1237127)) (node (lf 12819243183) (lf 900805692213231644) (lf 12819243183) (lf 12819243183)) (node (lf 51133264076869) (lf 100062672404534) (lf 51133264076869) (lf 51133264076869)) (node (lf 206716307144792) (lf 138003608223780) (lf 206716307144792) (lf 206716307144792))) (node (node (lf 7600842271574581133446) (lf 9060433978) (lf 118753161953316) (lf 7600842271574581133446)) (node (lf 16711622839) (lf 8265096193911231774748) (lf 16711622839) (lf 16711622839)) (node (lf 1117015867454570708) (lf 9150503900445091135552) (lf 1117015867454570708) (lf 1117015867454570708)) (node (lf 3195157) (lf 1130534363252768862) (lf 3195157) (lf 3195157))) (node (node (lf 86871821664394) (lf 125353654567012) (lf 972881985465417790) (lf 86871821664394)) (node (lf 55531042054213) (lf 954875276826345512) (lf 55531042054213) (lf 55531042054213)) (node (lf 1153045214564942040) (lf 8486529206778466173004) (lf 1153045214564942040) (lf 1153045214564942040)) (node (lf 3260743) (lf 7453277314084833198088) (lf 3260743) (lf 3260743))) (node (node (lf 10773348921001831055364) (lf 15033172026) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 44535388921869) (lf 8412670155297269645356) (lf 44535388921869) (lf 44535388921869)) (node (lf 1941733) (lf 1130514566271811592) (lf 1941733) (lf 1941733)) (node (lf 3408249) (lf 7969759128750899150860) (lf 3408249) (lf 3408249))))) (node (node (node (node (lf 286731) (lf 3506559) (lf 76971183226892) (lf 286731)) (node (lf 58827831894059) (lf 125357748158536) (lf 58827831894059) (lf 58827831894059)) (node (lf 1695823) (lf 900819985864540214) (lf 1695823) (lf 1695823)) (node (lf 958547) (lf 1130488178797658132) (lf 958547) (lf 958547))) (node (node (lf 1663115) (lf 100064886702120) (lf 765696604417376282) (lf 1663115)) (node (lf 12953460909) (lf 774704904928591900) (lf 12953460909) (lf 12953460909)) (node (lf 1761367) (lf 109957203165242) (lf 1761367) (lf 1761367)) (node (lf 7986733119) (lf 1130525563669954602) (lf 7986733119) (lf 7986733119))) (node (node (lf 10134659219) (lf 954873081494143048) (lf 8191210143922015158310) (lf 10134659219)) (node (lf 4362592315) (lf 1035913683316555804) (lf 4362592315) (lf 4362592315)) (node (lf 6510321749) (lf 1116998268758081600) (lf 6510321749) (lf 6510321749)) (node (lf 3211559) (lf 666607516339306504) (lf 3211559) (lf 3211559))) (node (node (lf 6375596059) (lf 12214255656) (lf 972881979022819390) (lf 6375596059)) (node (lf 8412634141899923931268) (lf 819749694074175532) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 15906676933) (lf 1008923970718351446) (lf 15906676933) (lf 15906676933)) (node (lf 3359063) (lf 7969876220142187741192) (lf 3359063) (lf 3359063)))) (node (node (node (lf 1597579) (lf 475147) (lf 101165002522644) (lf 1597579)) (node (lf 33538124898341) (lf 126458065109076) (lf 33538124898341) (lf 33538124898341)) (node (lf 53331750412361) (lf 8412580088802280210486) (lf 53331750412361) (lf 53331750412361)) (node (lf 1859795) (lf 137998776188950) (lf 1859795) (lf 1859795))) (node (node (lf 7527046286980976582794) (lf 819749693805658123) (lf 8781623041275036631066) (lf 7527046286980976582794)) (node (lf 1507476) (lf 1008892084880883740) (lf 1507476) (lf 1507476)) (node (lf 1108004270019068054) (lf 1035944469373550650) (lf 1108004270019068054) (lf 1108004270019068054)) (node (lf 3252619) (lf 138004682702958) (lf 3252619) (lf 3252619))) (node (node (lf 117108525670533) (lf 1117004867103031372) (lf 999900283755282474) (lf 117108525670533)) (node (lf 175926223028284) (lf 900819985864507432) (lf 175926223028284) (lf 175926223028284)) (node (lf 6510338135) (lf 8412679177889687191624) (lf 6510338135) (lf 6510338135)) (node (lf 3244337) (lf 693629114103578632) (lf 3244337) (lf 3244337))) (node (node (lf 15101075615) (lf 109962706092076) (lf 130849266335814) (lf 15101075615)) (node (lf 44535120453641) (lf 1116987273641410604) (lf 44535120453641) (lf 44535120453641)) (node (lf 1892581) (lf 8486529217773582450784) (lf 1892581) (lf 1892581)) (node (lf 3514795) (lf 8781650052977196253192) (lf 3514795) (lf 3514795)))) (node (node (node (lf 9463472261) (lf 15033524320) (lf 101165136379926) (lf 9463472261)) (node (lf 3288719403) (lf 15033253984) (lf 3288719403) (lf 3288719403)) (node (lf 6107586579) (lf 8265096208204882935862) (lf 6107586579) (lf 6107586579)) (node (lf 7986798647) (lf 1130522264061280282) (lf 7986798647) (lf 7986798647))) (node (node (lf 1302673) (lf 864791188308672523) (lf 104465953177636) (lf 1302673)) (node (lf 135802505339063) (lf 8265042150715703230492) (lf 135802505339063) (lf 135802505339063)) (node (lf 123709622509781) (lf 1117018059967332410) (lf 123709622509781) (lf 123709622509781)) (node (lf 3178765) (lf 138002265882694) (lf 3178765) (lf 3178765))) (node (node (lf 50029859676187) (lf 125351037190155) (lf 882802288686039088) (lf 50029859676187)) (node (lf 5570617411) (lf 7114014760) (lf 5570617411) (lf 5570617411)) (node (lf 53332690018385) (lf 954875278302806092) (lf 53332690018385) (lf 53332690018385)) (node (lf 3408193) (lf 7453232278088559411208) (lf 3408193) (lf 3408193))) (node (node (lf 6644097059) (lf 12214550582) (lf 6644097059) (lf 6644097059)) (node (lf 99739700883462732043010058) (lf 9150485875051465343020) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 13355938164705535475786) (lf 666607519493423112) (lf 13355938164705535475786) (lf 13355938164705535475786)) (node (lf 3539307) (lf 8191048000041778364428) (lf 3539307) (lf 3539307)))) (node (node (node (lf 9740061023700435124228) (lf 954848891969896476) (lf 882787995034877974) (lf 9740061023700435124228)) (node (lf 16040452267) (lf 1008892084880736284) (lf 16040452267) (lf 16040452267)) (node (lf 102762974708232082422267924) (lf 9150593966940080570422) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (node (lf 141303956054201) (lf 138001058676774) (lf 141303956054201) (lf 141303956054201))) (node (node (lf 5435957261) (lf 125353654517818) (lf 1071978764487606308) (lf 5435957261)) (node (lf 33539064422427) (lf 9150539909450900865052) (lf 33539064422427) (lf 33539064422427)) (node (lf 52233044189211) (lf 8412670166292385923136) (lf 52233044189211) (lf 52233044189211)) (node (lf 3227927) (lf 630578717038575624) (lf 3227927) (lf 3227927))) (node (node (lf 10478164998020038606868) (lf 10469310492) (lf 107764488208452) (lf 10478164998020038606868)) (node (lf 97926681079912863791333380) (lf 1035940071326973992) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 15504023779) (lf 963886874530332756) (lf 15504023779) (lf 15504023779)) (node (lf 3162443) (lf 855785093397463048) (lf 3162443) (lf 3162443))) (node (node (lf 88859811084653856798556166) (lf 16643981370) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 44535388872717) (lf 963864884297777196) (lf 44535388872717) (lf 44535388872717)) (node (lf 15906676909) (lf 1130534357481406472) (lf 15906676909) (lf 15906676909)) (node (lf 3506553) (lf 7010555458514021908492) (lf 3506553) (lf 3506553))))) (node (node (node (node (lf 77978150488493595035746308) (lf 112159246352395) (lf 1071933684510752780) (lf 77978150488493595035746308)) (node (lf 90068884532267570048622602) (lf 116561923440716) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 7449747535) (lf 100061598400566) (lf 7449747535) (lf 7449747535)) (node (lf 974899) (lf 137998641971220) (lf 974899) (lf 974899))) (node (node (lf 80999653353768227677749252) (lf 112159246352424) (lf 882806692369694746) (lf 80999653353768227677749252)) (node (lf 1466419) (lf 7527091322972686172188) (lf 1466419) (lf 1466419)) (node (lf 52232641372183) (lf 109958276907066) (lf 52232641372183) (lf 52232641372183)) (node (lf 210014640521278) (lf 138000521019440) (lf 210014640521278) (lf 210014640521278))) (node (node (lf 10403111059) (lf 1026930675263766600) (lf 91264834388006) (lf 10403111059)) (node (lf 34638576148511) (lf 900814488306286632) (lf 34638576148511) (lf 34638576148511)) (node (lf 6241820701) (lf 8265060189303468556360) (lf 6241820701) (lf 6241820701)) (node (lf 3326247) (lf 8191020976244990836744) (lf 3326247) (lf 3326247))) (node (node (lf 1302683) (lf 13690830888) (lf 8781623061066245931070) (lf 1302683)) (node (lf 56630151028807) (lf 7822239236948668891180) (lf 56630151028807) (lf 56630151028807)) (node (lf 65428391780423) (lf 8412724221582542372950) (lf 65428391780423) (lf 65428391780423)) (node (lf 3359067) (lf 74772159971336) (lf 3359067) (lf 3359067)))) (node (node (node (lf 7158066364012550996100) (lf 13422878792) (lf 81369229738004) (lf 7158066364012550996100)) (node (lf 26941055082509) (lf 123159664394326) (lf 26941055082509) (lf 26941055082509)) (node (lf 53331750363153) (lf 7822320307239519846454) (lf 53331750363153) (lf 53331750363153)) (node (lf 991349) (lf 1130534358420930582) (lf 991349) (lf 991349))) (node (node (lf 385041) (lf 864785690750451723) (lf 91264163037220) (lf 385041)) (node (lf 34638307581975) (lf 1116978477548388380) (lf 34638307581975) (lf 34638307581975)) (node (lf 53332287348821) (lf 1117010363385823290) (lf 53332287348821) (lf 53332287348821)) (node (lf 3326211) (lf 1130514569895690302) (lf 3326211) (lf 3326211))) (node (node (lf 1237015) (lf 1008922874092453972) (lf 8781505956480817807402) (lf 1237015)) (node (lf 12953575609) (lf 100061598367784) (lf 12953575609) (lf 12953575609)) (node (lf 6376087631) (lf 109958277054536) (lf 6376087631) (lf 6376087631)) (node (lf 3408183) (lf 792708304429416456) (lf 3408183) (lf 3408183))) (node (node (lf 15101075601) (lf 11543461932) (lf 1071967769371213898) (lf 15101075601)) (node (lf 48933166948361) (lf 7896071249239915102252) (lf 48933166948361) (lf 48933166948361)) (node (lf 16711999689) (lf 1117018059967381604) (lf 16711999689) (lf 16711999689)) (node (lf 3457381) (lf 6272568601973985820684) (lf 3457381) (lf 3457381)))) (node (node (node (lf 13221601413) (lf 1106026) (lf 8191102048734865047574) (lf 13221601413)) (node (lf 3154468903) (lf 136354743648356) (lf 3154468903) (lf 3154468903)) (node (lf 14295916691) (lf 9150539923744552026166) (lf 14295916691) (lf 14295916691)) (node (lf 16577781975) (lf 138000118136868) (lf 16577781975) (lf 16577781975))) (node (node (lf 1433739) (lf 100064886997046) (lf 118759604551716) (lf 1433739)) (node (lf 105015642742935) (lf 7896125283639350624284) (lf 105015642742935) (lf 105015642742935)) (node (lf 136904298930391) (lf 900825484630753344) (lf 136904298930391) (lf 136904298930391)) (node (lf 3326221) (lf 138004682096710) (lf 3326221) (lf 3326221))) (node (node (lf 50031738740763) (lf 9329000538) (lf 972874282441424944) (lf 50031738740763)) (node (lf 15235326147) (lf 954868679756480552) (lf 15235326147) (lf 15235326147)) (node (lf 1585320401457315920) (lf 1026932871938129996) (lf 1585320401457315920) (lf 1585320401457315920)) (node (lf 3522881) (lf 8781397851398063046664) (lf 3522881) (lf 3522881))) (node (node (lf 12013854883) (lf 12214681654) (lf 12013854883) (lf 12013854883)) (node (lf 113813212455107) (lf 8265060173910305767468) (lf 113813212455107) (lf 113813212455107)) (node (lf 13355938164155175485482) (lf 137997836386312) (lf 13355938164155175485482) (lf 13355938164155175485482)) (node (lf 3342703) (lf 972854491231846412) (lf 3342703) (lf 3342703)))) (node (node (node (lf 79174032212100) (lf 963856087935844363) (lf 972859988790263830) (lf 79174032212100)) (node (lf 1450033) (lf 1116978477548240924) (lf 1450033) (lf 1450033)) (node (lf 119311307530389) (lf 1035927976967716918) (lf 119311307530389) (lf 119311307530389)) (node (lf 893021) (lf 1130514568285077542) (lf 893021) (lf 893021))) (node (node (lf 9731940489) (lf 7114014731) (lf 828759099599880230) (lf 9731940489)) (node (lf 11584834534455804051482) (lf 963856089278496796) (lf 11584834534455804051482) (lf 11584834534455804051482)) (node (lf 52232909840411) (lf 963875879414054976) (lf 52232909840411) (lf 52232909840411)) (node (lf 3162395) (lf 7231754255613330292744) (lf 3162395) (lf 3162395))) (node (node (lf 10537361549) (lf 105563585773596) (lf 122058139484230) (lf 10537361549)) (node (lf 125908377182403) (lf 116554273030184) (lf 125908377182403) (lf 125908377182403)) (node (lf 15504007331) (lf 1008922871206723668) (lf 15504007331) (lf 15504007331)) (node (lf 3457357) (lf 101164197216264) (lf 3457357) (lf 3457357))) (node (node (lf 819750800901554310) (lf 117660629778496) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 100344827939109294114897932) (lf 1035922479141044268) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 7449960527) (lf 1130494775330652172) (lf 7449960527) (lf 7449960527)) (node (lf 3375485) (lf 7969786150348663422988) (lf 3375485) (lf 3375485))))) (node (node (node (node (lf 1335429) (lf 1105960) (lf 81368558370836) (lf 1335429)) (node (lf 95669055742090) (lf 125358016593996) (lf 95669055742090) (lf 95669055742090)) (node (lf 6375989319) (lf 100062672142390) (lf 6375989319) (lf 6375989319)) (node (lf 13651122103079349665842) (lf 1130534358286712852) (lf 13651122103079349665842) (lf 13651122103079349665842))) (node (node (lf 112710479126669) (lf 9328869416) (lf 7453340374375221149722) (lf 112710479126669)) (node (lf 1466531) (lf 8412535038512355262492) (lf 1466531) (lf 1466531)) (node (lf 119311441748119) (lf 1026932871938015290) (lf 119311441748119) (lf 119311441748119)) (node (lf 17249018049) (lf 1130534360165761072) (lf 17249018049) (lf 17249018049))) (node (node (lf 7748434236364146507923) (lf 1117002668079775816) (lf 8191327237512327004198) (lf 7748434236364146507923)) (node (lf 105565935550638) (lf 94564040146984) (lf 105565935550638) (lf 105565935550638)) (node (lf 15101304989) (lf 7896161336625625464904) (lf 15101304989) (lf 15101304989)) (node (lf 3309867) (lf 6493929528659879837704) (lf 3309867) (lf 3309867))) (node (node (lf 10671579287) (lf 15033172008) (lf 999906875724578884) (lf 10671579287)) (node (lf 98531217821732469624815622) (lf 900814488306401324) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 13208400242012121219142) (lf 1035951066443415642) (lf 13208400242012121219142) (lf 13208400242012121219142)) (node (lf 3490139) (lf 909801896888844296) (lf 3490139) (lf 3490139)))) (node (node (node (lf 2483101701) (lf 14228185172) (lf 972858889278717972) (lf 2483101701)) (node (lf 90673421238059478307602444) (lf 136353804124246) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 12396644407632502292496) (lf 8412616117599299239990) (lf 12396644407632502292496) (lf 12396644407632502292496)) (node (lf 991351) (lf 1130496975293464602) (lf 991351) (lf 991351))) (node (node (lf 647179) (lf 900814492802809900) (lf 909820588183601188) (lf 647179)) (node (lf 11437512784544503578662) (lf 864776896402423836) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 66526963769431) (lf 7114276922) (lf 66526963769431) (lf 66526963769431)) (node (lf 3547567) (lf 999903578733396030) (lf 3547567) (lf 3547567))) (node (node (lf 118209782145171) (lf 1117009265149542484) (lf 882806693846089776) (lf 118209782145171)) (node (lf 17248559289) (lf 1116992771199516712) (lf 17248559289) (lf 17248559289)) (node (lf 123160269340878) (lf 1008916274808094792) (lf 123160269340878) (lf 123160269340878)) (node (lf 3391803) (lf 74771488604168) (lf 3391803) (lf 3391803))) (node (node (lf 1008911880251736208) (lf 11543593004) (lf 999917870841004112) (lf 1008911880251736208)) (node (lf 119310502109321) (lf 8486367059599694495788) (lf 119310502109321) (lf 119310502109321)) (node (lf 2040009) (lf 138000118751274) (lf 2040009) (lf 2040009)) (node (lf 3424615) (lf 6272586616372495335436) (lf 3424615) (lf 3424615)))) (node (node (node (lf 188423) (lf 16644137080) (lf 792716003158392854) (lf 188423)) (node (lf 7449468967) (lf 774704900767809564) (lf 7449468967) (lf 7449468967)) (node (lf 1744981) (lf 9150548930943806783542) (lf 1744981) (lf 1744981)) (node (lf 2039929) (lf 138001863180324) (lf 2039929) (lf 2039929))) (node (node (lf 1695879) (lf 100064887128118) (lf 107756837699620) (lf 1695879)) (node (lf 9076626847213796245654) (lf 918820093004709916) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 136903762026697) (lf 918839883140268096) (lf 136903762026697) (lf 136903762026697)) (node (lf 3260687) (lf 138003205521488) (lf 3260687) (lf 3260687))) (node (node (lf 85232590957989897410068490) (lf 123154631311456) (lf 8781650074967428808752) (lf 85232590957989897410068490)) (node (lf 1613893) (lf 954873077803057192) (lf 1613893) (lf 1613893)) (node (lf 15101321433) (lf 8412724216084984234060) (lf 15101321433) (lf 15101321433)) (node (lf 3227973) (lf 8781415865796572561416) (lf 3227973) (lf 3227973))) (node (node (lf 1017911383730471075) (lf 13690830906) (lf 1017911383730471075) (lf 1017911383730471075)) (node (lf 113263322349706) (lf 9150503889449974857772) (lf 113263322349706) (lf 113263322349706)) (node (lf 7315742765) (lf 138001058430984) (lf 7315742765) (lf 7315742765)) (node (lf 3424627) (lf 828755799320117260) (lf 3424627) (lf 3424627)))) (node (node (node (lf 1138699) (lf 1008892087766876188) (lf 765696601867190298) (lf 1138699)) (node (lf 35737416572945) (lf 7379472334386467536924) (lf 35737416572945) (lf 35737416572945)) (node (lf 121510599237781) (lf 963875879145439290) (lf 121510599237781) (lf 121510599237781)) (node (lf 2105595) (lf 1130500274902138922) (lf 2105595) (lf 2105595))) (node (node (lf 11879456905) (lf 963875879145439243) (lf 882806693175001126) (lf 11879456905)) (node (lf 4362575931) (lf 1035913683048022044) (lf 4362575931) (lf 4362575931)) (node (lf 12765570287955624935450) (lf 1035933474257322048) (lf 12765570287955624935450) (lf 12765570287955624935450)) (node (lf 3391773) (lf 7969624018563054534664) (lf 3391773) (lf 3391773))) (node (node (lf 10537312397) (lf 117658213859356) (lf 122058139484240) (lf 10537312397)) (node (lf 125908377215173) (lf 1117010363385823272) (lf 125908377215173) (lf 125908377215173)) (node (lf 59930162274341) (lf 1117009263874228308) (lf 59930162274341) (lf 59930162274341)) (node (lf 3244369) (lf 7231979435594699227144) (lf 3244369) (lf 3244369))) (node (node (lf 26940786663461) (lf 126456722931776) (lf 26940786663461) (lf 26940786663461)) (node (lf 121509793800333) (lf 1008900881645305900) (lf 121509793800333) (lf 121509793800333)) (node (lf 16040911055) (lf 1130511268005314572) (lf 16040911055) (lf 16040911055)) (node (lf 3473789) (lf 101164465651724) (lf 3473789) (lf 3473789)))))) (node (node (node (node (node (lf 286725) (lf 3408255) (lf 882782498147827724) (lf 286725)) (node (lf 58827026571307) (lf 117661166649416) (lf 58827026571307) (lf 58827026571307)) (node (lf 1062970472097464460) (lf 9150620983040286703660) (lf 1062970472097464460) (lf 1062970472097464460)) (node (lf 1941681) (lf 1130525561656688652) (lf 1941681) (lf 1941681))) (node (node (lf 1155211) (lf 94567060045864) (lf 6494019610548032061466) (lf 1155211)) (node (lf 11215908654132547092496) (lf 8264916049926136627228) (lf 11215908654132547092496) (lf 11215908654132547092496)) (node (lf 972894631594852500) (lf 105560230330426) (lf 972894631594852500) (lf 972894631594852500)) (node (lf 1941725) (lf 1130514568553513002) (lf 1941725) (lf 1941725))) (node (node (lf 1812127763) (lf 918844284206678088) (lf 999900283486847014) (lf 1812127763)) (node (lf 4094009373) (lf 1008892085552283676) (lf 4094009373) (lf 4094009373)) (node (lf 6241869909) (lf 8486529200181396406336) (lf 6241869909) (lf 6241869909)) (node (lf 3195173) (lf 828743704423596040) (lf 3195173) (lf 3195173))) (node (node (lf 1302559) (lf 10469851164) (lf 7969876249829001691198) (lf 1302559)) (node (lf 125908377182341) (lf 1117015860944044072) (lf 125908377182341) (lf 125908377182341)) (node (lf 13134604257418382180388) (lf 8486529211176512684116) (lf 13134604257418382180388) (lf 13134604257418382180388)) (node (lf 3424597) (lf 882780298453483528) (lf 3424597) (lf 3424597)))) (node (node (node (lf 1597575) (lf 12214919222) (lf 792714902975676436) (lf 1597575)) (node (lf 33538393350187) (lf 14227816532) (lf 33538393350187) (lf 33538393350187)) (node (lf 16040845519) (lf 7896071254737473241142) (lf 16040845519) (lf 16040845519)) (node (lf 2056419) (lf 1130500273559961622) (lf 2056419) (lf 2056419))) (node (node (lf 6346382602072256233604) (lf 9329000488) (lf 882790194729222170) (lf 6346382602072256233604)) (node (lf 1507506) (lf 918820090991296540) (lf 1507506) (lf 1507506)) (node (lf 1108007568621101266) (lf 116554273030202) (lf 1108007568621101266) (lf 1108007568621101266)) (node (lf 3187075) (lf 16845832272) (lf 3187075) (lf 3187075))) (node (node (lf 10537312403) (lf 1026932874287022156) (lf 909828291207708714) (lf 10537312403)) (node (lf 1581121) (lf 1116987273641295912) (lf 1581121) (lf 1581121)) (node (lf 1826911) (lf 9150539933640156676168) (lf 1826911) (lf 1826911)) (node (lf 3522861) (lf 7969669054559328321544) (lf 3522861) (lf 3522861))) (node (node (lf 14966841503) (lf 100067101294636) (lf 972888576092618822) (lf 14966841503)) (node (lf 48933166964805) (lf 1026915279751823404) (lf 48933166964805) (lf 48933166964805)) (node (lf 16040911015) (lf 1117018059967332442) (lf 16040911015) (lf 16040911015)) (node (lf 3408225) (lf 1071931485487497224) (lf 3408225) (lf 3408225)))) (node (node (node (lf 2483200005) (lf 1138778) (lf 7010456384819777716246) (lf 2483200005)) (node (lf 129753983303820) (lf 16643981402) (lf 129753983303820) (lf 129753983303820)) (node (lf 6107603027) (lf 8486421108292781178934) (lf 6107603027) (lf 6107603027)) (node (lf 974935) (lf 137999044624410) (lf 974935) (lf 974935))) (node (node (lf 81605370723245044590002182) (lf 1116987274916986924) (lf 96761721258020) (lf 81605370723245044590002182)) (node (lf 101717107957911) (lf 7527172387765978988572) (lf 101717107957911) (lf 101717107957911)) (node (lf 66526963769417) (lf 1117015860944044090) (lf 66526963769417) (lf 66526963769417)) (node (lf 3260681) (lf 1130522266879852612) (lf 3260681) (lf 3260681))) (node (node (lf 7896026205551422750854) (lf 1117010364392734806) (lf 855780690921766960) (lf 7896026205551422750854)) (node (lf 5033730115) (lf 6040272936) (lf 5033730115) (lf 5033730115)) (node (lf 122609909481630) (lf 8265096220299510841420) (lf 122609909481630) (lf 122609909481630)) (node (lf 3277119) (lf 828753600028393480) (lf 3277119) (lf 3277119))) (node (node (lf 2885984291) (lf 112162400469046) (lf 2885984291) (lf 2885984291)) (node (lf 58829979623499) (lf 8412616112101741101100) (lf 58829979623499) (lf 58829979623499)) (node (lf 61030076801099) (lf 138003608412254) (lf 61030076801099) (lf 61030076801099)) (node (lf 3441003) (lf 693631313126834188) (lf 3441003) (lf 3441003)))) (node (node (node (lf 1368199) (lf 85765799510027) (lf 855766397270605846) (lf 1368199)) (node (lf 16040468655) (lf 918820090991149084) (lf 16040468655) (lf 16040468655)) (node (lf 48933972254741) (lf 1116992771199811638) (lf 48933972254741) (lf 48933972254741)) (node (lf 16712130777) (lf 138004682096676) (lf 16712130777) (lf 16712130777))) (node (node (lf 1187857) (lf 6040272907) (lf 118753162035236) (lf 1187857)) (node (lf 16711688377) (lf 8412670146501176623132) (lf 16711688377) (lf 16711688377)) (node (lf 1117012018962530504) (lf 7896161332227578953792) (lf 1117012018962530504) (lf 1117012018962530504)) (node (lf 3227925) (lf 5460866824533992112136) (lf 3227925) (lf 3227925))) (node (node (lf 1286173) (lf 1117018061242564708) (lf 999903583229689918) (lf 1286173)) (node (lf 55531042086981) (lf 112156226453544) (lf 55531042086981) (lf 55531042086981)) (node (lf 6913040483) (lf 1026932872340865100) (lf 6913040483) (lf 6913040483)) (node (lf 3293511) (lf 792708306576998408) (lf 3293511) (lf 3293511))) (node (node (lf 1368103) (lf 15301640250) (lf 1368103) (lf 1368103)) (node (lf 51132458688581) (lf 8486457131592242069548) (lf 51132458688581) (lf 51132458688581)) (node (lf 1941709) (lf 137997836746760) (lf 1941709) (lf 1941709)) (node (lf 3424633) (lf 8191120057635816423436) (lf 3424633) (lf 3424633))))) (node (node (node (node (lf 286739) (lf 3539327) (lf 972854491232124940) (lf 286739)) (node (lf 58827831861283) (lf 126457259802696) (lf 58827831861283) (lf 58827831861283)) (node (lf 5436465227) (lf 918834384642457654) (lf 5436465227) (lf 5436465227)) (node (lf 958515) (lf 1130496974890811412) (lf 958515) (lf 958515))) (node (node (lf 1155085) (lf 3892641803) (lf 7969759136447480545306) (lf 1155085)) (node (lf 11879686289) (lf 9150359765465805717532) (lf 11879686289) (lf 11879686289)) (node (lf 52232775721031) (lf 1008916274136809530) (lf 52232775721031) (lf 52232775721031)) (node (lf 7449862207) (lf 1130534359763107882) (lf 7449862207) (lf 7449862207))) (node (node (lf 10403094675) (lf 963880280480464968) (lf 882796791127900198) (lf 10403094675)) (node (lf 4362592311) (lf 819749693805658152) (lf 4362592311) (lf 4362592311)) (node (lf 6510321741) (lf 7822338331533634011208) (lf 6510321741) (lf 6510321741)) (node (lf 3227943) (lf 7453151213295266594824) (lf 3227943) (lf 3227943))) (node (node (lf 4228112407) (lf 475176) (lf 999903577189695550) (lf 4228112407)) (node (lf 8412670170696942895236) (lf 7084369473998944649260) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 129757741859012) (lf 1026938369496268886) (lf 129757741859012) (lf 129757741859012)) (node (lf 3178841) (lf 8191237149027105013768) (lf 3178841) (lf 3178841)))) (node (node (node (lf 1335443) (lf 1138746) (lf 882786895523250196) (lf 1335443)) (node (lf 24741897609229) (lf 14227947604) (lf 24741897609229) (lf 24741897609229)) (node (lf 53331750395977) (lf 8486367065097252634678) (lf 53331750395977) (lf 53331750395977)) (node (lf 1859763) (lf 1130514567211335702) (lf 1859763) (lf 1859763))) (node (node (lf 7527046286980775231620) (lf 94561892663303) (lf 765703198936973348) (lf 7527046286980775231620)) (node (lf 1499191) (lf 1026906483658801180) (lf 1499191) (lf 1499191)) (node (lf 1108007568621101206) (lf 116555346772026) (lf 1108007568621101206) (lf 1108007568621101206)) (node (lf 3260675) (lf 1130511271360757822) (lf 3260675) (lf 3260675))) (node (node (lf 14295474325) (lf 963886877550231636) (lf 7453340383171314171946) (lf 14295474325)) (node (lf 175926223028272) (lf 918834384642424872) (lf 175926223028272) (lf 175926223028272)) (node (lf 6510338127) (lf 9150548940839411433544) (lf 6510338127) (lf 6510338127)) (node (lf 3309873) (lf 8191047997842755108872) (lf 3309873) (lf 3309873))) (node (node (lf 12953297041) (lf 112161729380396) (lf 999917870841004102) (lf 12953297041)) (node (lf 48933166964745) (lf 7379562415175108132908) (lf 48933166964745) (lf 48933166964745)) (node (lf 15504023753) (lf 1026943867457142880) (lf 15504023753) (lf 15504023753)) (node (lf 3375461) (lf 666609715362562060) (lf 3375461) (lf 3375461)))) (node (node (node (lf 10000343173) (lf 15301927012) (lf 82468741087254) (lf 10000343173)) (node (lf 3288719399) (lf 136354475212896) (lf 3288719399) (lf 3288719399)) (node (lf 102157552558725185994768402) (lf 8412670160794827784246) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (node (lf 16712130791) (lf 1130525562596212762) (lf 16712130791) (lf 16712130791))) (node (node (lf 1433745) (lf 900819990092513334) (lf 107764488110116) (lf 1433745)) (node (lf 101717107859607) (lf 8412616103305648078876) (lf 101717107859607) (lf 101717107859607)) (node (lf 119311441764553) (lf 126450951569466) (lf 119311441764553) (lf 119311441764553)) (node (lf 3195149) (lf 16844980294) (lf 3195149) (lf 3195149))) (node (node (lf 50029725442067) (lf 125353654517850) (lf 882802289357127728) (lf 50029725442067)) (node (lf 6644359235) (lf 136347495383080) (lf 6644359235) (lf 6644359235)) (node (lf 12986944728738600517712) (lf 9150539935839179931724) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 3440961) (lf 747672310303211528) (lf 3440961) (lf 3440961))) (node (node (lf 3422904355) (lf 123157516910646) (lf 3422904355) (lf 3422904355)) (node (lf 99740291179273090748661770) (lf 7822338316140471222316) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 13355938164705535475754) (lf 1130484879457419272) (lf 13355938164705535475754) (lf 13355938164705535475754)) (node (lf 3211631) (lf 8781343810401557757964) (lf 3211631) (lf 3211631)))) (node (node (node (lf 9740205138888510980100) (lf 954848888546885643) (lf 882787995705966614) (lf 9740205138888510980100)) (node (lf 12819226791) (lf 1026906483658653724) (lf 12819226791) (lf 12819226791)) (node (lf 102762974726246480931749908) (lf 8486529194683838267446) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 16711884985) (lf 1130507971215212582) (lf 16711884985) (lf 16711884985))) (node (node (lf 3288473609) (lf 126452897726522) (lf 6494019617145101828134) (lf 3288473609)) (node (lf 34638576115739) (lf 963856088204754972) (lf 34638576115739) (lf 34638576115739)) (node (lf 51133398278171) (lf 8486457142587358347328) (lf 51133398278171) (lf 51133398278171)) (node (lf 3277079) (lf 6272523563778688778248) (lf 3277079) (lf 3277079))) (node (node (lf 10478164998020038606860) (lf 94568469331996) (lf 972885284000301124) (lf 10478164998020038606860)) (node (lf 117111478853827) (lf 112157300195368) (lf 117111478853827) (lf 117111478853827)) (node (lf 15369789635) (lf 8265105231896812109908) (lf 15369789635) (lf 15369789635)) (node (lf 3195211) (lf 882806691161735176) (lf 3195211) (lf 3195211))) (node (node (lf 88859811120685952419553286) (lf 109964048269376) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 100344827939109294114947140) (lf 963864885371519020) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 15906480301) (lf 1130485979237498892) (lf 15906480301) (lf 15906480301)) (node (lf 3539321) (lf 7231916387398939181068) (lf 3539321) (lf 3539321))))) (node (node (node (node (lf 1106053) (lf 117656804573195) (lf 8191327223218675843084) (lf 1106053)) (node (lf 90068884532267569981440010) (lf 117661435084876) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 5302214727) (lf 1008906378532044854) (lf 5302214727) (lf 5302214727)) (node (lf 811091) (lf 1130514567077117972) (lf 811091) (lf 811091))) (node (node (lf 81000833945388945089052676) (lf 116557561364520) (lf 909828290133966874) (lf 81000833945388945089052676)) (node (lf 3959873587) (lf 7822239228152575868956) (lf 3959873587) (lf 3959873587)) (node (lf 65426780905495) (lf 1117002666804314170) (lf 65426780905495) (lf 65426780905495)) (node (lf 210014103650366) (lf 1130514568956166192) (lf 210014103650366) (lf 210014103650366))) (node (node (lf 12013723795) (lf 1035937874518523976) (lf 972868784883286054) (lf 12013723795)) (node (lf 4228341815) (lf 918828887084204072) (lf 4228341815) (lf 4228341815)) (node (lf 6241755165) (lf 8412634141893413404744) (lf 6241755165) (lf 6241755165)) (node (lf 3162411) (lf 8781316786604770230280) (lf 3162411) (lf 3162411))) (node (node (lf 1302679) (lf 14227767336) (lf 909834881834991684) (lf 1302679)) (node (lf 56630687899719) (lf 8412535047308448284716) (lf 56630687899719) (lf 56630687899719)) (node (lf 65428391780391) (lf 9150593984532266614870) (lf 65428391780391) (lf 65428391780391)) (node (lf 3391835) (lf 972852292208869384) (lf 3391835) (lf 3391835)))) (node (node (node (lf 1089541) (lf 13422911560) (lf 972858889278636052) (lf 1089541)) (node (lf 59926672416805) (lf 125358687682646) (lf 59926672416805) (lf 59926672416805)) (node (lf 12396644407632502292552) (lf 7896107283534492270646) (lf 12396644407632502292552) (lf 12396644407632502292552)) (node (lf 958565) (lf 137999044345882) (lf 958565) (lf 958565))) (node (node (lf 647185) (lf 864785695783780396) (lf 972868784883023908) (lf 647185)) (node (lf 65425170161703) (lf 7379562406379015110684) (lf 65425170161703) (lf 65425170161703)) (node (lf 48934106603593) (lf 123151745499194) (lf 48934106603593) (lf 48934106603593)) (node (lf 3350935) (lf 104461457031230) (lf 3350935) (lf 3350935))) (node (node (lf 10256632915856606773254) (lf 1026937272601968724) (lf 882798990151155754) (lf 10256632915856606773254)) (node (lf 12953575601) (lf 1008906378532012072) (lf 12953575601) (lf 12953575601)) (node (lf 6376087583) (lf 1117002666804461640) (lf 6376087583) (lf 6376087583)) (node (lf 3424567) (lf 101164196855816) (lf 3424567) (lf 3424567))) (node (node (lf 105563720745104) (lf 123156845821996) (lf 8191327257303536304202) (lf 105563720745104)) (node (lf 48933703852041) (lf 864785692495446060) (lf 48933703852041) (lf 48933703852041)) (node (lf 2040037) (lf 137999045009434) (lf 2040037) (lf 2040037)) (node (lf 3506533) (lf 675616915288408076) (lf 3506533) (lf 3506533)))) (node (node (node (lf 13221666949) (lf 16643981319) (lf 828755799991205910) (lf 13221666949)) (node (lf 4228243499) (lf 15435907174) (lf 4228243499) (lf 4228243499)) (node (lf 14430134467) (lf 963870381855916086) (lf 14430134467) (lf 14430134467)) (node (lf 16577781943) (lf 138000520839204) (lf 16577781943) (lf 16577781943))) (node (node (lf 1695883) (lf 1008906381149601846) (lf 104458973855780) (lf 1695883)) (node (lf 7010591510958326464662) (lf 918820091930968092) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 136903762043081) (lf 8265042170506912530496) (lf 136903762043081) (lf 136903762043081)) (node (lf 3162383) (lf 138002265931850) (lf 3162383) (lf 3162383))) (node (node (lf 50031738707987) (lf 136348770959450) (lf 972874282441506864) (lf 50031738707987)) (node (lf 14161633475) (lf 105559156588584) (lf 14161633475) (lf 14161633475)) (node (lf 1585320401323098192) (lf 1035940071327088716) (lf 1585320401323098192) (lf 1585320401323098192)) (node (lf 3547567) (lf 6494019600652427411464) (lf 3547567) (lf 3547567))) (node (node (lf 15235080355) (lf 136351656640566) (lf 15235080355) (lf 15235080355)) (node (lf 927853687049044106) (lf 8412634126500250615852) (lf 927853687049044106) (lf 927853687049044106)) (node (lf 1941613) (lf 1130494775062216712) (lf 1941613) (lf 1941613)) (node (lf 3482023) (lf 6272640659568023879692) (lf 3482023) (lf 3482023)))) (node (node (node (lf 900799099506311300) (lf 85767946993675) (lf 972859988790345750) (lf 900799099506311300)) (node (lf 26941189365801) (lf 6715389547731715719196) (lf 26941189365801) (lf 26941189365801)) (node (lf 121510330785941) (lf 900825483422728250) (lf 121510330785941) (lf 121510330785941)) (node (lf 892989) (lf 137999850012710) (lf 892989) (lf 892989))) (node (node (lf 1187981) (lf 9329000506) (lf 792724798580326438) (lf 1187981)) (node (lf 11584834534455803985946) (lf 9150548916650155622428) (lf 11584834534455803985946) (lf 11584834534455803985946)) (node (lf 50033349713947) (lf 963875880487796800) (lf 50033349713947) (lf 50033349713947)) (node (lf 3195163) (lf 630578719320277000) (lf 3195163) (lf 3195163))) (node (node (lf 14832345243) (lf 109961632350236) (lf 111063023091786) (lf 14832345243)) (node (lf 117111747322053) (lf 1008922871206674472) (lf 117111747322053) (lf 117111747322053)) (node (lf 1035953273856082082) (lf 1026937269984641108) (lf 1035953273856082082) (lf 1035953273856082082)) (node (lf 3490125) (lf 972878683709308936) (lf 3490125) (lf 3490125))) (node (node (lf 1035923583015338118) (lf 12885639232) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 130305886871749) (lf 94565114265644) (lf 130305886871749) (lf 130305886871749)) (node (lf 7449927759) (lf 1130496974353940492) (lf 7449927759) (lf 7449927759)) (node (lf 3391869) (lf 855785093665898508) (lf 3391869) (lf 3391869))))) (node (node (node (node (lf 1597573) (lf 327691) (lf 81369229459476) (lf 1597573)) (node (lf 94569476931722) (lf 126457528238156) (lf 94569476931722) (lf 94569476931722)) (node (lf 7449731143) (lf 1116992771199549494) (lf 7449731143) (lf 7449731143)) (node (lf 2056439) (lf 1130488178931875862) (lf 2056439) (lf 2056439))) (node (node (lf 112711552868493) (lf 123154362794024) (lf 7969849208440028119066) (lf 112711552868493)) (node (lf 1466515) (lf 819740901202378780) (lf 1466515) (lf 1466515)) (node (lf 135804653084887) (lf 1035940071326974010) (lf 135804653084887) (lf 135804653084887)) (node (lf 2105569) (lf 138001461477438) (lf 2105569) (lf 2105569))) (node (node (lf 1220629) (lf 954875280517398604) (lf 8781623047872106397734) (lf 1220629)) (node (lf 105565935550622) (lf 1008900880973791272) (lf 105565935550622) (lf 105565935550622)) (node (lf 14832804045) (lf 954873078205808712) (lf 14832804045) (lf 14832804045)) (node (lf 3326251) (lf 828744803935240200) (lf 3326251) (lf 3326251))) (node (node (lf 12819095707) (lf 15301640232) (lf 1071964470836248644) (lf 12819095707)) (node (lf 98531217821735768226848774) (lf 918828887084318764) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 13208400242012121219110) (lf 123152416637018) (lf 13208400242012121219110) (lf 13208400242012121219110)) (node (lf 3539291) (lf 7969903241739952013320) (lf 3539291) (lf 3539291)))) (node (node (node (lf 4630585349) (lf 14228217940) (lf 999880487445594132) (lf 4630585349)) (node (lf 97318390292621) (lf 15033172058) (lf 97318390292621) (lf 97318390292621)) (node (lf 12396644407632502259728) (lf 9150485880549023481910) (lf 12396644407632502259728) (lf 12396644407632502259728)) (node (lf 8121147495) (lf 1130500273828397082) (lf 8121147495) (lf 8121147495))) (node (node (lf 647175) (lf 918828891312324652) (lf 972870983906312228) (lf 647175)) (node (lf 11437512784544503578646) (lf 8265006121918684200988) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 66526426882121) (lf 136347495645242) (lf 66526426882121) (lf 66526426882121)) (node (lf 3383707) (lf 1130525565012131902) (lf 3383707) (lf 3383707))) (node (node (lf 819742003734659206) (lf 117656804606038) (lf 101166881488944) (lf 819742003734659206)) (node (lf 17248559281) (lf 105557411708968) (lf 17248559281) (lf 17248559281)) (node (lf 1008928926440472734) (lf 9150593976835685220424) (lf 1008928926440472734) (lf 1008928926440472734)) (node (lf 3440955) (lf 74772159692808) (lf 3440955) (lf 3440955))) (node (node (lf 123158188507280) (lf 136350985551916) (lf 1071975465952673872) (lf 123158188507280)) (node (lf 13490495625) (lf 864785693569187884) (lf 13490495625) (lf 13490495625)) (node (lf 136354878750920) (lf 138001460928574) (lf 136354878750920) (lf 136354878750920)) (node (lf 3457383) (lf 6493947545257412608012) (lf 3457383) (lf 3457383)))) (node (node (node (lf 319495) (lf 85764591550475) (lf 855785094336987158) (lf 319495)) (node (lf 7449600047) (lf 819740897712603164) (lf 7449600047) (lf 7449600047)) (node (lf 48933972369477) (lf 1008906378532306998) (lf 48933972369477) (lf 48933972369477)) (node (lf 1693419988264583256) (lf 16844898340) (lf 1693419988264583256) (lf 1693419988264583256))) (node (node (lf 1433759) (lf 105557411708939) (lf 107757508788260) (lf 1433759)) (node (lf 9076653869361651826838) (lf 9150503880653881835548) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 136904298930377) (lf 8265060184905422045248) (lf 136904298930377) (lf 136904298930377)) (node (lf 3293455) (lf 138003608223824) (lf 3293455) (lf 3293455))) (node (node (lf 711654513434574986) (lf 1117015861950873696) (lf 104465953243198) (lf 711654513434574986)) (node (lf 55530505150531) (lf 109957203165224) (lf 55530505150531) (lf 55530505150531)) (node (lf 17248821471) (lf 8486511192379956658252) (lf 17248821471) (lf 17248821471)) (node (lf 3162439) (lf 828759097586614280) (lf 3162439) (lf 3162439))) (node (node (lf 24741763391493) (lf 14227767354) (lf 24741763391493) (lf 24741763391493)) (node (lf 1679437) (lf 7896161321232462676012) (lf 1679437) (lf 1679437)) (node (lf 7315693645) (lf 1130507969201946632) (lf 7315693645) (lf 7315693645)) (node (lf 3506547) (lf 7010528436916257636364) (lf 3506547) (lf 3506547)))) (node (node (node (lf 106507) (lf 1026906483658555403) (lf 792718200034066458) (lf 106507)) (node (lf 91880723694654925561987088) (lf 7527046286976412385308) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (node (lf 119311307415701) (lf 105559156588602) (lf 119311307415701) (lf 119311307415701)) (node (lf 2056429) (lf 138001058709546) (lf 2056429) (lf 2056429))) (node (node (lf 1450129) (lf 105559156588555) (lf 101166210400294) (lf 1450129)) (node (lf 4094124077) (lf 85769021243420) (lf 4094124077) (lf 4094124077)) (node (lf 12765561280206010400794) (lf 105560230543424) (lf 12765561280206010400794) (lf 12765561280206010400794)) (node (lf 3440925) (lf 5534689829625983565832) (lf 3440925) (lf 3440925))) (node (node (lf 14832345237) (lf 10469720092) (lf 130854232637520) (lf 14832345237)) (node (lf 117111478853765) (lf 123151745499176) (lf 117111478853765) (lf 117111478853765)) (node (lf 13134604257418382426180) (lf 8412724220483030745172) (lf 13134604257418382426180) (lf 13134604257418382426180)) (node (lf 3342673) (lf 855758700689211400) (lf 3342673) (lf 3342673))) (node (node (lf 22542605918217) (lf 12885770304) (lf 22542605918217) (lf 22542605918217)) (node (lf 130305886822541) (lf 9150593961442522431532) (lf 130305886822541) (lf 130305886822541)) (node (lf 131407076245678) (lf 137998105100300) (lf 131407076245678) (lf 131407076245678)) (node (lf 3506557) (lf 999900281742016524) (lf 3506557) (lf 3506557)))))))
set_option maxRecDepth 524288 in
private def p34440 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x4c0e33d91e310054c068e587aea5ff160493dc61d24f61eba962d2c50e1d4bf636b87f10d994bee02a80aaa5f31a04026804f03094bde01c86b300e207b436080130d4e1d7c1cd52bb8836107c76646b78ed2031c35b86e08d671c2c38986a70d661b043b392baa5eb1ab4979c6db018d4bc606386d70db61a9c35686c10ec64aee95d8070a5df1f843b152eb834649d41908325064e0abc14287290d4e1b5c38580c703de4baa976c05f00c239ca975c1551c714ba62118546a5cf070c1105279a4f23aaa972c1c903d94b8e0be81b6a5c30d2c24a83a0a5bf00bc11052dd80be07ac92481c31cfa4b6e1358220a5b317241a584f507a54b5e3768136a5ab040408392911c794b4e0368005026d4b462068282a59f19fc33e860aa59b025413f86cf0fe61caa965c04f00e94b0e96180c6a593019c03a52c78dda4b163f086daa5871b74960d217026d0a0e06386df05061cbe359872ea57f4af472781911c3d4af60c4818d1c654aee004839aa57302040418e3ca56f03cc0778de6a56b021c0be926a8dd31fc4374526fa4de1b02959c4950275397672e8dd50752397a958c33305920c72756c2af064e4a9218fc31f252e3a7218fc31f0cfe09d4121826b24ee3ab2957c24f00be031c93986db064e1ab418e870f055e07aa956c2af06394aae0c48136a55309bc16e52a782ea4a52952c27f244207aa951d297253d4a863f986f6a53f19fc12451f187be0fe476a8ecb1dc201842088345074a4a6c77284230a86151c2a4848d23e14a763f8875ea5371044030818d018e1b5c36d86a70d5a1de43b184390a520e6294cc7f30db14a5e0cc8265066e0c8218fc31f1d59221e44386dea52b02240b052678c56187c032806705ba499a949c0cd05254a460cf91cea51f043409f528d80be080409b81eb0dde1f443885289826e01b4941c6e90fe21b0218fc31f24ef49dc171819906410c7e18f920f1d1e099474e82251ccd49f63f986e4863f066493e8ead05c60c7c192527d83320c8418fc31f04de099473d8e9d03fa399a93dc8050fb1483e045927c91130234907488783d61b9e3598712863f18a430f8b1d24f60c7c0d38ee50a6612c458d431f964a2c44445927d1d1e0834107831f137217642b48885110e222458e86e706124a0c18e8321055e033c13782651cf63a740f5870f0d5a1b6c94480c701d603bc7048ded2517013403a5289a4d20f2434b85cd250f201c942c7f90f894a0e7568327164a2c44445927d1d1e083444288890dce0ccc74e926da4da3b82940c2cb027d49fe38980c70d661b7a93ec26b04391b9e3738e51031238d493dcead24f30b2c93bc33506391b9e0c380b9016602240b0816502e6059c0ba81011c3a382402080950da21ab43738120a4eb022493a5249839207aa18fc31f24ce492293ac11502c949ce13f9271818e1ca4937c7f10dad49b6079827f0e521a9c36b80c708223b52935c053014d49a620e8ed4a4cf036406d8324a4930c7c932831d249237b44c58ead06663a741018e66a493492403a5265819a498e0678324863f498c18f866f1d59498e4df831f09660c2435c52498cfe189c028858e8d7318f434991cd23890c7e18f92490d723022924c67d0c3e492235cc31f0b723b8c5e685ad180e19142b5926310121ae43de859d07563b82931c3090d25497e340862924bd498607d8074a4bf0df424151cf8112059218fc309063d372631e91ce8d7f4734330431f8c7a1afa18ec31f01be0c7235fc69310061afc3f18dc90cc1497613985ff24b70384190525986ee1ce628f84828d7b1af439c525789a219c20ebc1d503ae18ca35dc6bb0fd905b60a8816ca4ab1f8c35f880324a718f434a478d8f1a1cea928c7e70d721d3c195524f85360aa2926c6532491492e329869924930b94338474b8d7e1d2a923c74b0d7e200c921524588a2134491f52438c921a52920c4510a4248fe09784848e672014399523d8a9e1e143fc87a6a47712ec1cb91b0a473179c34447dd8fba18723c3c7e90f0d48de3ce87ad0e811e564028794a46b1e543c6c8050fc5126624c8783100a1e32919c29105160392918c269043548be8e2854f245b1f9c3f487a8a457192418782bca453006c018838aa44f402411a9150a44b018c07e8074a4470a04910c70b0fe21ca290fc0cd01a2150a90ec0d101c206e290dc06301f601da000c009000a000420883ab09260e6409c92198eca485e3e886eea42b18dc2c392138cf61ecc3f487faa42302346f5920f88460f72906c6510a79482e33784eaa41303ec0cb81b6a40f109c07252058a36101a901c19b0a7d4806207843ca3ff03ec8fec06300e947ee07d8063077a01da8fcc10d026547de28d840a8383032c06c81bc8377070406681baa3eb018c8f9c3bf00f147c61cc843923df1d7c257c7f10ef112a62578623095115066f284f51bd514f62a080e10a7947b633d832b0fee1fe43a651eb8c5247a62918688a3cf14241e385db23cb13e433d879523c720143fa45d18bb60f1c2e851e18c6a19842c091df8fca1ec63fc87b0a3bb19ec39287d70ff9476e31491d98bde475e28d8688a3ab14241e384fea3a7141427d51d18c6a18f42d585f1239f198434991cd8fc6472e40288028cc718d4321866288ab114c22a8034a3930a5c18582fd05e5471e2828529089613e28e2c6350cbd) (ReplayFast.packedGroup 6 0x3ae40788413018e1b6c3f0870f03da16442ff8ec1279f166475853cd81c2034c1ee8eb10686125420e83a0a79704bc24453c98ff21f6c30e53c5a686061c02d93c9278a07aa9e4c0e101be034c340867f049e09547498e8104424bf40198dfb07ba3ae42038eb507ca2cba9e3c13501be4c3a9e2c7130f421bc49be53c3a61e3afa9dac283026a18ac30f830905c24ed29b6c08104b6037c069805b05e205447468221043a4bf40e182231c0e07ac0748039012a4db438953c1861a2ca29dfc1ff1cc94ef60e482f12777088c10853b98a9210fa9dbc19b1c9d4ed615a93af861a2702141c135032a038406f80d30c56187c3148e39261e066c1708e6f1cf20a0c98a84f51cea0f7473984b1006612541108e6905e24e761878c12a62b0c3c9ce4283833639e498a80df026a4c3c737862b0c3e0b840ca8e390102061c07080d300b64ebc7348221043a00cc11183dd1cea13d49d9828d1cd603bc1288282a76730a418b8c7ea75f066c73c80df026a4c3c73781951c72187c31482f1275e31fc29984b118f94ebe06f8135261e39bc12b819b1cf24c549d78e6b27630ce473653af832a38e4040818700b603bc14182251ca54eb602d81ff007a01b29a1c0df01a6070c0e49342a75712342a4853ca75316442ff53a784ae093474953a58b923b629d1c25f1d1d397607080d300b601a473083dd1cbe0d0c1a884951cba0e629d0c3a907354e7e2c881f6a5a7038406f92898b4e17fa364c05b0d921e8438981eb001e001c94446c980b61b2437892d2a4d31084934539d861a30529cdc68f1d1d4e6618b88dea72f031c36b87f10e520a129cac32704460a4a9c9d2fd1bdd4e4620e8e2ca71f3a4c15a8e26a67f099499f5299802a031c94c86a8a7134e24728538d8fe21de421f538b8ec60e629c4c2f11d1d1d763f0875ca70f1d243b452fd810e08fc10e46e5a5fa031a090c6e502414e1673e82f11d254e0e0459360a703016c074809500de4dfe99386d0a6fb041c09b537b8a0a112c29484faa6f3067c13283208d7f18d435f5377860609e41984e0d85fa0c3419541619c1a0224315819502c205cc15553758cfe0924123937384c208829b7c8070e7b1fe439e5367833e09bc1904e0da6ce38349b78dd326e3018c0279260a6df4dbc71f89a3040638da9b7d3671c1a4dbc9a6c06326994dbe6e9936f268a4dbc255862b0c3e4dc417182daa6e34dbc255862b0c3e4dc417182d8a6e312ac1678e408dab1dfc3a486d4a6df12ac4d193711c820b249b75371a6c6390a9b7ce3903fe38da9b6c7a10da54dae94b8e3ea6d31f9c3a75367823e4d9631582aaa6c727ac18689fea6c3074c13482208d631e84358535f9c661a3c71a535d84c607d29adc66126b319ec3f287f90fed49be063926f00dd12ae4f584ab062e27529a5c6810c524d2a35dc6bb0f154d3e9168550a5230ccc18e44ab93d612ac4ea46bf8c7a1982255c4ab13fe1afc9a74dbf8c564a4235fc64905ce0cd46df8e430112296c522819502c206cc526852b0d7e494a9abc8070f2f1fe43cb534f8c564d3c74f44ab85fa275414b82f50e861d5c4078327063a3a7c9a9813505d2490c293861f0c5229142958533149a28ec26a84aa8fcf1fa43f353558dbe031a9a9ce4324ea38aa714ce2926a349d472047858ff21e129a7c2a9258239029a6c0fd25954d0e1108e808e970c9c3a59342a697133424253499ca24d1e3478e4ea5cf017c92481eb25ce38f29a2c3331c811d2e18b830d18611cee195874b0e754d0e1878c1ca683191c2968694a67b022499e533f833e0c9299ec21f043a00bc06f91cea67706549535275833a49d2975c08925d54ce60448039007637ec70992eb821e05e40b152b5852e0c5c17a52af81ee4ad2372c6e50fe61b0a948d2c10551395671e85c91c9122164428e54a4cf19fc3054885a55e4a444428e6d03fa39622a0c5411ba5221690781990c3e18ac1398325255e4a4416e927525724cdc190832724ce2c4458e888b110a4ce42ff80e50b22039c0d781b525d629742a1853502a2393a99cc40d084a109c29b927301e63b7c76b84f51c9514de0aa85371c9d4a461398199064a4abc933920f05aa169c2ff81f7081a109c017929125724afc19282d506420c9c714805d1cfe3a9c12680f305054cde126824f1cd14b562138542a56701747468e8525aa064495953218696005298ac41d1ce54b460d182cb06494b060879290a4d70334069926aa55f39541399276a50301940d19280a4474b442ff471184e6093c02f81c9255e10342ff859124464b922fbd2c100be1b7438880c70bee07c272ac275259d1ab672a93151bed1a9e02f8253018e1b6c356870f0dae1a9c3949320a66b022c135821d0442088c0e192aea6434c849245333839216640f85331818e4b169629248a65f1f84387532d826e3892995c0ef01d6372a994c1fd0402375272ac23504523952993c7e10d894c4602f820126214c962e48e74a64703d403a5321855e0c741938284a63f017406392c702754c7624684950a8e39e298dc0f3018d4c66402873aa62f03841925315844a37ca989c04f24354c4601d806ca61f18ac30f819924ee0b74192530d9cea1664766530b8fe61b3a938d27105014c261579248a60f38e42cc8e46a3c7187433d91e30fb11c5e36b8717018e055410b53058d2a)) (q (ReplayFast.packedGroup 6 0xbc42e484f509ee4f5c10a8217079e371c345830727e94f1671984f51c5d4eee76a935f8d1e3b4a96cced5082a3b3a936c40f1dc149ae3f086aa9bfb4e8c9364283a5a63b4c758868f1da9068e0ca828327064ae40c3805b25a64f9c0d18e511c7a4fc412c80c68347068c6fe92d305064e0c30f86290332066c9f08e811d8249ac71584b1092a3ad42e484f51b2149b674082591d81068e6fe93e725a6065414193832572061c02d813503464f347408ec104b2031c36c87f30ede49ac96c8eb4a4d70654141938325724f9c0c3805b1bfa4b4c7608e8104b2031c07080df01b2034c72ec3dd27d60d447574dfda7ce4b4c0ca828327064ae40c3805b2746031c36c87f30dee1c649f881970336386c6fe8e5d02b250140078105020e08447058223255e38841178dee9cbb0a0c9c1819527120bc49ea4e1ba572386c0ae810726bd386e9c482f127a537f60b3819505064e0c95c93e7030e016c96993a3018e4fc40cd81970db61f843b186d90fe61c6437b8151280a37f49358e1b24da088c1088e5d038e3882936c0e1019a034c340867f014e02b400f805507ba100270dce1b0d1e3822935c08f02d2386c3478e1c9bfb036406f80cd030e0a0c0ca938325724f149f392d32746016c06393f1032e066ca0293950db61f843b186d90fe61c6407080d30d0219fc93693fd27764ffc72e822324d637f49fd84069cbb065414193832572084410a81c71cce39942e48e5ca4db037c14193c52706033433f808f048e49b40d68292a4db036406f8283278a4b4c0ca938325724f9c0c393a3032e19fc0478247019a066ca0293950c52187c258926d07460ebc1d68edd1d8a11fc271526d832a0a0c9c192b927ce061c02d92d32746031c36e87d10e8e1b6c3f08763278a033406f80d9063216441cf853324d950169e98e8ea7e34f9c9698283032a038406f80d901a64fc41ee93eb06a23912a01c47f09d550061ef8438a77738946f78e2124d6071c9dd53ff81c2033406983d90152380427a8e06a7fb0a0c9c192d327464f9c9e281952572061c06680df01b2015c0298df7272a37f29fdc35107b94fe62c8831983f60a4c157832706314e5602d80c70dba1f443a386db0fc21d8c36c87f30e320ea41a2839b0b2207dc0fd81c3055e08449ca8318a7ef00740fb4e1b9c66386c703810702d205629fac1d1039e178c8f153f3892a38ba9f8c283270606549f7c1611caa39429f6c5c907a54e8e12b93a2a7d71b6c3f08763068600cc02d83a9273e0e6a9f4c2af03e94f9e96993e5883e1044770526d80b60e7c1cd848d069614f493653e387ba3a1a9f0c19b03323afa9efd2b11d554f76993877ca7b7016c24a813924320e7a9ecc30723c54f5e12b82f10022004c0ae83cb042d4bc602d92f0a4db0384069805b1db20f74769834306a249b29eac19b27a71a3c74653d1892a4c7a96bc7e125ad4f3e95d8ed5082e3b6a9e6cebf034a38aa9e3c6d7018d4f1696792d3a5a60a0a9e1d3a704a23a02141c19705054ed695c8e3d039249fa9d0c41d1c8d4e4e3028e3ea7230eb421f538fa71e097412f8e6ea71f39ec12d8ec0a6db00f40f1526da7423b2272cc59927411b7e15b82b123c50a0e0cd8283032a061c06f805b1c3e388c71980811cb24e4436f8e251c4207fc9b68e3504ba49b493f80ef01d24e4c713536d8506065470f819b1c66038406f8e231c4207fc9c88e590102061c02d85ff0b224f0c93f825b26d949fe93f81ec8dbf0a0c0cd8e332722388c72c81951c3e02040c380e101be016c12a938f1c6a17fc2c893b503da1c4c3d086df018e4f0e0788e30a76b08043028e26a71f0a0c0cd8e3301be1a3c9b6d30f1c554b9e18781eaa4db16647164e5981be034c0e181c904423892141c62b0c3e04d414193b5271e0c2415a82e11cb24b9c936819b056a4db408382b504b6038406f80d300b6270417893c303de07ac2c881c30bfe08849cd53c3830e1c4c3d086f1027614b429993b3035a317a9b6ceab1d360ce49d9936d181549b614193b5271e0ad409a862b0c3e0c241708e5925ce096c02d80ef278649b40cd8ee50102096c9e28e8d05e22ca29e2c18701c2037c0698221043a00cc11183dd24e6106c76c526d80b6096c15a8e5901de4f0c9738081032a061c06f80d313821a3c9369389044608729e1c0e101be17fc2c893bfa44207ba973c25b032a037c06993b725ce1c2c3f887290d1e39443028e3f01de0a1272cc19503fe38dc0ff8201056a066c9df89c11cae396419c93b302a214ac54981ab18554e3e14193c7271e07fc72d538f832a4f1c7218283268604d4315861f05c2037c0cd93c3276a016c9e28e9f27a64f347608605271e03bc9e853cd832a390c0409343026a061c06f805b04ba10849ea938f279e07b438987a10dbe1d9c06393cd01d23ad46fd84f525fa33fc2e48e80a7ab097402d80ef272d4f4e0ca8e4301024d0c0c380df01a6016c19c938f01de093c9e88ec1084249cc111821d1d02089472d53d1849e038406f85ff0b2207b4910d22105094ed609a819501be4ed40cd93d1261e390a9e8d3b5050604d406f93d103fe4c3c72d53d181be04d49da93c30506038406986810c56187c33f93c705c24f149e8824f04aa4e3c740822125fa00cc6fd83dd1d72101c75a83e509ea2d9a9e8d3430102061c07080df00b6) (ReplayFast.packedGroup 6 0x1a3c76d4021815a0084046842507b20f7476983df06860d44764803f07523b7c040805b01e210440a9824b04ce09c41398e9b1cf23afc100818b27e9054e20880f10bfe164421d91ef283500860568ed909e213dc6e380210102016c76f80f1081e054c125826704e209cc1368e9b1cf23afc74682010392062c06386d90db61fcc3f087190e1e49c410b92490456089c2e586de82a702b476c8edf081e03c40d1805b02a64bec746937d0182062c95e8ebf064a0c8494b82af05aa0c9c74d8e79283f0804910537d8bfe16440568ed90346507c75f832526fa3b4ca0bc40f00b60d2ca0b541f8bfe164420780f10102016c12b80c70db21b6c3f987e10dee1c643b193d71da6506e02d9417875a0e6a97dc0ad1dbe03c401080810346016c33f808b26c208741108e79044600940728e65051e07fc74d8249049e49c404d814d14c1054e0568ed91dbe035c0688ed306960eb4a0b8ebf02a63a3497d941b257948869109248a5f7068c19083ad015a3b6407880210102016c97d824d1d3650761998eaaa5f7103c97d537d855e3b6420780f10102016c3b187650fc21f4436d86ef018e095473c933185aa4df49e2415383460c941578edf01e2020402d9361044239e40e18e6503fe00f403886c10fe21a9400a81532661505e0568ed3075a034406b840f01e20084040805b03164fec746825725f7031c36b86d90fe21fcc3bc871908760f7c1e383e107ca08547648e0704464bea9fdc05b26c239e412d93fb1cc92b4607780e91bf1055e11391e2815b02b4139824b01c6035427a81571d623ad475c83d907ba0f7c1a1940682af02b413882670496038c06a84ed09e613d40c680210102016c0ab8ad107b20f741ef834306a2505c73b8e991d9e3b1410080ef083a00fc1d493f5a7ea031aa0bc18d0102016c0788413280e031c76186d7076650563f887790875504e1d492f0a81f07249ffc20124fd2b4602d8dc31dae3a5c73a80f10826072410080c724fe1b5c36c86db0fe21fcc3f087290e321c3c140821703d61774113856b0dbd055e056826d01b6063456840ad83461a0433f93ff015a02340ab53e3875a4a361d48ec4815b4ffc2ff80ad27c613d40c68eb5281e4f14083929703460c941578e970b4e093473a81c925194ffe05693e309ea063404081a3081a10947668eb5281e3b5c19293c501e20abc0838495263e093494d53e389ea063404081a327c617fc9ff808d07b250341ee83df1d123a04742802706860c8491994071cfa169c99b53ff83463ad476b8e87064203c4209808b26c2087473a828d1d2e080499a53e38102035c20684251d6a3b5c74380f126c239d473081ff266a4a6e94b8e96815b068c340867f015a0234212815787b20f740139414815b055c12b93e309ea0634010808100b64f1476b810701e2104c06386d70db21b6c3f887f30fc21de437b87190ec605649ff8ed7082603c406b80dd01a23b341d69321015a08420abc4f5031a02040ab929b011a109401383dca7c7019401081a30d0219fc94d8257282e13d40c6808100b63b5c0788413018e1b5c36d87f10fc21de43b193e327ff17fc2c88ecd082603c402d83ad087e14a41cf53e3810213d476b80f1031a016c20980c70db61f843b186d90fe61c6437b86d70fe21de403281a301ae034476683ad264208440568159020200449edc399273f12340a0532180b6070c00981c907364e7c73a40ad82ce1a0433f82232642029c056805508014c8676b84131c02024c2958438a53713d40c6808102ae5034568d3ff1d09055e76b841327fa3b32010c15502ae0084568827326423afa568d3211d7e49dc755409d8dca0252010c02101024f8c046842507b20f741ef8343013a092c1398eb925363ac204ec67f27c6023421283d90d020f741a8840b0686009c1ef940d0042504c0ab8155034617fc0728591013e03e404e85b327b650745688e631d72502c74c541d9d62397c74a940b844a22129edce851d12389420e83ad27b54f8e01084f51d6a09cc93b8ea2804313d4178940b004a008401380db01ba08849f1541382ae0554a0993211d7e09cca0dd2d11d554cc676f8081081e506c74682552661506e76f840f01024cd4a0cd2971d354c8604082f11d1a022c9b0826d281a088473c8ed90386096c732803d1dbe016c078840f018e1b643f986a926423b4aa09c0652816504c7588273034613d4340867f281e505e046842507b20f74a0ac0e506a203dc205541389ea0194a05940f011a10941ec83dd07be0d0ca09824b04e6501c75c54138cfe13d4a07808d084a0f6434083dd06a2102c03281a328212b460a883ad280e0834568540f9d6a09cca074887910e031aa08c0f701c9503e9688ea2a81713d4178940b1d0a3b34a06c08b04da0884019842507b9502e178815527ff107427a808103461a0433f93fd011a10941ec83dd07be00cc1a1835108164ffc07b940701ca50261368e88a7fb016c7438ed701164d8407893fca80f020494dc0f1075a4a6a9ffc24b04a2039411080f91cf94ff61d68e7504b639849fdc0c703fe00f49fac6db264e01c2969cee5092a38d20d1d2d3033606640d180f11d724fc6770868f1dbd4fae9e98edaa7cf0bc40ae53d5a56239fa9d2c68f27491b86a028e8085071b8406341a3834606640cd8282a7a71a3c76c53cd8a16))) (q (q (ReplayFast.packedGroup 6 0x3a1c7348e850b32505c744526d804208dc76d926d1d1e022c9b08e7b06124e3c0c5808100b6031c36b87f10d8249a474e82011daa49e4944c3ad1dc149e602d8071007a399a934c6db0fc21c3c747808b26c239ec184938f0346016c733826103fe071411081eb004a00bc15782b5027e38d211bc427046e47c61389288846f18141e28dc7046d1b2610082b50d91371e2c98ecd081e3b3a2c9c41708223b5a1e2c25104b639aa11bc605084e062c040805b018e1b6c3f087630e1e08dc194ce85065209b49d4432980b639cc7428e95011609b41108201038607b211bc1a3084e151c246805b27fa0d2c1d083990b220eb4a0485fe815b041c15a931e8043008405682371da60ca46e388ef1d7e0f1493c92bc878b3b942c98259083e020402d81c9078a166497e927e91df371c040818b05e24b3c9348ee51da6107c12c805b018e1b5c3f886db0fc21d8c38788ef00ce1b643f987190ef2098c76f91f1283616440fb81c30be6085a8f8c08d06860f6c1ef843a91df3b9412c8ed3083e068c02d86270c3e39e42d581c90b3207c4477839f055e0ad424681451c650ca601080ad1dca08dc769841f01023a348f883291d7e062c97a51f1815a3a3407791f104c23a6a97ec2011d3549a69348ed2a5eb3b4c04693fb24d30eb476f4237815a08dc6e3c0f11dbd1b7e73c8ee50c4e187c76986a78b56165e2cc8cce8a6f098497e4237804202b47728ed9083608dc75f83291d1a172429b85939cf24f7c9674537804202b477283291d1a02040a483c51d360804353853716990f160d18265283a0c82194c1a300b6022c9b0826b241e39e411083250642088c12e81c3055e0c9c73281ff03d61c2c3f8872904fe506211bc021015a3b9420d808100b6062c12f80c70db21fcc37b87190ede08dc9c18e8d0b920bc49e68217001e056211bc021015a3b9420d80810316016c12f80c70db21fcc38c8e79046e3a342e482f10392085a11bc0ad1cf20084772841b0102062c02d825f018e13c427b83c51d360804045825f018e1b6c3f0870f0dae1fc43948dc7050a49c41948223043e070c93f81eb1cca165c2c982b1046e478a1e2c08b0db21fcc35486d70fe21b34056808100b6098497e821d0442381c11181c3007208ae7648095078a053e0a78014815b0084056822b26fa1b7c07892f51d711b7e01092cf004249a4040818d045602b436f937d1d82096402d80c70db61f843b186d70fe21de41319429280f3ae4a00d2b11d4d3966a0083da8dbf02b401086df280e396407780f11d72099474c4e59804202b436f9407011a038c1ee83510686092c934818d0102016c06386db0fc21d8c72c8265259d39660108ec100b63ac47378e591d5d501e04680e307ba0d441a1824b24d20634040805b280e031c07894258d1e3b82a03c68f0db61f843b1926900b63b5476583a90a660e6236fd4070dbe504e07780f11d724a5c74c46df84560084a038ec104b202b4934818d0102016c06386d70db61fc43f08779284a50ac38787630dbe504aa15cec11d6239cc8f78e94a84b00849348081031a08aca038ec104b2016c06386db0fc21c3c3b186d70fe21de405694252853068c36f94279d620c841998ea0a84b504c767542383464bee73792fb064150861578324a82709640d1805b1cee3ae40e48599064a0abc0f85407804202b4115937d831a0204347937ca7370d4407c840aa6fb4df40788ee0a6fb095c934805b018e1b5c36d87f10fc21de43b18ed524d23b8436fc05b075a0234299852b073210e41a183df07b508ae010822b0dbe4e0c74092f5a52e4b3a36fc02104563b04056808d24d2063404092f50dbe038c125826b04c20f747588e6f1d260d442cc80ef0402504c75746dfa5ea00841158ec1015a068c8f886df271e094c12e83211cd64bee1998e6c8dbf0234110803307b60f7c10e822324d20634040805b0cfa19fc06386d70fe21b3476486df25fa182a760c31f1d814bd6115802124d20634040805b1d1e39a4740825d26fa47c497a92faa6fb00847478e6904ba3a14056808d01c60f641ee83df06864df297dc6ed03460c9415792b31c4a4b4473f422b815a023411580e304960f641ee83df06864bec9c18e8526fb501c74452fb8456038c12592fb04c24df407780f11d314df601080ad011a0f741a89269031a020402d80c70dae1fc4360868f2663016c73d8ed51d3a3b2c100803f075201c297dc021273508ae01091f104564e0c9cd51f181de03a40788e891d324bf4701422b80420c249c780ad24d20634040805b018e1b5c3f886cd0d1e08aa764c03901311b7e7018df51bfe37cc1d6859903fe4bc2115c08d0102068c747821d0442088c01983db1cce0f7c8f8803d01323822056c4f5004249a40c680811db608ac7648e87015a3ad413782650dbe4bea056c4f5004202b294dc48d02893b26115802109ea3b2236fc0ef253508ae01084f51db608ac743825924d20634040805b2662031c0778e97252e1b7a998c02109ea3b6c1158e8704b206340d1805b0db61f84376870f015a3ad41928321055e089c9988e748457008427a8edb24d20634040822b01de03a474b92fd1c014bee73a8e9723df08043534ec99db609ac36fc68f1d6908ae02d808b26c2088473a81c304ba39840ff930d24fd089e02d924904023a8c1998e96815b) (ReplayFast.packedGroup 6 0x2d615a85c9183901a601081d101d203c4701808701de3a6422082f101ce068c03486270c3e02d42a186a70c0a07bc77085ab07b239dc1fc855d0b323b1c1e08c928d4f019c13180e4816b008421180b483df181476b8ee10b9207ba220ce030a6e3a221e4ce8f0a6e382205ac1d101e203a407780b7016a039c0c5802100b6037407184271ce23b5c74c8e03069614dc74482f10b9207bc0e787f30ec21d141e4839b0b220c641469362879301ac5a641cf8dee1c643b781ce83df189c30f86a71ced074601081d108460f240f784411d9e479620a91f11da91106046802108460f741a88ec30346150c2a483d907be39cc96c86051d2a3b3c100803f00b60ecc03886c50fc21df422041ef879200840e8842303de107c2088ee123e21c2e046842307ba0d441a18031004e18143854ec7875e0ea4763470b84ae02040d1805b1cee3a6476281c9040200fc1d480710d821fc4352870b002a492408382af027e38c21e4c0210346074421185430a92151c246808d07ba0d441a183d907be07bc12b818b0102016c06386d70db61fc43f087790ec60f247618ecf1b870ecc21c4593811a0f741a8802707b219fc13180e501f247da1e4c05b05024a341cc41d183a2164c76681ef03a20bc41e489ea83a307bc12b818b0102016c06386d90fe61bdc38c876f03a2370c0e78ecc9b870744010859b1daa47c476680210346166c2a1854903de095c040818b00b6031c36c87f30e321b5c3f8877905e239cc0e48217078e480476747c580b6164493f82011d2902b60c580810159166e2138ed483a307bc12b80810316016c06386db0fc21d8c36c87f30ede1c6437b82f10042149c0d1859b039e370c0e88547091a36ec3e283989b770eb476b47c58e321bdc040801100260d340ac82170422142c18385c323c907460f782570102062c02d80c70db21fcc37b87190ede166c0e787c500ce17c436d87e10ec60bc40718ed7075a4c841088223259e0eb406880e300ce02040c5805b018e1b743e887470db61f843b186d90fe61bdc36b87f10ef207449fc941a83a30204008815902ce4ee490e41cf85e2095c0c5808109ee13c49eb85c9079e085c10a85e3001e071c0e881cf0d1605641838db923c51f162cd85f103de095c040818b00b6031c36d87e10e1e1b643f9876f0e321bdc17886270c3e16ac3e28e75261a072493f81f104020c3c74b8ea3067232123e2c5f10c3e189c2d582f104ae062c04084f709e24f5c2e483cf042e333c10a85e3001e07240e881cf0b2a05646dd93d88b3700842cd87c51db63b7621391f08f8b07bc12b80810316016c06386db0fc21d8c36c87f30e321bdc01081a327ae4bf407182710a8e123494483988b374aec0f782570102062c02d80c70db61f8438786d90fe61c6417880210a4e3b7473a8e970392080410b821125ca17742b585cd0b361f143fc88070d213b760f782570102062c02d80c70db61f843b186d90fe61c6437b86d70fe21de4178802103464f5c94d8e710a8e150c2468399075e157476e52bb83de095c040818b00b6031c36b87f10ef200840d192bb04c64bf476d84270a863b5c2a49390a5fb019c0f782570102062c02d80c70db61f843b186d90fe61c6437b86d70fe21de4178802103464f5c93683ad282e0a041cc859107be0f1c1f2848d27ee23dc10a85470446034421380ab1c114aee95d86051db54aee0f782570102062c02d80c70db61f843b186d90fe61c6437b86d70fe21de4178802127ae4a6c93682671dc14a6e0d1805b075a0a041cc83c7091a085c2a381c9084e39ea936c1a300b639c42a3848d074216442ff8ee09ce3109c770428180b60eb41cc93ab087107be0c58021010207bc1408df3281a4f9496c4df39d0a104474442818346108c2a3848d011a0f741a88343004e00cc184805b1be64d84a068221271e098406386d70db61fc43f086c10ec64cc473882811ce539c602d839907420ea42cc8e709be7068c21185430a9202341ee835106860f641ef8e851d0637cc1d4875f0fe21de421c8e8883df49b495d926d04be062c010808100b6031c36b86db0fe21f843bc876303de4e0c74387051d0937ce0d1805b0a8e12341cc83ad1d111c161a5938300b63a241d6822b873212349dc853c83df49b412f818b004249e40a781ef03160204739825f00b6031c11580db0503022c36d87e10e1e1b5c3f8872904be068c02d8e9504020a04111821f005e070c0f582af056a04fc716428184be0a02115c08b043a088411181c30dae1fc43828e951cbe08049b641ef8116097c040818b00b6031c36d87e10e1e1d8c0d1822b1cea4c3474b820103da07bc0e18013055e0ad411083a11c5e036c94d422b8102016c06386db0fc21d8c0d1834b045639ac6f980e30a8e12341cc83ad1ced37ce04586d70fe21c1410e82210446070c729803d0406078a115c34b0116016c06386db0fc21d8c0d18599282e0e84246854701c6088474c81c327fd053e045808100b6031c1308537043a088411181c3029e3b3436c87f30d521b5c3f886cd0102016c72f8dff007a08aa0a7c08100b6031c36c87f30d521b5c3f886cd1be600f497a8e751bea0d2c0a752f580b616640ff927e9be71b643f986a90dae1fc4366808100b639846f9834b0072053e0a78094a4f3097c040818b00b6031c36d87e10ec6)) (q (ReplayFast.packedGroup 6 0x39bc0a281a31cc2151c2a18605091a152475883ad042e0f42730c0210102109c2118eb11d823ad42cc834b282e3b0c3b08e5f8fe61dba140c2811c37104420a86051da90a060a282810c0a4e3c70d4e59811609840724e1b8346151c24686050102062c02d80c70db61f843b183d10db21fcc3b786d70fe21de436085430a9239cc76a80ad1c5a128476883b708720f7c70d8ecd1c4302341ec4e1b8042020470d83e527da37fc29b8e8487a3016c1d68e208503062c0a280210102016c2138423271e031c36b86d90db61fc43f987e10ef21dbc3b183d11ce639d473d834b24020a021e8c0810316016c06386d90fe61dbc38c86d70fe21b3421180e301ae008473083ad0b363b3472c83d1079a17240048e5e9cc302040c5805b018e1b643f9876f0e321b5c3f886c10c3e109c31385ab084603740108e611d9a396470d83cc9cc302040c5805b018e1b6c3f087630db21fcc37b802103463984178815d1976040400881070b320e649cf8e349cc302040c5805b018e1b6c3f0876324d21664978941703fe39820a2c145251a3ac294dc4131da54a360a2860527754a263bc852d087d49fe02d80c70dae1fc43608071000e49fa762c28f01c93b0e9f683cd1d020f9429b8dfa9cbf3a1429b821d1bfe088c04c4e5984b6034406b808107be0f841f28ec31bfe14dc02a8e85277a02aa70dc05b001201c40ff8e5e828b020402d8411075a0514302938f1c363afc0c680c70dae1b6c3f887e10ef21d8c21f852d1c41386e0a28605271e0eb42088021010205240d1805b0316031c36c86db0fe61f8437b87631c42123407f8e59011a0f74013803101ca09840a08e1a9cb31b6c3f087630db21fcc3b784110042020472c941b1d8a4c342cc83cd24034fb41f28ee39cd214dc6fa4ec58822008472c86d90fe61dbc1d680811dca3b6c934848f079a0bc477183e1191a0eec7654e5986964faa710c399073e0d0c1a58745261a3b6a0a2c3ad0822020402d81451d7e39bc0c686051d824e3c2cc80c70dae1b6c3f887e10ef21d8c21f852d073d1c5e6fd85371d0105161d684110102068c02d818b0c0a4e3c21480c70dae1fc43bc8717091a388406e80d70282051401885491cb13886040818b00b6031c36c87f30dee038c06b80210292386c96993fb0442125471081c325ea388a38bc6db0fc21d8c36b87f10d820eb4208839d80b60e720a2c0d101ba18ac30f8145037e0ce416c414f80b61b6436d87f30fc21bdc3b1839900d3062c010808100220d2c0ae82f127f900860349413029e1c5c8f892cf252e008238bc67d0cfe1c5c01092970c15008601080691d613a9e06392c702711c5e01086050e2e3a543b4c24f1ce51c5e034814f0c0a008475885958346016c1398321064a17fc19382af0b223a547398201277d00860a78595004247c4967439d80de00241cc40218b2a4b3c38b8595029e4a34944841700420ea46dd808d07ba0d447624021829e165438b80210346151c24680691d4e4a340d1805b0bfe164475c8e771d3248041908201073a0c9c3b4528d9cee093c74c52898e2e165401081a3029e151c246806900b63ae413983210bfe0c9c2c892011cee3a641d082010ed31da414287490e6148061a1834b0e8a3b5a753c2731d711c5e2ca80210346053c2a185490a8e123403492cf0cbf0eb4208805b0cbe09cc10b839906860d2c3a28eb48b2b01a438b8595280d334616a83248ef74e0c74445958e2e068c010814f0a86164c034877b00b6053c01081a30a8e12342a18549075a10442ca465f882217fc2c8865e8e2f01a438b8803a52e3ae238dc41f0346151c246805b0e360d0c1a58745261a36ec1cf4745811a0f7238dc41f0346151c246805b0742166473b471780d2181476087170b324a5c737471780b6053c01081a30a8e12342a1854900d2181476083ad083e197e10b839e8b2b0d2c115c399042f4e343af414f804219f433f84270c16068c0718069284e0084213867d0cfe182c0d180e300d2053c75c832106663a9a0a7c021084e19f433f860b00d200842118745029e3ad49588ea2829f08ac3a280690042109c760814f04b20eb420680e301ba149c040805b0696172464a9201199e16542dc85bd199607dc66886370386494c10b871710061c6c3f888050fc21de43f18763087e197c25e8398a4030eb42d98c9484570084211806904561dee94b8eb48457103404080690042109c760814f04b2016c0aa80c70db61f843b186d70fe21de41d6834b04551d160348021029e108c07181a30e8a1dec75a832106663a8a3bdc021084e187c31385ab00d23b0407181a30b92333c2cc92fa8e8b01a401084271d82053c12c8423081a038c04081a300b6055406386db0fc21d8c387942303921664a0b81f128423ad20a7c021084e19f433f860b00d2053c9c193d51d01053e0348021084e3b0421180e301ae068c313861f0b56053c3a2808f0ef614dc94b8e808ef701a494b8dfa811f1a0433f808f07ca101c0f747459d0e3ad410e828d064107be65085f3193d053e0348021081a038c04081a302aa05440f781d1029e14dc7408321066639fa0a7c0690042109c7608423081a37dc0a78df483df01a401084271d82108c2068e871cea053e12e814e83a300e41a583e5012e1b4436787e10fe61d8c3bd828080d3074407880691d9d) (q (ReplayFast.packedGroup 6 0x14037414b8102016c08293a7018e1b6c3f087630db21fcc37b82050042068c9c288e502ba0404008810707324e7c7134069820a052c03483c5049e39ba034c14b028a0eb4040805b018e053ca06826d275201a20a7c08100b6031c36d87e10e1e1b643f986f70dae1fc439486c1004239a4740820100e20014003815d03d60c2c142414b820a3a4c73e940d046e052c74d4145820a19f433f860b029e038c0d18427028a386c66892bc828b1094213814f2706038c1d681050042068c02d861f0c5205141908325064e0abc16482d50962056c1e9824d050e36441068cb287a70eb4082808100b6031c36d87e10ec61bb474f82871d560f4c9f942879d361254713415b9d1a3a1c712834b256612543799387073105162128427029e034407180dd01ae0eb408280210102016c0a293a7018e1b5c36c80690fe21fcc2c887790dee4fdc21f843b07be0a1c76c8ebf07ca0bc4703815b02ce02a2143c6db0fc21d8c1d6805b0e363ad41a5852d073105162128427029e4e0c1d681050102016c7408e8d1cfa09440a2414f820a19f433f860b01c604140d1805b084e053c060818d1c3639e474d8321064a080419382af044e4884746422781c6035c110821d0386088c952414f884e038c08280810346016c0a78325055e089c73c8e9b0402093c06392c51005089e0828287040a089c99b82551cd5089e14381a301c6053c19282af06420c9c21283ad020a020402d80c70db61f843b1870f0d8a0f4c1138e7487a7020402d80c70db61f843b186d90fe61dbc36b87f10ef20eb4010834b282e0f4c1cc8591091a488c1058747087d1b16071805b1d2e0d2c1cc8e91092a4b44713428781c6068c0a78321064e109406b83ad020a020402d8705044208740178223100623a41278e53007a080c03886c50fc21cb414348e981ba04140d1805b1cd63a5c72b834b007a07fc03886c10fe21d7c1cc848d092a0504713480381c6035c0d18321064e1c1410e8223084a016c06386db0fc21d8c3878803244649cc2c88201282e39d2401c1a301c60c9415780d71cd6395c0ff92dc8e0b016c73e8e69049e08049cb414f884e035c1d68105004202040a78e791d363afc10093fb1d1a164e1788b46829f10941d681050102016c0a58e6f1d26396c1278201007a4fd20a5c3ad020a020402d83c5028b031c36b814f0fe24a22082c1a3028a04140a58ecf0296103420b841d1dbe3b5c2c9854282971034208840f2536150c2c98ecc820b04140a5818b1005052e0a581051d9d052e08281452802052a1cfc0c71cbe1b620a5c105028a098c9c180210102068c02d814b0c0a37f406386d90db61fcc3f0876f0ec63ae43828ed111de150c2c9839f1b760d2c761926c8e0b04143029424829704140a293830102016c0a581d11bfa031c75c86d90fe61dbc08281d1028a4e0c01080810e0a23bc2118e711d863b5a0e8c4271dbd052e08281452706008402d814b1d720414a12414b8102109476b8eb91b8a3a241a5825705e2031c65e86d90b8a172c34687f30dee1c643b7815d1cc2056a082c14504c6019c01080810346041472e818b252e03fc70d80e5010e02344748eb11bf63ad40a581d09cbb4a5c08281451cba3b2c8f88eb1270600840d18ed30a863b542c98e8505e232f4900c5c91d993b2e72e86051d963ac272ec105028a4e0c01080810346016c1d68e5d0c0a37f406386d90fe61dbc7688e811d823afc76185430b263ad2768c6db0fc21d8c36c87f30ede1bdc0a29383004202040d1805b11de151c2a1848d0b260e641cf801127cd23be01080811dca3a344778ec31db13976082814504c64e0c03380210102016c3028dfd018e1b643f9876f1d963a047608ec31d6a023472e4ecb820a0514131938300ce00840a481a301fe0394474868f2711041694b81049d870d2c9f64e9f873200441a5813b1c5d387665b87478a5a32ca18cc4950271051e0c58eb0820b041475881452706181408280211daa1a3c74282f1197a172476984231d9904163028145004202040d1805b075a04140c581891c363b0471584231d6a0d2c76187710fc21d8c0a34105828a4e0c3028dfd0042020402d80c7020a1b643f9876f06323afc76084231d6a0d2c7614319828a4e0c3028dfd0102016c06386dd0fa21d1c36d87e10ec61b643f987190dee0414068826300ce008438282f102ba0044007941b0422164411183188e0b4e0c7468423073f1b6c3f087630dae1fc43bc93830e0a3a1a082c3ad0c0a051401080810346016c06386db0fc21d8c0828ec1073e051e0a38e9e873f149c30f8629096238ac24a8d910be60e7a082c08100b6031c36c87f30dee149c21483ad01a2035c0a2826300ce008476882f1272a32340ad815d0d1e3b2c0b38101020a0d4470e83db00ae0ddc0994ed18d1e49a20a3c26300ce0b3c9ae81fb005e16440a3848d073d39861e68517001e042c08493d90421386e0c5818d1d7d1c6e296814e87a30ce40df40698db61f843b186d90fe61bdca0b941b00d23ad210bc6351b91051694b81451d72051410b86051d9e107c7704217842e05141e8818b0102016c302938f018e1b6c3f087631dc21c6c76743d18042189c30f80d701c6109c2118e711d9e39dc76b85ab0b3236a465d85c9061a49e467e8281851a087210bc1450c0a4fc20a2ce1b0502) (ReplayFast.packedGroup 6 0x4e6c35342b184be003c0d182b1089202341ee8e4700620592224c2b10c0a4e3c12f800f02c2068c36285c504c23b5490092751d0e38940c78089034605940809275001e058402d8085083617247348e25056a04dc37787d10dba031c07482b7a54e37da158c605271e097c00781a300b6166c2a3848d0d6e02341ec83dd07be00cc018834306a2473c7228e511c724c1c01f83a9083e0e843af87610ece1fc43f987a10eb21aa4389836d06d64dcc00781610bb215a46db805b257238f40e492e5266600540ff82b70562112497f46b784be068c2cd8547091a150c302938f0c3e18a435b92750e231574256470b938a0c5c4ed46b7a79e003c02d8e511c7239242cc834b074238dc3b381c503fe1e8438981ec8b37181412f800f0346166c04683dd0062473c9a4459b8c0a4e3c12f800f02c2068c9e7865f0b8a0984a028083274a02240d18165020249d400781d11c6a4b4c73d82b5263e03a435b43e3801e4fba12fc25f07c6038c06b800f02c2068c73884231c963b5c0b285c9005e088474443e38c0a4fc412fc40d01ba035c302800f0346016c078825f07c607442cd938327461b1493a8165005e04047428e2d0106031c9ae86db055e4b5a2cdc00f04be0f8c0e88605271e1c2a1f1c0e301ae003c0b0859b084648041f1470b81e2103407180d70346016c362927502ca00bc08082211d0a39cc7168083056a4b0a37bc40d01c6035c02d83d31cd2389404282b5018e4b1c99646c5801e391a12fc0e301ba035c302800f02c2068c12f927502ca00bc08782212746055c0fb85910d8a108c37b8705875a03c420680e301ae016c01083d31c2e020c01d926e8d8b1814362825e82af038c06b81a302ca00bc110810124ea003c0b086c50846055c37bc18f1c6a38bc2fbc5c91c49055e9d180f1081a003c0b0805b0bee1a3404180c70db61f84376815700b6166471a82b5026d17de078840d01c6035c02d80211db639d41e985f71c5d1b1607180d7034605940178221274600c41d680f1081a003c02d81d108520f6c1ef86e10106041235bd2a71c1117de04181c9056a17da346ce8f0b3239a212fc00f02c2394412f93830d6d097e0078e5104be0eb4078840d02c238e42cc868d0d6f395421193468d1b003c02d85371c6e37c40ff92f68cbf003c9a445cb84b639a22e2c08902ca008c07f80e48b2b003c0d180e901e2380c9538e4a846f003c21381d1084a103406b81a3046e392476c8e7524ea05947178101056a4f421e5c00f1c7a49d47128089034605940878e0f0076058402d8425084e0f4c74683e307960eb424a806f0b270e64220d29d0d810ca600781a31c863a04044832887c7003c0d18e4706523a121e9c00f034639247438329a5be059211bc00f02c20f1c0a741d1831e064c71992751c9d053e04283ad00b6041606394150dad008602d80850d6e505a007c00f01de03c474c9297004101a67378ec10c4e187c2d58eb10b3236a2010c00f01e203a40778e991d721104178802113c5003e0a7810500d2003c0e88237081a030c01080811d3247c473b82010e222d1c1058b82846f042474c41d183a2053a113c167036d07460e880691d723b3c007840d23e201a420b841d1dae1c2c76f420da62a4eca0e8c14f001e37cc0a5d40d1b8d003e082800f259d051602d8201044d0426744826b0211003e007814b00d2068c1398325028a093410682af010239dc16a91f11c623b3c0e8810703124f42106c14b028a09340d1800f02b709cc19282af06420c9c02d941e828b003c139814b00d204260d18325055e0c84193805b1d12022c9b0920f044239dc11181c30402093c952400f80d20514040805b0296041408493832786031c36c87f30e321bdc3bd8eb900d2008404082f102ba003c10882251cc5055e9928e7a821304240a7c105259d05160c58eb8821304240a58069004239dc0a28eb88213052c0348e771d123ae412d808b04da088410e818b0386088c084414b80d2041474c4069820a01a420680c50822105476a91e50b2a3a5420a8411081e3b540108e731d623b34100940d0b2637ca0a3c2f1056a30520a2c2010b2501a6082867d0cfe01a430541098102016c06386db0fc21c3c010820124e607ac157931480d301a40d1810904e60c940a282c91d4105160828e95028a1da42ca4145834609cc19282af0102016c2138e731da60804127818d266a031c9628e84821301a408280210102016c0a28147270647c49e18427084a386c6e08ecd1da63ac474280c705e21b6465e87f30b8a172c34686f70e321dbc9eb815d079a003c085810907c6055c108414780d2051c0348eb100d205142f881050042020402d8251018e1b643f986f70e32052c1788cbd02ba003c0858109042208940a78cbb0ad619142ce87bb0ff21f6c6dc861c829f1f14739414b820a020402d8069028a094406386db0fc21c3c19480210102016c06b80e3084e386c7398eb104b6080406386d70db61fc43f087290e1e49c41428223262a087415792491d0905160828e9480d3041433e867f0c1605141d680210be201a418482730bfe16cc2d685b11a6634dc31b8dc880d305148f881a300d2062c70d85470a8612342a4865e80d30eb4082808100b601a49d380c70dae1b643f887f30d821bdc0a5814f05e239bc1008072829f0084040805b02ba))))) (q (q (q (ReplayFast.packedGroup 6 0x391c71f8201049e17dc18f85ab083e16649da88a3266902ee2ca800d02ae068c13783212706019c12f80c50652022494a92c102ce0c6496792a7035e4a7c07280bb049a221408483cb04ee266a05dc0bb001e05847088e7d1bf23a5474c803b040e0eb49c04329801a003c71e824d26d5097e0068157034609bc190806700b6097c044929502ca04040d780e5081a0ca40638083010a0f4a194c00d034609bc19282af00b61b6c3f086ed026e00340d1826f064a0b240078e2886334a5c006425f801a055c0d1826f064a0b240078e4082af0034315861f02ae097c93a843f26f24cfc19982dc84bf03bc006800f26d5055e00681570496097c93a930e84bf00340d1824b0642003c71c824f268a38fa0abc25f001a003c0b081570bea0c7a0abc157056f003493a8273261d097e0ab800d046e09ac12f8083010a3a1a12fc00f02c200840068157046e09ac139814f063e016c06386d70fe21b040a985c923de39d211bd275261e00320abc021001e38fc7248e3902ae103c72541578402003c7248085001a068c02d80c7266a1b6c1f18e3d0fc209cc387930906490086006800f034618ac30f826506420c94199935105b9003600781a300b6097c0068e4326a6022493a8165087e00bc018810100423ad41ee83db1d62038c206842508460f7c19482211bfa3afc04181910632031a010c00f001a4d4c7218089034605940808023005e097c21f8161010a008473793831d0208dc2e48ec104e20adc0ab81911dba3afa0abc05b02ae031a15bc4171d61055e02d86db0fc21bb49f4813680430214007800d1c8602240d18165021e384c94a816704be10fc99c8e9326221b0c3f986cf1d724a9c6fd83e5012d003612f800f0346016c010808d001a019c9c1823700e6055c05980c303a2108c2a3874507b21124246834306a20f7c93a84a11c8e3b1c1cc8e4b0ebe12bc32f4157811a003c0d181571daa391c0b2803107ba108c9af4157811a068c02d81570b26059421f803102020f741ed840d08460f7c18c80c7010601fc15b431980b61b5c36d87f10fc21de4376865f1c620c6476f465f875a10ea2c9c00f0346016c71f8e1f25723944077841f018e1b6c3f087630cbe1d141a183511c8a0ea41cc848d092a151c7274157801e068c02d92751c7e4ae472880ef083e031c36d87e10ec6197c3a2803106860d4472283a927b501ce21291f0801b008412f800f0346016c00680b30186074421185470e8a1124246834306a249d42508e451c7e391c71c8ec7007e08042c98070801b097c1e2800f001a3a547238e7301de49d4039400d84be00841e285f7011a068c006816500620f740ab842327e100361e285f7001e016c7288e3f1c724c1c20f80ef0402197c3a283511c8a0ea493f86b3001a07b232fc4230cbd17de00781a300b61094a06874500620d448e78e451c7e391c71c92b9007e0ea4077820100e21b043f886d7018e1044725459b8bee38d20a7ce971cfa172474e40218042097c9674021829e47c401042b196260c34588402184be053c01086c524ea10fc1e28e951ce61124039c6c91c5900860a791f1029e01cc93a844904be10fc315861f078a0b84010826d05623a5c73a86c91c5d112600781a30c3e18a40e885470e22150a21fc1a3254e2b42158c34b082e02141e2808903460594080927500b6031c36b86d90db61fc43f987e10d821aa4376870f02a60ac4711931d02710ac604481a302ca043c080927500b6072400a803b1c22382c10082b52491054e04481a302ca043c73e8e0f262239a2010c0890346059408780310036008c01792750bfe039411085910b6616b407380210a8e150c9a5838f27c61c2a010c3c5001e187c31481d10962008474b8e751c5e3b641008495056a2cca010c05b010a105c0108e891cee503c74c4073829e003c72491f10696105c12f800f1c7e03bc0d18e390402054c2a180730aba3932039c1a30a8e123402d83af07321d7c3f886c100e5054e0078e390402054c1368e3d0392105c042825101de016c0e880c70dae1b6c3f887e10e521c3c973828482a70d2c00781610bfe16cc72583ad02a60f1c5af414f84be003c0d1805b01ae0374071840d084e16540e882b124ea05940178101021e088411b814f1d2a3b347168e15010a031c36b86db0fe21f8436086ed262204dc9f48e72829f097c07180d703460ac40b2802f01ba053c143c5a703ed08de9d393c31cf9053e07180d70346097c1588165005e0884087810124ea003c21381d10b2a103402d83c50dee020c06386d70fe21b0411b814f1d2e39d49888e16846f165473b8e1926223a620a7c34b081a097c1e2800f084e07442ca805b01c6035c0d182b102ca00bc11092750202043c37b8083018e1b6c3f087630c56187c170862909624a540b083ad0e0a08dc0a783990b224c5410683e5050e488c10592a70366387470342b1801e109c0e88595081a034407180d70346016c71f8e491c96391c1288085029e00841d680c707be0f841f285910dae39146f887f100aa02ac3bc8223087e488c2a48327037d097e00781610346016c302825f1c864d4c760808902ca4ce401882b1010609642e48eb507ba3ac420684230b2a3ae475f83ad032249ba158c25f06520984740425f8c0a068c340867f04be0ac49c182630b8a0f8c04683d907ba) (ReplayFast.packedGroup 6 0x3ad43058e6f1d2603140cd84271d72150c2ae8ebb084e151c24685430a9203cc207805f1d6204861a583ab045503167378ebf09ea3a4c0068ddf1cb607f40398e931cb619fc7408243044a2c72059c26d0bfd023e186808e80e703ec031808b00e601d203bc23501d649ca039c01d009a4dd410f40698cfa003c933867f001e01a4045826d043a08841248025003a0f140c5808102964bb4039932304da022c10e8223001a375c95b932924e101ce00693231bb501a60c5862b0c3e01a406f80e10bfe16440398e751d0e065c0cd82e11c5e01dc76c407380d2038406f85ff019a03640cb819b0166048406280728243033406c800d018a3762059c00f0165031602680c18b6601e2034c00f078a062c040800d00d2379473a8e8700be072417880bb1d0e3a5c700822901d6084438c87f30db2031c76b84111d9901a60078069018239a417880bb1cd639a473b86810cfe09142038df507ca08a45cf40c1801e01a406080bb01890406207931a818b109c2a3848d0a86157402f83c50d0219fc122840702020bc40628e991c0608a45d58ba502130f1c5cf40c580be062c040840f021237e470280f3018e1b6c3f080c51bfd042617883e5173e08a41178e568203109c2a3848d078a062c0408e7d1bee3a2474580eb081e031c36d8e850fc203161a583ab2715030605980bb809a018c99140b38d0219fc122840701660bc406080bb1d323b7c11484f51749030633f82451bf2381c27a86ad174902ee1f28b9f193608a427a8e9a816719fc1228e7d1bee3a3474484f507ca1ab45e94069878a062c040800d1bae379c6ec8ddb00be03cc20782f10392031c36c87f30e3208441128dd4801f003c0348e430166394434793b6816709d49c94077856a041c12d805f05e2072460a81f10a6601dc389408f983a30541e38c0e80d3020400792ed0c0a4f3c0478eb51cde3b047589343069616640cb8e2b020e01a42e487171cb6010c00a86a90fe61d8497093e080d3181403484f503363afa047c61f001e181431385ab01be034c315808f1cea3b6c98680b305c238bc15a8c1b05e20c347438281185d02ce0d293d2811f003c0cd862b0c3e02ec170800f0c0a189c2d592ed0102037c06986810cfe02cc3708537043a088420380c50446070c08381010212048427a808f2762083205dc197001f003c00680c11ba5003e007800d0182377a007c0810c0a003c0458261043a088c29b818b0182003405d8de48183003c04582610182088205dc00d1bda106c6eb805f0175023e15a8e311bde0c5c04741218a6e081409081471dc6051473b41218242318a0a3c5991d9e37fc0a2c3e50be63122090cc75078e311a080c0811c6a3b841e48e671daa041c08040c181fa0302084cedf1da6399470381018696010c1f280ed0132005493586d0818b19fc3408407278a38c46f783e519360c5c62140c1804a007403a40bb801a375c6f38dd51b96096c02183e501da02d63728098801f189c30f800f0c0a4fbc0c58eb51cde3a0476085c90b563ac4034859902aa333a03bc7a10de204ea007c0770c0a4fbc30f800d0c4e16ac0078ddf1d6a39bc7588ec100c603f42cc85c9018201a2007c61f0c0a189c2d5807727de18ac00782e105e202d473a8e2f1db64c3415a8c1a816b01dc30293ef05e218ac30f800f05c202cc05a80bb01fa018c30f86290a86151c25684d300f502ee17880b5018a02ec60a40c58c3e189c2d580c51cf617243a58e6d0672321a062c2b51c5a38d42cd85968177034406e86810cfe30741e38c0f080e100402691f2816b00346eb8dd1016a37b2059c2f113c613d405d8ee480ef18149f7862b0c3e003c1708e811d0e39a471282b51d1e36f4313861f1d0a16ac3468c1b18c631d417782eb09ee13c434585c70b82478a039c62b0c3e0b840068dd71ba2377c2a08146801f003c30293ef016601940398077241101ce032862b0c3e01ca060cccf02a22c3497c80748177172436f40b3801a189c30f8dd71bbe37946f682f10b9216ac2cb8de280e70ce416c8073027d01de97c926080e7006c930400fa57218140068dd91d0e3a3c20d8e6900be01940078077018e01cc7444077801a3764747841b1cd2017c07e80650db61f843b18e8506961a341cd83a10746123403b801b028101ce0768df700430134991400f801e095c12a8e6e801f172c740400d801a4a5c0108073001d0086006800f034609bc19282c91b7e003400781a304de0c9416a938301764afc76e83e2801f00340d180c5011a003c93a816500620f74071930e801f03140468021017602cc060800d001e068c71c8e3f020238f41358321064a088419382af006605141ee41018042003c71f8e390402391c05d80c301660304006805b02020c7c98392e50d660eb47254101817602cc060800d0346056a062c00d034603140448165005e4b6c06281a3004200340078161056e0c7c0a792a7253e221408085c904523802080c08903460594080929502ce00349608021017602cc707815300760482062c021017602cc060800d001e068c02d8e391c7e0804062808b241e09ac110822306420c940e18eac818b003c05d80b3018200340d183e302b638f205dc0bb0b2a031418c807380e64b3a062c0bb011a068c062816500620f740718236818b02ec010800d001e016c313861f1c72)) (q (ReplayFast.packedGroup 6 0x4fa090c6ad02411c1e1a2839a8e0b09cc1904703a4261612380c11705511bf622786f78d520cb237ac51b03791bc61aa83530c651bbe0c686ac8ddb01b494183c48dcb013c8fe46df849e07f40758043046a1b7a0a2c05302fa0512370c65905b10b5e16b862505bd1b7e03f92cc816b01fc05a46b380c21aca36ec0f11b8502b612d80ac8db7106497046d980fe3b222a0c00d0a8101c602d807080db016c036406f80b601ba2c1c6370b05161631b858482b302040ac41eb80be07aa04cc07f0131084e041821282bb02040ae439b80c20e6a04ac07f01290f3e04283ce873301841cc43a180c20e820f6c05f03d904ee02e813a8273017409c413780ba04da1e6c0850799025e03f809688db18e423644718c7211c2237c63908dd11ae31c846a8cc318d433046658c6a1992234c63908d1161e31b85868aff18dc2bf45818c6e160236bc06525951b4e3f487dc8d9f1fa43de46c98fd21cda362c7e90f6510fe3fc843e8d6f1fe439146b58ff21bf21e9c7e107a51ac63f087908d5f1f8438446ad8fe24f1a1e4c7f107911aae3f8876c8d531d5c3aa46a78eae1d0a352c7570e4d1a363ab87028d171eb43d5467b8f5a1e7232fc7ad0f1518763d687768bef1eb438045cb8fae1f222e3c7d70f7d17163eb87748b831f5c3b5459b8fae1ed21edc80507b5165e40287c287b31d241ec45958e921f522c9c7490f4514de3a4877e89ef1e843e944f18fa21e4a1e5c7f3079512be3f9875a89431fcc383444f900219ea224c7ff0cf510fe3fb867a88631fd433d441f8ffa19ea1f1c7fb0cf50f763ef861c87b71f6430e43d98f02113a00ac6b500290f5e357801487a71aac00a43cb8d5200521e4c6a500290f16083805d25550ca6033935c863f148492243198ca2495a177c08b246102be04380ae8157021c05541f580ce07d216ac08d07ad0ade04683da83f3019c0fc41f780ce07da0fdc06703f5088604582208437022c10d421d8116087210fc08b043d04fe032813e80f7018c03d40a9810e02a2053c087014d050e0328142828301940a0407980c601e20afc08902bd058e044816285630f0c03b428780a247ea140c00d1bd909fe0068dea84ef00346f44261801a379a12fc00d1bc9095e0068de2846f00346f0422b801a376a10ac00d1bb108460068dd6841b00346ea41f1801a37420e8c00d1b9d073e0068dca834700346e94165801a377a0b0c19702b7019494741578fae1c920aac0ef2621051607b80870152029c0dc8145036d054e35191d6829f01940cb813e829717bc121414784261c6438e87f30f421cac369827f012a0c9c11341458d464762090c779087904262b081018ac61a22063c19b0aba06e2062c19b0a8d03063428340811f440415a906280ef4a5c00740698fe21bd2010c0150d621c4a007c021001e0224006819502ca008c00d92611bca377c0428195252a05cc0b392a724ea00346ed8dd12656372c6e7825100ba063c0208069012a1b3c3f986d90202379a034c00d044608a499e8dd880430084131938300ce003c93a8089001a18ac30f8195254e03fc034929502ca17140b9802f003610349ae81f705b60ce414985a7044603046fe8de31bca37446f38dcb1b9e0184042818f01da01041f280b480eb00c41c84021801e02240ca81650036008c07f92750c56187c170800d004201d46ef4021811206540b2801b00464a540b992a7029212ac93a862b00420aa201bc00d1bb9008607f833900ea083400686810cfe375c6f28dd1056a0f1c203808f1845003e00780211c92391c030841700ee38fc7218e41001a374c07d93831c7a095c95c806700ea38dc00d8037009a014411280c51be2391470f80eb07d2063c05a40778042003c9c1860527dd0086010800f00d23a4c0068ddf01f64e0c7408eb500ce1a0433f80751cb6090c027804d25f201441128e131bf601dc7574069801a01a46ef4021804203ec00780670c5601d402782aa818b019c0cb82cf027d008606282f10042003c9c1800d0cfe376c96780c702122d1c63f827904862e92084c00d1dba1502063c00f021200749c180c701ee021c0068ddb00ce19fc1388dd5048608940538ba50352481c2a0410984e2019c14340c7801a376c6f286810cfe09146e5822917562e942038108818b003c9c1802100ce00346ec80fb1d0e39f4340867f00ea090c027804d25f201447078df70d5a3a0c03bc40902d20fa453f4021801e4e0c3028dfd00ee0084034c0ff04c6019c034801d03ee16cc03d402185e2062c9c192b9001a37946f6841b0b9232f40e787f31bc61b643e7834b004200346f380ed1b9637b42e488f7083603fc13180670d0218a40398293044608542fd871d0b221e840fb8773003a00cc1e783df08620f840548c951bc205f42dc83bb090a0e4203bc0ff001e4e0c033800d1bb24a2c007938301fe098c33f8077001e4e0c19c8e7e80ef091c1494073801a0ce46ee406981fe4b22010d3cf018e018447985c91da9003e00780691c92008403b93ef001a01cc6e940779c72066c21385430aba39342a3848d0a9238fc72580f3081e017c0908e46804301a47248085001e390c71c83c5004238fc0068dd30cfe01cc71b8e3d048607f411282b08043390c0e88e3f00be393c9d0800d1ba6018c1938e3703fa01dc0108df080d3003c33e867f00d2) (q (ReplayFast.packedGroup 6 0x389c453893b0a3e0e0420448a78a92035c0698089129e150c0a8852b21352236288882505fe18d43ec84c3111a20a432191c50fca10fc2ee85e112c92236261851102ce223417f8635114e37f471748a781aa00ac0fa82ff0c6a022433187e5087e17742d68969107607a4842488d8a22130c17f8635114e10fc3f286631119229e2ee88a69c670bfc31a87ed0892198c6fe4e31811a021c0448fc1212e0f9484c4e2987da0f847fd47d98fb238a2468c5e711a138ae22786a7256938a670988249c4b021c04585ed048d388e26c84829c27021c045828d1c2520be34382448fb31f644174e1b810e022470ac5211b9304bc0c247c589721f124acc519099a1fe227bc4f726a92276049892a90c309d4305485d8c6a0c5c6e447d99bde0b9c42e801906720cd48ff87d910c2256470a486181aa00ac0fa808b0112410c841908721163cac15a8e248fb300648ff833506721f6406a802b03ea022c70d8e2310c238a47a2820321dd21864308151113938a60ff81fd1ead388e06a802b03ea022c85790b91c463ccc712c2011119386e19a8339010e0bc449bc937045e08947f64e0790d605444914959810e022411782251f7d24de7e8822921852366105871291a302340438406914315a42c0489781aa034c0468325001d20ee70388808fb306cc064801923fa035401581f505fe023404380891c3620ec291818506720cd419e811f025e003c34485d70bd6225c3ec88d9114238944ac489781aa00ac0fa889711a224dc712c1e11c491f6628687d89c37035401581f505fe18d42f18e291c56148441f83351c36130c717c3e31c5b1f9c3324e1b811a022c46c894b1c362572715ce290bc60bfc0438089030a047c097883f109a1f6631a84c308920f8c32f87d89c53021c04485030a26143c0c2812f1269389e2ee892a9c4b022c70a8e2305e242cc79c82012185388e85d904b056a42ba70fc3c709f13876223846a9c37082c1e3912f20b20ad48794e198ad2082c70bc3c70ba53856043808b01123ee483e822920fd16862d086328e27022c04482f91c761c4a709c5e90489384620f859b0afd383e18b88d48fab15ac2ee820b0faa173a705c2bf1bfe1982704d3030d25378e17f8de29c0f05444aa4e038c86380a702c73d0e69380e15f91c51bff1af43f74dfd8bba23726fdc52b09f537e601c806f26fe1b626fac93b098625726f9c6bb08d537c632886709bdf00a4069813e95a32b442344ded8c6a1f126f5c26903a607da6f4c0550155379e5bc8b6506c62d726f2c5dd0be610fc4038dd89bc71774105843126320bca6f0c1d903b618ca1e4c05f038a0f226efc41b069616641d04ddd820e36fa6edc1ff038a078a6ecc6450d25375e0cc80e49bab03fc0cd80e49ba745bc1d9917a9ba3477c3304dcf80ca12a26e5c51d099a249e228923e922b15a42c24907922a241c1b28926922b0d9c1b089149b8f18d4331830326b10b0e9ab84fa85770aec30a82c28ebf1d7c80a841b2021371627a83cc8ebf103c3af41598312041c0ac426584ca0a4a04ad37f0129370e34584489b8309bc0fa41198232473a6dfc05d1d4d36f62b986570c6536ee2c785eb0bda02ba2fac17f0d1114d629a85f50d2136e618b8663239a1a526dbd1cb0d2136a60f490fa9b23159c2c04d37888a12d42354cd18aa21a2c4064c758f0e2022631c69d0d11312628c8688988f14643d94c238a32120a607c61f0d11201617e880496bf17a434443938d8a1f1a1c4c389003e0e4a599c6990d112c4e02a83f906a20e2a586c62f0b1d2b4632f844891ef1a6c34448f38a5623be282855091d31f9435f47c38bb21f0a472c7850f6215fc30b8468914714cc28048878bca1a22402c30d05ed200e2f886909003196425842db8cb20b6a3ffc451090d1ff635185648ff7107c2e585d28ff3114424247218b2e1c823fbc7e50cc91fd61c0858e8fe712cc2b247f18d3e1a223f4c5f708911f8629584fc8f771eec3d447df84d60c823eec7e523891f6e35086888fb31f9c2358613238904b609684888faf15c42b780348f7f14443df47d58b2e10c23e9c2891d891eb628387ac8fa34da419647cf836206ac07247c9825e0aaa3e2d35923891f0e04280830f691efe040807f0f7b0c140b747bb8fce47123dac5690ba51ece351868885f70a5c18b82fa8f5b111c27f47ab810e50423d1c05501511e86710874506a247da0c5c18b03121e820c5c18b208e0644850418b831e062c0c990488f4306340c5906a8ec34c2c3b0479d81e203a40778ff28f270e6c22080708f23404c2cc900a8f1701340544781822a053a3bfc5ef08111dee07e877980a247d23bbc18f056a04da3bac10f032a05cc0af47738102017c12d818b110d1dbe04381848edb1484344476b8a361002047c08f22c10cfe19f86888ed3066497147678da61e6427c433b86761a223b1c29b054d1d7e20a90128eb700e41d983ed00de1d5e9bf80968eab069409f474b8c121a223a4c0df036d1d0e28f86888e6f17a4123471d834e1c72395c13302220a9a394c4cf08a24962393c34507311c562fd85950e291c96378838e8e47144c227471d84e6481a38dd27d02451c661f680968e2f033c06683208e274c64218470f80660e32385c66f09cd1b8e09c86e90dc5051e077824d010608a401c81468e134c9c03847018e02) (ReplayFast.packedGroup 6 0x7f40ff8f6885bf199c16f4925909220d425d8840921b019422884ac85bf0b7c8de8065121a41e248ec4af06d52466033806520aa16d62da88d1903a2344413490d921a124c8d5490d80ca0b7c486491380ca243625488408ccf037406c854285bf16f448686670cde12cc0338065004e005c48984d1109220d441e86450a1a153c3d291cb0d2a0c2416f88270b6e2074427838f03d20d9487e491381b203742a2866f22f924362d8885091e336dc3d248ed8bce20e246ec30f2486236619588d58d52203a468c1e910a1232e4288835072e2102463c20103fe4302462c2011039230e2f688c1961a0a9a45fc06700ca0a6c16e48bd80c63dc4100913e873b1b1c3b283ad07391ace35981ec915718b431881dc913b0d141d383988e13071412e81ec8b2b10e4384877c809b01342ca47718eba1dc244bc0e101a206fa448c0d1019e17fa441c3f910fb0d4416a487983ae07d227ac4f502b904ee0c4810702751c5602e819126a917ee22b835986b218ca2cac0f500f109ee0308599010a17240e4827b0e2a07b213dc27b09ef084c38f85950bf509ee13d84f70bf521c620f85cb0b991e6e2e5879a90d71f943d8857e90cb1144423c6590c6520a62ef882890870d9441dc5690afd20a61b1857e904b0d94472461d8c3a1eda40dc659094d1c4e14f812905550bc6282852b09f109162f780a5048901d600d80748463015405740c18be6167a048d0f122021724884408f9c2600a63ec80291166232c6f780d5005607d4448808f03d223c42d688ed03c2413446580d501a60ad419290cc811f22cc043808b21e23f6411790b08053023c01488250366206c3ec86a300fa035c0698089108e05442a3909b0122082c29989448123022c04490888053023c0d980290fb2231c4418231010e0224496809305e2255a047c029011e1f644148297012203044ab88c7010e02243898e1511051c4e49680870112024c178c1511f8103064b0896b12ae141446385dd0416147c4ab82ff010e022438981511b92220a048c029011e24f404889610a1a231c414808d010e179c203852312ae220c0a8889d12d50246014808f0fb202442dc88ab125a24f4463802d0032259c1c8836703c2433a048c92d127a2584016801910762472047c7d9010e00b400c869d10e2023c43582f1108637c443c84b310ca0e2c04889351226252c4928507088e0d842348ff90f061e5427c83e522d902463ec869d108621e4438808f10d60bc401680191be221941c580c105fe230445e8091117d03063ec869d108621e4438808f10d60bc401680191be221941c584b3112e230c0608091117e389c43e40c1917a030443e48c391822434499891f018210bc282854f0f4e3a9421f48a783c2161a421c871108503062eb91e9018121f62868639107d0bc634e80d701a6021c04580890632230c29f8fff213644b4178822922ce0cdc8a2408f811e21ae06980c90371023e43e85230a42140c3ec886b105216c404748818bb63862047cdef01aa034c0468325011e220445388c51c1e24cc4a882ff0c723792453c3c70a562492440c95d0a56255243ec69d112e1a243ec80d501a6181c192834090f3135c6f848658a462192438c48d10521f6406b80d501a614fc1928871062e459a438c52d0a66252a435c0d5005607d2432c08d010e21941dd840290cb0234043802d003216dc1c78402909b18c4154483f9b86154241dc38b012310bc1b0916c80fb13546f840298fb2209403e884d0052024443247c58c821f12118c51b11a1024646a815101160224844820b11b900a66f788970fb2209403e884d0052024441d8231188e252a118c63501aa021c045802b0112142c0a8829705fe42247e090450462113c35382f5056a07d4842483b904a01f43ec884d0052024414b82ff010e02242eb88470a1605443898fc1045e4202048c87d10f2146441f864305fe18d4468886b0a124d6a014c82500fa1f64426809110e218d441d80291102145c468891e91030a5c44640298416177414b82ff010e00a400c808b0a2a1c4c7ee81690266409241dc82500fa1f64426809110e2021c04488d11256024c41d8fc090e321c444088d110d5220614b86350a262204446c3171bc502463ec882500fa2134046808b114e146c46c820b012221e4446886a81230a5c31a820b0bba140c17f8de3089e1c4c18486a50122381a46cc82500fa1f6442688a70a3624ac41d8e30914f140c43e894b02a2257444ec29705fe177446c484d83662132446c3c7224d0f761ee83158cbe11a203ec82500fa0c5470d881a907f1774440431590520c5441f850d0a0a24ca41fc83f09860bfc31a808d010e198c3f2843f0bae178c71385538a46101a18ac7d910e214342618e330cbe1a2c18a84c30a1a0234043855710f2111c234835d080638a4435431590e214342618e330cbe1a1c438850d0a92023404388790a4a111c234835d080903062f18e2680fb20a46f787d9104a223431a851105fe01f42f0844f0d4e0a5c18b82f502a2211a048c0c1012609d411d407d8c8614442a482ff0c6a0234043807d011602244538449087e1a2c3f291c5098e12f444e82970a22082c6f1908920ae3f748938315062602446ee840f0832154a44ec4b302ce021c0448df5128a2464228883b24b222747e048a7811a021c2eb85e30bba)))) (q (q (ReplayFast.packedGroup 6 0x149c03291a922aa41d40788413049e0644333803d113e036406580590aca1a8c0db816702fa403c03f82350139394e2938dcf00ce01941d783ad223641dc72991569cab036c06c86a30645394e20e80590322125440b800581de080412786ad1b7e1b04002806c9133080444c4e4f81ba036c013874524ee003a725c3a31249390e24888409c7f38fc7219037076e40d2721c3af075a40f271fc0631c7e3c3271dce3b0ab7156c1d78e15875a45ea2add17308b70edc8b843d18c12156c6e642b387460acc1e8845b1c2a392c1d683a9075e393c72191a09c9f385472583d108b61a7c1d783a9075a00341d18e452341392e15983d108b6385434f88191c960edc6f7cdef21c5392e00683a323520ecc725919a9c6f09d4100893a9c2b116c1e882b30746018c70a8e371ca63e5c7ca83b11c9e3e1a729c0631c2a38dc1d18e531f460e947278f8c9ca7018c70a8e3707460eac1d38f8b1c9f1a7c7254e4da4aa1afa725ce431c8b25843444e43804e005c2408e418a360e2a71dc0631ee23ddc1d58f74872b093c0e28235016a02641ca86d1265e07b271bc0dd01b20194314861f095a151a70ac0631f523e641d58fa49b9b181c344458988fe162222dcdcd07a20acc1d18063004e005c22d8e1504fe3e941d28e371f1d38562ae83d08b13162470a4e1da8160852483c41100c6241c7ac82550c0225943038f911f1209ec7b0490781b600942f4821a8b1311fc4a7455b81ba018c0138745093f0ac412f449b9f3a0fa477d445b80c637347cc82b3004e008c24f84750936116a24fcdcd00c60f447cc82b30746127a2acc5071c39127e0318f710ab6156412b80dd01b2151c266849f0d120a9479e86330b12018c4a78f8700ce3d2c3038f630bce07f44838de69b9b0f446e683a9076615748d54dcd85660f442ae800d0746009c00b8e3b075a158c8d1847f071e37341c54e3b804e005c8ce8e3788fe0e3c1c585631b9b17ac70a4db783fe434a496d1c51b6e1f8a44fc0d9019606e40df816702fa0c9c36f900e9033019c88b892d2229199e87283b721c50f46333884885670acc0318f0d00ce40846f7901c8567199c15988488573080444f42b385660ebc1d682b8869f037406c8546869b16b446542b9a07e157481e42b380c60ae4159801309aa38fa159c2b900c63c5433380631c76123403181d107463c4c15989590ab2156c71b42b380c6019c78180651dfe373478380591032257c7888411069a0d3c1598f170c0a3c1403180671e06227c0fe8f00869f0364065806301e60f44782434d80ca018c77f80d90196063c4a58f088573018c78a83a30572004c49284e91e250ae60318e40839b018c0338f0304ba093c78b86051e09072e0e681cb07b50ace2cc825d25e64bbc1d08011069e0d3498f82b9056647141ed87e29c83157471fcf131c770eac7884e379e2225744a7868880171d94977921725e6002c09c46678a92199a71ac543095138c62b485d90b0122a633288588ccf22a43334e158046005c8f481328ccf018c6ee86671f49378e303874a915337741d1801300ce385445494031bc638c41d48def222138ce06c80cb00ce44444a281b9067205f41938167229e1b7c8034e3181ba03642a191aa9bc737746f18e138752438a6f1ce1511520e8c00994031bba437a454cddd1bc60ebc70988a89c53159c2bf48a99bc60ebc6ee801300ce22a487381ff2235378e0098de31bba46a2486c655121938566ee8e152069389e28f87f89c2b37741d78e15203d386634486a112893856033902303fe004c4548e138cca1fb434585549c1f0ea48b64e07a30602b48514dfd8b1a1a226f2c6890bce0e326eecde51bb9204e40986ac9bcb0edc00988590cca1fb43458de50aa137d631e86909bdf07fc40e4de58a0a21126f1c4c710b137762168ddc9bbf09741278f9b0c0a3d8a6eec0630cce3e62623c5ef014a102a4a5c335037d10b621a842d07560eb44a586030746311a6e4c30d24a5370e1918f82988f004c06e80d900ce01940318059004e150c7d48f531e523eb412e896b1e5e02040c48283270e1d147d08ddf091a13a24b5c02301b2473a4a5c3a5075a037406c80631296150c7c749678a424f2a4b2c0dd004e23b24a5c3a312ca259c4a54969831237724b3c01309d5252e1d5894a92cb0eac4b389651295259e06e80d900c6150c13f4965874625944b0c027002e179c2c6838c91db179c16a481580c601fc04288151de60fe47b945b5902236fa16fc25d049e3dec3028f5e80270b7c2da866f00260e8c4b084d111da16c446548ed8cde018c01b866b1ee22554476896588f61a224b0c3a300c6009c00b896512c23dc24b2c3a300c6009c00b83ad074a25447b7479392aa3dc2009c5bd1069001e00980070f25229e2f088a692c30eb41d985b7071e45a2476c849085e23b24aec95d075a0ecc817495d80c63c341d28f0a92af14149824955875a0ecc8b449518b6e0e3a3b0c761012d253e01380170b1a0e3a327c5ed0d1116d633388bf129e193c03385b52239253e32782df1297199c48cc0631f520eb48d748d1888a11a2327c067117e251434e82e70ce237c4333864f124a21044688919092644622dac5b5106922fe32982e5117d251606c893d819606fa49dc06700c63d2c49ad0b5040643da496c06700c60eac1db8f4a9257) (ReplayFast.packedGroup 6 0x37406c84130a863e62020c06300ca3c8c08181c11f2e0a0c12b851d0366158c2ae8f951f32010440b82b31b9a3d8a159c06300ca3c8c0c8841300ce3d2c06d80d9049e03cc98f82af056a0c8c7bf404180c607047cb80651e4615747cc81911f2a104c2b18103050606cc28e80671e96095c26680411e5a02041598dcd1ec603cc056931f255a3dfa159c06300ce377c7a5404180c63e540b380671e96095c1d1805902ea3bdc344807f008203b44a78f870e32181c3668f63049e1ab2141c06700c63d2c0328f2301b2032c01180c7036e3e6419c83351ec63dfc7ca80f3082602b419d41c180c60e8c06c80cb004e005c259828308ba119c2628f8707160acc0e0851b03710cee0af8f2c8383253c03182570d120cf40e0855f0d36373c4a342b387460a0c22e8027002e018c2338f870716253c29184b300c6095c344833d0566149c48942b381b2032c0318f990abe06fa141c0630966047c06c802305063bdc1598f2d02be05ec41e87f910810ace03180651e46047c1418ef70966040c12b80dd0196005c0c481390dd64a8415980a9014e17bc19d834d069e24bc49f848b02a2220c7c984f50d123e642af9202869f17bc03284a90d120cf42af81c0869b018c1fe8f9507623e1a19dc8731c4e21b2159c4b3023e20f442085210ff10a0e03180651e46040c4b58f2d03121b8c0e8409d80c60194791848d013a3e5c248834f1f31074602081690245051e01380170a32390204ec063013a12347b881470a321a7c0318f9504ae0e8c34485e7107225844b28f8707c23e4a0a3c3a30e1504063168488813b0e8c2468063124a3e5c2748013109214a44224005828e0014031809d1ee23dbc1d28f74813b051c002834d013a036408080cb03720e8c097920a8203051c002809d05660364032806300b215240e885890506095c7c38f231e1a04040c88f95028a104c77b807f01da0fb43038f63049e0482141c58900ca018c19d82831e42064408089071f150a0e1a283a5067610742c480d900c601641a684730322125408081451df6181c7b38283270e0e842cc86011f4d0a0e03f824f01d60a0a2c4c023002e146428e8133069911ce03280631e420e561d28f24869b018c4ae8f108677149c06e80d900ca018c01380230c52187c0f88745239e12c424a8541127d07460a3800500ce018c0e6cf4b1e920e947a7414780ce07340a383b3222a051c1d981cd1bdd026611a8098828f07340068005013a0acc8b4902f03a215842b1868900ce443c303914d0402019c88780db01b2032c00b80250c0e179c2f4860112ca453410d80ab233e465c89b9005039217240a341d1a33219bc20980f1074613a42468067221e019483680d9019606fc0dc833502e6381a0e6c3ad075200141598065039a210424a906e839b0eb41d4800520620eb41d4800522da073471990de839b0acc1d683a9000a0194837819100ce444420e809d00b2008c00b84cd0266437c0ff851d001a1a7c344817302fa181c85390070f3a453c0408235049e49c2002c3a3004e005c002838d0d5e07341d1834c839b0acc2938065013a0e8c0138017000a0e2c23984b10c4a11fc15540058cd60274159852707460194002847f0cde139c0e686290c3e12c20e6c3a30cd602742c48005839a018c78882b30d5e073419d8715092a064428d841d00ce07441ca8fb107f2408c814800520750e561ef851b0e2a06440e883952051074603181d11bc51c56032901a8677073435782b300ca0cec24a901a8677073403181d105661abc20e866b013a019c03287152036408c0c8833b1f620ff41fc83ff20761d2c8148005810a0164002433b80c607441d183df007203a41ca90290c0e379419d80672046036c065805905261814111904104ba02d26f2c47b24150e56074803900ce408c02c8201072a407a38ac0631e21073615986af083a19ac04e83a3075a1c541c081cd0a92482a0e6c0631bca0e040e680651dfe06440e883df0746016409080ed1dce0ff49058563110d379603f80851dce0fe478747158d5e0eb4031809d0566019477f84950746009c00b838f08f6018c0e889611c32133442046af8cd60e8c04e82b301b2032c0318027002e095c38a90350d5e15240df920b067a11ec4438de48d5f018c7868e4300ca40640c8841301e2019c81083a300b2009c00b8e3f25e60a0c35785371ca60e341ef843c9ca715e480e803d03fe07140f24e4380ce4084127825d204e181481c4e3f81ba01fc0428faf110640ca38ac06304ae19ac04e83a3004e005c23f838b0b13162434f87149297082c8e446bb8d76199244fc0650c5a18842584899908a14ac4244715a80619b42c4466b813a018c335847f1e0e40ac1d6902c8cd7018c01b809d07461c54335902c8e2b1c541d18063006e02741d6866b1e0d1c560318037013a0e8c815866b804e005c1c585890ac619ac27546e78c62189425843d18c82471204ec09d1c7e0f4406c80cb02fe06e21e8c023002e147428c8132813b0acc2938dcf00ce019403183d11c7638fc04e8899083a227c7b48fa31e4e3d44079824f092a205c38a8f410dce07140fe81eb055e0ad47c1894b1caa15924a5c0d90196252a44fc8990a4e123c489489980c6149c6e780651f2e390c791409d8a4e373c0328e53103202741db907322a6124444c409d9032)) (q (ReplayFast.packedGroup 6 0x46c8e7409d926a080404e4283832e03dc97142278846150a0f2c1152501051e2f48292826f147434f8b5e82470a6c2fd40ad821a0b1c09f4047838a07ac0f284a10e1901062ef857e807718fc2b3886b0cc100160328041000a00ec02383af075a41da023c06500c63c9c1d58f2480770194031800503e2011c02083a301b2032c0338027002e02b40918f1b056625140dc803b064e0ce40b38f1d241611ec78c86890dbe163419d8ee88247019403181f10746009c00b812300760e2c1c682b3069d048e09b812300ca018c0f8803b07fe0b7a09bc0d90196148c0dc4123875a019403181f101b2032c03390531f6e25140dc8de3209e0c9c0b386df20b902b60028041074600ec4b08041000a00ec03280630746051c0f887f080b30a6c155403b80ca11cc1d483ad20dd001602080ad067e01641d483ad000a15748d18191026d00160568047008201641d6866f000a00ec25983a30245072e28f8488826f1524002805900820ea405684b30206047c20e849502aa210411386f309aa20f42c988590a7204dc3324059867e02b40238041000a0e8c02c81cb2416047c06c80cb08a2122429081b883970a0c2744059815a011c02c866f10b1016619f80ad09660104002811f0746019c32e80591082232c2738495092e146424491c50c4618b43f185ab2396200a02cc0ad09660014020811f12b220f433287e50f0a01641d283c880b302b425986650fd617043f18005023e256441e86351022040c020806700c601641dc83450092118c31e8f4f2396072c1eb921702aa1ddc34a412582721bac93e81248247048c91688a8879321141a6c507088e11a2091c4b302062124275855508ba155c091815485070a0c00941378fca141c2238136867f0e8c0568047067e03640658027002e393c0dc82b3069a0e2c1c6834f88f637f21a6ce4f0a46391219fc3a3015a011c0a3856312c2393c34442df8d120ace19e894483a3494433241378f0a11a2056c3a3026e010405683ad075e0ea48d08147001a07446f1915683a3019c462911a826f04dc02080ad075a0ebc06e80d91082125429f91bc8247144438d86ea815b02b40918e4b026f037406c80651c69048e02080ad074e0eac0318f8b000a124c08f83a3024621644208027002e25644a84123808202b40028493023e13144208959107902b602080050746018c7d183a508223e3416f833f028e074409180ad0206018c02c813725861bac03f8085000649f477e8f9f07f20aca091c06304ee03cc6f18f68815b0e8c03180411f460e947c6833f028e001408f80dd01b2064448c81230159074603180411f46011c0028103082207440338f5101b6036415782b51b850cfe023804100c63e8c0028103082207444a242df80ce018c7a8824f04ba3da43028faa83a3019c0318f5100b20ce419a8f691f06093c07982b5031e204496141698c4618c41704123929e1fe42a340ad80c609dc3f84047800a018c0568123008e3cda091c123069e018c056800500ca3c7c0818f75008210441d28f6f03a2064424a81690dd6019c7a380591e6e07141e5834b1ee60fe477980ed05be36fa113c9591081048e03180ad074600140328f1f020638ec7ba804108220e947b781d1032212541a68f5f02d21bac93e803701b2032c013801707160e3422e847b0b1a0cfc79b8047044e048a1a7c1690dd649f4056806300823dd41d28f6f000a019478f8103074601fc00188151de60f7c159434d80c6019478f80671e8e093c07985b483a302b403180411eea38ec03380651ef21574216801312be074446b82d7061239320e8c01312be018c0328f1f00ce3d1c15a8e4c82d302b403180411eea38ec00280651e3e040c0338f470eee05547bc855d085a004c726895e815b02b4035881c815b01041d68067015a440c9d690d2815b1b0c056834d000a01041d6806520ca040c1d1927d261600ec06c80270046005c0b4838b056611747fe812303a2059c1a7416981b2008c1ef83f91ffa025c0b38169069f057c84c434d800a01041d6806520ca040c03391030d8200ec8bb808506960f2486942b9a30245e42e4912c8507125442041558322125409c40ad80820ea41d6916c80830104056815512aa45c20aac3a3069a05542b1856100c6095c7224155808202b4002806520c245c4078806721fe016415c91750322104c1a7913f0506093c0aa88130d810d3e056800500ca418408183a3069a0ae48ba819100c6095c4b0834f02721234233847b0e95119e0138017071e16dc270434f808202b48b880f100ce43fc90b86c7275a434215cc0ad00ca41841a691710966019c87f8527002637744af82b9069e0c2415a82d711ad0d3e89f915f066e240419793690cc90ae602080ad22e2149c6ee8067057243fa1a6c041015a156a159c0cb004e005c054838b02ce0aca19dc3ff071902b6020833b015a207219dc60706760ce403182570c120d344a285611b990d3606e802710320b5433381ff114a225444d83c7234a0edc8d3433b8672018c12b874b01b2032c29186f485671174091428380ce22f487f41c1861a3932056ce37127602760ff90c68083018c0028f71013a018c0e08f9700ca3c8c08180411f2a251403180651e460cd47bf818f00ce3d2c19c8f63049e0ad414180f305664c7c056807f1e5a05d477b42b380c6) (q (ReplayFast.packedGroup 6 0x1fe2668ccd10d293ab609782a89d57047c1554ea786ce1ee2752c5231d3923c647885509d4314347194e9f8a5614b45194e9d8bce2cca74dc5f31779173e2b485ce8f73484c41d46a58d4a1ee274cc50d0a0a35da74bc50d0a0a347a2cfc1e90b3d24b6237892d1075359e6e18d6696af2edc0f08b569d2b047c259846a9d0b3a145024e938a4e3932743ce8714153a4622b835a9d1f108c7104e8d87860d742004e8b85ca493a744c79509f53a1e25b8a349d0b12ec5124e8382560aaa73fc361085e130491e834c8f331e643c3834c9aa739fc02a818491bb09e446e4697887e201c34b4d4788460b523c4cd531a8d0fbe22383c709820d84217846907de17143c44e8186c216125f4ce810bc6176c5f44e819a9a17745e74e7f830a03dc0554e7d888e47526a3cd470a1e14146a24d479a8e14246ba4e799a1e143c6904e77878e23126fdc4471bf539d626184c514151aee35d846c9b6714342838da09b17362c6754d9784f20caa6c5c4c719a5349e286850719f1235e5278a13098228c23bbcd3f1b66365c6d883970be646c2270c4e11b0a1ddc6c54835800a20d2409ce751026235c69348a98a1a22a273ace791cee39d273dc5051af939e66b78d85097e348273bc4b9098a34aa73acd3f096e365a693cd730976349a739c4bd098e281a3b7ca0b097e28d2044c0890edd39c63218641184d253e710894f096139be2878505143139ae0c280f7037d39a61c0887c9ad735ac2ed85dd17b935ae60485e31ad5399e2f28b3291b323643494e658a6637d20a4c14909fd398e28685051af539861a882b69cbf014c0534e5d8a22141457f495f8a56257a72dcc67061e340272bc6570aea18ca72ac5330a56365a729ce531b42142c5844e538a0a14445804e4b8c5a188c7254e51885e153a66fce5119be142467c4e518a0a143c66e4e4f8a0a29aa55fcabd0a0a2afa725c1f30b5536562998d949c93120c1ae8e269c8f477c8e24e4586a2390e02b838c9c8318d47174e3f8caa18ca6f1c5d91bc538f671e8adf0a1e2c2271ec5170a22358a4a8c30f12a2152c71dd24706592c0e581850f0a222b6271cc51714d92c0e6ae851716051f1e3e386cf0b3d38de13c91ec9c6b17cc6e692871bb138ce5f0850517c508b62ec822d1c5d205e2f4881695cb38cc282850b15c938ce6ba851115c521862f888609c4f17646e8883a8f6f178421f471586ca1c5418ac3150f6d2be628a8af89c47141c2898d549c33330c7104e078a0e14346cf4af98a0e143457c4dfd8d8a1d3a348c5f30c8a1a422c2c4470b0937be1b388e4845b15a433287e50f624a142c0822d0f6937960f091e09aa7141c289850d1aa5378e2ee8bba9bbf146c2b24ddd803a0ca26edc513083d2b462b3863f23c116762b585f30b391d2607f87490525161631c8ad087e70fcc30e85849ba717c4305435986ae0d626e1c5d91b85330e07180d1198537362b585f30b99359e6b385e10bbe2f6a6b3cc030bc6359a6e1c5dd0bb62f5a661c293198536e62c785b90715233e00288ce9b132bb428b8d4e9a6f0c3c1964d2f84ea090a68ec5db0bb23572661c4250c15311e2ef803a96b7484c2c048718ad217644384ad7897e283229fc53f095125ae0a88ace92cb191c299930492c3131c50647bb8f7615424afc52d1b1d04b628f838302592576185886a9237001448d4951861e21aa17cd23705f1253e070813e928f00bc018822101c61d12492c0df01c2249249fc3790d5d1ed62ec87b4927719241878692926b18448e2492fa46e1eb2496c65f0f6d2496110891980661d1248ac8191011244e0fe859e920f03b405a49018a5614b46b648d7897a131c68e42f1888e0bc2462c44705e218f446247779a4e36243bb8d729197374c7bb47a58f2a1e92462d2350cc122f621282b29153130c23848a5804a036c11048a381be06fa44dd255238916761cb859c8bab15ac2f985d4912b14b42a8487389be1592436c73f052e1b4a435c7d10cc5210e1c2858e90331f9c35f4817851a0aca40ac43f11d1204e26084c3096a34ba408c4c1096a281a401c4bd14491f860ca81bc8f1717cc66147778be648ea3b4c317256a16569b7869284f703c42ca424d849a09ea3adc6491b710e76078839c8e3703ec03d41458cfe051238cc0f3050905b6180816c8133010c04c47158bb2210a385c03d1bb51bd607687188de7112c45146e38a0a1f8236fc0f70ed11b6e076875a8db3018436d42c58a32388a0eac1d505891ace0d0815e8d5f148c623466b832e0502333c5d9122917ee18792428b83143469b45b581d21b62006c00d2421157e04080851c92391c0418e3d270638e4a068e510c4e187c2af416382c600c494a80e10e8a067c007458981b6019401380dd0e8a019c987800e8ac7068408d407d8d3601f22afc5990b56214a2adc4d90ac915561ae8c228a7f206c0b044f5899e120a24bc6b7047512460f085e11b2111ce13181fa858b0b140fc44678c620b72003c0070d65118e213842d834e150a1ffc5070a2a144c56b43d792f625dc26289888793146424243b9944e142c4bd434f86ce0d945ad406d807201b20f5c1c504b607aa07ac0f50f150cfe53f8a8906ce2a0219dc0ed082a02d20b6c50b02d90bbe31986f105bf15d401a42c78c7a24b2159c6a10c1502560e982ee80db03a404a806c8237) (ReplayFast.packedGroup 6 0x110c35d89f283df18d4111835d06e61bc432c8e9f19be11b417f8be91c5d02ce66280070166235c0038cc50166246c589858b00aa021c2f28f2d09d6049c0c181790ee6070c17482a503de00d40ee82c91d360c344f641ef809a09dc1818b1304460d741b988b90de237a46b582cd0cb20b4c90f87891d361ddc270818b049a1614186874681670c0c31a86bf0fde1aa40598f050bba20540f7830d1c9a365c2a5899c83df4ddc4c740b38b1601541ae804d010e3cb42758835023e049c3b9827705d20a94059803503ba0b4416481d71d36110c18686bb13bd02ce35f87e50f0a0d741b986f103de19643c480b2998b001c111821f053a05f41554b2b9e5e4f045954c31998a30c2614cd751851231e7a48f37118e42c23b7ce730edd3c762638c8a9d37452c86c8225226122e6019837303ee033c6f44773a2864354112912a816711c440d4007809a02cc02a800701f202ac1fc849f0bca18248f4465f824e00d2003c0b300aa021c0038b1307f203be6f480cb0c05001e003858b0166015404385e51172180c32f852306e6070c305869f01de3b84376c29d053e00d2077c8b900aa013404382af05361d8c79684eb1eb2049c0bc803503ba0b3c16480ee83830704163465f81ee37a2301c3750cbd09368e191bd082a0932251c2a11ea5127603380db1e39070e3018e690d1103be07781c3093a0c3486c91911f06452c84f906901e600f425140efa1d6456c7d590ad20f600f407784a384061bb20e0c1c3038212765d485f317550766251849d0c65070e74d8bbe808f2c44587885d164d001e2c580b300aa179410e80cf04da02ac3fa860b0d3e087413580e304da092c06f821f03b2070c04a804d0af20a9c15581792806150c17482af1eb2001c3b9868f21b2442c7c1914b03fa00f40234773a1d6456c7d591952372447c8df90ad01e6080c20c87729eb33c1c46b4f4f97fe14ac5fc4f499e923d3a7a9c2a300693cbe1878317167d39a692e800e9adf28142618a0a849b456489c91b7235e093488e40b380aa021c0598b1306a239a406e865f825e321a059c65f016614842f280770e9530ce0cd8e6a8cbf179405983750cbe090a3c5cc89062e30ca32fc055010e04bc4528c868167015405280b3009a17941c580331e5e1e2c121865f04421fc4135800e8f17182424f86888cbf0154052838b0066090c6f5822101be038c12584eb00aa02941c5835324520d74026878b1026151400387891e5a047c40d84710cbe1fb435f8e550eee24062968d92903724046b7478b89d6150c40d813f09510bde18682fd0d2a4dbc17b41ef8d7e0b1c72687ed061a1a2c0f7878b0a1e1542643c71305560a7401a4c31858e39346188317190d30c661885f3185d321e64385f31909331635f8e4d0fc60c3418791cb183a1a4460d478b8f163312003d1c321d245648db91af223a3ea48de841b0b3207f4077800687df176c1f74f49840607f47a3486b86160bf44354f21825e0ab2059c5e51e42179413680b30442038421280330fbe003c1c586030ed93c4e7898a008fe314743f84ce58f1233946824f2f83063cb615682ab05360ba278bc0a50aa511b667a846c9d3f3cb42388c7a8b2b0c3417e859505ed362e186939c99b7362c66d8cf3098234126c5cd8b098a130c66b4d758cca3c5c35c4ce59e5e3392614cf490cca1f943c2834d1852217463f4d6f9ade14cc6ba4e859d3e28fc2998a34902320447424f4fa1ea231c7af4f3980ae3ce41c54f4b83021a22612cc7b062e309260fc30f061a307a7a4cc2510ba31ea79cc29b0de1328e6588cbf1946331c73f8c969e5f34042958d049e5b31fc2848c7898ab319c6258c55187e39fc6364f2b8d92202278bcf170fca0c343c28c11069a3052794c51d11ed044608881130c651dfe291877e9e4f0a5c792c1e924553c86302824299cb33946808cf31cfe336a08bc11709593c661868dd89b6310bc78c4b87970e07a46d84f1f8a12259278ec06501b20c8416b4f1b861a085a78cc3610982468248ac9151be93c5e18786b89e2b27cc4f784b713e93c4e4f984b913e93c4651384b91465018e00b802700c60e441e04f0f8c7a389a786c63d0c6e389c23288149e1728bc25c8a3a9e033c0451843d587aa4812784c40707ab1e841ea88889e0f26c426289ac9e0b28bc2628a10944b13145124f0386ca1ee2780ca13096e28f277fd06f1e420eb48364755895a1d542534efd8ad220a245cc0051171174e10285d29de74dc41e04007875a001a774ca470a12288a2e9c3c30ba517362b485cc914318f44504cf5888e111467a4ee7a44e4382772c51d1d393b8e2848a149d133a2421846a58d4a08f2770c2e9054d3b7e06885469dbb0d8c4534edb8a0e366a76cc52109091e6e3cd91d49daf12f451b4e8f898628aa4a7ce8f129d3b5632a863305bf15cc16f4ed38bce0ddc2004ed18c863792767c37109113b3630d84fa914317640f088a09bcb15a42ec8de4913718f444d4ecb8a1a2dd2716d3411c5a202246ec30311b93b262ec88a09d8f12f451946678cce0f1c3d7879509f93b1626787f89d87179c205445788ae15cc71f4ec18a56291a75fc6d5087122868e291df11413aee25c8a349d571e14755846a9d730ba41544ead85ca3ab275ac30f06550b0e323844b0a660b0c34a4eb196d214245bf4eaf89a2)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x135c6e74af99be64712439c5cf040a090a3d0c63308ea0aaa0f5ce210bce1e82010c1c5004207aa38cc51b10e50e76208839c84a7094c38c477f814a1dfa2e6c5d90b99173e2ec85ce95cb147c769484395f22b9241dc5ef10851fd62ec883a8dbf17ac3fa409981d60262335c3350dbd1016086866a801701740054403880a1a1c2014969876600fc0374923810225a23dbc6370f6d244628483e2920f015c9148132914b013c03c438b80ae0e2a3e8c15118391e663e8866084cf099c6ea478b8a56490a204c087011a10223a5c13d0959180e09e82dc8aa7141c2898922834f069c19041c19cf214342898d14800f1794003878b038216b412382491bd60a3c3018799070a01e42f282490a460f7c123822304ca154c0178d0d0c121814070840d084647a48e787df04fe08349c792ed039e09840d1818d0086241a301c0070bca07041238e250f321d2c48888a50c051d2e00381c10f321794290858b0e960992451c0cf1145240672a89011b412d7687d81ff1ed9246e710800e92231e642f28247011609242c586090e964dd434448858ae21d2a3ccc5e5048e09242c782890ae20882132c24704920a2411041c38f320bc20e0c5ad038212cc68585e5038604bc3fc84850c521fc45f1891b000a244425e890e838707042598d0b000e17940e18b5d0d3e3c242b241c383821e2c00385e50386235c34f87f10c563a0c70c921b001e073c13288850455070e685878b0bca301c34f81c2980f07043c58cdb0f1218d47ac8e75060620542f18a148473082c11c41c18b5a17940e0869f0f16001c60391f7240a0dcc6618744980f17940e0869f1a161e2c0e1ce1903850fbe1158885039d070e2f2869f03860fbc305493d8bc6144c71b41c183821e2c6858007025e06140ca893d17c71794685812f0112180c244862d0b1d180e1c3860297830dd422984888fab178c2ee8ca08c2b185434a43ef8c1209940078688838316b468580070bca1f54205878b03820fba3eac1c10f162f0460383731a161e2c00385e5080e1d140718cb309d608746dc43ef97c633941f787d4980f001c3c581c11782162c3a5821f1a0a13ac6dc4bc1975a2f046048c07061a19142f98c318d2630a64078bf58d5216125f1cbe31b0a143c6a74be38a1a144c6b149379fa6432411490bc8e97179462a42d1832a473a0e0cbe31a16001c2f284070b5a1d2c3c580070bca0b44317829d0536163c10f831d18620d7461481c10d1e24dc8908fdf046a42ea168c5e50f1616b45f1874b000e3a0c27582ab054e4c4c17488b917ea163c2b782d10192034c0df4bf5823e0d7479c86590cca1f943c28789038214f4238881b17e92f8e5f1878b1a16001c2f2840b06a2225c3a24be38bca328a409c08d10251aee86c914b046a400a0e0c6650fca1e140e086bb17c62eda6dccdb9224a3fd411790ca9b7336e411282351fc936e67ea8229217d2fd68749017046a456235dc6650fc6472c3f2878503822f8c5d28bf50d763c625f1c34d0a562f8a6cbc30d05e922e6115800f117208326bacb430a262d122abc50d0aad1d2e685878b000e17941328cb31a1a003c3a54293819203541494d3f81fe06fa686c5e50e8a38841b9840a9967038c6594b5d8f16336c46b86bf0fde1aa47ac8e7526ee2ddc2638b5c9a1716b43c586850a3a342c2f288970c16224445185fe9a1714743c58d0581fe337c0df4cf380a2486a0cec19d0281337e06f929285a317941688db884cb1c5c1324cb381a20a4a3c5c1b3000e17943c58bcd0d4217942908689035e01ec6594885a41e221411482148deb011437a4cb38c4e08343fa8ca3001e0cdc62bc8b9045530d6110826d102d0fbe52d8a471462284c1f78a228f171a8400385e5179a1e2c34481af09d601ec13b81cf041a3d6411a822f04560854145821c90270d4401a478b8bca001c5e686a10a06148c0bf84eb05560ab431886250c5e0a7414f829b066a0ce42c7814f06ba12b410f881309d6315c5278c351d361e2a62bc6650fca1e1430585f1058e206c234834d088a32cc42e8c56998b331464784c5195133162618f1c99470adc2b783510b1d315600e80331b7130d661a852b19460c5c62a4c35997e0c5c6334bcd851a0922003c0070d422f342f28521025e4d943444c1f93ca130c4ef4bcd800e06045e64bff91220aca5f5c26b04411e2e5ee8bf917d63d3c3c54bcd8bca1a8402686890c4e00dc2c78b13066a003a45cd20f1c39211e3a2800e8fab2ffc18187891ac634fc6c28da10bc63a023c5ce7f17991dde1818d968ee73ddc8a1820122091d1e0668ede89e71cf49e484f305e91aee5fb85f317e90b3613985fe800f0b3400380870bca163c31782d18ae23a0c168458585fa0c3419644e185fa4ad2236c29b108d0b4e7b3914f0752454a168c2ab024e20d401a42cd800e17942b7858e849b30d461d84c3187d001e2d6800683df195c251863283bb307c3c540ef861a3032059c5e30479001e003822300aa01342f280b301f2182405583f9093e47a2059c007044617940778b130166147434f81c30c1502ce0038223016603be02a8087070203ba059c007198a02cc0ee8d0519e632246858d0d0c72143417f85f30fa9077666d858b00aa0d7402680870d7e1f943c28f2d09d620d408f81270ee609dc17482a503de00d40ee82d103ae) (ReplayFast.packedGroup 6 0x20a22fdc5fb11aa34da7cbcf972351401e350900683c707f40e282350086078a5dfc5d90bc22efa060c56b018108f618380930a2e477411e4d238c6e18e4691502b8aea0882743c5e31f7138fe2dc8006944b38fc25f8a249c7f281425c8a06902320447438a288adb15b471f5029895a04343aa502785ca1d8a3fcc2e708ef0a9c3128670834b18a423b8688815b11443fc848300ae0e34018835506a2129c25681a5250204fc056800f10c9409614b93c88b3f1b3c2cf4bf58cca2fd43f7500f897a0f42781c30d268139462878e5095f311143208af88b4f176478142718b4e09c2766d253100e1cf43cb8ecd05e92a8e5518a7b05fa29e2551c30305fe2a8a5d6c30706022eb27c4c423201d379e7c583e51f110d3e1a78de716d5408e01c8043008a3cea810c01d005e04ca6f3cde7069e0d845b14dc580ae1c921a7c34f1bcd0e8620e84950741106620c8dc4925b0d9c49647c199421f042cf501f8d320c6280ec7d71fe51fa618087e902d9406e07b901980a602a27ffc6871ffe2c3415550178dda211c3194c279b16309a478c52b11e11e962f185df17e515466ad85e317f113e62a887a509f13d7e2618dec8d4b3d7c8a083b3227916063528580a02b0c046f64e9d8a3e3a72809c5e70d3e475a808c6ed05550e0e1b3804083970e0c0e546858d0a102a807c3510e893ebe18282fd15553aee28a8aca90073ebc51644b59006293c51884b51479200e4018ebb1451200e2618802a017285450d84c314451f1e6e6856b0f8d401e14683409f2f35bc1d98f96a00b0d74723500388a237fa7ffc375070e12046434f7386ee3dca7f9c5ed0b1d0bce1058297062e0bfc1794fd1861e1dda78bc3030f6d39ee09882aa9ceb3f4428a85111b0936ce6d98e7b1b09395e2f78f1685b318bc31082d89baf09cc6eb415f87f23982087c10f02bd392e7f9830f062e2762038c3ad00e1075e0eb81f68e0f10441d2870685430a847258e569bbb14dc21c4727874a1c9a39dc2fd0e751c466f08220828306940a0407181e201c227bcddd00f1096612c84f686af108c1ab45a58e2212c22d0c5a50b4135be6b78f8d075a46826b7c3a507523e8a46bc8d71ade39d42638a28990325ec4c084c3131130be68184c319d930b66178c2d062e320a617c30f061a306260dcc2f061e0c3460d4c2b98560c5c6404e9f9d3e26fa16dc4a305b537e62d585be8dab03a46fc443b8daa10ea7fac011073106860d092949fe74ebc4e14c17861a0c3c60b40ef861e03ba7f6c30505fa2a927f2c5df17853d56181830514f931d663a834c9e6b145428b8d4a9ddf055c11d446b888a12e423544098bd610223c6c6630f1a4722624c69f1891102628f8381081124ce1be84f48e6f021c0458736923f13641e445538aa624cc284891e90e318dc43841bf8bde47a2044c0d3019206fc28e808886430354069832089f7112c27d42299dde08a477682251de108a6114822f1e693d167a285c91ea93cce22884cd09593bbe7778f33046a3d5a7eac5e91665040628f838102021b7a7e9c5db0a2e10fa556cfd3155a14345544fd38a2214546544e479c8e1fd27e8caed0a1a2c227e0cfc10a16141c5544fc1955614546534cf999f232dc2888aaa99f3142c2828aac957f2afc288850b19f139762f683870b1d367e12380f901512c1e72e8b070a16367a618c30d18613ee61838511087d18761b387f487eb177c1fa861d0b0d1f0635e87c088830bac27d43d98882105a00ac3d900293ede93d857e8eb34a743ac476181da105c1f287609f63159c708496981e225a23dcc5d90f711e6632187989f5f130c5254fad8cae0b822cfc64d0b3d34be17e830b23920cac1028d2e8137026c1244117822e1d527d2c1e11c6121e6137887886af0d5c3a2423985fe08e2472c8e50fb91c3e00e870e9f430ca47cfc29d054d3e6e07d81b89bff147c1c0848284cf109c1334df5862e190c6508dff0d7d32860f48ca080c3016c03047718cfe090c45c406180ba018479143cf8a5637d21a3c347079e1dc41b64f99908e0d440074f9380ae120a24cc8d1088a12627c8c317052e0bca70fc44b1c3d078e38684a103c53dee290848889eb114427a4c2f990a0c5c6174f7984da088239dd1c906161cea7b9c51f09153d9e31c8515087d3d6601e806e8ccf14243334f53820e04e27a7c16303453d2624984c89e7300e40374f37812626fa735c01b1cd53cbe14b82f49e3b020c0408fbc9cd700c41c64269a1fe0ad48af41d383a609a40fa419d832e39aa08ac11503393c661a88d468a9f108420a854e8583017402f82c09e1317a41214edf821a050a138c27103f523be29488ee9c5b12f47164ed38a321a7c2ad4ead825e493a69bc3051a6d3a7e4db84c313613a0614d8eac9983330418b8c689cf3147c205480b8b8e202a72ac5f1102d38be22c84ac9c3b0b8c9274e19860210fa6f9c2e30ec537a6079841324e521ce2e588729ac718d428b83051c5d353e44484a69a1b48dc27d4d0b8832104c21091b482bf05e40af488b8116021c120888a8e6314dc398489d8822124c44e4417882e0d2c1cc4d05803e0b52672c50f087d330e0a8937a988f311c4274ca1852e0af262ac8490a5a2102487c52d121d307690980409813143426187ba85bb019c032862f0c420b72603c5151bd92f8e14a83da89af)) (q (ReplayFast.packedGroup 6 0x1416d490d800a4042477c00520390b7e00282de91db001476a48d1800a3ffa467c005202d22fe0028dd683df00140f747d7800a1f5a133c00504cd204e00288128ddb00143764899800a321a251c00509450bbe00282ee90b3001472c4855800a37523e9c0050fa51eae00287aa8f9f00143e7471d800a1c72427c0052465039600280e4806b001401a4455800a1152424c36714052116294903090833d5455b8307175d20e617f8dec906b0bf41808ab6903b17847f247dd8a2a144c56346d38a2a1434566457b8c8211146f691c50fca1e14812857b11a1197e2f78c62862b144c1b3849d0c22184c18a80408b1337bc3ee44d7998a325a0a4c0a50efe06141e1814888cf141c75d4433a49a3a54745436b8bde029412342dd8c86410216bc2970c861b4a134c2ff05fa2eba06ec5e723ed036e1b88738804b0014095865e802f029429181851d8e00bc16840139bce3bd2002c269004a001417382ad0ff2136c00b4005804a004c293800509ae3152002c005004a09a417382a70026149c219890f109103661d4911080cf0d141b54025804a2072032c5eb02a5008e350851e802f09a40118017036604ca012c835004a21240328859097a403c3f6868b11de2112032c85900ca009403380dd01b221042a18dcf0966036a033c02511310196134858900ce0194171846705ba11b4420885900ca09a4171806705ae0c240128e2d109120c6222902489df13bc155482b825e1f243188f7a904f04bc3e48631090920868748fa903fe4472219c0650dcd036e415875b104d032e219929880c7179c3ed402584d21624351802516be17a42c48c490a36018a012c0250a361464031c56100c5009e41882aa804b162413486a30d12404c4438607002e009406d821b019602ac01380dd11da213c41081e1126e20e442a83c71089227e31e85172081214609982aa8d8b1b1437f48318c620f22134c8350b7a09a441a806710b20ba435f87e3239620c49298527117e210432c8dcf113e134c8e88849108a1a54428483190620c3441548bf90b21afc3f191cb24a614cc42244ef8c62122200ac4ef0029224e0979056907b02942f782488f5317b4794449d8bbe1ea2031c5b900c50f462ef8567183909a641a889310b20f4441e8945117e210426c8269093a209a45fc51909b21ca47cb890d126620e41ae8c4710a10f464498859106a20c40338065119e0f4418482d7061e209a1e8c849117e0f4442048bf89a622fa1e8c4b907a21fbc354832d05fa20aa467c549128909a641880db01b20abc187832304d12136097884d1ef509a6032826920be124c8b248bf9d26373a449c8bf1062036c06c85bd0646233c2d8830f000a019c48b8da9112509a6033806504d1233e2de88ce84d309a4833455b8a32156a836c5190ac941ae2858e18a0cb080c7a850638a2237b2547c2ff06022a3a830c2ff060229f282ec26b0e2141665c683071521415e290848a827f04fc258505587ca16d27f5d383048103ae0758ffd01e63faa075c0eb01da450220dc4150842106c8d947078d3e182a1b6c3ed008a0e941a287070eb20db27e4c07f010a3f22829c08300fe02147f1504f89b21464245504da296124c8a3504b85fa4102824c44b19d12b562f791f68f8b2b4c56f8ad507fe1f12823c30f060a1bf2822c4270a8d410e0cd856487fb0ff43d14e398a1e38e2109c1c904aa084a820c63526b51bbe04086ee9a3334646a583651ac940fe28b8513159136266c485150a262b7a81ec30717413f8690c8d6e9e4f1dbc5094e7f810601fc7f045818606178413c81e10b0138167028d690bc63012702c5e10bbe2f726ffcdff0c5a1b7a3dcc52b1cfd1a56322852b0d290c2e1858e051e4d186e31b87b885eb1cf43cb82f50c36474a54eca950bbe2a7281dcacd0a1634c281cc30d203540de2958f8aa06b14ac76646158f3e19ec353880d0c2940be0438240a0370cb49b486be823b04f408e4d0d9a1a3cba766c1510a163b3216dc0d509460b6a71dc30f1c750b6e32c92a905b502d61f280b49f2f114461140b5881e02d26cbc5110df9185630a8d9686170c2c7974f95949217645264cef99de17cc6784f8b861a226a388c6250c5618c43884f87862e490a28fc51f247137be2ef8dee81831914060408985ce022211cc5dd0471387e2848e1e9ea71464817472788221c9a27bc0fd09ed3b3e28f8ece87df4a7c1f7476b8bce1daa79cc0e91e713c261468f08979b17a45e647198d361c6278ec17d20353c3603f8f1c9e03176478641238cb2048a3e2c6390f890f7631c83dc845b18d41164ec78bd209921f9c5df07e53a867638a469cff143473f4d9785fa365a512ca251e0139462a48ea09bf7141c6fd48bd8bce22f2694cd290a5a34c26efc0f70f4535be0c48f52926b01541a883f90719119e311846687630ec46b783af07560e9c7c543b1926a377c1da83b11f29377e8cc83b71f0d24d67cb919a8f271e4c8b848e58a32136c34d856490531a7c6ef47f98d3a1fe2137c26f03f51ea62878367098623923d3c4c71ca21e9c3d487b10fce24d4414431989a202b418c476d8bd21db2819c6c9057917ee29685fa994319346505031a69e0f4246ac52109e9191e323830d1c1a235434a502f89b61212744c50b02a23a226f7c5131bdd205631a8814a05b18dc2b385df2426) (ReplayFast.packedGroup 6 0xbf45d44c919c4635242848d769777347c5dd4c6b9a8231aa62dc63f18b50f2626c81b30791321e0978ec48fbb1f746438d5c98d732445734ab19e6a2ba2545cab115160c045d44ab1860e0bfc5584c5198d6130c62848518062007c4284d9586fe0dbc3764c7198e2270a1eec36707b935e617f89aa822f18c408b4b8f854e0ab409586ec971b2e3c18182fd17192e3e60582ff171d352e4e4851512e1254633c89509a873e644434b699c722da42888a669a8314542898ad89a7334e45d94c7193fe26ac17989d8973331c45cb85d9173131c62ee85e118e134e663d82f319e134d65df8de31a110b6e14e82da9a1f343c6208517152d343e28a851315293396687851519c92db65b7851714e529c6538851716d9316e320864318b5346e284850f1b392f2e1c3837500692f0e68d8bc30bb62f2a68dc5dd0bc6346a3a1c5ef0e8534ce1ba829d126d0f5e29d83d69887145c2858c429a6340a44ac4d2d95f6142456c4d2b8a163552694cb2b0d250be614b82f89a430c0417f8a5c9a3f0bf41818ba6828304340a04d158a3213a25f8ce511c66141c5f842639bd6098a689c1110265344622a8482990b32146af85131b01343e5b2851714d133962898a6699af17b41244cd38ade334a131c1f704c6090a5e4cd430bba2f221f7c3ef001d33561588ea28e9719643a54705833e1c1261ec65908a230f2669c571126d243e4878a36998b260c50e809313712b6e2898ada97772eec17f8c82996f14142868d78990b14342878d4a977b2ef417f8c84947312f451c4c979d1e2922565c5df19c92a8e5518acb19270c041838b9a9923145c6a44c8f88a212c2646cd951b35321e2898d7e988f14342898b6895c714245714c3d8c661a0424243ef893e0fba61cce0d1a052f1600e82ab1683014c7634acf897e266249bc131126d2b2e1828aa29593225c16a4ac78a0e143465b4ab79fa624445714aa59f26121253ec63d0a0a14ac917496b8a663722422c505108925161718eac847b178c11e4937825200d2493c2791c19243e25c8a2a8fef14542838afa8fbb143c2868d488e7f24ec4308eb48da70c147b345938da6164c5644555928a24dc56545398fba40fc68740a181420e3227bc30310290bd618083170f1614ac0a882f5100d0b0e1098a12849b066493181b88427093439f89c5042613dc3fb82c313b62adc5048301062e1a8431a81510a7231542ef85d91a2a12ac28f42c38fee093439f89c5042613dc25986430d4215541618a0906020c5c31a8ecd0a66315429385df07ae20a468842c3862e34cc285830112d634cc1618ecd1a5a20d629383d68aab12cc6488555106a18d4474843f0bb232522aac519060e2e7464a85e90f6618a42aa8e268fef09344bb44f78cca1f9439e897713b60c5c18084f71e5d0f5e28c83d68e3f0d742bdc4cd1f2d0f5e26685648427271412683d7042514e6180903487af0f5c4ed88e906021cf427b92b48427271439f824d0cca1f943fb89db042615ec29c45938da61444690457b8cca1f8c18b87e50e7a0c0495a81510d7217c48e58bc51a6114e639e830112d64ad2109c6650fca1cf41808f91256a054414b87e30e66190c18b82bd0eb61ae42108e03032215244b583010c8618d42338d1f202a1d9c2bd85d9042614e42c9871e90330c1c3db47f78cca1f945678aa5062e1ae42f8881720c229f423387b68e7f09340778827203627ba27bc1511411135e40c873e879f177c40a424d89ae13dc12683cf1416148425989271ce50f3e1e787f716822b1c18b86650fc6472c3c587e50c7a18d44878d34958f199431e87e50c6a34f4487c569204a110c290812f200a12221e7cc3d181a30ec33287e323961f9461c8ac7079e1d9c2f888171721093627b88d709ee0934623890e96830c5c33287e323962d02623c3170cca1f8c8e58a0b0f1628225e2c3170f163a5c3b3881717892d0669c878b1a65243e27b87f7991e19943f6868b11e63232126c4f704991d9e17f87b6849b093433287ed0d1630ec4798c3889ef06cc26bc4d713b613dc4f7876717e91fce694852b0a6634aa3b3c4b30a42249c79344f793b6135c4f78bf509660f26097890f0791135e4e284d709ee1d9c46b8bf48ecf336c66b875b0a56335227bc4d7063a271450684f713de28145fa8f011e0913de28e869f052e190c31a8679188e0bf41348b5f001e336466a83c30ad2111c3b390250a4e1fcc3fb44d7863a03bc4e28c9109ee135c647889b0a56323227bc51d0d3e190c64a85d909ee2e746f28b4089ef32542f486890c3e189c0078165078638d464991d1270613dc12149578a56255a62ac1510a1638aa610c90f09090526291814892d725ac699446788ce30845644c4799160bf46694c218a2a142c68f40ef81de3084077831718ed0be610582f8983b378410f479b8c6e384227fc15108961e6a17cc3c70896054417c84fe959b14448204845897a21123cdc79b11012b1e61d8505187123b622888ec956f35044b08d38928b142c28b8d12926f14245634835954a142c64648279fda20d463b449b81a203840db43e987d20f8624d83e507c23fe224dd16b07da3fea009c01309360f841f68ef887d33ff48bb83e922d91e06290882684d309a463b8303173906763c0819c921f04bc48749178c5a16aa487c6311d710b6e81082aa800b))) (q (q (ReplayFast.packedGroup 6 0x13864b885e90cca1f943d885d90fea39043c6835d0a06352c27089ce94c7005432e82e914c638fc4e84a638cca1f9494287b10bb215a43fa835d1e42174c4e48def138d24fe49f800694bb4c4c79648318c4a045e2758116867f110c16240158c8647143f786a90fc6472c32e82e9002a20c419f8aad14ba0c1434f85e50e7d297632e828f0c8647143f786a90fca1cf45318a5d12962982556c8310375298e7e8896e867f1974174801510620a3c32191c50fd6171c531833f154626ac4f985dd180d0cfe32e82e9002a20c41478aad0bca0cfa531ca63168216b45614b4183d20302556c64312ea2ed44d585dd1d1d0a3e7128f2d11860a9c699828e92a30dd43764831802a197400385b900291c462ed8a1c851f3cb416d8b410e55005600a828f13f6190c8e287ef0d522b04616832c867f146462484e118f23aa2147c015051e0cfc32191c50fca1cf4739432b865604da19fc015051e0cfc321865d238a1fbc35487e50f0a1cf42f48f2d1a5e047c655855919710f6e35788131cad0cfe321865d238a1fbc35487e50f620ba4426835d185a2f8c196432b8c563b82147c01513f5084e2d98d06802b190c2ec8015051e0f6c3318e471d921f943f7835d250a1aa455182dd04261c4434f833f0bce1dac1e185cd0be2182c13a832a867f33940f0833f0da6358c5e7471190d62ab2109c65d05d2190c723835d10622574109871112a1257682784d91de5254600a828f07b62a8c33187e512ba1ec41098efd13b920c62ec83db002a0a3c55182dd10d633e23e1c1e1173d0f6e147801507b51c4606e80bb0f260e941d48f7487b7190c8e287e50f6238c42ec8aa307b639042858b5687b729ec0f08a62851f00542ec865d05d217a41ed86630fca1fbc39e86a91e5a0a9c697862b053a0a3c7639019202633e4272cb8d05b90f6e2f480150bb2190c32e82e91e5a0a9c315829d1d8e014c3958c49157e0d265c69040851f17a4067828f0e22090a00ac5d90c8619741748d390cc6391c3f1835d109a3b84318862b052a1894317829f1d2600548098349129e360c3218e4706ba21342ec8bb305ba154c1ad8b8e8693198c3f187e50e7a190c76485d910620b741ed89b1129607845a240158cba190c69c8ee10c5618943188e93183a391c33187e50c6a15a414a93c906923cb408f82e906ba21343c287e30bb21394246801507b615646e382dd05fa2e9200ac6630fca4a143e186431c8e3b2402585690bb22ecc16e8951002a32a26c1c58907b60b0416e44e58bb2197417484e5106244ac6c182dc9d271974770829d1e5a05f47634d398c86197417491c51d261f943d8873d0f0a3cb408f8e311e4234e42ac8b569d27197417486431e4217a42b485d9238a1f943d892850fea0d7477085d30c561fc44fc89f1093a27ca63cc287006d1e362888e4089c33124314803709120b1498942c185fa0c0c5cf420f97620bfc63c410b8e220aaa00ac6630fc61ccc3f2873d0c8618d414b84e10f1a083c81282c102160052747d06313f13a2631281169ce726e44a589e69a63195422884cd1a6139c61ae85d2952325cc4f385d90da51b7e18282fd152110262ee8fb882031b7c20481009cc71f545d5410199a604023bfc7130efe3fcc3178e7a84271974109430b85fa0c2a18ac4c3062939660408fc89ca3114c767492d8cfe09923e0c64d0f81008602f80208633194418c48f18bbe24b23e3c5f30f8d13e628284f891df1414478450d8a1a3d7a3bfce2511dd174e1b585d30efd324e02b872a98f731ec180903c98f72aa417f8a80951b2a3418382ff1565304e1808a76951b2eac1808a8c98170c0c17e89a89767302c5d982ff18f5302e18182fd17412f8e17e8be30fea279a5f1c2fd13d52e365c6830505fa25ca5dacc9312e92a4e605830115252e364ba830113b120c660991c50fc61f945c68aa30cf218d4723856906ba20ac728883105fe31ec5f18c7c906318d44d88bb510622e6a728caa31826391c1ae882b0ad247143f187e50cf218d418182fd13622e8c5f1c44517c63aaa71cc303060a25ba719c9df09722782609c6410c8639c417e8c129c5712fc51d4e238bd231220e5c631054a072a708c94f001d0e4602b83909c0f0d941b18a149c0712fc51b8e27147537ae32a8451099e1d524fac6330de211e41c5491f923e0b12230c4bf13e90cae725832a87b718d42b48e2708c20f6a6f3ce1b1b2b20ac6ca87c89adb3e242584ae195c2142c6b64de38a1626d26ebc50b2081072e767829d126e072c3764d8397e2360c703820b158d360e6c1820b194f329c2828ca89aff3a646bf4d839cc6360a673d04919cd37562888a1a9a43348457f850915b9348628585171ab1247e1bf836f126e115448f4aaf9a4229841838b1082930d740a44a8995122abc1838ba695130bfc1808a8895832b0455783051905373e4dc82ff13cd36be22290250fc92b0617e8301158136a676b8a48990f14846434d5d949214444c147f78fee28aa623cc4716ee143c5b24d4d86ee13ba6a2c37d105534b622585331d1134ae69685171a5535064e784c313911f161ff87c50a2e2b6e2858d4495632ac479a8ada95c72b8c575851315b92b8e28a85171a991f1633c83ff15c61f12537ca6f0a2e2daa646c30118a91ffe26787fe92bf257c6464d1f9a3a36ba5decbbd0606) (ReplayFast.packedGroup 6 0x36606c81cc9b1b316c6f64d83951a39025b7ca3b0a6629121f4c3e916dd35fe1808d2c9ac700c400f81329abf405418389a89aaf033c06f81b89a970c044d44d39955e37b269bcf3d1e863bb47988f3f1e7616641b64d2f9e7a3cfc1d28f3a8b933dac2e48f5681b303641d983ad221d036606c91149a373bd477d83a51ded33d67b083a51ec5339e7a28f4c99bb0ecc1d490729953015c1564c9b849a0d02649cfa71f3a17247ad42539f463da41298faa8fb30b8c3ec4c81a62633cc2774c7984c208dc1d2825698e314642c68375070e1ecc621847f04ed25566cc85331b4d1e4e3c989551c1e3dd262fca4f097628f2621c2e30fb22262610d17f22ee1724894445b88b63dd41d58f7088b70ebc22d4c1da6260ab2603d31319e6121e1558631090d25564aa83a51edd2f0607193168b4f18dc2d34bb5875242aa5d9c151095529ce53983011699230e4618b7399260ab2582c367138d2bc63b58adb89361d12569cd1b1aae14146af49618cf2258456d8ad295af146c34f88290ed6410c974448b8a323bcc2454ac3897e28da55dcabb0a2e14245424abb94fe142c5e94aab9576145c2848aaa9577326c2858aa68fa71f4c66e850b15712ade5d2850717412a6e535850714d12a4e55d850b19d117363d892850fea3a342e643d587aa20a2548cb050a1636724ffca6d0a162dfa0f7cdbd05be07ba4e7cc43152a142454c48f1888a23c236fca9b0a16317a1afc6df1525032e1af80ca938f1ec43c2857f0c2e11ba4d8c4b90b1105262ac834d023e05224c0c08b010e091a22fc51508bd25ee2b48e711c4d25e62ee8e4092c3176c55b494b8bb633823e9c5170a122af204dc7370fa6026c072489fa55e03723e2c6750f8921ae317829f053a163c1b9838500691e666bf8e991db51dee2ed8b9e8e732f042778387113116be078806e88c301343bd824888bf141c55e434999ea339a195c5691f6d0a3e1ae882a802b0a3c4ea828f0c8627fc33087ef0d52005469b8986802b0a3c4ff830f0f320a3c00a8349145e130c52689ff0cba0c0c19589bc86930a3c00a84b30cba21ac4ff8987060a2b0a147c015051e0d2423089d11392131422f4461851e00541a489c9138611844b883051e0111861478015069227244e1863d0ad2176471386611e020d741b387e50606271c94285d3134d0d2614789c3002a12cc1a485af2006271c2ed846112e20c1444f45af86920a3c00a89cb097e117e2dc89c486930a3c4e180150966274422f8971060a18f42ec90410a16273216ec5150a0e25fa147c349051e190c00a87390cc21f943f187ef0e7a472c35482dd0b5e252c7258777131d16be783893b0be616bc4dd42dd802a0a3c39c86430cc21f943d8896112f20c0c2ee82dd08ca141c3fa8a4092f326e46058f0092c30a3c1a487390c8619843f2873d1362252c4ef4739851e1afc3f2873d18e11c7e32e85b9144913866f28b7286930a3c3218015096618d41a484e10e3e38e433087e50fce1ce4801877f0da60b723bfc5dd0bb626ba39cc6430cc21f9471c84b30c6a1ce44e78fd31bfe298a39cc6430cc21f943f38e39096618d492f87390bba0b746ff86d28e73190c33087e51c7218d44b789b31fa612f44d79013136d1c7e270828f0c8626ac4ba8bb50bba375c4fb44e589661e021a4c28f0c86005425983490cc21f943d8873d09ca114438f877f0e720d743fa8e728eff38e43218d670efe0b7238fc4b3248113961478643002a138455184e50e3e273a272c015051e0d242708aa30c86301c25984e50bba0b743bf92590c52404a3bfc6610fce1f9431a86d38da63f4c2858a188da725fc488897889cb25bc4dc85d91bc60b72270c01508c312cc22fc65d10d50d2614789ab13f63b444c8429595e2142c6c6428f8cba3a4c14a82e9051d0a5614a8e930c86005423083490cc21f8c3f791cb0d52117c18284e50bae1382272c3050c8619843f286d30772410222fc6430cc21f9431a898312f615a4713845f204a2a421a4ce93052a190c4f989fb0bb225d428a834888c319746408c970bb20cfc18282dd0a221454514433f93e6130c4fc4295802a12cc32e84e5067e1394749864308c219843f287ef0f621aa414a857b06ba1fd469b8982852b11847498643002a0a544e783050e3f1c7c56b8a368e3f1764820850b141212fc51942958c86118433087e509ca00542598635052a0c147e9877f143a496434f91da852b139474986430cba0a544c1446189ca190c4fd871f002a11844f7877f89ca190c32e829489cb19742728e250efe0dd41c386ed1dc113967498643002a12cc5d98c0708a213944c08305183a0b742ec89611f2930762818e491ab926064c084c712ed139632186610fca18d4394871109ca0c148208fd31ba913963948711130225e428784e4980f36a42ec8be3060a4104288850b147d2f8e4c084bd12f92ece4ba89f913f614442ec84e496af0ba4461433f9c4a009c3bf8d331dc10a5619f82951dc12b0e1878798955b0df43bf4a63942e12fc50149cf92fa12fc4bb47118bb21c42435c521025e308238fc71f1c4d0cfe33087e50c6a15a471393c906ba0cfa00ac01513aa00544ff886b13d51cfe5b789111705138634f873e802b00544e1898d0cca1fbc35484e126ee269a270c015138619741748a6312e20c14270828f13a1)) (q (ReplayFast.packedGroup 6 0x1e04023800701221a84512838904ee48e20e6c091008e1484291800707110246048804702420b9c426816b8366138a090c047036613a2048c0471be61fe40038dc680ab16dc003404780aa02441738047180e345464040d99aae07d204eca8d1d922a22023c09105ce0b8c023809d0b5a3752057cdd1114d027604882e705c60b0a030c22d03c5011e02a87130d4202443ec82e705c6018402384b313962b3c28c802702620a9423c809d051a3c245af822b03a64ca4108409d8d42272c28c8acf096602bc443809d0b7d02be05783511cc2222441440af91720ccc007409d86ba147c17782310c76380c4df8a551312288c0f0851701263bb41db83f4808f01841ae805501221a843ec82e7008e13a423f847b18e20aac31581cb044a2d7c2eb809d144626944df8a551666296c4c489ed148e07840a88666813b18f48e287e50fce1ec404e80af157620546c18e27151102be4538d2b1512205204ec635155e20541268e271a55011e03086a10122015413b851f013a011c6ef8bcc813b1a8428f801d00661c3c6218481110d011e03080550e2602443ec8bcb00aa02443ec81eb0d4209dc28f806104621c4c17383270b7e16440238aa50fb6121401a86070c020a943788e390b5224ac6de81c503da1c3499784a10e5a094c385821f1b71011e04882e70b7e015435082770a3e018411882e30d0e120415586250c5e027410f8046813b0ca413882b2808f16ac2f88605125636e4023406180c212cc1d8406180aa0244030801d0066310c35082e705c60ec4274847d02d602745e68b5f056e4064932800e813b31e4030803300aa024400e8c4307620b9c274816b053a08b42df84750aea16440e687a10b42181c31d85a901b2027406c8d67003a02bc8e287e50f6204846b38254845b17942b8858e80c302443ec82e700aa07ac03084b31846272a030c09105ce01540308bcd076213a428c816b1e3a13ba030c09105ce018427483b080c3024417380550fb2078c2df81eb0e260b8c28c84ef02620a9449b82df02d602bc030822d1892083411b81cf043e08541178bdd06c63012116c5bf0cfe181c31985a901b202764d2822d013a08041d682d282d731e480940618c7a0d0c0a18d67015e018462481630abe068c1068237039e07c410f81070096017410a822f038e2aec1e98ded0df20bb40b5815880c302bc6b385bf0c7a47143f287b105be164433f86070c0218cc1ad85a901b20184090c2b9045a04840ff8586845b34bc0fe8b2280c303641e18143072a08b415a889b0a4e0cd403081210185078e2f2858f0c5e15bc0f141ed8e1207b4127915a8573036415c809d024208041d6914e8573036468d8d3703fa0b4c7b0836d1ec5095625991c50fce1f9431a8aaf1bda1b4c39f424d94e61cfa112c09105ce0154274847b0f6507ae318845303c724dc15541cd81220b9c02a84e908fa1eca090c0d907520ecc806809d05a6438c8d681e30e1101860a183430eea0cd41ca80610316087c7108f0d039a10340908f7d1f1e0ad447841218f3a4bcc9778121056a273c4b84121a3120e848c140c39efe0e947c04091983a024205fc45b0ee502de1269006812337cc15680551bc600a415380911a6611fc3fc88cb0a3218ac3d9862f0c4a18c435181210879024612a805511960a9c3188c2309b6146431587b31bc61a8c15c855d110e37cc16182a70c56404c15686a3255e1dd40d68341053a087c2a483270c022f0419281eb049602d4463809107d102d606180b7017e1d7c20d8d0b204643b48e0913b2376457411280b48573015446582a70a3218ac30387b284ab232c15386310c5618946f986a302433e8443c834081d70ff47a340918d4a03ac829825501220ae4610805b049e0ecc1f08121031a425221ec6011bf10e5677f8cdd072908b659c8a5f161e2cec59e8b2f0a2e08b21eac5e707a90956649801319ce09542e480f3050a1cc421e45c98b923d92599ca3d0a66291a465c0551be60a9c156862b119612043ed86a11665232e6f982a716e61fe4317863100aa120c343858f0586272c4654b7380aa0ab4153862b0d4237cc274847d18c62cce3038c9a872b0e5479149cb93963c9a591cf6305a60e947b04acf959e2692586c28d0bd2401c0cc8bff0371272e3b78c5e92f30e2446548f1939614cc4e64773a2e638547bb43fda1fe0eb488140558e3630d416d8df30d42087c47887f9144a09dc3b9833912f224ac02a85e50b5a221c5918db9255e03dc15583fd1619015651282c3131636e407b80a700aa0ec24bcc1f903ea16b46ab82c3202625e23b9c8f10ff2289461a82db043e37cc35082ad255e2ccc6dc83411b821dcc4c54b3396e61fe46f986071182232c16148f189ce0b9c2db8b33055a179c08f8daf0a7223c26d7cb730f2524ae6d7892b1e8208048654dafa1f2419485b4d1380ae344a591cdaf164a15ac5914e399e82439c1d690e49c1f0a9402b8851071d36be5938b1b16222c3c58c863518b636bc8e24dff80ae0e3a61ac2db186a3c226f1cf09200e41741534dd7a43a355c2ff497987120ec2478ca11141a281c50288f1140525c64eb89d512e225e44d34b3389ce138c2b082a70c562cca6eac993141e284c4ed8df5138925e618389789b8f0ec4161425584aa09747ae4dbd9ea2445c1d6911a839b095412e825b2269) (q (ReplayFast.packedGroup 6 0x18dc7d841cd839a06d2142c5e704e70ddc73c426b95a22b4a12dc47f04a909665028849141909566b18dfe8463410c0db422982623442095c231045204aa129c5070a2a2bba126c7f51c52295a118d1831efa0ebc8c3422f870e2542114c3b5074e3dfa0bfc4e702fd072674281c8844b280417e89ec8437091c0c18688841f0b0410741f58c921a4c819880883db309c18b8d8b18f907362ac846b0f4a35420dac1b50bbe17845e741cb903a345c2f18bc683933e148c783ad232507066cf8242836b2f942f18d488353117c549418f984a0c341878c10830317842ef8a7f173e2e4c5ea82f517a505fe5129164827f18dc5ad412d93ee14ac4fc412b9f060ea48c640e594b6262451e8a4713da295451184ff137d030e16e83b880d7332c17f8c0280ab0c1c17f8972808f18ac011d3130555002e38d8df3004606cc023862b00160a9a023c0230016011c3508b5f051a401c0c0882f035209ac192404780460154061800b0046039475282ad00161a841a08029004606bc0238bc1117e0acc2eb831f0b6237c40d4806b061204ac15384b30c6218bc37683890ca21e4c2588e91135a348c0e08527078604b4668883f0c920bfc606412d831e30ec69d8b610c9207a43e340e58016008c0d4806b008e0b0c07282a90c62189479084eb095903960058023025e05fc46b84eb00c625e2061c02300160ab435086070be9008e6f980230016011c0d6806b054e18c431285a48047002c01b8022816f18ac153402380161d8c01180c3001602dc02386510d3a0a9c14f863101ca0d040cc812d027d0396023865101c9063e3c98d3c804737cc011418b951e2eb455a414f9616369c6668c8d18e504b62f386a108c6182a011c00b0046011c41882a681b302746f640238046030e005876301b2002c023865101860a34072c2a7005218c490e828b0316213a06ccdf301b20394292812c81cb487406c800b008e1144148828d00520a2c072814f055218940c5c19710aa12c20a7c0d9051a0a2c148802901ca065c02386a1026204a40a7885508a212c4254862508fa221c0c7414f866e0362096c6070fb503666f980c38d42002c64d406b82c21c02005c00b036601ac06c800b05ce011c06184eb025e18a47bd8371025a189c30f87d9066a0ce400788bd119d030e92088d704ed01ae06c800b05ce0b8c023806b1b96001c161838918f101ae314861f0186003c199861f0cfe18a4159827308c601aa06cc00b01b2148c03140d980160364173800681b3002c06c81ed071239ac09786a116be04961688d5281b3002c06c82e7008e045c0d984ea822f11444b3400b8672002a081c7550062353a061c94f00620ada05ac4c50772072a059c307012602ca056cad915ba29fc56f8ed1152901ae96884b080cb019406183a90766462a032d1851efa0eb48c1406183920962010c1030249004e1d983ad2299002e02380210016004c03285eb020218a430f86270c560b6c2c782ab070a04cc0868d6d001e2fac3b840138016008400986a3008e01ac155862b00c101ae2f284cd0d46241c2c7862700c3158444340138016008435187d905c6011c2f281170b1e004c48380ac802717941eb81f51892056c30f8f328017008417382e300c2002c809862b05860aac7078c788017008400582ab0c62189414f82e3008e053c2d2400b854a0734259806107120b6c01087d905ce0b8c023848d064e16fc2c8865505860cd42ae81b5035a058478e85610eea062c5e68851043e0adc786800f0f66180421480e5049602d42d2844304360e54009806b1246002c11290a321521b64852422587662ed2009c01304522f5c5e78abb0e2a2f6a10dc389069e262c114805b0f3a4d543978285218a3fbc1179122839b01841c480d883973c1c262881505fe277a06cc2e701b10186010804705c60b9c69885be80430184010810105b61a842f582e7020213ac3ec82e3008e045c2c78373070a1bb401a860b0556043410d84a8822f18b4317862120520aaa010c2e3008e0084155862505ce01843ec81cb022d0086350802100ae073409981eb80620e3a0e6c02100c20cd490e8f990a3d0086173802109d603661718dc680430a9403087d905c6011c3898131066a355c90e8161039a147c3ba81a3046e211c106822b03e20594108855f020e0d0c02581fd056a0082030c7d905ce0b8c0238061055618c431586250c5e0a7c14e81eb09d607d419e814f01b2089423d843d0d11089624486870c16323c10dc19b25a907d6468873883d70b8c0238061015b3a2415540618fb20b9c1718047054a0cd405684eb280604c40308713031d07360fa81fb0066211c476418f88a216fc32a8e1111d902b678e82e302c2355c19a82e7064e02b446b82db120e0364495818f19ae086c6dc8b19163e2c5c6d88b14831f24ac1a78f8d20123b9c8d0918720e24544889805b00fe096c0c782b51bd22cb45978b37167a1e9c59c40ad8d42487419a87d9008e11443898131015a1f5c0e684811a85073624186870b1d02b60988713008e0a943ec82e7015a16fa0b5c9a5098e2672056c65511da1a0405640918bca163a023c091008e06bc03d41218f020e22048c047012204840b582e71e410246048804703d607320f6c5210a460e220f5c6a105ce19c42db861f0c4a3a9415481e3825e0e220e6c047039a) (ReplayFast.packedGroup 6 0x19943f287850c7a01c40e68bc317d20d8424e811f0ab22f4c2ee8d58814f062c03a8df3015a19740bf8373070a060409981130e96029c275417f8cba05fa0e6c3d317d20d345e985db17ed062e03a8df30cba33cc05684e7144a09dc0c590130375062e32e8df302ff241c79640a78a360e142f280a715b6101a056c5ad039a1afc3f786a900ea37cc5518101015a05fc40a40ad839a01d46f98101015a1afc3f786a90316249c3bf89bc839b1afc3f191cb00ea37cc5518101039a13bc40a41cd94e22db42f9804f1bb105fe3e9804f02fd062e4f885e31355060603a80af9be61974796404f86da2aaa01dc04f00ea005431e803b00161afc3f187330302062c21481cd015e0c5c42e82970caa393421e82bd0be2149c09a81e7122e12c20e6c6bf0fca1ec40e68c7b13520c1c4538367154d073635f87e50f62002c1698a8b092226a20c5c1810c7a359c8208aab139e18f482085030d7e1f9439e87b1062e4ad472684ed07fe2aec6f288a706ba13d46bd41818c7a2a246958d67208100ee557814f001619d42818ce514de13d41ae82d3007629c20bfc777157505b664e85e3174d053e31e86bf20821f940a787b70bbe2c5a057c4291bea2a2a056ce630faa1dea027c04f015a38140c580af13d9013e056804f07ea0c7417481dd0b7205fa027c04f0c5e08bc048414f9642178c5b540e596ba4332056c075002a02b404e8d67029e03945588ce51a1e2b446fa81e10681039631e904118f60394214414f951231ac4878e4081b337d45c940ad815a027400a40ad809e01d400a800b0c620a7448f863d01b202b433c8a89155e2a2c56883e303c20e4a056c63d015903660c08da90c7a06048e289e712be1f9444d875b0f2e05b466040ad84d6410203ac3f50029013e02780d9015a006c770800b07ea01d48ff85b31b120f042598394815b03641558ee107ea047c3e2863d015903965578a8b00762b446fa83670f850366389804e815b19843f28d67208231ec5448aaf160a02b2057c3a1015e2c2c5808aa115ee2b7c31b83171e3d02be057863701b231746968c6681b3315452340af829e31cc6d389550c1a0c5c0a88d0c809f013c770809d8b66002a027c0af009e02741f0838701c902766b3826b013a18f416b80d9065502be02782ab023e196c05783f50a7a0c7400a8d6b03ba240475e8370815f04c477087d700160df42c7867f0c6607ec22a88ab1aae0872027c2ab023e147c77080af0266013c02b800b0f8a0f0425983950c7a47143f287b10f0a073469c8e4118f62a24545858915f212445e840af9dc2002c28f82ab023e1364245835d01ca359c31e80ae8a3f0fd477044ff97fa17645fd4087810e24ac27f4515810e3b1a27fcdb9111513be3bf89a284d72da4581826b03c22aea0e8c1d113dd131605d85bf077e102a250ca47078e288a24ece1d1e590f861f089a489130c146cb42ed8f2e4a1421f82ed1cf9121660082ff199111d62618996813717a404d446b89223a7a22dcc69189a162462242d787c247143f28797131e0b5c5928b1f162e2c741e3845a85af20e416b8eb087930f2400542ed85da1742221cb291696190c221445b9636471c58e4443968a2d2424e8b42866f390419b9040887b190c14b8e0a8853416417f8c12883707a465d440d85fa0c1453041fd83fa0af21d0c3a11602142456f43a18a2e142c6ad42f985f22792056c0ad060e0c045cf40d981b207841d043fd96222d245a6840914c10fd62dc800a87d30ba446143d79f3e07e21e8ce2907ae1eba19ec36707a10be625e89e082db2a7419e8c18813b26fc0b682f903c202721c3c38707c736a40f089b7097a26ca1f0c99d097a26621d0cded0727357c4b7432b95122c0c72041fb9aae07ea16bc5050a1e2d9a126cbd30b122f820b6c18b1a560e82057c635049a02bc4dc816d136a26f44d489a708960a5c195416d95062fbc5f68ba302da1b143fa40af815e18d45448d2b13ce28dc6628a5113a22904529898302e215ac22582d70dfd09364c5899f132a263c4cd89a3049a0e4c44043dd9536142c28a8b7485f3062c17c8b2687af1ccc65042f9970a29d42858b85171629d45be8b3d169e0be45b8430b82a20c2a1e9cbe90bc617741a68d58872b0e5452a43879ace36a41c38ad114710e1e5268e310f5e165c4f289b71436220451f409d9ace09ac0728d6718b602746c6426b9c7a09ac58142d38e2637aa009c2d3002633d21b8c3d306e20e1c64443d39cea0f8c1e98448870f39d41c38ac487a71e1c33d83d307ae2bb457b85c116110f5e1eb87e91b2617046d043d79ae635f46618d8487a732c465a85c1198d0d6e28c835b20d90ee631b8702874335a46da8ccd161631cc6d38c0505f236621cac9d713da0a5c4eb8a2314b228f4518864d0ace11141ee43878fd234021b8c30505fa2ad207cc2a513e901c631a8ded238a2b8c1ff87e50fce258201ec03d00e1029e05380f905810db618687d28453178453f4035825204c401a86f104510d6e3a38230827f184409f434194f214545d04335866a14542858be0867b31846618c58866f18fc3218c50866b2a042838a84866732dc6ce85071b010ca64db851112dd0c962a7852f058d0bbe2ef844e85bb305c61542d18bbe17844d742c191221c1a15cc7a51aa90ad628c82308523177c2f08bb08517))))) (q (q (q (ReplayFast.packedGroup 6 0x32cc2a287f310410d6e0e5882b028b147400582e91e5226b476f86990c0e410c2b281450a4e03bc134831d0d763c5419e8e3b16590cf678a827911ba416c8268c368397002c17483db039606ec8098539001621046918a0d140a283c19e8a0283971a640058e9d039615541ad87f307c62d8c5328b2d16a218dc823418587a60612120c1d308e609021acc69b23b107ae00d81ea85ab0d6416a407b817603f403d43e793260f8e4d689c511ba27ba095c31d1c9604aa1edc00b0b6e0ba211ec27904790f4e0ca8d3e86f719641bd411d854604721e7c64519a10e8662b820c872b2d641828a7483b30a6c0ec83c0872718dc5654387861a14ac12c81510c29070e3578e5706ba0f0c0e14385870a2ddc2838b7e870b1414765437d932a0d9c4cb437b8546180a1b8c359056d0db631b851306790d8622284b70e290d5e86e90df075a34ba0b6c5791a320d9c0b643478a8e15921a0cde103810cee4b6850b1335015602a8d4b12dd0cde32e84c70a0a39bc50487291d410cae2888505097a2bba0d7cd27035d0c963ac8066823b116408e42d981460dec56a42c58642168c16c42b9824e0f6a06fc0df01c217fa159c08b205d06fe30481be853b018c00a41af99d21414675406380e606cc00580731bce06bc039802909661a8432e85230bce018c8f58c0f183e12d46a0885d020617c4007860b252233520d7c0730052002c2918063035e18ac29182ab0dca09dc1dd817d1d8509c6291812f1a9909b61bb889284c70eec357425982a237ea039c073002907461bb81d082a70ddc2ad82c5209e0d5c9578402812317c42e64073809e01cc0a9809083a31a8c8ed82c482a71afc3f580d98bde0a3406c409180e6013c04881530016205c2d98dd682a7002c2bc86a323b212ac0a9851b0bde197440b85b30be209c4262885d04222d340f48cce82a71f44632409180e62a7c5598e5510b901ce35f87e323961f9439e86370af2002c039809102a6098c70c88190bb22e6427f81d117ed054e35f87eb0b8e1f9431b829d07fa2a342148b4104b1024602780730016179c35f87e50e7a1ec431e863702a609b418082b320d638647b3809105720b5e19a82c786ee257215ccde5114e35ec1ae895c856717642f08bb317ed09b635f87eb0b8e0a745468307155e10a45a085b3175101ce35f87e323961f9439e863d057201cc1318767150e2a140e88a7684c72c1c19482f304c501ce31e82b9009e002c2f3865d0af2146c0a9826d0be20acc2d984c500e50ae65598a791bca298214ec6bf0fca1cf431e829d0a161edc40a85d917550a765d28cbd1bca0242136c6bf0fca013c42e85cd153d098e36f851104c509ae4ff85111c9d098e2828a9884bb16cc58642598b662a2a027c24d014e013c50e424d84b2029c02780291a56093212cc04f014e176c529424d95822052056c0ad04c9013e0278029171908be32089b0836b0d9c237404f809e00a44f8903913b9013e01483cf0a12145c2ef86bf0fca1ec469081b5009e3bf41f38e350aaa16cc57e41b59e1e34820b6c3631a49053e7038258827f047c4e3410b85363a2206dc45301b5036640b85f110e501ae52684bd147500a601485e90d420a343058bcd1e1209b478e810a809304fc82040299be600a201dc65d201500a600585b30092197400580291b2a00ea024c25d0c7a01244ce8475014e01ac62386bf0fca03643b3844281b32c5c2c48b1880d7029c623814f16420bfc22140498d7e1f943d8825d014e19740248c9708d6200a024c25d0d7e1f94024806b0f6203645f38cad190a1d9a06cc491172a37d45d0406b8d7e1f946f787b100d632145ec8767193d01ae24880d9173d012612e80a70fba01240da8be5066e0bfc655404984ba029c3ee863d00920cdc35f87eb0b8e12140b682ff18322d04035416d972e37d45d340498d7e1fb434587e30e661f943c2800b0746029c6e1822f05721564024824d198205b422d8ca11b5909760d980290cba00ea126c675064a29f446283eb068d08be8e287e50f0a06d41a682b90bc20932116c8b3061a22da056c053015907ee071925a83db285425c8a1683a30c5c3c540fd81fa09220e6c1ed01de0e5c60d418ba2be458c1d68f6c82ff097419d40a78cba38fc03ac65d00ea0a6c0388e250c5e3fcc11785b900160fa203ac07105560fd432e818b020216e45e280150266044c053807105562f140c5810107ea0054099810d05b63b1c2f685ad04c616e4989865d00ea3fcc313862120260b84275830917d6052c13a83b1104e074203ac6bf0fca1e140898015023e19741ae83f902fe500c421874b08e2206c03a418b80e20aac1fa85ed178a0734810822d0b724c4c730818b037507360568ec68317312424f81819e3a09220bfc69f202639a405ac49f0c1502b60e09019019e0882053c4b30e962892048cb3517062c741798b4680e301c432e8e3e80e316b42dc807080eb0b1c33287eb0b8e18f46778f8b195e3294645859d195901c603a8df3154602b40388f051e0e177440a80b508cd01c632e80a7012215bc310862d015a01d46f9807102fe2bc4275874b030204cc0298d4f080505fe33287ef0d5219740538071015a01d46f984e703024c4c44f83b10c7a2a8c2c98815179205fc2ee85f3173a30c45d7417f992a161466c407180ea37cc0568aa30cba) (ReplayFast.packedGroup 6 0xeac11a8a0a84cf00fc8829103075608d40a08a06846b00fc882910308ba0e8c11a826721fa43fc0a080451fb243fc13390fd074600fc882910308ba1c9c1e0876509e213242a69107033605f47cd4267846a0e8c01f9105220611741bb836f077e3d1c87f823f04b7050479c86c709e2082c26491010a9a093e6a39106846b00fc8828099091a1ca487f823511aa1de41b78f471e3a3f641058241856e440211ac03f21fe1ca424683a3220a440c22e809920323f6402290fd077e3d1c1ce84f109921534883819b03710116393804507da0c920a0c48f0926441c0a09050807f440c22e809908fe43f4120823507be00fc11cc6e51e8d00fe11c803e8483440c12783df0481093e881847f21fa08e422e8099114a3d1c01fc03f12d21b0c257806721fd08e61d290fe846b08d423f90fd220602642678a1707da3f640979018846b11fc87e910308ba123411a83a321fe0d1412082471e8e00fc11c8968848f0264372424188fe43f41f6823f9e3a3f6211ad0ff08fe43f423e9103074a08d211cc91d0d8508d604c8e6d140613a41f68fd900a63f54055423180f23d1a105c3af07b23ce20fcc00b0505073e736835306aa11b2021c057252e010a091c48d1cda048c880876121fd00f687f84a7007a0f7c78c41cb882a104c8848267220d06fe317862508fe344a0d7c3ed1d7e1bd20bfc3bd2625039e4b486c1253a1c9c87f40b7882243fa04cc09901ee3f6204cc0990192034407380cf10aa43d407d8f47016e05fc36a418d881e440204cc0e722060f7c0c6403da1ea42c401e937f013106361f2910107da3c6487e415f891a105a073c15f21fe033406780d1220e1eac7ec81af2202063406680cf01a21eac7ec80ff21ea05fc06680cf01a2440c3d58fd901f63d1c20980b701ce10ec2da41afa20603fc87a80cd019e03443d58fd901f63d1c20980b706960f940bf90550da21b3497786ab082e14a41e6417f846a42c20afd10701ee3f6407d80ff02be05fc880415f81f63d1c01c80ff2206104c05b815f031b440c06883df07da21f487e403d9e8e231c01e90b082ff3d1c01c9103082602dc1f2815f918e09ea05bc3a3220603ac87f83a519e643f2045c6b3210901c604c90b080bf01c402f81af016e0e142d885b701160ccc3cc89271bfa124205bc3851b661afc3f786a900e206bc02f8927011501c602f82230a0637cc0af80b71b66018c0388798816f0b9c05b8c6282bf179c3c4405f80be37cc02f88430f122fc40fc815f1b66018c3cc415f97e21e2402f88430a06197c052828d253d017e02f8db30cf206bc81c808a813f06fc41e405f97e2017c045cac7194d017e2818fd5035e18ac1868bc500be0c740b280778b7a1c6a02fc2e523fe00da021c4a30dc1003603b93830416058c2af862b0c4e187c31483df0bda088c0e5837906e611847a7820d0422017c0458249039e127c021940d001a0984140818d02fd022e9c1821100be022c1ef815f013e08fc007825f04c208ac20780f3049e374c140871d04ae09fc1a58419031a0e7a03bc6271076082c2f682471b76052c0af8076841716dc49f41ff924a473a0fcc93f03c716ec00541d592361a220e6cc750f15072e2c7867f0c6507264f68c311401037e06f82c1036d0696005831c8307192415e8f2b248505566148f0280fb0b9403e414585ca00620a1c5db1b9904c6296864682570c5c4f6412580160ba206bc6830d09034e1818e36815f04bc057829c813717f42d540919b56319c0f48b848113082c11c87210b9d021e31c8dda806b0c74007402d8d3e146c2f380910c1500ae26c8f72804f26fc10589ec80471ba494e8495083a3fd40aa401980160ba42d8800b003218ac011831d02ca073412b401980160ba4337802700160ba401a80891c36034c06a8019243600ac0fc80d7005a022c2db809b071e0a4c04388110762051201ac02701a6002c06481b6804f002c1748699006a009c752882b025e1db429087130249009e01a800b05d2009c9898cf30261009e005812b004e14f418e8e4b039104ae00582e90d3200d4090c51909b6410c11880d1068d00d61ed803500160ba475283890e36009c33783b0806b1c6c01a80ef801606ea01ac00b05d219bc01383db0016404c1c4812a804f002c01a802703060aac077831d03aa01ec0a18137132614f43f9812080f717a403d4183804e002c1748699006a2d7c98981a5026e060c40884e30a7a1fcc12088211325069601380350287002c17483db0376002c1ac8827141a2814507836d1405048686d8f8503fe4432013c00b05d21a6401a8b5f0a420484240847b004d048600582e9024204c63378486824300d400582e90d322d7c29087430bd204c40e081a50cd23784056403587b6002c17481cb006a3a943378120806b072c1ed800b05d200d41c481eb028619bc005831d01de404c408918d20d2281c24a83e6806b00d400582e90cde009e0058027037500d60e583db00160ba401a8ea503c500d60e582a507b6002c174825b04aa120474e870f0cd200d20e5c00b05d219bc00582e903961c6c415826f055607544c9826910220f4a134c2ab053e050c34c800b063a09a4077871b1e52147430385651256149c78a833d1c762e42137c1cb10561c6c4d6899306b620441e9800b03a611cc13780ef1d350f4e005892b19be)) (q (ReplayFast.packedGroup 6 0x295431b80ed148d03fe02a84dd09b2394c4c484cf147a293c29684b3137e0c1c2dc8a550c6e20fa078c5b914a903b66bf89ec81d70f7c12640558b7203b425986650fca015426780eb1306279c51b879719862902075c0f1128a03aa078c055099e28dc07684b30cca1f8c8e589fb1e06279a075c055099e03ac2dc8a3681d7015407684b30b722744296875b13cd015614e8de701d62b941e180ed096619943f28797099e01540788a3b238e2912078c6650fca4a143f585d901b21ed45c682050f1a052c4be897512e609d409840558cca1f8c8e587e500aa03c42ec878d1be625f44ba8f0312e503c64c389bd0a222062076c4d901da16e452440ed89b203b42d98a4a81db136452684cf146a190425991c50fca1ec471887f50afa4a146e683c315ca03ae6f3804e81d347dc05d83c081cf16dc71f40df8be62d04405893a81b7002c79640c7941228441e38a02816f128452d40998bba2052046c5b70119025e32288d8811b023404b833901fe179434f8f2d252e38fc24d81b70e92066c04c8561021200340ea40998bca1a7c414906d110a02b204bc08d01fe179434f83f51e5a0a9c4608ca91c7e1cac31581bf056902362dc800b0d3e179430585ad0b72179400380de811719140e4407194463cdc4c4406f87020ddc2df40699d4a399c1c4405b9966337c42c4053888e0522022c51b11ed010e1eb8000807f16f4005403d860609e418788d880731aa49bb4023884e0b32008c3af092601bc00886c0801334140554001855a43fc00490fd0086441401c80010a920e9c01e845d0a32120c089803f20a2124c7a4878f0dd2008c6b7808b220d00fe000803d001215ec202403d807200f47ec805303d602640219105001243f41d38493007e281c37283c0807f010c8828493026a00f47ec800921fa0004254853b021e421404b9102807b440c0219105001243f41d380390002152404c8411008a03b401f84391e8e1df436b92ef113a4142004d10321fe010c882803901320eac004877d264e01a4880803d1fb23ce411c403d87f24062004d0ff00b601c402191050756104401c80010a92091c7a380f1007a002421c8fd922020f7c79c86c709e2013c265848f049d01c601c8d62801300042a480f1007a002421c4069808644141d592ef01ce105a02dd0ff008644141d58411007200042a4809900d20d4406d91010f463f6407683e500b610e47a3877d00e24bbc0af406988ba43fc0219105075600e400080991cda01a40388f47011a1df49938f391fb2404c80c408d81e2010c88283ab082200042a4803d08723f641ef825a80e343fc0219105075605041df8a0680d311e422e90ff008644141d584110002152424684c90f1e1ac494e877d082e440429f84231a8e220c1ef8fd901da10e202dc043220a0edc79c86cb0a6e1b0c98580e90002152421c840f2202023403881cb21e900f601c91030132406402191050002152407883b70079010e04c80010dca3d1c2a490ff0086440c075841101e200fc87e847f00b60f7c21c877d264e3d64858405b807e43f407880390002152404c87a307163f641a88f3922021b2c1f28ddc808743fc88180990dca3d1c2088043007f00e40008549008a25a49ee86dc807300e40be8fd8807b0f7c1fc818d087100e69b88f47007200fc87e8167000205cc0d581b3210a016c8288161080a440c0e780eb007a0f7c1f2824080b73d1c074805b00fe440c06380b700d1031e7a386c101d63ce2034c1890dd201a435683c502b2092c18982af063643ea01fc0c701d200fa063c1670002152404c80c7114a440c87f83a3082206ba063c1671e8e1b6c881403d9e7203a43ab4001818e414488180b7007a4414000849321fd000687f8001031209ba004c3e51fb1000601e9105220600241d1800100221b049b885af1e8d004694e86e90732004409c40e7891a0502063c76302c1025e7f08726808b02641ef83ed20323f6201ed103001200f4021c3bb21f900f601e803fa6e23d1a01ec09900b603c44b486c10dd201a401e80c70372441c0c38197032a06642099051210a43ec6b78107078a1bbc18989e50a52057201ec16702fa010a004c03d0132002487e803f114a3d1c271848d01ce440a021c6db1fb100fe882803d11ae00fc34c8df0807f441401e8810801300fc01e80091022441201fc03d09c6002601e803f02fe00241c485b709d500267a3910321fe12341ce921701e20eb4208804300ae00f40048133270e05f43658f391fb100fe24690ff013244140228f47075e048c1ef8111242e440c20880f100124bbc9c3877d0d9610e479c854d1fb2441c0be819b001606f2004c3df21fe015c01e8099082e0e648808009162601bc7ec86c3007e4c2c84280971ade059c0f5d1f920a1048e87f803d07160d44880820b047d011602b809900f1010e01e8113021a010c0229105095a194446b4111873a440a022c043007a07ac2758e6d0ca2162c0884043807a043482890ff00ae010c2719104808702642498a07075e08c201fc17300161f8201ed0ff046a00fc882910308ba02641d58267091a114413d82690a9a441c989819b03f205842528f471fb220dc0dc80450072082c0b390fd02464404021803c84f7099c2469103046a0264828827b114a3d1a13dc39d242e35bc137c775210909a601f91052206) (q (ReplayFast.packedGroup 6 0x390a078c0f10b6203fa078c9e9026e19144f180f10966011447789e4826f27a42f989ea81e301144f280ff026e03c44ec8b8d0d3249344e0813f1c7504de07f803f02b204dc4d4807d01fe276446e924b1381056602289e5027f14ac4f14137808a279409b85230a4227744f189df0f7201ec2de80fe826f03fc2de80ff0e363f5403d804513ca03fc13b80370982051418f89de808b03fc34d80f113b201f44f58045249a270406f8136808b03c44ec804501fe2e3460589eb0cf2136c26f84d513be01ec38d89e1028a0d8401b87a913cd03c601f80fe808b03fc2de807b011a279c02289dd06c627ac4f185090c35011600580ff0a360114314867f0c3e03c401b866f028a0b94081c103006901162f3804501fd04de2d889e881ff03fc4f389ed13d603e404689e481ff27b409b80ff0d7e1f94942863d027e26a409189ea827f27b403e86bf0fca1ec47d289ea826f03fc4ee89ed0d7e1f943d8863d13d61874713828f13bd04862ef851306ce04fc15540ff93da01cc07f8df3171903fe4f689730c7a03fc820850b13c503fe2ec89ea81f303e42ec80a713ce1afc3f187ef23961aa42c289fb001629042d9852b0d22294207cc8e9250a18f409080f901fe25ec01488e902421ec407f85690afe0d742a481371056017a09bc8e9250a04843d8863d01f203fc4bd85690afe0d7431a843f105604dc18a89df05fa27ca09bc9dd05fa27c207fc12111d20a7431a8df301fe2e3421f40ff8a2203fa07cc8e90f6204842b4857f06ba0a7407c86350a9204dc194843f1be62a8a09bc65d0a9226a46f9882b13563a7c5fa412191d203e432e8121137238fc47480f9024226e431a8549065210fc1fa8aa28243048447487970c6a029c50e86bf0a1e1f8c21f91cb13ce290429583c724a60bac371412191d218d42a480a70242260c6ae8e1913cd048605389e7014e23a431a8121087e0bf44fd812d851a20f2090c0a70a9219e402f903904e2002c4fd40ff8a0a25fa07cc6350bba048417f843f0a0a088c07c8549044603fa090c6350812088c2a4897301ff177407f863d0c6a1ec409089e30a0a10fc18189d9001601f47d28dcf1a8a307c3dd41218bba197431a82ff087e017c2828e3f015e290207fc63d0c6a14ac4da89e30bba0bfc2868a270d7e1f9439e843f05e60cdc4e68bf5128a04b207cc97f081226d2063ca330a1625f203dc07b1421022617e903880f703e403d85f30b62283a03dc121001627bc4ed830d05fa022450685d90c6e01ec07f89770912282c504850b02a221c47a79013018d03fe044807b0242002c4f789db061a0bf450685d90c6e03e450480ff141604dc14081650b6249720a7ce210a8103fe282852b0d2d0226005807d024203fc4d68a0d13de09e404489da824316dc07cc0f9142601f435f87e5000e1ec49428a0d0fea3e942ec856906ba26b42e9882b029d03e64bb8a130c6a002c4f783050d7e18f43f287ef1fa61aa450180f91c1a276a07cc00b13de0c1413a80a7141a17640168acd1415031634d84db018a3d4c61185190ce2051407c858b063103163118451028a19c203ec07d018a01f44d28159133e0a7435f87e50fde1aa46f98991024226744d1898f005a09d47064121933601f44d286bf0fc6472c2958dc9131d03160ac899f134a18f406289a31c4e0d74415837c80fb01f409089950a12266a090c07d018a05742de871b007e2644809898f13360c342838165132e3a0418e407d82ba16f438d803f132205644cf89a30ad21764090863702be2654809898f13360c344b28165133201f418e415f932604840ac899f06c61e6a0aec03f132226740908159133e18dc4c789a313360c342ec89570c8a16c44d040c5818a0f740908159133e05744d288150bb2268a0aec5bd132605644cf80c5132e0d941ee81210c36268a062c15d018a002c4c881212072263a062c9a5204e26944c6815f02ba002c4c8899312da05644cf901f0b6226644d0830f018a2674288852d09760f3a0afc15d0016264417285b1134626844c6864d02b2267c2ec81210c6e0c3c2f9833b1c1105760ae85bd1349057619d812102b2267c32e86bf102a1fb42ef868b132a1ca4163899907c222544ce4121824205744cb8de712da0c044c7415d88ba19e433b8159133e05744d2863d02be26541be822f0b12266425986bf0fca271c08f810b0555057e0af898b05fe263a0afc15d134a05644cf86bf0fca4a1431e8677131e0c044b6897b134505762de8121801604820acc08d0b6e05640b585b9132505664d286650fda1a2c4ce88f3133504864c882fd131d031634d848d064e031409083dc818b25b418280c5132a40b40ac40c5818a0e5c0acc5bd13250316193864b091a031438c882911ca264c259899706ca1264299899a818b126c06241538bd621aa01ec6490079052e28981b4829325141e44141833e046209cd1fd112216cc90d40cb8856032a098c3bf08c1048e2ec897a801b19f40064113970e31b2088c5db1c2d043e35f87e50f2e110440a40d786ee054c95780d682131ddc18184970e9903fe50681e1135903c60268cf3081503b6389875480ab0eec415805509ba03b407f89bf0bc203c207fc0ed09ba01542678a3d09b2293c29684b3155a29542ef8a2315ca0f0c523844b09f103b602a84dd1312133c51e80ff155a) (ReplayFast.packedGroup 6 0x23fc40288e6810f1e5404080850dc501a693a86510dce12c416a80e1023500460bd80108007147400180119faa021403f80830abe00446fb806f1c01004699d855e800701fc04180030abe4cf499d8df68007014479485bd0bce000c00884d5028a0ab2008cf290bae1e04043801100b71c6c1d840118b1a0e22001cf290022016c001817d07ee05cc72c405b802204bc28e8068802304bc79485d700221c6c772805b02f2021c03e80ad0c0e0282056c83304f2208a050c07f1fde3bc41d48ff0810f01fc04188f91176264c4858909060609e4777808680b7004438d808100fe020c0508fbd1f8a3bac0d8809500b63eec7e38fbf075208044c940a19dca3c72008c4df1de5000e34d84df249a4dc478e81730162000c05e80b9010201fc7e58eeb02c23ecc0088fc6811f22b432482f680f3237c46488dd111d01be4a381fe80db058c2af4051807e216a024c15d00a2012432e812f1e5901262f0863d04462a8c8208abf0d7e1f8c8e5804900da29b45308bf50a963722036c6bf0fde1aa44938cf880a305740288303067e014417f8303167e01b402886650fca1ec411184910b662ef2036c05f0bc2197403684f719b501b602f85e10cca1f943b38051060601b44508c770fca017c2f0882519e101b64c9882516a9014631e805f0bc24102024c5e100920784183881502ce09aa024c16700e60c1c2f080491be61afc3f786a904d64ddc55f4005811a15ec266802310523e24002402380a200c40368e45000a008c0dd406d804615ec0dd4005800a00d47114051804625640dd404d8062002a011c031063e0014092812f08a2013476c8f7b050e00dc011404d825e01342908959063e0014174819d18661b9c154404d825e00c40058005006201bc00280150a423abc4ac81dd00a201342f780a5030a0922028c5211d5e00c4003404d800a0c742908eaf05d211447bd895902ce00c4111838d009a01440c28ff71fd6231c0368f6c80df1484757801505d225642288f7b003e0dd4451819524360c8c06382c280bb1d0c018864f063100c6018837f06de0014037805d113101be06480d505662604047814680bb321c2678729000a114402e806f203203340ad807905d219442564079800a0b4c448881680df01740028713099e11443aa8651179a0ba2018c5bd000a00c4174805d899e042c1534031851a13d434388d50e52133c12480f50781008e350876c801b0eb403d40058046321c01180311be6133c394829b08a201742418aa506de1d8c0378865001a00142ba851480df196433f80ad0382398410c800f034e0b2c258400d8e52003414d865908a221942f480fc80bb008c01887290cb21144343868100f100c62678729001a0a6c32c84511d8a00c43ff8c3d1db21a1c340837f0036260447680fc809b02847bd402385360aac2f4829b1cf60a6c0118865009a26040069027126e15d42df404d8536008c432800d204e15cc2df402380de013408e857b055e1234106823703e2012c02e802300660d0c13292eb0abe068c09d81070dd60f2c0e281c704224e0c10a40238cfa114409e816b1112003c01180b482d71964647413d806e196425886270cb2222400782c908c616aa08ec65908a211fc256400588a200140f7406f93020034813829b0cb2114409e811d08fe015c026816b0de207bc037838c82d705ac1a88d4e80f301e4056416b806e4a04007411d905604720afc3571a5e0ecc709411d8af603ba006c29b05560a6c00688650bda2604669400d8d0224cc3138e5d05360474006921b05563c741f7411d801a17b465140fd8aee01e600e8340809b013407e807880630dbc3ff401b827a1164002811d0cb206842584005827a196471783bb006200140948dfe800b006c90d8459027a0a8c018865902be00141bd80370ada075a0afc13d0cb238bc172808d2805052e0e984730485043e1c18617029503a605d8248818f07740c540759a3e34742ef8d6080d701ac03a80a71b5101d604680e900d6031c03a810f102a2b0c03d82c70e21043e03580c70966043c3c08ac0821f01ac561807b018e06b40d98a891da6411440b40e980d6029c529406b818e01d4074806b1c5601ec08788150bbe0b1c510410f81d238ac03d8a45018e01d433b815f08962dbc726810f13d5057e0ae8cf7060a379c57a415d9be60a72074c0c701d21dbc6f380e90bb201d440a8be306020be2074c0c71e1e12cc1ae895d15ae01ec1b18a62818f01d4785871f121e176440a871f121e0a7432e8df31e260bf47194075818e139403a40c79e2214240f680c702ba12cc32e890f144a17ac1bc80e8818f3c2c06384651e1d031e0638ee31e21031e03a815d0966031c05283d4818f031c5ef863d09c1031e0ae84b30c82389c1ae8ad680eb05742598075018e05ac25c864102be389c1ae865d15ae1f120afcd7b0a162baa063c07502ba12cc063864102be261c713835d15ae013a0afc50b097e013c1638a0880eb057c0bf807515e505fe28580751b1d05ae1298ae082bf057425f815f0a163c440b58075058e28320b5c50b0a2e28620afc075130505760ae876f02be12cc02f8a3f0a1209b450d415f8cba1414750415d9d0a0cac14a84bf2076245458385f30b662a4207dc0bb01f61de48fb41599b6e3dd209fc2e50b7a134400c41378ca20a943788dc51d3a)))) (q (q (ReplayFast.packedGroup 6 0x3e62021d027007316fc0538004805f013c0024027819e03443e7401185ce16c402140098c921da2002c02701e200445008009146200bc0028a3d007205545274039802203c40138009146200bc0028a3d1312296c0468a55148e18dc2ec8d7e800b00140dd400994b601445278639004e03c40088a01061a089402e8a550012176401c84891311017600885ad14b217cc045405180a217640468a5480a3014431c80f10022280418682250df9009e02e8a55004e28c40088a0101e2023471f8a4f13120e1c523405d804e28c40088a0100fa03c44df89270e9a3c5c028c507148d009e0088a0100fa03c44df89270e9a00bc4c4802714aa18dc2f0906b148d009e0808011140201f407889bf124e1aa413c830d044a288c2f1804d146200bc0388109004e296a026c6390e450046008809d14b100461fa8a5501e201f42b38df313ae04ac0088e550f8100461fa8a5501e2013451189bf00220bfc1b68a30809b002c0788a470b72295431b804d005e00e451889bf088e296c6f982ff0ad2009c4eb864910da3e42026c00b148e2624028804d0e5228c422380f102a2142c180812b05ea3434527852709a620a2028ca4701e226240a8850b060228f459984fb0f3e1a9c95a804d9be6275a01cc5e9025a280402680fb00710136017804d01e20c345278e57078628c452382f10cf616cc406869514b101360178a3100161c6c5008039149e235c0e18a468073029480992a301e20c340b2402f825e379c06d402380aa3dca008ca5500fa26fc0f08a230c6e296c2b48011004626240388517047a2804005895d06ba02dc1f94023937e008c03e8a230bbe18dc0a48a0100723ba42274023860e0c0c4c48149140100464df800905fe03c2004c003149e01f4511850f14aa296c2b485d90c6e215c20f84310b3617142e58795001228c400889bf03c23b741dc8a1306ba0da402a8893148e02dc760898900e2479c08886e307e211341038209029a032a008ca5514b6288c0048a310bb218dc527850f08621e540088a3d0a5a387c5234011809a008a004ca4f0a1e176431b8ea68007000c3f2802e8007000c32e80ff0e7a0024008802f8d7e000a008c83307ea1f9439e80031be6018c46d88eb0102020c17d400380a220cc00180111045000e40f8003060a020403f808304f200bc11d867502de17dc3a99376805f055c3a893768007000c42f805110d20044431885b00fe16dc2d8887f10a6159c2c0401180d2212c0088081010a01fc01787cd0f961a34353867b00de142c3d686f30f7a216c34d800300da014447d805d11f901be028808101060282017c85b0d3601bc0178081010a254c28587ad0de613f449c8835128500be0428083005d01be42d8085010619ec046806f005f1754017406f800601b4028890512a6258c182850b0c6e11242ef901312510046001806910f6004442d869b000621dc0368081010a1eb4379886f10ea017628c805c80d3000c040808500d221dc37180118f3e1a9c008406980a220cc02887bf010e1bea01ac63705dd004600180510102020c433880510d1002604080831009000e42d805100060044172801100120204042807f1ff602b484b401180120044040808500fe00d418e806900de279445888c906060c3c84e90011d6605ec04280830d32221c75288eb1ace238447a85690a1e1fea037c011001201a418e8081010a01fc186909d02ea4002034c081010a22d446f8903119a0bfc95a87410cf61b8c47f4009802202040048527204e01a445a88df119a0bfc95a936f1f0d01a681380090a4e00440408085010601a403c880505ee1d0430986490cf6140446940698102020c04788b0801320b404180ab00de002403f8fe702f201a4745831d119a0c5c89940698156020c040806905ed02ae055802e815b05e474540ab801205d4004806f015601fc04180ad1fbe0c740cf811b1fba079440040ad816a02b405840b5861e4e62058c8cd061a2322056c07f01060b947ee40ab815602c404080830a5a1914471859511f902ae037800902ea01fc0418e7f0b323f5c05593671fbd02ae03f8083015a125408a8fb480df01bc004c0110012087410f80e3123100260408083212200240418081212602ac4ad85f3005d02ae04080831e1a0044846855f0a9a423c07b80b51e960fec055801f159102d604080830cda4222004c69900220022058c0810106240c4f2859500d31914017c5b110a500262128f0d0abe03dc7a583fb00110046008802f010a01fc72c8e0102ee3f52017c02f002202c405a8f0d00fe020c6fb87051fbe3a94041807f1e1a49d47da8fe71bee01a473f8495015902d60088f0d00fe020c6fb80b526f20c740a082450ca60dc205ac011005e02d2058d40d124a1f7c037802f0022020403f8fcd01723f3a017c19b0022089c906808500fe380472c91cf0232158c01786330a8601fc04280831fc6038c213902b0162214a05cc68f1f8502d603f80831fd23f9c3478fde81631e440fb8fda815b23f418688e2802300442af86990eda017c05280ad010e1e0c058892111fe239c49882fd0c7210c42ef85b7129902c634c8081010a1b8c295867b101a02c446f88fb1f0e111c21988cc8163020404286e30f3e1a9c0418805105902b604080850106240c4a489e5145224bc40240878102020c98c80870143) (ReplayFast.packedGroup 6 0x1f9431a8039000100d602d8025004615e401a85df00dd00d631a803d0d7e1f9c012805b004601a402a8a67006a0c3455340698522015455c4025807a15e400080250a1601a469a881480d3142c35f87e5007a18d478b80390bae17640368baa804b1afc3f786a90fca00f40398025102a1edc2eb806914f100967e0830d004901ce0d487b714f501b635f87ef0d5201a678d8e0d0be2020a031c03d00922ee481c89e480c3008c02d405592220002026c507102900f632e80ff181635e201bc1d902d211b201ac20f20362ec431e8de519c500c626c8780805b10b40a7402b81ca01f2011c0230bde09cc05d837700aa0f02011c02b050a2b943a280d10046379c72f402b9ca24abc142400f8cba1b940148f2c800f14ac000c001000e27da000c00b0b7a0002003c001000e00ac1d1800f139900ae03e802b01be2912015ca430b620002003c5bd00f50006002802b002a001431e802d006a00046f2807c800300b401a8005000200dc03c8031011a001c6a2805e806300d4111800500621afa01bc0011c7e32e201ac035005a001435f87e5250a1ec431e8001014e004c52081231bce286430e8a26806b2e940158bb701120012018c7ef0d5200ac039402d997a00140448cff005700140ae8a4101ce000200cc013003100461b2807a800300442de80008043205c1468139045500460158004800300ac0008004800718dc2ef803523da1e6c90a86bd0c3207f2000c0011482000c03d80110186289c2d38a448007002c0098001000604fc00c866900c606ec00980190af601a44ac400380f6307407784db017d0006000802b002216dc0468bf916022e146d08e530b7201ec009800b18ce396c6808649007a23747e885fb084214c43a6874f0ea61aa4364868b004204046be80370aae10d42d68a5901223c942fc82bb0532000a010c6b70d6a2fe413c8d5b0aa2024c743804d016605c430781df00420afa015c061002616e403086bf0fde1aa43f28013009e00b4008806d00e626d402487b7005600c41ee4073970232e45f9892719f501b66f9806180e601840538c61197201b46fa807e80c301cc0168635168e2c7459a8b81052e0234135888d170500c633a804f005a18f403986bf00261f9404080491bca00ac043402d805a02142ec8a44805b01840098031002220540168aab058e3f02016c0610022205428180850d7e1fbc35487e50fd6004c018804f0b6617a41638087005a173406c82750be6383467e408780222bfc7b38d7a810b029c52040618062029c008807318c232e4036800b010a135c7c88061102a34ac0e887f6810b217463040618b863692018c0a7044618f4008808500e6318465c8afb170235746cd806d052e0c5c6fa800b1c5a363c0188d7709864054331875b0d721f943f1852f0e7a1ccc7c882bd0b860182042c0850d7e1fbc354865d0b0a03fa042c07113ed020e13a870681030ca416b8aba8057035c015407f813a368a008cfaf01020c045a38c7f00fe32fc81380110b62106c60a407f81020c0403f8cb91f5e020c63f40819f5e01fc55e8afb01022c04041cdf300e502065359027002216c454c81e915f901fe7d780a700fe0c0455e81e3160101fe63f81e3197d01e617f809880e30b8c80383091caa085a037c22915b101b6157801480d304dc0a24065814a098c1ea40638c52040a02ec6370bc2034a017c52f005d016e00580130029016612880f3005d015e4a58d0880a326e42ee8a52808f27cc2838bb6808727cc22f834908d100e6285843e8007064400140018b7216dc1fa85ed000226040a980131dc100062dc80130b6e0fd417485ed0b5a052c01c81310b7216dc00385b9011a029c2db85ad0002044c021800114b207a461f8c4b085e0562021c0a7011a16dc2d6811307ea2cf45ac83951c7614ac04840398b6e0fd45ab401d84863de400e80a9049100de26384c11af9000e0018dbe805f000c082402587ba0cd43bb81a8802701ec007c763008600dc1729013005e1d8c1728047001e00dc028808d0b7e010c809815f007212cc14d800b0bae18042f486070542004c02b804f1056139c22b80250642154c0328e41046608b202bc76305ca0012028c76305ca036a023c76305ca002c52e402f8fe200ba021c047001e31e201bc0370073003c02d40378ec60b94007800b09d213ac08b81ba801f010c2d680430cae33cc007829b001600e401b924f00ae04346e284790c660b140f74039801e010c172829b0cae0b2c16780390de2017402c805080bb002c2f38e431e59016614d800f00861f2432b82cb059e00e402c869f01dd016615584810d1101466ff82aa8073189c04d8f98801f1d8c17280390ec60b9414d800b0cae0144796805d1f5a07cc2d685e9130201644968935001d0166378805880bb0b940058f2d0cae0a6c164800b064216b42f4805d0b561814335824880bb189c2ba835500b324dc6e240518cae1d8c14d800b00b2015c02887c9024e0174659829305be16b430287250b560b247cc405d80b21d8c028812705361f2402b865719e601742d68dc480bb0a6c31483a100ba3eb2028ccf30016014403185ad04a9018e02b8657053604a423c805d05c20c841d081ee80bb195c14d81f3012a168c40987710c65014602b86570536002c65982930b5a181412a812908f20b7c0f785ab2562)) (q (ReplayFast.packedGroup 6 0x7e01381a5003e014c8c24019809a006200fc0270092008c8c8801f1f01008e028801100ad005e0118016800b0314002406380460d7a030c0231719016e0118d2880b3008c5954057804630b202ac0231835014e0118e4a80a3008c0c7404f89aa0012026c6510009012e01189f28093008c18e4047804627ea022c02313f9010e01189c2807f00142db8c4f0bb2314a01ec00715cd00ee0038a68806f001c54b4021804200dc03b8004806f00ec01b807d005645247c0820321ad00ee0118037004e152402f8275007600ac75b80f1007a27cc4e482fd23da192439d88d90b8628ba01ec0050b7a006a01dc037004e0014011800d0cde392c8c84037800a009c01b4039800a19bc00640218066008c01381a50e3600e416e8f81000a0034010866f232100e6002802300621c6c01381a509aa392c7c09191004300848c540318032003200ac00d00660062003c015000e00d4515400b800a16dc5bc400780fa001c5148001000a16f42d88a2d0046001438d800b05ca06940c7816513e6017418280310072404c1858c988073001400582e50d362e548ec8c40800f001481389c9004627cc18280071c7500360029027000a16f401581a522be0694015871b1eda00348b140378b7a0692015c005007e00148138e4a8017001434d800b09be11da005c0050b62002a009c5b10009002e009800b1c96002c38d8013063a0f5c01540358b6e0012019c5bd000900c62ef800f051500be0e68000805b0a5c339867703d232840c1873509e60002014c00509a21944013845101d9009e8138004804b1a640024023807e0012010c3af00f5007e1da807a803b0edc03d401b898201ea00bc63918de30046838d6506060c3c49e400f86c601ea002c005014e003a00ac50b0001003e02d801d0036005c00a800f0046359c6958814803b005c00a800f1511006e00b8015001e2a2400a801b001e1fdc40a401b803e005e0078a530bd2005c35f87e3239618f400a800f000214d400d828d00b60e8c38385b30be20b0448a82171cca0074074852703260f7c809851b05b21ff4010826109a6250402c401b8bd2005c022869f001e00944fd401781f2003c5244015801e1afc3f292850002009c6658015193a0f1c0a1805b0b66332200ac027002a000400b801b00ca016a00dc6bf0fce003c31a8bbb003624440268c9d00c232aa013c01503660054013800f00021afc3f2863500b6019401c8c91005210fc17e89f31a12338417685f3042500a6007808900ad009e00780011776009c01480891a6900a602d8023009a40e44f940278d7e1f9c00786351ace00e4488804d1a91005e0d9801580b6009c0078031002a008c05280170a462f34761811f06ba1afc3f28785115233b40448caa802b00c4013800f005200bc641802d002900be35f87e50f2e1e1400780891bce30bc01780008063009c4f286bf0fde1aa401980311bce017a019c00f014a20f45e68275187100c6007863d005201d48258d02805f141400789f31a12014c73b8ce0805b003c259806b2482325a013c05b1bce007c35f87e5001e18d402f8dcf087d007e00780508037332c2ee8ba6801f003c02d8de70036013a007c00f05390056000903701e1003e02d80150036007c14d82ab001e047c00080270d7e1fb434587e50f0a00ec2ac88f31451009e2bc80150036013c00f829b0556003c2f48e83004e047c000802f04ea00b435f87ef0d521fac2e387e50f0a1ec43f386350bbe043c48889f314520bf4422832f061200c4144829b055617a4304821b044200cc0ed8ca5072200da018c5b303ce32bc0608cac805f17a414d8181055500b69a680e8804f19f43408027112e0752013c0010e2e4b040fd91fd0059003e02787370bd21fc400785b3004e39a412f82b10e0d009e15b803302fa24b2007c027001d007e038801480370a7400a805b0036007c019802305360aac15c8d6280370a7400a86bf0fca1ec400d92850bb215a43fa835d0ba6016c0118df315b61dac02f8b8d1029006e02d80350a360054011829d005e00c401e80a30bde006c20087451be6126a00dc0010d7e1f8c8e587e50f0a0d7400d806b1be60d340218d7112d632ba01ac01500b60a740178031006900f602d8023002a17bc14e802f00620b6c13240358376005402d82e304b900c65c7806505c60a6c74180a506d620f4912809f07de249469f402f802a17bc4c040258d7e1fbc3548e0d10c23c6a00dc01b0266243200ac15d007a005401286bf0a921fb43f780490d161aa402d80eb074600c44578b9b16222e7c31e802306620cb45d0825104fa0c442618557005e3022018c015004a1524024803d006240e453d4031802a00942a4805b0d7e1fbc35487e50f2e1614018802313e609640004015802a02bc474803d0c6a00d45df8047087d00d600a80af11d200f431a8035087e40e455b4015815e1afc3f786a911d21ec401e804900b60e8c02580151e2e4ddc81c8d74809701242f090130002012c3fa88a7009a2dea025c3df009215242f0835d01ba02ec130825708220d1421b877d25de1d741cd8d91009601340334031807a01245dc86bf17620e4c3f2401580b6005435f829b0fca1ec401889f302422d4c5d88fa519c500e6018805a806b17642f0803d0af234d481c8baa804b018c01e805b004a008c01a82d10d7e) (q (ReplayFast.packedGroup 4 0x14c01a802d00921c6c03e803d00223df401c9187003a007a01ec00d004e2742010c021004e015431c803514a2274c50f80030c92177c28980f105fa382200ac0150079007e00a801e807f005401f4037802a00da005c015001500ee00a803a806300541a7402f802a0142012c02523d100b600a8388805300545b24023802a3102003c015000d008600a8a2c803700546274017802a2cc2006c01903d20c3c49d81f5101218642cf40058ace1f02001c0190026000c2f385e9000a2e2400b80151b0d00160018013003200cc2f485e70cfe003401881a50e3600bc0028389009e01540b6918700423df2001c013005a00640018a51009600cc01881a50e3600a402a81650fe2000401185070035012e00c802d002629440018033005f00c4014805500be006e03e804500ba26ea001ca510006292c02a8033002a28b400d8011005d000e00a80250c9200cc0d2871b00aa059434491d90fe2140c0b6807d008a287c0308002802b00a400a402d8032004c4e94019804e00642f989d4800f001c5544019803200cc01a803100fa0abc02980290096191402380f10ace004401683d08033006417e80f0803301f40f4830f00320aec00a8135007212a42938e3a80330c3c364874f0659003600c800c8093009c0d24021803a0082011c00715d1) (ReplayFast.packedGroup 3 0x330002009c01a8013005601f4023804501e2001402140018026012438d80270016001c02a81650bce009401a80270006009c4e980f1130a018400481510001001e00380490e36009c2f3800d00b2191400c816500b60094407840d0ded003601a8027001a27442f380270022014c2b3800d00321914024871b004e05943498025100e202403187b10d9e025c4898582800f012438d8027005e059401a85e7004a00dc00a803b000e001600c80048017009c010801d006a003c0058017006200a42b3864d00320104980805a801f009c017864500321a4c00688070036008c01f87b1001e38a200ec021004e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok34440 : (runProg 6 (evenMask 217) (s34440,get4 s34440 0) p34440).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H4_R1_H1_R1_H1_R1_H2_R1.H1 := by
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
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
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
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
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
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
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
  have Z302 := (m.upC 6 0 [7, 4] (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z310 := (m.upC 6 0 [4, 38] (by decide))
  have Z313 := (m.upC 6 0 [2, 38] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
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
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z404 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z405 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z603 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z612 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z660 := (m.upC 13 0 [12, 5, 29] (by decide))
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
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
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
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z828 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z876 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1030 := (m.upC 20 0 [21, 16, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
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
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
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
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1359 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1459 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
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
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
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
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1674 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1718 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1731 := (m.upC 33 0 [37, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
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
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1829 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1876 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1926 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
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
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1997 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2043 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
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
  have Z2299 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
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
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2455 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2486 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2490 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2499 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2566 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2579 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2626 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2630 := (m.upC 50 0 [54, 58, 34] (by decide))
  have Z2631 := (m.upC 50 0 [54, 58, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2633 := (m.upC 50 0 [58, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2640 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2644 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2648 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2698 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2704 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2709 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2722 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2723 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2729 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2731 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2738 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2745 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2772 := (m.sepC 53 (by decide))
  have Z2777 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2780 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2781 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2790 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2792 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2809 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2812 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2813 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2815 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2843 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2857 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2905 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2909 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2917 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2922 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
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
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3188 := (m.upC 61 0 [57, 53] (by decide))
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
  have Z3229 := (m.upC 62 0 [58, 54, 30] (by decide))
  have Z3230 := (m.upC 62 0 [58, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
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
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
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
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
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
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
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
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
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
  have Z3895 := (m.poolC true [11] [2, 4] 1 0 (by decide))
  have Z3903 := (m.poolC true [19] [2, 4] 1 0 (by decide))
  have Z3931 := (m.poolC true [37] [2, 4] 1 0 (by decide))
  have Z3939 := (m.poolC true [42] [2, 4] 1 0 (by decide))
  have Z3947 := (m.poolC true [47] [2, 4] 1 0 (by decide))
  have Z3976 := (m.poolC true [11, 13] [4] 0 1 (by decide))
  have Z3978 := (m.poolC true [11, 19] [2] 1 0 (by decide))
  have Z3979 := (m.poolC true [11, 19] [4] 0 0 (by decide))
  have Z3982 := (m.poolC true [11, 21] [2] 1 0 (by decide))
  have Z3983 := (m.poolC true [11, 21] [4] 0 0 (by decide))
  have Z3984 := (m.poolC true [11, 21] [4] 0 1 (by decide))
  have Z3990 := (m.poolC true [11, 26] [2] 1 0 (by decide))
  have Z3992 := (m.poolC true [11, 26] [4] 0 1 (by decide))
  have Z3994 := (m.poolC true [11, 28] [2] 1 0 (by decide))
  have Z3995 := (m.poolC true [11, 28] [4] 0 0 (by decide))
  have Z3996 := (m.poolC true [11, 28] [4] 0 1 (by decide))
  have Z3998 := (m.poolC true [11, 31] [2] 1 0 (by decide))
  have Z3999 := (m.poolC true [11, 31] [4] 0 0 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4004 := (m.poolC true [11, 35] [4] 0 1 (by decide))
  have Z4006 := (m.poolC true [11, 37] [2] 1 0 (by decide))
  have Z4008 := (m.poolC true [11, 37] [4] 0 1 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4012 := (m.poolC true [11, 41] [4] 0 1 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4016 := (m.poolC true [11, 42] [4] 0 1 (by decide))
  have Z4018 := (m.poolC true [11, 44] [2] 1 0 (by decide))
  have Z4020 := (m.poolC true [11, 44] [4] 0 1 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4023 := (m.poolC true [11, 47] [4] 0 0 (by decide))
  have Z4024 := (m.poolC true [11, 47] [4] 0 1 (by decide))
  have Z4026 := (m.poolC true [11, 49] [2] 1 0 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4031 := (m.poolC true [11, 50] [4] 0 0 (by decide))
  have Z4034 := (m.poolC true [11, 52] [2] 1 0 (by decide))
  have Z4041 := (m.poolC true [11, 59] [2] 0 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4043 := (m.poolC true [11, 59] [4] 0 0 (by decide))
  have Z4044 := (m.poolC true [11, 59] [4] 0 1 (by decide))
  have Z4051 := (m.poolC true [13, 19] [4] 0 0 (by decide))
  have Z4052 := (m.poolC true [13, 19] [4] 0 1 (by decide))
  have Z4055 := (m.poolC true [13, 21] [4] 0 0 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4067 := (m.poolC true [13, 28] [4] 0 0 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4080 := (m.poolC true [13, 37] [4] 0 1 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4083 := (m.poolC true [13, 41] [4] 0 0 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4086 := (m.poolC true [13, 42] [2] 1 0 (by decide))
  have Z4087 := (m.poolC true [13, 42] [4] 0 0 (by decide))
  have Z4091 := (m.poolC true [13, 44] [4] 0 0 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4095 := (m.poolC true [13, 47] [4] 0 0 (by decide))
  have Z4096 := (m.poolC true [13, 47] [4] 0 1 (by decide))
  have Z4099 := (m.poolC true [13, 49] [4] 0 0 (by decide))
  have Z4108 := (m.poolC true [13, 52] [4] 0 1 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4121 := (m.poolC true [19, 21] [2] 0 0 (by decide))
  have Z4122 := (m.poolC true [19, 21] [2] 1 0 (by decide))
  have Z4123 := (m.poolC true [19, 21] [4] 0 0 (by decide))
  have Z4124 := (m.poolC true [19, 21] [4] 0 1 (by decide))
  have Z4132 := (m.poolC true [19, 26] [4] 0 1 (by decide))
  have Z4135 := (m.poolC true [19, 28] [4] 0 0 (by decide))
  have Z4136 := (m.poolC true [19, 28] [4] 0 1 (by decide))
  have Z4142 := (m.poolC true [19, 35] [2] 1 0 (by decide))
  have Z4146 := (m.poolC true [19, 37] [2] 1 0 (by decide))
  have Z4152 := (m.poolC true [19, 41] [4] 0 1 (by decide))
  have Z4154 := (m.poolC true [19, 42] [2] 1 0 (by decide))
  have Z4158 := (m.poolC true [19, 44] [2] 1 0 (by decide))
  have Z4160 := (m.poolC true [19, 44] [4] 0 1 (by decide))
  have Z4162 := (m.poolC true [19, 47] [2] 1 0 (by decide))
  have Z4164 := (m.poolC true [19, 47] [4] 0 1 (by decide))
  have Z4171 := (m.poolC true [19, 50] [4] 0 0 (by decide))
  have Z4174 := (m.poolC true [19, 52] [2] 1 0 (by decide))
  have Z4176 := (m.poolC true [19, 52] [4] 0 1 (by decide))
  have Z4182 := (m.poolC true [19, 59] [2] 1 0 (by decide))
  have Z4184 := (m.poolC true [19, 59] [4] 0 1 (by decide))
  have Z4195 := (m.poolC true [21, 26] [4] 0 0 (by decide))
  have Z4197 := (m.poolC true [21, 28] [2] 0 0 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4204 := (m.poolC true [21, 31] [4] 0 1 (by decide))
  have Z4206 := (m.poolC true [21, 35] [2] 1 0 (by decide))
  have Z4207 := (m.poolC true [21, 35] [4] 0 0 (by decide))
  have Z4208 := (m.poolC true [21, 35] [4] 0 1 (by decide))
  have Z4212 := (m.poolC true [21, 37] [4] 0 1 (by decide))
  have Z4216 := (m.poolC true [21, 41] [4] 0 1 (by decide))
  have Z4220 := (m.poolC true [21, 42] [4] 0 1 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4315 := (m.poolC true [26, 28] [4] 0 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4332 := (m.poolC true [26, 41] [4] 0 1 (by decide))
  have Z4339 := (m.poolC true [26, 44] [4] 0 0 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4344 := (m.poolC true [26, 47] [4] 0 1 (by decide))
  have Z4347 := (m.poolC true [26, 49] [4] 0 0 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4379 := (m.poolC true [28, 37] [4] 0 0 (by decide))
  have Z4387 := (m.poolC true [28, 42] [4] 0 0 (by decide))
  have Z4390 := (m.poolC true [28, 44] [2] 1 0 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4400 := (m.poolC true [28, 49] [4] 0 1 (by decide))
  have Z4402 := (m.poolC true [28, 50] [2] 1 0 (by decide))
  have Z4404 := (m.poolC true [28, 50] [4] 0 1 (by decide))
  have Z4405 := (m.poolC true [28, 52] [2] 0 0 (by decide))
  have Z4407 := (m.poolC true [28, 52] [4] 0 0 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4423 := (m.poolC true [31, 35] [4] 0 0 (by decide))
  have Z4431 := (m.poolC true [31, 41] [4] 0 0 (by decide))
  have Z4435 := (m.poolC true [31, 42] [4] 0 0 (by decide))
  have Z4439 := (m.poolC true [31, 44] [4] 0 0 (by decide))
  have Z4442 := (m.poolC true [31, 47] [2] 1 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4455 := (m.poolC true [31, 52] [4] 0 0 (by decide))
  have Z4470 := (m.poolC true [35, 37] [2] 1 0 (by decide))
  have Z4471 := (m.poolC true [35, 37] [4] 0 0 (by decide))
  have Z4475 := (m.poolC true [35, 41] [4] 0 0 (by decide))
  have Z4476 := (m.poolC true [35, 41] [4] 0 1 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4488 := (m.poolC true [35, 47] [4] 0 1 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4500 := (m.poolC true [35, 52] [4] 0 1 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4508 := (m.poolC true [35, 59] [4] 0 1 (by decide))
  have Z4516 := (m.poolC true [37, 41] [4] 0 1 (by decide))
  have Z4523 := (m.poolC true [37, 44] [4] 0 0 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4528 := (m.poolC true [37, 47] [4] 0 1 (by decide))
  have Z4530 := (m.poolC true [37, 49] [2] 1 0 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4540 := (m.poolC true [37, 52] [4] 0 1 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4559 := (m.poolC true [41, 44] [4] 0 0 (by decide))
  have Z4560 := (m.poolC true [41, 44] [4] 0 1 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4568 := (m.poolC true [41, 49] [4] 0 1 (by decide))
  have Z4575 := (m.poolC true [41, 52] [4] 0 0 (by decide))
  have Z4576 := (m.poolC true [41, 52] [4] 0 1 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4597 := (m.poolC true [42, 49] [2] 0 0 (by decide))
  have Z4607 := (m.poolC true [42, 52] [4] 0 0 (by decide))
  have Z4608 := (m.poolC true [42, 52] [4] 0 1 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4628 := (m.poolC true [44, 49] [4] 0 1 (by decide))
  have Z4632 := (m.poolC true [44, 50] [4] 0 1 (by decide))
  have Z4635 := (m.poolC true [44, 52] [4] 0 0 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4652 := (m.poolC true [47, 49] [4] 0 1 (by decide))
  have Z4659 := (m.poolC true [47, 52] [4] 0 0 (by decide))
  have Z4660 := (m.poolC true [47, 52] [4] 0 1 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4680 := (m.poolC true [49, 52] [4] 0 1 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4696 := (m.poolC true [50, 52] [4] 0 1 (by decide))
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
  have Z4743 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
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
  have Z4762 := (m.poolC true [11, 19, 49] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [11, 19, 50] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [11, 19, 52] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [11, 21, 50] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [11, 21, 52] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [11, 26, 50] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [11, 26, 52] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [11, 28, 49] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [11, 28, 50] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [11, 28, 52] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [11, 31, 50] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [11, 31, 52] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [11, 35, 50] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [11, 35, 52] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [11, 37, 50] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [11, 37, 52] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [11, 42, 50] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [11, 42, 52] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [11, 44, 50] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [11, 44, 52] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [11, 47, 52] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [11, 49, 52] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [11, 50, 52] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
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
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [13, 35, 52] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [13, 42, 52] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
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
  have Z5098 := (m.poolC true [19, 26, 52] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [19, 28, 49] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [19, 28, 52] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [19, 37, 50] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [19, 37, 52] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [19, 41, 52] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [19, 44, 49] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [19, 44, 52] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [21, 42, 52] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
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
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 35, 52] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 52] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5890 := (m.poolC false [12] [57, 60] 0 1 (by decide))
  have Z5898 := (m.poolC false [17] [57, 60] 0 1 (by decide))
  have Z5902 := (m.poolC false [18] [57, 60] 0 1 (by decide))
  have Z5906 := (m.poolC false [20] [57, 60] 0 1 (by decide))
  have Z5918 := (m.poolC false [30] [57, 60] 0 1 (by decide))
  have Z5926 := (m.poolC false [34] [57, 60] 0 1 (by decide))
  have Z5930 := (m.poolC false [36] [57, 60] 0 1 (by decide))
  have Z5934 := (m.poolC false [39] [57, 60] 0 1 (by decide))
  have Z5942 := (m.poolC false [46] [57, 60] 0 1 (by decide))
  have Z5950 := (m.poolC false [54] [57, 60] 0 1 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5957 := (m.poolC false [3, 9] [57] 0 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z6004 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6072 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6088 := (m.poolC false [5, 43] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6104 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6128 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6144 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 36] [60] 0 1 (by decide))
  have Z6152 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6160 := (m.poolC false [9, 46] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6196 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6240 := (m.poolC false [12, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6245 := (m.poolC false [12, 20] [57] 0 0 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [12, 27] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6264 := (m.poolC false [12, 33] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [12, 34] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [12, 39] [60] 0 1 (by decide))
  have Z6280 := (m.poolC false [12, 43] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6364 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6372 := (m.poolC false [17, 33] [60] 0 1 (by decide))
  have Z6376 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6384 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6420 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6456 := (m.poolC false [20, 27] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6464 := (m.poolC false [20, 33] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [20, 39] [60] 0 1 (by decide))
  have Z6480 := (m.poolC false [20, 43] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6496 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6536 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6544 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6548 := (m.poolC false [27, 36] [60] 0 1 (by decide))
  have Z6549 := (m.poolC false [27, 39] [57] 0 0 (by decide))
  have Z6552 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6556 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6568 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6577 := (m.poolC false [30, 36] [57] 0 0 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6581 := (m.poolC false [30, 39] [57] 0 0 (by decide))
  have Z6584 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [30, 43] [60] 0 1 (by decide))
  have Z6589 := (m.poolC false [30, 46] [57] 0 0 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6604 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6612 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6616 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [33, 46] [60] 0 1 (by decide))
  have Z6628 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6636 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6640 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [36, 39] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6676 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6700 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 12, 46] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 30] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 20, 54] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 30, 46] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 36, 46] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 46, 54] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 20, 46] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 20, 27] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [10, 23, 30] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 27, 36] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 27] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 20, 30] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 20, 39] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 20, 43] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 20, 46] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 20, 54] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 27, 33] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 36] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [12, 33, 36] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [12, 33, 46] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 43, 54] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 30] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 30, 39] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 43] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 30, 46] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 46, 54] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 43, 54] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [20, 27, 46] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 30, 36] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [20, 30, 43] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [20, 30, 46] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 30, 54] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [20, 43, 46] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [20, 46, 54] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [23, 30, 34] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [23, 30, 39] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [23, 46, 54] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [27, 36, 46] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 46, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [30, 33, 46] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 43, 54] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [34, 36, 39] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 36, 43] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [36, 39, 46] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [36, 39, 54] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [36, 43, 46] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [36, 43, 54] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [36, 46, 54] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [39, 46, 54] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [43, 46, 54] [] 0 0 (by decide))
  intro h12 h28 h63 h64 h76 h80 h82 h84 h90 h93 h94 h99 h104 h109 h116 h117 h120 h127
  have u12 := negOk (f:=f) (i:=12) (fun eq => h12 ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u99 := negOk (f:=f) (i:=99) (fun eq => h99 ((cell (p:=z) (x:=34) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u16 := (R u80 Z758 80)
  have u26 := (R u90 Z1288 90)
  have u52 := (R u116 Z2666 116)
  have u56 := (R u120 Z2878 120)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u122 := (R u126 (R u121 (R u90 Z2998 90) 121) 126)
  have u61 := (R u63 (R u62 (R u57 Z3125 57) 62) 63)
  have good : Claims4 f s34440 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3879,Z7003,(R u1 Z3 1)⟩,⟨Z976,(R (R Z4836 u12 12) u76 76),Z976,Z976⟩,⟨(R Z1971 u104 104),Z5298,(R Z1971 u104 104),(R Z1971 u104 104)⟩,⟨(R u120 (R u116 Z2905 116) 120),Z6080,(R u120 (R u116 Z2905 116) 120),(R u120 (R u116 Z2905 116) 120)⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),(R Z4108 u117 117),(R (R Z7310 u28 28) u82 82),(R u7 (R u1 Z205 1) 7)⟩,⟨(R Z1205 u56 56),Z4927,(R Z1205 u56 56),(R Z1205 u56 56)⟩,⟨Z2180,(R Z5514 u93 93),Z2180,Z2180⟩,⟨(R u126 Z3198 126),Z6460,(R u126 Z3198 126),(R u126 Z3198 126)⟩⟩,⟨⟨Z387,Z4442,(R Z7591 u28 28),Z387⟩,⟨(R u62 Z1510 62),(R Z5034 u109 109),(R u62 Z1510 62),(R u62 Z1510 62)⟩,⟨(R Z2321 u61 61),(R Z5630 u109 109),(R Z2321 u61 61),(R Z2321 u61 61)⟩,⟨Z3456,(R Z6734 u82 82),Z3456,Z3456⟩⟩,⟨⟨(R u80 Z693 80),(R (R Z4744 u12 12) u76 76),(R Z7767 u28 28),(R u80 Z693 80)⟩,⟨Z1755,(R (R Z5166 u84 84) u109 109),Z1755,Z1755⟩,⟨(R Z2582 u52 52),Z5769,(R Z2582 u52 52),(R Z2582 u52 52)⟩,⟨Z3706,(R Z6851 u104 104),Z3706,Z3706⟩⟩⟩,⟨⟨⟨(R u65 Z24 65),(R (R Z3982 u12 12) u76 76),(R Z7100 u99 99),(R u65 Z24 65)⟩,⟨(R (R Z1075 u93 93) u117 117),(R (R (R Z4855 u12 12) u76 76) u117 117),(R (R Z1075 u93 93) u117 117),(R (R Z1075 u93 93) u117 117)⟩,⟨(R u7 Z1997 7),Z5431,(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u121 Z2955 121),(R Z6180 u82 82),(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨Z290,(R Z4164 u84 84),Z7367,Z290⟩,⟨(R u121 Z1276 121),Z4964,(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2222,(R (R Z5538 u93 93) u117 117),Z2222,Z2222⟩,⟨(R u126 (R u120 Z3305 120) 126),(R (R Z6544 u28 28) u99 99),(R u126 (R u120 Z3305 120) 126),(R u126 (R u120 Z3305 120) 126)⟩⟩,⟨⟨(R (R Z461 u12 12) u26 26),(R Z4523 u109 109),Z7634,(R (R Z461 u12 12) u26 26)⟩,⟨(R (R Z1603 u93 93) u127 127),(R Z5067 u84 84),(R (R Z1603 u93 93) u127 127),(R (R Z1603 u93 93) u127 127)⟩,⟨(R u126 Z2393 126),Z5665,(R u126 Z2393 126),(R u126 Z2393 126)⟩,⟨Z3527,Z6756,Z3527,Z3527⟩⟩,⟨⟨(R u71 Z746 71),(R (R (R Z4763 u12 12) u76 76) u84 84),(R Z7808 u104 104),(R u71 Z746 71)⟩,⟨Z1791,(R Z5225 u93 93),Z1791,Z1791⟩,⟨(R u116 Z2640 116),(R Z5821 u109 109),(R u116 Z2640 116),(R u116 Z2640 116)⟩,⟨Z3756,Z6871,Z3756,Z3756⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),(R (R Z4014 u12 12) u76 76),(R Z7166 u104 104),(R u1 Z40 1)⟩,⟨(R (R Z1123 u82 82) u94 94),(R (R (R Z4877 u12 12) u76 76) u109 109),(R (R Z1123 u82 82) u94 94),(R (R Z1123 u82 82) u94 94)⟩,⟨(R Z2056 u56 56),Z5454,(R Z2056 u56 56),(R Z2056 u56 56)⟩,⟨(R u57 Z3021 57),(R Z6256 u28 28),(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨(R u7 Z314 7),Z4216,(R (R Z7512 u28 28) u82 82),(R u7 Z314 7)⟩,⟨(R Z1365 u28 28),Z4985,(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨Z2253,(R Z5566 u93 93),Z2253,Z2253⟩,⟨Z3351,Z6600,Z3351,Z3351⟩⟩,⟨⟨(R Z541 u76 76),Z4597,(R (R Z7692 u28 28) u104 104),(R Z541 u76 76)⟩,⟨(R Z1654 u94 94),(R (R Z5103 u84 84) u93 93),(R Z1654 u94 94),(R Z1654 u94 94)⟩,⟨(R (R Z2450 u109 109) u127 127),Z5696,(R (R Z2450 u109 109) u127 127),(R (R Z2450 u109 109) u127 127)⟩,⟨Z3595,(R Z6802 u82 82),Z3595,Z3595⟩⟩,⟨⟨(R u80 (R Z810 u76 76) 80),(R (R (R Z4799 u12 12) u76 76) u93 93),(R Z7847 u104 104),(R u80 (R Z810 u76 76) 80)⟩,⟨(R (R Z1866 u99 99) u104 104),Z5245,(R (R Z1866 u99 99) u104 104),(R (R Z1866 u99 99) u104 104)⟩,⟨Z2722,(R Z5926 u99 99),Z2722,Z2722⟩,⟨Z3792,(R Z6922 u28 28),Z3792,Z3792⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R Z4052 u84 84),(R (R Z7250 u28 28) u99 99),(R u7 (R u1 Z101 1) 7)⟩,⟨(R u71 Z1158 71),(R (R Z4907 u84 84) u93 93),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨Z2141,(R Z5482 u109 109),Z2141,Z2141⟩,⟨(R (R (R Z3093 u28 28) u52 52) u64 64),(R Z6380 u82 82),(R (R (R Z3093 u28 28) u52 52) u64 64),(R (R (R Z3093 u28 28) u52 52) u64 64)⟩⟩,⟨⟨(R u71 Z331 71),(R Z4379 u93 93),(R Z7542 u82 82),(R u71 Z331 71)⟩,⟨Z1393,Z5012,Z1393,Z1393⟩,⟨Z2289,Z5602,Z2289,Z2289⟩,⟨Z3390,(R Z6688 u104 104),Z3390,Z3390⟩⟩,⟨⟨(R (R Z649 u93 93) u109 109),Z4668,(R Z7735 u28 28),(R (R Z649 u93 93) u109 109)⟩,⟨Z1723,(R Z5131 u84 84),Z1723,Z1723⟩,⟨(R u80 Z2493 80),(R Z5734 u117 117),(R u80 Z2493 80),(R u80 Z2493 80)⟩,⟨Z3644,Z6831,Z3644,Z3644⟩⟩,⟨⟨Z877,(R (R (R Z4817 u12 12) u76 76) u93 93),Z877,Z877⟩,⟨Z1925,(R Z5269 u109 109),Z1925,Z1925⟩,⟨(R u62 Z2790 62),Z6000,(R u62 Z2790 62),(R u62 Z2790 62)⟩,⟨Z3854,(R Z6975 u99 99),Z3854,Z3854⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z3883,Z7012,(R u1 Z7 1)⟩,⟨Z1030,(R (R (R Z4841 u12 12) u76 76) u109 109),Z1030,Z1030⟩,⟨Z1975,(R Z5308 u117 117),Z1975,Z1975⟩,⟨(R u120 (R u116 Z2922 116) 120),Z6100,(R u120 (R u116 Z2922 116) 120),(R u120 (R u116 Z2922 116) 120)⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),(R Z4123 u84 84),(R Z7333 u28 28),(R u71 (R u65 Z231 65) 71)⟩,⟨(R u120 Z1212 120),Z4931,(R u120 Z1212 120),(R u120 Z1212 120)⟩,⟨(R Z2187 u122 122),(R Z5519 u93 93),(R Z2187 u122 122),(R Z2187 u122 122)⟩,⟨(R u126 (R (R Z3210 u94 94) u122 122) 126),(R Z6476 u104 104),(R u126 (R (R Z3210 u94 94) u122 122) 126),(R u126 (R (R Z3210 u94 94) u122 122) 126)⟩⟩,⟨⟨(R u1 Z404 1),Z4471,(R Z7596 u28 28),(R u1 Z404 1)⟩,⟨Z1553,Z5040,Z1553,Z1553⟩,⟨(R u62 Z2356 62),(R Z5639 u117 117),(R u62 Z2356 62),(R u62 Z2356 62)⟩,⟨Z3491,Z6739,Z3491,Z3491⟩⟩,⟨⟨(R u7 Z716 7),(R (R Z4749 u12 12) u76 76),Z7773,(R u7 Z716 7)⟩,⟨Z1759,(R Z5178 u84 84),Z1759,Z1759⟩,⟨(R u116 Z2587 116),Z5781,(R u116 Z2587 116),(R u116 Z2587 116)⟩,⟨Z3712,Z6857,Z3712,Z3712⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),(R (R Z3992 u12 12) u76 76),(R Z7123 u104 104),(R u65 Z28 65)⟩,⟨Z1079,(R (R Z4861 u12 12) u76 76),Z1079,Z1079⟩,⟨(R (R Z2024 u99 99) u104 104),(R Z5435 u109 109),(R (R Z2024 u99 99) u104 104),(R (R Z2024 u99 99) u104 104)⟩,⟨(R u121 Z2959 121),(R Z6196 u28 28),(R u121 Z2959 121),(R u121 Z2959 121)⟩⟩,⟨⟨Z295,(R Z4182 u84 84),Z7374,Z295⟩,⟨(R (R (R u90 Z1337 90) u94 94) u122 122),(R Z4969 u93 93),(R (R (R u90 Z1337 90) u94 94) u122 122),(R (R (R u90 Z1337 90) u94 94) u122 122)⟩,⟨(R Z2237 u99 99),(R Z5544 u93 93),(R Z2237 u99 99),(R Z2237 u99 99)⟩,⟨Z3319,(R Z6556 u28 28),Z3319,Z3319⟩⟩,⟨⟨(R u90 Z476 90),(R Z4539 u117 117),(R (R Z7647 u28 28) u104 104),(R u90 Z476 90)⟩,⟨Z1608,(R (R Z5088 u84 84) u93 93),Z1608,Z1608⟩,⟨Z2402,(R Z5672 u109 109),Z2402,Z2402⟩,⟨Z3545,Z6761,Z3545,Z3545⟩⟩,⟨⟨(R u80 Z787 80),(R (R (R Z4770 u12 12) u76 76) u93 93),(R (R Z7823 u99 99) u104 104),(R u80 Z787 80)⟩,⟨Z1822,(R Z5230 u93 93),Z1822,Z1822⟩,⟨(R u116 Z2648 116),(R (R Z5828 u109 109) u117 117),(R u116 Z2648 116),(R u116 Z2648 116)⟩,⟨Z3760,Z6878,Z3760,Z3760⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R Z4022 u12 12) u76 76),Z7185,(R u1 Z44 1)⟩,⟨(R (R Z1128 u82 82) u94 94),(R (R Z4883 u12 12) u76 76),(R (R Z1128 u82 82) u94 94),(R (R Z1128 u82 82) u94 94)⟩,⟨(R u57 Z2093 57),(R Z5460 u117 117),(R u57 Z2093 57),(R u57 Z2093 57)⟩,⟨(R u63 (R u57 Z3031 57) 63),Z6272,(R u63 (R u57 Z3031 57) 63),(R u63 (R u57 Z3031 57) 63)⟩⟩,⟨⟨(R u71 Z318 71),(R Z4315 u93 93),(R Z7516 u82 82),(R u71 Z318 71)⟩,⟨Z1372,Z4992,Z1372,Z1372⟩,⟨(R Z2264 u12 12),(R Z5572 u93 93),(R Z2264 u12 12),(R Z2264 u12 12)⟩,⟨Z3357,Z6620,Z3357,Z3357⟩⟩,⟨⟨Z599,(R Z4623 u109 109),(R Z7700 u104 104),Z599⟩,⟨(R u1 Z1668 1),(R (R Z5108 u84 84) u93 93),(R u1 Z1668 1),(R u1 Z1668 1)⟩,⟨Z2454,Z5711,Z2454,Z2454⟩,⟨Z3613,Z6810,Z3613,Z3613⟩⟩,⟨⟨(R u1 Z823 1),(R (R Z4803 u12 12) u76 76),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1885,Z5253,Z1885,Z1885⟩,⟨Z2735,Z5950,Z2735,Z2735⟩,⟨Z3806,Z6926,Z3806,Z3806⟩⟩⟩,⟨⟨⟨Z141,Z4071,Z7261,Z141⟩,⟨(R u71 Z1167 71),(R Z4911 u84 84),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨Z2157,Z5488,Z2157,Z2157⟩,⟨(R u116 Z3106 116),Z6404,(R u116 Z3106 116),(R u116 Z3106 116)⟩⟩,⟨⟨(R u7 Z335 7),(R (R Z4392 u93 93) u109 109),(R Z7561 u82 82),(R u7 Z335 7)⟩,⟨(R (R Z1445 u76 76) u84 84),Z5016,(R (R Z1445 u76 76) u84 84),(R (R Z1445 u76 76) u84 84)⟩,⟨(R Z2293 u76 76),(R Z5609 u109 109),(R Z2293 u76 76),(R Z2293 u76 76)⟩,⟨Z3422,Z6714,Z3422,Z3422⟩⟩,⟨⟨Z657,(R Z4696 u117 117),(R (R Z7741 u28 28) u99 99),Z657⟩,⟨Z1731,(R Z5141 u84 84),Z1731,Z1731⟩,⟨(R u57 Z2512 57),Z5741,(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3651,Z6835,Z3651,Z3651⟩⟩,⟨⟨Z926,(R (R (R Z4821 u12 12) u76 76) u93 93),Z926,Z926⟩,⟨Z1931,(R Z5273 u117 117),Z1931,Z1931⟩,⟨(R u126 (R u120 Z2813 120) 126),Z6016,(R u126 (R u120 Z2813 120) 126),(R u126 (R u120 Z2813 120) 126)⟩,⟨Z3861,Z6981,Z3861,Z3861⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R (R Z3895 u12 12) u76 76),(R Z7022 u104 104),(R u1 Z16 1)⟩,⟨Z1044,(R (R (R Z4845 u12 12) u76 76) u117 117),Z1044,Z1044⟩,⟨(R u7 Z1984 7),(R Z5421 u93 93),(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R u57 Z2939 57),Z6128,(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨Z261,(R (R Z4136 u84 84) u93 93),Z7340,Z261⟩,⟨(R u120 Z1228 120),(R Z4952 u93 93),(R u120 Z1228 120),(R u120 Z1228 120)⟩,⟨Z2196,(R Z5526 u93 93),Z2196,Z2196⟩,⟨(R (R u63 (R Z3232 u61 61) 63) u64 64),(R Z6496 u28 28),(R (R u63 (R Z3232 u61 61) 63) u64 64),(R (R u63 (R Z3232 u61 61) 63) u64 64)⟩⟩,⟨⟨(R u65 Z421 65),Z4486,(R Z7607 u104 104),(R u65 Z421 65)⟩,⟨(R u63 Z1563 63),(R (R Z5059 u84 84) u93 93),(R u63 Z1563 63),(R u63 Z1563 63)⟩,⟨(R u62 Z2364 62),Z5654,(R u62 Z2364 62),(R u62 Z2364 62)⟩,⟨Z3503,(R Z6743 u104 104),Z3503,Z3503⟩⟩,⟨⟨(R u7 Z723 7),(R (R (R Z4755 u12 12) u76 76) u84 84),(R Z7787 u104 104),(R u7 Z723 7)⟩,⟨Z1763,Z5210,Z1763,Z1763⟩,⟨Z2613,(R (R Z5792 u109 109) u117 117),Z2613,Z2613⟩,⟨Z3727,Z6862,Z3727,Z3727⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R (R Z3998 u12 12) u76 76),(R Z7147 u104 104),(R u65 Z32 65)⟩,⟨Z1086,(R (R Z4866 u12 12) u76 76),Z1086,Z1086⟩,⟨Z2043,(R Z5439 u117 117),Z2043,Z2043⟩,⟨(R u121 Z2963 121),(R Z6216 u104 104),(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R u7 Z302 7),(R Z4199 u93 93),(R (R Z7491 u28 28) u82 82),(R u7 Z302 7)⟩,⟨Z1352,(R Z4974 u93 93),Z1352,Z1352⟩,⟨(R Z2241 u99 99),(R Z5549 u93 93),(R Z2241 u99 99),(R Z2241 u99 99)⟩,⟨Z3325,(R Z6576 u99 99),Z3325,Z3325⟩⟩,⟨⟨(R u90 Z486 90),(R Z4559 u109 109),Z7656,(R u90 Z486 90)⟩,⟨(R (R (R Z1632 u16 16) u28 28) u64 64),(R Z5092 u84 84),(R (R (R Z1632 u16 16) u28 28) u64 64),(R (R (R Z1632 u16 16) u28 28) u64 64)⟩,⟨(R u63 Z2411 63),(R Z5680 u109 109),(R u63 Z2411 63),(R u63 Z2411 63)⟩,⟨Z3551,(R Z6793 u82 82),Z3551,Z3551⟩⟩,⟨⟨(R u80 Z799 80),(R (R Z4774 u12 12) u76 76),(R Z7829 u99 99),(R u80 Z799 80)⟩,⟨Z1829,Z5236,Z1829,Z1829⟩,⟨(R u120 (R u116 Z2697 116) 120),Z5845,(R u120 (R u116 Z2697 116) 120),(R u120 (R u116 Z2697 116) 120)⟩,⟨Z3776,(R Z6896 u104 104),Z3776,Z3776⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R Z4030 u12 12) u76 76),(R Z7217 u28 28),(R u65 Z65 65)⟩,⟨(R u7 Z1137 7),(R (R Z4889 u12 12) u76 76),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u121 Z2112 121),Z5468,(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨(R u121 Z3047 121),Z6292,(R u121 Z3047 121),(R u121 Z3047 121)⟩⟩,⟨⟨(R u71 Z322 71),Z4332,(R (R (R Z7524 u28 28) u82 82) u99 99),(R u71 Z322 71)⟩,⟨Z1376,(R Z4998 u117 117),Z1376,Z1376⟩,⟨Z2271,(R (R Z5582 u93 93) u117 117),Z2271,Z2271⟩,⟨Z3375,(R Z6640 u99 99),Z3375,Z3375⟩⟩,⟨⟨Z609,(R Z4632 u109 109),Z7708,Z609⟩,⟨(R u65 Z1692 65),(R Z5115 u84 84),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R (R Z2477 u16 16) u64 64),(R Z5717 u109 109),(R (R Z2477 u16 16) u64 64),(R (R Z2477 u16 16) u64 64)⟩,⟨Z3617,Z6814,Z3617,Z3617⟩⟩,⟨⟨(R u1 Z830 1),(R (R Z4807 u12 12) u76 76),(R u1 Z830 1),(R u1 Z830 1)⟩,⟨Z1895,Z5259,Z1895,Z1895⟩,⟨(R Z2743 u61 61),Z5964,(R Z2743 u61 61),(R Z2743 u61 61)⟩,⟨Z3823,(R Z6950 u82 82),Z3823,Z3823⟩⟩⟩,⟨⟨⟨Z164,Z4084,Z7268,Z164⟩,⟨(R u71 Z1174 71),(R Z4916 u84 84),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨Z2162,(R Z5495 u117 117),Z2162,Z2162⟩,⟨(R Z3120 u122 122),Z6420,(R Z3120 u122 122),(R Z3120 u122 122)⟩⟩,⟨⟨(R u7 Z341 7),(R Z4404 u93 93),(R Z7568 u28 28),(R u7 Z341 7)⟩,⟨Z1461,Z5022,Z1461,Z1461⟩,⟨Z2304,(R Z5613 u117 117),Z2304,Z2304⟩,⟨Z3428,Z6720,Z3428,Z3428⟩⟩,⟨⟨(R Z678 u16 16),(R (R Z4736 u12 12) u76 76),(R (R (R Z7749 u28 28) u99 99) u104 104),(R Z678 u16 16)⟩,⟨Z1743,(R Z5146 u84 84),Z1743,Z1743⟩,⟨(R u121 Z2542 121),(R Z5757 u117 117),(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3665,(R (R Z6841 u28 28) u99 99),Z3665,Z3665⟩⟩,⟨⟨Z943,(R (R Z4827 u12 12) u76 76),Z943,Z943⟩,⟨Z1948,(R Z5285 u109 109),Z1948,Z1948⟩,⟨Z2825,Z6040,Z2825,Z2825⟩,⟨Z3866,(R Z6985 u99 99),Z3866,Z3866⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3947,(R Z7046 u99 99),(R u65 Z20 65)⟩,⟨Z1050,(R (R (R Z4851 u12 12) u76 76) u109 109),Z1050,Z1050⟩,⟨(R u7 Z1992 7),(R Z5425 u93 93),(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u57 Z2946 57),(R Z6152 u104 104),(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨Z270,(R Z4154 u84 84),(R (R Z7357 u28 28) u104 104),Z270⟩,⟨(R u57 Z1251 57),(R Z4958 u109 109),(R u57 Z1251 57),(R u57 Z1251 57)⟩,⟨Z2210,(R Z5532 u93 93),Z2210,Z2210⟩,⟨(R u126 (R u120 Z3301 120) 126),(R Z6516 u104 104),(R u126 (R u120 Z3301 120) 126),(R u126 (R u120 Z3301 120) 126)⟩⟩,⟨⟨(R u65 Z430 65),(R Z4500 u117 117),(R Z7615 u99 99),(R u65 Z430 65)⟩,⟨Z1574,(R Z5063 u84 84),Z1574,Z1574⟩,⟨(R u126 Z2386 126),Z5658,(R u126 Z2386 126),(R u126 Z2386 126)⟩,⟨Z3519,(R Z6750 u82 82),Z3519,Z3519⟩⟩,⟨⟨(R u80 (R u71 Z739 71) 80),(R (R (R Z4759 u12 12) u76 76) u84 84),(R (R Z7798 u99 99) u104 104),(R u80 (R u71 Z739 71) 80)⟩,⟨Z1787,(R Z5218 u117 117),Z1787,Z1787⟩,⟨Z2632,Z5805,Z2632,Z2632⟩,⟨Z3737,(R Z6866 u99 99),Z3737,Z3737⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),(R (R Z4006 u12 12) u76 76),(R Z7157 u99 99),(R u1 Z36 1)⟩,⟨Z1098,(R (R Z4871 u12 12) u76 76),Z1098,Z1098⟩,⟨Z2052,(R Z5446 u109 109),Z2052,Z2052⟩,⟨(R u62 (R u57 Z2971 57) 62),Z6244,(R u62 (R u57 Z2971 57) 62),(R u62 (R u57 Z2971 57) 62)⟩⟩,⟨⟨(R u7 Z308 7),Z4206,(R Z7501 u82 82),(R u7 Z308 7)⟩,⟨Z1361,Z4980,Z1361,Z1361⟩,⟨Z2245,(R (R Z5560 u93 93) u109 109),Z2245,Z2245⟩,⟨Z3333,(R Z6584 u104 104),Z3333,Z3333⟩⟩,⟨⟨(R Z515 u12 12),(R Z4575 u117 117),Z7682,(R Z515 u12 12)⟩,⟨(R u80 Z1649 80),(R Z5096 u84 84),(R u80 Z1649 80),(R u80 Z1649 80)⟩,⟨Z2423,Z5687,Z2423,Z2423⟩,⟨Z3579,(R Z6797 u82 82),Z3579,Z3579⟩⟩,⟨⟨(R u80 (R Z806 u76 76) 80),(R (R Z4778 u12 12) u76 76),Z7839,(R u80 (R Z806 u76 76) 80)⟩,⟨(R Z1844 u52 52),Z5240,(R Z1844 u52 52),(R Z1844 u52 52)⟩,⟨(R u120 (R u116 Z2704 116) 120),(R Z5898 u82 82),(R u120 (R u116 Z2704 116) 120),(R u120 (R u116 Z2704 116) 120)⟩,⟨Z3783,(R Z6918 u82 82),Z3783,Z3783⟩⟩⟩,⟨⟨⟨Z88,(R (R Z4042 u12 12) u76 76),Z7232,Z88⟩,⟨(R u7 Z1145 7),(R (R Z4896 u12 12) u76 76),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R u121 Z2125 121),Z5475,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u121 Z3060 121),(R (R Z6364 u28 28) u82 82),(R u121 Z3060 121),(R u121 Z3060 121)⟩⟩,⟨⟨(R u71 Z327 71),Z4344,(R Z7535 u82 82),(R u71 Z327 71)⟩,⟨Z1389,Z5006,Z1389,Z1389⟩,⟨Z2279,(R Z5594 u117 117),Z2279,Z2279⟩,⟨Z3384,Z6664,Z3384,Z3384⟩⟩,⟨⟨Z620,Z4652,Z7727,Z620⟩,⟨(R u65 Z1704 65),(R Z5125 u84 84),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2481,(R (R Z5728 u109 109) u117 117),Z2481,Z2481⟩,⟨Z3632,Z6821,Z3632,Z3632⟩⟩,⟨⟨(R u65 Z854 65),(R (R (R Z4813 u12 12) u76 76) u93 93),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R (R Z1921 u109 109) u117 117),Z5263,(R (R Z1921 u109 109) u117 117),(R (R Z1921 u109 109) u117 117)⟩,⟨(R u62 Z2777 62),Z5984,(R u62 Z2777 62),(R u62 Z2777 62)⟩,⟨Z3833,(R Z6961 u28 28),Z3833,Z3833⟩⟩⟩,⟨⟨⟨(R Z190 u84 84),(R Z4092 u109 109),(R Z7284 u104 104),(R Z190 u84 84)⟩,⟨Z1193,(R Z4923 u93 93),Z1193,Z1193⟩,⟨Z2171,(R Z5510 u93 93),Z2171,Z2171⟩,⟨(R u62 Z3193 62),Z6440,(R u62 Z3193 62),(R u62 Z3193 62)⟩⟩,⟨⟨(R u71 Z363 71),Z4423,Z7584,(R u71 Z363 71)⟩,⟨(R Z1472 u61 61),(R Z5029 u109 109),(R Z1472 u61 61),(R Z1472 u61 61)⟩,⟨(R Z2316 u61 61),(R Z5625 u109 109),(R Z2316 u61 61),(R Z2316 u61 61)⟩,⟨Z3445,Z6725,Z3445,Z3445⟩⟩,⟨⟨Z683,(R (R Z4740 u12 12) u76 76),(R Z7756 u28 28),Z683⟩,⟨Z1750,(R Z5151 u84 84),Z1750,Z1750⟩,⟨Z2560,(R Z5763 u109 109),Z2560,Z2560⟩,⟨Z3689,(R Z6845 u28 28),Z3689,Z3689⟩⟩,⟨⟨(R Z967 u84 84),(R (R Z4831 u12 12) u76 76),(R Z967 u84 84),(R Z967 u84 84)⟩,⟨Z1957,(R Z5290 u109 109),Z1957,Z1957⟩,⟨(R u63 Z2843 63),Z6060,(R u63 Z2843 63),(R u63 Z2843 63)⟩,⟨Z3875,(R Z6993 u28 28),Z3875,Z3875⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3880,Z7005,(R u1 Z4 1)⟩,⟨Z982,(R (R Z4838 u12 12) u76 76),Z982,Z982⟩,⟨(R Z1972 u104 104),(R Z5299 u117 117),(R Z1972 u104 104),(R Z1972 u104 104)⟩,⟨(R u120 (R u116 Z2909 116) 120),(R Z6084 u104 104),(R u120 (R u116 Z2909 116) 120),(R u120 (R u116 Z2909 116) 120)⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),Z4116,Z7320,(R u7 (R u1 Z206 1) 7)⟩,⟨(R Z1206 u56 56),Z4928,(R Z1206 u56 56),(R Z1206 u56 56)⟩,⟨(R Z2183 u122 122),(R Z5515 u93 93),(R Z2183 u122 122),(R Z2183 u122 122)⟩,⟨(R u126 Z3201 126),Z6464,(R u126 Z3201 126),(R u126 Z3201 126)⟩⟩,⟨⟨(R u1 Z389 1),Z4443,(R (R Z7592 u28 28) u104 104),(R u1 Z389 1)⟩,⟨(R u62 Z1515 62),Z5036,(R u62 Z1515 62),(R u62 Z1515 62)⟩,⟨Z2348,Z5632,Z2348,Z2348⟩,⟨Z3458,Z6735,Z3458,Z3458⟩⟩,⟨⟨Z696,(R (R Z4745 u12 12) u76 76),(R Z7769 u99 99),Z696⟩,⟨Z1756,(R (R (R Z5168 u84 84) u109 109) u117 117),Z1756,Z1756⟩,⟨(R Z2584 u52 52),(R Z5770 u117 117),(R Z2584 u52 52),(R Z2584 u52 52)⟩,⟨Z3707,Z6852,Z3707,Z3707⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),(R (R Z3983 u12 12) u76 76),(R Z7102 u104 104),(R u65 Z25 65)⟩,⟨Z1076,(R (R Z4857 u12 12) u76 76),Z1076,Z1076⟩,⟨(R u71 Z2018 71),Z5432,(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R u121 Z2956 121),Z6184,(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨Z292,(R Z4171 u84 84),(R Z7370 u99 99),Z292⟩,⟨(R u121 Z1277 121),(R Z4966 u93 93),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2225,(R Z5540 u93 93),Z2225,Z2225⟩,⟨(R u126 Z3306 126),(R Z6548 u28 28),(R u126 Z3306 126),(R u126 Z3306 126)⟩⟩,⟨⟨(R Z462 u12 12),(R Z4524 u109 109),Z7635,(R Z462 u12 12)⟩,⟨(R Z1604 u127 127),(R Z5068 u84 84),(R Z1604 u127 127),(R Z1604 u127 127)⟩,⟨(R u126 Z2394 126),Z5666,(R u126 Z2394 126),(R u126 Z2394 126)⟩,⟨Z3528,(R Z6757 u99 99),Z3528,Z3528⟩⟩,⟨⟨(R u71 Z748 71),(R (R (R (R Z4764 u12 12) u76 76) u84 84) u117 117),(R Z7809 u104 104),(R u71 Z748 71)⟩,⟨Z1818,(R Z5226 u93 93),Z1818,Z1818⟩,⟨(R u116 Z2643 116),(R Z5823 u109 109),(R u116 Z2643 116),(R u116 Z2643 116)⟩,⟨Z3757,(R Z6874 u104 104),Z3757,Z3757⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R Z4016 u12 12) u76 76),Z7176,(R u1 Z41 1)⟩,⟨(R (R Z1124 u82 82) u94 94),(R (R (R Z4878 u12 12) u76 76) u109 109),(R (R Z1124 u82 82) u94 94),(R (R Z1124 u82 82) u94 94)⟩,⟨Z2083,(R Z5456 u109 109),Z2083,Z2083⟩,⟨(R u57 Z3022 57),Z6260,(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨(R u7 Z315 7),Z4220,(R Z7513 u82 82),(R u7 Z315 7)⟩,⟨(R Z1366 u28 28),Z4986,(R Z1366 u28 28),(R Z1366 u28 28)⟩,⟨Z2254,(R Z5567 u93 93),Z2254,Z2254⟩,⟨Z3352,(R Z6604 u99 99),Z3352,Z3352⟩⟩,⟨⟨(R Z543 u76 76),(R Z4607 u117 117),(R Z7693 u28 28),(R Z543 u76 76)⟩,⟨Z1659,(R (R Z5104 u84 84) u93 93),Z1659,Z1659⟩,⟨(R (R Z2451 u109 109) u127 127),(R Z5698 u117 117),(R (R Z2451 u109 109) u127 127),(R (R Z2451 u109 109) u127 127)⟩,⟨Z3596,(R Z6805 u82 82),Z3596,Z3596⟩⟩,⟨⟨Z811,(R (R Z4800 u12 12) u76 76),Z7850,Z811⟩,⟨Z1871,Z5247,Z1871,Z1871⟩,⟨Z2723,Z5930,Z2723,Z2723⟩,⟨Z3801,Z6923,Z3801,Z3801⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z4055,(R Z7251 u28 28),(R u71 (R u65 Z115 65) 71)⟩,⟨(R u71 Z1161 71),(R Z4908 u84 84),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨Z2145,(R Z5483 u109 109),Z2145,Z2145⟩,⟨(R (R Z3094 u28 28) u64 64),(R (R Z6384 u82 82) u104 104),(R (R Z3094 u28 28) u64 64),(R (R Z3094 u28 28) u64 64)⟩⟩,⟨⟨(R u71 Z332 71),(R Z4387 u93 93),(R (R (R Z7547 u82 82) u99 99) u104 104),(R u71 Z332 71)⟩,⟨(R u90 Z1421 90),(R Z5013 u109 109),(R u90 Z1421 90),(R u90 Z1421 90)⟩,⟨(R Z2290 u76 76),(R Z5604 u117 117),(R Z2290 u76 76),(R Z2290 u76 76)⟩,⟨Z3412,Z6700,Z3412,Z3412⟩⟩,⟨⟨(R (R Z650 u93 93) u109 109),(R Z4679 u117 117),(R (R Z7736 u28 28) u104 104),(R (R Z650 u93 93) u109 109)⟩,⟨Z1724,(R Z5132 u84 84),Z1724,Z1724⟩,⟨(R u80 Z2499 80),Z5736,(R u80 Z2499 80),(R u80 Z2499 80)⟩,⟨Z3645,(R Z6832 u99 99),Z3645,Z3645⟩⟩,⟨⟨(R Z885 u26 26),(R (R (R (R Z4818 u12 12) u76 76) u93 93) u109 109),(R Z885 u26 26),(R Z885 u26 26)⟩,⟨Z1926,Z5270,Z1926,Z1926⟩,⟨(R u62 Z2792 62),(R Z6004 u99 99),(R u62 Z2792 62),(R u62 Z2792 62)⟩,⟨Z3858,Z6976,Z3858,Z3858⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3884,(R Z7016 u99 99),(R u1 Z12 1)⟩,⟨Z1032,(R (R Z4842 u12 12) u76 76),Z1032,Z1032⟩,⟨(R Z1976 u104 104),(R Z5418 u93 93),(R Z1976 u104 104),(R Z1976 u104 104)⟩,⟨(R u120 (R Z2928 u104 104) 120),Z6104,(R u120 (R Z2928 u104 104) 120),(R u120 (R Z2928 u104 104) 120)⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),(R Z4124 u84 84),Z7334,(R u71 (R u65 Z232 65) 71)⟩,⟨(R u120 Z1217 120),Z4932,(R u120 Z1217 120),(R u120 Z1217 120)⟩,⟨(R Z2188 u122 122),(R Z5522 u93 93),(R Z2188 u122 122),(R Z2188 u122 122)⟩,⟨(R u63 Z3229 63),Z6480,(R u63 Z3229 63),(R u63 Z3229 63)⟩⟩,⟨⟨(R u1 Z405 1),Z4475,Z7601,(R u1 Z405 1)⟩,⟨Z1554,Z5045,Z1554,Z1554⟩,⟨(R u62 Z2358 62),Z5645,(R u62 Z2358 62),(R u62 Z2358 62)⟩,⟨Z3498,Z6740,Z3498,Z3498⟩⟩,⟨⟨(R u7 Z719 7),(R (R (R Z4751 u12 12) u76 76) u84 84),(R (R Z7777 u99 99) u104 104),(R u7 Z719 7)⟩,⟨Z1760,(R (R Z5188 u84 84) u117 117),Z1760,Z1760⟩,⟨(R u116 Z2589 116),(R Z5784 u117 117),(R u116 Z2589 116),(R u116 Z2589 116)⟩,⟨Z3713,(R Z6858 u104 104),Z3713,Z3713⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),(R (R (R Z3994 u12 12) u76 76) u93 93),(R (R Z7130 u28 28) u99 99),(R u65 Z29 65)⟩,⟨Z1080,(R (R Z4862 u12 12) u76 76),Z1080,Z1080⟩,⟨Z2032,Z5436,Z2032,Z2032⟩,⟨(R u121 Z2960 121),Z6200,(R u121 Z2960 121),(R u121 Z2960 121)⟩⟩,⟨⟨Z296,(R Z4184 u84 84),(R (R Z7378 u99 99) u104 104),Z296⟩,⟨(R (R (R u90 (R Z1339 u82 82) 90) u94 94) u122 122),(R (R Z4971 u93 93) u109 109),(R (R (R u90 (R Z1339 u82 82) 90) u94 94) u122 122),(R (R (R u90 (R Z1339 u82 82) 90) u94 94) u122 122)⟩,⟨Z2238,(R Z5545 u93 93),Z2238,Z2238⟩,⟨Z3321,(R Z6560 u28 28),Z3321,Z3321⟩⟩,⟨⟨(R u90 Z483 90),(R Z4540 u117 117),(R Z7648 u28 28),(R u90 Z483 90)⟩,⟨(R (R Z1628 u28 28) u64 64),(R Z5089 u84 84),(R (R Z1628 u28 28) u64 64),(R (R Z1628 u28 28) u64 64)⟩,⟨(R u63 Z2404 63),Z5673,(R u63 Z2404 63),(R u63 Z2404 63)⟩,⟨Z3546,Z6767,Z3546,Z3546⟩⟩,⟨⟨(R u80 Z788 80),(R (R Z4771 u12 12) u76 76),(R (R Z7824 u99 99) u104 104),(R u80 Z788 80)⟩,⟨Z1823,(R (R Z5231 u93 93) u117 117),Z1823,Z1823⟩,⟨(R Z2665 u99 99),(R Z5830 u109 109),(R Z2665 u99 99),(R Z2665 u99 99)⟩,⟨Z3762,Z6880,Z3762,Z3762⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R Z4023 u12 12) u76 76),(R Z7203 u82 82),(R u1 Z45 1)⟩,⟨Z1129,(R (R Z4884 u12 12) u76 76),Z1129,Z1129⟩,⟨(R u57 Z2095 57),Z5462,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u57 Z3032 57),(R Z6276 u104 104),(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨(R u71 Z319 71),(R Z4316 u93 93),(R Z7518 u82 82),(R u71 Z319 71)⟩,⟨Z1373,(R Z4994 u109 109),Z1373,Z1373⟩,⟨(R Z2267 u12 12),(R (R Z5573 u93 93) u117 117),(R Z2267 u12 12),(R Z2267 u12 12)⟩,⟨Z3359,Z6628,Z3359,Z3359⟩⟩,⟨⟨Z602,(R Z4624 u109 109),Z7701,Z602⟩,⟨(R u1 Z1672 1),(R (R Z5109 u84 84) u93 93),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2455,Z5712,Z2455,Z2455⟩,⟨Z3614,(R Z6811 u99 99),Z3614,Z3614⟩⟩,⟨⟨(R u1 Z825 1),(R (R Z4804 u12 12) u76 76),(R u1 Z825 1),(R u1 Z825 1)⟩,⟨Z1888,(R Z5254 u117 117),Z1888,Z1888⟩,⟨Z2738,Z5956,Z2738,Z2738⟩,⟨Z3808,Z6928,Z3808,Z3808⟩⟩⟩,⟨⟨⟨Z160,Z4080,Z7262,Z160⟩,⟨(R u71 Z1169 71),(R (R Z4913 u84 84) u109 109),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨Z2159,Z5489,Z2159,Z2159⟩,⟨(R u116 Z3114 116),Z6408,(R u116 Z3114 116),(R u116 Z3114 116)⟩⟩,⟨⟨(R u7 Z337 7),(R Z4399 u93 93),(R Z7563 u82 82),(R u7 Z337 7)⟩,⟨Z1450,(R Z5017 u117 117),Z1450,Z1450⟩,⟨(R Z2294 u76 76),Z5610,(R Z2294 u76 76),(R Z2294 u76 76)⟩,⟨Z3424,Z6715,Z3424,Z3424⟩⟩,⟨⟨Z660,(R Z4716 u117 117),(R Z7742 u28 28),Z660⟩,⟨Z1734,(R Z5142 u84 84),Z1734,Z1734⟩,⟨(R u57 Z2518 57),(R Z5748 u117 117),(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3656,Z6838,Z3656,Z3656⟩⟩,⟨⟨Z938,(R (R (R (R Z4822 u12 12) u76 76) u93 93) u117 117),Z938,Z938⟩,⟨Z1936,Z5275,Z1936,Z1936⟩,⟨(R u126 Z2815 126),Z6020,(R u126 Z2815 126),(R u126 Z2815 126)⟩,⟨Z3862,(R Z6982 u28 28),Z3862,Z3862⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R Z3903 u84 84),Z7026,(R u1 Z17 1)⟩,⟨Z1046,(R (R Z4847 u12 12) u76 76),Z1046,Z1046⟩,⟨(R u7 Z1986 7),(R Z5422 u93 93),(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R u57 Z2940 57),Z6136,(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨Z267,(R Z4142 u84 84),Z7342,Z267⟩,⟨(R Z1229 u84 84),Z4953,(R Z1229 u84 84),(R Z1229 u84 84)⟩,⟨Z2198,(R Z5527 u93 93),Z2198,Z2198⟩,⟨(R (R u63 (R Z3233 u61 61) 63) u64 64),Z6500,(R (R u63 (R Z3233 u61 61) 63) u64 64),(R (R u63 (R Z3233 u61 61) 63) u64 64)⟩⟩,⟨⟨(R u65 Z422 65),Z4488,Z7608,(R u65 Z422 65)⟩,⟨Z1564,(R Z5060 u84 84),Z1564,Z1564⟩,⟨(R u62 Z2365 62),(R Z5655 u109 109),(R u62 Z2365 62),(R u62 Z2365 62)⟩,⟨Z3505,Z6744,Z3505,Z3505⟩⟩,⟨⟨(R u7 Z725 7),(R (R (R Z4756 u12 12) u76 76) u84 84),(R Z7788 u104 104),(R u7 Z725 7)⟩,⟨Z1764,Z5211,Z1764,Z1764⟩,⟨Z2626,(R Z5794 u109 109),Z2626,Z2626⟩,⟨Z3729,(R Z6863 u99 99),Z3729,Z3729⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),(R (R Z3999 u12 12) u76 76),(R Z7152 u99 99),(R u65 Z33 65)⟩,⟨Z1087,(R (R (R Z4868 u12 12) u76 76) u109 109),Z1087,Z1087⟩,⟨Z2045,Z5441,Z2045,Z2045⟩,⟨(R (R u121 Z2964 121) u122 122),Z6224,(R (R u121 Z2964 121) u122 122),(R (R u121 Z2964 121) u122 122)⟩⟩,⟨⟨(R u7 Z304 7),(R Z4200 u93 93),(R Z7492 u82 82),(R u7 Z304 7)⟩,⟨Z1355,(R (R Z4975 u93 93) u117 117),Z1355,Z1355⟩,⟨Z2242,(R (R Z5551 u93 93) u109 109),Z2242,Z2242⟩,⟨Z3326,Z6577,Z3326,Z3326⟩⟩,⟨⟨(R Z488 u76 76),(R Z4560 u109 109),Z7657,(R Z488 u76 76)⟩,⟨Z1637,(R Z5093 u84 84),Z1637,Z1637⟩,⟨(R u63 Z2413 63),(R Z5681 u109 109),(R u63 Z2413 63),(R u63 Z2413 63)⟩,⟨Z3572,(R Z6794 u82 82),Z3572,Z3572⟩⟩,⟨⟨(R u80 Z800 80),(R (R Z4775 u12 12) u76 76),(R Z7834 u104 104),(R u80 Z800 80)⟩,⟨Z1831,Z5237,Z1831,Z1831⟩,⟨(R u120 (R u116 Z2698 116) 120),(R Z5848 u117 117),(R u120 (R u116 Z2698 116) 120),(R u120 (R u116 Z2698 116) 120)⟩,⟨Z3778,Z6901,Z3778,Z3778⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R Z4031 u12 12) u76 76),(R Z7222 u104 104),(R u65 Z66 65)⟩,⟨(R u7 Z1139 7),(R (R (R Z4890 u12 12) u76 76) u117 117),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u121 Z2117 121),(R Z5469 u117 117),(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R u121 Z3048 121),(R Z6352 u82 82),(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨(R u71 Z324 71),(R Z4339 u109 109),(R (R (R Z7526 u28 28) u82 82) u104 104),(R u71 Z324 71)⟩,⟨Z1377,Z5002,Z1377,Z1377⟩,⟨Z2273,Z5588,Z2273,Z2273⟩,⟨Z3378,(R Z6644 u99 99),Z3378,Z3378⟩⟩,⟨⟨Z612,(R (R Z4635 u109 109) u117 117),(R (R Z7713 u99 99) u104 104),Z612⟩,⟨(R u65 Z1694 65),(R Z5116 u84 84),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R (R Z2478 u16 16) u64 64),(R Z5725 u109 109),(R (R Z2478 u16 16) u64 64),(R (R Z2478 u16 16) u64 64)⟩,⟨Z3618,Z6815,Z3618,Z3618⟩⟩,⟨⟨(R u65 Z849 65),(R (R Z4808 u12 12) u76 76),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1897,(R Z5260 u109 109),Z1897,Z1897⟩,⟨(R Z2744 u61 61),Z5968,(R Z2744 u61 61),(R Z2744 u61 61)⟩,⟨Z3824,(R Z6953 u82 82),Z3824,Z3824⟩⟩⟩,⟨⟨⟨(R Z166 u12 12),Z4086,(R (R Z7273 u99 99) u104 104),(R Z166 u12 12)⟩,⟨(R u71 Z1175 71),(R (R Z4917 u84 84) u117 117),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨Z2164,Z5497,Z2164,Z2164⟩,⟨(R u62 Z3188 62),(R Z6424 u99 99),(R u62 Z3188 62),(R u62 Z3188 62)⟩⟩,⟨⟨(R u7 Z344 7),(R (R Z4405 u93 93) u117 117),Z7572,(R u7 Z344 7)⟩,⟨(R Z1469 u61 61),Z5023,(R Z1469 u61 61),(R Z1469 u61 61)⟩,⟨Z2308,Z5615,Z2308,Z2308⟩,⟨Z3430,(R Z6721 u28 28),Z3430,Z3430⟩⟩,⟨⟨(R u80 Z679 80),(R (R (R Z4737 u12 12) u76 76) u93 93),(R (R Z7750 u28 28) u99 99),(R u80 Z679 80)⟩,⟨Z1744,(R Z5148 u84 84),Z1744,Z1744⟩,⟨(R u121 Z2547 121),Z5759,(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3668,(R Z6842 u28 28),Z3668,Z3668⟩⟩,⟨⟨Z958,(R (R Z4828 u12 12) u76 76),Z958,Z958⟩,⟨Z1949,(R Z5286 u109 109),Z1949,Z1949⟩,⟨(R u63 Z2836 63),(R Z6048 u82 82),(R u63 Z2836 63),(R u63 Z2836 63)⟩,⟨Z3868,(R Z6987 u104 104),Z3868,Z3868⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z3976 u12 12) u76 76),(R Z7048 u104 104),(R u65 Z21 65)⟩,⟨(R Z1072 u117 117),(R (R Z4852 u12 12) u76 76),(R Z1072 u117 117),(R Z1072 u117 117)⟩,⟨(R u7 Z1993 7),(R Z5426 u93 93),(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u57 Z2947 57),Z6160,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨Z287,(R (R Z4158 u84 84) u109 109),(R Z7359 u28 28),Z287⟩,⟨(R u121 (R u90 Z1265 90) 121),Z4959,(R u121 (R u90 Z1265 90) 121),(R u121 (R u90 Z1265 90) 121)⟩,⟨Z2216,(R (R Z5534 u93 93) u109 109),Z2216,Z2216⟩,⟨(R u126 Z3302 126),Z6524,(R u126 Z3302 126),(R u126 Z3302 126)⟩⟩,⟨⟨(R u65 Z431 65),Z4506,(R Z7623 u104 104),(R u65 Z431 65)⟩,⟨(R Z1600 u93 93),(R Z5064 u84 84),(R Z1600 u93 93),(R Z1600 u93 93)⟩,⟨(R u126 Z2388 126),(R Z5659 u117 117),(R u126 Z2388 126),(R u126 Z2388 126)⟩,⟨Z3521,Z6751,Z3521,Z3521⟩⟩,⟨⟨(R u80 (R u71 Z740 71) 80),(R (R (R (R Z4760 u12 12) u76 76) u84 84) u109 109),(R Z7799 u99 99),(R u80 (R u71 Z740 71) 80)⟩,⟨Z1788,(R Z5222 u93 93),Z1788,Z1788⟩,⟨Z2633,(R Z5817 u109 109),Z2633,Z2633⟩,⟨Z3738,(R Z6868 u99 99),Z3738,Z3738⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R (R Z4008 u12 12) u76 76),(R Z7158 u104 104),(R u1 Z37 1)⟩,⟨Z1100,(R (R (R Z4872 u12 12) u76 76) u117 117),Z1100,Z1100⟩,⟨(R Z2053 u56 56),Z5447,(R Z2053 u56 56),(R Z2053 u56 56)⟩,⟨Z3018,Z6245,Z3018,Z3018⟩⟩,⟨⟨(R u7 Z309 7),Z4207,(R Z7503 u82 82),(R u7 Z309 7)⟩,⟨(R Z1362 u28 28),Z4981,(R Z1362 u28 28),(R Z1362 u28 28)⟩,⟨Z2247,(R (R Z5561 u93 93) u109 109),Z2247,Z2247⟩,⟨Z3337,Z6588,Z3337,Z3337⟩⟩,⟨⟨Z519,(R Z4576 u117 117),Z7686,Z519⟩,⟨Z1650,(R (R Z5098 u84 84) u117 117),Z1650,Z1650⟩,⟨Z2434,Z5688,Z2434,Z2434⟩,⟨Z3589,(R Z6798 u82 82),Z3589,Z3589⟩⟩,⟨⟨(R u80 (R Z807 u76 76) 80),(R (R Z4779 u12 12) u76 76),Z7841,(R u80 (R Z807 u76 76) 80)⟩,⟨(R u116 Z1858 116),Z5241,(R u116 Z1858 116),(R u116 Z1858 116)⟩,⟨(R u116 Z2706 116),Z5902,(R u116 Z2706 116),(R u116 Z2706 116)⟩,⟨Z3786,Z6919,Z3786,Z3786⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R (R Z4043 u12 12) u76 76),Z7239,(R u7 (R u1 Z89 1) 7)⟩,⟨(R u7 Z1146 7),(R (R (R Z4899 u12 12) u76 76) u117 117),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R Z2131 u109 109),Z5476,(R Z2131 u109 109),(R Z2131 u109 109)⟩,⟨(R Z3069 u127 127),(R Z6368 u82 82),(R Z3069 u127 127),(R Z3069 u127 127)⟩⟩,⟨⟨(R u71 Z328 71),Z4347,(R Z7536 u82 82),(R u71 Z328 71)⟩,⟨Z1390,Z5007,Z1390,Z1390⟩,⟨Z2280,Z5596,Z2280,Z2280⟩,⟨Z3385,Z6672,Z3385,Z3385⟩⟩,⟨⟨Z623,(R Z4659 u117 117),Z7729,Z623⟩,⟨(R Z1706 u99 99),(R Z5127 u84 84),(R Z1706 u99 99),(R Z1706 u99 99)⟩,⟨Z2486,(R Z5730 u109 109),Z2486,Z2486⟩,⟨Z3633,(R Z6824 u104 104),Z3633,Z3633⟩⟩,⟨⟨(R u65 Z856 65),(R (R (R Z4814 u12 12) u76 76) u93 93),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R (R Z1922 u109 109) u117 117),(R Z5264 u117 117),(R (R Z1922 u109 109) u117 117),(R (R Z1922 u109 109) u117 117)⟩,⟨(R u62 Z2780 62),Z5988,(R u62 Z2780 62),(R u62 Z2780 62)⟩,⟨Z3835,Z6965,Z3835,Z3835⟩⟩⟩,⟨⟨⟨(R (R Z192 u76 76) u84 84),Z4095,Z7289,(R (R Z192 u76 76) u84 84)⟩,⟨Z1194,Z4924,Z1194,Z1194⟩,⟨Z2173,(R Z5511 u93 93),Z2173,Z2173⟩,⟨(R (R u62 (R Z3194 u61 61) 62) u64 64),Z6448,(R (R u62 (R Z3194 u61 61) 62) u64 64),(R (R u62 (R Z3194 u61 61) 62) u64 64)⟩⟩,⟨⟨(R u80 (R u71 Z365 71) 80),Z4431,(R Z7588 u28 28),(R u80 (R u71 Z365 71) 80)⟩,⟨(R Z1473 u61 61),(R Z5030 u109 109),(R Z1473 u61 61),(R Z1473 u61 61)⟩,⟨(R Z2318 u61 61),(R Z5626 u109 109),(R Z2318 u61 61),(R Z2318 u61 61)⟩,⟨Z3451,(R Z6726 u104 104),Z3451,Z3451⟩⟩,⟨⟨Z687,(R (R Z4741 u12 12) u76 76),(R (R Z7759 u28 28) u104 104),Z687⟩,⟨Z1751,(R (R Z5153 u84 84) u117 117),Z1751,Z1751⟩,⟨Z2566,(R (R Z5764 u109 109) u117 117),Z2566,Z2566⟩,⟨Z3690,(R Z6847 u28 28),Z3690,Z3690⟩⟩,⟨⟨(R Z968 u84 84),(R (R Z4832 u12 12) u76 76),(R Z968 u84 84),(R Z968 u84 84)⟩,⟨Z1960,Z5292,Z1960,Z1960⟩,⟨(R Z2848 u56 56),Z6068,(R Z2848 u56 56),(R Z2848 u56 56)⟩,⟨Z3876,(R Z6995 u28 28),Z3876,Z3876⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3881,(R Z7009 u99 99),(R u1 Z5 1)⟩,⟨Z1023,(R (R Z4839 u12 12) u76 76),Z1023,Z1023⟩,⟨(R Z1973 u104 104),Z5301,(R Z1973 u104 104),(R Z1973 u104 104)⟩,⟨(R u120 (R u116 Z2911 116) 120),Z6088,(R u120 (R u116 Z2911 116) 120),(R u120 (R u116 Z2911 116) 120)⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),(R Z4121 u84 84),(R Z7322 u28 28),(R u7 (R u1 Z207 1) 7)⟩,⟨(R Z1207 u56 56),(R Z4929 u109 109),(R Z1207 u56 56),(R Z1207 u56 56)⟩,⟨(R Z2185 u122 122),(R Z5516 u93 93),(R Z2185 u122 122),(R Z2185 u122 122)⟩,⟨(R u126 Z3202 126),(R Z6468 u99 99),(R u126 Z3202 126),(R u126 Z3202 126)⟩⟩,⟨⟨(R u1 Z392 1),(R Z4455 u117 117),(R Z7593 u28 28),(R u1 Z392 1)⟩,⟨(R u62 Z1516 62),Z5037,(R u62 Z1516 62),(R u62 Z1516 62)⟩,⟨(R u62 Z2351 62),Z5636,(R u62 Z2351 62),(R u62 Z2351 62)⟩,⟨Z3488,Z6737,Z3488,Z3488⟩⟩,⟨⟨(R Z703 u94 94),(R (R Z4746 u12 12) u76 76),(R Z7771 u104 104),(R Z703 u94 94)⟩,⟨Z1757,(R (R Z5170 u84 84) u109 109),Z1757,Z1757⟩,⟨Z2585,Z5772,Z2585,Z2585⟩,⟨Z3708,Z6853,Z3708,Z3708⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),(R (R Z3984 u12 12) u76 76),(R Z7108 u28 28),(R u65 Z26 65)⟩,⟨Z1077,(R (R Z4859 u12 12) u76 76),Z1077,Z1077⟩,⟨(R u71 Z2019 71),Z5433,(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u121 Z2957 121),Z6188,(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨Z293,(R (R Z4174 u84 84) u117 117),Z7371,Z293⟩,⟨(R u90 Z1317 90),(R Z4967 u93 93),(R u90 Z1317 90),(R u90 Z1317 90)⟩,⟨Z2234,(R Z5542 u93 93),Z2234,Z2234⟩,⟨Z3317,(R (R Z6549 u28 28) u104 104),Z3317,Z3317⟩⟩,⟨⟨(R (R Z464 u12 12) u26 26),Z4528,Z7639,(R (R Z464 u12 12) u26 26)⟩,⟨(R (R Z1605 u93 93) u127 127),(R (R Z5069 u84 84) u117 117),(R (R Z1605 u93 93) u127 127),(R (R Z1605 u93 93) u127 127)⟩,⟨(R Z2396 u109 109),Z5667,(R Z2396 u109 109),(R Z2396 u109 109)⟩,⟨Z3531,(R Z6759 u104 104),Z3531,Z3531⟩⟩,⟨⟨(R u71 Z749 71),(R (R (R Z4766 u12 12) u76 76) u84 84),(R (R Z7818 u99 99) u104 104),(R u71 Z749 71)⟩,⟨Z1819,(R (R Z5227 u93 93) u109 109),Z1819,Z1819⟩,⟨(R u116 Z2644 116),(R (R Z5824 u109 109) u117 117),(R u116 Z2644 116),(R u116 Z2644 116)⟩,⟨Z3758,(R Z6875 u104 104),Z3758,Z3758⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R (R Z4018 u12 12) u76 76) u109 109),(R Z7178 u28 28),(R u1 Z42 1)⟩,⟨(R Z1126 u94 94),(R (R (R (R Z4879 u12 12) u76 76) u109 109) u117 117),(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨(R u57 Z2086 57),Z5457,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u63 (R u57 Z3029 57) 63),Z6264,(R u63 (R u57 Z3029 57) 63),(R u63 (R u57 Z3029 57) 63)⟩⟩,⟨⟨(R u7 Z316 7),(R Z4224 u109 109),(R Z7514 u82 82),(R u7 Z316 7)⟩,⟨Z1369,Z4989,Z1369,Z1369⟩,⟨Z2256,(R (R Z5568 u93 93) u117 117),Z2256,Z2256⟩,⟨Z3353,(R Z6612 u104 104),Z3353,Z3353⟩⟩,⟨⟨(R Z544 u76 76),(R Z4608 u117 117),(R Z7694 u28 28),(R Z544 u76 76)⟩,⟨(R u1 Z1663 1),(R (R Z5105 u84 84) u93 93),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R Z2452 u127 127),(R Z5709 u109 109),(R Z2452 u127 127),(R Z2452 u127 127)⟩,⟨Z3608,Z6806,Z3608,Z3608⟩⟩,⟨⟨(R u1 Z814 1),(R (R Z4801 u12 12) u76 76),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1876,(R Z5250 u109 109),Z1876,Z1876⟩,⟨Z2729,(R Z5934 u104 104),Z2729,Z2729⟩,⟨Z3803,Z6924,Z3803,Z3803⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z4064,(R (R Z7252 u28 28) u104 104),(R u71 (R u65 Z125 65) 71)⟩,⟨(R u71 Z1163 71),(R Z4909 u84 84),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨Z2147,(R (R Z5484 u109 109) u117 117),Z2147,Z2147⟩,⟨(R (R (R Z3097 u28 28) u52 52) u64 64),(R Z6392 u82 82),(R (R (R Z3097 u28 28) u52 52) u64 64),(R (R (R Z3097 u28 28) u52 52) u64 64)⟩⟩,⟨⟨(R u71 Z333 71),(R (R Z4390 u93 93) u109 109),(R (R Z7548 u82 82) u99 99),(R u71 Z333 71)⟩,⟨(R u90 Z1424 90),Z5014,(R u90 Z1424 90),(R u90 Z1424 90)⟩,⟨(R Z2291 u76 76),Z5606,(R Z2291 u76 76),(R Z2291 u76 76)⟩,⟨Z3413,Z6708,Z3413,Z3413⟩⟩,⟨⟨(R (R Z651 u93 93) u109 109),(R Z4680 u117 117),(R Z7737 u28 28),(R (R Z651 u93 93) u109 109)⟩,⟨Z1726,(R Z5138 u84 84),Z1726,Z1726⟩,⟨(R Z2501 u104 104),Z5738,(R Z2501 u104 104),(R Z2501 u104 104)⟩,⟨Z3647,Z6833,Z3647,Z3647⟩⟩,⟨⟨(R Z888 u26 26),(R (R (R Z4819 u12 12) u76 76) u93 93),(R Z888 u26 26),(R Z888 u26 26)⟩,⟨Z1928,Z5271,Z1928,Z1928⟩,⟨(R u126 (R u120 Z2809 120) 126),Z6008,(R u126 (R u120 Z2809 120) 126),(R u126 (R u120 Z2809 120) 126)⟩,⟨Z3859,Z6978,Z3859,Z3859⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3885,(R (R Z7017 u99 99) u104 104),(R u1 Z13 1)⟩,⟨Z1038,(R (R Z4843 u12 12) u76 76),Z1038,Z1038⟩,⟨Z1977,(R Z5419 u93 93),Z1977,Z1977⟩,⟨(R u57 Z2936 57),Z6108,(R u57 Z2936 57),(R u57 Z2936 57)⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),(R Z4132 u84 84),(R Z7338 u104 104),(R u71 (R u65 Z233 65) 71)⟩,⟨(R u120 Z1223 120),(R Z4933 u117 117),(R u120 Z1223 120),(R u120 Z1223 120)⟩,⟨Z2189,(R (R Z5524 u93 93) u109 109),Z2189,Z2189⟩,⟨(R u63 Z3230 63),Z6484,(R u63 Z3230 63),(R u63 Z3230 63)⟩⟩,⟨⟨(R u65 Z415 65),Z4476,Z7602,(R u65 Z415 65)⟩,⟨(R u63 Z1557 63),(R Z5047 u117 117),(R u63 Z1557 63),(R u63 Z1557 63)⟩,⟨(R u62 Z2360 62),(R Z5648 u117 117),(R u62 Z2360 62),(R u62 Z2360 62)⟩,⟨Z3500,(R Z6741 u99 99),Z3500,Z3500⟩⟩,⟨⟨(R u7 Z720 7),(R (R (R Z4753 u12 12) u76 76) u84 84),(R Z7778 u99 99),(R u7 Z720 7)⟩,⟨Z1761,(R Z5208 u93 93),Z1761,Z1761⟩,⟨(R u116 Z2598 116),(R Z5789 u109 109),(R u116 Z2598 116),(R u116 Z2598 116)⟩,⟨Z3716,Z6859,Z3716,Z3716⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),(R (R (R Z3995 u12 12) u76 76) u93 93),(R (R Z7132 u28 28) u104 104),(R u65 Z30 65)⟩,⟨Z1081,(R (R Z4863 u12 12) u76 76),Z1081,Z1081⟩,⟨Z2035,Z5437,Z2035,Z2035⟩,⟨(R u121 Z2961 121),(R Z6208 u99 99),(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨Z297,Z4195,Z7394,Z297⟩,⟨(R (R (R u90 (R Z1340 u82 82) 90) u94 94) u122 122),(R Z4972 u93 93),(R (R (R u90 (R Z1340 u82 82) 90) u94 94) u122 122),(R (R (R u90 (R Z1340 u82 82) 90) u94 94) u122 122)⟩,⟨(R Z2239 u99 99),(R Z5546 u93 93),(R Z2239 u99 99),(R Z2239 u99 99)⟩,⟨Z3322,(R Z6568 u28 28),Z3322,Z3322⟩⟩,⟨⟨Z484,Z4548,(R Z7649 u28 28),Z484⟩,⟨(R (R (R Z1629 u16 16) u28 28) u64 64),(R Z5090 u84 84),(R (R (R Z1629 u16 16) u28 28) u64 64),(R (R (R Z1629 u16 16) u28 28) u64 64)⟩,⟨(R u63 Z2407 63),Z5674,(R u63 Z2407 63),(R u63 Z2407 63)⟩,⟨Z3547,(R Z6772 u99 99),Z3547,Z3547⟩⟩,⟨⟨(R u80 Z794 80),(R (R Z4772 u12 12) u76 76),(R (R Z7826 u99 99) u104 104),(R u80 Z794 80)⟩,⟨Z1825,(R Z5233 u93 93),Z1825,Z1825⟩,⟨(R u120 (R u116 Z2693 116) 120),Z5838,(R u120 (R u116 Z2693 116) 120),(R u120 (R u116 Z2693 116) 120)⟩,⟨Z3763,Z6882,Z3763,Z3763⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R Z4024 u12 12) u76 76),(R (R Z7205 u28 28) u82 82),(R u65 Z62 65)⟩,⟨(R u7 Z1132 7),(R (R (R Z4885 u12 12) u76 76) u117 117),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u57 Z2102 57),Z5466,(R u57 Z2102 57),(R u57 Z2102 57)⟩,⟨(R u57 Z3033 57),Z6280,(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨(R u71 Z320 71),Z4319,(R (R Z7522 u28 28) u82 82),(R u71 Z320 71)⟩,⟨Z1374,Z4995,Z1374,Z1374⟩,⟨Z2269,(R Z5575 u93 93),Z2269,Z2269⟩,⟨Z3372,(R Z6632 u99 99),Z3372,Z3372⟩⟩,⟨⟨Z603,(R Z4627 u109 109),(R Z7705 u99 99),Z603⟩,⟨(R u1 Z1674 1),(R (R (R Z5111 u84 84) u93 93) u117 117),(R u1 Z1674 1),(R u1 Z1674 1)⟩,⟨Z2459,(R Z5713 u117 117),Z2459,Z2459⟩,⟨Z3615,Z6812,Z3615,Z3615⟩⟩,⟨⟨(R u1 Z827 1),(R (R (R Z4805 u12 12) u76 76) u109 109),(R u1 Z827 1),(R u1 Z827 1)⟩,⟨Z1893,Z5256,Z1893,Z1893⟩,⟨(R Z2740 u61 61),Z5957,(R Z2740 u61 61),(R Z2740 u61 61)⟩,⟨Z3809,Z6929,Z3809,Z3809⟩⟩⟩,⟨⟨⟨(R Z162 u12 12),Z4082,(R Z7265 u99 99),(R Z162 u12 12)⟩,⟨(R u71 Z1171 71),(R Z4914 u84 84),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨Z2160,Z5492,Z2160,Z2160⟩,⟨Z3116,(R Z6412 u28 28),Z3116,Z3116⟩⟩,⟨⟨(R u7 Z338 7),(R Z4400 u93 93),(R Z7565 u82 82),(R u7 Z338 7)⟩,⟨Z1455,Z5019,Z1455,Z1455⟩,⟨Z2299,Z5611,Z2299,Z2299⟩,⟨Z3425,(R Z6717 u82 82),Z3425,Z3425⟩⟩,⟨⟨(R Z675 u16 16),(R (R (R Z4733 u12 12) u76 76) u84 84),(R (R Z7743 u28 28) u104 104),(R Z675 u16 16)⟩,⟨Z1735,(R Z5143 u84 84),Z1735,Z1735⟩,⟨(R u121 Z2535 121),(R Z5753 u109 109),(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3661,(R Z6839 u28 28),Z3661,Z3661⟩⟩,⟨⟨Z940,(R (R (R Z4824 u12 12) u76 76) u93 93),Z940,Z940⟩,⟨Z1937,(R Z5277 u109 109),Z1937,Z1937⟩,⟨(R u126 Z2816 126),Z6028,(R u126 Z2816 126),(R u126 Z2816 126)⟩,⟨Z3863,Z6983,Z3863,Z3863⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3931,(R Z7030 u104 104),(R u1 Z18 1)⟩,⟨Z1047,(R (R Z4849 u12 12) u76 76),Z1047,Z1047⟩,⟨(R u7 Z1987 7),(R (R Z5423 u93 93) u109 109),(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R u57 Z2941 57),(R Z6144 u99 99),(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨Z268,(R Z4146 u84 84),(R Z7354 u28 28),Z268⟩,⟨Z1235,Z4955,Z1235,Z1235⟩,⟨Z2207,(R (R Z5528 u93 93) u117 117),Z2207,Z2207⟩,⟨(R (R u63 (R Z3234 u61 61) 63) u64 64),(R Z6508 u99 99),(R (R u63 (R Z3234 u61 61) 63) u64 64),(R (R u63 (R Z3234 u61 61) 63) u64 64)⟩⟩,⟨⟨(R u65 Z424 65),Z4490,(R (R Z7613 u99 99) u104 104),(R u65 Z424 65)⟩,⟨Z1565,(R Z5061 u84 84),Z1565,Z1565⟩,⟨(R u62 Z2367 62),Z5656,(R u62 Z2367 62),(R u62 Z2367 62)⟩,⟨Z3506,Z6745,Z3506,Z3506⟩⟩,⟨⟨(R u80 (R u71 Z733 71) 80),(R (R (R Z4757 u12 12) u76 76) u84 84),Z7793,(R u80 (R u71 Z733 71) 80)⟩,⟨Z1771,Z5212,Z1771,Z1771⟩,⟨Z2630,Z5796,Z2630,Z2630⟩,⟨Z3733,(R (R Z6864 u99 99) u104 104),Z3733,Z3733⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),(R (R Z4002 u12 12) u76 76),(R (R Z7153 u99 99) u104 104),(R u65 Z34 65)⟩,⟨Z1088,(R (R Z4869 u12 12) u76 76),Z1088,Z1088⟩,⟨Z2048,Z5444,Z2048,Z2048⟩,⟨(R u62 (R u57 Z2966 57) 62),Z6232,(R u62 (R u57 Z2966 57) 62),(R u62 (R u57 Z2966 57) 62)⟩⟩,⟨⟨(R u7 Z305 7),Z4203,(R (R Z7494 u82 82) u99 99),(R u7 Z305 7)⟩,⟨Z1358,(R Z4977 u93 93),Z1358,Z1358⟩,⟨Z2243,(R Z5557 u93 93),Z2243,Z2243⟩,⟨Z3327,Z6580,Z3327,Z3327⟩⟩,⟨⟨Z493,Z4564,Z7659,Z493⟩,⟨(R u80 Z1638 80),(R (R Z5094 u84 84) u109 109),(R u80 Z1638 80),(R u80 Z1638 80)⟩,⟨(R u63 Z2415 63),(R (R Z5683 u109 109) u117 117),(R u63 Z2415 63),(R u63 Z2415 63)⟩,⟨Z3574,(R Z6795 u82 82),Z3574,Z3574⟩⟩,⟨⟨(R u80 Z804 80),(R (R (R Z4776 u12 12) u76 76) u109 109),(R Z7836 u104 104),(R u80 Z804 80)⟩,⟨Z1833,Z5238,Z1833,Z1833⟩,⟨(R u116 Z2700 116),(R Z5858 u117 117),(R u116 Z2700 116),(R u116 Z2700 116)⟩,⟨Z3780,Z6905,Z3780,Z3780⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R (R Z4034 u12 12) u76 76) u117 117),Z7224,(R u65 Z68 65)⟩,⟨(R u7 Z1141 7),(R (R Z4892 u12 12) u76 76),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u121 Z2119 121),Z5471,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R u121 Z3058 121),(R Z6356 u82 82),(R u121 Z3058 121),(R u121 Z3058 121)⟩⟩,⟨⟨(R u71 Z325 71),(R Z4340 u109 109),(R (R Z7527 u28 28) u82 82),(R u71 Z325 71)⟩,⟨Z1384,Z5003,Z1384,Z1384⟩,⟨Z2274,(R Z5590 u109 109),Z2274,Z2274⟩,⟨Z3380,(R Z6652 u99 99),Z3380,Z3380⟩⟩,⟨⟨Z615,(R (R Z4636 u109 109) u117 117),(R Z7714 u99 99),Z615⟩,⟨(R u65 Z1695 65),(R Z5117 u84 84),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R (R Z2479 u16 16) u64 64),(R Z5726 u109 109),(R (R Z2479 u16 16) u64 64),(R (R Z2479 u16 16) u64 64)⟩,⟨Z3619,Z6817,Z3619,Z3619⟩⟩,⟨⟨(R u65 Z851 65),(R (R (R Z4809 u12 12) u76 76) u117 117),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1898,Z5261,Z1898,Z1898⟩,⟨(R Z2745 u61 61),(R Z5976 u82 82),(R Z2745 u61 61),(R Z2745 u61 61)⟩,⟨Z3825,(R Z6955 u82 82),Z3825,Z3825⟩⟩⟩,⟨⟨⟨(R (R Z188 u76 76) u84 84),Z4087,(R Z7274 u99 99),(R (R Z188 u76 76) u84 84)⟩,⟨Z1182,(R Z4919 u84 84),Z1182,Z1182⟩,⟨Z2166,(R Z5499 u117 117),Z2166,Z2166⟩,⟨(R u62 Z3191 62),Z6428,(R u62 Z3191 62),(R u62 Z3191 62)⟩⟩,⟨⟨(R u71 Z361 71),(R (R Z4407 u93 93) u117 117),(R Z7578 u28 28),(R u71 Z361 71)⟩,⟨(R Z1470 u61 61),(R Z5025 u117 117),(R Z1470 u61 61),(R Z1470 u61 61)⟩,⟨Z2310,(R Z5617 u109 109),Z2310,Z2310⟩,⟨Z3441,Z6723,Z3441,Z3441⟩⟩,⟨⟨(R u80 Z680 80),(R (R Z4738 u12 12) u76 76),(R (R Z7751 u28 28) u99 99),(R u80 Z680 80)⟩,⟨Z1746,(R (R Z5149 u84 84) u109 109),Z1746,Z1746⟩,⟨(R u121 Z2548 121),(R Z5761 u109 109),(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3675,(R (R Z6843 u28 28) u104 104),Z3675,Z3675⟩⟩,⟨⟨(R Z964 u84 84),(R (R Z4829 u12 12) u76 76),(R Z964 u84 84),(R Z964 u84 84)⟩,⟨Z1950,(R Z5287 u109 109),Z1950,Z1950⟩,⟨(R u63 Z2839 63),Z6052,(R u63 Z2839 63),(R u63 Z2839 63)⟩,⟨Z3873,Z6988,Z3873,Z3873⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R (R Z3978 u12 12) u76 76) u84 84),(R (R Z7088 u82 82) u99 99),(R u65 Z22 65)⟩,⟨(R (R Z1073 u93 93) u117 117),(R (R Z4853 u12 12) u76 76),(R (R Z1073 u93 93) u117 117),(R (R Z1073 u93 93) u117 117)⟩,⟨(R u7 Z1995 7),(R (R Z5427 u93 93) u117 117),(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R (R u57 Z2948 57) u61 61),Z6168,(R (R u57 Z2948 57) u61 61),(R (R u57 Z2948 57) u61 61)⟩⟩,⟨⟨Z288,(R (R Z4160 u84 84) u109 109),Z7364,Z288⟩,⟨(R u121 (R u90 Z1270 90) 121),Z4960,(R u121 (R u90 Z1270 90) 121),(R u121 (R u90 Z1270 90) 121)⟩,⟨Z2219,(R Z5536 u93 93),Z2219,Z2219⟩,⟨(R u126 Z3303 126),Z6532,(R u126 Z3303 126),(R u126 Z3303 126)⟩⟩,⟨⟨Z436,Z4508,Z7627,Z436⟩,⟨(R (R Z1601 u93 93) u127 127),(R (R Z5065 u84 84) u109 109),(R (R Z1601 u93 93) u127 127),(R (R Z1601 u93 93) u127 127)⟩,⟨(R u126 Z2390 126),Z5663,(R u126 Z2390 126),(R u126 Z2390 126)⟩,⟨Z3524,Z6753,Z3524,Z3524⟩⟩,⟨⟨(R u71 Z742 71),(R (R (R Z4761 u12 12) u76 76) u84 84),(R Z7800 u99 99),(R u71 Z742 71)⟩,⟨Z1789,(R Z5223 u93 93),Z1789,Z1789⟩,⟨(R Z2634 u52 52),(R Z5818 u109 109),(R Z2634 u52 52),(R Z2634 u52 52)⟩,⟨Z3739,(R Z6869 u104 104),Z3739,Z3739⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R Z4010 u12 12) u76 76),(R Z7163 u104 104),(R u1 Z38 1)⟩,⟨Z1102,(R (R Z4874 u12 12) u76 76),Z1102,Z1102⟩,⟨(R Z2054 u56 56),Z5448,(R Z2054 u56 56),(R Z2054 u56 56)⟩,⟨(R u63 (R u57 Z3019 57) 63),Z6248,(R u63 (R u57 Z3019 57) 63),(R u63 (R u57 Z3019 57) 63)⟩⟩,⟨⟨(R u7 Z310 7),Z4208,(R Z7506 u82 82),(R u7 Z310 7)⟩,⟨(R Z1363 u28 28),(R Z4983 u109 109),(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨Z2248,(R (R (R Z5562 u93 93) u109 109) u117 117),Z2248,Z2248⟩,⟨Z3339,Z6589,Z3339,Z3339⟩⟩,⟨⟨Z535,Z4584,(R Z7689 u28 28),Z535⟩,⟨(R u80 Z1651 80),(R Z5100 u84 84),(R u80 Z1651 80),(R u80 Z1651 80)⟩,⟨(R (R Z2448 u109 109) u127 127),(R Z5689 u117 117),(R (R Z2448 u109 109) u127 127),(R (R Z2448 u109 109) u127 127)⟩,⟨Z3591,(R (R Z6799 u82 82) u99 99),Z3591,Z3591⟩⟩,⟨⟨(R u80 Z808 80),(R (R (R Z4780 u12 12) u76 76) u117 117),(R Z7843 u104 104),(R u80 Z808 80)⟩,⟨Z1859,Z5242,Z1859,Z1859⟩,⟨(R u120 (R u116 Z2709 116) 120),Z5906,(R u120 (R u116 Z2709 116) 120),(R u120 (R u116 Z2709 116) 120)⟩,⟨Z3787,Z6920,Z3787,Z3787⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R (R Z4044 u12 12) u76 76),(R Z7243 u104 104),(R u7 (R u1 Z99 1) 7)⟩,⟨(R u7 Z1148 7),(R Z4904 u84 84),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z2136,Z5479,Z2136,Z2136⟩,⟨Z3071,(R Z6372 u82 82),Z3071,Z3071⟩⟩,⟨⟨(R u71 Z329 71),(R Z4356 u117 117),(R (R Z7539 u82 82) u99 99),(R u71 Z329 71)⟩,⟨Z1391,(R Z5008 u117 117),Z1391,Z1391⟩,⟨Z2282,(R Z5600 u109 109),Z2282,Z2282⟩,⟨Z3386,(R Z6676 u104 104),Z3386,Z3386⟩⟩,⟨⟨Z625,(R Z4660 u117 117),Z7731,Z625⟩,⟨Z1712,(R Z5128 u84 84),Z1712,Z1712⟩,⟨(R u80 Z2487 80),Z5732,(R u80 Z2487 80),(R u80 Z2487 80)⟩,⟨Z3635,Z6828,Z3635,Z3635⟩⟩,⟨⟨(R Z859 u82 82),(R (R (R Z4815 u12 12) u76 76) u93 93),(R Z859 u82 82),(R Z859 u82 82)⟩,⟨(R (R Z1923 u109 109) u117 117),Z5266,(R (R Z1923 u109 109) u117 117),(R (R Z1923 u109 109) u117 117)⟩,⟨(R u62 Z2781 62),(R Z5992 u28 28),(R u62 Z2781 62),(R u62 Z2781 62)⟩,⟨Z3837,(R Z6972 u28 28),Z3837,Z3837⟩⟩⟩,⟨⟨⟨Z194,Z4096,(R Z7308 u82 82),Z194⟩,⟨Z1199,Z4925,Z1199,Z1199⟩,⟨Z2175,(R Z5512 u93 93),Z2175,Z2175⟩,⟨(R u126 Z3195 126),Z6452,(R u126 Z3195 126),(R u126 Z3195 126)⟩⟩,⟨⟨(R u71 Z366 71),Z4435,(R Z7589 u28 28),(R u71 Z366 71)⟩,⟨(R u62 Z1504 62),(R Z5031 u109 109),(R u62 Z1504 62),(R u62 Z1504 62)⟩,⟨(R Z2319 u61 61),(R Z5627 u109 109),(R Z2319 u61 61),(R Z2319 u61 61)⟩,⟨Z3452,Z6727,Z3452,Z3452⟩⟩,⟨⟨(R u80 Z689 80),(R (R Z4742 u12 12) u76 76),(R (R Z7760 u28 28) u104 104),(R u80 Z689 80)⟩,⟨Z1752,(R Z5163 u84 84),Z1752,Z1752⟩,⟨Z2579,(R Z5766 u109 109),Z2579,Z2579⟩,⟨Z3691,Z6848,Z3691,Z3691⟩⟩,⟨⟨Z971,(R (R Z4833 u12 12) u76 76),Z971,Z971⟩,⟨Z1968,(R Z5294 u117 117),Z1968,Z1968⟩,⟨(R u120 Z2857 120),Z6072,(R u120 Z2857 120),(R u120 Z2857 120)⟩,⟨Z3877,(R (R Z6996 u28 28) u104 104),Z3877,Z3877⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3882,(R Z7011 u104 104),(R u1 Z6 1)⟩,⟨Z1027,(R (R Z4840 u12 12) u76 76),Z1027,Z1027⟩,⟨(R Z1974 u104 104),Z5305,(R Z1974 u104 104),(R Z1974 u104 104)⟩,⟨(R u120 (R u116 Z2917 116) 120),Z6092,(R u120 (R u116 Z2917 116) 120),(R u120 (R u116 Z2917 116) 120)⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),(R Z4122 u84 84),Z7332,(R u71 (R u65 Z221 65) 71)⟩,⟨(R Z1208 u56 56),Z4930,(R Z1208 u56 56),(R Z1208 u56 56)⟩,⟨(R Z2186 u122 122),(R (R Z5517 u93 93) u117 117),(R Z2186 u122 122),(R Z2186 u122 122)⟩,⟨(R u126 Z3207 126),Z6472,(R u126 Z3207 126),(R u126 Z3207 126)⟩⟩,⟨⟨(R u1 Z398 1),Z4470,(R Z7594 u28 28),(R u1 Z398 1)⟩,⟨(R u62 Z1520 62),(R Z5038 u117 117),(R u62 Z1520 62),(R u62 Z1520 62)⟩,⟨(R u62 Z2354 62),Z5638,(R u62 Z2354 62),(R u62 Z2354 62)⟩,⟨Z3489,(R Z6738 u28 28),Z3489,Z3489⟩⟩,⟨⟨Z705,(R (R (R Z4747 u12 12) u76 76) u117 117),Z7772,Z705⟩,⟨Z1758,(R Z5176 u84 84),Z1758,Z1758⟩,⟨(R Z2586 u52 52),Z5774,(R Z2586 u52 52),(R Z2586 u52 52)⟩,⟨Z3710,(R Z6856 u99 99),Z3710,Z3710⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),(R (R Z3990 u12 12) u76 76),(R Z7121 u99 99),(R u65 Z27 65)⟩,⟨Z1078,(R (R (R Z4860 u12 12) u76 76) u109 109),Z1078,Z1078⟩,⟨(R u71 Z2023 71),Z5434,(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R u121 Z2958 121),Z6192,(R u121 Z2958 121),(R u121 Z2958 121)⟩⟩,⟨⟨Z294,(R (R Z4176 u84 84) u117 117),(R Z7372 u104 104),Z294⟩,⟨(R (R (R u90 (R Z1336 u82 82) 90) u94 94) u122 122),(R Z4968 u93 93),(R (R (R u90 (R Z1336 u82 82) 90) u94 94) u122 122),(R (R (R u90 (R Z1336 u82 82) 90) u94 94) u122 122)⟩,⟨(R Z2236 u99 99),(R (R Z5543 u93 93) u109 109),(R Z2236 u99 99),(R Z2236 u99 99)⟩,⟨Z3318,(R (R Z6552 u28 28) u104 104),Z3318,Z3318⟩⟩,⟨⟨(R u90 Z472 90),Z4530,(R Z7646 u28 28),(R u90 Z472 90)⟩,⟨Z1606,(R Z5071 u84 84),Z1606,Z1606⟩,⟨Z2401,Z5670,Z2401,Z2401⟩,⟨Z3534,Z6760,Z3534,Z3534⟩⟩,⟨⟨(R u71 Z751 71),(R (R Z4769 u12 12) u76 76),(R Z7819 u99 99),(R u71 Z751 71)⟩,⟨Z1820,(R Z5229 u93 93),Z1820,Z1820⟩,⟨(R u116 Z2646 116),(R Z5826 u109 109),(R u116 Z2646 116),(R u116 Z2646 116)⟩,⟨Z3759,(R Z6877 u104 104),Z3759,Z3759⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R (R (R Z4020 u12 12) u76 76) u109 109),Z7179,(R u1 Z43 1)⟩,⟨(R (R Z1127 u82 82) u94 94),(R (R (R Z4881 u12 12) u76 76) u109 109),(R (R Z1127 u82 82) u94 94),(R (R Z1127 u82 82) u94 94)⟩,⟨(R u57 Z2089 57),Z5459,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u63 (R u57 Z3030 57) 63),(R Z6268 u99 99),(R u63 (R u57 Z3030 57) 63),(R u63 (R u57 Z3030 57) 63)⟩⟩,⟨⟨(R u7 Z317 7),Z4248,(R (R Z7515 u82 82) u99 99),(R u7 Z317 7)⟩,⟨Z1370,Z4991,Z1370,Z1370⟩,⟨Z2259,(R Z5570 u93 93),Z2259,Z2259⟩,⟨Z3355,Z6616,Z3355,Z3355⟩⟩,⟨⟨Z545,Z4614,(R Z7698 u99 99),Z545⟩,⟨(R u1 Z1666 1),(R (R (R Z5107 u84 84) u93 93) u109 109),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R (R Z2453 u109 109) u127 127),Z5710,(R (R Z2453 u109 109) u127 127),(R (R Z2453 u109 109) u127 127)⟩,⟨Z3610,(R Z6808 u28 28),Z3610,Z3610⟩⟩,⟨⟨(R u1 Z817 1),(R (R Z4802 u12 12) u76 76),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1879,Z5252,Z1879,Z1879⟩,⟨Z2731,Z5942,Z2731,Z2731⟩,⟨Z3805,(R Z6925 u99 99),Z3805,Z3805⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R Z4067 u93 93),(R Z7258 u99 99),(R u71 (R u65 Z126 65) 71)⟩,⟨(R u71 Z1165 71),(R Z4910 u84 84),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨Z2151,(R Z5486 u109 109),Z2151,Z2151⟩,⟨(R u116 Z3105 116),(R Z6400 u82 82),(R u116 Z3105 116),(R u116 Z3105 116)⟩⟩,⟨⟨Z334,(R (R Z4391 u93 93) u109 109),(R (R Z7557 u82 82) u104 104),Z334⟩,⟨(R u90 Z1433 90),Z5015,(R u90 Z1433 90),(R u90 Z1433 90)⟩,⟨(R Z2292 u76 76),Z5608,(R Z2292 u76 76),(R Z2292 u76 76)⟩,⟨Z3415,Z6713,Z3415,Z3415⟩⟩,⟨⟨Z652,Z4688,(R Z7738 u28 28),Z652⟩,⟨Z1729,(R (R Z5140 u84 84) u109 109),Z1729,Z1729⟩,⟨(R u57 Z2509 57),(R Z5739 u117 117),(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3649,(R Z6834 u104 104),Z3649,Z3649⟩⟩,⟨⟨Z917,(R (R (R Z4820 u12 12) u76 76) u93 93),Z917,Z917⟩,⟨Z1929,Z5272,Z1929,Z1929⟩,⟨(R u126 (R u120 Z2812 120) 126),(R Z6012 u104 104),(R u126 (R u120 Z2812 120) 126),(R u126 (R u120 Z2812 120) 126)⟩,⟨Z3860,Z6979,Z3860,Z3860⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3886,(R Z7018 u99 99),(R u1 Z15 1)⟩,⟨Z1041,(R (R Z4844 u12 12) u76 76),Z1041,Z1041⟩,⟨(R u7 Z1981 7),(R Z5420 u93 93),(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R u57 Z2937 57),Z6124,(R u57 Z2937 57),(R u57 Z2937 57)⟩⟩,⟨⟨Z247,(R (R Z4135 u84 84) u93 93),Z7339,Z247⟩,⟨(R u120 Z1224 120),Z4935,(R u120 Z1224 120),(R u120 Z1224 120)⟩,⟨Z2194,(R Z5525 u93 93),Z2194,Z2194⟩,⟨(R u63 Z3231 63),Z6492,(R u63 Z3231 63),(R u63 Z3231 63)⟩⟩,⟨⟨(R u65 Z418 65),Z4478,(R Z7605 u99 99),(R u65 Z418 65)⟩,⟨(R u63 Z1560 63),(R Z5058 u84 84),(R u63 Z1560 63),(R u63 Z1560 63)⟩,⟨(R u62 Z2362 62),Z5653,(R u62 Z2362 62),(R u62 Z2362 62)⟩,⟨Z3501,Z6742,Z3501,Z3501⟩⟩,⟨⟨(R u7 Z722 7),(R (R (R (R Z4754 u12 12) u76 76) u84 84) u93 93),(R Z7779 u99 99),(R u7 Z722 7)⟩,⟨Z1762,Z5209,Z1762,Z1762⟩,⟨(R (R Z2611 u82 82) u122 122),(R Z5790 u109 109),(R (R Z2611 u82 82) u122 122),(R (R Z2611 u82 82) u122 122)⟩,⟨Z3725,Z6860,Z3725,Z3725⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R (R (R Z3996 u12 12) u76 76) u93 93),(R Z7145 u99 99),(R u65 Z31 65)⟩,⟨Z1082,(R (R (R Z4864 u12 12) u76 76) u117 117),Z1082,Z1082⟩,⟨Z2041,Z5438,Z2041,Z2041⟩,⟨(R u121 Z2962 121),Z6212,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨Z298,(R Z4197 u93 93),(R Z7489 u82 82),Z298⟩,⟨Z1341,(R Z4973 u93 93),Z1341,Z1341⟩,⟨(R Z2240 u99 99),(R (R Z5547 u93 93) u117 117),(R Z2240 u99 99),(R Z2240 u99 99)⟩,⟨Z3323,Z6572,Z3323,Z3323⟩⟩,⟨⟨(R u90 Z485 90),Z4554,Z7654,(R u90 Z485 90)⟩,⟨(R (R (R Z1631 u16 16) u28 28) u64 64),(R Z5091 u84 84),(R (R (R Z1631 u16 16) u28 28) u64 64),(R (R (R Z1631 u16 16) u28 28) u64 64)⟩,⟨(R u63 Z2409 63),Z5678,(R u63 Z2409 63),(R u63 Z2409 63)⟩,⟨Z3550,Z6776,Z3550,Z3550⟩⟩,⟨⟨(R u80 Z798 80),(R (R Z4773 u12 12) u76 76),(R Z7827 u99 99),(R u80 Z798 80)⟩,⟨Z1827,Z5235,Z1827,Z1827⟩,⟨(R u116 Z2695 116),(R Z5839 u117 117),(R u116 Z2695 116),(R u116 Z2695 116)⟩,⟨Z3775,(R Z6894 u99 99),Z3775,Z3775⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R Z4026 u12 12) u76 76),(R (R Z7210 u82 82) u104 104),(R u65 Z63 65)⟩,⟨(R u7 Z1135 7),(R (R Z4887 u12 12) u76 76),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z2105,Z5467,Z2105,Z2105⟩,⟨(R u121 Z3046 121),Z6284,(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨(R u71 Z321 71),Z4322,(R (R Z7523 u28 28) u82 82),(R u71 Z321 71)⟩,⟨Z1375,Z4996,Z1375,Z1375⟩,⟨Z2270,(R (R Z5577 u93 93) u117 117),Z2270,Z2270⟩,⟨Z3373,(R (R Z6636 u99 99) u104 104),Z3373,Z3373⟩⟩,⟨⟨Z606,(R Z4628 u109 109),(R Z7707 u104 104),Z606⟩,⟨(R u1 Z1675 1),(R (R Z5113 u84 84) u93 93),(R u1 Z1675 1),(R u1 Z1675 1)⟩,⟨(R Z2475 u64 64),Z5715,(R Z2475 u64 64),(R Z2475 u64 64)⟩,⟨Z3616,(R Z6813 u104 104),Z3616,Z3616⟩⟩,⟨⟨(R u1 Z828 1),(R (R Z4806 u12 12) u76 76),(R u1 Z828 1),(R u1 Z828 1)⟩,⟨Z1894,Z5258,Z1894,Z1894⟩,⟨(R Z2741 u61 61),Z5960,(R Z2741 u61 61),(R Z2741 u61 61)⟩,⟨Z3820,Z6931,Z3820,Z3820⟩⟩⟩,⟨⟨⟨(R Z163 u12 12),Z4083,(R Z7267 u104 104),(R Z163 u12 12)⟩,⟨(R u71 Z1172 71),(R Z4915 u84 84),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨Z2161,Z5494,Z2161,Z2161⟩,⟨(R u116 Z3117 116),Z6416,(R u116 Z3117 116),(R u116 Z3117 116)⟩⟩,⟨⟨(R u7 Z340 7),(R Z4402 u93 93),Z7567,(R u7 Z340 7)⟩,⟨Z1459,(R Z5021 u109 109),Z1459,Z1459⟩,⟨Z2302,Z5612,Z2302,Z2302⟩,⟨Z3427,Z6719,Z3427,Z3427⟩⟩,⟨⟨(R Z676 u16 16),(R (R Z4734 u12 12) u76 76),(R Z7744 u28 28),(R Z676 u16 16)⟩,⟨Z1740,(R (R Z5144 u84 84) u117 117),Z1740,Z1740⟩,⟨(R u121 Z2541 121),Z5754,(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3663,(R Z6840 u28 28),Z3663,Z3663⟩⟩,⟨⟨Z942,(R (R Z4826 u12 12) u76 76),Z942,Z942⟩,⟨Z1945,(R Z5281 u117 117),Z1945,Z1945⟩,⟨(R u126 Z2818 126),Z6036,(R u126 Z2818 126),(R u126 Z2818 126)⟩,⟨Z3864,Z6984,Z3864,Z3864⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3939,Z7031,(R u65 Z19 65)⟩,⟨Z1049,(R (R Z4850 u12 12) u76 76),Z1049,Z1049⟩,⟨(R u7 Z1990 7),(R Z5424 u93 93),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u57 Z2945 57),Z6148,(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨Z269,(R Z4152 u84 84),(R Z7356 u28 28),Z269⟩,⟨(R u57 Z1248 57),Z4956,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2209,(R Z5530 u93 93),Z2209,Z2209⟩,⟨(R (R u63 (R Z3235 u61 61) 63) u64 64),Z6512,(R (R u63 (R Z3235 u61 61) 63) u64 64),(R (R u63 (R Z3235 u61 61) 63) u64 64)⟩⟩,⟨⟨(R u65 Z427 65),Z4494,(R Z7614 u99 99),(R u65 Z427 65)⟩,⟨(R u63 Z1566 63),(R Z5062 u84 84),(R u63 Z1566 63),(R u63 Z1566 63)⟩,⟨(R u62 Z2368 62),Z5657,(R u62 Z2368 62),(R u62 Z2368 62)⟩,⟨Z3517,Z6747,Z3517,Z3517⟩⟩,⟨⟨(R u80 (R u71 Z736 71) 80),(R (R (R Z4758 u12 12) u76 76) u84 84),(R Z7797 u99 99),(R u80 (R u71 Z736 71) 80)⟩,⟨Z1773,Z5216,Z1773,Z1773⟩,⟨Z2631,Z5800,Z2631,Z2631⟩,⟨Z3735,(R Z6865 u99 99),Z3735,Z3735⟩⟩⟩,⟨⟨⟨Z35,(R (R Z4004 u12 12) u76 76),(R Z7154 u99 99),Z35⟩,⟨Z1089,(R (R Z4870 u12 12) u76 76),Z1089,Z1089⟩,⟨(R Z2051 u56 56),Z5445,(R Z2051 u56 56),(R Z2051 u56 56)⟩,⟨(R u62 (R u57 Z2970 57) 62),(R Z6240 u82 82),(R u62 (R u57 Z2970 57) 62),(R u62 (R u57 Z2970 57) 62)⟩⟩,⟨⟨(R u7 Z306 7),Z4204,(R Z7497 u82 82),(R u7 Z306 7)⟩,⟨Z1359,Z4979,Z1359,Z1359⟩,⟨Z2244,(R (R Z5559 u93 93) u109 109),Z2244,Z2244⟩,⟨Z3328,(R Z6581 u104 104),Z3328,Z3328⟩⟩,⟨⟨(R Z514 u12 12),Z4568,(R Z7660 u99 99),(R Z514 u12 12)⟩,⟨(R u80 Z1640 80),(R Z5095 u84 84),(R u80 Z1640 80),(R u80 Z1640 80)⟩,⟨(R u63 Z2417 63),(R Z5685 u109 109),(R u63 Z2417 63),(R u63 Z2417 63)⟩,⟨Z3575,(R (R Z6796 u28 28) u82 82),Z3575,Z3575⟩⟩,⟨⟨(R u80 (R Z805 u76 76) 80),(R (R Z4777 u12 12) u76 76),Z7837,(R u80 (R Z805 u76 76) 80)⟩,⟨Z1836,(R Z5239 u109 109),Z1836,Z1836⟩,⟨(R u120 (R u116 Z2703 116) 120),Z5890,(R u120 (R u116 Z2703 116) 120),(R u120 (R u116 Z2703 116) 120)⟩,⟨Z3782,(R Z6912 u104 104),Z3782,Z3782⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R Z4041 u12 12) u76 76),(R Z7228 u28 28),(R u65 Z70 65)⟩,⟨(R u7 Z1143 7),(R (R (R Z4894 u12 12) u76 76) u117 117),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R u121 Z2123 121),(R Z5473 u109 109),(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u121 Z3059 121),(R Z6360 u82 82),(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨(R u71 Z326 71),Z4342,(R (R Z7534 u82 82) u104 104),(R u71 Z326 71)⟩,⟨Z1388,(R Z5004 u109 109),Z1388,Z1388⟩,⟨Z2276,Z5591,Z2276,Z2276⟩,⟨Z3382,(R Z6656 u104 104),Z3382,Z3382⟩⟩,⟨⟨Z618,(R Z4644 u109 109),(R Z7723 u104 104),Z618⟩,⟨(R u65 Z1703 65),(R (R Z5119 u84 84) u109 109),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R (R Z2480 u16 16) u64 64),(R Z5727 u109 109),(R (R Z2480 u16 16) u64 64),(R (R Z2480 u16 16) u64 64)⟩,⟨Z3620,Z6818,Z3620,Z3620⟩⟩,⟨⟨(R u65 Z853 65),(R (R Z4811 u12 12) u76 76),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R Z1920 u117 117),Z5262,(R Z1920 u117 117),(R Z1920 u117 117)⟩,⟨Z2772,Z5980,Z2772,Z2772⟩,⟨Z3830,Z6959,Z3830,Z3830⟩⟩⟩,⟨⟨⟨(R Z189 u76 76),(R Z4091 u109 109),(R Z7283 u104 104),(R Z189 u76 76)⟩,⟨Z1183,Z4922,Z1183,Z1183⟩,⟨Z2169,(R Z5509 u93 93),Z2169,Z2169⟩,⟨(R u62 Z3192 62),(R Z6432 u104 104),(R u62 Z3192 62),(R u62 Z3192 62)⟩⟩,⟨⟨(R u80 (R u71 Z362 71) 80),(R (R Z4408 u93 93) u117 117),(R Z7581 u99 99),(R u80 (R u71 Z362 71) 80)⟩,⟨(R Z1471 u61 61),Z5027,(R Z1471 u61 61),(R Z1471 u61 61)⟩,⟨Z2313,(R Z5621 u117 117),Z2313,Z2313⟩,⟨Z3443,(R Z6724 u99 99),Z3443,Z3443⟩⟩,⟨⟨(R u80 Z682 80),(R (R Z4739 u12 12) u76 76),(R (R Z7754 u28 28) u104 104),(R u80 Z682 80)⟩,⟨Z1749,(R Z5150 u84 84),Z1749,Z1749⟩,⟨(R Z2556 u117 117),(R Z5762 u109 109),(R Z2556 u117 117),(R Z2556 u117 117)⟩,⟨Z3677,(R Z6844 u28 28),Z3677,Z3677⟩⟩,⟨⟨(R Z966 u84 84),(R (R (R Z4830 u12 12) u76 76) u109 109),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨Z1956,(R (R Z5288 u109 109) u117 117),Z1956,Z1956⟩,⟨(R u63 Z2842 63),Z6056,(R u63 Z2842 63),(R u63 Z2842 63)⟩,⟨Z3874,(R Z6992 u28 28),Z3874,Z3874⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R (R Z3979 u12 12) u76 76) u84 84),(R (R Z7090 u82 82) u104 104),(R u65 Z23 65)⟩,⟨(R (R Z1074 u93 93) u117 117),(R (R Z4854 u12 12) u76 76),(R (R Z1074 u93 93) u117 117),(R (R Z1074 u93 93) u117 117)⟩,⟨(R u7 Z1996 7),(R Z5429 u93 93),(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u121 Z2954 121),Z6172,(R u121 Z2954 121),(R u121 Z2954 121)⟩⟩,⟨⟨Z289,(R Z4162 u84 84),Z7366,Z289⟩,⟨(R u121 (R u90 Z1271 90) 121),(R Z4962 u117 117),(R u121 (R u90 Z1271 90) 121),(R u121 (R u90 Z1271 90) 121)⟩,⟨Z2221,(R Z5537 u93 93),Z2221,Z2221⟩,⟨(R u126 (R u120 Z3304 120) 126),(R Z6536 u28 28),(R u126 (R u120 Z3304 120) 126),(R u126 (R u120 Z3304 120) 126)⟩⟩,⟨⟨Z440,Z4516,Z7629,Z440⟩,⟨(R (R Z1602 u93 93) u127 127),(R Z5066 u84 84),(R (R Z1602 u93 93) u127 127),(R (R Z1602 u93 93) u127 127)⟩,⟨(R u126 Z2391 126),(R Z5664 u109 109),(R u126 Z2391 126),(R u126 Z2391 126)⟩,⟨Z3525,(R Z6754 u28 28),Z3525,Z3525⟩⟩,⟨⟨(R u71 Z745 71),(R (R (R Z4762 u12 12) u76 76) u84 84),(R Z7802 u99 99),(R u71 Z745 71)⟩,⟨Z1790,(R Z5224 u93 93),Z1790,Z1790⟩,⟨(R Z2635 u52 52),(R (R Z5819 u109 109) u117 117),(R Z2635 u52 52),(R Z2635 u52 52)⟩,⟨Z3741,Z6870,Z3741,Z3741⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R Z4012 u12 12) u76 76),(R Z7164 u104 104),(R u1 Z39 1)⟩,⟨Z1105,(R (R (R Z4876 u12 12) u76 76) u109 109),Z1105,Z1105⟩,⟨(R Z2055 u56 56),Z5452,(R Z2055 u56 56),(R Z2055 u56 56)⟩,⟨(R u57 Z3020 57),Z6252,(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R u7 Z313 7),Z4212,(R Z7508 u82 82),(R u7 Z313 7)⟩,⟨(R Z1364 u28 28),Z4984,(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨Z2250,(R (R Z5564 u93 93) u109 109),Z2250,Z2250⟩,⟨Z3341,Z6592,Z3341,Z3341⟩⟩,⟨⟨(R Z540 u76 76),(R Z4590 u109 109),(R (R Z7690 u28 28) u99 99),(R Z540 u76 76)⟩,⟨(R u80 Z1652 80),(R (R Z5102 u84 84) u93 93),(R u80 Z1652 80),(R u80 Z1652 80)⟩,⟨(R Z2449 u109 109),Z5691,(R Z2449 u109 109),(R Z2449 u109 109)⟩,⟨Z3593,(R (R Z6801 u82 82) u104 104),Z3593,Z3593⟩⟩,⟨⟨(R u80 (R Z809 u76 76) 80),(R (R Z4782 u12 12) u76 76),(R Z7845 u104 104),(R u80 (R Z809 u76 76) 80)⟩,⟨(R u116 Z1860 116),(R Z5243 u117 117),(R u116 Z1860 116),(R u116 Z1860 116)⟩,⟨(R u116 (R Z2716 u84 84) 116),Z5918,(R u116 (R Z2716 u84 84) 116),(R u116 (R Z2716 u84 84) 116)⟩,⟨Z3789,Z6921,Z3789,Z3789⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z4051 u84 84),(R Z7248 u28 28),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u7 Z1149 7),(R Z4906 u84 84),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨Z2138,(R Z5481 u109 109),Z2138,Z2138⟩,⟨(R (R Z3092 u52 52) u64 64),(R (R Z6376 u82 82) u99 99),(R (R Z3092 u52 52) u64 64),(R (R Z3092 u52 52) u64 64)⟩⟩,⟨⟨(R u71 Z330 71),(R Z4371 u93 93),(R (R Z7541 u82 82) u104 104),(R u71 Z330 71)⟩,⟨Z1392,Z5010,Z1392,Z1392⟩,⟨Z2285,Z5601,Z2285,Z2285⟩,⟨Z3388,(R Z6680 u104 104),Z3388,Z3388⟩⟩,⟨⟨(R Z646 u93 93),Z4666,(R (R Z7734 u28 28) u99 99),(R Z646 u93 93)⟩,⟨Z1718,(R (R Z5130 u84 84) u109 109),Z1718,Z1718⟩,⟨(R u80 Z2490 80),Z5733,(R u80 Z2490 80),(R u80 Z2490 80)⟩,⟨Z3642,(R Z6829 u28 28),Z3642,Z3642⟩⟩,⟨⟨Z876,(R (R (R Z4816 u12 12) u76 76) u93 93),Z876,Z876⟩,⟨Z1924,Z5268,Z1924,Z1924⟩,⟨(R u62 Z2789 62),Z5996,(R u62 Z2789 62),(R u62 Z2789 62)⟩,⟨Z3840,Z6973,Z3840,Z3840⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z4099,(R Z7309 u82 82),(R u7 (R u1 Z195 1) 7)⟩,⟨Z1203,Z4926,Z1203,Z1203⟩,⟨Z2177,(R (R Z5513 u93 93) u109 109),Z2177,Z2177⟩,⟨(R u126 Z3197 126),(R Z6456 u28 28),(R u126 Z3197 126),(R u126 Z3197 126)⟩⟩,⟨⟨(R u80 (R u71 Z368 71) 80),(R Z4439 u109 109),(R (R Z7590 u28 28) u99 99),(R u80 (R u71 Z368 71) 80)⟩,⟨(R u62 Z1509 62),(R (R Z5032 u109 109) u117 117),(R u62 Z1509 62),(R u62 Z1509 62)⟩,⟨(R Z2320 u61 61),(R (R Z5628 u109 109) u117 117),(R Z2320 u61 61),(R Z2320 u61 61)⟩,⟨Z3454,Z6731,Z3454,Z3454⟩⟩,⟨⟨(R u80 Z691 80),(R (R (R Z4743 u12 12) u76 76) u109 109),(R (R Z7762 u28 28) u104 104),(R u80 Z691 80)⟩,⟨Z1753,(R (R Z5165 u84 84) u109 109),Z1753,Z1753⟩,⟨(R Z2581 u52 52),Z5768,(R Z2581 u52 52),(R Z2581 u52 52)⟩,⟨Z3696,(R Z6849 u99 99),Z3696,Z3696⟩⟩,⟨⟨Z973,(R (R (R Z4834 u12 12) u76 76) u117 117),Z973,Z973⟩,⟨Z1969,Z5296,Z1969,Z1969⟩,⟨(R (R Z2877 u117 117) u127 127),(R Z6076 u99 99),(R (R Z2877 u117 117) u127 127),(R (R Z2877 u117 117) u127 127)⟩,⟨Z3878,(R Z6998 u28 28),Z3878,Z3878⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p34440 ok34440)
