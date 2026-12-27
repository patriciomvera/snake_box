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
private def s36195 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3506553) (lf 101166881488944) (lf 57349)) (node (lf 88859811120685952352403462) (lf 125357211287616) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 100344827939109294114947084) (lf 1116992771199811638) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 15906480301) (lf 1130534360165761072) (lf 15906480301) (lf 15906480301))) (node (node (lf 109960827576452) (lf 918820095219302428) (lf 109960827576452) (lf 109960827576452)) (node (lf 35737416605737) (lf 8412490002516081475612) (lf 35737416605737) (lf 35737416605737)) (node (lf 119311307530389) (lf 954868680159297600) (lf 119311307530389) (lf 119311307530389)) (node (lf 1153058410315055288) (lf 6272586614173472079880) (lf 1153058410315055288) (lf 1153058410315055288))) (node (node (lf 1450129) (lf 900825483422728203) (lf 1450129) (lf 1450129)) (node (lf 11584834534455804051482) (lf 1116987273641295912) (lf 11584834534455804051482) (lf 11584834534455804051482)) (node (lf 50033349713947) (lf 1026937269984641108) (lf 50033349713947) (lf 50033349713947)) (node (lf 3293463) (lf 8781316788803793485836) (lf 3293463) (lf 3293463))) (node (node (lf 86322065875085) (lf 112160655638556) (lf 86322065875085) (lf 86322065875085)) (node (lf 117111478853827) (lf 8265060173910305767468) (lf 117111478853827) (lf 117111478853827)) (node (lf 15504023779) (lf 137998105100300) (lf 15504023779) (lf 15504023779)) (node (lf 3244363) (lf 855785094336987158) (lf 3244363) (lf 3244363)))) (node (node (node (lf 1597573) (lf 3506559) (lf 104465953243198) (lf 1597573)) (node (lf 90067113590792198824411146) (lf 123158993305676) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 5436465227) (lf 954873077803057210) (lf 5436465227) (lf 5436465227)) (node (lf 974947) (lf 1130525565012131902) (lf 974947) (lf 974947))) (node (node (lf 112710479126669) (lf 94567328481320) (lf 112710479126669) (lf 112710479126669)) (node (lf 1499315) (lf 1008892084880883740) (lf 1499315) (lf 1499315)) (node (lf 52232641372183) (lf 1116998268758081600) (lf 52232641372183) (lf 52232641372183)) (node (lf 210014640652382) (lf 792708305905909768) (lf 210014640652382) (lf 210014640652382))) (node (node (lf 7748434236364146507923) (lf 1035937874518523976) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 34638576148511) (lf 954873077803057192) (lf 34638576148511) (lf 34638576148511)) (node (lf 6241755165) (lf 8486511197877514797142) (lf 6241755165) (lf 6241755165)) (node (lf 3522857) (lf 7453232280287582666764) (lf 3522857) (lf 3522857))) (node (node (lf 1826975) (lf 14362001448) (lf 1826975) (lf 1826975)) (node (lf 8412670172895966150788) (lf 9150593961442522431532) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 15906676933) (lf 1130494776001740822) (lf 15906676933) (lf 15906676933)) (node (lf 3178841) (lf 828755800259641370) (lf 3178841) (lf 3178841)))) (node (node (node (lf 1409392645) (lf 475147) (lf 122058139484240) (lf 1409392645)) (node (lf 11068532865974057410572) (lf 14362165334) (lf 11068532865974057410572) (lf 11068532865974057410572)) (node (lf 53331750395977) (lf 1008922871206674490) (lf 53331750395977) (lf 53331750395977)) (node (lf 1728691) (lf 138003608223824) (lf 1728691) (lf 1728691))) (node (node (lf 647179) (lf 900814488306286603) (lf 647179) (lf 647179)) (node (lf 11437260579116744491030) (lf 8486403079600620503068) (lf 11437260579116744491030) (lf 11437260579116744491030)) (node (lf 1777753) (lf 1026930672914874440) (lf 1777753) (lf 1777753)) (node (lf 3350935) (lf 7453367386077380771848) (lf 3350935) (lf 3350935))) (node (node (lf 10256777044238822162438) (lf 116555346771979) (lf 10256777044238822162438) (lf 10256777044238822162438)) (node (lf 106115691389105) (lf 7114276904) (lf 106115691389105) (lf 106115691389105)) (node (lf 6376087631) (lf 138000118751274) (lf 6376087631) (lf 6376087631)) (node (lf 3408183) (lf 882782497476739084) (lf 3408183) (lf 3408183))) (node (node (lf 123158188507292) (lf 125355869110316) (lf 123158188507292) (lf 123158188507292)) (node (lf 44535120437257) (lf 1116992771199549494) (lf 44535120437257) (lf 44535120437257)) (node (lf 15504023753) (lf 1130511268944838682) (lf 15504023753) (lf 15504023753)) (node (lf 3391845) (lf 7453250308979743342630) (lf 3391845) (lf 3391845)))) (node (node (node (lf 319495) (lf 15301927012) (lf 972885277557784644) (lf 319495)) (node (lf 4228243495) (lf 16643981418) (lf 4228243495) (lf 4228243495)) (node (lf 14430150867) (lf 125351439925306) (lf 14430150867) (lf 14430150867)) (node (lf 16712130743) (lf 6493920521460625080328) (lf 16712130743) (lf 16712130743))) (node (node (lf 1433759) (lf 1026920777309929483) (lf 1433759) (lf 1433759)) (node (lf 9076653869361651925158) (lf 1008892084881145884) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 136904298930391) (lf 1026932871938129996) (lf 136904298930391) (lf 136904298930391)) (node (lf 3326221) (lf 8191327221019652587528) (lf 3326221) (lf 3326221))) (node (node (lf 85231410240267290920763402) (lf 136348770959450) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 15235326147) (lf 7379562415175108132908) (lf 15235326147) (lf 15235326147)) (node (lf 1585320401457348688) (lf 138001058430984) (lf 1585320401457348688) (lf 1585320401457348688)) (node (lf 3473729) (lf 909808493555925012) (lf 3473729) (lf 3473729))) (node (node (lf 15235080355) (lf 12885426234) (lf 15235080355) (lf 15235080355)) (node (lf 99740291179273090748661770) (lf 8486403093894271664182) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 13355938164705535475754) (lf 1130534359494672422) (lf 13355938164705535475754) (lf 13355938164705535475754)) (node (lf 3162479) (lf 999890383050162214) (lf 3162479) (lf 3162479))))) (node (node (node (node (lf 548869) (lf 3375485) (lf 999900284157935664) (lf 548869)) (node (lf 1035923583015338118) (lf 112163608428616) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 112713566560397) (lf 1026920777712959542) (lf 112713566560397) (lf 112713566560397)) (node (lf 7449927759) (lf 12348989520) (lf 7449927759) (lf 7449927759))) (node (node (lf 352267) (lf 963856091224653852) (lf 352267) (lf 352267)) (node (lf 11215841098488869093392) (lf 7084369465202851627036) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 121510599237781) (lf 1008911876090445888) (lf 121510599237781) (lf 121510599237781)) (node (lf 761917) (lf 828753600028393480) (lf 761917) (lf 761917))) (node (node (lf 1812127763) (lf 1008911878707740736) (lf 1812127763) (lf 1812127763)) (node (lf 4362575931) (lf 954863182198259752) (lf 4362575931) (lf 4362575931)) (node (lf 12765561280206010400794) (lf 8412724220483030745172) (lf 12765561280206010400794) (lf 12765561280206010400794)) (node (lf 3244315) (lf 6272586616372495335436) (lf 3244315) (lf 3244315))) (node (node (lf 14832345229) (lf 123155772080156) (lf 14832345229) (lf 14832345229)) (node (lf 117111747322053) (lf 9150503889449974857772) (lf 117111747322053) (lf 117111747322053)) (node (lf 15504007331) (lf 1130534357749841932) (lf 15504007331) (lf 15504007331)) (node (lf 3490125) (lf 972878684648833046) (lf 3490125) (lf 3490125)))) (node (node (node (lf 1597575) (lf 100064618266635) (lf 999903583229689918) (lf 1597575)) (node (lf 783720904639398026) (lf 136353133035596) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 5302214727) (lf 1035937872303685690) (lf 5302214727) (lf 5302214727)) (node (lf 811059) (lf 1130522266879852612) (lf 811059) (lf 811059))) (node (node (lf 112711552966797) (lf 109960223064104) (lf 112711552966797) (lf 112711552966797)) (node (lf 12282388627) (lf 7379562406379015110684) (lf 12282388627) (lf 12282388627)) (node (lf 119311441748119) (lf 918844282260521032) (lf 119311441748119) (lf 119311441748119)) (node (lf 2105593) (lf 882806691161735176) (lf 2105593) (lf 2105593))) (node (node (lf 1243039678052057092) (lf 954875280517398604) (lf 1243039678052057092) (lf 1243039678052057092)) (node (lf 106115691372703) (lf 1026930672914726952) (lf 106115691372703) (lf 106115691372703)) (node (lf 14832804045) (lf 123152416637018) (lf 14832804045) (lf 14832804045)) (node (lf 3309867) (lf 765688907164893196) (lf 3309867) (lf 3309867))) (node (node (lf 12819095703) (lf 15435874344) (lf 12819095703) (lf 12819095703)) (node (lf 98531217785703672605851654) (lf 9150620983040286703660) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 65428391780423) (lf 1130507970141470742) (lf 65428391780423) (lf 65428391780423)) (node (lf 3391835) (lf 8191120065332397817882) (lf 3391835) (lf 3391835)))) (node (node (node (lf 10000343173) (lf 13422878792) (lf 1071978769453793374) (lf 10000343173)) (node (lf 11879686285) (lf 15435874394) (lf 11879686285) (lf 11879686285)) (node (lf 12396644407632502292552) (lf 117653784674362) (lf 12396644407632502292552) (lf 12396644407632502292552)) (node (lf 958549) (lf 5460866824533992112136) (lf 958549) (lf 958549))) (node (node (lf 81605370723245044590002182) (lf 963864887586111532) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 101717107957927) (lf 8486421093999130017820) (lf 101717107957927) (lf 101717107957927)) (node (lf 53332287348809) (lf 1008916274808094792) (lf 53332287348809) (lf 53332287348809)) (node (lf 3383707) (lf 8781532959386884407304) (lf 3383707) (lf 3383707))) (node (node (lf 118209782210711) (lf 1026938369496236039) (lf 118209782210711) (lf 118209782210711)) (node (lf 17248559295) (lf 7379517379178834346028) (lf 17248559295) (lf 17248559295)) (node (lf 123710025162911) (lf 138002266234954) (lf 123710025162911) (lf 123710025162911)) (node (lf 3391803) (lf 675621313334919188) (lf 3391803) (lf 3391803))) (node (node (lf 1335331) (lf 12214288438) (lf 1335331) (lf 1335331)) (node (lf 14564270277) (lf 7896071254737473241142) (lf 14564270277) (lf 14564270277)) (node (lf 2040037) (lf 1130522264061280282) (lf 2040037) (lf 2040037)) (node (lf 3539301) (lf 101166210400294) (lf 3539301) (lf 3539301)))) (node (node (node (lf 1368199) (lf 1106026) (lf 999910174259494982) (lf 1368199)) (node (lf 11879702695) (lf 918820090991149084) (lf 11879702695) (lf 11879702695)) (node (lf 14430134419) (lf 7822320312737077985344) (lf 14430134419) (lf 14430134419)) (node (lf 1117028512710705334) (lf 666607516339306504) (lf 1117028512710705334) (lf 1117028512710705334))) (node (node (lf 1187857) (lf 112155286781963) (lf 1187857) (lf 1187857)) (node (lf 9076653868811560468630) (lf 1116978477548650524) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 136903762026697) (lf 8412724216084984234060) (lf 136903762026697) (lf 136903762026697)) (node (lf 3260687) (lf 5682263784414951669772) (lf 3260687) (lf 3260687))) (node (node (lf 87421711769747) (lf 1117015861950873696) (lf 87421711769747) (lf 87421711769747)) (node (lf 1613893) (lf 8412580083304722071596) (lf 1613893) (lf 1613893)) (node (lf 15101321437) (lf 1130514566271811592) (lf 15101321437) (lf 15101321437)) (node (lf 3178821) (lf 909808493958610964) (lf 3178821) (lf 3178821))) (node (node (lf 15369347235) (lf 14362001466) (lf 15369347235) (lf 15369347235)) (node (lf 927853687049044106) (lf 8265060179407863906358) (lf 927853687049044106) (lf 927853687049044106)) (node (lf 1941613) (lf 1130511270018580522) (lf 1941613) (lf 1941613)) (node (lf 3309935) (lf 828759099868315690) (lf 3309935) (lf 3309935))))) (node (node (node (node (lf 286739) (lf 3473789) (lf 882802289357127728) (lf 286739)) (node (lf 26940786663433) (lf 123158724870216) (lf 26940786663433) (lf 26940786663433)) (node (lf 130305886822541) (lf 954868679756480570) (lf 130305886822541) (lf 130305886822541)) (node (lf 16040911023) (lf 138004682702958) (lf 16040911023) (lf 16040911023))) (node (node (lf 1400971) (lf 1008892084880637963) (lf 1400971) (lf 1400971)) (node (lf 12953460911) (lf 8264961085922410414108) (lf 12953460911) (lf 12953460911)) (node (lf 990910679573217428) (lf 1116998268757950528) (lf 990910679573217428) (lf 990910679573217428)) (node (lf 2056413) (lf 7969741112153366380552) (lf 2056413) (lf 2056413))) (node (node (lf 10403094675) (lf 918844280247222283) (lf 10403094675) (lf 10403094675)) (node (lf 4362575901) (lf 109955995090984) (lf 4362575901) (lf 4362575901)) (node (lf 6241869909) (lf 8486529211176512684116) (lf 6241869909) (lf 6241869909)) (node (lf 3490077) (lf 7231817308207136849932) (lf 3490077) (lf 3490077))) (node (node (lf 4228112411) (lf 136349911810076) (lf 4228112411) (lf 4228112411)) (node (lf 117111478853765) (lf 9150539918246993887276) (lf 117111478853765) (lf 117111478853765)) (node (lf 13134604257418382426180) (lf 1130500273425743892) (lf 13134604257418382426180) (lf 13134604257418382426180)) (node (lf 3342673) (lf 882787995705966614) (lf 3342673) (lf 3342673)))) (node (node (node (lf 1335443) (lf 10470121500) (lf 972885284000301124) (lf 1335443)) (node (lf 1417261) (lf 125358553464916) (lf 1417261) (lf 1417261)) (node (lf 7449731143) (lf 112156226453562) (lf 7449731143) (lf 7449731143)) (node (lf 2023651) (lf 16844980294) (lf 2023651) (lf 2023651))) (node (node (lf 7527046286980976582794) (lf 126450682626059) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 1515669) (lf 8265006121918684200988) (lf 1515669) (lf 1515669)) (node (lf 122609976631447) (lf 8486457146985404858440) (lf 122609976631447) (lf 122609976631447)) (node (lf 2105537) (lf 972878683709308936) (lf 2105537) (lf 2105537))) (node (node (lf 10537312389) (lf 1026932874287022156) (lf 10537312389) (lf 10537312389)) (node (lf 105565935485086) (lf 1008918473160097832) (lf 105565935485086) (lf 105565935485086)) (node (lf 1826911) (lf 126450951569498) (lf 1826911) (lf 1826911)) (node (lf 3457325) (lf 7231916387398939181068) (lf 3457325) (lf 3457325))) (node (node (lf 15100797085) (lf 11543199788) (lf 15100797085) (lf 15100797085)) (node (lf 1646665) (lf 918834384642457654) (lf 1646665) (lf 1646665)) (node (lf 13208400242012121219110) (lf 1130525562327777302) (lf 13208400242012121219110) (lf 13208400242012121219110)) (node (lf 3318163) (lf 101165405175834) (lf 3318163) (lf 3318163)))) (node (node (node (lf 1155205) (lf 14228217940) (lf 104458973921342) (lf 1155205)) (node (lf 1433647) (lf 126458870415456) (lf 1433647) (lf 1433647)) (node (lf 12396644407632502259728) (lf 126450683035706) (lf 12396644407632502259728) (lf 12396644407632502259728)) (node (lf 8121147447) (lf 828739306377019400) (lf 8121147447) (lf 8121147447))) (node (node (lf 1433745) (lf 100064886734902) (lf 1433745) (lf 1433745)) (node (lf 135802505339063) (lf 8265096193911231774748) (lf 135802505339063) (lf 135802505339063)) (node (lf 66526963769429) (lf 8265096220299510841420) (lf 66526963769429) (lf 66526963769429)) (node (lf 3260681) (lf 999873890375745544) (lf 3260681) (lf 3260681))) (node (node (lf 963870386419851398) (lf 1117010364392734806) (lf 963870386419851398) (lf 963870386419851398)) (node (lf 1153027620231119024) (lf 864785690750566444) (lf 1153027620231119024) (lf 1153027620231119024)) (node (lf 123160269275294) (lf 1130480481410842632) (lf 123160269275294) (lf 123160269275294)) (node (lf 3211583) (lf 6494019607249497178132) (lf 3211583) (lf 3211583))) (node (node (lf 3422904355) (lf 116560447045686) (lf 3422904355) (lf 3422904355)) (node (lf 118760746287240) (lf 8486367065097252634678) (lf 118760746287240) (lf 118760746287240)) (node (lf 136354878750920) (lf 1130500274633703462) (lf 136354878750920) (lf 136354878750920)) (node (lf 3457383) (lf 999900283486847014) (lf 3457383) (lf 3457383)))) (node (node (node (lf 9740205138888510980100) (lf 16643981323) (lf 999917870841004102) (lf 9740205138888510980100)) (node (lf 12819226795) (lf 6715389547731715719196) (lf 12819226795) (lf 12819226795)) (node (lf 46734814781461) (lf 900825485704495168) (lf 46734814781461) (lf 46734814781461)) (node (lf 1693419988264583256) (lf 8191020976244990836744) (lf 1693419988264583256) (lf 1693419988264583256))) (node (node (lf 3288473609) (lf 6040272907) (lf 3288473609) (lf 3288473609)) (node (lf 16711688377) (lf 9150593952646429409308) (lf 16711688377) (lf 16711688377)) (node (lf 1117015867454570708) (lf 8486529206778466173004) (lf 1117015867454570708) (lf 1117015867454570708)) (node (lf 3195157) (lf 828743704692031500) (lf 3195157) (lf 3195157))) (node (node (lf 85772310036618) (lf 126453166194790) (lf 85772310036618) (lf 85772310036618)) (node (lf 55530505183301) (lf 7527172396562072010796) (lf 55530505183301) (lf 55530505183301)) (node (lf 15101305049) (lf 1130534357481406472) (lf 15101305049) (lf 15101305049)) (node (lf 3211591) (lf 6272586621870053474326) (lf 3211591) (lf 3211591))) (node (node (lf 15369347205) (lf 15435874362) (lf 15369347205) (lf 15369347205)) (node (lf 1679437) (lf 954863183674900534) (lf 1679437) (lf 1679437)) (node (lf 7315693645) (lf 1130525563669954602) (lf 7315693645) (lf 7315693645)) (node (lf 3391859) (lf 999900283755282474) (lf 3391859) (lf 3391859))))) (node (node (node (node (lf 1106053) (lf 3383707) (lf 7969903263730184568880) (lf 1106053)) (node (lf 58826892337187) (lf 136352864600136) (lf 58826892337187) (lf 58826892337187)) (node (lf 1062970472097464460) (lf 1026926274868150330) (lf 1062970472097464460) (lf 1062970472097464460)) (node (lf 1958065) (lf 1130514569895690302) (lf 1958065) (lf 1958065))) (node (node (lf 42334217805837) (lf 1116978478823964700) (lf 42334217805837) (lf 42334217805837)) (node (lf 864788446912544912) (lf 900805692213379100) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 1761367) (lf 9150593972437638709312) (lf 1761367) (lf 1761367)) (node (lf 140754267504860) (lf 765686708812726280) (lf 140754267504860) (lf 140754267504860))) (node (node (lf 12013723795) (lf 109960223211592) (lf 12013723795) (lf 12013723795)) (node (lf 4362592315) (lf 123151745237032) (lf 4362592315) (lf 4362592315)) (node (lf 6510321741) (lf 1035945568885227606) (lf 6510321741) (lf 6510321741)) (node (lf 3260711) (lf 8191048000041778364428) (lf 3260711) (lf 3260711))) (node (node (lf 6375858207) (lf 12885426216) (lf 6375858207) (lf 6375858207)) (node (lf 8412670172896167502018) (lf 94565114265644) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 1603345246266892356) (lf 137998642053140) (lf 1603345246266892356) (lf 1603345246266892356)) (node (lf 3473749) (lf 999881586957221910) (lf 3473749) (lf 3473749)))) (node (node (node (lf 1089541) (lf 11543863340) (lf 122058139484230) (lf 1089541)) (node (lf 59926403964941) (lf 14362034262) (lf 59926403964941) (lf 59926403964941)) (node (lf 16040845519) (lf 112157300195386) (lf 16040845519) (lf 16040845519)) (node (lf 2056403) (lf 138002265931850) (lf 2056403) (lf 2056403))) (node (node (lf 385041) (lf 94561892663303) (lf 385041) (lf 385041)) (node (lf 30239992635415) (lf 7822320292945868685340) (lf 30239992635415) (lf 30239992635415)) (node (lf 9076798002144061571222) (lf 8265105225299742343240) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 3195139) (lf 855758700689211400) (lf 3195139) (lf 3195139))) (node (node (lf 954848892909928580) (lf 963886877550231636) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 1441187619047702576) (lf 1008922871206674472) (lf 1441187619047702576) (lf 1441187619047702576)) (node (lf 53332690001951) (lf 1117019159479009382) (lf 53332690001951) (lf 53332690001951)) (node (lf 3244337) (lf 909828289194442764) (lf 3244337) (lf 3244337))) (node (node (lf 15101075613) (lf 116559775957036) (lf 15101075613) (lf 15101075613)) (node (lf 48933703852103) (lf 1008906378532044854) (lf 48933703852103) (lf 48933703852103)) (node (lf 16040911015) (lf 1130496975293464602) (lf 16040911015) (lf 16040911015)) (node (lf 3440993) (lf 8191210137324945391642) (lf 3440993) (lf 3440993)))) (node (node (node (lf 1613957) (lf 1138778) (lf 107757508804676) (lf 1613957)) (node (lf 7449485359) (lf 15301689444) (lf 7449485359) (lf 7449485359)) (node (lf 6107603027) (lf 1035951066443415610) (lf 6107603027) (lf 6107603027)) (node (lf 7986798679) (lf 630578719991365640) (lf 7986798679) (lf 7986798679))) (node (node (lf 1695883) (lf 100061598367755) (lf 1695883) (lf 1695883)) (node (lf 105015642841255) (lf 8265105201110486532124) (lf 105015642841255) (lf 105015642841255)) (node (lf 123709622509781) (lf 9150539935839179931724) (lf 123709622509781) (lf 123709622509781)) (node (lf 3195149) (lf 8191264170624869285896) (lf 3195149) (lf 3195149))) (node (node (lf 50029859676187) (lf 125353654517850) (lf 50029859676187) (lf 50029859676187)) (node (lf 5570617411) (lf 94564040261676) (lf 5570617411) (lf 5570617411)) (node (lf 53332690051161) (lf 1130488177992351752) (lf 53332690051161) (lf 53332690051161)) (node (lf 3350935) (lf 101165002440724) (lf 3350935) (lf 3350935))) (node (node (lf 1466531) (lf 125356540198966) (lf 1466531) (lf 1466531)) (node (lf 58829979623499) (lf 7896107283534492270646) (lf 58829979623499) (lf 58829979623499)) (node (lf 61030076801099) (lf 137999849930790) (lf 61030076801099) (lf 61030076801099)) (node (lf 3441003) (lf 882796791798988838) (lf 3441003) (lf 3441003)))) (node (node (node (lf 900799099506311300) (lf 774704900767711243) (lf 999917870841004112) (lf 900799099506311300)) (node (lf 16040583343) (lf 7527046286976412385308) (lf 16040583343) (lf 16040583343)) (node (lf 102762974726248130400632852) (lf 8412634137495366893632) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 136905775325369) (lf 675614715594063880) (lf 136905775325369) (lf 136905775325369))) (node (node (lf 1187981) (lf 126453166161978) (lf 1187981) (lf 1187981)) (node (lf 34638576115739) (lf 918828887084204072) (lf 34638576115739) (lf 34638576115739)) (node (lf 52233044189211) (lf 963886874530332756) (lf 52233044189211) (lf 52233044189211)) (node (lf 3162391) (lf 7453151215494289850380) (lf 3162391) (lf 3162391))) (node (node (lf 10478164998020038606860) (lf 100066027552796) (lf 10478164998020038606860) (lf 10478164998020038606860)) (node (lf 97926090784102505085681668) (lf 900814490588217388) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 6913040483) (lf 1130494775330652172) (lf 6913040483) (lf 6913040483)) (node (lf 3342663) (lf 828753600967917590) (lf 3342663) (lf 3342663))) (node (node (lf 56628540153895) (lf 112163071557696) (lf 56628540153895) (lf 56628540153895)) (node (lf 42336231399437) (lf 1008906378532306998) (lf 42336231399437) (lf 42336231399437)) (node (lf 1941709) (lf 138000521019440) (lf 1941709) (lf 1941709)) (node (lf 3408249) (lf 93463857643562) (lf 3408249) (lf 3408249)))))) (node (node (node (node (node (lf 90117) (lf 3539321) (lf 909828291610361904) (lf 90117)) (node (lf 127005875298467) (lf 126456722931776) (lf 127005875298467) (lf 127005875298467)) (node (lf 100344827939107644646129676) (lf 8412724203990356328502) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 1957999) (lf 138001461477438) (lf 1957999) (lf 1957999))) (node (node (lf 1138699) (lf 954848891969896476) (lf 1138699) (lf 1138699)) (node (lf 26941055115281) (lf 8486276978811053899804) (lf 26941055115281) (lf 26941055115281)) (node (lf 121510330785989) (lf 8265096213702441074752) (lf 121510330785989) (lf 121510330785989)) (node (lf 958573) (lf 828747002958528520) (lf 958573) (lf 958573))) (node (node (lf 1204243) (lf 954868679756480523) (lf 1204243) (lf 1204243)) (node (lf 11584834534455803985946) (lf 100059450884136) (lf 11584834534455803985946) (lf 11584834534455803985946)) (node (lf 12765570287955625001034) (lf 1035944469373599828) (lf 12765570287955625001034) (lf 12765570287955625001034)) (node (lf 3326231) (lf 5682272791614206427148) (lf 3326231) (lf 3326231))) (node (node (lf 121506572230797) (lf 116558702215196) (lf 121506572230797) (lf 121506572230797)) (node (lf 117111747289283) (lf 8412634126500250615852) (lf 117111747289283) (lf 117111747289283)) (node (lf 15369789635) (lf 1130514566540247052) (lf 15369789635) (lf 15369789635)) (node (lf 3293515) (lf 101165136658454) (lf 3293515) (lf 3293515)))) (node (node (node (lf 1138823) (lf 3539327) (lf 909831590682116158) (lf 1138823)) (node (lf 90068884478223274941366282) (lf 125358016593996) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 5436465223) (lf 109957203165242) (lf 5436465223) (lf 5436465223)) (node (lf 974931) (lf 1130534361105285182) (lf 974931) (lf 974931))) (node (node (lf 112711552868493) (lf 100064886702120) (lf 112711552868493) (lf 112711552868493)) (node (lf 1466531) (lf 1026906483658801180) (lf 1466531) (lf 1466531)) (node (lf 65426780905495) (lf 7896125307828606435400) (lf 65426780905495) (lf 65426780905495)) (node (lf 210014640652350) (lf 792708306576998408) (lf 210014640652350) (lf 210014640652350))) (node (node (lf 1220629) (lf 109960491778120) (lf 1220629) (lf 1220629)) (node (lf 4228341815) (lf 963880277192015912) (lf 4228341815) (lf 4228341815)) (node (lf 15101305045) (lf 9150593984532266614870) (lf 15101305045) (lf 15101305045)) (node (lf 3162411) (lf 6494019602851450667020) (lf 3162411) (lf 3162411))) (node (node (lf 10671579287) (lf 737320) (lf 10671579287) (lf 10671579287)) (node (lf 8412670172896167501956) (lf 8486529189186280128556) (lf 8412670172896167501956) (lf 8412670172896167501956)) (node (lf 1941733) (lf 1130496975025029142) (lf 1941733) (lf 1941733)) (node (lf 3227993) (lf 7010528444612839030810) (lf 3227993) (lf 3227993)))) (node (node (node (lf 4630618117) (lf 1138746) (lf 130854232637520) (lf 4630618117)) (node (lf 11879686315) (lf 136353804124246) (lf 11879686315) (lf 11879686315)) (node (lf 44535388905489) (lf 1026937269984591930) (lf 44535388905489) (lf 44535388905489)) (node (lf 1126035161941164210) (lf 138004682096720) (lf 1126035161941164210) (lf 1126035161941164210))) (node (node (lf 385055) (lf 900814492802809900) (lf 385055) (lf 385055)) (node (lf 11437512784544503578662) (lf 9150485866255372320796) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 53332287348821) (lf 109958277054536) (lf 53332287348821) (lf 53332287348821)) (node (lf 3449251) (lf 882780299124572168) (lf 3449251) (lf 3449251))) (node (node (lf 10256777044239291965446) (lf 116557561544788) (lf 10256777044239291965446) (lf 10256777044239291965446)) (node (lf 12953575609) (lf 136347495645224) (lf 12953575609) (lf 12953575609)) (node (lf 6376087583) (lf 138001460928574) (lf 6376087583) (lf 6376087583)) (node (lf 3424567) (lf 909804095509413900) (lf 3424567) (lf 3424567))) (node (node (lf 1008911880251736208) (lf 126455380754476) (lf 1008911880251736208) (lf 1008911880251736208)) (node (lf 48933166948361) (lf 7379562420672666271798) (lf 48933166948361) (lf 48933166948361)) (node (lf 2040039) (lf 137999044624410) (lf 2040039) (lf 2040039)) (node (lf 3424613) (lf 828759099599880230) (lf 3424613) (lf 3424613)))) (node (node (node (lf 581639) (lf 15301959780) (lf 999906875724660804) (lf 581639)) (node (lf 7449468967) (lf 774704900767809564) (lf 7449468967) (lf 7449468967)) (node (lf 14295916739) (lf 126450951569466) (lf 14295916739) (lf 14295916739)) (node (lf 16577781975) (lf 828743704423596040) (lf 16577781975) (lf 16577781975))) (node (node (lf 1695903) (lf 1035927978913873974) (lf 1695903) (lf 1695903)) (node (lf 9076653869361651925142) (lf 1026906483659063324) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 136903762043081) (lf 1035940071327088716) (lf 136903762043081) (lf 136903762043081)) (node (lf 3162383) (lf 8781623031379431981064) (lf 3162383) (lf 3162383))) (node (node (lf 85232590831888008332066826) (lf 1035951068658057312) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 14161633475) (lf 7527136367765052981292) (lf 14161633475) (lf 14161633475)) (node (lf 1585320401457315920) (lf 1130507969201946632) (lf 1585320401457315920) (lf 1585320401457315920)) (node (lf 3506497) (lf 81369229738004) (lf 3506497) (lf 3506497))) (node (node (lf 12013887651) (lf 13422362682) (lf 12013887651) (lf 12013887651)) (node (lf 99740291233317385855918090) (lf 900819988146356278) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (node (lf 13355938164705535279146) (lf 1130500274902138922) (lf 13355938164705535279146) (lf 13355938164705535279146)) (node (lf 3211631) (lf 7969903258232626429990) (lf 3211631) (lf 3211631))))) (node (node (node (node (lf 155659) (lf 3391869) (lf 1071957878195994672) (lf 155659)) (node (lf 1035927981061849222) (lf 116561655005256) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 121509793849485) (lf 1035927976967716918) (lf 121509793849485) (lf 121509793849485)) (node (lf 7449927727) (lf 16845832272) (lf 7449927727) (lf 7449927727))) (node (node (lf 614411) (lf 963856087935844363) (lf 614411) (lf 614411)) (node (lf 11215908654132681342992) (lf 7527091322972686172188) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 119311307415701) (lf 1026926274868363328) (lf 119311307415701) (lf 119311307415701)) (node (lf 1711431637323710524) (lf 7231871349203642138632) (lf 1711431637323710524) (lf 1711431637323710524))) (node (node (lf 3422773267) (lf 1008911876090232843) (lf 3422773267) (lf 3422773267)) (node (lf 4094124077) (lf 963870381587218472) (lf 4094124077) (lf 4094124077)) (node (lf 12765570287405265141786) (lf 8486511196778003169364) (lf 12765570287405265141786) (lf 12765570287405265141786)) (node (lf 3277083) (lf 6493947545257412608012) (lf 3277083) (lf 3277083))) (node (node (lf 990878240020267148) (lf 125354795368476) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 125907840344261) (lf 954857685043019820) (lf 125907840344261) (lf 125907840344261)) (node (lf 1035953273856082082) (lf 1130485979774369812) (lf 1035953273856082082) (lf 1035953273856082082)) (node (lf 3178833) (lf 855766397270605846) (lf 3178833) (lf 3178833)))) (node (node (node (lf 1204363) (lf 117656804573195) (lf 107764488126532) (lf 1204363)) (node (lf 95669055742090) (lf 117661971955796) (lf 95669055742090) (lf 95669055742090)) (node (lf 6375989323) (lf 109958276907066) (lf 6375989323) (lf 6375989323)) (node (lf 679987) (lf 1130525565414785092) (lf 679987) (lf 679987))) (node (node (lf 6346382602072256233604) (lf 117656804573224) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 1515699) (lf 7527136358968959959068) (lf 1515699) (lf 1515699)) (node (lf 135804653084887) (lf 7896161336625625464904) (lf 135804653084887) (lf 135804653084887)) (node (lf 17249018081) (lf 101164197134344) (lf 17249018081) (lf 17249018081))) (node (node (lf 10537312403) (lf 112156226453515) (lf 10537312403) (lf 10537312403)) (node (lf 864796144030826654) (lf 1117002666804314152) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 14832803997) (lf 1117015860944044122) (lf 14832803997) (lf 14832803997)) (node (lf 3326251) (lf 7453250294686092181516) (lf 3326251) (lf 3326251))) (node (node (lf 14966579351) (lf 868392) (lf 14966579351) (lf 14966579351)) (node (lf 98531217821732469624815622) (lf 1116987273641803820) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 61029808136231) (lf 137998776188950) (lf 61029808136231) (lf 61029808136231)) (node (lf 3440987) (lf 8781415875692177211418) (lf 3440987) (lf 3440987)))) (node (node (node (lf 1122437) (lf 13691314252) (lf 882809985267433534) (lf 1122437)) (node (lf 15906250925) (lf 868442) (lf 15906250925) (lf 15906250925)) (node (lf 101553310987325458780586000) (lf 1008923970718318650) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 991351) (lf 5682227753418909384712) (lf 991351) (lf 991351))) (node (node (lf 1187979) (lf 94567328858156) (lf 1187979) (lf 1187979)) (node (lf 101717107957911) (lf 918820093004709916) (lf 101717107957911) (lf 101717107957911)) (node (lf 66526963769431) (lf 9150593976835685220424) (lf 66526963769431) (lf 66526963769431)) (node (lf 3178761) (lf 909801896486158344) (lf 3178761) (lf 3178761))) (node (node (lf 819742003734659206) (lf 1035945571099918422) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 12953526449) (lf 7822239236948668891180) (lf 12953526449) (lf 12953526449)) (node (lf 123160269340878) (lf 16845283408) (lf 123160269340878) (lf 123160269340878)) (node (lf 3440955) (lf 828753600833699860) (lf 3440955) (lf 3440955))) (node (node (lf 2886000675) (lf 105565330604086) (lf 2886000675) (lf 2886000675)) (node (lf 119310502109321) (lf 864791190053584950) (lf 119310502109321) (lf 119310502109321)) (node (lf 1876169) (lf 1130525562596212762) (lf 1876169) (lf 1876169)) (node (lf 3359079) (lf 909828290939273254) (lf 3359079) (lf 3359079)))) (node (node (node (lf 1122313) (lf 1138794) (lf 118753162035270) (lf 1122313)) (node (lf 12819243183) (lf 954848888546983964) (lf 12819243183) (lf 12819243183)) (node (lf 963886882651390098) (lf 900825484630753344) (lf 963886882651390098) (lf 963886882651390098)) (node (lf 2039929) (lf 7453151213295266594824) (lf 2039929) (lf 2039929))) (node (node (lf 1140957193) (lf 112159514787898) (lf 1140957193) (lf 1140957193)) (node (lf 12953526455) (lf 8412724189696705167388) (lf 12953526455) (lf 12953526455)) (node (lf 136904298930377) (lf 8486511192379956658252) (lf 136904298930377) (lf 136904298930377)) (node (lf 3293455) (lf 6124985642184786214924) (lf 3293455) (lf 3293455))) (node (node (lf 711654513434574986) (lf 1117015862219309152) (lf 711654513434574986) (lf 711654513434574986)) (node (lf 42336097181763) (lf 8486367059599694495788) (lf 42336097181763) (lf 42336097181763)) (node (lf 141302345490649) (lf 137997836746760) (lf 141302345490649) (lf 141302345490649)) (node (lf 3195205) (lf 972858889278717972) (lf 3195205) (lf 3195205))) (node (node (lf 1876131) (lf 737338) (lf 1876131) (lf 1876131)) (node (lf 113263389532298) (lf 918834386655871030) (lf 113263389532298) (lf 113263389532298)) (node (lf 7315742821) (lf 138000118366250) (lf 7315742821) (lf 7315742821)) (node (lf 3342703) (lf 909828291207708714) (lf 3342703) (lf 3342703))))) (node (node (node (node (lf 548883) (lf 3506557) (lf 7969876242132420296752) (lf 548883)) (node (lf 162730942472230) (lf 125357748158536) (lf 162730942472230) (lf 162730942472230)) (node (lf 1062970472097464516) (lf 963875879145439290) (lf 1062970472097464516) (lf 1062970472097464516)) (node (lf 131407076245678) (lf 1130511271360757822) (lf 131407076245678) (lf 131407076245678))) (node (node (lf 1663115) (lf 1008892087766876188) (lf 1663115) (lf 1663115)) (node (lf 106114751766673) (lf 8486322014807327686684) (lf 106114751766673) (lf 106114751766673)) (node (lf 972894631594852500) (lf 8412724209487914467392) (lf 972894631594852500) (lf 972894631594852500)) (node (lf 2105581) (lf 8191102041038283653128) (lf 2105581) (lf 2105581))) (node (node (lf 12013707411) (lf 954873077803057163) (lf 12013707411) (lf 12013707411)) (node (lf 4094009373) (lf 112155286781992) (lf 4094009373) (lf 4094009373)) (node (lf 6241869901) (lf 1035944469642133588) (lf 6241869901) (lf 6241869901)) (node (lf 3522845) (lf 693631313126834188) (lf 3522845) (lf 3522845))) (node (node (lf 6375596059) (lf 11543085096) (lf 6375596059) (lf 6375596059)) (node (lf 125908377247941) (lf 963864885371519020) (lf 125908377247941) (lf 125908377247941)) (node (lf 1603345246266892386) (lf 1130507970007253012) (lf 1603345246266892386) (lf 1603345246266892386)) (node (lf 3375445) (lf 82468741365782) (lf 3375445) (lf 3375445)))) (node (node (node (lf 1597587) (lf 1105960) (lf 999906881764573252) (lf 1597587)) (node (lf 33538393350187) (lf 126458065109076) (lf 33538393350187) (lf 33538393350187)) (node (lf 7449862223) (lf 1008918473160097850) (lf 7449862223) (lf 7449862223)) (node (lf 2023635) (lf 138003205521478) (lf 2023635) (lf 2023635))) (node (node (lf 7527046286980775231620) (lf 9329000488) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 12349489300) (lf 8412580074508629049372) (lf 12349489300) (lf 12349489300)) (node (lf 135804653068439) (lf 954873079279550536) (lf 135804653068439) (lf 135804653068439)) (node (lf 17248821441) (lf 999900281473581064) (lf 17248821441) (lf 17248821441))) (node (node (lf 117108525670533) (lf 112157300195339) (lf 117108525670533) (lf 117108525670533)) (node (lf 864796144030826654) (lf 1026932871938015272) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 53332690034775) (lf 1117019159478976602) (lf 53332690034775) (lf 53332690034775)) (node (lf 3522861) (lf 792710504929165324) (lf 3522861) (lf 3522861))) (node (node (lf 15101075615) (lf 105564659515436) (lf 15101075615) (lf 15101075615)) (node (lf 44535120453701) (lf 954863182198292534) (lf 44535120453701) (lf 44535120453701)) (node (lf 16040911075) (lf 1130534358420930582) (lf 16040911075) (lf 16040911075)) (node (lf 3342687) (lf 972878684917268506) (lf 3342687) (lf 3342687)))) (node (node (node (lf 13221601413) (lf 14362402902) (lf 972881979022901310) (lf 13221601413)) (node (lf 3288719403) (lf 15033253984) (lf 3288719403) (lf 3288719403)) (node (lf 12396644407632368042000) (lf 7114276922) (lf 12396644407632368042000) (lf 12396644407632368042000)) (node (lf 974951) (lf 7231754255613330292744) (lf 974951) (lf 974951))) (node (node (lf 1695889) (lf 864791188308672523) (lf 1695889) (lf 1695889)) (node (lf 101717107859607) (lf 8412670146501176623132) (lf 101717107859607) (lf 101717107859607)) (node (lf 66526426865737) (lf 8412670172889455689804) (lf 66526426865737) (lf 66526426865737)) (node (lf 3293449) (lf 1071931485487415304) (lf 3293449) (lf 3293449))) (node (node (lf 7896026205551422750854) (lf 123151745499147) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 1597507) (lf 900814488306401324) (lf 1597507) (lf 1597507)) (node (lf 1008928926440472734) (lf 666607519493423112) (lf 1008928926440472734) (lf 1008928926440472734)) (node (lf 3244351) (lf 828755799856988180) (lf 3244351) (lf 3244351))) (node (node (lf 6644129827) (lf 117659958689846) (lf 6644129827) (lf 6644129827)) (node (lf 1663051) (lf 864791191127326774) (lf 1663051) (lf 1663051)) (node (lf 61030211084363) (lf 138001058676774) (lf 61030211084363) (lf 61030211084363)) (node (lf 3539303) (lf 1071957877524906022) (lf 3539303) (lf 3539303)))) (node (node (node (lf 79791760605864921497911300) (lf 16644137080) (lf 1071978764487606342) (lf 79791760605864921497911300)) (node (lf 16040452267) (lf 774704901707366428) (lf 16040452267) (lf 16040452267)) (node (lf 51133264076869) (lf 9150485886046581620800) (lf 51133264076869) (lf 51133264076869)) (node (lf 206716307144792) (lf 8781316786604770230280) (lf 206716307144792) (lf 206716307144792))) (node (node (lf 5435957257) (lf 9328869434) (lf 5435957257) (lf 5435957257)) (node (lf 136352328261814) (lf 1035913683316555804) (lf 136352328261814) (lf 136352328261814)) (node (lf 1117012018962530504) (lf 1026932872340865100) (lf 1117012018962530504) (lf 1117012018962530504)) (node (lf 3227925) (lf 7010429357724455305228) (lf 3227925) (lf 3227925))) (node (node (lf 86871821664394) (lf 136348770959466) (lf 86871821664394) (lf 86871821664394)) (node (lf 55531042054213) (lf 7822320301741961707564) (lf 55531042054213) (lf 55531042054213)) (node (lf 17248821465) (lf 666609718516678668) (lf 17248821465) (lf 17248821465)) (node (lf 3227975) (lf 828747003898052630) (lf 3227975) (lf 3227975))) (node (node (lf 1876101) (lf 868410) (lf 1876101) (lf 1876101)) (node (lf 44535388921925) (lf 9150539923744552026166) (lf 44535388921925) (lf 44535388921925)) (node (lf 7315693613) (lf 1130534359763107882) (lf 7315693613) (lf 7315693613)) (node (lf 3424627) (lf 7453340383171314171946) (lf 3424627) (lf 3424627))))) (node (node (node (node (lf 1138821) (lf 3408255) (lf 972874282441506864) (lf 1138821)) (node (lf 58827831877675) (lf 116561923440716) (lf 58827831877675) (lf 58827831877675)) (node (lf 8707854107422429315212) (lf 1035933474257109050) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 1941681) (lf 104461457031230) (lf 1941681) (lf 1941681))) (node (node (lf 80999653353768227677749252) (lf 94560953106439) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 1466419) (lf 918820090991296540) (lf 1466419) (lf 1466419)) (node (lf 52232775721031) (lf 8486529200181396406336) (lf 52232775721031) (lf 52232775721031)) (node (lf 7986864191) (lf 8781415865796572561416) (lf 7986864191) (lf 7986864191))) (node (node (lf 14161207443) (lf 1008916276754251848) (lf 14161207443) (lf 14161207443)) (node (lf 4362592311) (lf 7114014760) (lf 4362592311) (lf 4362592311)) (node (lf 6510321693) (lf 117654858448982) (lf 6510321693) (lf 6510321693)) (node (lf 3309863) (lf 8781343810401557757964) (lf 3309863) (lf 3309863))) (node (node (lf 1302683) (lf 13422362664) (lf 1302683) (lf 1302683)) (node (lf 7822338331541218279556) (lf 1116987273641672748) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 15369789637) (lf 1130525562193559572) (lf 15369789637) (lf 15369789637)) (node (lf 3490133) (lf 6272640667264605274138) (lf 3490133) (lf 3490133)))) (node (node (node (lf 872488965) (lf 12214919222) (lf 111063023091786) (lf 872488965)) (node (lf 11068532865974057410602) (lf 123159664394326) (lf 11068532865974057410602) (lf 11068532865974057410602)) (node (lf 130856783569098) (lf 1117004865827602490) (lf 130856783569098) (lf 130856783569098)) (node (lf 2056371) (lf 1130525565817438282) (lf 2056371) (lf 2056371))) (node (node (lf 647185) (lf 94561892663307) (lf 647185) (lf 647185)) (node (lf 34638307581975) (lf 900805693421453340) (lf 34638307581975) (lf 34638307581975)) (node (lf 1108004270019068054) (lf 8412679177889687191624) (lf 1108004270019068054) (lf 1108004270019068054)) (node (lf 3252619) (lf 855758701360300040) (lf 3252619) (lf 3252619))) (node (node (lf 1237015) (lf 116554273030155) (lf 1237015) (lf 1237015)) (node (lf 175926223028284) (lf 1026937269984591912) (lf 175926223028284) (lf 175926223028284)) (node (lf 6510338127) (lf 137998105485324) (lf 6510338127) (lf 6510338127)) (node (lf 3309873) (lf 101164465651724) (lf 3309873) (lf 3309873))) (node (node (lf 15101075601) (lf 117659287601196) (lf 15101075601) (lf 15101075601)) (node (lf 44535120453641) (lf 1026920777309962294) (lf 44535120453641) (lf 44535120453641)) (node (lf 16577781927) (lf 1130500273828397082) (lf 16577781927) (lf 16577781927)) (node (lf 3490145) (lf 882790194058133530) (lf 3490145) (lf 3490145)))) (node (node (node (lf 1105927) (lf 15033491552) (lf 972885277557702724) (lf 1105927)) (node (lf 3154468903) (lf 136354743648356) (lf 3154468903) (lf 3154468903)) (node (lf 5704933395) (lf 123152416636986) (lf 5704933395) (lf 5704933395)) (node (lf 7986798647) (lf 7969624018563054534664) (lf 7986798647) (lf 7986798647))) (node (node (lf 1302663) (lf 100064886997046) (lf 1302663) (lf 1302663)) (node (lf 105015642742935) (lf 8412679153700431380508) (lf 105015642742935) (lf 105015642742935)) (node (lf 119311441764553) (lf 963882476483821644) (lf 119311441764553) (lf 119311441764553)) (node (lf 3244301) (lf 972852292208951304) (lf 3244301) (lf 3244301))) (node (node (lf 50029725442067) (lf 126453166162010) (lf 50029725442067) (lf 50029725442067)) (node (lf 6644359235) (lf 1026915279751823404) (lf 6644359235) (lf 6644359235)) (node (lf 53332690018385) (lf 1130494775062216712) (lf 53332690018385) (lf 53332690018385)) (node (lf 3375425) (lf 101165002522644) (lf 3375425) (lf 3375425))) (node (node (lf 1859747) (lf 126456051843126) (lf 1859747) (lf 1859747)) (node (lf 58829979639883) (lf 900819987072614454) (lf 58829979639883) (lf 58829979639883)) (node (lf 61030076604459) (lf 1130514568285077542) (lf 61030076604459) (lf 61030076604459)) (node (lf 3457387) (lf 7969876236634862157862) (lf 3457387) (lf 3457387)))) (node (node (node (lf 900799099506311300) (lf 819740903416971292) (lf 1071975465952673872) (lf 900799099506311300)) (node (lf 8781505959783715651750) (lf 7822194192156302082076) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 102762974726246480931749908) (lf 8486421113790339317824) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 17249018073) (lf 675614716265152520) (lf 17249018073) (lf 17249018073))) (node (node (lf 11879456909) (lf 7114014727) (lf 11879456909) (lf 11879456909)) (node (lf 34638576050203) (lf 963864884028997672) (lf 34638576050203) (lf 34638576050203)) (node (lf 51133398212635) (lf 8265105231896812109908) (lf 51133398212635) (lf 51133398212635)) (node (lf 3211543) (lf 666609716033650700) (lf 3211543) (lf 3211543))) (node (node (lf 10537361557) (lf 10469457948) (lf 10537361557) (lf 10537361557)) (node (lf 97926681079912863791333380) (lf 9150485875051465343020) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 7181475939) (lf 1130496974353940492) (lf 7181475939) (lf 7181475939)) (node (lf 3457353) (lf 8191102048734865047574) (lf 3457353) (lf 3457353))) (node (node (lf 88858040197222780681601030) (lf 116561118134336) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 44535388872717) (lf 1026920777310224438) (lf 44535388872717) (lf 44535388872717)) (node (lf 1941677) (lf 1130514568956166192) (lf 1941677) (lf 1941677)) (node (lf 3424633) (lf 8191327239711350259754) (lf 3424633) (lf 3424633)))))) (node (node (node (node (node (lf 155653) (lf 3187075) (lf 101166881570864) (lf 155653)) (node (lf 127005875364007) (lf 12885770304) (lf 127005875364007) (lf 127005875364007)) (node (lf 121509793849541) (lf 9150593966940080570422) (lf 121509793849541) (lf 121509793849541)) (node (lf 7449960551) (lf 16845832262) (lf 7449960551) (lf 7449960551))) (node (node (lf 106507) (lf 954848888546885643) (lf 106507) (lf 106507)) (node (lf 35737416572945) (lf 774704904928591900) (lf 35737416572945) (lf 35737416572945)) (node (lf 117112149942421) (lf 954868681233039424) (lf 117112149942421) (lf 117112149942421)) (node (lf 893021) (lf 693629114103578632) (lf 893021) (lf 893021))) (node (node (lf 1543675923) (lf 963875879145439243) (lf 1543675923) (lf 1543675923)) (node (lf 11584825526706189451290) (lf 864791188308672552) (lf 11584825526706189451290) (lf 11584825526706189451290)) (node (lf 12765570287955625000986) (lf 116555346821204) (lf 12765570287955625000986) (lf 12765570287955625000986)) (node (lf 3162395) (lf 6272568601973985820684) (lf 3162395) (lf 3162395))) (node (node (lf 10537312397) (lf 117658213859356) (lf 10537312397) (lf 10537312397)) (node (lf 125907840311491) (lf 8486421102795223040044) (lf 125907840311491) (lf 125907840311491)) (node (lf 15369789603) (lf 137998105182220) (lf 15369789603) (lf 15369789603)) (node (lf 3375437) (lf 909828289865531414) (lf 3375437) (lf 3375437)))) (node (node (node (lf 1204359) (lf 1105931) (lf 104465953325118) (lf 1204359)) (node (lf 90068884532267570048622602) (lf 126457528238156) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 6376005711) (lf 1008916274136809530) (lf 6376005711) (lf 6376005711)) (node (lf 974899) (lf 138001863196740) (lf 974899) (lf 974899))) (node (node (lf 112710479093893) (lf 3892641803) (lf 112710479093893) (lf 112710479093893)) (node (lf 1466515) (lf 1035913683047759900) (lf 1466515) (lf 1466515)) (node (lf 103367511432038939215151174) (lf 8265060189303468556360) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 210014640521278) (lf 7969786148149640167432) (lf 210014640521278) (lf 210014640521278))) (node (node (lf 1243008891726479364) (lf 1117002667811340360) (lf 1243008891726479364) (lf 1243008891726479364)) (node (lf 96111964126363120197550110) (lf 109957203165224) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 15101305037) (lf 1026943867054456922) (lf 15101305037) (lf 15101305037)) (node (lf 3195179) (lf 828755799320117260) (lf 3195179) (lf 3195179))) (node (node (lf 12819095707) (lf 15033172008) (lf 12819095707) (lf 12819095707)) (node (lf 56630687899719) (lf 1026915280154820652) (lf 56630687899719) (lf 56630687899719)) (node (lf 1876165) (lf 1130500273559961622) (lf 1876165) (lf 1876165)) (node (lf 3277145) (lf 765696604417376282) (lf 3277145) (lf 3277145)))) (node (node (node (lf 4630683653) (lf 12886007872) (lf 999917876880851032) (lf 4630683653)) (node (lf 97318390292621) (lf 15033172058) (lf 97318390292621) (lf 97318390292621)) (node (lf 53331750395921) (lf 1035944469373550650) (lf 53331750395921) (lf 53331750395921)) (node (lf 991349) (lf 1130534362850115672) (lf 991349) (lf 991349))) (node (node (lf 647199) (lf 918828891312324652) (lf 647199) (lf 647199)) (node (lf 11437512784544503578646) (lf 7896125283639350624284) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 48934106603593) (lf 1117002666804461640) (lf 48934106603593) (lf 48934106603593)) (node (lf 3514795) (lf 7969876220142187741192) (lf 3514795) (lf 3514795))) (node (node (lf 84023517546408279781031942) (lf 1117009265149542484) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 141300197744825) (lf 1035953265466703912) (lf 141300197744825) (lf 141300197744825)) (node (lf 105784551419033653416149022) (lf 138001863581764) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (node (lf 3522871) (lf 8781559983183671934988) (lf 3522871) (lf 3522871))) (node (node (lf 123158188507280) (lf 11543593004) (lf 123158188507280) (lf 123158188507280)) (node (lf 48933703852041) (lf 7527136373262611120182) (lf 48933703852041) (lf 48933703852041)) (node (lf 1892553) (lf 1130514567479771162) (lf 1892553) (lf 1892553)) (node (lf 3457381) (lf 855785095410728998) (lf 3457381) (lf 3457381)))) (node (node (node (lf 1122439) (lf 15436144742) (lf 8191327254005001420868) (lf 1122439)) (node (lf 7449600047) (lf 85765799608348) (lf 7449600047) (lf 7449600047)) (node (lf 14295916691) (lf 1117019159478976570) (lf 14295916691) (lf 14295916691)) (node (lf 16577781943) (lf 7010429355525432049672) (lf 16577781943) (lf 16577781943))) (node (node (lf 1695919) (lf 100064887128118) (lf 1695919) (lf 1695919)) (node (lf 9076626847213796245654) (lf 1035913683048022044) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 123709622493385) (lf 112157300310092) (lf 123709622493385) (lf 123709622493385)) (node (lf 3211535) (lf 8781650052977196253192) (lf 3211535) (lf 3211535))) (node (node (lf 85232590957989897477251082) (lf 123152416636939) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 15235375299) (lf 864785692495446060) (lf 15235375299) (lf 15235375299)) (node (lf 1585320401323098192) (lf 1130511267736879112) (lf 1585320401323098192) (lf 1585320401323098192)) (node (lf 3522881) (lf 972858889278636052) (lf 3522881) (lf 3522881))) (node (node (lf 15235113123) (lf 13690830906) (lf 15235113123) (lf 15235113123)) (node (lf 99740291233317385788735498) (lf 9150485880549023481910) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 13355929156955920744490) (lf 138001058709546) (lf 13355929156955920744490) (lf 13355929156955920744490)) (node (lf 3244399) (lf 972868784883367974) (lf 3244399) (lf 3244399))))) (node (node (node (node (lf 286731) (lf 3416479) (lf 855780691592855600) (lf 286731)) (node (lf 1035927981531652230) (lf 117661166649416) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 130305886871693) (lf 900825483422728250) (lf 130305886871693) (lf 130305886871693)) (node (lf 13503516619794991923246) (lf 138003206307928) (lf 13503516619794991923246) (lf 13503516619794991923246))) (node (node (lf 1155211) (lf 85767946993675) (lf 1155211) (lf 1155211)) (node (lf 11215908654132681310224) (lf 7822239228152575868956) (lf 11215908654132681310224) (lf 11215908654132681310224)) (node (lf 121510330671253) (lf 1035933474257322048) (lf 121510330671253) (lf 121510330671253)) (node (lf 2105595) (lf 747672309632122888) (lf 2105595) (lf 2105595))) (node (node (lf 5570256915) (lf 105560230330379) (lf 5570256915) (lf 5570256915)) (node (lf 4094124061) (lf 100061598367784) (lf 4094124061) (lf 4094124061)) (node (lf 1810525) (lf 1008922871877861460) (lf 1810525) (lf 1810525)) (node (lf 3293467) (lf 828747003226963980) (lf 3293467) (lf 3293467))) (node (node (lf 1302559) (lf 126454307012636) (lf 1302559) (lf 1302559)) (node (lf 112713432342661) (lf 8265096202707324796972) (lf 112713432342661) (lf 112713432342661)) (node (lf 1876069) (lf 1130488178797658132) (lf 1876069) (lf 1876069)) (node (lf 3211601) (lf 8191210135125922136086) (lf 3211601) (lf 3211601)))) (node (node (node (lf 1335435) (lf 123154362793995) (lf 909834889216999492) (lf 1335435)) (node (lf 94569476931722) (lf 14227816532) (lf 94569476931722) (lf 94569476931722)) (node (lf 7449731147) (lf 1117002666804314170) (lf 7449731147) (lf 7449731147)) (node (lf 13651122103079349665842) (lf 1130534361507938372) (lf 13651122103079349665842) (lf 13651122103079349665842))) (node (node (lf 7526974222789667537028) (lf 9328869416) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 12416606357) (lf 7822284264148849655836) (lf 12416606357) (lf 12416606357)) (node (lf 122610110881943) (lf 954873078205808712) (lf 122610110881943) (lf 122610110881943)) (node (lf 17249018049) (lf 909828288926007304) (lf 17249018049) (lf 17249018049))) (node (node (lf 117108525670547) (lf 112159514902604) (lf 117108525670547) (lf 117108525670547)) (node (lf 105565935550638) (lf 954875276826345512) (lf 105565935550638) (lf 105565935550638)) (node (lf 14832738461) (lf 1035953265466703962) (lf 14832738461) (lf 14832738461)) (node (lf 3375405) (lf 8191120057635816423436) (lf 3375405) (lf 3375405))) (node (node (lf 14966841503) (lf 16643981352) (lf 14966841503) (lf 14966841503)) (node (lf 98531217821735768226848774) (lf 864791188308705334) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 65427854647335) (lf 1130514567211335702) (lf 65427854647335) (lf 65427854647335)) (node (lf 3490139) (lf 828759098794573850) (lf 3490139) (lf 3490139)))) (node (node (node (lf 13221568645) (lf 13691347020) (lf 882809985938522174) (lf 13221568645)) (node (lf 15906218125) (lf 16643981402) (lf 15906218125) (lf 15906218125)) (node (lf 12396576851988690042896) (lf 123151745499194) (lf 12396576851988690042896) (lf 12396576851988690042896)) (node (lf 8121147495) (lf 6272523563778688778248) (lf 8121147495) (lf 8121147495))) (node (node (lf 1187975) (lf 1116987274916986924) (lf 1187975) (lf 1187975)) (node (lf 105015777091751) (lf 7896161312436369653788) (lf 105015777091751) (lf 105015777091751)) (node (lf 66526426882121) (lf 9150611991234194735176) (lf 66526426882121) (lf 66526426882121)) (node (lf 3211529) (lf 74772159971336) (lf 3211529) (lf 3211529))) (node (node (lf 963857191810515078) (lf 117654858416139) (lf 963857191810515078) (lf 963857191810515078)) (node (lf 141300197695665) (lf 8412535047308448284716) (lf 141300197695665) (lf 141300197695665)) (node (lf 1008928926440472734) (lf 138003608412254) (lf 1008928926440472734) (lf 1008928926440472734)) (node (lf 3506491) (lf 747678906701889556) (lf 3506491) (lf 3506491))) (node (node (lf 3422871587) (lf 109963377180726) (lf 3422871587) (lf 3422871587)) (node (lf 13490495625) (lf 8265006136212335362102) (lf 13490495625) (lf 13490495625)) (node (lf 16711983305) (lf 1130534358689366042) (lf 16711983305) (lf 16711983305)) (node (lf 3408231) (lf 101166210482214) (lf 3408231) (lf 3408231)))) (node (node (node (lf 40134926016521) (lf 16643981319) (lf 122052099571782) (lf 40134926016521)) (node (lf 16040468655) (lf 85767947091996) (lf 16040468655) (lf 16040468655)) (node (lf 1744981) (lf 8265042170506912530496) (lf 1744981) (lf 1744981)) (node (lf 1693419988264583256) (lf 666607517010395144) (lf 1693419988264583256) (lf 1693419988264583256))) (node (node (lf 3288473613) (lf 117653516009483) (lf 3288473613) (lf 3288473613)) (node (lf 16711622839) (lf 8486511165991677591580) (lf 16711622839) (lf 16711622839)) (node (lf 9150593986187843240136) (lf 1008918473831350348) (lf 9150593986187843240136) (lf 9150593986187843240136)) (node (lf 3326223) (lf 6272559594774731063308) (lf 3326223) (lf 3326223))) (node (node (lf 711654513434574986) (lf 125351439925259) (lf 711654513434574986) (lf 711654513434574986)) (node (lf 55530505150531) (lf 864785693569187884) (lf 55530505150531) (lf 55530505150531)) (node (lf 15101321433) (lf 1130522262853320712) (lf 15101321433) (lf 15101321433)) (node (lf 3342661) (lf 999880487445594132) (lf 3342661) (lf 3342661))) (node (node (lf 1417349) (lf 15033172026) (lf 1417349) (lf 1417349)) (node (lf 112163810721930) (lf 9150503894947532996662) (lf 112163810721930) (lf 112163810721930)) (node (lf 7315742797) (lf 1130514568553513002) (lf 7315742797) (lf 7315742797)) (node (lf 3482023) (lf 101166478917674) (lf 3482023) (lf 3482023))))) (node (node (node (node (lf 548899) (lf 3539325) (lf 96762392526896) (lf 548899)) (node (lf 1400875) (lf 126457259802696) (lf 1400875) (lf 1400875)) (node (lf 990904631520952460) (lf 105559156588602) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 1958125) (lf 138001460543550) (lf 1958125) (lf 1958125))) (node (node (lf 1155085) (lf 1026906483658555403) (lf 1155085) (lf 1155085)) (node (lf 12953460909) (lf 819740901202378780) (lf 12953460909) (lf 12953460909)) (node (lf 990909030104334484) (lf 8486511185782886891584) (lf 990909030104334484) (lf 990909030104334484)) (node (lf 2105565) (lf 828755799051681800) (lf 2105565) (lf 2105565))) (node (node (lf 14161191059) (lf 954873081494143048) (lf 14161191059) (lf 14161191059)) (node (lf 1564735) (lf 116553870164008) (lf 1564735) (lf 1564735)) (node (lf 6241869853) (lf 1008923970718351446) (lf 6241869853) (lf 6241869853)) (node (lf 3162407) (lf 7453178237092054122508) (lf 3162407) (lf 3162407))) (node (node (lf 4228112407) (lf 12214255656) (lf 4228112407) (lf 4228112407)) (node (lf 117111747289221) (lf 1008900880974168108) (lf 117111747289221) (lf 117111747289221)) (node (lf 1603340847750594628) (lf 137998641971220) (lf 1603340847750594628) (lf 1603340847750594628)) (node (lf 3391829) (lf 972859988790263830) (lf 3391829) (lf 3391829)))) (node (node (node (lf 1597603) (lf 327691) (lf 12348686406) (lf 1597603)) (node (lf 26941055131661) (lf 14227947604) (lf 26941055131661) (lf 26941055131661)) (node (lf 14966972619) (lf 1026932871938015290) (lf 14966972619) (lf 14966972619)) (node (lf 2023603) (lf 138003608223814) (lf 2023603) (lf 2023603))) (node (node (lf 139275) (lf 136348770959400) (lf 139275) (lf 139275)) (node (lf 1499191) (lf 8486367050803601473564) (lf 1499191) (lf 1499191)) (node (lf 1108007568621101266) (lf 9150539933640156676168) (lf 1108007568621101266) (lf 1108007568621101266)) (node (lf 3162371) (lf 1071957875511640072) (lf 3162371) (lf 3162371))) (node (node (lf 14295474325) (lf 112159515033676) (lf 14295474325) (lf 14295474325)) (node (lf 105015575691422) (lf 112157300195368) (lf 105015575691422) (lf 105015575691422)) (node (lf 6510338139) (lf 136347495776346) (lf 6510338139) (lf 6510338139)) (node (lf 3178801) (lf 792710505600253964) (lf 3178801) (lf 3178801))) (node (node (lf 12953297041) (lf 109962706092076) (lf 12953297041) (lf 12953297041)) (node (lf 48933166964805) (lf 963870381587251254) (lf 48933166964805) (lf 48933166964805)) (node (lf 15504007335) (lf 1130494776270176282) (lf 15504007335) (lf 15504007335)) (node (lf 3375457) (lf 999900282681540634) (lf 3375457) (lf 3375457)))) (node (node (node (lf 1220741) (lf 14362435670) (lf 8191327250706466537534) (lf 1220741)) (node (lf 3288719399) (lf 136354475212896) (lf 3288719399) (lf 3288719399)) (node (lf 1728595) (lf 136347495645242) (lf 1728595) (lf 1728595)) (node (lf 974935) (lf 630578719320277000) (lf 974935) (lf 974935))) (node (node (lf 1302667) (lf 900819990092513334) (lf 1302667) (lf 1302667)) (node (lf 135802102669479) (lf 8486457122796149047324) (lf 135802102669479) (lf 135802102669479)) (node (lf 66526963769417) (lf 8486457149184428113996) (lf 66526963769417) (lf 66526963769417)) (node (lf 3326217) (lf 909801896888844296) (lf 3326217) (lf 3326217))) (node (node (lf 1269787) (lf 123154631229530) (lf 1269787) (lf 1269787)) (node (lf 4765294659) (lf 918828887084318764) (lf 4765294659) (lf 4765294659)) (node (lf 122609909481630) (lf 1130484879457419272) (lf 122609909481630) (lf 122609909481630)) (node (lf 3277119) (lf 792714902975676436) (lf 3277119) (lf 3277119))) (node (node (lf 1368227) (lf 12214550582) (lf 1368227) (lf 1368227)) (node (lf 58829174317131) (lf 9150449851752004452406) (lf 58829174317131) (lf 58829174317131)) (node (lf 61030211084331) (lf 1130507971215212582) (lf 61030211084331) (lf 61030211084331)) (node (lf 3359083) (lf 855775194034716710) (lf 3359083) (lf 3359083)))) (node (node (node (lf 9740205152083120300038) (lf 85764591550475) (lf 999910174259544138) (lf 9740205152083120300038)) (node (lf 12819226791) (lf 7084324429206577840156) (lf 12819226791) (lf 12819226791)) (node (lf 48933972254741) (lf 7896125303430559924288) (lf 48933972254741) (lf 48933972254741)) (node (lf 16712130777) (lf 828744803935240200) (lf 16712130777) (lf 16712130777))) (node (node (lf 5436219409) (lf 125351036928011) (lf 5436219409) (lf 5436219409)) (node (lf 34638710399003) (lf 94561892663336) (lf 34638710399003) (lf 34638710399003)) (node (lf 1117015867454570696) (lf 1035940071595622476) (lf 1117015867454570696) (lf 1117015867454570696)) (node (lf 3277077) (lf 7231790286609372577804) (lf 3277077) (lf 3277077))) (node (node (lf 1286173) (lf 10469310492) (lf 1286173) (lf 1286173)) (node (lf 55531042086981) (lf 900814489514475564) (lf 55531042086981) (lf 55531042086981)) (node (lf 1153045214564942040) (lf 1130484879725854732) (lf 1153045214564942040) (lf 1153045214564942040)) (node (lf 3260743) (lf 7010456384819777716246) (lf 3260743) (lf 3260743))) (node (node (lf 125355869618308) (lf 16643981370) (lf 125355869618308) (lf 125355869618308)) (node (lf 51132727140427) (lf 8412679167994082541622) (lf 51132727140427) (lf 51132727140427)) (node (lf 7315497005) (lf 138001058758704) (lf 7315497005) (lf 7315497005)) (node (lf 3252619) (lf 8191210146121038413866) (lf 3252619) (lf 3252619))))) (node (node (node (node (lf 1204357) (lf 3441023) (lf 8191327243009885143088) (lf 1204357)) (node (lf 58827831894059) (lf 117661435084876) (lf 58827831894059) (lf 58827831894059)) (node (lf 1062970472097415308) (lf 105560230330426) (lf 1062970472097415308) (lf 1062970472097415308)) (node (lf 2105521) (lf 138001460625470) (lf 2105521) (lf 2105521))) (node (node (lf 81000833945388945089052676) (lf 94567060045864) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 3959873587) (lf 954848888547131420) (lf 3959873587) (lf 3959873587)) (node (lf 52232775720983) (lf 1026926275271098432) (lf 52232775720983) (lf 52232775720983)) (node (lf 7986733119) (lf 828759097586614280) (lf 7986733119) (lf 7986733119))) (node (node (lf 12013756563) (lf 1008916277022687304) (lf 12013756563) (lf 12013756563)) (node (lf 4362592287) (lf 900825483422728232) (lf 4362592287) (lf 4362592287)) (node (lf 6241820749) (lf 1117010363385856086) (lf 6241820749) (lf 6241820749)) (node (lf 3326247) (lf 6272640659568023879692) (lf 3326247) (lf 3326247))) (node (node (lf 1302679) (lf 13690830888) (lf 1302679) (lf 1302679)) (node (lf 8412634141899923931268) (lf 8412724198492798189612) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 1876195) (lf 1130534358286712852) (lf 1876195) (lf 1876195)) (node (lf 3359063) (lf 828753601236353050) (lf 3359063) (lf 3359063)))) (node (node (node (lf 1409359877) (lf 12214951990) (lf 999910180299456586) (lf 1409359877)) (node (lf 90673421238059478307651596) (lf 125358687682646) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 53331750412365) (lf 963886874261880890) (lf 53331750412365) (lf 53331750412365)) (node (lf 1859795) (lf 1130534361910591562) (lf 1859795) (lf 1859795))) (node (node (lf 253963) (lf 94567328596012) (lf 253963) (lf 253963)) (node (lf 65425170161703) (lf 8265042150715703230492) (lf 65425170161703) (lf 65425170161703)) (node (lf 1108007568621101206) (lf 9150548940839411433544) (lf 1108007568621101206) (lf 1108007568621101206)) (node (lf 3260675) (lf 7969849198544423469064) (lf 3260675) (lf 3260675))) (node (node (lf 10256632915856606773254) (lf 116557561413716) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 175926223028272) (lf 123151745499176) (lf 175926223028272) (lf 175926223028272)) (node (lf 6510338079) (lf 137999045009434) (lf 6510338079) (lf 6510338079)) (node (lf 3326257) (lf 999900281742016524) (lf 3326257) (lf 3326257))) (node (node (lf 105563720745104) (lf 11543461932) (lf 105563720745104) (lf 105563720745104)) (node (lf 48933166964745) (lf 1035927976698921014) (lf 48933166964745) (lf 48933166964745)) (node (lf 1108016365720846502) (lf 138001058578458) (lf 1108016365720846502) (lf 1108016365720846502)) (node (lf 3514795) (lf 84667764621338) (lf 3514795) (lf 3514795)))) (node (node (node (lf 73735) (lf 15033171979) (lf 999906875724578884) (lf 73735)) (node (lf 4228243499) (lf 15435907174) (lf 4228243499) (lf 4228243499)) (node (lf 6107619411) (lf 1117015860944044090) (lf 6107619411) (lf 6107619411)) (node (lf 16712130791) (lf 5534689829625983565832) (lf 16712130791) (lf 16712130791))) (node (node (lf 1433735) (lf 1008906381149601846) (lf 1433735) (lf 1433735)) (node (lf 135802505322647) (lf 8486466129995403804700) (lf 135802505322647) (lf 135802505322647)) (node (lf 136903762043093) (lf 963882477557563468) (lf 136903762043093) (lf 136903762043093)) (node (lf 3260685) (lf 999873890375827464) (lf 3260685) (lf 3260685))) (node (node (lf 50031738724379) (lf 7114276875) (lf 50031738724379) (lf 50031738724379)) (node (lf 13624713411) (lf 1035922479140782124) (lf 13624713411) (lf 13624713411)) (node (lf 12986944728738600517712) (lf 1130496974085505032) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 3408193) (lf 882786895523250196) (lf 3408193) (lf 3408193))) (node (node (lf 11476983971) (lf 12214681654) (lf 11476983971) (lf 11476983971)) (node (lf 58829979607107) (lf 8265042165009354391606) (lf 58829979607107) (lf 58829979607107)) (node (lf 58830516477995) (lf 137999850012710) (lf 58830516477995) (lf 58830516477995)) (node (lf 3506539) (lf 91264834388006) (lf 3506539) (lf 3506539)))) (node (node (node (lf 109960357789828) (lf 85765799510027) (lf 8781650096957661364312) (lf 109960357789828)) (node (lf 1450033) (lf 774704903854850076) (lf 1450033) (lf 1450033)) (node (lf 102762974726248130400518164) (lf 918839884214009920) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 141303956054201) (lf 7969669054559328321544) (lf 141303956054201) (lf 141303956054201))) (node (node (lf 1187977) (lf 7114014731) (lf 1187977) (lf 1187977)) (node (lf 32439015923739) (lf 94564040146984) (lf 32439015923739) (lf 32439015923739)) (node (lf 52232909905947) (lf 9150548947436481200212) (lf 52232909905947) (lf 52232909905947)) (node (lf 3227927) (lf 7969660049559096819724) (lf 3227927) (lf 3227927))) (node (node (lf 10537361549) (lf 105563585773596) (lf 10537361549) (lf 10537361549)) (node (lf 97926681115943860034904068) (lf 7822338316140471222316) (lf 97926681115943860034904068) (lf 97926681115943860034904068)) (node (lf 6778806339) (lf 1130500272888872972) (lf 6778806339) (lf 6778806339)) (node (lf 3162443) (lf 828755799991205910) (lf 3162443) (lf 3162443))) (node (node (lf 88859811084653856798556166) (lf 12885639232) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 51132458639373) (lf 1035927976699183158) (lf 51132458639373) (lf 51132458639373)) (node (lf 15906676941) (lf 138000521101360) (lf 15906676941) (lf 15906676941)) (node (lf 3449251) (lf 855785096081817648) (lf 3449251) (lf 3449251)))))) (node (node (node (node (node (lf 286725) (lf 3219847) (lf 972878686393663536) (lf 286725)) (node (lf 819750800901554310) (lf 136352327729216) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 130305886871749) (lf 8486529194683838267446) (lf 130305886871749) (lf 130305886871749)) (node (lf 7449960527) (lf 138002266783818) (lf 7449960527) (lf 7449960527))) (node (node (lf 221195) (lf 954848892238331932) (lf 221195) (lf 221195)) (node (lf 91880723694654925561987088) (lf 819740897981153308) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (node (lf 121510599237829) (lf 9150539929242110165056) (lf 121510599237829) (lf 121510599237829)) (node (lf 892989) (lf 8191047997842755108872) (lf 892989) (lf 892989))) (node (node (lf 1812111379) (lf 105559156588555) (lf 1812111379) (lf 1812111379)) (node (lf 11584834533905444192282) (lf 918834384642424872) (lf 11584834533905444192282) (lf 11584834533905444192282)) (node (lf 12765570287955624935450) (lf 1117009263874228308) (lf 12765570287955624935450) (lf 12765570287955624935450)) (node (lf 3195163) (lf 6125012663782550487052) (lf 3195163) (lf 3195163))) (node (node (lf 14832345237) (lf 10469720092) (lf 14832345237) (lf 14832345237)) (node (lf 125908377182403) (lf 918828889097732140) (lf 125908377182403) (lf 125908377182403)) (node (lf 15504007363) (lf 1130525561656688652) (lf 15504007363) (lf 15504007363)) (node (lf 3457357) (lf 101165136740374) (lf 3457357) (lf 3457357)))) (node (node (node (lf 1335431) (lf 9060024331) (lf 972881985465417790) (lf 1335431)) (node (lf 90068884532267569981440010) (lf 13691076684) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 7449747535) (lf 1026930672914726970) (lf 7449747535) (lf 7449747535)) (node (lf 811091) (lf 138001863278660) (lf 811091) (lf 811091))) (node (node (lf 112711552835717) (lf 9328607272) (lf 112711552835717) (lf 112711552835717)) (node (lf 12282388643) (lf 85769020981276) (lf 12282388643) (lf 12282388643)) (node (lf 122610110882003) (lf 8486421118188385828936) (lf 122610110882003) (lf 122610110882003)) (node (lf 210014103650366) (lf 855785093397463048) (lf 210014103650366) (lf 210014103650366))) (node (node (lf 10182981046450943836164) (lf 1117002668079775816) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 106115691372719) (lf 1008916274136809512) (lf 106115691372719) (lf 106115691372719)) (node (lf 15101304989) (lf 1035951066443415642) (lf 15101304989) (lf 15101304989)) (node (lf 3244331) (lf 7010528436916257636364) (lf 3244331) (lf 3244331))) (node (node (lf 14966579355) (lf 15301640232) (lf 14966579355) (lf 14966579355)) (node (lf 98530627489893313900199942) (lf 1035922479409578028) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 1892455) (lf 138001058545686) (lf 1892455) (lf 1892455)) (node (lf 3359067) (lf 7969759136447480545306) (lf 3359067) (lf 3359067)))) (node (node (node (lf 9463472261) (lf 12885426187) (lf 1071975470918910040) (lf 9463472261)) (node (lf 11611234445) (lf 15301640282) (lf 11611234445) (lf 11611234445)) (node (lf 53331750363153) (lf 1117009263874179130) (lf 53331750363153) (lf 53331750363153)) (node (lf 958565) (lf 1130534363252768862) (lf 958565) (lf 958565))) (node (node (lf 647215) (lf 954857688331354156) (lf 647215) (lf 647215)) (node (lf 11437512784544503480342) (lf 8412634117704157593628) (lf 11437512784544503480342) (lf 11437512784544503480342)) (node (lf 66526426882133) (lf 8412724213885960978504) (lf 66526426882133) (lf 66526426882133)) (node (lf 3547567) (lf 8191237149027105013768) (lf 3547567) (lf 3547567))) (node (node (lf 118209782145171) (lf 117656804606038) (lf 118209782145171) (lf 118209782145171)) (node (lf 12953575601) (lf 819749694074175532) (lf 12953575601) (lf 12953575601)) (node (lf 123710025162959) (lf 16845283398) (lf 123710025162959) (lf 123710025162959)) (node (lf 3359035) (lf 675621312663830548) (lf 3359035) (lf 3359035))) (node (node (lf 123158188490896) (lf 136350985551916) (lf 123158188490896) (lf 123158188490896)) (node (lf 12101460473106039078920) (lf 7822284278442500816950) (lf 12101460473106039078920) (lf 12101460473106039078920)) (node (lf 16711999689) (lf 137999044706330) (lf 16711999689) (lf 16711999689)) (node (lf 3506533) (lf 882806693175001126) (lf 3506533) (lf 3506533)))) (node (node (node (lf 1237127) (lf 15435874315) (lf 111056043720774) (lf 1237127)) (node (lf 11879702699) (lf 864776894657396764) (lf 11879702699) (lf 11879702699)) (node (lf 14430134467) (lf 136347495776314) (lf 14430134467) (lf 14430134467)) (node (lf 16577650871) (lf 7231790284410349322248) (lf 16577650871) (lf 16577650871))) (node (node (lf 7600842271574581133446) (lf 105557411708939) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 9076653869361651826838) (lf 85769021243420) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 136904298930389) (lf 1117004865827717196) (lf 136904298930389) (lf 136904298930389)) (node (lf 3244303) (lf 5534689831825006821388) (lf 3244303) (lf 3244303))) (node (node (lf 85232590957989897410068490) (lf 123154631311456) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 1017928978064244931) (lf 8265006130714777223212) (lf 1017928978064244931) (lf 1017928978064244931)) (node (lf 123710025212121) (lf 137997836664840) (lf 123710025212121) (lf 123710025212121)) (node (lf 3547567) (lf 1071938082557181972) (lf 3547567) (lf 3547567))) (node (node (lf 1417379) (lf 14227767354) (lf 1417379) (lf 1417379)) (node (lf 113813212455107) (lf 7822338321638029361206) (lf 113813212455107) (lf 113813212455107)) (node (lf 13355938164155175485482) (lf 1130507971483648042) (lf 13355938164155175485482) (lf 13355938164155175485482)) (node (lf 3285391) (lf 8191327237512327004198) (lf 3285391) (lf 3285391))))) (node (node (node (node (lf 548875) (lf 3441021) (lf 882802288686039088) (lf 548875)) (node (lf 8486322024707295297670) (lf 13422510152) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 121509793800333) (lf 918839882200645690) (lf 121509793800333) (lf 121509793800333)) (node (lf 16040911055) (lf 138003608961118) (lf 16040911055) (lf 16040911055))) (node (node (lf 1269899) (lf 85771235835932) (lf 1269899) (lf 1269899)) (node (lf 106114751783085) (lf 819740900128636956) (lf 106114751783085) (lf 106114751783085)) (node (lf 990910679573217476) (lf 105560230543424) (lf 990910679573217476) (lf 990910679573217476)) (node (lf 2056429) (lf 747672310303211528) (lf 2056429) (lf 2056429))) (node (node (lf 10134659219) (lf 918844284206678088) (lf 10134659219) (lf 10134659219)) (node (lf 4362575917) (lf 105557411708968) (lf 4362575917) (lf 4362575917)) (node (lf 6510321755) (lf 9150593983432754987092) (lf 6510321755) (lf 6510321755)) (node (lf 3375389) (lf 7010456379322219577356) (lf 3375389) (lf 3375389))) (node (node (lf 2080595991) (lf 10469851164) (lf 2080595991) (lf 2080595991)) (node (lf 125908377215173) (lf 954857686116761644) (lf 125908377215173) (lf 125908377215173)) (node (lf 59930162520133) (lf 1130496974890811412) (lf 59930162520133) (lf 59930162520133)) (node (lf 3244369) (lf 882787995034877974) (lf 3244369) (lf 3244369)))) (node (node (node (lf 1597579) (lf 10470088732) (lf 107764488208452) (lf 1597579)) (node (lf 95668988559498) (lf 123159530176596) (lf 95668988559498) (lf 95668988559498)) (node (lf 6375989319) (lf 954875276826345530) (lf 6375989319) (lf 6375989319)) (node (lf 2056439) (lf 138002265882694) (lf 2056439) (lf 2056439))) (node (node (lf 7527046280383705464964) (lf 123154362794024) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 1466517) (lf 864776896402423836) (lf 1466517) (lf 1466517)) (node (lf 135804250415255) (lf 8265096218100487585864) (lf 135804250415255) (lf 135804250415255)) (node (lf 2105569) (lf 101164197216264) (lf 2105569) (lf 2105569))) (node (node (lf 14295408787) (lf 1008918476045942860) (lf 14295408787) (lf 14295408787)) (node (lf 105565935550622) (lf 112156226453544) (lf 105565935550622) (lf 105565935550622)) (node (lf 1008927826794610844) (lf 125351439925338) (lf 1008927826794610844) (lf 1008927826794610844)) (node (lf 3391789) (lf 8781415867995595816972) (lf 3391789) (lf 3391789))) (node (node (lf 12953313437) (lf 100067101294636) (lf 12953313437) (lf 12953313437)) (node (lf 98531217821735768159698950) (lf 900819985864540214) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 13208400242012121219142) (lf 137998776270870) (lf 13208400242012121219142) (lf 13208400242012121219142)) (node (lf 3539291) (lf 909828290133966874) (lf 3539291) (lf 3539291)))) (node (node (node (lf 10000375941) (lf 14228185172) (lf 7969876249829001691198) (lf 10000375941)) (node (lf 1062946280693907596) (lf 125359358771296) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 12396644407632502292496) (lf 125351037190202) (lf 12396644407632502292496) (lf 12396644407632502292496)) (node (lf 8121147479) (lf 6493884492663606050824) (lf 8121147479) (lf 8121147479))) (node (node (lf 1302673) (lf 100059450884107) (lf 1302673) (lf 1302673)) (node (lf 105015777091735) (lf 954848888949997596) (lf 105015777091735) (lf 105015777091735)) (node (lf 53332287332425) (lf 954875277229064268) (lf 53332287332425) (lf 53332287332425)) (node (lf 3227913) (lf 972852292208869384) (lf 3227913) (lf 3227913))) (node (node (lf 963870385950048390) (lf 117657073172566) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 17248559289) (lf 819749697295401004) (lf 17248559289) (lf 17248559289)) (node (lf 123160269340830) (lf 138004682154094) (lf 123160269340830) (lf 123160269340830)) (node (lf 3522875) (lf 747678907372978196) (lf 3522875) (lf 3522875))) (node (node (lf 6644097059) (lf 112162400469046) (lf 6644097059) (lf 6644097059)) (node (lf 14564270217) (lf 8412580088802280210486) (lf 14564270217) (lf 14564270217)) (node (lf 2040009) (lf 1130496976098770982) (lf 2040009) (lf 2040009)) (node (lf 3424615) (lf 972878685722574886) (lf 3424615) (lf 3424615)))) (node (node (node (lf 9740061023700435124228) (lf 16644104312) (lf 130849266335814) (lf 9740061023700435124228)) (node (lf 11745452199) (lf 1008892084880736284) (lf 11745452199) (lf 11745452199)) (node (lf 48933972369477) (lf 8486403099391829803072) (lf 48933972369477) (lf 48933972369477)) (node (lf 206716307161204) (lf 7969660047360073564168) (lf 206716307161204) (lf 206716307161204))) (node (node (lf 5435957261) (lf 9060433978) (lf 5435957261) (lf 5435957261)) (node (lf 136902151184567) (lf 1008892085552283676) (lf 136902151184567) (lf 136902151184567)) (node (lf 1008925627905638600) (lf 9150593979034708475980) (lf 1008925627905638600) (lf 1008925627905638600)) (node (lf 3178773) (lf 6493920523659648335884) (lf 3178773) (lf 3178773))) (node (node (lf 86871888846986) (lf 125353654567012) (lf 86871888846986) (lf 86871888846986)) (node (lf 46734412161093) (lf 9150449846254446313516) (lf 46734412161093) (lf 46734412161093)) (node (lf 17248821471) (lf 1130525561388253192) (lf 17248821471) (lf 17248821471)) (node (lf 3162439) (lf 1071938082557263892) (lf 3162439) (lf 3162439))) (node (node (lf 1876141) (lf 15301640250) (lf 1876141) (lf 1876141)) (node (lf 113263322349706) (lf 8412670160794827784246) (lf 113263322349706) (lf 113263322349706)) (node (lf 7315742765) (lf 138000118448170) (lf 7315742765) (lf 7315742765)) (node (lf 3359091) (lf 972878685991010346) (lf 3359091) (lf 3359091))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3359103) (lf 972874282441424944) (lf 77978150488493595035746308)) (node (lf 58827026571307) (lf 13422641224) (lf 58827026571307) (lf 58827026571307)) (node (lf 1062962225558880396) (lf 1008911876090232890) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 2105583) (lf 909831586185822270) (lf 2105583) (lf 2105583))) (node (node (lf 24740957921293) (lf 85771235967004) (lf 24740957921293) (lf 24740957921293)) (node (lf 12953460881) (lf 864776894657544220) (lf 12953460881) (lf 12953460881)) (node (lf 990910679573102740) (lf 1008911876761583680) (lf 990910679573102740) (lf 990910679573102740)) (node (lf 1941725) (lf 7231889363602151653384) (lf 1941725) (lf 1941725))) (node (node (lf 10403111059) (lf 963880280480464968) (lf 10403111059) (lf 10403111059)) (node (lf 35738356244535) (lf 6040272936) (lf 35738356244535) (lf 35738356244535)) (node (lf 6510321749) (lf 1026938369496268886) (lf 6510321749) (lf 6510321749)) (node (lf 3227943) (lf 7969687071156861091852) (lf 3227943) (lf 3227943))) (node (node (lf 6375596055) (lf 475176) (lf 6375596055) (lf 6375596055)) (node (lf 125908377182341) (lf 1026915279752085548) (lf 125908377182341) (lf 125908377182341)) (node (lf 1603345245797105732) (lf 1130514567077117972) (lf 1603345245797105732) (lf 1603345245797105732)) (node (lf 3424597) (lf 972859988790345750) (lf 3424597) (lf 3424597)))) (node (node (node (lf 7158066364012550996100) (lf 11543085067) (lf 118759604551750) (lf 7158066364012550996100)) (node (lf 59926672416811) (lf 136353669906516) (lf 59926672416811) (lf 59926672416811)) (node (lf 16040714443) (lf 1035940071326974010) (lf 16040714443) (lf 16040714443)) (node (lf 2056419) (lf 138004682096710) (lf 2056419) (lf 2056419))) (node (node (lf 253969) (lf 819749693805658123) (lf 253969) (lf 253969)) (node (lf 34638307680295) (lf 864776897476165660) (lf 34638307680295) (lf 34638307680295)) (node (lf 999917878962176150) (lf 963880277460566088) (lf 999917878962176150) (lf 999917878962176150)) (node (lf 3187075) (lf 7231979435594699227144) (lf 3187075) (lf 3187075))) (node (node (lf 14295408773) (lf 1117004867103031372) (lf 14295408773) (lf 14295408773)) (node (lf 1581121) (lf 116554273030184) (lf 1581121) (lf 1581121)) (node (lf 6510338135) (lf 8486529217773582450784) (lf 6510338135) (lf 6510338135)) (node (lf 3211569) (lf 882806691430170636) (lf 3211569) (lf 3211569))) (node (node (lf 15100780689) (lf 112161729380396) (lf 15100780689) (lf 15100780689)) (node (lf 40136939708425) (lf 100061598400566) (lf 40136939708425) (lf 40136939708425)) (node (lf 16577847527) (lf 765696606900404250) (lf 16577847527) (lf 16577847527)) (node (lf 3408225) (lf 7453340374375221149722) (lf 3408225) (lf 3408225)))) (node (node (node (lf 13221666949) (lf 1106010) (lf 909834881834991684) (lf 13221666949)) (node (lf 4228259887) (lf 126459138850916) (lf 4228259887) (lf 4228259887)) (node (lf 5839167571) (lf 1026943867054456890) (lf 5839167571) (lf 5839167571)) (node (lf 974903) (lf 7453115184498247565320) (lf 974903) (lf 974903))) (node (node (lf 1433739) (lf 963870384875814966) (lf 1433739) (lf 1433739)) (node (lf 135802102669463) (lf 963856088204754972) (lf 135802102669463) (lf 135802102669463)) (node (lf 12691792317210438565960) (lf 954875278302806092) (lf 12691792317210438565960) (lf 12691792317210438565960)) (node (lf 3178765) (lf 7969903241739952013320) (lf 3178765) (lf 3178765))) (node (node (lf 32437673631771) (lf 125351037190155) (lf 32437673631771) (lf 32437673631771)) (node (lf 5033746499) (lf 954857684640153644) (lf 5033746499) (lf 5033746499)) (node (lf 1843297) (lf 1130485978969063432) (lf 1843297) (lf 1843297)) (node (lf 3309887) (lf 792714903646765076) (lf 3309887) (lf 3309887))) (node (node (lf 1400995) (lf 123157516910646) (lf 1400995) (lf 1400995)) (node (lf 50032947060803) (lf 7822320307239519846454) (lf 50032947060803) (lf 50032947060803)) (node (lf 59930564976683) (lf 1130511269750145062) (lf 59930564976683) (lf 59930564976683)) (node (lf 3391851) (lf 882796791127900198) (lf 3391851) (lf 3391851)))) (node (node (node (lf 79174032212100) (lf 85771235426332) (lf 8781623067663315697738) (lf 79174032212100)) (node (lf 16040452263) (lf 7379472334386467536924) (lf 16040452263) (lf 16040452263)) (node (lf 102762974726248130400632900) (lf 8265060184905422045248) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 16712130745) (lf 7231799291609604079624) (lf 16712130745) (lf 16712130745))) (node (node (lf 9731940489) (lf 126452897726522) (lf 9731940489) (lf 9731940489)) (node (lf 33539064422427) (lf 864785690750451752) (lf 33539064422427) (lf 33539064422427)) (node (lf 1117015867454554312) (lf 1117004865827848268) (lf 1117015867454554312) (lf 1117015867454554312)) (node (lf 3326229) (lf 666609715362562060) (lf 3326229) (lf 3326229))) (node (node (lf 15944730714125) (lf 94568469331996) (lf 15944730714125) (lf 15944730714125)) (node (lf 55530505150469) (lf 8265042159511796252716) (lf 55530505150469) (lf 55530505150469)) (node (lf 1859683) (lf 1130488178260787212) (lf 1859683) (lf 1859683)) (node (lf 3293511) (lf 8191048005539336503318) (lf 3293511) (lf 3293511))) (node (node (lf 1368103) (lf 109964048269376) (lf 1368103) (lf 1368103)) (node (lf 44535388921869) (lf 9150548930943806783542) (lf 44535388921869) (lf 44535388921869)) (node (lf 1941733) (lf 1130507971886301232) (lf 1941733) (lf 1941733)) (node (lf 3375481) (lf 882798990151155754) (lf 3375481) (lf 3375481))))) (node (node (node (node (lf 1335429) (lf 3473791) (lf 882809992917844030) (lf 1335429)) (node (lf 58827831861283) (lf 13690945612) (lf 58827831861283) (lf 58827831861283)) (node (lf 1695823) (lf 1116998268757737530) (lf 1695823) (lf 1695823)) (node (lf 140753462198448) (lf 972881980969123902) (lf 140753462198448) (lf 140753462198448))) (node (node (lf 81000834017446539126980612) (lf 94560953106443) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 3691405331) (lf 85767947239452) (lf 3691405331) (lf 3691405331)) (node (lf 48934106488855) (lf 9150620994035402981440) (lf 48934106488855) (lf 48934106488855)) (node (lf 7449862207) (lf 7231916385199915925512) (lf 7449862207) (lf 7449862207))) (node (node (lf 14161240211) (lf 1026930675263766600) (lf 14161240211) (lf 14161240211)) (node (lf 34638576148527) (lf 918844280247222312) (lf 34638576148527) (lf 34638576148527)) (node (lf 6241820701) (lf 8412724221582542372950) (lf 6241820701) (lf 6241820701)) (node (lf 3424553) (lf 828753600296828940) (lf 3424553) (lf 3424553))) (node (node (lf 1564831) (lf 14227767336) (lf 1564831) (lf 1564831)) (node (lf 8412670170696942895236) (lf 1008900881645305900) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 15369789637) (lf 1130488178931875862) (lf 15369789637) (lf 15369789637)) (node (lf 3490135) (lf 6494019610548032061466) (lf 3490135) (lf 3490135)))) (node (node (node (lf 4630585349) (lf 1105978) (lf 118759604551760) (lf 4630585349)) (node (lf 11068532865973856059404) (lf 126458199326806) (lf 11068532865973856059404) (lf 11068532865973856059404)) (node (lf 53331750412361) (lf 116554273030202) (lf 53331750412361) (lf 53331750412361)) (node (lf 1859763) (lf 138003205521488) (lf 1859763) (lf 1859763))) (node (node (lf 385035) (lf 864785690750451723) (lf 385035) (lf 385035)) (node (lf 65424633159703) (lf 8412616103305648078876) (lf 65424633159703) (lf 65424633159703)) (node (lf 1108007568553951382) (lf 1008916274136957000) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 3318163) (lf 882780298453483528) (lf 3318163) (lf 3318163))) (node (node (lf 10256777031044682629126) (lf 1008922874092453972) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 175926223011888) (lf 125351037190184) (lf 175926223011888) (lf 175926223011888)) (node (lf 6376087639) (lf 137999850315814) (lf 6376087639) (lf 6376087639)) (node (lf 3359031) (lf 7453340366678639755276) (lf 3359031) (lf 3359031))) (node (node (lf 123155906789520) (lf 123156845821996) (lf 123155906789520) (lf 123155906789520)) (node (lf 48933703852101) (lf 100062672142390) (lf 48933703852101) (lf 48933703852101)) (node (lf 1892581) (lf 1130507970409906202) (lf 1892581) (lf 1892581)) (node (lf 3375461) (lf 828755801064947750) (lf 3375461) (lf 3375461)))) (node (node (node (lf 188423) (lf 15033524320) (lf 1071964470836248644) (lf 188423)) (node (lf 7449468971) (lf 136354877866086) (lf 7449468971) (lf 7449468971)) (node (lf 6107586579) (lf 1035953265466703930) (lf 6107586579) (lf 6107586579)) (node (lf 16712130775) (lf 6124985639985762959368) (lf 16712130775) (lf 16712130775))) (node (node (lf 1695879) (lf 1008906381418037302) (lf 1695879) (lf 1695879)) (node (lf 7010591510958326464662) (lf 963856089278496796) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 123709622509769) (lf 1008918473160212556) (lf 123709622509769) (lf 123709622509769)) (node (lf 3293453) (lf 1071931485487497224) (lf 3293453) (lf 3293453))) (node (node (lf 50031738740763) (lf 9329000538) (lf 50031738740763) (lf 50031738740763)) (node (lf 14161584323) (lf 94565114003500) (lf 14161584323) (lf 14161584323)) (node (lf 1585320401457348696) (lf 1130500272620437512) (lf 1585320401457348696) (lf 1585320401457348696)) (node (lf 3440961) (lf 882786896194338836) (lf 3440961) (lf 3440961))) (node (node (lf 12013854883) (lf 136351656640566) (lf 12013854883) (lf 12013854883)) (node (lf 99739700883462732043010058) (lf 8412616117599299239990) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 13355938164705535475786) (lf 1130525563401519142) (lf 13355938164705535475786) (lf 13355938164705535475786)) (node (lf 3539307) (lf 972868784883286054) (lf 3539307) (lf 3539307)))) (node (node (node (lf 109960827576454) (lf 864776894657298443) (lf 109960827576454) (lf 109960827576454)) (node (lf 26941189365801) (lf 8264916049926136627228) (lf 26941189365801) (lf 26941189365801)) (node (lf 119311307530437) (lf 9150503900445091135552) (lf 119311307530437) (lf 119311307530437)) (node (lf 16711884985) (lf 8191029983444245594120) (lf 16711884985) (lf 16711884985))) (node (node (lf 11879456905) (lf 9329000506) (lf 11879456905) (lf 11879456905)) (node (lf 11584834534455804051498) (lf 94565113888808) (lf 11584834534455804051498) (lf 11584834534455804051498)) (node (lf 52232909840411) (lf 1008922871206723668) (lf 52232909840411) (lf 52232909840411)) (node (lf 3277079) (lf 8191020978444014092300) (lf 3277079) (lf 3277079))) (node (node (lf 14832345243) (lf 109961632350236) (lf 14832345243) (lf 14832345243)) (node (lf 112713432342723) (lf 918828888023990316) (lf 112713432342723) (lf 112713432342723)) (node (lf 7181492323) (lf 1130507969470382092) (lf 7181492323) (lf 7181492323)) (node (lf 3195211) (lf 7453250300183650320406) (lf 3195211) (lf 3195211))) (node (node (lf 88859811120685952419553286) (lf 123158187999296) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 100344827939109294114947140) (lf 100062672404534) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 15906676909) (lf 1130525564072607792) (lf 15906676909) (lf 15906676909)) (node (lf 3473785) (lf 882806693846089776) (lf 3473785) (lf 3473785)))))))
set_option maxRecDepth 524288 in
private def p36195 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xf928ccc089046a03b48cc51b78dfa04f28dac103021245846dc51b380de001409e51b1883e0a2a8d7c68f0d1a187a8d6c04900ed468e8d180c8a3571fd437e51a980d201da8d3c6fd234b1fd437351a38dd24686870813c85170324375828b0e771afc39d519fa33a372c0cb8d9ea33b063c0c98db0a33700241d4519984b2452402f80631b55465e04380891b71465607a80f11ad5353e04681851a9d1be640286f8a32703248a2d1450d9546462508144a31f09d403482cd040d1c2e3f3870aa31b0d048c5c2cd0659461e15a83372305461612a80610192452437383370d760cb438b82b503f5087e0cf821ea2ff0ad41965173831e04f257dc27505c9087e8c382b522fe087c1248e01230a35c4078805d048e37cc129917315f60cc40de8275030a37846ce8211132600f438a86b70d9601ba8c4c17d22c9461e57d832ca30b45fc028806522e601da8c1c28721d607ea8c0c8050e2945fe10f917da2ce45e28bdc8070e0d45e63479177849e45d6048827122e145ce10f868f0196033c0688331052603e4127917183ae08ba8b7c8050edd45b621180630326032437186e70d6e1aec3c58773089614cc1d3516b8e0e45a640386e4a2cf067c1358e11868e0cc210fc21f1c214596047816e960318ec317806700d20b945805163819e0a628b0c1a52265456e087814aa2ab0184108813d03f6453e37f87e70e31450609e806f21f31be440286ca843f435406e821ea1ab4544175819f0661087e8a882cd1bc2087c87d8df301a209ac70082351b12014403b8d710422265c10d89aa95ff201c378421f833e435470882eb16020cd410f80d115fd43560cf8331043e034406e8aff84ea09ac6f091411c012bee1a18e10913f20643f7489d81264352197c6bf0e35087e31c862f15fa455410f81ad1c8e14fc25f8afa843f2bfc57a88a121f237cc10e821f065e27042f5857b1136227444f8afd229e0c548ad832d06620ad4068827504d6378470081fb0e2e1aec3739161019203b40788d891ae2011c03b516197520f6c35385df22bf206c8aec80d0fad456e708833715fe2bd445090f91be6087444d889f229e0d047009143a286390a8acc2cf0295455e38d80c90d7e1baa8a7d14f1b9a063c6d991559c22454e167915186860cb28a7c18d017a02dc047816f02e605ec0ba817d020636746c480410136453636d86bb0de604928a5c08f2295264e0e581fa865f0cbc5808992a297045c0b95149850e451e0648735228b2014371514381ea0a1c39a86b70dc603242118e369a9f013c0554ba9885e38da580c0db01ba0cd24c9cba9065e44fc6a78315132609d41358de11c0245048458b00a28308448a08d7093270cbc89f832d228235c44c98e110682380410891391bc145060258076a27f033c89ec0d1066944ee0348275227307541034ba9865e0cb41788e10865f2ea4197867f1c214486034827503aa08225d4c9c7065e130418a86c38c961a8c844907e865f0cbc5d486c317552ea6346862f22411b0e19785cb1c8a2dec2df8ba90ca615fc89c881d0d861f3c2d783b91c8544e618a86a2a26b1a4431c9134a26f03f403b5135871e123a899c08f02e50cbe18a832ea117192c84546c9a11219ba197c64b0d910cb619780e106591b2635188170d921fdc6a7866ea26309e4309912f81c60cc2896c3890e8b14a424746c78d8e1d120f0c4dd0d01077e0ef81e10c851b163628800a2571fdc36488172253192c352512785420aca892c6612241448e33086a922430bb4340511fa1ae00da88ec6c90eb5446e3ad86c9102e445288cc1d700a207d288bc46109ba444288ac6570d49444e230852b222304d4248473f90321cfa887c55d0f2a20343db510d8bf21a623f9c7f30c591e5e3fe8796a2171eb43de874c8f4f20643d351098f4e20643fb51078a0a18b43d587fd0fe5441625287930f3b20643ce5103852e0a44073510184de08a287fc7fb0ffa1ee287ec65706360b0a87dc09121f3075c87bc271045143d603280ff00ed43be34a852321dd43ce03283cf00f943c634a852521df07040df819f06a143b614490eb8e2a201439a50e9819e034c2a850e781a6038c0df50e580ca03f403c40018012001400084230772127c1d3813f21c71dd4870c7e70dfd437e0d08550a1bb036406f8036a1b7191c2cc90d98d161f0c3fe880ea1af07640ed8642a1ab10d41f750d38cbe152a868c67f09ed433e07e819d0379433621c80e6a197149420c50c983421532863c421089d431607e819d037d430e07e90c180ca01da85fc0fd00ca0f2c03c50bd821e04e285dc5250839071e06680db038507060e380cf038142e63008698a16f019407f807aa16b0194859c3cd00f542c63b784bd900a1e2a25bc4bd0c6612da857cd6909fe35ba2a7c1a1037a06fc35985690d31152e2a780e30a9542b63458339101620343ae50ab83e607ac01b50a98c72429e2968698a14b144c1ec85ed2147140c34587a72143206440445e38bda0f642f1509f8c8a19bc2c9909d8ff21f0640687c0a13708ec84cc68b0e621fb440850978c72425630090938a4a1a62848c51307b21422847c50f0a094236322864b0b7a180c845c66f0d4642263fb90879032205a0b6c11f02d9421632284d50ce519c632286510ce1420e2318465006d420614e831706120bfa83fc6450cd9) (ReplayFast.packedGroup 6 0x822951c0e301c246ce2dc8612a28301748d987b10e3607ec0088007228146ce02e86d30e0246ca5d4c433175146968d281fea5430c645db529f8d3e37ca8fcd2731bce038c07080d50d221a3c92e86191c46176c70c83eb23f20fba94ec32311cd4a6e06486e3100a1cd41465299866e4a5e1188298a52b10bc6d552939bee0aec6d2529184d6488a384c109031e022417d82bb02c249b48d58708a2d3005c06491690d714a3e08782b2a51b1ec4394528b9bc64a260489170a50f072c943832505f61a7c30c8dcca50f1d4c3ab87f50f621c5c37582010192169c2198ba904da184a940d2811b9949ce0eb9272a50b2014941c78b08a14a0617d8df2a4ff1d643bc527d811a091411551dda3ba032293dc6e5019145ae17d80c922d6058293cc6f1024949de6f182fb1bed49d6048924aa4e70244934518f83aa463a938c05d01d6026c038926fa4121b6a936c1090279363617d82208ff7143c22e85330a091c8603491388e3f0694109c26b066107de044822082df26ac25c8d8d02de49b48a5808f0c7618bc347819b22664624012917d05c60ba40fb924b049e09f41a582690412170c10987210e3e1d9c3fe88030ebe1b24650926b18cd1b2632286c882df363404784b90c761fec0cd816f02f60acc1768a60a4db452c31d862f006207548b082e8a45b0c3c140833e8ff719146c6808f0972066c0b7817b24921b243fd87fd0ebe48b44f9924f140a0c2c19d522d96be48b45b68309067549ae1848319067149a6133822ea4cf206c3a4c80d0e9149960d282750661496e0328049226d49363c887590dc13636926925b1b19498e39492618f621b7a92fc0f31b8d497607d82490531496e1588dbca4b3023407d824923c1495e8b38dbaa49b36f492692559ab2494e02590c2a49b493469e84b913560bb44f98a0514c20c641848dbf059a36d410883390d92494691d875ea49f27cc18c8a04a49b048c92484b8a4970774137822ea49318ec17582b2a48f36c434f8db2a48b09a410352438cde490634587f9101a202a8a2c0c9228a01c225cc9f309720c8c4ee523f819e036c8d6522f8d2218e491746c58d8a1e6a89cc269227148c687f855ea15f0d0419644b993e612e44ee46c98c9619ba25cc4b9140a1b249184d438c7642ba364c65705e20d0c6a18dbf011e2984525819b02de06e452985350d9244a291ec81b0f5320343d452318c7648c470144b98612277414e83010e9e1d9c4118337065a380c91b813b05e64454298862f0c72292c29a853f14a6290427084b8a4771ff43fd52398dd6032291bcdbf229636a291ac1230565369e6d39233a29636f23cac80d0f2948c615991b11b79489e1178de697a70cdc5e99226a45f1364248522d96be0c645b6522b9b9a48a634f8dcaa38b01844c981fb238a36e288ec3411b792f4e191831917a51d1e19c911d0e8d489e18d8bbea44b195429b86a4a443023c9105223834a0cd2910c22d045600c40709132a43f066c8c4514b8346452a90bc08f242d4876047803b007a35fc6c99217822206040b851c9853a0c8c18051a181f2353a378c6f1100e1b32857d1b105652c066dc85db1b8901f603e921691371a3c30f407da34209e490e889b1ba608446b0804b00f922868578d58913743ec0cf862f0c7609e419a91a1243a0b948a59197236a0cc419b8b0115ea2bf4450889b243e184c07385a701d206d40dd91c914c615442a0815d1b95487e20f84370872150c8a480f51c8238e427f8dc68a87057c2a18dcaa43b09e40cf833523422c0487d82db0b72184c104841f087200c48b09197233e0cd416d8331066e369c02f8de51c16094c07a828aa36b094c12a8dcea323017c6f88deb236a065c8c8521b885e376290cc1a9059e0cd28d8c11122c101f6032807700fa034c2e28612a343485c8c2c27921a9456603381a922b143b68d886128e3309e412a80610396461420f86130b4e43b48e14609a3420184374871901921824100521784fa46ba901c22321e703248b487248d77012c87946b780c2096406486e70d761c5c37186b70e6a480a90ac09104e208ac117823103924612901d2031325484e0e585ab040148468d28992a41f1fd438b520d827a368a905c0f101da3542904c7f50d9d47ce030821123e5481e2ed8ddaa40b03dc03b5203856a0cb419b828ca403017c06491a7028947fe24c84a10aaa377a8fec0f5019147ee40c8746a3f30d7420e51f781c60cd28fac04921c947ce01e806ea3e318ec317819f21aa0b9419a51ef9bb616ac71751ed900e1b628a3d147051147ae15a8992a3d336d42d58dc2a14318b434590a10fdd1c8e37187230192057c11351e78d4a479634590a1102d478e84387be913f164c316889f0f7d478602880aaa3bf201c39251a5a34a1c5a8eec6e3100a1b5a8edc053015d476634880470092062a8cdc42d086238ba360c77901921b0437646bf8e2a1c6c35b86bf0d961ddc8cd51d78d76475637380c8a3a7032437186e70d6e1aec36587732337466c03951d186aa03241d486e7239f1fd43b951c98352452c1988335066e0ad414687350d6e1b8c38a80c903fe47228e6c2470455472e03080631bb147260af8db4a38f10d42aa51c5839208ba8a9d1531c1d470e0e581fca38306140de51bf86ae12841d751bd806208ba8ddc271045d46e62ed835709fe)) (q (ReplayFast.packedGroup 6 0x4b1c0c6805d1b3647847118de704be032407180e101b6035489cc3ef259e0d747094d9ba58e47848fc819b0dd649d48cb818d01b6017418a92a901921b94403870725aa06740d092471b36497c0b08107021244e46c5525f8dd649d40cd928105f64982923d19724be059c0849246a4bf4a0417d925e9b3705d40cd86eb24ea465c963818d00ba478495480c925aa06840ce86e5100e1c1c8fc815d25ce4ba492c8d9b0d3e3622974c09502ee366c34f8d9ca5cf036c37591f9033a0c5489c52e5a4be37ca89cc63b0c5e44e415882e2a5ab4b1c8f086eb0336038c07080db01aa4b541f792cf06ba3702971c48b09ed4b861f8844aa5bf169c96ec20d05320ad419b8324a533017406486e90fce1d5437387f50ee61b944038725076e0d541d485a7041208340e482b504424a6419252db803e08226cdcdb11b36361c084817702c14b660e981d10bea428296bc4a11b594b56375927503364b4e0b78b011b994b462ed83e4a553097495452cf8dce1fd43b98353006a01741db92a507514b2615a8206a58f4784962c4310846390a95dc3ef1bd94a9e0d0819f1c414a8e8c68e0ea52b48243c7529386264282943c25d05f6004c00a816707ba089a8e9c05d23a549860d0925f8d3e37c292ec4a1240146de3fa91b6a44f466c71b84291c79486e71081ab1b51480e37180c8a3f346bc8f0d2a30dd5466695682571bcd1bae0ce86eaa2af465c6dc81cb1511450e30c8dbaa1e70eec2284bad975a098c1328dd4975b37841308e22965f16ac9534701857a0adc85046eb8e02038406a86eb22e2368a544d15703f91bae38081a11b624a546d08a890336367c043818d01c6038402e825b165e36cc30985a7175a07f438d87b10dd603240798dae975b084430c8da4965f1c040d08db101c21a7c8f88da896070c6c0fd4a8981c203540e481cb045e368a380c63b0c5e04ec90d8b2f23320c5415d82e9151243cc58181a105762eb408482bb04c2038c07080d500ba272417d870103fe07ec2d381c90c2608bc94f4701831a1c6c3d88701028a14dc29f8bcb03662fe25d6ce0f1bfe0d2c5e5926117592c0e90d8b2f23320aec09d863b0c5e0c541748a8921e6098402e80f123c2450c0d08e47010e09848fc8df105f62c0a8fcc18d01c6038406a822f045600d411883ef229210b471d514380ba098415d8a8901e2478487980870336063407080d513921a7c8a19281046208aa8f0c0e301c2184c2d391c5a1d607fa879c2610336038406a92bd238a1c5440287350d3e373430c8dbb01e20a32544c2bb04c2066c0c680e300ba084454492bd1b7a36ec1a5927324be234c9438db89513084415d81a1151243cc707834b1bfd2a2607089c905f64a2c8f0834b1796057429a8a8903622f328f0d2731bc9466690d813b033603840d092c5259236fc04391990422380c6fb834b23f146660cd92c91b7e486c913813b0c7618bc17480e103424b14597805d258e380c8cc91e11c46186494980f1240547860cd8dbf010e489c09d818d01c20174131843323c24a4c96881fd0e361ec4375877701924b3c0758e191afe13fc93e8c8f0bb6379a8f0c26300ba03c494d5199833636fc0439227031a033c07080d500ba06bc1a5929301e209549018e2308664524118822b1bce46648f08d7ea407095407180e10c26169c0fe90eba1d60a32597c13b0336038495d81a1165e47c46df4b2f810e4aec19b921b027603849628b2f042247c48fcc18d019e038402e92271bee0a64939925d0c3247e41188de71afe388c12d80eb0866480a597c0e102764aec962921b01c60354348863b0c5e1a3c96482e9258e4b4c12a825b2526379c117927d006a35fc1f78e1d083238641fb84ff165d4b4e9138087031a038c070805d1c3a03cc21280c90dce1fd438b81fd0b4e184c71192d18b563852967c0e301aa0fbc70a8353094210bc1d752cd826a1252965c80d0fe218b2963d227031a017496592c703f54b2e07180e101aa1a44347825504b637dc6f3822f24fa00d46bf83ef1c3a106470c83f7160d4b2609d80e123e14b1e38d87b10e0249b2962d1f11c414aee90d813b0c7618bc18a82e925754986043826101c2035402e82fb02ba37c4117822b24fa07241188d8703f603ac01d809b24c21c6a961c319160543ce0438261031a033c070805d042237fc14c927324ba18641188df11b0e391c72081cb05f603ac21390f304414b060e582fb0462088295fc55708a14af60d08dcaa5770aec95cc3191391486e09d819b01c6038406a863b0c5e18e46da91f103420ba46ea8ddf24364a8427f8ddb07de376425f8035094208bc6e782fb176b0c6c5da52a186364a8290dc1a11bbe486c070813b23e2375431d862f05d2066c6da8087031a038c06a805d2572373c117822b006a08c41f78ddb09fe2f2c14a8dd101e2095c1454bcb97960c8c60a52b98342377c070813b23e237540cd8db50c5e18e417d92b9182a14fc25f8c12a573038409d91f11baa09740d08ddf243606bc95c8dd10696374a95cc19b1b6a021c0c680cf01aa0174078828b046208d48f08d78a56f0bec19252b581c603842e186128e73482439c5193a32601d2913c0e101aa07240e59226a56712642ab854aa563169c30952afa4e637ca956c25d04a637da955c5db1c754aa61328df2a54f0edc1d452a58b4e) (q (ReplayFast.packedGroup 6 0x4bae07880eb01e637bc6fe927d1b0938ae01184f90d3e38aa953c03b013d38ae04991711be513e627f80231752064c0438e3d1c564bac6f684f91c3209d413592a7262113e627f802309f14bfe24c8150a5d738ac01184ff25d54a9e07892fe9c57008c27f8e3d251237b412f8ba90326021c02e92a7019203c46fd91671c554a9e01184ff1c7a4a246f6825f03261bac02e86e70fea1bf438b84f91c320cd419882b51a9a4a9c6ed53119bb637ec976c2110d6d4bae71e82711c571a7c70c4d4d80ba264c1088e07068237ea27cc69f1c79008e27c8023012610dc1f583ef1c6a0fc41a9835d1c5600fc1db8e41010e017407984230e020944136827704f237fc6ef8e21042206449754701884603cc30985a7089a42c4987402389f238ec27d85011a9a008c043805d1c8203cc21092ed04a209b413b827904e637fc6ef8e211be208440e5819101921b9437388070fea1c9438b9147044e264c11b82330bba1c02976c4f91c8203cc375805d25da4a246f89311018606448ce8e21066a0cc48b382b505b60cdc6ff8ddf262b084487553118c26169c27c8e3b0dd64c547108335262238d4982c42100ba0d5c98253158c26169c21080f3010e017412e80c90dca1b9c40387f50e0e1c943b992871c6a4c3e02e930587760ea2976c4f91c76390406c80d31c6a4c3c71091711be24bb4982919ca1d743ac4c952ed8dd60cc41dd84f91c7603cc011808700ba4bb41298dff26270d0470752ed88424bb2988c2b51c761084079808700ba1dcc3ba87f50fce1b9c37f80c904b6377c953c2db24da4a9a987c4f91c6a0eec06980d9084203cc011808700ba06448b88df104ba4bb606486e30dca2014403878b0e4a11341f883d907e60fdc1128e2b1b0e476e11891daa2db03c40758d7ca2ab08cc85044f9a2aa09e412880e501ae13fc27c8e151c3238741f583ef07e20d4c97744f9a2aa09dc136825101ca035c27c84fd09fe064c011808700ba45b497683eb07de0fc41a9835d261e37746fe8e311c4e0844078842f007e0edc975d2eb01914c3e0c9808700ba03cc21292ef0192389437183c1261b20143c5844ca6170edc8e9530983964c061088a88a5db01746a48e391bf6376c0798425039608440648a890dc61b943738805100e1fd439a87250e2e0a2411381fb0bde08cc2bf8700a2db455413980dd22d9455637586910d1e4c248aa809325d94bee1dd92bb876e389a8aad3090c264aec98084ff0326386497d92a70212459c3758335056a37ec2dc82531bb6072c8aa5309a5764c0427f8193010e1bac20f84371c5e386497d8e39066a4a9c07982b502121284900825325fd4c0627f8193010e1bac98086132612024c1f592f907de0fc46f78de71bd600a41a9833122064bbc6f185b923694c263758e191c7237b419880f3084a0244925822b1bb60a546fd821124294c0606c843722e237b297fd1671bf54aee37586910d1e4aec049843725db0fac1f7802925fd4aee95d825d260213fc0c98023010e01749538e39021203cc21280c90dc61b943738805100e1fd43c587070e4a1dcc0b0930b1c72109407980d901be034c71783bb254a4bb411052bb89fe4bcc95d8093086e00a41f7530180ce008c37586910d1e4aec12e930109fe064c043805d1c7203cc21280c90dc61b9c40287f50f161dcc984930b8c26169c717842501e601741dd84510a660eb2984c08709fe38e4079819300ba109406486e70fea1dcc37288070e4a1c1c37188050f16019c37580d901a638bc1dd92a504424bb40b0810300264c1e1d3930389320532952c05d039200540e583a9254a376a976c1750d221a3c11892ed015602c40298412a5db38e42128d83013214d422552bb89fe4bcc97c916da5da37aa011c02322da09e49818e20a2db4c0c71090d51c1d028e01480e68047008c04392bb012610dc1f583ef07e20d4c051825104f238748b68e1481471a3c95d8093086e0fac34883ef06ba10740108029006a1bac30980e701464bde2df81f4a577008c27f8e1904f24354703402389fe0bec97b8027004600a406e80df045e4aea982d2191c1d4c0e17d92f11be14c06049843707d60fbc97fc0e706ba03e420e52fb9c3209e497d52fd81f2039a97dd2191c0d4bde27f82fb25ee37ac71792f9812209cc1178035086e0fba97bc2fb25db13fc37586910d1e4bcc049843707d60fbc1f8803506a60d7420e92ed01f24bbc07392f584e637ba979cded25e302441399170a5df021c8b6c0f3077645b2976c25104ae039c11780fb1bc54bae373920900e5478672384a11b651bae8f081a1033e1bac0798e1d25d3390c34f8e40a5cf4b3c71e52d985f6059a96ad18d1bc94aae34f92aa9b374b946f346ed8dda0322375c6eb033e06846cd52cf8d3e38ea963c51505f6176c27f8501250e089411383e11a9a1a6c18992d8a54f36c427f8daca4c338dc92fc69f1c69486e71b84271c6147e62108e42a3734aa490d4d9ba3c238d470a869f1c6d1bae0cd86eb24ea465c0c6805d23c24b1c6cd8dcd1b724b5412f80c89b3746e46cd91e10dd649d43178639033e06849538de71c4647e46d484bf094238642ed84ff1a35486e6f3825f1c4546e66cd92c723c2066c3759275232e063402e813b0352486c6f38e2304be032437288070efe47e48dc8e18a3f3066c3759275232e) (ReplayFast.packedGroup 6 0x1748cd855509320ebc2d386131c85466e21c8e429baf01741dd83a72566112a0ffc1910046021c0ff8dd71bd24be4962921a9bd337ac2118dee9baf1bac21a85550932024c1f7835d06a600a401a831500ba37a492592f9045e2eb413380c90dc61b9c40287f50d961dcc9888dd7254637626ebc05d074e0ebc1db85ab1bad37a637584350aa2155c04983ef06ba0d4c1f583f11bd637a497a83b70ede20143c5844b1bdd07fe8e6919b239a09940c88023010e017406486e30dce20143fa878b0ee607fc93a8ded25d637aa97ac6eb00ba155424c83a7077637ba975c35724ea01746f783bb258f0e9c24c92bf0a9507fe8e6802323f249cc0ff8191010e3764132805d01924a2406e92a381221b9c3fa87170dc6201439a82650dd601746fc8211254608c41168031039207ec15a82bb029636aa951c265051107fe0488265010e064402e80c90dce1fd438b87730dd64a8c6ed91ef1bf608440fe81ff0392005415a82bb045e0ebc6d680dd25fd4a8e043805d01921b9c3fa87730dd60d5c951928901ca155424c83a707763772951c3570122017406486e70fea1dcc37585ab260a0ebc24c855501ca08bc6fe81c9260147e613280870322017406486e70fea1dcc6f68dcf1bd616ac9828deea39b008c1eb8e3d23f237cc048924b1bc20c545d68191010e017406486e30dce20143fa86cb0ee64abc70082111c6e0d5c8e6929f8776390a8e6c0910dd601741d38073093200ec2aa8d8901ca47321ebc43907ae46ce13b91b287af186435b917507ad49f61089141857645028bad1531c5e108471851538852108c71c46b784ae09846e843d78c3210e40c8808700ba032437387f50ee61c5c1eb84f99bd613e413992b089f301746ec8deb1bf20244139822f042207240fe43d78dd610e42aa849900ba4bcc1ab83af074e169c1dd92f50c25056e08482bb2401008e01184f902b638d48ba927d11ee38841eb915323390f5e72386b704be10c4043805d03960f5c2d592c7151123de93e808703220bec8d7929f1c8e38d4218825f00ba032437188050dce1fd43b9871711ee01a437288070e4a1e2c1348e4125464c3c2d382090392181411352a381260d4c1f691d387e2113247bce4704be38d421886eb00ba18dc3178ddf0b7a072c2d5820111ee0eb415a82bb093205446d85175804613e4723815b1c6a10c404980871be2492c6ef82630b564a8c8ba8e210322474a951c4f91be203c497582671bfd474e049924b1bbe4a7c71a92a323a64b1e1088dfea53f4a7c71a52a38126099c8b8529f877639020adc4f902b649f60798e409c57377c72386370c5e38d45d4c5bd165f16ac631454384ce49f20adc02309f2391c71d842d02b638848ba8df10bb6150c35bcddf254646ba2a1c02309f2391c8ba8df1010e05541eb8dff04221adc2a18b1a87af1bac13593130661056e01184f91c8e10b4043805d0322099406486e5100e1c1c392877f02b649d46f885db05f64b1c113801102c1056e01184f91c8e10b4043819100ba099406486e5100e1c946ef815b1be2176c17d81cb044d056e27c8ddf0046391c21680870322017413280c902b637fc108809104ca451c11881d70459056e04886e5100e1ae437188050dae13e4043805d04ce49f4115822f1b0e08c40e4803b254e026c1eb815b002d13e601184f91c564c2c59780f3253e3872597c023235e008c5d48087032638ac27c8b2f2616388c12f805d01921b9c3fa87730dc620143c58269264a4c6670e92e1a31a382a8ebd2e107d92cbe27c802323ae4c6459780f101e638741358dfc965f008c27c91d72632024c07283ef06ba0d4c1288ba90326021c02e80c90dce1fd43b98b2f04d646ba597c0231c46017470a8dd5165e384a98cc09301ca0fbc1ae835304a22ea40c9808700ba4c6406480f326431a7c72153198d3e1b9c3fa87731752017471b8e2d076e14fc1d351d7a632475c98dc0f101e638748b38dfca3af38ac01193191c46097c27c8ba90326021c02e80c90dc61b9c40287f50f164c8499387170ee6475c98d53279c4638546ec92ed1bf14c860118ba9010e064c71593191c46097c02e80c90dce1fd438b87730dc620143c584f926424c9637591d72647385419883411c094c8698d8e30a63f1bac977cdd525de0cc298ec2b506694c6e12f86eb00ba377470e81cb0b560cd415a8200a633008c27c8e2b2617064c043869f26154c5e1ae80fb08394c2e98580f31c854c2e12e8ba900ba032437186e7100a1fd43c587731c6e2ea48eb8e428147028c1f751d780ba0eec049853f0a6a0e9c225835307e20fb2715c0231c56475c93a8de7253f459c8d751d7804638ac71184f901262ea40c9808723ae4a7c072825104e2099c1f78e151baa37dc1ae85ab01e208449858e12a53f475c94f84f8a5df0d046e9529f812645c2711c21f1c45475e71580231752064c043805d1be6373c6f3826325de4bac8eb929ea5df008c6f98dcf04c637ac27c809301ca0fac1f783f106a64bba94fc6fd0dd60cd415a91911b4648646f24e2b89f2024c71580e504a20fac1f783f106a64a7c93a8deb25df4bbc6f7529f9c560394128929f04ce4c5c07880f31bf94c5e01184f901260fbc1ae8ba90326021c02e80c90dc62014365869f262301746f08e371c0238b4108803f076e01ca94fc023253d)))) (q (q (ReplayFast.packedGroup 6 0x15442ab83bb084619b2391c4230c26169c391475180d61d446f2d1671c39205e21886eb0aaa126402e881706a60d5c5d491ef1a760eb25d4c09307dd205e21886eb0aaa126402e83af0b5637723a8c06b0c32388c3a885ab22ce37523a8c05d03fe008c3758555093215442ab806b0c32388c1dd84310e4716a41d6466d86ae0e9c2d4d2850edd07fe011868d0d1e10e430f86eb01ca01ac991802308721a34347861f0dd6039403581ff1c3a0cc41a08e0a83ff008c21c868d0d1e187c0358023086a1d440ff8e19231a381a0ffcba90ea201ac01184391c4607fc12f83bb083e039406f8531010e01741ab85db1856379463185a90b96173c630820918ce191c0e49129044e1c8c40b8727100a20643fa878b0fee1dcc228866d09960e9a6f2c3bb0b8a30aa5d4c023086a01ac5d48d3fa2ce38625d4c41f010e01ac01184391c4607fc12f805d02be032437387f50ee61b8c402878b07760d5c963475180d6008c0ff843501ca1bac3a88ba91c320cc41a08e069753008c21c862f0c6e16f40358e2301ca1bac2ed8c630b564bba3a8c06b004610e471181ff04be10d420f80e5010e1bac02e815f01921b9c3fa87730e2e4c7c0e585ab260a080498e8e1883ff008c21c868d0d1e187c03581ff24ea4b546f341ff80d6008c21c8e23086a039406c86eb0c6e18bc2de81ff17521d4469f854322ce379a69fc06b22ce35fa3a8c6910d1e02541fb84190ea12ea66f68e1904560a5419847519872181461b41ff80d6008c20f80e5010e1bac0ae81ff03a61d442a18de706620d046f24751a4e635ea0ffc023086a49cc6f641d380760d5c1fb809d0db61b643fa88070ee61e346eb406b83a603cc0358e3081730aec2ed8bbe80d7008c0e980eb01e6361404680f11bfa02ec17d80e90dd601ac31b862f01721544229861903fe390c2de83eb1bba10242b685ab1c520f44614445380d209a407340b9804610d405c41ff8c3238e472185db03fd02ee6c285431bdd02e60e980f301d603c405d80b901d20644011805d01be039421c919b1c7237f46c283570a8637bc17d85db03fe074440387710ea2114c1d485a725ba0a54927445380da2c6a0e8c7070e4a1dfc0e841ff8c6e18bc5d48ddc83a7008c0e984351a7e07fc2298e310d9f109c8d98e3688a7024c011843507de0d7471286eb0aa2155c1f583f11bb2486c30c8df91c62084401f805d078201cc36787f50f1e114a0ffcd3f0046074c21a81ff0862108c72191b30e2b024c21a83ef06ba0d4c01980290c321c52714c3bd076e38a238ac25d010e1bac02e8ddd1bfa389c0e58211007e0edc03986cb100a1ad438a80171326042415a814b1b5d34fe01186eb03a610d42a885570aaa126404983ef06ba0d4c1f583f103fe09740c8808700ba032437186e7100a1fd43c587731a7e389471890a38782112a6a4c09307de0d7401483eb0d1e09a407380fb217534fe02e8dd725760e9a0e9c1d322a638bc0ff81d305f60f6c4f941d383fe09740c8808700ba032437288070e0e1c943bf81d31a7e07447174d3f83a6008c2d68e37236638bc01186eb0b5a15442ab81ff04ba021c0c8805d01921b9440387250dc620143c582fb1bb2072c11383d9218e38c23ebc05d0b4e2a241088df882b70644043815a8b5b10e471b41d383fe0974043819100ba032437387f50ee61b94403877f0e4a1c1c17d80230a621bac2d681d11a92074c2aa84991a761f5c1d34d3b877638e23ebc7250e0e021c009801506b2058411382210a2a0c4c2ea90a283a707fc12e80870322017406486e5100e1c1c392877f0b5a07443eb80690c061b9c3fa877305f6039471c83bb254a088411891af0776034c0728069010e064402e80c90dd21f9c3aa86e70fea1dcc37288070e0e1b8c402878b03a64b7c98741d3810e004c0b08175257e439a0e8c2fb04ba0644043850109f64a1c2ed83e1044e23fc11283f10bea00440e981d104621a6c0b08175062602648508d3b00a202ca3ebc5ad0c0607fc12e80870322017406486e70fea1c5c37288070efe1c9438382fb0c6e18bc2de87d71bb647bc0e58a890402084418d8dfb1c0e0d2c60d47d78c0618bc31b85bd05f609740c880870a0213ec94385db07c2089c63182250bea00440e581d303a216a40b08d3f252516b601185ad0fae38f471fc43923651f5e0ff825d010e064402e80c90dce1fd43b986e5100e1c9438380230dd64a1c96280e504ee155424c929f074d16b687981ff04ba021c0c8805d01921b9c3fa87170dca201c39282fb004614c471f8ddb1bf6072c10882270442470c2f7857f0bbe16b43eb880d10361a8271fc1ff04ba021c0c8805d01921b9c3fa87730dca201c39287070dc620143c582fb00461bac94392a3233615542a88499074e0ef42b68e3ea1e707fc12e80870322017406486e3100a1e2c01186eb256609a49628e3d0872154471c855721e54b1603481ff04ba021c0c8805d01921b9c3fa87730dca201c39287070dc620143c582fb00461bac94391cd07764c146eb83a70b4e0fc41ec83f709324b6c47f82250aaa08c40698439015e3622959d2b30c3238f2959c1ff04ba021c0c8805d01921b9c3fa87730dca201c39287070dc620143c582fb00464a1c95191cd04da390a951c6eb00ba0eec6eb83a707b212641138555039610e46f051cd8dd6) (ReplayFast.packedGroup 6 0x388c71091530aa2352470c51d78dce1fd43b986e5100e1dfc38383e324ea008c04386eb00ba23dc2aa8551093235241d38e2d00264b6247bc023010e391c6f888f722a638ea89cc75507c609a493a80690046021c02e86192372032437288070efe46946f38e2322a638640499138a34b1d541f1826924ea01a401181550dd6040407388f30d3e4a023aad1670ea9454e1ab92d0a1e70e9c0098357028a36b2721cc4d1b5314dc6244d9d894204fa3c0c1911c291d563aa8e1507c649d430c8755004638dc34f8deb05f6314c2ed8e35086a38ba3aac61907c6008c04386eb00ba0eec3aa8191031e389c7118da9086a38641ab91530f021fd43b98e428eab0f8c93a86192372008c043805d0192367437288070efe1d547108e23086a38641ab91528eab0f8c93a86192372021c02e80c90dd21f9c3aa86e70fea1dcc37288070e4a1c1c6ce80d304d201a40118e4505f6059c0098011261e08842d3823125b9391693a8df1086a38b637387f50ee61b8c402878b24ea4bac6f64d9d877618641f18023010e1bac02e80c90dce1fd43b98d9d1c4638b4721ce431c0538b6298862f0c7212fc6d484a11a3618141d64d9d810e017406486e5100e1c1c298843b0776034c06c83e304d201a40118e4505f64a64611816502ce1a7c71681750206041c1ae8d9d07da015c1c481389c8b1a7c9574e4384d201a41699245041a00c42d3815309320eb2719c3df0a420044086810b25260882713c191032638826bcc53703fd32361a581c480d71b9c3fa87730dca201c3839305261e01ac70c48178c8a422a1f1d16707c51cf68d280c88a87096c4c943e387c638741f185430c3238c42188e428a87150c1f1873d0322021c02e8619175a032437387f50ee6390c40b8e308e7b008c31b862f01b2039421c8435233638c46ee8e390b7a16ac6988c510bb60c648fc8c8d0b530a54115454387c6186497443e38a860f8c6ea873d0dd6389c2aa85510c3212642ab8e15077616a46bc4e278046021c21c84351c2a388c70c85ab06ae4c148a987711c4b201c3bf43e387c6150e21184270c3238da1f1c73d07c618645d685429baf024413380e68a871bac2aa84990c32021c0c8805d01921b9c3fa87731af21b94403877f0e4a1c1c37188050f1615442ab8dd91c6e056c6d584ad1c660f1422583f10a8638bc6c0c09307d5150e01180871c8a0fdc9688d810a8637aa6bcc05d0776389a1f1c1910e7a008c043805d087210d45d680c90dc61b943738805100e1fd43c5877f0ee60f8c6ec8ddb1bc20d5c6bc8dd687c7021c0c8805d01921b94403877f0e4a1b8c40286d7086a039406c802323ae0eec2d68e2f1c4a0f8c1ef85db001243ca8ebc0870322017406486e5100e1dfc39287070c5e10e431b85bd086a037c01191d71c5e389472283dea3af021c0c8805d01921b9c3fa87730dca201c38380230dd6475c17d816718a2040c00981090b560e9c9818db2a3af4abc93991f88e7b1cf48eb8e14a437109471a51d78e7a186493051c58f1614dc228518d80ba032437188050d9601cc0038a88a2a74b441ef8de707ee150c6bf50f39bd6150c1158d810462027a712c26101a6036404383f107e60fdc7128d810a86014c6f592c1015d39160c88087250e49cc6f5473d810e017421183bb0e7a18645d68e451c42064c06486e30dce20143fa878b0ee6114429b8e269c8b1cf430c8bad0776108c011808702aa1bac02e819101921b9437388070fea1c1c3b98e2709320404722809307de00a401980e704ce05349234e458dce1fd43b986e5100e1dfc2118023010e43cc9878e4523de16ac1ef8d79a5a20fdc6e785431af13916211802321e61b94403877f0776021c7238e3d255e126c1ef82fb1c8a0fcc61183c91c5943ce1ab92e69c4f0e9c1d6835306ae2ea48f78e3c8e7b0eec211808700ba1cf47108dd5032618647118bad0b56032437186e7100a1fd43c5877308a214dc1d6473d8776108c04386eb00ba064430c8bad0876032437188050f16389c24c90f301be03640a6873d0066155c8eb50f3810e064402e80c90dca201c38380e501b2008c0aa9171248d389e37387f50ee61b8c40286cb0776108c1d5c05d07551cf606980df0c7618bc0a881c506960b820ffc05d0dca1b9c40387f50e0e1dcc1d3806b8322008c043801306ae059c17d92f2804701ac98d81ff0e7a46cc8d7916700451cf6346868f0e7a008c8b3861e8047008c0358e148ef303248d3813e8e7b008c30c873d1bf21d4612a8dd88e7b01ac0ff861900463854336c6eb00ba09e419883350c260cdc15a85a71bf2376410891c4804707fc3368023236646ba1d5c07100120e9a011c66d235e1d4433681ff231a1de42148023076e34ec04983ef06ba389a011c1ff0cda1d4401186eb0aaa126403590f3231a1bac02e86130b4e38746ee8dfd22a60cc410883ab066e1cf28c6cddd04aa37f23bcc7510cda008c37581ff0aaa1264035805d1c3a09e41988613066e169c8a98ddd1bfa0ebc108873d8ef20a343ac873ca2a70d4c1ab8ba91c7143ce13c8e1c8ea319b401186eb03fe15442ab8555093201ac8d787238776108c02e872304f216a41d3835306ae2ea470c466d80d61d443369318a18f0b6c19a4d3fa4ea37ba336c7510dd6008c0ff85511a9201ac69f805d03fe008c37585550932)) (q (ReplayFast.packedGroup 6 0xcd415a8331066e017498a421d821609e40e9806b02cb1bac19a82b506620cdc02e8def0122492c87d822f1bba08c40e4821104aa460a085c10b03fd043624c8554821701ac086808700ba074c0ab810b24ea466406486e5100e1c943838d3f1c3a01ac011808705f623cc0b381650022041c0ba8221046208d46cc8d852366015406980aa842b481c6f0410b821607fe0ab91ae821b064470e410b8216074c03580231bba043470e410b83a601ac6ee8def1c3a09840488273045e08ac0c881c90462042a0e9c06b02ae37f2035c15700d6107c0638423084e38dc367866d1bf2109c21184211c6e008c6ec8e151c5e084497c83e31bd1043610883e280d7055c346868f00d6187a085c08700ba032437387f50e2e008c108914903f60ad4950406b80d61bac0858279066a04341668e04821b055c6fc810d0ea219b2086c6eb04f20cd415a808700ba10e46ec8e35042209540c99215019248446f5410b80d6055c011808700ba074c0ff92752366466421c84371c4e351c7178e351c2a37ac06482fb0dca314c40385d70bba1a7438387250efe4a1c0b383df0022043408583f522aa08820ffc06b0f0201ac70a806b03a6180c0ab8023010e017412b80c90dc61b9440288070d961c1c39281ff05f6314c10a816707820044086810b044208dc10e8c510afe194c2d787cb0f9a206440687bf0fe216543168c4f0b4a351210ec7d71bb107fe0ab808700ba01ac0e9825701921b9c3fa871709f2008c043805d01b2039421c8e271bb23854130821101921b8c37388050fea1cd438b9147051a08c4950822b056a264c6f541d382ae37e2035c1570d1a1a3c30f81d30776008c301806b062a09e430985c50b7e170c6608cc50c8e422a035c1d323661bac03581911c4e15542a884990aae1c8a035c3bb02ae021c02e806b255a032437186e5100a201c365870703fe085417d8dd5042201d210ac023010e01740b3800500e107fe043805d02ae4ab406486e70fea1dcc37288070e0e085401186eb24ee23bc0b38103002604241d393031b4901ae0ab81ff00d61adc12a8dd480d707fc0e983bb010e0174064821d25f209cc958806a843b021c02e80c90dce1fd438b86e5100e1c1c37188050e6a1b2c0118dcf1bce08440398005000e059c0fd8317051907fe0ab8df71bc64be41eb88f71bfd074e0ab868d0d1e187c0e980e50dd610e40ff8e27218e46720ffc4370872074c93a80e50776055c01186eb00ba18bc31c81ff06620cd419b82b5059a0b6c25f8d4907ca094c6a58d1b043a31221f2c3bb02ae021c02e80c90dce1fd43b986fd21e6352c70783e525ad352e6ff84a11b4935266f88ded1b460d5c8c884a10e0649fc1d341ff886e10e40e980d301ca037c06c83bb02ae008c043805d03fe4ab406486e30dca01ac40288070b4e1e2c38392db08a211341f88d491c7638841fb82fb1b0e05940ba80ac9a931b9c3fa8773077601746bc8e1906ae14dc1d341ff886e10e40e992750776055c043805d1bce37c46f1825703fd074e0ab868d0d1e187c07281570dd6017421c81d30186064c7138ddf1bfe0cc419a8211066e0ad469d90eb1be134ee07280d9045e08ac0e482312305074e21c80e502ae021c375805d03a60cd415a8d3b1bbe37fc1088255019248446a44d3b82ae34ec10a8d4b236a096c6e84d4b9a761bac07281d3066a0ad41988337086e0eec0ab808700ba032437387f50ee61c5c6a583e51a9a376a1f2c08700ba032437387f50ee61b94403877f0dc620143c583bb00460d5c98283e5074e169c24c90ed043636a42284d4b81ca01746fd8357074e37d425092191b4934ee07286eb03a60cc419b80d902ae021c8b88d3a9a93039406c86eb06620cdc69d822b046210dc02e80c90dce1fd43b98d4921da45242d38211260a376a6a4c0e5251534ee02e8de31b9e0954108929a83a710e407280d902ae008c0e98ddf1bfe388410891711be20f8e17d8b1683a7039406c83bb07c645c40e948f78776055c043805d0d6e07fe06486e303fe20148e243e3886e034c06c83bb02ae021c02e92ad01921b8c402878b08a211346bc83f11baa38646fb83f707e608448a38d7f23b6384a0e9c0d302ae021c02e8de31bce373c12b821101921b8c40286cb0e6a01cc144803b007a08c46bd8d4f1b1d055e37583e302ae074c71881d3083e10a42178e411c7235242a841d3883e108c210921b0aa23524717415782ae074c0c88de483a7074c0ab8e3083a7055c1f192e102ae0f8c13492750046021c375805d03a618648dc80c90dca1b9c40387f50efe1dcc70e8d4b23ae23dc2a88d491c5a34ec1ab91532399352e0ab86192641074e0ab83e324ea021c02e81d30eaa46e40648e1d0dca201c3bf81570eaa0f8c93a8023010e391447b84352336454c71c4755887239020e9c15707c649d4011805d03a638740ab932083a7021c21b8e391c3a352c6f7835704ba0bec0648c530dca175c2ee869d100e1c1c392877f02ce38cc0b2415787c609a40348023010e1bac3aa91390322459c0808e2701ce023404988f31c2a35fc70c815703a544e68b3875507c644e48d291b31c2a49d401186eb1c6a154471b8d491bd60bec62991f98bb638ba8d2d1390c32469470a51398eaa0f8c93a8023010e1bac02e83bb227218648dc80c90dca201c3bf91d71bce) (q (ReplayFast.packedGroup 6 0x10a404586b7011e1bac0b981032296017406486e30dca1b9c40288070fea1b2c35c86fd0e2e1c0438a8da123fe04fa38ac08f0dd605cc0888103229601740e58017007a36446c582110576264a380c08f0dd605cc0888de31b1e47cc6e746ff811e1bac0b981110066007401280312296184c073822f0b4e17142df80e90dfe15542a8922f073e4bec3aa46ff8d6e008c317863903fe12fc37f8dfb1bb636b471d821109420aec58546ff80ba022c214806b1bde37749848dfc8877055c0118dc523660d5c21482b7004636ec07886eb1b6a084421d85510dfe15b46e446ff8dd6155424c805d077a0e9c3b788050d9601d221dc0231b6a084421d82731b72072c214808b04ae03c402e81ff01921b8c37388050fea1cd438b8b03051910ee1ab802302de184c2e28dc707761c041ec8b2482af0adc01186eb00ba036406f80e5083e10e42eb81ff0876452c0b9803102060444117821d02ae37e47178dab1b2a022c06486e30dce20143fa86cb0dfa47cc09e92c91bb1055e15b80e501b21bac21d81730062037c0ab845b8b72082210ed2ad2332378a0abc0e501b21bac15b843b02e600c411781110206452c011843903fe175c20f805d0d6e1c6404480c90dc62014365821d02ae37ec6ed91f31b2d08762eb8ddd1b3247cc6fe415786ae107c15b86b7004610e40ff85d700ba039406c86eb087605cc018822f2296040c08887190112032437387f50ee618ec31782e90c7212fc8b2816f07761c8c10e8157074e169c95083d707ee352c876821b231206e47218d868877008c21c81ff0bae107c06980e501b21bac02e8dbb1b8a371c6e182570116055c03583bb01920fc41f983f70b4e1b8c6e08d77100a014c057878b046211448768557066e071215bc02302de1bac02e8619056e36fc91b8e23011e05cc90e80330876022412f85db1c320fbc70a841f086a175c70e8e210776065c8a2443b856e0f941338de6856f186437586910d1e10ec15b927504d217742d6809307d60fbc98b8452856f10ec01186eb056e116c04983ef1b8600cc0b9445b856e18645d6843b004605bc37586c10bba099c71b91f9229637b46d18195011e1bac0b981032296008c0b7805d011610b42ed8dcf1b460aec09e86ff0fce1ba406480eb057b46246bd42b78c322eb421d80230dd6017438a855509321d4404983eb07de0fc401a803306a60d748998dc11b9a36d48f4803f076e10c41d7876f0ee21ddc40288070f621da435c871b06f60de4934802302de17ac2bd8d3d00ba465c6dc81cb2426005c15e82b708b6227a3a8c43b0dd61c542aa85510c3218bc31c875122961dfe2b684ba8eab273419189e28ea349cc2d647158c3210ec01186eb0e2a024c1f78033226648aa38ac619175a10ec011816f0dd6489c34e85dd04ce4b9404492ab011e1bac0b981032296008c0ff8db323c2378415d920101d61c522d6c02325a513e60449200887710ec27c80e501b2008c0b786eb233610d46e38e3902e6176c018822f1bdd13e630c92e90877107c06f80d90c32008c375805d01e610ec27c81ff0b5a49d495486c1229605cc01881031bd636ac04480c9248a1b9c15a91b68b5b008c21d84f903fe18645d6875089f3039406c802302de16b421a91f909f11d46079841f01ca0364375805d0d82452c0b98031020608bc6f58dd91b56022415d91a28e33107c07280d900ba0fd46e78da301160aec06491a724191b060118dc28877039406f80d90c32008c0b786eb0d82452c0b98031022208bc95482150412169c21d84350e321c8e1dd80f3083e039406c805d00d60fd46cb8089007a451221dc61908761b0210ac0e501b21bac0b98031045e040c8a5802302de10ec21a82150e3306546d98dad0c13176c6d14215a55203cc20f802302de017430486cf0112032437387f50dfa085402e85ab1b660aec09e460981e6107c07280d900ba01ac71e8ddb07ea18246d6443b81ca03643758173006208bc9548033077603cc20f802300ba07fc21d83ed07e2366c044810a8e2b46246c446098112072c15d86088d9f37cc2d58dce8d83008c6e6816f24e62c0421a92288d3b008c915466d84c2373a2eec08f02e6009408080e68baf008c37580eb01e636148c48dc6843b008c21c81ff086e107c06c86eb043a371471d8ddb229605cc6d68103057649721eec0231b72452c6d1808f0dd605cc0888d8f007a05bc02e843708720fd46f884f907ba0eec25080710b5f0e9c2cad16f0d950f9601186eb1b7e379c04783e489f3008c3758dc307ca37aa1fac0230dd637146f683e5a37a05ca10ec02302de0f640ab41ff832a06646d8914b1b95055e04583bb00ba042e064930d0dc501ae02e808b0d824c12011c06b01e203cc6fe9167004502ee6ea8e230c6e18bc2de8e150b5634c2011c06b01e603ac0788dfd1c3a02ec17d802313d501ae0ff815700d6042c10e83e5083e031401180871bfa46cc6ee82110e322c5c10d8b4087cb05946fe421d843a07fa1f1c1750379087610e806b1c3a38c4085841f236601ac214842f1c721c5472043d7a5422f2a10ec1ff021637a497c91748217055c08591ae83a701741088d3a82cb37bc13881648217042c0e9806b0dd609e419a821d04a60f5c15a80871bba0b6c8d98daf1c621d54084818f24b90f5e0e9821d04a61bac085823784f2) (ReplayFast.packedGroup 6 0x2ef205cc0c30c324b4c17d863b0c5e01e417480c70172055c07f80650c5e18e42a885550976137c03f415785f602e40b28157176d059631786370b7a05946f085db17a6374c1a58c1c82cb0aec6d58db30c122cba0abc0d301be1a443478bbf07b22ec420c8413008e42ca05cc0231ab6355c05c8d70818f0bec4f584ff02ca391a061c61925a618ec317807905d2379c6f68dcf1b460aec6f98d410c6e18bc6f585bd0d9e2ef45fe8c0b05f20bd428084fb0d3617642e990a080f301e430c92d302ae019c06180c7219d030e033863b0c5e030a0b7cc6302ba2bcc8ec807682cb176c7154157804618dc3178d5b1ac635a46b882fb0bb616f45978d6681870d2c17080c30295031e8ec91368187007489b4079a32e18640118d5d1bda37cc2168dcf00c2019c06180790192031c6f74079804635746f9842d1b9e018407f80670dce1fd43b98deb06ae1b3c1d483af0762126403c801d029902060268080818f03bc6bd80472409030e061825d04b63752061c66d1bcd008e0ab91670186087401140c382ae008c3758275066a0b346a1815700461bac13a833505b649d4063919f1c7e16b2011c1570dd605940498023229605cc01983ef01ca47c2011c1650126085406380b70186055c01186eb1b6a36ec0b78db904e20cc419a822f066e0ad401a81d307dd05be10a80231b7636d41088dc3018e031405b80c302ae01740b7821f23d2470c35f83bb1b8d05be06380b70186055c375823682cb055c3758165011e05cc01891bb02ca1bac10a8157004605bc1f2821f087646248bc807d056e176c11a8d82856f023c3758173020645940ba81572362085406380b71b1e1c0401e927884ff1f9c37a4165842a031c05b80c302ae008c375805d1b6a36ec1088165012243ec138822f04620cc419a81c9230d059601180c7016e030c0ab86eb0b5a08dc6dc40c7818e175c0b283eb043b16bc8d74165818e024c375816502e600cc1f780e5056d0596063821502ae008c02e86370c5e36d46e18dbb0422095437f821f0b7a10c42d5915711624852063c5d702ae08743758275066249d403482bd018e0fd40479165236205d41f591af231206d48bc80e7097a094c03e816507ba09fc4d144bd817e008c0b78d911bc635f46fc8dfd007a085c1dd927087eb055c0118db904a6495a15ec157043a1bac13a833100d2017415e808f22ca05cc08181b501ce107c25e80c90112022c1fa44bd82ae1bac13a8335056a017437387f50dfa04f40ab86eb04ea0cd416680231b4d0fae8b38156857b055c10e86eb04ea0cd416680231b7908760ab863b0c5e087415e914b0e2a1c7c948834105c90af607881570046495a10ec157043a094415e914b23e10af60ab86eb04a20cc40118db504aa44746dd421d857a055c011816f043a181c10f421d843a0f960ab914b04f247c215ec21d02ae0adc13882bd0112022c6f642bd804605bc10a8157043a0adc13882790876087c02e80c90dc6201436587010bb64bb46ed42b7a29647c40ab421d842a008c6dd8dc51b6a08742108dc6843b08440118dc50116055c375805d0192485437385ad1b721fd413c871723d60cd210ac15700461bac31d862f04d60cc419a834124660b920abc0230dd6017415b81571b7e48dc047914b02e61c5401880330206085470c83ef07da3854072841f086e10d41f883e5045e46e47108089032e1c8c06442158046055c91b8dbf011e1bac0b98103004a00c415b871502de022c10a8dd524ea379c10e85db1c4609dc1f582bd032e38fc71042bd80ba0af406443eb8852385215ec05d0dce1fd437e92c902790856045802302ae36fc04786eb02e604446c9916502ea0adc38a921d1bee47cc36688070db238748c48d7f07ee02720abc2b700461bac02e8157012608540349275043a16bc15e80b7018a07fc21a855517520fac38c849906a60d741f8914b095a370c71483a71b8e1dbc25e871a857b024c01186eb057a38dc6e1817300660fbc21a925e857b024c375805d0d721a740b987150066040c1f783ed083e10d41f887230192022404282bc8e47017437186e7100a1fd43c586fd0e3636bc6ce8e408e370eec226469d80461bac02e8dbb1b3e465c6e680f10862032437387f50ee61a745d4835306ba37041db83a7093212842aa8dca8d73008c375805d229636ec8cb8dcd01e210c406486e70fea1dcc34e8ba900660d4c1ae8dc1076e4c1a2d7c437236508560ab82b700461bac02e8215016e03140ff84350aaa2ea438c849906a60d748a584ad1b8236ec6e18db51c5200fc10885af00e5085615b86b7004608546fc8dc31bb203c48a586b8842b0adc0ab86b70dfe024c375871b02e600cc1f78215086a4ba238dc6b70dfe008c02e8dcd1b7636d48f4843101e2084434e8ba906ba37041db918d0d7e00340fe469d886a1a7237fc0230dd6017421b92f9175200cc1ae91331b8236ec6e18db5232e00fc1db80f1042201cc36588050dc603242118dc68c1318246d9443b9bf6378c2ed8e0082af055c15b91ae82af055c8d9843a8d832bdc18c8af488770adc0ab843b0d82452c38a86b71bf2376438c86b9a4fa36aa21dc1572366055c21d914b0e320adc38a863b0c5e1adc17486ff04e61ae46fd8ddb24fa36b238cc0230dd618bc31c81ff0aaa1dfc2a847158dd646248b646b986ae))))) (q (q (q (ReplayFast.packedGroup 6 0x1ec621591be8f5b14b487847a58a5643ba3d1c423261d1e7e04292a68f37008c450407380ba01ca037c05d00dd01c602e807080eb017403a45978c8e165a0b0c08702c107ee03081fa813f021404f42238112088a0b1c08702c5059e04381668753018c1d4409b810a026a1f0c08b07c10e9e03183a6875f018c1d743ad80c60eb2100c061040107f603081fc828b017c0a2413f80be04fa0a0c05f0281050e02f8142827b017c09e43df81160f7a04ec085013911f6324847c88f7192423d44798c9211e2113c089044d19be322866e8ce7191433944778c9211da112c0890449166632385988b23191c2c845938c8e164a3c8c06723591e263fe87f28f0f1ff43e747438ffa1d0a3c1c7fd0f851c5640687148e5f203439747818fea1e8a379c7f50de51df640292028d6b201435a477b900a1f823b3c8050ef91d963b387648e9f1d9c3a747338ece1cca389c7670e251dce3de87ba8edf1ef43d6476d8f7a1e7a3b5c7bd0f351d663de87888e231ef438847578fda1f6a3aac7ed0fa11d4e3f687868ea31fb43bd47378fda1f12316c8190c591cd640c87d48e631d643f547298eb21eca393c7590f211c963ac876c8e471ec43f4471b8fce1e9238cc8070ed51a2e40a868a8e2f204c345471590161a2a384c8090d151c1e408868a8d7b203c345462d8fde18b200bc6bd002d1ad635a80168e0b0bec0c8825d0649150e03085428e03042402f91728dff01a492246fd8a56445a0f0c65f03c11bd604891008dd7024487b40b3811a02ca057c08d015d081e034820687d3024c1f443ed81260fb2107c069041d082e034820a841301a4104420d80d20832117c091045d08a6048822884570244115422d812208b20a5c06702950546033815082a7019c0a940ad811a02b2055c08d015502c604680b0829f019c0a7414d80ce053203dc06500f505b6047816c82d7023c0b54171811e05c2374c3d300fd1b9e211921a83ff06440ff46e5809642da371c04d217d1b7e0118d708db3008c6b746cf804635b235cc0231ad51ade0118d688d3b008c6b3469b80463592336c0231abd18260118d5c8bbb008c6ad45d98046355a2ebc0231aa9174e0118d508b5f008c6ac45ad8046358a2d4c19d00ce456a27dc7ed0e6112f607891f2887703e404680ad015606fc21d81bc88b71acc84943e380ce06740a5428784461c9439488070f621cdc36f828701360cdc1f14443808e019c902443b8d6642521fac7270fea1bf41f7c19100c20aec93643eb8f16113a1f2c57107bb15cc34c43d7834215b40df42f98ada070215bc1a10aa908863d8875682e709840308191256e05cc4c942158d2a0d420b9c7170fea1d4a0b7cfcb05763e1203fd16700ed01e6402870480ef01dc03c808f0046066c0b98025003a44dc6b48d630116066c8b2817b02ea46248a580231abe355c9058d511aaa095c02f8195008201fc04d86d9100e1b940b78d6a80ff008c11882352442357203bc07704d249d403480792296023c011863b0c5e066c8c4810100fe45940b985dd02f600c400e841f248a0824171834b053216e411882152372359c6b48d571ad635446aa806301160654077804107ee02e2061c033074101de03c808f033605cc00e80250202452c31d862f05d2008c06180771ac5030e047819b02e60074012916502f646240aa84b9229618ec06182b2843f008c6b040c382020d2c03b83d700461a443478d5b1ad2355c15d83d90832030c5e240c980be01846d04079844201e410f407f804601fc6b14079819201e48d781d504ee0746034845a819301e493a861923720be4064807f820209a403482b7003e08242e2807e81930bec0c89275232e008c6b48d71085a176c62981d1100e359c37287e306ae03240118d6b01de35446b885db11fe10b4080826900d21a4431c82bd053208c4112860d0e52169c3d882090f06007c01a83e107e2110c1f980ad185635940c285cb079212441d042f980f2008c93a8d5d00d2012c89b42bd80460d2c6b042b7820246a211bc1d503e9032691380c900c623ec2ed8e3680f301e4110c02324a901e603c821f8046494c6b1421d84e6184a063c065009601ea061c319018d02ee01180c280f31a3403c889b25e202ea10ac5c500f502ee03c86b70322021c01180bb1ad2376c6f6806103960bec0b28ded1bf6360c11a80ed04421c9440386e5019238e42118e2e83a71ba406440bb80f2494c05d416f884247f20b2c04700ca481205dc6b70322021c0118d5b1ad635746af806101ea108417d81cb01921b9440387070e4a088411882351aa2023402891a101f23554055810702ea058203cc079017636fc0b28dcd0d3e4af20b2c27d2285055e02590f481ff018438440c7977e2edc1ec8bb0817701e430c80c71c32388c05d85db24e6379a05dc619017613fc0d08e20818f18bc03c86190c6e16f407080d50c76031c6ed8e3d23de03fc1748dad05762ef417d83191bda16a45e840ff83564b3a063c0790342186406392731b3501e6939807881871a7c6b740b9a3ba027a03cc6370c5e01e430c92d3032238646ea8de71c46176c2de8e15017616ac0af8c6280f3030c30c92d30c5e008c31b85bd00f2358c70c8dd51c2a388c03280ff0b56176c0b780ba80f318bc30c86370b7a030c969863b00f20ba417d80b91bb636b471e91ef0576) (ReplayFast.packedGroup 6 0x149446f892d1efe02647918e4d04223c727bfc093012221ec7bf888ea22309f430f508b8c8a0c8c8454f9f843621aa7a8c2311b2a4442740c0d7005a081c048808f1ee23e6c7cf8fa31d020aec7a848ad82ba22b27a8c21111453c8e04680911e4605dc7a85111869e1a6400d802d0bee07d2496c88102ba24b287bc21b060943c6049808d0831431e2bd85929b2b035c06a8093066a01da46fd0c7112d21360dc88df109a14b487848df81ae00b4103830b0c8a17d487b8d950a5621441a188df09a2440635e90f9a47619ca46fc0930122237c4aa8f7f12cd365687b85f506160234047818b024604d4428885f0c8a134438b86bd0ed6365287bc08d011e143428e8519031604d449f50f58bde24d27f9c3d90a053f0622c84789eff086c1ec8ff31efe0aec7e050f387b21792878c08d011e36de158818a903316cc32143058122023c1828db7103143be2fd824ea1db0c8c46d42c5858a42d433750eba3ca1a8a866c30b03c9431e0ae895ea16f194485b50bf8e921d0285bc2c520fe42d636388028d6b072c35a50b38bde2392851c5350a09428601d807124de1e7a83ac94309a2259a362c6c508f141a632f8680a0cf00ac06a814a9bab375423b50318c8a362a811c26f03ba08227dcd0f902793e367c281d525ed3e161348e469eef014c0574f7596762cb41b88b209e8b188431384a49e8717bc3028715103638e20f2c5ef04361c248fd82fe83c7078c0f286429e6b022412992389c8f07541044e458ada154a721c10106960a62216c42d06ae16ac1d74e418b560eb271fc1090ef138f607d8245015d38ee0d2816a9c73194c3514e37820238d60cf80e69c670404718c1a101cd38be81883c1207d38b684e866e9c57019c25b4e298a4e1364498c4612221247e02c8af2921f247c48783731261247e1ba836f123d389e1fb83f31de9388e1e290149c4348f42824e1d820a1bc609286f100e10b1e07c8efa85830b0431282c69c3308d404d926303ed38560c7810902c1384e13582989c1f4a542264e058ee61c5a402c04510093806048827101cd37fe08e91328ef3017c3bc4dfd80b200da6fdc5870cca190a6fcc1a504e20caa6fbc0fb015d181e0c386988a83150430386a09beb0c8c33890890d4937ce84386a09be307e47e24def8af2164a6f4c4571bd1227e2bc889e9bdb157c6f5c773104137a6261922508f2379e3cb881c9bcb1ab434c4de38a461a626f0c5231afd377e291848e9bbb18bc34c4dbd861236f23ecc5fb0d310e8e3c187d887330e6401083a29bb71aa434c4dd980a610241ae839a9bab1dac38b4dd18d561a626e7c5351b97143c2af4dc98ff21b226e3c7950f82164431384769b8314fc2854dbf8bee1a626dec319060536ee30186a09b670e4c24a4db18cce12fa6d7c66705c536b623084929b570e3c24b4da98d6615d26d3c7070eae17926d2c46109211cb639a872c9b471fe43394da1898215d26cfc6af0d31361629a85068f7336143dc4d9d900241fa6cdc271066136663fc907e9b2f1ac434c4d95a47611e4311907e9b270e4c9664d91826612522c2c5850b0600da6c4c51b1b11142628885089b1f494419d4d8d836e06c40734d8ba48241fa6c4c087010a361e18881789b0b48ec83f4d7f8d661a62183c29d06460c1a284c4590a1135f613892229af3023497e4d7780a602b26b8cd8117520d7485d4d6f9ae2063c6b74d719ae23dd40cb8fb89ae306540c881991eed35be0c981911f1935b68f687709ad703cc07580f11e6935a61d4859500e51ec602f84a10f62438c0a24d67807e0edc1d4859500e135967a285ab1e85358e02380ac9ac3045c1f14d5f8346045c0b54d5d80b207d401a81350741356e08e816a9ab3013485a4d57832a0aec09e4d558222066c0bd816a9aa307d415182b28097012c1e7807a9a9f353c212842f20cd353e83a842320d135362c586429a9702340c54d498a561a626a3d27f074d3516044825d22d5350e29284129a830bec4cb416f82de408a69fc7890f56140a1a6c34d0d311ff613587fc9a7b00ec1e083fb00e234ee937809c9a370f1403886d50e4e1142624c1ab02952ff630e869897a7006c8614bcb86820caa5e2c50f0d792ec607081bc975b097c8ea4b2f8a521a62592c2fb03220582544c1ad15112c2e26d846122592c0e1aa83a6960312640a64af78c1a1cc438e4af38fae0e7a544c2792199264e57f812691f706b42aa48f78b3a190a404c809024923ce1fd809c91df14a424848b18cfe0bca450c0f90379226e06880cf066109361268698903347ec3844815806a0e72406c77d0dda1b2c93f880c902716740fa4811a1ae07d2407c67f09e520360398009074d202e09f88098df21bba403c4a10289201623a81268ffb067c195428781e2094c044823500760a1a3fac7eb02951fce02590c087d71df41f547f186aa0ea23f7c27906611fb686c85908fd7046415947e98b4a0e7a3f3d14d01351f8e34587e18eca0cea3edc52503851f5e1b0835f0c851f56028824d082202ba3e8c1930ef91f3e13c83328f9b0124860473b8f960532369c06f051b1b4c39d828c8877013c0c2843a8f97199c17042df85be18d417340b9810a02e23e2c06115111cf6030873c80d710a403546bf80c61afa3e1c0891b191ef607990a28f77022c8a9415b84c2056a3d9c0632425)) (q (ReplayFast.packedGroup 6 0x23ae27f816691cb094c70c48df88ce236e1b2864291a3096c10048cd81ee01ea141c0630b56022c2ed81cb05062bdc0fe4283850622b6111872b0e621832141c283115a1832465c7070eae177a464c14d05d1231e0348209005a039a462c7f90f821642461c515053a057488348bd88c222ce3338642911f17c444748a788c60e7244cc373112715ec2c8488f86e2164243dc19f1c0121661b98dc690ab145c6f447598eb21f1a428c667096920f628785350a0520e630080a9049d030e00e80c290633a247e383b71f910c1630285b084733efc7e585db1fa505be7bf80979086025c46880d7003600b410388a702de07e497b88f882df22f4049808d003602440168fbf1e3e3f2c11a8fc30c3607d42d284171f9a3f1c1f988ea812f05bc04b8839037220c442186b3042a036406a808f10b205742aa8fb50472086c29f894e847302440478fa0812f05bc0dc80971086233444c8851011a023c49b809910aa25820b7c09702de210c41e829d04720c144b088cd011a023c43d8f23113121ee49b808d011e026442ac15d1e190c164b5897312c2143c46685ef043614a44b0830b011a023c182815d1d02226211cc09702de251411c896b0a2e233441e8093011a17e420c852d12c222640ae894312e51ede28b8649126908e604b816f108608e42e5801b064300b40fa4239926e25144b5802f003621ec493416f90860234017801b0d5a22cc0b788931192215483484e30982223c1cd8239127e24744aa892f0a2211641b784771e6e1e4c3d3850307ee40ba11cc8430d5a215427188b302de224c464802f003641a4447839b06420c2c46388c304722312190c8430d5a215427188b302de224c464802f003641a4447839b098236543db83210472231487a88ca8643230c19088ca8f6f231c48a893d12520c84220850f0aba1edc704871490ab22cc42a43218bd2429c19048cb8a2e192444048c98d5a036406a808d0122023c0f088c90a9a3cf47da8ff105f608d48148347201105be0b7889381aa032c0df416f91b614b4295850d1086224c41e85c320ce035c06a8093066a05bc46f88e5119643b449e895b061619247a148e587b214d449748df92ce14d44af48db8d5a365434c884301ae035430d833506a1138e2719068911f14b444748b3893220f442180d901ae03542a6833511660c8c81448b38a6e14fc4aa489381ae00b4103488f8126023444783c90829223e049808d005e006c2e4839f0829221e32082b2910338142af487b873608e6220836f205d08562709068812f210c41c80971166085411c887a90a3149489b423991b60574048808f1f42086c4724215a0ce36544218839012e22cc10a8851110208e46f089548473191406b808d012200b4047851502ba0a741858fa11e1a3dcc11c868b0e9e0c0415d82071f39220641c809720ce210c459821510a20a741858645011a006c04785e910b214540ae868b060a3c347b9874f046a0c047d682bb1f1a3e72428c893111e148c42886510616191489b88810a26490a10ac839012e210c4598215110e191446f892d126a148489b8928926b0a74451492d843617bc14e830b011a00ac00d80910a3e0c14792817702723d4a46fc839012e210c4598215110e02340479137126a026446f8f0c912f04e41594887910e225c89b8880912f0a74322851d112e228e19190cc842b210c41c80971166024c04889590a4a25bc10d8215111e228c4404215853a191410d85ef0a1a0c2c866868b060a0c543998215125925be41c8097108622cc4ac8525126a237c89c49598a1a224c4aa815d12ce250e14e830b0bde43da459c1b910bd228e1ec8fea8ac31dac23b40979072025c2b08f51106121462f788968ac320f42b088510a2e143c49e485190a2134418586450126023433887f90e2a17a42fa90f510ef14b420c45619086221c28b84d122861dac3b9856109a2145c049808d0aca223c22c847706d2105488b88808ac3221c28b84d122861dac34b88870a2e155c049808d111e14bc22c847706d2105a190c5f521e9025e41e9067108620e445186450a360c2c04b85f30d161d3c14e83230602057442c4215842a026413e823c812f194428d855706161914049808d0106024404788b30e2e1c543b987f920fe13542658877053a146c10d90cd1f423df47928feb06420c7c04b8e3f084210ac2b04877898205d4046808f20ea253c491846111be44b443b8f0c9167024c04685e90bea17bc87a88b3128614a41c9841a9167155c06c80d5011e25642a8815d0a6a3ed2451c51b10720c2c322884309a2228c41e865120fe1fe438a85ef0be625ba451c4d10a3605d4451830b0c8a22cc85991009167035c01682070616191404786710ff21c542f785bf12e2237c0fc8f9c9147146c268830b0c8a22cc38a87f90ce2228a459c5ef1165450e185864510021c5c33890b2a273024c046808f1e1a3ebc1fb8fb0a22f0fec1f98f389087210c88b51378bf243c288ec68b0e9e472288bcf7f10713e7e272848e9eff0234048829521dd213634b824e908721344214f51811a023c791c52b1d0304d40c54e4d8cc612ea5e9c52309b23692456c723247121de04c8934909b0bc44399067109a3d447cf8bd310ee006c1a58343218622b47404bd38122035c016820701aa032c04682b117a60d2c1a181bf1d02) (q (ReplayFast.packedGroup 6 0xec483583c11cca416a4b1c55308fa0a6c1d8806512c632347398ecf1d9a0efc7388ebe9ce701944b18c8d076239cc76d83b31ce23b12739c06512c632341d883b9076a3b0c738c6af1cc939be89586c89ccb397c730ce670d31397e0148019091a37ce292839a9aa701947558eb107723aba646c0df01b6019c31c862f097615524b1c0651dc23b441dc8edc915f186c34c456b846a02e22b3c48b115d154e2a9847d05360ec40328029003215ac4b186d91dba0ecc2b38ec692c715b423e48af915e42ca141c42300ca258c74b825b0c2a255430d8ec91d820a0c74f496381ba009c2fd8228915f122c6b3482d8dd21ada39cced507f239622b5c5530ad60a6a316c5111f8115ae03282b11d55154e23e8553076e0f042b6906c8aa70a6c23e856d00460ec401480190ad60eec2b9906309160e7c2a9839a8ad700a400c905d0acf122c1cf839b0ae6154e2fe90b2895741fc6f987f6894f01a47ef87391fb90a6e14d847d8aa6216a14dc29b00ca39a47b183c5078238242538f651eb219fc43784ab109e215c36485110ff21e5423e44ab97a60e4c42988610c9e41fc3fc87f70f821e747a28596894f38241d8802900320d662d2839c8537154c14d885a85730844457429b85360ef41dd82b8857f037c06d855485733db42b68f6a853701941ac829b05ce138489b429b86b20194738855300ca445c24c80650bae0ec473784a709560a6c5e985670ad6441a14dc0651cc60ec44b48e6d1c12108c15c82bf0536169c21fc5a50ba10a6e416829b12c50afe06d80cd00ca03d46468e608573019c0328e5d01b603340ca843f1cc90a6e03281cf00d2397c0338e5d1aa6175c02d82b9057e39cc14d881886b3019473883b106b20b9c4b084f51cdd0d660329138839f01940348e5f04c6095473986191cc107360e781cd0c590afe8ea91cf075e004c1ad835924020afc8a042b98b56098c8ea91cf075e004c1ad835924020afc15c9141a0fe18b43fb51398ada44de7379117877239b2883ce6d1c12359c34c50f78eea473c87091d5001604fa2a9c5570aa543d62a884b6a1db15ec2f58592a19b19cc437455d8c7a18c425d45538aba154a859c0250032429c09c455380ca3a4c2a98edca0eb186c5fe50678af2164276cc2612281157676c82b10ab9235e33188d69db33a4c76c8f629ef714a46d24ed99d260ec47bd80290032009c1db83bd1ebe3dac76c84870b4a0e740fa860120831a64358896e9db30ec41db87e91ebd15767498f5b1d260b9c2ae886f09aa40fa2aece9307620b9c26084f710de19cc40087730aba146c76c5009a06a3fae1db902e8fd300a400c87e89fcf169412481f49f77412c0ad8fba9fc3168434c4ee58d3217e41ce4e939dca3a4a7d6c8270ef93b961e282e710de19cc40087731dca157a6d9c4610a5236ca7ccc64b0d413b9628788569db304d44174e93885a3a4a769c26304aa3b4c30c8ea09d2701942a98ed095ef1804054841c887f0d0c0e2442d888e10fc1dc83bb15ee185c1d8842c9d0f0c648944e7f86663af2216c2e701be036c034806700ca016c01485511dc23a4c73f8ee504c63df47438087031e1bb493f8ba91db210b424c84f49efb009406d913295ef0ecc1dd80df01b6019457b85511d8d3d4e29592cc92ab037c014895495ef0ec47a98f7d15ed38fe0c78e3e9efb0b9c27b4af787722bda7a9c3b91ef63d4c57b4f7b81be036c03285510db13d4e1d88f7b1ccf00a400c85f90b420e724aac5f907d120ce412877885cf0b9c419867f1ea60ec473384dd12aa170c49a49558cfe019410f867b1d5637a44aa8f7b890e1a62733c3b100ca00a400c8f7b1cce3aaa7bdc3b100ca00a400c83bb076637847544f739bd23aaa7a9c5cf10913d0e28b855e9ad300540038d689e4717cc2cc4e8187823e3a733c3bb078217241cf902a92ab216c22089549c13382470cc3bb07823d72704c0651c0b39a41d98e669c03143c8f34de987760f048154de18b920e7a6cac6cb22de0e9a6b6cd6d0139359e01480190b420e7a49ec5ff0d3120ce2a9892d1ace20cc034893d1fcd359e41982e715ef154c4b8c0651dc20eec838495b88ae11da419c069125a25bc35682f10d0241a42a9865d12c2214c419895b093e3f8249ec93d109124b633082ed125925be06d896b819a07124b3c3551acd1ce6034806507720f1474642898e720a22173c55305cd258642d88490992214a46bc06708c212ea173c2e720f2019c46b8f9892bf1c641bc495b80d2019c7bd893d8b8e20ce419893d1075235e46b849f20d9235e03382e711ad252e03388d7896e214a455c94b11ae07e445541458402453c0a2455381be036c2a842e78b9e256c33a867f098201a403380290032154c26e885b1092213c32985170aba1ed484386a5062a0b9c41d85c9106621841cf81f906e63f1a2a9c0db01be154c33f904092b7170c43249599be61ed24aac5f91095251618d911512870ce449fc765104524f60fc8864926f090c14c493590ca21241d28852925f0844419492d80d2019c15082e48d7f0194755821120010eae368877507760eaa0fec6bf03f924a61aa83b5074d233602388cc924f038c06981c4923b034c0688612922b102447cc35d07d1239612c80ed23a91b7617d82350dba0584002801111c91b76386870b251a1b743e180070135) (ReplayFast.packedGroup 6 0x15be03486bf1f9110ee18c8e6e8537193c252876d1b39071e032806f1d560a6c03281c71d9e019c73c81050ade3b344b7806500ce39e41a18eb9032a01a4746834b1d42095415d843b01ea19ec900815b010a3a140be8e548cf7019406f80db084a1544768456f80ca019c73c8105038e3b3c21d869d0a4e06e42b9856d1d9a3b442b7882b0cf622bc750467b80ca019c73c8197084a01a474680dd01b6095407a9201056a0aec1998eb88adf01940e38ecf00ce39e42b68ed1032e3b342128573020a10ec0dc852700d23a3434e84d90ade3a14043867b115e3a8407a815b240245fc75c467b80ca01a47698e8c8adf0194766817500d23a3434e83b100b605f472a8699010a01040778d671d7e23cc30d86d71d4209543be443b80d2019474680671cf2036c066802507ae06f4768834b06863a8475c8ecd01ea10940ad856e857f199c17441c780ca0ec406d80cd0052006426082bf08da11d42698ebf073610ec0e38525037d15be0b58e84838f359c032869d0d320d3c0e3856f0d5638ac4a8443b87620afc23680290032019423a8ebf0736359c29684c100ca1a7434c834f087614c44a5443b81b603340328ed10ade071215fc0650982048c06d8025057e395421d8e8502d6060c4278da510a510ee03280671cf2048c15f8e550982041434e80df019a00640c7813f0df645ec21d80ad0156180433d879b101624e44a3849702ba245476588eb0d323b442b790c89017180403384b70d320d3c2b781c68f3701942078ecd077e3afa33dc8891ef6220a21dc4c10246213c429852b1b490afe03280671cf204147be8e85031e202c21d429b80ca019c73c849905363b3c24e82bf1da110ee0208177024d0f7601480190a4637ca14dc0650536126475583dd0a461abc0328ecd0d3a0ec434c85f91096399c4aa8ebf07e63b2a1eec3b1101d0a6e1d8849900ca258476784f505ce216c2998856850713dc27a8529039f118424a406f839e01bc03282831d563aa41d98eae8507073c0378e091aa6036c14180cd037e0ec409a90d08507073c0378d530536036c033806500b6155c33d8e9705061a7475f8e791cd20f740cb8ecd0876109472a808501de0fec30d8ea104aa0faa141ce9700ce01943cd8ee51cee065c1ee82831d853b961aa83b30f3610bc74b80db00ca016c7048e8b032e12841ee843b1cb2186c7518ee524fe0ebc2d586151dbd3b96042825501da1bb274bc0250032148c29381391c113a2e03380651cee39761d98e7a9c1301947048e6c8f3714c406f80db00ce019401480250c7218bc2ec8ba9226612fc250879b128d19ee0e7806f00d201942b3ce8d1d160ecc7474287a15214b424a41cf850e0f040e7903505623d8a227cd9f20810d3633184be850f073c011806f1aa60a6c8158f5d069a15c42b9869900d23f5c30d900f042201a47eb80dd01b6033400c80270c3617e42fd861512aa403c11480af20be415c7fb8f410396176c143434da0b219fc21280f3076213d424c80691fae019c7c780db019a07140df834302f63eea0e7c3bb076e01bc7af83bb076e01bc158902e80df0ec4014801906b219ec6a9829b0a620ec4033806f091619fc27981cf0c7218bc25f41cf876219ec6a9856700df073c0328e6d0536113c0e7834d1cba12840cb8525085e01a47728e971df610247a78f5700de3da274bc42f07e2149472e81971dca3a5c7ab4ee580ca175c83a4e5d80ce3d221a6c1cf089e0a6c033834d09423d221a6c1cf00ca175c14d844f085e19ec6a9806900ce39747a48f4f032e0d3477d840f081210447b48bfd1eae01be045805b00dd0d3603285d707620fc401d80eb1d2e3d5c30d8ee5069a01a47a780dd019a016c14c861904623dbc13180b89dcb121c8684e9781d600ec0348f4f00b600640138255017208c4735c5a503e939760328e6c839f0a6c227842f0cf6354c1d883bb1d2e0e4c0e7855721a1073e0328e6b0726073c0338e5d032e175c1f883b100b60fac0778e49081e43442b98dbe9cd702140458e49081239aa74bc44f077601946a9829b00ce397425083b1005200641cf848700ca175c733904109b2214a227c67b0762354c14d80db019a019401480190d3a3a5c7b1844f0aae0714868834f090e36fc772444f80ca39a47a680671e8e065c21280f30762016c01480191ec21bb439385a5073a0fc42274f4d80d23d3412a82631eaa18647b34f6181be02140458ef7122a3d8274bc0650d3a19ec6a983b100520064245839b0acf159c3578e969ecb086c8404f5980ce3d1631e8631097d3b5642b853510b53a5e971867d0acd19ee6a980650cf6122c7318f5907763d6a33dc065043e354c1d88e970cf63d6a74bce970762019410f8d53077619ec7314e9780ca087c6a983b11eb219ee01480190736159c2b9867b09ed39ce3208635097d39c6327907e9aa732341588d5280df03c410882550efa1de4365800500dd399606f80dd00522ea486a80769cbf0ec44b04d539aa6397c7b283c51ec5397e1de83bb1ed5354e03291371cd132366a985538aa60ef44b1c3bb207d154e81b847d878a40d214dc3b1053611f42a98963191a0eec1db83bd1cca397c8304e6592c6323423e85531cc91f160e587c49ccb1abc1de83b70776008c1d88e6120c1323614d847d0aa6258c3578c8d078a0ac481a4c8d8046)))) (q (q (ReplayFast.packedGroup 6 0x202e0e588d08fd3260c4bf84d313211f6e29184908f3b28b428a89828f370dd41b98b1e81ef03dc6b1476d848616943a8c1d703e91bd62c480368957192c25546bf8d62187a33dc1dd0de915be08f91328ac7067407c91c08aa710d42a844a3822e4562243c17f02d511c608081bd038a0a64227c5270d5e1f62216c2a111bd0f7608782cb02950d3e1348208867b06fc6bf81bc839f17c42c841c78c9a15e4462866e80df17c484f401780ce071c00b806f039e0ef41dd8f96839f019c0328e7d077239ea037c06700ca005c2ec81c70762113c0338e8b076e0eec7c84017838e10b41a78017076e0eec037856d20c6065c19e406f885a073c0e38017077619fc037803d09820ec424343c78a52125219ec55700de005c0e383b7085a13040828123085e128415c88530aa61c0c270884f0e5221bc2a283dd0ce507361d98edc80b705f40564017869e10b40e781c700de0ec400b805b21a2048c06d80cd08c2125429581be80b70cf427a4017885a073c00b867f10dd005e1a7842d0982071c0378123076201a4335801710a624d427984a10946148c24a907f0c6618f43fb85bd210e36ea00bc42d098201bc0e3812317a6213c33987f90f2a005c1d98562802f10b426086730ffe1d443fb806f02462f4c4278645104a04140e3806900ca016c1e38355008a11c43258e8f210e073400b90e10572355c3524487890e43fc866456390ae1296288845908ed121e260810510b613dc2b1846d0aca129415c433d867a0b9a1eec7f90a2211642b7434f876210b40e783dd01b6033401480191cca06fc1a7867b07360e742438fe08cf739942968e6087bb0ec421681cf07ba15cc7338e650d310d3e1a7896e83ef07dc9468f348adf1e5423b442d876215bc0e3842d07760ef41db906107ba008c33d9075203519ee034892f1fc915be2b781c7085a0eec1de80df01b6214c250854d20f1129628d89930df510b621684a51cbe15be06f80db00ce43d2252c1c7085a0ed41dc80651d8601bc24f8123076212944378853005200645e98de0894b071c216806f093e048c269885317a6213a216c1c700de0ec40328edb0766108c76286bf0eda0f742b784a5085a0414032805b027a468c37d80850116000c57f8e5b1dae102433d44a580ca1b3c07a90751d4910b61d88065038e3b6c1d98ec50eda0f74037812301be036c0cb8971094a10b22b7c065038e3b6c0e7806f020a108c2b780691d22037406d82b5057639fa3b6c1cf038e019476d806f020a108c2b7896e8d7f01a40328e9104aa098c75286191dc515be03480651d22016c1a583431d4a3af412a80f50576065441291a2894f18cc32082e8894b359c6d28554885b01943678d9e839f071c037806700ca006401381cf1cea041475783b308463aa421681970942129c74e84a500823f9c72844a580ca073c1d8806f00ce39d475781c707663aa421684a1094a1bec57f87e900ca019c73a81050246036c066846d024e05d40df855397a6214a253c06500ce39d40348e8904aa03d4419442d839e01940e38eaf191a01a40338eb30ada10b41738969094e237416f83151cdd129e173896900ca019c73a80691d120aec73744a5839e01940e38eaf191a01bc0338e75020a01a47448d5705723acc2b6842d05ce39bc4b441cf838e0eec0378065043e0ec40348019004e073c64690091f9a12f480287e90b4a121c0fa824b17f9073e0e7806f038e0eec0338f87020a1b3457f803d07621db21acd049207a176c7f8433d8942214a15cc197094204fa0e7c1c7076e0eec81741c7838e073c15c8de920690ae61d88359057215cc2b880650d3a398215cc1c7039e01bc0338f83206a03cc0348fc900b60ae481c8197084a0cf4800856f04aa12f47d686ca867b073c0e3806f00ce3e0c08283b106b240d407982b92072065c212833d00ca1a7406d80cd068e399c0e18175094a04fc24c84a7090e2ff2253c02900320e7c2e484ec894b071c0e783b100de00f40338f83020a1bec57f812708da1fa219ec0671f0601a47e4805b05be408413082bb1052468a15cc1cf00ce3e0c1ac9035098201a47e4853105ce3a4c4b482b9067a0c5415d82df11b90cf68009021068e242419e92510ce50ae60e381cf206a14c4749806905723f221acc1c70aa6073e0e38359094a073c7119016839f12940e7806f094e071a33dc0cd00520064056839b02ea19ea253c6bf020a00f41d884a7097a1b3457f876d8fd211b409446bf80ce3e541e28f92894b0ec4032869d039e113e01480190fd21694243839d0bf2113a0e7c1c700de048c1d880db019a1db433f84a521a206fc27a852b039d12960e3876d00ca1a742b885730d32071c037876d0cfe21bc26081230032009c2f484a503721afc42786c90ff2168c3e0879b03e91afe417864517a6214c42b864f0a2a362c186883e894b071c037876d0ae219fc35f886f020a130401e812301b603340de81750ce61fdc3ed879d109e049c24a8bd30dde115442986f90c9e12940cb813d056a22c23edc6730ff217a41d885f90bee243c42588610a3a371a3cdc5e90bfe218444c88688d7f019c7408f9286b3186c35f834b00ca1a7430e835912de15c44574359876200a400c83590edb1db41e283c320b11db682d83c120d51afe1a580650d3a2ff406d80cd0a5a1f6a33dc46d024d) (q (ReplayFast.packedGroup 6 0x28e28ccc4db1b49465e02c8810a32317e420e518d8e5e1d728c4c5351499461e926844a8d8b1b1433941f784a607da863d07f213a431a8c1c4c7147545fe17982b2a2e70bb48b9433986360ce2710c65508ba14fc71086a48147024c051517589ba36926f6cded0d4945ce09a82b2a2e30dd48aa516d8a5a456a4acc9590abd45ae28b8f6ca2bf14d429b8a38a2b717e46ed51578c0a2daa2f0c57b0bc1455686c88928e671ccc3e451538a2e143c680476b8a2e143c65645b183f216c22a6c4350a9911ee23d876b11252e963eb839c97072e0c5d2514d86ea12943b58598a28f048c2608478a213442450551458a6239ba887d10f1421450e23390aaa283046c0a75139886a360289bc4670c8544ae1e983690825446e57f8770a22f0bb489351118f4e1412887c4c5147544262648a2a8f570dbc22084cf221e12923cbc7ab0f2e1292883d09119bf014c0c5494585022512353c71510361a9a667c43507d11e6666f8cce87ff11641ec84cf06de110423b83ff0ea61e623acc36f0eb12e3e1b784a496fb2df42fa85ed171d2df666b85ef16f942460c58cff81f202ba668c4592121333e66885190a1e333a668ccd10a2633fa83cd0790bda17bc5bf50a388b2428a87ad0f50bda17bc5c050f599da17d45cf50d589a2134c50850d18cc6154421c85bc9a47145c2888d2a997b32f46414cfd85020ce265ec4d518d132d628b8511191132be52a8a19099e28da424c017109132ae6578cbd195632d2657ccaf1a4633f267dc50f1a0d32be67d8d0f099a32ba691c4c709a632e267ecccb098a348a65accfd099232d2866c4cb09aa2832859ca11099a28ea6a5c08f1a9540f66c08e7b9cf612fa819c5190a1e287a67bc18b01f207125d5cbab0bda17bc5c44bab975617d467b4f3da07a40cc1fc8f3ca0f32e642fa8ce4a0c717dc6ed494392861a8a82fc53f1f31415e23084dd091d412629b84cb0955410628b850f1a0940e628d8519159540ae1ae83ec9ccb11847324edda0c641b41db8edca02f146c2878ae69d0314d47404e6589ba3992804cc0106363242800c6650b12190a7fbc53f0a6a348a578cff71a5614545784ff78a1e146c5744fdf8c7a18cc7ef4ff18a5202941ca841c9fcf143c5364fe1955e143c5584fdf840616f268fc53f1a3d3f0624783691c593eee84e907e9f5b0d747cfc05707393e5e32291009f2b198c3214f4f8bd63d3a73fc31b1cfe15647c1d11b06752bae57585190a362b1a63bcf8318ee14845584f838a32146c5554ce98a4229ba575cce90a422baa7bec05900aa12527bdc28121593dbe2f685eb19a53db65c5850f171936d62fd8db4959f2b3c287851515a12b3e67f851b159d22662f788989ed7180c8884e2d8bd638b4449489999e6457c7aa47c78be61c522b0c373113215843e34f5d8a3e3d727b4c5110a3a33827b3cee51b013d8628885171a513d76288851715c11e0e3c1875e9eaf01641cf4f558c0a194c350475988b21d626e3c3751b8d337e288851d0a2e337a7a7c5ef16d13d3629285749e9314743834f478af2193484f4dd58cca0b926e1c5371b852ec60808bb105311d663248dd48b23100c3ac85909e8719343374f418c06187a46dc36311b52e0e2f58b829dcb03940698ee499e715fc30285de974b2e942f985f1170d2e965d285f519e52e0e2f785ed17053b9614c8eb291ab005c46a4ee380a202b2769c31b06753b2e84e86729d6710dc30f4ea58be2071a74bd0d90b253a4e13c861e919715ec2f588ca9d1f1334509486990d212da746c15d157d3a2e32a853f23cd3a1626a8a128f731ee42af4e818a6e345a6c8c529072a3642492c017124939fe18d8dba9cf7038c0a54e75806200cc11780e51751397e07080e31cbd39a61c589349ccf195c18d86a29ccb197c25a4e61a21614223b5c76b0f8d02e602080b89cbf08bc722c035175139066dc881c9c6f43041e84cab89961354655483d88b220f26f9c459107a192c6f94e2f88d2190a690c53f1a41388e23481471b61382607a810a9beb38bc75847b58f4e1ed26f9d1090cdd37ae21b86be9bc303840e24dcda25641fa2f3c57f0c0a179a6e2c5370abd370e9128deb1e85370627585748f131d2c14e87889b77363c3384db9a4761b226dac2950d7d367638a8dc89b1715ec6c2c64b213d32f626784d1098632f26b4c4cf098628326b3c4cb1455358e0cd81c298b3181462c4d53864647246a2d2670d451b7612b86dc9a7b195c6fa4c8d83223512094c04502510eae07983aa95ef03f406348e5810a23923d8c1970f6101ae079806a91d7064c47548998bd622624c9c4311c8123ce07788f292e309ac71b4969834239124b0c45d1b8125562878d8492a303bc69e47c384ba1f0a3ddc4290f751ece12f87b29297148c7cf476d80b21db24a3c1a70aa524e60d3816a926b14b457b492f833a0532487c31b22291f3e0d687ce8f3f03ac3cf48c5810e022c6e28dc3011236e493a8db525f2373431b862f118924260b8803322ca038c5d481a500ed237e06e80670052037c5d4806923e201da46ec1a70add0856355821491a316ac0fe48c58b5616f443348b189ca15d2457c1d5040d2226273868091070da46ef486990a216a2419c4db091d20be2f98dee825311d4094482b83aa082a414c64105c907f66b481fc904b10e4407c1ad0aa1) (ReplayFast.packedGroup 6 0xa9407f4d45a45232bc86a8d45171903fe390814b1f663f3c7f7902701fe3e221ffca61149a28dc50c83ff145137ce74983349a8b0c2c322827d23e22df410d909a971b2e346204d398aa22142618c6450a6a41e46188cfd0616440269ac3d91fc63b5c108901899fb2e2c5ba920516fd31661ae8036971f43d45bb8c58971b13449234b778c8a19cc88087f90f2a0c2c5c68b8116ee2e3c5ca4c599866313462c907718b51ede62a8d351a0e1edc6004c319862314c6118c510882181483d4c3b847e09e48fb4bed99fa14d461d832317d933f662a83231801332e082813e814302843588cfd0372332a67fc279066933f62fb852b026a1a6431c85a50929332e05086b1119a17dc02881ef036a06140c484f7015e1a6436790a90c5e18ec9248cab056612ec1a1834b07c601dc0198eb317512eae4f684d113cd18966878cef06de332a215c42b1a9d07965d58b7b0a6a30ec18591e70c4a194c0f28d389723247435f4b8984e208ba5bdcb8917362e449138b7a9967176c1114ca1806a00c4899916101c6327e5d48076992b0d8c1f440a18bee1694050852b026a125424b863908c2326427a4c6785ca0b840d4814c9743185c593921c8eb32e84187875897e72fcc21d47598f3233bc6658d0f1a5617d43ac4bf3a46e450a5bdc7ab16f52f961878cfc96df3ac480382111f9d02862d288cd0bee07bc0508c9903e607ac116860916de2dce158821e96df1ae434d85d716de1b3c1df8475184232cc10d8b7296df1ae434d8557036e15b427980af0dce12641f8869d06aa0ecc1d390b1089122ce06791d889fb1d2496584fd06011cee13a8208847f09e4309416982d222ca050c73b047e16942fb80a10a5a104c5d480e3038922ce0ce81209133128471f473b80a207bc67f44ed86120c6419d443b854222ca168c73b05bd08fe0f785f70b4a16fc16884c1195631cc23390890a5a104c1f3843b096a214431790a70c2e0cb4639809524520bcc657830f0d9247c46338d450ff217bc884872f047e156c10d8c58887732ac26085310aa206ac25d866718ce32ba168c5f7119a07bc2d28583006a16fc823852d014248f4116841307a60f9c1b182d10876437c44c8df324ba13b46b486c90ff21ea42558e6f1dc241c48328ffb192a0edc17d895518d522665b78bf31942226464f443b8142233486f925d09da1b3c85386171ad2415483e8be520aa3b848389065203a10ec18c83b705022c4292ed25d038948f630e869909ee1b3a168c32d247a0a8432182d1030a0aca92ec19d24af13dc25b508983de411e0108cfe9a8b192c36490891a8940467519011076e4052632d027208a1a7c8234be586323192593ceb31b0121565908855164d2f5e5eb8bdd09a22f9292ad0ab245e49525eac6652446190a5e0cbc117a9495609582b2a49f0c645d7524b807a01c2587c5f504812c1658792c3160942ce86690b2a48f1354610524585ca046c321523d8d1a44c430f52378cce38ba919c12b006d48be15182a5006d10ee21d84aaa4470a9c911520d80d20374906521d8c2e487434c51578596190a21dd15708762d743028b5ea45712bc2548642a2af455c5b65229a3e632ba913cba10a6a2e6a911c2a9006d2c3e18d8323161d48768988076a2bf282c2688a109a3b146468e4c1f834233da5eacc1f06462f5268ec4410ac9325e29b8d1c992b325c3028c9486070c6418486a524ce0c0a633c6c91cde1fdc18c831b210e2efc7aa8bbc98b3316462d4c6598ce18146325109a0861a7c81243ff8bda0ffa6ddc317061236ea6a2c6a31a8a1a826cfc52b210600dc09684909933149c6cf4c7f8f3231fc64c42bf904a15442a581ab057d35167338319177214d45db4cbd815221da643c319061235141814bb586322ed2639ccbd18e6321c2678c98997b32f426984d118d931fe5f98c7e9ad3457c522853f1475311e6b491089823062434c4bc798220c8c5e34bc186360c645e04c3b988e315461d8c5d0f5630b25f9cc910a6a32625f6cc0117da2fcc5f287ab1809486e3a1881ca42b149c6e84113822604543214bf78c962fda909c29d21fb07e487e4c7f98fe324464387ab18e5484608c84baa40b11049024df3982e30546f98c10a41b019c06d833105bd481e18c8816a40b0dbc26790609c8339047cc4065945a131c51c4029803200a403283a107a1480e3258e2ca3ff192c3238e2d08e636728feca35098e29027c8cf9114693e3e7c78a369ae335c486551f9883235c66b883e7113947ce4dc84d3136947c651a84d3142d28ae2698a2aa3df0dcc8aa4f919482131450b4f8f943213145214e779f2239dc1dd8f8e989312ec62484b4a3d7149c1c4912d092e118c8f58693030a10728f5c5270aea061444e8414a0ef0f6483b51e9a4b60f428f2ca4d0a2628a22efc57b0bbd478621b80a2a3bb192c86351db8a4e456a888d1110e111cce399824097ef195432b8bf6a3b3034c2aa51d786e23c8a8e6c5111a4947162958490a387132c51e51c189a228c281ed139207946fe33186430deb161c37a51bd8bf20e2420951bb8ca2469a8dbc383092946d62308da5092a136c8d8c059073a46b601a81f4a35318ac28251a78af617ac84f4dcd8c963732765cecb0b25469628b8b36a1f3489487c881ca33f12548cec3690b3125161878944a18f17ac863519b8996))) (q (ReplayFast.packedGroup 6 0xb940d49245117a05321ffc30b07fd0b6632185bd03be0b6240ac01f10290b6613a82d9040d497e02780b2a4bb03f40df50138782404a92ac5290726123a5bdcb7b006d319621c8c64a16b0c8c3288dc1216a1b226e0c1f91b81492602e805f00c639e27ccc5351f3105ae293816aa08f14ac8235247993e0d7403b523f97a6148c26c923d80ae123a882c95b08ae441291bc323053a0bfa7f9c45d1fe548a62958494906711844194bd198360c8c5e848d188622342840c273045d1d1e84083170e8d489e2948496a43b192428f8714a41706ac2aa49238bb6248a902c02f073947e6084813ea3cf06948b251d983ba07428e5c1e30dd546f62da8642a34724242d75173893e135a8b1c03b00e12f66328864f17b1450e04c89c6a21300748845137853a0c02885c089010e3c22884c033073944067e482bb20411b8639286e0a1f307741378206a1ef043c91f814aa1eb067467b4b77822e2dda865c23721630a8417580550565426e1ae8ccea113043c0a7420d84ee083283ec1a902a1372e2998dcaa0f710842265079899643e283bc5230d5e22c2362c457098e1b12350c135224d193632686050d413b4e1888ed2a0e326fc26889b8a0cb0a848b94c5798ae0c8c60150558a521072823d083091d207e3aa881ea03b180c6da501988d212ea803c2eb224d3fee18687149fef191418685211b393fbe2bd87370b253f8e44e84b49f6701645fe4f67a21614127aec0f5089938460cf8e109dcb06040b54ee1832e12746654929885e24a276bc423093e24a2752c42906ae0e9a749c11712710d261a48698900f065c4034e3f86aa0ed423a83789c5f00841f44e1f9f9e0aec8134e1381e201ca6c9cd9305cd37ce19782009bc3146438a4917802e245a3fdc15d0ff5218675288609b830a741614db790b6364e29b88529b1f43640e74d458a2e13443dc463180d2019c31f863105c934d628f903099fb14946e043ab88460eaa215c5310855177e2f585de8bc317ac2f04cef8a5246f2567cf5d159d224e2f5889299b3043c4974cab80be468a20bc05f21ed105620b869708291f1e1e0803f00e10a4e32387c6851f0a4c14780e68d7b144c35e4049809201ea1cdc0570735325e15282b2977f05745df4c7f9b1e19ba632c26d1c65316e29a911488370234049841a96fb051c1724b7ba44648da58ac6330c6a048236ec0ed0db9249631f863105c501f60f7807c9237439410f479781a237821c2cff7192e34aa0f8c667226d03fe0f9925481431e5c41e407d8b7e0e142608b7b0bee01f409a8da5092218e464c8c5b124a005c48d84cb122d01f61c284c116f602842fb807d16fa1abc8fc857480fb0e1407f80a10bee2c5465786af193207cc7b390e500ee174c0f8807d0cd92c565bd80ff0bee31943578b1498cb0e1407f8c730f32191491490d5061e36742fa8a1a87ff086c11d43858b7e17dc1ff86af01fe028463290bb21960e147728ba898cb17dc1ff86af16f603fc58acf6716293176336807d0ba52c9e5938076962b17dc357921d162a187a4b5c5f50a3a3dea1ffc3ff01fe2dec05081350316066c4b58c5b96f604d46a58c5b180a02840c580ff03360e5c0f592552156420c6cf811705e613d449386670aa212fa62dcc05092a11948554c05870e118c24a4b158c3a07c403b86988eb3198c71743ff96f602842fb85a5083a03fc58a8c0518fe0ffc3ac4c598d4630ce4118c318eca13b2602cc051a1e146466c4c058a2e14746774ba183162e3e0cd9132962b02845bd84f70bee2c542d2841b01fe16fc90e867310021dcc3cc8b8f1862157a5c6c0cb01aa071258acb1501fe2dec05085f7083a0d744938ba8962b02845bd80ff07da00cc2df8b8d0bee13dc5d08d8101ca038c21a833116292ff60498c58962b31948998db696272c4c28e8b148acb145c2b24b8d96f603fc05085f703e207a45c6807717f92fb608081c4971b17dc5d48d81070a10720f4c0e503d12df607f8c73195e1b244018765245243549168b3909aa2c825bdc5bf01fe1a542938b7b0bee249c30f891d1bc2184a5bdc52701fe04043db81c4809b01348724b7783460532479c5bf1f091ede070916283e3226c70941e981a60a6207fc1b90d620cdc05085f701fe14ac34c87b704620a548bc824f03e207a403b9275045e4be473a90e51cbe3acc8e582510dbe44cc33685ad0d3a154421888c5241607fc14547b78d6217dc29586990c7205d40da81af018e174c3db866d00fa01dc6c98b2680fb43ec03e82350c111ede042829124e6459c03b85ad23c2028c954869d083e10d435c806303fe03bc2d2927b0d3647b40f2c04311e503fe35880a10bee03fc34c81ef035e13dc0f292530d9e19b42e99229046a1824312c1d70459079631786390dca0a5c148916700ee1b3c0518cab086a12d207fc0a10bee03fc14a81e9049e08bc1398db481ff061c0d7852d0a1a1ac42fb80ff03ca0d448938df283cb17dc35885a50b7e13dc929834305d620ac0f29229195e191486a8b8d16fa0c2c6ce41e596ee07943128c0518ba0c8c82741e597da2dec3db8e1f03c92dde59386730ffe1d5430f8603095633f487a8b771632316c6198d35189933f632586450a6a41e467e8d9d06162edc6288b1718a615fc2d840ff89ee05fc0c381af0a5a14340ba927306960d1c6a282b3224e) (q (ReplayFast.packedGroup 6 0x1c643e18227046207d45d4858d0b4a3be477a835707b20edc01f837aa417084495f51bd83a225c478082771dd6018408b8ee904da3bbc0a180b701ca021c0368033241e475421491bc92e302dc0e881171dd2021c03689711dde09a49058ef71dd6018421892d524f5482e08b8ee903a225c4777826b1de6099c77682fb04d23bac0e580e500da00cc8ef82270bb646f65d48ef892e323447758ef10232046c01882d3237a082a468cd731ded02de0e880e501a2045c774806d004a00ac05b819303223bfc7798a8924a625c413a8f011c923bbc77582111dee23441de8efd095a482a0e8c1d11de6003c19a82cf1de14b1e21a8ef8a1ab00c411741d1822e3ba4081803121aa074438592d7087210dc9638efea5af435408d81191aea206430990d4a58f3be447582fb258d074696a81171dd206440e88eeb00c2021c03692b703a5435686a92d59a823bea963c22f1dd9435678081171dd206440e88eeb00c201b40198031045e3bb40e582fb258e089c2ed8ef9113a4352963c08700da477c963927a83a314e40e851bd9aea003c0a88e118cc646f2130c03104110746018820680db09841288031040e09840e88f0104ca01b20e8c26104a200c40e842619dd6095477782611de6094470852d38ab6109468d52d1801e0532967c5db1dd93f7e1538fdf20014b3603883bb1ded4b16213826523a94ab677981951dce06447748117001e44ca8afc4310b560ea2709c2111c251ece007925302020f442b69023038911c60078bca875b0eb40cc8ef322be09ac0078d7508e10eb6218825f01124ab41d685ab1f0a3baa1d6c08904be10c495680631a8248e419786ed24fe0eec00792c5075a3b9c24c8f851dd61ecc0a852ad80c6350491c832f0dda49fc1dd800f0b4e1e8c96283ad002a3b9c24c8151056a080495651d187664742659c25f1965003e0078ef6a2a31c9c2254d4181e61cc2007c00f033a3b9a3a3c07100120ea20adc3b31605003e77d8423001e3bac929819b0342067c7248ee91dfe3bcc07984a102b5078e18487468353078c117414381e21cc2036cf5d1de5003e0cf8ef303423bfc00792cd2575003e0cf8ef303363ba400781dd1a823bb2007d25301c2391c2dc8f01035216e47808ef708623924036800f03423bfa036c0e1115d003e77b84a11e02169c0c682b502861c0c93f92c5075e01b400780131956099412f91511de54b3607081d083533b9c0d48ef303564352964c52309294b1e2138efaa58b12841d652c387763bea960c2b5040d4afe8608e48a57b04047775151a2a23bb295dc69f1e01051613b8f0101ca038434f85551dfd00460ca805f057600348ea9201241e0044100400d801600340a252b984ea1e1477552b79df6108c77b47cf86821f3a959c4990942054a958c2b517963bc2957d18f1de10976044825d23a94ab677882d31dd537f63eb8dfca55706ac0a651d984a2094c12a82591dda3bac8ec8f00a2bf0d04778415382a63b9a811c34b1de13cd64b48efe8fcb03cc039477b87760ee41d98e491dfa1b8c77a41f78f0a3bac0ea80f50ef61e2c3f291cf0e4610c403183bb08a207dc2d390231c8e3bb413a8f351de60654773820b0a730b4c77841f7877610c43d19305075a07dc77c853905b63bfa456c25f115924de133893686c710d41b15151a1f23d761668ef08f8b02243e24d739df61e162f28731a4a639222f2c0f504c608441dd88d08807108c77d435b86b63bcc0c881951dd23b9c74981b7128d0d6e0c68d7506920cc216dc18d01ea108c1ad83a9239e1e3c7ae845107e2155c667894700663ba40c8818f1de63b9c16d814a86b70d4c44e4233a2a23bc20fbc3571df20d5477a800f04b203d421180630dda042c393873107e211440fb860d0b4e16ac775823321363bfa119c69f22423bca0fbc51906ae0d541ad8015001e03d421180631ae617b420187850ea61cd438385e504660a2c18481f6a2a30f8c08b8ee90322454477950d58d3e3bfa3bfc77f097d20662db8818a0c3435476283bb20c143561d983b71db532be657915f21aa13545174c1793062624268899097a3449c5e7c05502712eee5dd8bcf064630625ddc31b06322eea5decbd106360c645de4bcd979a0c8c60b4dafa44636ba953c52d08254a9603f8470a54716f42e852a180b20e82850c0eb21411ece15a87b2a0f70fcc83d4d1b81e6346a94fd24d0899105e3bc84172537004c1d35165834e459294cd2b913952ee618c831b17714a4e3298c58a49f0c6c9274de786220c2454c44a59bce1292948c4052135246629a8918a51711847ca528789f608f2942c5fd2509378e3578de2a50b14a41c9841aa5030e3c419527d89ca1f6a465c6471195352e06a80cb038a149c6a5527981ae035419850ef811a0244877450588ba141293bc5fb1bb5405e2f685210e293eee7dd88929fc33f8428a851115393f8654f851f187d2a865508c4d0a362a7a550c5150a1e2a82644cfe10a3614546444d29a02e2bbc28a8d2898b30c6462c509d8626146c38a47d3a13a165a0a0c10502811b1e36387d2a4e30bd428245958b2a3a923b4d16f0ed135b60778ea507ee35b2937c195199549b62bc87eca4d303cc3e351558bd6455263fc65118fd498e2688a509c7f011471f52618cca0ba22d8c65b0b6148469088c4886c70d8c5d4524585c2) (ReplayFast.packedGroup 6 0xecc3f840079dee3bac12a80631a82107c0698011001e1e14780843708723be477f808b06ae1dec03692390efa475419786cb239e0e9c959849b056a3bf4003804b1c9101b6008800f032e3b9c929806d1c923a943bb927f065e1b5408f8006828b350413a826f04ee3bcc7768f01032a0224962411f856a052a08dcefd077a463c4158ef305a63b9c24f8195082d04360a6814b095212bc8ab40b784ee16e4463406d8022003c58040119dee100c77d810d25aa3bdc929877b1c92004493f86d500e9004677b877b005600940088f0102c23bfc08692531c9202dc773806d00be046c08f92d5041e203430a800f0872039c0198ea5074e3be41aa83e91dea10141ad410d80223c040868eeb02c23bfc012802b24a6319472482111ddd004608f81611dfe00940a28eef1df6046c05b8ee7021a3bac96a806d1dee16ac0088ef3005638cc1a3877b086a07a44c98ef90eee1c8c12192cf0c19051677b810d1ae63baa08fc11b021a3bac77b80b71dce01b496a811f1e0216ac0088ef304d63bbc95c8efa823f046c0868eeb016e3b9c036810304f209cc7798eed032a0aec27c411ba5aa3bdc05b8ee7093e3bf424c810d1dd6058477f80250056046c0ca8ef324a615b41148e491e02047c77d85e51dde38cc1a38926823f03944b4411b821a3bac77b81d11de6046c13582791dde35cc780411b8932051405b8ee7021a3bac08f8ef1056a07447798ef7093e3bf402f806d001e475490481d302360dec108815482370434775811b1dd202dc773805f00da00c43e28eed0dd637e49398231066e452477741d383f20e9403a8730823f02dc773849900da040c08f41d1816e3b9c24c810d1dd601b408182bb023f047c780820f1955047e08f810d1dd63bdc05b8ee700be01b42d5814523aa473c9078d7304023bbc00a83a91df60eec0ab8e48828b058477f80250056003c0458ef9086a074a08fc1611dfe003c0728554821b043413082751de6046c774811f023a35d47088144821b058477f826104de3bb4044806d04d23bbc0a180b71dce09d4779819501ca040c018800f021a0742130c11b1dd2047c019801d004a00ac0188d75040e08242da8bd4845310e44b44227886a4322110c5570895058601881611dd6088413a92c102c23bac05b8ee7032e3bdc250806d02064b54900808924ea3bb2110d2d51de63bdc08180b71dce08840cb84a100da480410792ba8443058477582b5016e14c408d8ee9023e00c41058207069a05120b0c0b71dce058415d82211de5058677b81611e0216ac05b8ee7032e1284036810325aa0034900422184423bbc77b81611e0216ac113800f2561089e77b80b71dce040c133826b1dda3bcc15d8227100d058610792d502c1088605b8ee7032e3bdc250806d0206050c4688f010ef2083e018808921023bb20b0c0b71dce01b40cb8ef70942040c3bc411b823605820aac6bb1c91046e0aa8f0102363bac05b8ee7031e021c77b806d02064b5477d84231de222646558eff056a0aec3e78ef282c302dc773811b1dd6083c15d8ef3056a3bbc0b0800f0669083e77b84031dde083c779814302aa3c0405b8ee7031e021c77b806d0206480424c84a11dfe10e447d420f82c2050c95b83af21aa3bb20e9c8b301cd05860a181551e02046c77580b71dce3bdc13c82731de63bb415d8403075d055608d8eeb1dee074c0aa811b1dd602dc773826b1de60aec96a816082ab4b5477b811b1dd605540e9cd731ddd055605b8ee702363bac0b08ef105763bcc0aa847082c33bdc21880b71dce063c0368087020632aa0aacef7086202dc773818f010e01b408182b525aa32aa08dc03102c2046c0a1834f1ddd046e0aa816103a600c4107826f04ea3bb4779811b075d083e0b0826083a73bdc05b8025005600c4007841f086210bc7808eff04ee083c07382a9024211a445941618062058413a8f5d040d058696a85a71de616d42dc81d31dee3c0421880b702aa2c54773818f010e01b40818033003a009401580311aea480424c84a1093e3bfc77e81611dde1bfc1548bd505c6420c33f84f307921eca0b0c0b71dce169c77985b91e02074c77b8431031e01b40438103240212640a28031075e3bb40b0822904623bdc21880b71dce063c043805f00da0c6414541619dee02dc7738087031e040c0369201093e3bf42508eff00be48e4110927b22f60c9417c8160875f3bdc05b8ee7010e063c081806d2402127c77e84a11dfe017c91c822124f645ec592870505f305d419b82f883a73bdc7808431016e3b9c0c7808700be01b408180330062003c15a81d31dde050c10390f924f61bb40728eed22f649fc17d8ba91df20d5c47583af021a3bfa1bdcbcb1ddd001e003807284db08447098007800e07ea113d14f1015074e134803125810746900811b856a082a05bcef703a225c478082771dd646f41398eed003a03441368eef2416150c15a800f02a207444b88f0104ee3bac1398eed039601b400e826d1dde018408b8ee904f23bcc17d8143023202dc043811b020600c46ba822702ce1c34385928d03a61f0c21782311dfe07d425988f6844f07444b88f0104ee3bac1368eef00da01840a180b7022e3ba40438227080649ea113c1d112e23c0413c811704e63ba47798eed05f6007406882771dd6072c03690c11c920394019803123be)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x3652201c05500a2062a1fac1cb07ea1f0a1d7c37508f50eb66e086c70b610e5635481e086f703e41adc04f01590d3e9178c9f0c850d365da8bc8865f14d44ac43258bea17c45cb42ff8abe1ed428142f989a240c216dce9d200a0f047ff42d5806200740fa42c98e66164a163c30d20610a66294915a851b17e4357909284df17c42f58ce484db0e541e3426b8d2a1072134c2a105d6401c1a882e100aa3e32133c35d175109861888309153d097626f84b68467147c55d4229a4c628ca113c093086a38c2107c69306a1080668c85371a4d07f60cd925c83ef07dc52a8a370986290a0fdc1a70a9907de0fb9183145d07de2688d6683bb286c51084d11451074e070820883a30a541a8415fa0c20f047674155833606fa036c06900d9054e1b48fba828b118492a41438712489a093c6f3024d04f610d829d06460c2c17f411b86362f92086c633026a467491440cd89ea124205bc30f052501d601b9083070648a2035cd2319f6343a025c6011979005621281990ef9004613c8e34801f0444772400ba5320c6c19189e0800f09a43909007053100160028007020247647774005a56e001400592af1dd5002e005800701d20044777800f066e0a340058014801f001400380d1001e0cc200ac007058e03a49298e4900ea1dec77b40118202001a005c00724a6392410892bc800b0054773800701d2494c724805d1de606540058eef1df6012c77582bb0009002e00592531c9201ac108801103aa3baa035c00701d2494c72480151dce3bcc0ca804b1db23baa025c00b03aa001c06882068023001c06892531c9208441038eea80173bcc0358eeb0096002c77a801101123bb40ee808b1df2001c0668fb280e715b4113400b8096002c00182b5002a3b9c0ca800701d2494c7248efb07823ee4038404b802a3b9c0ca800701d203449298e4900ba47548e78efb00e63bd47238ef70b4e012a039c007019a032c0088d751de20b2416a806d83aa37f2035c2b5002a3b9c7798195000e03a49298e4900ba3b641088eef1df60016035877d19561b2c00292cc80d7001c77d80151dce03a49298e490112002c776813d0eda438477a86d10f8d005600381011dee01b424c806b0d9645bc0398eef016e3bac12a92531c9208448c080111df6108c1d3801503f60ad41f14073a4a64b0c724406b8022003c0a592531c923bbc05b8eeb042201b424c800701d2033406580111aea0ad4333810d1dfe12c42568efd077a01cc01f806b21ae37f477a410d84aa494c7248211000e10bc163877b02c209b40048d470e3902de008800f0a72052a003c0071ded01ae008800f02960b2c77840079df602dc0358eeb04aa494c72482110286003c2f280070776108c780810d1dda024413980e700ce3b9c0a28827023504360358eeb24a6392405b821104aa108c0a183bb03fa169c2f28f01000e043411f8ef2828b00440078d75031e3ba430b8615090e1a6208dc05d232504360358eeb0396022421192531c920eec05b82550422050c02e8011001e04348ea880d241e12640a981fa821b108c9298e49077602dc0358eeb04aa0844008800f032a3b9c08681fb0e3a46043658e130012053424c8d46821b06540af406b816e050c9298e4900ba00446ba806900d6035c128827704de09d47808eed1de6022477d84271dee0eec0ea81f7021a169c2dd860d0d3e176c7788eff1df2028c16d91d11de904369298e49016e050c035825104ee3c041378eed1df63bdc13e810d084e02240078ef1023619fc2e885f70d7e187c2b981c4821b01ac0ea80d700d200446ba8ef11dee04340aa85bb0145043677a92531c923bc403582771e020ec477d842701ca01741aa83d1021a20ac1698ee7028a473c1d3849909423cd2086d2531c920174008800f1aea169c2da87a3021a473c0a28ee682ab01a40088d751de2075441582d501470aac6fe406b9df602dc9298e49001e3bdc72385a70b723c0412c8ef1231e22bc1698ef31dce1a7c0ca8eff00d63be421a80a2816f3bbc77b815524a6392477d8d410776108c0e98ef9260a473c3c780b71dda11343b68e26816f3bdc0aa92531c923bec0e98ef9260a1ddc197820f016e3bac12d880b040201ac0afc2b504663b9a05bcef702aa494c7248efb03a63be498287711c4a074400780b708a63c04047825f0bb61eec774806b02be23fa107c1d31df23bdc9298e491df60eec0e8800f041e3bac13488c7016e114c2e289231e01083e0aa92531c924c143b891df0396096c03586191e024ab4659826b252d054e15a82bb02a5080621192531c92350402e8ef106823bcc95682bb04ba483c40541d383a2003c04984531dd63bdc0aa8ef103a60a548818341004e00640338ef303ea3b9c15d85bf05d6238a0e9c6191e023bec30d861d1aea1a649298e49126e3bb41d68eff084635040aa929112ce3bd20e8cef702aa494c724841f03a2080410786191e023bec0e98eeb1f0a17142df82291df210d477f83ad126e3bb2114d2531c920eec6a0800f260a473c3c7845120f611342ab8ef507e20e6429581c283a708c420f92531c92090c77683ad0396074a107c2950403408c0f441df9f0a1c842df90ca83a722b477f85db258d07466ba907482c30eec3f2415582aa3bac30c8f010b563bda0aac5a71f09047e0ef820880db0044968404b8846) (ReplayFast.packedGroup 6 0x216c46a8b7b10a5235626f88d496f7131c73888030eca0cec184883e9243155c4b740dd908a037406d82b506360ccc4904b479c3e3e22592c135110e48a2490c067164a3e0424f902691ab451471548a9925a211406e80db0b9e0ccc46a85c30636005c03489211be222a2592c06900ce2c9246ac5cf11a92c968808f8a9163148c4584a978a4615d2543c4eb05cd25c628a8ffa92cf015c66f48098a3640c23fec0591aa11f9e185830d14ed06a613881a88fa32d1c1898a868de714ac24b46ef829612fa375c60f248d1ad61fb879e87470e8c2ef44bd8bb6400a218c6af0c3d0fd6042808b1e2907c633384bb0aba18e432081f0813f10841fb844b249a027a1f7c4e506d7148c24b42fba10612520f8c1f116f50a2631e8a9684ef180485d425388721552123c42708a1090e0d08574844b146467442238396096c11141d98c8a490a092c0870fa104766538cd506e633c204dc4271c11017e02080ed046a041c0bb87e6800f0acc152912707c6026c7ad8f8700be001c08e9005224e0acc1b581d9054a08c412389711fda3ec40448253031e059475780f1024a0fd417d8fcd00d220ac10385a704ee410c112927b086240d2112d1df044a176c81d8fb3206a40bc2188966824b03c4129902522763f3414484bc823b001c04d9258800f3d6c79d80411f0e041404d800704620acc15281711f6205dc08e900501da1f9a08ec09b000e0acc15281711f62449c1188f8704861c847f68fcd22ce0fd481240079eb63cec0208f87020a026c1f790050202001c7e69167204a355c37d8aff023a04921f7cf5b1e7601047c383ef03ae19ec11586eb1f9a038481282bb0d6a3ec40bb810510121c0235ac09b1ab60aca1f7cf3b1eb6026c7f683ef023b05dc7d88171023a0aca1f7c23501da3d6c0208f87020a1f9a1b5c09b00a203e4055409ba4a6026a13fd0e30fe1026e6598f5b1d5e00f489381751f0e041404d8c47024a3ec4377827f0df201e4368836b1f9a0fbc25e90250ffa40121b5d13b21f240945928fec81373d6c01e8175020a049413f86d10de61b6c377805d056618d4320912702fa3cec04280eb11f6026c04e8231196e33ec802902f24e61c841b58fed0d6a3f32623c2b3054a190489381751eb606e40d7814b1f0e04146878fb102fa3cec02081250dde1bcc13f86f90db61b449298eaf197a03ac67e88fb01364094623823124de40fc67d8499245213ba687cd0f24a63aba687cf5b020a449c0ba803d024a1bbc13f86f900f21b4467e902507de2c947e690f91fd933f61a39005097a44ec7e64cfb83b201647354cbd9e763abc0758f5b008205d41d883e31d5e3d6c70e8f86996f041407680411c16049437786f30df21b6c04d82351fda19ec8e58fcd1aae4092659c2b3224e317615283e2988f0ef481a4c31a16628625f9c089010a3ca2164c30f0be60a0416441a7834e10d4899803317511eae29a87aa8d4b194c29a86a4862f0c5c85f92128c57191c8aa43018e921ea4180862b211d2af655e8515197d006e00d920497970c645b649938a6a264a5e4c53508f50a26108828896db0cec92886c89667051c0904b299ece44da23dc15d0a2a11ea57dc0d724462bea58ac31b1f052bee3338afb1b5d2c062308dde9577146c3f14a9782421bd218bc317226d28ae52785eb14a5264e18c8dcc835318d431d8641035125c608e817092d30c8c88a49598a5244323b6c5f10ed90c163298304927f0bc46a543ff8bde0ffa49bc5131fe51b7627291ea8323064436e47858a461e120adc42302b524a61239118924714a48db490fa2f2317247fc5f91a8523ee075916291ef126c49448eb8d5633f21bdc18506f5238e042910a91a3118491f48c78bd647fa216c66708590afe21c82be8b2317c42c848b38be2453244cd19b14991eae28b87aa8ddb1bb47c7488f8aae45aa414c51121450a9e1539000904f17e46f5480d996e14dc65f480b81f235da02dc0f900b5201e02a911e8fe3063c8fc47e580a60d74204839c84e709cc11547cf8c6620a20afc15f20c20ef41dc83b51d85057e0af87cf07860efc76647cfa0b20f1475f415f82be416a3e3cf7320691f1629184e70d5615d2099c133025a1bd23e1c6af1e9906ae26e81ab03c11eee2fd8d488f6b1d0c16147b38a6e1c323d1c65b1b811e6e9188e708f0f14ac419478589ce12423bdc51502ba44423b6c51d1b8d1cce331846109691cc63228d9c8e4715e42d8471d8c8e15e42f890d9111d1c36487893f1da5057e0af906a83a31ac40e8457f8bd617cc5b643058afe0c12385c3130132148484c8240845f162411747058b9601f2376c6ed099a28aa376ca0b098e2832370cc47221e28ba363c5811f29183625d810f18910f7617182e504ea047a0d5c4611b4a123c02b839d00660d841ae84b5097606ac8ac814b07ba01dc45e45e585422fca2ddc29d2595164e3c385b08ae71ab417884e2889b108c22644c38986370a2afc04306f21b8404e454d8ce630c44014543899639c229cc3192449140e150864289f30ac417244878bd647ba106c5b9041911ee894881b0e921ea48d4830088e311c453a830914e511c6187830b152d099e21a8266880b3b0c1fb8ec086df10141b78b3288a7007c018813886df3dd4202836f1651105e02b8af2880b1e6c7ba40b181f202c20b0c1610846)) (q (ReplayFast.packedGroup 6 0x24c44e682230e52130432886b10e961f9c507830d0646191423d853f1a4614c42f882330f86328a3f3c323198214541868ab91982388423d8cbb0ed714c4119474b8982309c3a58cd50c8a372438a85eb18551d2e291831316a630ac2fd8d7f0c72220c716472b81ba25fa394c6730ff21d244bf89e306460c343a591368467148c119458f89b22c02119c4d90ae9088e4e680dd0466088a2a2c30d179108ce3f489e31b920c343a4874b2391088e4e6893101ba19cc3fc87e713c6088c11986730fee0c8c3fc8749061a47240ae86c30c06421c3b58cbe84671d241868ab92391088e33987f90e920c3491b91c902ba0a743fb873f0ca20c8c1618d3d0d8610cc85b81970aae2ae418686510c8a08cc65682c718da163c2f582230a8a1ca43954a7786260a4a3f3c6730ff22afc54c83230d86180c6da87e714ee08cc149493181ba346441d8b6d13ed1d2e0ae8a0e82a736e43a540dd81ba30845ba8153142214ac26089312199054e5a48c2319722f5c19186730fee421c62d87f90c9619140a98cc297af19cc32587f90c8a33240a9c57b0b761154295813502a612525a4cbdf175e2f7433987f7210e1fe45ed8cfd1f3231b43018db516912dd66108caf18422f5c5ba8c2499730c8c33987f7210e32e25bac3230ce61fdc8438a1118b6283a3b5c32318b61dac6368db516e932e66638c5b198130966108c23984a19cc40087731b9e308a638c5eb1fdd2f5e6108bd698db0c2c1494bd797ae19cc400877317ba373c5ed4c218372037606e89e3184227dc636854c901b203429a853f197131b6260852b126230c2610c9e301ba27dc2a684c105f704d417d87da81bb27346a180dd184232bc2a64c2198e631b469e853518d503766a1832d139a284c06e89f71416153446391f081bb149c357829d0ca219143448c21061203743ec807718e231ac1e9857b08b234fc2dd85311b42368a6a1c9cd184e19448d38c2a9a8314d47004d2382ba145488e4c6985f612424b3c96701521ce255cce8d198108ce1198d2315713086610830918d1348e28f8515195934669278bc3249e0c8c60647ed8c8e1fb2687c51b03b11e6e265879a99fb2f742878bda99f711845434ce990921242666cccd1d0a331a66fc12104da00da66aca990a2a308a65ec495196f119423181ed1967079c01b483b9bce20ec6064ca78b7216cc9224151833a0542632c0d301c606f239cc52b092211945d043f987f21ce41fb83f31e6d1ce681683fb1e71006600c873907e60fec72b43f99e7640ec1fc902e92cf14ac248849708ca118c5c78966988f1254379846109e9229e09a86f30fb60164453496792ce0e725fec19f19ed2f565bb90f481bb0374606830f16a52dee15587fc96c3358487a42fb826a0bea57dc63d0b790bee320917e802f005c17d41f1802e07c2144c0170511201e00b88069513005c57d4133802e04ca113c017044d1bd600b86f4950f005c8df434f802e0d3a4b7c0171bf9028e00b80a292b7005c7d94011802e004203ac01700e924b600b8bd48b0b005c2c24921802e411a147c017051d246600b8c64922f005c5fe40ff802e03fa2f2c0170bc9237e00b8d9e91af005c91748d5802e488a43dc01710f522ae00b8dd69153005c7194897802e35e2437c0171b19216e00b8a8890af005c8814853802e42aa073c01701cd00de00b80369093005c841479b8a661e6a41dc309061a2aa23e7c2cf20f9163e3278457206241fc3fc87950b76163c4ad476d8c0237922a1c76d1b3108ce2888232880b44948a3911685cf19440ec40dd86160c245b040698bf242ea014c3830e89009e00b813124650096087814c80331014729401781ba00a417880290032009400b8215122d005e00b802905ce216c48c8025805224b400c80290a8600942758a8701ba00a435684e31b6d009606e80290d5a138c2e3806911563f3a00cc019093200a401284e7004d009624c8029004a009e6c9885a804b037401486ad0d0218cc01380199092006442d80290a6e0b9a00cc0dd00521ab4012801909d61a0431a81b9112d18c61db8fd88a87150c260802905ce14c47158db68a87037401482f10982037401486ad004a006434086330c6a06e41598139004f148c6ef85a5004d0de61aa837881bf17f422d40db8be21af2033c6b112b100a6424802910b6019c43784cb0a8620043b98dcb10ad019e4378067005218c406f80db10a6154471584c1107518c60148ed480cf037446f806900ce0bac3e786310876214c437806701ba0bac03482df062a00a483c885a907f1ac46df402781ba1ac446f8019004e1f640fa483b907e34f441d4445888a45a21a2c3450d3121962fc8d968053037446f86b310ca1f642fd88df1bc61494014486590ca149429180298ae200a2432c8df01ba1acc6df8019004e07d2430c64b0a42076215dce7d05763af2422c76517c9037642485cf01ba2124034886f05e61b243fb9087108a44a4298886110a6199c7158f5909be423442d88570d4a2192422c845063220fa430c86f0d921fdc84391290a7e215a427c1350de517fe2ff92148053172c014484b8be215e46c740dd909222a443788d5109e25bc425885309ca0374906883a9097148c2728b0b1602235c940884b06d2218443248d5915221bc424884500d2019c49088d5062a0b7c18d883a91ab) (q (ReplayFast.packedGroup 6 0x35c1b381610c3a0f3c18886af0bee0ce21e7c1ef0ca241fc40187650ff21d241e78a631eca299230ec36703810f3e08d897682c3035c1b381ef0ca241fc3ff87550c3a058423889b313f617bc69a41618cd60bcc06b836703de0f3c2fb81608c3b299c18285bf15690c160fc8304879f19444be8c4d136617bc404436781ae19ac03e85cb01ad0d4e2f68a2281af387406b8a010ca241fc401876515662eec19d41618a46378c6868e131c19035e70e8e3101ae194483f87f90e92380206bc66b05e6035c70586bb089d035e70e8e311bd619ac17981e703da38d406b852d02c20f3a06bce1d0cd638c46f58e3503da079c17983530566190431a82a5207a035c31f86350c82009c6a5866b09ee0f241b340d781aa035c95290ee879f0acc31f86350c822e345b08ccd004e13dc1e48367097e251c60f43538ca219ac83f8e350ff21e5409181610a1a0d4c3168a4686a73dbc621830905cd0586157812b093207b40f385fb05e62e34666832d1776009c27b8e0306a6119c1e483cf0d3220ac80f90211d4e409430e8fc5007e0584724c2111ff938d633582f309e23332719c935122e012a6f5c6510cd641fc40187650ff21f041798b2506d22eec6f5833a8ffb04d43fe8b248d771aec10f4e319c3a2802715c5c51935389e1f784e523d138866f382e69c3f379c0ec4e1d8ca2431a709c6e3043d384628d8f969c1738342274d0d9bc618e410f8495129647d266bccd70a323432704c309061e2d52607cb630616303a404c80913fd381e31a8d4a9c0327047b289ee9bfb25ec4f785eb0a890c5e2f7909c84db1904136424786120c5a05fc0f5048d003605f800c83bf0a540ef4c059ea230126b9cf511ae52de67a88b7887eb021c1fa492388c6248a1d6c65b075906ae32f81aa875f17c41d742ff8a1e0bfa197c50f065d0be628b82f88137096404d4df98c7a43420b0c3bb02c1003605e800c86cb0d945d44c97a112325c0a74a85950a0c4c1858aa69bef0c345384a8596be0c345424df1861e0c244d84deb861237ac44989ee9bd70c244f94de79bce0c44184897a989b31344be4de792fa0c344f04dd7861e0c444bb4c1d983a2aac1898b62983b0c3c1888a78956f375c60e830d156d2bee3198afa9baf0c441848aa69b9b13345204dc78bf6378a6e1c37f2175370681e8076974b07b45d24db98c861f5c242839a9b6f0e444a54daf8562467a67cc07704ce12fa566cacd0a2a33e26d2c5151379368e28a81d89b431904491826c98833d846d0426d8546220c13688d6987f30fc2878c409a13454c6844da1a08234326cfc51b14412b2e67e8ae70a262b2a67ec5150a423392577d03915de1484676439187220e04441884924f93066247849708c6220a551ccfd14ca0c4c57a4a8195022a8c1898b5a95030c2c1868a8095672acc5518311183136764e0830b13dd2ace184830d156536668e18a4e9a7f14ac69f4d95949e146c4c5474b8e9628c26c9c12f08c6214a6c7c389197936361c78c05826a48a40f98c049a8709246fb477b88ba14fc3bd473389b61cca691cd430a42348a6bcc9d709a227426bac4db1b5934861798e02984b3a046124b6b96d60c3c1848b5c99ab3da466985131a01329666a8ca48403080429a8d2085f713940dc82fa9a7f04d48cc4cad995a34fc5594a839aea2a0c1868b5c9aeb0c4c1858aa49ae704d45928d67856635861c8838111ad2d3e5a789ca9aaf0c2c4d94d4b8c824842013c02711ae0aca545ca8b0a3614845f44c0993a2147c4bc4b318d1239fa112c2251662146c5344b4f940a26cc09e89e0969b30245a685eb169d30262f785f3181135262bf8f4f19392f3e15982d5179d2a2e545851915212bbe81c8aee9a8f03e41274c0583d621225bcc52b026a3014248846510a52dc66a38b710bda2de26a3c5ef0bea32a2597c601165d350e5718513158d34fe1898b689a4714546704d03960a1a8a67ec30d0616298a66ac309061e2d6a666c32d1776409a664c10f25552e5624980170a4613d223fc59f08fd223e4478f6d0a222e52663c11302710e5e1c38396998721242474b1f81a602aa496c3f9163d0e5e2c083971259330628a852119c532fe5e480768dd31ba47034c3d987a132c620447f88fe190a3f7c1a50fdd32ee771824e8bcb214c2c185e49973053417147e78fce28f2656c30f06222a02652cb690616306260dc50f0a2e340a5b5cb6b0616306a651d1c1149d237e1c088de960317c46f0447188e22c04626c30d06262d42615c035004207d2613c461097d309668f8d249847336416f4c2185420bac86582e097bb432c5a9cb5305c92f5e321869109212f26416890e925b21244964b7585661ca45e84b5385420b3c947814c910704dc4414b498a5618f4099849096030c442384927924e0fa255fc5110a2e313255cd23d0921234646884d9073a2c02395c2e10e560b92088c11102e12a1e17586a092632f44229814703e11c2e2fa870a910704bc01b47e9850249aa3f3c4c714611d2e28f851115c51cae194814c8e53043c17243399cce3dac19c454586224872233c467150d11ee187873086030c341918c5b0a6a0574180881a81bb037450c4223833e44f40df40dd81ba24c44e682230e521cac23d89e3199a283c18683230d6219140ae85451a4617c42f58ca50972256223dc72b01ba) (ReplayFast.packedGroup 6 0x186c0ef8b5305be36ac6dd86ed0d9e2d1c6cb850d13be27744bc85c1135d36ee2e486810c6a2f3a6d5c4f309de17242b88bcf0c76376a6d2c99b142a28644f190b5139903c60028b2b04aa03c2595d0132035103e35880dd1712103c0af4b23942e25fc4da8a190b830c4c2e04b2182be037242ac8551d21160e02a90d70c86201c2c181f48d8b2c8c59086c5165521567ed83c11fc91b4e07783ea89a716946b844bd897a084426944bd9fd212f4805463196de215216dcf7f002236d202fc83105b603c47318e831d2a017c72840f181e2084436945678c62159a5fcc2eb17f1368e520853f1495364e51a8a59149622cc5134d71a35a0e7a3bdc30d0ef5352e20e8d808e431c8489d83509a6b00cc0108138992f034407081be96a7325c1508ac486530a8433282e106520a843328b529a43256c1ae81eb073d0e8e1d190ec881f0e6485c840f109918c631883c107763f5a318c6311fb9001601e803b000934767298e590766395242ac8551645345674f83b31d4134261e083b71f25243e487835099af088c1a8484385d6210a5a7c6b90d360ecc34e47c78f8e2d3c7f58eae828b122c1c1814498ff29542648a4288fb11f475783b91d5511f61de847c97bb0a841948bdc98d30bc41508661064e0ca47238b528b0f18fc2c38589189b220c1594bf9a00e2f443328112969f37a41d98ea895c303948fb44878c8e121a562c2b300aa42f2556c3f919512a460ae84b894c716d439d4a2b99b614545624a058a32144c2908ae093a7149435787c311fe090c8e348a18a4a1abc35d8243114126e62668a3c92fb25f4290851314f925f653c851516fd231e5ac851116ad224e536851114d5218655685151901177e3e0915d112644ac2ef46bb9ae21f0a316caed0a2a349a30eca6f0a2a2cf22edc4d51a3a43fc84243af88ae0eba28bca910a2a2fe2222ccd70a3a145c676436d86da1112136c51f04d917062f78f968b7717b463c45459a12454c8e644d39d5a3ad42ed8e9485cf03cc038426d8a222aba0a2c26d0565035e0a289dd028a1944502866f10061d9406b8ed3131d035e0a28a05063631fc0a280d705ce28d42688a53140a19ac18786bb13890b9e0a280d7098219ac30e8a05131e0c44531414581ae0b9c0a2847313b22744269854488e7192c8d3414585ce272c06b84c108e617040a289cf0bda16ec4bc831110c1170623982e701ae274c26685458b962732239c2e71396035c26089d90a8a25e4188864b0bd6076428a89d48673147c288898685cf18b419c865101ae25f433787f90fee200c3a490870eca0b9c2398f6500162f944cb4473a3e6399c30285c113850b9e06b833912fa194433787f90f8226e4463830f0bde0b9c23985111126291a463c9c11be2231a4dcc3390c5a25f4328866f0ff21d244dc8f6513cd25f619c86c90ff21d245a748098cd6172c376462d8672194406b84c10c8a18b4515897d1bae19bc3fc923b101205146048ad905cd30262f785ed136d2026328866f0ff2375c26086451812202480b89d7182f4a1492a83931b26489a604c6510cde1fe491d8dd70982191489a838f181217bc173850d091e36ac08a846315b24a144294c098ca219bc3fc8dd70c8a25dc4dd9017099626dc14689be92fb28ac19c8651136625f462685ef1b4627f2515c62d01ae260e2608b788c5b0ce432880d7098228ac33787f90f821d243168461130630243a2836911263802604cdd70ca22e0c60b82e693071304889462d8672194406b862d08e2260c63488089307035c19c8a2b0c5a11c43288c090982260c2f782e7182e44b431c828c982f19bc91d87f90c8a2b664c490170a2a287a4c4c9870d7a26024c1c977138217ac6d282e68c5b035c2ddc4c10a8b19ac30e446f95b2145468a433983de2624316865101ae305c690866f0fee200c843876508de0c442a285e90671151618886510cde1fe42a2879d03b111be328866f0ff219144c589830af638b423785bb1bf9348631689890ca227ec50085eb12fa147c70f4c178cd6305c65185eb14ce0c44173851b0a3e28ba533c9fb09a227fa4c4c1ef131218b43288a2b0cde1fe440187c10eca299c2c7836911263b4c4c54a67945618b432880d714ce20241888c6998d233367478a3c98d317ac0ec8515141e133451c4a678ca228ac33787f91312035c260864514ce0c4480b91bb144644b4357909694cf18b432891a7131528ae8dd8a00931307bc316865101ae13045338c0908c231a44c48311199a0b9c2f58e85145533362868fc11b2926264c484d512fd31a6328866f0ff21914585835318d20c440ec90171b3d31a658583531312260428c8e20981336642f58ab50622076428d851514892ad64c484cb1309299e4be89ff1402146c2f58e2094c70c6c63f49d7943a13345044809930a13344bf43538bd60d4a316c62d0cd61aee227800b065a3482316c6510cd6035c260861d03de469c651461d8a5604d463440d781ae277406b8a051b7627ca19cc6af06710f3e07f87fc81af035c4e589950ce6200c3b283cf245a26ba1e7c0d7139619ac17983cf12f20c4430e81ef13b118764bc85fb0ce61fe43e085eb11263e5c70883690a1a302468689d6879f035c33591dd0e0a27621b3ce6900f9058631a84f71a9503fe5928f51070e03fa06bc65120fe200c3b287f7210e)))) (q (q (ReplayFast.packedGroup 6 0x210c00f817103e607ac2ce85a50b46005c348928b0e43184c35f4171803e118415882ab05e20bac2e886630dd646d424a817117491bae34b869110321afa15dce910f5a0aec4e740f190aa03c43d682bb160d119e3ac8467006d150e7518e59046a3a6224bce191ebe0edc7b14483885e1094766432987820eec80742a39c0a39b20efc2f103bd096e019839e83bf0bac590414588c217443318dc119f500e64d684d51349007e01c801f036a031a01cc2a303be172401c801f0546077c12d847d05e23d4409a8145056646c431d9276854700e400f8329054511f6295852d07310ca635882f10d021724317863522da0acc09a8398854700e4358801f054601f4194813508fa1242194c01f00fa00e435886ed07321b3c88642a38072007c295852d00fa0e6201cc039003e077c1788b2504b706e427741df803e06e427a40398d62077c01c801f164a06e437086cf0d32186c1a883150fb220fc0af825b0b864494340882b0c6a48d4151425b82be0ca406e41df803e0bac178807d164100e600f852b0a4e13bc01c801f0193172403e40398072007c29585270dc21ac40649127056618d434081de8193061c00f403982be0bc4175801f0a5614b42a1401f95ee1ac400f884305e200e4158825b019213044b185230fb6125c23ec63908c6016422ac9590739096e0f585a503e611f2064c01f05560ac4358884305e20bac01c85d108aa016424180c903ce0a543ec8849121205c41c18cdf235e1f3c3754171a05601dc8bc913f1dc5032601c801f05d60bc4421845500b2174435882d5236208dc3a8814f0dea0fc44ac80c90bba18240b888c50b5e1b3c2ec825b031e13d42ab869d0d7218bc21185bd07d618648ca866c89071744348852909061cac8d84455803e0bc417580dd0072007c15882f10d62210c1758721092a32f431c895908aa1e9452d864706b229844ef89f5149a26442bd8bf711851e965c186450c9641fc3fc923b0f4a1cc44c48ad919f91e9654290c715011c8600f82f10072148c39046ff8d2e075437f474595021cc237fc6ff041a1afa395c8191b691c8627a815e8cbb0c4c39846319d720ecc75d447d90922e5200fcaf7003d0b6623e86308447088c0e841a985b23a2200fc1a90e56025c01c801f0a461acc39080590cba1d1402c91b11aa2468435d465d89161974159863b1b7d1c8600f86b30e561c8401c85230f4a377c31986390c7a1a046f186b31b7e221e30a92a28f4b007c01c872b09ce1f1c06e85230bee3432059ce771a1202ca395c039003e06a480391a10e56122c35d85a523611aee2fc86ba8e5700e4803812f0542007c29186b30f4a36fc2df862f09021caa3d2c01f03521acc01c87a51bbe18cc5ee82688f4b00e400f84e703520ca686583290ba112068908f8506a10d66521853f149902ce72e8e78803f007c27a89630d9e02cc2d286b11b7e06a42868df5164502ce01c86b1003e13d44b186cf12b206a461580b300b20e72059c01f0ba206a401c84f5116604dc11b83291641007e2e186b1035200e400f86810b9218cc317863518560a641598137073a02cc3a8848f21a60fb40af880d06b1007e0d485c90072197433a89790a96203436c801f0b9230ac36c829907da170c0fa813700a2221c312835986b2186448e87a486b30d6479e8ca8803f007c86b84811aa125e62e4865d0f8d258e4b18c308e8b07ac1c389ae8cbb01642458d50835300e40f781a90cba1acc2fd8de30c5e22242e8465d8352083e14a85fb03a2067c5c881be835306a4049820f0d660a542fd81d11d6606ec00886be841f06a414a803903ce07b404989af06ba21243a289790d1e083c0cf86970cb91d163a290e71b0126be46b8c4c835307b40f38039052a3dfc2fd81d1109206a46f181bb0c762e2465d82b3135e23fa0d4c19f0bf6325c8738897049e45f435f81a9103126be1c18882910f221c24a465d83da079c0df80cb0b0e32f442482af091e190c32e84f492f313d43568351192e439c0cf88971712093a4b1d0b318fd22ce44384928f5b3b1472d83fb1db51b161cc8df48c6340dc4b18eb085b33f241dd8fcc85471b8431841cd9d8e073476842078416081c2df8c9701ba0a3416f41df9bea037202fc057073d00e657b803900be0a8c16c82eb03be17dc2fc839902be150e3768a191426282c5048bd90a85077e0ef803905b2017c15185d10b4a0bac2dbc15f1b49103e8738c970c25077e0ef86bf05b20aac01c805f05461bb436785bf10320b54615846a85bf0e640af42d98072017c15186ed0d9e1ac40ef835105be17dc30a8bcf0ba2190431a863f05b10b7e01c805f05461bb436786b103be0d440cf8d970d7e143413c82df200e0cd21d7c5a502bd0b7e376812300aa114c26981f502be16fc8908b6f0d890a8e35882f11b75017e01c81df03de079c0f6805f0dda17443678db50b6e16cc5fc82a305562bcc59042a38d62103c1a8405f8bf607b40f7803903be1ac417885c30d020d44890862f0c6a365c159850d024604e4019839f1b6a057c48e87ad00be3e445098a0d14160ebc504405f96de266a01cc1df0d620cdc26084f309de0bc42e185c903660d448908c6905be43ec6d58bcf0bf20a8c1578d5b01620cd40fa825100720e6402f85c19426282c50488b3141d0b7e61d8db483bf1ac414a834b068e) (ReplayFast.packedGroup 6 0x401c85881f5046e076c44381871b2d025e03381b900ce006400f80970c760acc09a80f10b92006403380970c760acc3468131052a05b60c2890e8263007c03380970c760064159813502621a44317868f0c7235c40c28cbf083a05b2078c4f707a9025e0338019012e1ac43ec829503a2062442681af04e20cd2013c1e703da009a04bc067019203c400c86b106a2007c04b8067035e0cd413a81b515c2004443d81d50dfa45b41cc81df1aa230ac02881ba83bf00643588351012e019c0da801f15c2004437e8399035e0cd413a887b030a30ac0ddc7c70375075600c8067035e077c00f80dd03aa0acc32086350ffa13dc25d41d58032019c09a8187195e13dc43286c483770fa44968161155903c6033801901e206ec15940f18032019c04b82af1856235c02886b1003e2dec32086350c36429c0b687c701e106ee358861b0c0d019e00c801f00ce08540dd81d5044607bc14a81d122f206cc19385d1112e183c8d7422383aa006411181ba83ab00640dd863b056618bc31c8067003e16a43bf41bb80ce1acc00c801f0376075433382a1212a07bc1198bd1158a11a43bf4233974a163a0eac0670d6600641198351003e06ec33382a12162401c13482e503aa0a3c39d85812516331a147c1bb003e199c00c82a100ce09a486582e484d3007c33382a121622b14230858f117a435c2cf81f48467007c0dd86670542019c3598019068e06cc11982690b1e42540f78ba48467199c15090b1200e2f446638ac500560b947c285811e8a0a442a3828e8377019c3598019003e08cc1a881bb0366077c15d829715c20b6a15dcdbf0ae215a425b429780ce006414681b303be007c8d8858f052d08ce03386b30032007c14a80970366215c0ef854704660d3c15d8dbe869f077c14bcbcf0c8218d43bf40678032087c03342238c760acc34691a1121e07c68b3863b0c5e0b844798c20828b1a443478077248e352a033c019003e019c356865f03c2051480390b10542114c6638ac5124a298c172414580ce051400c8223003e197c2e486ad03c22f3c152864103e20d440cf82970ddd07c600f865f0b921ab40f081f080cf051400c801f00ce401c858834f0d623dfc4ac847c869f007c03390b1200e051400c8667054214bc230812f21ae160c94281f485230a845e74161897a08e2033c067028a006400f86b105220d4414b83e302c10a5e2fc86b1104a187a148c0670032007c0b0801900ce05142fc82af003e0a5c2a7838282c30584159406780ce051600c801f0d62051432f81e10b860a441508bd1158a11a41ee4291828a006400f865f0b921ac40f0834f052a07c65e780970c82439c14883db10ad051600c801f03e20a540a2900721620a8433383f90a5f13dc562855d198d11f627b893087f3199c1508461117a435c40943e38b52495a1c1c4f7158a12da0a2c1f1028a14bc1c14145a1ce07c400c801f08c20a5c14a80970522039c0a282b30c6a0f6e0ce88a9097d05160f8829505220a5c04b80e7033a007c3588137025e0f6c4548461097e12dc31a84891b7e05121edc34703e10e0e30d8d9683e31ac400c8351033e007c0df80cb03e213dc230834f200e42c41508667117a435c09784890b0e16142c587d9185507c6358801906a2067c0df80cb21ce007c1a7900721620a840f890bd08c234e20f8c66705ca07540f8434f8d62006466b41df8b521fd2078c3f91411006600c81b901e2077c00c82f1003e0f5427b81350c7248a41c18d910c6e18bc4218343069601dc413834e87ab444c65786ce81e3077c00c82f105d6007c0788e2900fa03741cc8b4e81e318e4317816d00ee0d04317868f0c721afc13c882501e1077e00c81df050714b443241df8032077c178807c83bf00640ef847d0732442409a86b10fb2081e5c7910683bf00640ef82f1003e072c0dc84f6839711847a94019869600620c8cc4900663f8a0b6d03d00660fb204cc31301322c3a06fc0591ae102c62048e75049d006600c82b105e20bac00f80b103e607bc2d285a301be18e43178691068605b40198c9f163e10720b6c3e318921dfc14140df803e210c15580b10032168c0f581f301be072c64b90e70e4102c600c82f105d61ac42fc80b101ba0d0c03b8eb3248e2d3a078d219097d02c600c82f10bf21ac42e882ab05d6007c14689590d3213dc37f86eb08d20f8c25b81a11bf1006605881bb1dc60d0c158801903de03c448485af0cda175c2d685d30c4a05dc0c8860881e300642d185a503d607cc058801f0556210c17882eb039635fc2b885b680330d0c05886b300321a3c593401985e217441558843003e03c400f80b105e2174433182b117a60e640dd8ee303660d0c2ab82eb09320b5461583e30efe49242d9816d03aa22bc87c820707da0fd412880dd098215b40598d6f0032125c6b581051b261de46a783db07aa287a00cc0191a3a07344db842b0da6150a318c72b0c620edc1e090508e57413475b83bb209516ce00f82f10ba2198c0dd877f0c7a221c6bf854f057715c425b41cb8b02119a0b8c1cb115902c6155884305e2007c64b90e702e213dc65786cf016207cc0f5859d0b46119c39040b18d9e05c415882ab10860bc4175801f0ba202c4078c1e703da36d42d9846681630e644578343066e0b5405883e30576037442a80f104222caa0b8c2b10556)) (q (ReplayFast.packedGroup 6 0x6e4358801900de19ac07f84c1021a3d44295813504de124439c80170c720932086c0ff003201bc08681dd0be23d1c2e28228821b1304358866b0a5a17e443290a91bba2eac0fb8d792116064430180770c3e42bc37440ff8d620064037858d036a35cc09a864b20fe1fe43fb87c1210e43b413780ff0bd217c45c18ced19ca0a5436940ff826a14ac7a885991b5e04341b48639197a03fa137c6b10bf20e2414341b58cd6163403781b50d62006432586c9218e1fdc8438341052a17ec20a85f104de1b4c67644158032192c86386c90ff21f046f787a486831b243fc87c10c96431c222858d170637bc39885c5082906d635880190a5a17e443290a91bba06d43f986cf043e13c41f785c507920b546158341254e327c44e8e7a8a2f14b47a881351b1d12e61c4884e882b318c1858ba687df0f2449a43418d6217e45708341047e187a1b1c15d105101be03780d6857b0bcc22940c987120322112c3891162252c1f7836323421052106c6030bbd01be239806e81931acc84b894a80df03240378225041a00646da85c5081d083600c858d0d66425425c82bd0a4a18043358db50b8a180c10685872116177458d81f918c50af65df8bfe844b032454a8aa7203a422a064c6c90fee421c3fc87490c8e163400c8225057a145c0648ffb14ee17ac5a6858b0c7e2e6228bc6c90ffe1d543fc86470a2e147c5428547060a1c8a15ec06f044a00642fc86c90ff21f04325864708b60af418685b112e23fec90e85e30ca30d1c30ec3891c4d178e8d38f231a0a0da471345b18bd617cc5488b98857b1b243ff87550a2e2a141898aa30a8e0c142e28b5c844b1b243fb90870ff21d2432585b1044a03246368a7f14fa18fc53840c99a520cd409e80c8844b192c2d8806f003217e4335858d0a4a116c11286030d7e17142c382bc8b63469c55345178d921fe432585170a2a0a4c39885eb16bd145e8d38c52844b1b243fc806f2116177c54a40c98a2e146c06440f18c3a146c7f340c98a1e2a3a037c0d700de1a1c7a3868900321e7432386c90ff21714328406f80de03242f18096819300642e2806f0f3a0324364899d0ffe1d542f482950d6208944e786b1052a1b243fb90870bd203c43698ce2844b2fa467585791e8216c2078c7ff0eaa15e480e85b081931e74037822501e2307419080971516032463b86c91662200c4228b808bc7362c57740f18b1a16dc3ce806f01e22e0c3988f470ea103c63438f4701e10896534822515f2178c32e479d80de1e746f385f1140a025a107c5c5041d1e76037879c8f4b171452e479d803217142f886c91e8e1fdc843879d1fee27c23cecaed15262b9431f8aa48e471714541406f80de035a328cac91ff630da078cb8506262b22037c0f100de3d1c00c85c5144903c600c806f0bd603c46da85c50c06192c33787ff0eaa2fac67a8723166903c62f989b700df035c3ce8651003217c47a3806f0cde15ec3fc87c10b320dd45658097150a079c7bf81ed01e21714689479d8032171432585f100de3d1c2bd8c0a8f3732b4398477f9b3e26023acc521012d1d46675851b15911cae1b88cb086cb10dc1b2402988c600a2390c92319bd1bfe3328ca68ddf2de445346eb94a6132c52046d39e823e6204bc09703b1077633581dc8d8b0dd42cc409f81de027a320c0e5225d131e50d84c7143918fe1918c5a835f06bc68c83a5177918d6810902507763a9a303c6670c8612ec16780768bc717c42f98af88b6f171400c40ff826a14ac07f85b385aa07c2201d13319ed07c62018ba100a207c22d1c7d70ab9162e5cf85eb17390f761ee89c68b0f05942e883cd083916163eb92a08b0729341ec8a2887b70f6c4d6458186222aea11dc30f047646345f2455da1ae3532201c40321210bde3d4915d0e2a0bdc6684017826a14ac00b82d5174206d402880ae8a9f01446a1447f85f6006217bc2f70bc5005e00c81350a562de426d801681ff03fc5bc8c05055611fa162c651053a0b122a3c7d1061637da2a1c1f918a114be184831114c90fe61fc89ec851318fc144451f95ea2c6458d831714c912f62e5801883d7419c0f587be88fb0dd4425445383da079c4d743f9899627a21f1cd9518062fec3cd8bf487bb26fc26589ba87b7269426589a0848f224c28a851f166d07ae39f87a2819b0574123401783d607cc00b8849071e0332194d011065234521eac4db08c2359c2494383855a36e207dc0ab01f60b6a1a7c5f314f108ce0978137006e1f5c11940978c42025a1a3c3470a3e14545c5434d987a131c2688c4a868f29ec2888a7c8673306c69385111a150cd64df851b12ed0c9e5dc8bcc864317c42f989b685b7247421842bb864a338214bc5f10be62d8a148c64724d90a3e2fc827187124152136c381110503260648c7684d3090c0de4233826e330a111c5110a3e2b5a0f8cba1015e033c89941df940e0c244fa41d59c12303a0ddc6570d461ed440e41af869a0c8c5da8c1282db09b44304131978e0c6418d8bb281e321246db40c986362a2a04bc6471d2d019e4fe853513fd007e19c879c80332bdc04b80670032401c00f80c9052a07c2064c68d02d9007e03380c900ce025c80380f121620c8400f40f18d62061c3ec401f8d62019c04b90070256007c33382a1216200640789069046e160c25482e481e3007c04b866700ce) (q (ReplayFast.packedGroup 6 0x7de299850f1101075e93a82a1200e0bac0eb81f71712199c611423b863208ea012c2ed0cc2006412e85c7004909762b9801883e72f040868bba80ab180c357857503e6015412e85c3224a006468c852710760aac6358b1d155231bc6068bc302ba178c85f91368557149c1558ac125262a62155c31100320aac68c833a855700643ad90871cce2f8468c8e3884bb07cc17e8a1900ab015417e85cf0b8a180c061865314bd030e4fa8c59140d015602a82ab0d5e15d43e181b300aa172c2e782eb0b8a494c3488a9707a2161406186690296097202ad2530d5e15d42938a970f86172c16f82b300aa04e406183d085bf1abc30c82a105be06cc67f835085bf0bf415085cf17820cb47038359205107ce3578a970f860ec40f98af705bd07ce1d886af152e2bdc0f781f309a6057a17ec6af152e1f0c17e87c30d5e15d429385610a1a1a5c54b8619074600642e5849100de13145c18744898b079c84084c4892300642e586af05d60a841a89177179d0e8e3e186af0aea149c30c869725e21314286847107462e0c39843af83ba0b6c0de43a38c8a172c3648b7124810bf61d88af7075e0b7e1d882de841702245d641458042051410582fd004200cc01a8917169d0bf63508076841718fc0108145006600d42bb80dd0b86082c2ee85870d5a2f7c5f18be10bd6181432986df256a420489986090b5e0bf424883a30a022f6a356c021028a00d410585dd0b0e0c8c2d686a180320cb22c3cbaf162207e46144145919a01ec069913f028915de2e48cc500fa2b0c2c385768c7f006406b45778d1a468c2bb807b0b7e2472309c6570586486c88a4611986614e210ac2ed0429183e17681ae8bc70c8c3d145e18bda33ca002c00500e1170619189f48b73006417945778b9617dc372861e8ac303e4771450380c6022c21491d484d71a4c13542a7a1d212da13cc30f1ef5081e08686650265081629591c50de611941034133826a04cc295858d0b6604d4086900705421a847a8813303ce162c0f6884906d2471426082050c8615dc15342058c6e40ac03b918b033e09e41984133840a18f42bb8f51169204cc26083c706d20a9e3e98672840b15846c8858d021a0a9c2818205009607d2281c5610a060432102c5f91b221a342e082050b8a16e430f90e5043e1b7c16685ad0bc224d472145e184ce02ea2e0c58d0b7a4be43078619175220e461542a7806a0a9c10185c11752177e30785bc8b831a34650852b0bf243c403b841919de2334416821f0c3e0ac417586110c1e21bc5fe4561821a17e47f8852b21e221241018639214e185c57d45559a6630040fc8b4287ff086c1ff872d0bc1130e3248f4887fb0e3c60242418c8e17d43e0872f0e2a3c8c1fe824089630cb403b420d8d5e14942fc820d0c3d11f6272814288d7271c10d89f4889b12c425990d68147006c884881501450936028824d03e90dae1d9844c84d31be48b784a1085e4a6c15c423b850208ea0d7c01905e6170c00c826915ee0cb42d681af0d3909a6134801905e60dac158893e86d709a406a8019019606f2134c01905e6158435482b104d245b41b587bb0a5616ca1b5c2690556158400c82f308d619e41b584ee88d70064179826922da15841cc8af702be006417982690ac245b4155867706d61b842e0436b889e0b54615846b0ab909a600c82f30cfe0aac00c82f30ac211f414c8269056211f457b836b02be0064406897f139a1c344fb447d8556158400c82f308fa016433b8af288fb2bdc00c847d02be284450589cd13ee283418d84c288fb2bdc0af80190ac20a3423e4269a212205433b896e8487148c273824304d2034c2aa45b18032070223ec83b1426282c50a847d1411125e24b818a8b1714ac65e425b803a096a1f4c8db07d1158600c85c905e505867e4842f1fa102460498091116a05844b9451f85021c2a271c6610049073676e81cd07760f0482e44c59a8e32ea24bc19b17d912063338496850f0aa4143438d8ca637b213cc2790b7909de332838c84db1ac42e28480829b199c80382a105c2053413685fb030a061c8be834884db0064150866705c20b949299007216207d461581db04da35741f68277030a2f2213bc2a124560f42136c0190d6217e485481850a5a21dc20e83c91fc50536150866705ca0b849299007003242c456284db08c22c2c136820f1022497c01a851e81c3191c58040a1926a012c1b483d30141036633080d90d56222206cc0d901aa03842a88e6481c300b4070866104ed03860a69006804b0a84070912703ce00920e9c1d31672144459e41d38a1e46920a6c2a10cc21ab400c84e30b8e0092070c2a105aa319c8908e4705c603840a64025804a1cec3948c66804b0b8c17081d30049125e1548b7c8547125c151449391b60fb223ec6470a3a11f222bc8ef073a124a1bac457098a158208ec58d023a0dd439545558aaa15d22c3c15d1859151e502877e8a3f3f8c5e444cb92ea14544d144918c8e227a222c66b09aa143c8198a0f1616226220ac51b0a1e132c56b438d9baa043c63340ff996a03fa1a0c76906f10a1e2348b32811b0244046824e84ef0a8401580d524f232e2053c0a7071a09da136c4db08c20154136885121d238da114c12b1c6507de5c4927505c1077607080e30c2506d646f8920821b005c06b40ff9902143c641401780de) (ReplayFast.packedGroup 6 0x1ec7e78fcd0ab6010c7e380571ba605ec0c385a9033a33647ce885f05420d7c2f282d1038a29141d0834909fe101c7e5411380f63f3c24e813b1f9a156c298811282cf3f3403d8fcf0ab614c40218fc700ae00fc85e8f79093a044e25b8a3a8087026c08981671fa201ec7e78fcd00863de424e81551f91010e04d819d0f22010a0b3d25b013606847e680439d12010c0df415584fe056a09cc09b07e20fec1ad8f1e80f73f34004807b024b0f247e3407b80f6042692d8e8880f7026c02e80f324d21b2c37c807900860f5c0df8fd1031a06740cd819f084a3de47ce8fc50fe204243808125063e27b42998166808705d40c2807a801300fc04d80091f8e010c0248e8909de12641148fcc82273e740bd815480f7254478f40439f9e00fc65780430d5241a2021cfcf007e1b82004c043007e00243708fce808700fc2778009807e010c11a80090732172427b40099d123f347e484990756438407983bb0846044c02b803f001204e493f81850daa23ec78f404389323f2404d8fcf00f63a241de834107e210b48708fcd084603cc00491cf24fe1e3c36a844b11f6156c78f8fd1030a068400c81c280130fc47e48057007e026c75283a71f9600246ec80711e3e1b3402191ed1f3a02743f88175087742f47bc43419f9200fc1cd835d1f9615cc2bb407b80ae026c03d4113807e0454087834102263f3c25d865f195d10b61d58fcc82270d0401f825b09ee374c32f859b02250d0601f810f1ef23f2402b834109de3f3a1a0c09b093e28341de8574808705ec00c8d62807f3f24021803f1f9e3f3404d83b90682126423085e3021e16bc2ad8fd123ea068421d85a909663a2478f81bf007615cc0ba842d0abe3f2a2f1c34109323f34021809b1ef2178c0248e888bc70eac87087f10b9b35547ce45af807e3f3c7e683b9008628421a0c03f1f9e3f341dc804306f22832021c03f1f9e3f3423683b1068216bc7e38fc906f2010c78f8fc90b5e3f1c1d8803f1f9e3f34236815b07a21dd438d84d70ab63f440d0818524b916be1a083b1007e3f3c7e6846d07120e041e68e891f9215dc2c3c37911f61b4438d857309ae3f2c2ad8ccf1fa10d0601f8fcf013612645858fc906821e1c6ac83811d120dec78f857309130fb47e54341807e3f24585849907623f3c7e6846d01360d6c78f80431f8e0f3474483ab0e36135c2ad8fd1034206fa021c15b00860fec1a043798936127c7e88cc91ef100fe7e6846d0136122c7e3837909120fc401f85858f9a3a2201fc585007d0de67e6837907e2161a1bccfcd09163f1c2c2846d01360124744803f807e49a4366871906f23f222c2c3b31f911226244848b1f8e3f3404d84db143a0fec78f813506b512262458fc71f9a11b424c848907623f241aa85870b2a3a2401f858524d1165604d87cc8b0f122c7e383fb0aef0dec78f44899f92122c7e384891f9a0ecc2bb458592be1b322bbc09b1ba6282427a83fb1e3e013c93b80ae8aeb01ec7444573877a165447d45639d1203cc6e9856306923f146468fbf0b4a24a22b1c09b0fa910ee00c856286c33564744435f9ba60d7c1b0843a885b12646e9842d1f9635b47e4455f8126374c403454581de4a7c04e4501925e3de2269c427084a3f4c48c8fd087bf0fec2af42dd82ca3c7a139c3fb230e079211ac3cb23e908a693486cb03a745bc0ad8fc882031b8c7e740d19abe3de2067c4231f91026e04d80f91e3d026e06780cb01a6026c06888a91f8603f4744835109a64282074c4211f95033e04d8fcd07e20fdc7e583fb21363f1a04fc4991d49026e04f8fc9019e03440698fd1112e3c7c0e98fcb05ba033c06880d31f9a225c78f808501fa3a2402e81011f860d440748231046a3efc1398fd30a7a026a074c0cf01a2034c7e688971e3e03f4744842506a203a494f879e83a73f340808fc3019e034406988971e3e03f4744842506a20d5c1fb81d30d6a1b6c36b91cf0ece3a9429983de83a70344269409f9fa23f2407c8f1f01fa04040e9809f1f95074e07e8e8902023f0c0e98fcd084a0d4407482dd08961e348f682290f3d0b767e680d307e20fec47c8fc683a73f4c0e981011f85074e04280631f9a10941a880e901a6033c6e9827d04b202fc3c6878b23da1df400a812501fa065c7e28f9d1d12027c7bc803b1f96045c0e983f107f6052c7e382dd192a435c4ad409f9d1200ec7e18fcd06a2034404f84d3846208d41158fbe86a30ec47e681a91f920ecc0268fc6867324e47ce42efa14208a6118823504e63efa0e9c09d02ea38ea0a2c4ad1ef103fe21180f308961e3c8e792090e8d01ae114814501fe01ac0e985c30b92140419c85450fd21e0c417406b83a601ac36488030eca08a407f81450fd21402114c7990bf208a425e854484531434114806b05e23794929821e8453192c8d38c40828b2b3c2698799111e051417591272162079c11442dfa2ee0d420a2c4d3159e1e6444782df028a01ac00b8544828b223c3cc84d3159e14343b680a90ae601dc14a81d10b9e209c1778145175115ce14a917889a7134c035868901fe2f2c2804561a5e220e2269c88f09a6140655f8c3e89a7143493b80ff063207b4252832d0b5a13162e78af6894b0bb4248d0c3043d0e8e46a87ca86cf17241b342fd9cbe44ca16fc3670b9a0062155c52b026a32f212ec4a518b5))))) (q (q (q (ReplayFast.packedGroup 6 0x11e0008f4b02060414280403f802a3f1c01f86cb24d200ec744403f893200540e98fc680770b74002c0151f8e00047a5803b093200147e48fcd001203bc1fd815b08460ecc0ba8177239e3e743c7822103f9001601d80951d1203ac7448499002a3f1c00780011e963f2441880050d9645bc37c8b03018a05846658144807700047a58057001e2ddc7bc80731fa200047a58105002a3f1c7e68fc90766108c15c84a10e0649fc5814015801e00047a5804f1e3e00547e48fcd001203bc0bb8f9d0dc63a240d480050d962ddc7bc8269002701cc7e8400f807e3c7c0098047001e3f447e780011e96026c7e4849b007602b41f884091f9a3f1c0ad87691c7d00ee0078fd11f9e3f240008f4b00f23e74083803f1e3e05d401d804f1f8d004e00780131fa1003e01f8f1f0136374c89c840b081a003c05481a10679003e0008f4b1f9e00fc78f913908123f1c23a80451f9a0efc1f880791f3a041c04d800f015605d440286f70e4a0df42c68d50801f00047a58fcf008e003a03dce2f015d01e601f8f1f00f23f440be916480f300fc78f817d00f200fc78f8fcd00263f3c2ad853100023d2c07b84091f8e489c23a87c315a101e601f8f1f1f9a004c7e7855b084a00047a5817501ee0fc42048fc7077e01e4225878f23563b8406840799f9a00fc78f817501ea49647e1403f80023d2c01f80579f3a05dc004403f807e004c7e88e891f9e3f241de843501d63f3400481751d26437c03c8f78807f3f3c7e48fcd07723f247e780011e963f3400480ef02ea05dc7ce803f1ef201e403d8fd10ab6015a03dc43521bd01e62ab80571fa224e4019889c80af108c1349282807f066c74990cf218a045c0b58da880273f3c0008f4b1d1200f49698fcc80133f3407780011e9601040048fcf007e3f1c1df847503ca0f7c36d8013024d00fe0048fcf1f9a00047a580411f920ee4211854507e20fdc7e5909b1f9a3f242118fcf01363f442ad8d1b06c100267e48fcd00023d2c020842300123f1c1fd83b30a890026004809b07960202004cfcd00023d2c0208e8912a23f1c0d488fb00121b2c36a83f107ee1c9c7e580151f9200fc84d8fd0807f03bc211845104d23de44978117007d013e04d84091aee024c1ae80271eed00561e48fcd002a015c744401581de013c0008f4b008201c436691ed002a3e740bb809d07e240aa00ac49906ba3f2402780ef00023d2c02080710daa1c9c21186cb22de0e9c00980791ef2068c2568fd100c60214049809b00f610dc073801104a200547e2407b9f92108c0008f4b008203bc03886cb00c602147e9807b1f8a099400a407b80023d2c02080ef00e21b54393920922ce3f0c05f853d11c901e61d590e108460ae47e891d3199d015e04d8080809f3f241dc8101035100fe1fd8fc701de00047a58f9d02ee041c020809b088235643788e88807723dc88d8804801f3a2493486cd15fe04a2000cfc9007e3f1c03d8fcf007600042ab83b5001e11b4291848f022a013c7bc849f22e61e8437c82690fe20ce47e8404f8002003c01f858f19b1003e01d80571e3e013c21d809b00f63f3c01f8fc7076a127c0078a0d0f9a0f42007c07b1f9e127c09d80571e3e00fc7e38001096e15240078f9d02aa3f3202bcfcd00f63f3c01f8fc7076a00ec00085570136108c09c80ef00f2112c744878f0f22473c76b8f78807f3f347e4807b1f9e00ec04d83b9007e1e3c904809f1f96015c78f88fb0b09015e204835a807f3f2401f80cf00f63f3c1dc842300ae00042ab85951d1203cc22583f10b4a0e82067c03b1a69027e03d8fcf0772473c0898ea4807f3f2403d8fcf0772108c01d80010aae026c01f835d00523f2c6bb8f1f01de0fdc067844b1d121e3c07f91cf013d00fe2368fc900f63f3c1dc803b0002026c6e980e901fe3a2401f878f241223ec78f828d06b500fe079807b1f9e0ee421180010aae00fc2258f1f07e2161a07fcfc900f63f3c1dc8379079a2832074c48508da3f2403d8fcf0772108c00085570932135c3d0878122de1e3c7528fcb10d210d4667891507e23c7c077844a819f01ec7e783c511f61b5439380eb0002155c225842708423f4c7e5809305de134c7e1403f80763f3404d835b00f63f3c000855701e60f1401f407b813600043e68e890aae374c7e4807b1f9a06a421180f300f23f1c24580cf07e203fc22585a70f1e482447d8f1f082214942d28dd10ba1033e03c8fc701e600ec0008557013635dc1cd8f1f06ba23ec7e586d507ee454203dcfc91f9a026c3e68e890846049403cc03b0002155c09c9269252a1ef201dc03b030a3c7a01fc3f1081203a4225403ba4b63a2401d803f1f8e05d4000817b036206e47ce80791ef216a466c8fcd06be06a400483f107ee122203cce8901d601740428fcd00f2033c02140799d121b2c0d488fa8087063c37c80790efa1c0470a8251063e0ad41958fc4807f00fc0758108807f05d40008557013600fc0248fcd1f920ec42118272807f05d474489511f99002647d80eb1a7500066e980431f8e015c01f8fd10342000408785a919b2199c150844d0fae43742a840019ef23f34067807b1f9e000424f8fc880033f24000818f0b99000603d8fcf1f9a00241d88001027e1b2c92d82e71d1104fe8b786f9074e004c09f411389320de201fc09b007e044c7bc810f02ce) (ReplayFast.packedGroup 6 0x17ac32380ff141e0454508844f0dbe16b42e19130822b143c29a86a68227006401c810f136a284c4fb828107fe278a087c5c901ff03fc50c807d08e6284a07fc97f1432191400c80ff13ee0c44364864b0ff2200c80b87651412043c93589e2821f00644fb831104fa0a044da81ef142617ac1068d0f1421041e32587b882071aac27381030f0a377c29186810c1e0e0c2cd81aa820718cc230860f0d0100e601c810682030a0c17590b1092100e601c8101133a144c4d14101807203fc08085cf15ee003c4cc828d132e268c18c85110b5a267c832832c807304042e78af7001e266401c89a7135615ec2f581030c8e043c4ce828d132e268c18c8e8b0b5a268410a832c821f266c0818039134e0dc43f64101801e26644d281030072269c32389971356268c18c85eb1a82194c2e189a881ff03fc12381030072269c08089ad0e6217ac4d541018b9e266c01c89a701fe267c1b98247020618ac4d540ff821e03fc00c899902062f2c4cb40ff807226b40898101072a03fa080c9ad132a044c08780191332266c4ba8039134e0e542e189a113520c6c08089a50a3614dc264838c8227043c00c899905da170c4d589a9132a196c01c89a70bd6040c323831b0c0a132c875410f821e173c4d6410f8996040c01c89a70cd61b2439888010be21dcc4ce8b0b0c3a26841ed8dc5134904268ce884e8207040c083c9ad0072269c36487f90f8243b44d541038b9e0064081403980aa172408380390b96266a083c9ad0ce620043b989a51b9e268a081c9990612265a080c6ab09320cdc0808243048d04064ba83110202267438e8102820304041d281038b9e266a080c3370cb2126408088eb0f861f144cd84c1133e0dcc882853f1345040663282b681ff170c17684e281f7118486b82328013195c0044041950e11fa01ec03d0081024e08c809281ef06946ff40bba43e45f45c7801d218616b40198c9f01ca034c0cd807723c21b7c0d380ba81e7430448e85c521c903ae21e836c8163180405840e98bf22282073c0591a4103462f690f2819f1b243fc87a924e21cc2062c389044a468413540c3919a013420e404585da1984150804d043e247a020c041008a394a056c6d910c9027e27484db013e290c2728a5510e613041e480ad1b1a04d452d858b0c8e29344e385f303ee0c2c4fa40ad813e13a405680c5138e17cc06140c5815a13a404f84db1486139452a8537098207bc52d85f1145233bc1e98a4d08ba0bfa056c09f09d2264426d8a43018a07bc52d8647015a2932062c09f09d21394578899109b6290c52a85370982271c18985cb14b6191c44040c38b96296a056c77b13e9027e2e5809f098219cc3fc80ad09b6030c4c589ef147a1ea43fd8a468187031454380c2818b02b426d8a3d013e130433987f7210e280429c89ee818702b426d80c30b9628f2061c0ad013e13042e589d90a6e34f44f740bf871214a427284db026a08dc16a83c717aa129c8b08bfc815b027c26084db0ce620043b987f90f8243b45208dcb1495027e272809f0b96293a04fc4e514a6136c51d864f0982431a04ed0bb02ca0f4204dc5c90e0902563028305103e399a049c2cb029d01fe5078a1707b2282202dc58314c101562e485cb00aa149403e81ef00b5015625e85f70d5e01fc2b8856900aa187c29381ef1761023e10d823a810317bc398407f8b9600642e480810b962bdc2d285bf0d5e155c93986191f0a153c6df807f22ce46e434d86b90b5a18242e985dd22720fec37381ff011203bc03083ea81031abc2fb861f0b7e172c2fb807d075d01e632980c280e728a48a1899080e33924753405d970e18145c2405b8bf216942df919100a203ea02bc663097e39cc31c863d08cd014e8b690630731013e0f487b71155011e8af85ab1be61dda021c5251ba100fe22a8f56807720ac000401585d6401c0c282de801f173c00c4009861e0a0418d8942800b1d94916400186a200ec0ba80091e3e3f34007800101e600fa000c0051f9600547e48ea524fe1b5401d817500123c7c00780011e96492c01fc4431d1100ee007803b033a00043fa403b8136003c0ce81bd0002401a00ac499001e00043f5892e801f3f2404d8f79002a003c250849f1fa23f3c1eb817502ca002478f400f800a3f2c7e48f79001e00ec75283b1002a026c063403b80023d2c08280051f960d5c214809b0ee21dd471290e107c2050415c87f124de0ad47e88f9d1f8a023c42d8d7d04710056744800f035200047a5803d000a3f2c7e484291f9a03cc7078070801f3de40078fcc80270ef424f8071027e1b2a007c3f1000a3f2c04d83f707e63c7c7e3805310163ddc02d817503123e7400780f504923f0a007c18f00023d2c0828fc9000a3f2c00786fb235645ec281816304a213fc7e881a1112e10e47e9825904be3f0c1228fbe801f063c0008f4b020a00147e58fc90852018c0458ccb0572127c7e88fcf03421b8c74481a9007a01c42b180430d9500167e68fc9002a3f1c01d8e8924d21b54393920901e6017401f80051e3e003c0238f79125e2ddc0ce801d1f3a021c02781930025013e21180151f8e024c04d91d504a2039c21b8fd3041609647df836b1f860fc471e40478846003c01f8047002a3f1c01d8e8924d21b2c37c920901e6017404d82b91fa215b40fd82271f3a0944043818f23a9)) (q (ReplayFast.packedGroup 6 0x201c15880d5011a006410982e0816300d4150852b08c237ec0f788d10b61012601a82a10b6a22f201ac4610d222bdc10f8035018e0ac424a403588c21a4457b821f006a0ac41669247092900d62308691054207bc024803315ee087c01a86370d1e199c2de861921020ac41278bd3092a1f9415f80b1184d012623086911efa18dc02480c7175203ec26c86071235031e31b866701a6031c10f85df059a0b4c67c40498d2211842c7849501f6034c0248b7281f7199c64f8ba9101e388c6138af701610366058835d1fc502c610f915900ed01d6150846109ba01d4058839301b21a3431b81e12056181a06cc0b100ea0a842cf88bc816302c4150917509ba118455c8667094a0bb406c80fa816301d426e82a10cce1184348848d0fae15742e3805908ad01d626e90570d2a449202fc461092a2f4c0548b8d00ea05a45f680b1083100760a38469003a0a1c3339165097d00760a3866720320f24019801d025e017a00ec01d21ca11a40a382a90066199c09f8a890902087c363811e827f051c333901905da01549714115802e328a049d1410126190a084c461189212ec08c8469006600740848dac821f169448f410997ae166c22b40cf978218d204ec09d098219ac08780cf021204546cc8b7903de2ad41ee85ef0cb9045602a8109019e043c04e81150e6226e403f861d06a5045606789b900fe043c260811515661b7409a820502663d440f38390822b033c4dc807f021e06cc0dc8a8120ee094c6da4109821e1bac2608dcd00fe033c52c838f1bbe1194231886b10a5033e087809d027e1bac6e6807f019e1cc42f8861d144d033e09f8dcd00fe292c375810f013a1a1c084845d1b4639bc06789f282131b243fc87c1129e1a1c2608109022a2b7c0f38313172504fe2f5810f098204fc36487f90f82042209fc13f0bd602743988ab5061a0fe209fc10f240613041b48e2713a601fc1b889d6821f47f440484730fcd027609f814f0282144c04e84c1021e289c50e864f028a38b209fc09d0982043c0a2813f021e02740a786dd00fe133434281c7040e28fa0a7c09d098204fc087814f0dba2de4666414f813a13040878b790282144c511414586d2213a0a0c1410c9619bc3fc87c121da292a0a0c09d021e260c523409d80ca144c2638141027e130433587e70dda17f41c5809c828311cc8fe410f8282043c327866f0ff21f040a290ed131d051628a8a4b0c9e469a0a0c4c1028205140a78ad715b6144c60b8a2a829f0514290851519b6305c68b414584462b320a0c13f098213340a0851500ca051460b861d1425051628a8521143d05064c3801f0a26260460b898a827f04fc8598141098201ac5228513097228820a0c66b0a1e226209fcd69082a11bc2668abd1c8234a430285c50c5903f60b280fd1ab242ea023c263008d04f6230860c82730bb42e784dd035d04ce7a882aa824b197c15687d7082e0a647cf40ed9ad603d40768e588187030c2e18106818727c4092865313d6030c2608043065e27b2092c9f10c0a27ca061c04313da041c09280c313c2379c3549125139204cc58a4125820e003c09c8125136200e408389e1128a448c4e44139808627b4099c53513d5049602189ed024a14b429589e513d6279c3d5807f0b9e041a092c1070b9e041c57b927700fe010c4f681070d9e087c267860f0dfa279a021c1070d56030c4f0803913e6010c89289c9012a0492021c0c313c2010c0838de71be227cc34484e709d613844f3807f15ee27a43078375043e17fc4f740c3801e041a021c1070b9e01fc02a89ef008627941b889f313d6144c31540438032041c29280430c721a3c31780c3043e19fc30782ed0253064425840438bf2010c0834127813e06d2092c5c313e1045629183911831041e08389ef13ea27cc033805513d9044e2f887c10d89041e4fa86c90ff21f0487689f280cf04946e48067022604540834113822617ac0f789ef0d921fdc40190870eca13b45008019148e171429a8f5514ad049608985eb0d0e049c094836713de2f2c09241299b92019c08985eb01362702093c5ed0bd630240f78a22822737243e090ed1b92019c335811313821c146e48067022627043228557066a1c5425e84708227044c6e487a90c8a07bc51186c90a321fdc38a908713de291c29a83d922520bd44aa41139b9219142ab81ef0226262c6ca8ffb13dd044e0f789ef03de372432281130e2a0c24092ca01022f0a542b08db4822707bc2ab868900d62f2c28b80191401019e32285ef022e0c2c38a850f0462044c2ab823100cd045e32283170462155c033897a820f26f44d88dc90a1e155c083811720e1041e2878106822f19ac3228557098213541ee807f161630247fd911312ed019e2f780670c9619143e0811713d6143c38a830f13c200648768d9d07fa2eac3dc41178e9217bc3358645061604f438a806b088a143c25589d50c0a292438286650266291a033c64b0c8a14d44de89eb0bde0c2c17c8a2d0d921fe43a48715027a11144ea854d150e019a08ac5350c8a3724089c987062e26f2087ca390a2a261203fc07f142d03fe1848bca80ff03fc03f86050b862852047c5ef011d01fe087801913ee278c18c8309142617ac3238af7022625fc2c08a11141e14540ae88cb23460a3403f411382262bdc087801913ee278c18c83091426) (q (ReplayFast.packedGroup 6 0x21c04488e300263e94462855b1f4e03e408f8c11081a02bc0108926823f021c044867d1f4100c63548013006103de0438089121627b4643807b8ca6014e2e18866806310dc47188c501f23044206807a8027004c018808b010a0fd46c1817f24ed00c60188013023e03dc4718085011235ec3f78f2722da022404288e322963c147968d7b00a62fcc25080c081ef004c4718085011235ec091871f065a03dc41c86610925048e00980310245047e97c8e5f1b3602fc0188013010e021478c812d1e3500c60d080130aa6434c04580851b060fd48998dff11ba00c43218551010a022c0448f2b01ca10e4117811f10cd04b634f8f0e824702140448f2f1e5a1a7c793411f9aca082479040c1920a0c6447640138026231435487bb00d602a406080b50f26047c495890711e224ec18486490e1217c42e48956823f1aa4043808b12aa14d43b78821023e239c481896908b21014469411f810e022c4aa87af0e9e02246de88408183021c04580891216254c4f68a2f1cc236f205ac087011247ec05a80bd920e36f447840b58f4e021c045895480a7452c32f8e73097e0fa4071856e8027060c00940038a4e000c009d2770116021404488c5002635ec05f8d828027487c4624003810a022400188c52442487c6bd4003812e48542e785f90006149c00984e10c1e0acc15281f0802748542f486ef016a004c027caf702bd004e2d0839880074854009804f00060614203817b07e9013e00981350a4e014a009c135242a17a40098af723b6013c0c080b50072030430d80bc8183211c1408836817b02147988e4f076e3cca05ac08501122404460899b122624441878281250e130a027c01315ee021c0428089016a3c247888e4b036e19ec0278f071e263c2c1db8211133502d68ed837a802713ac8f440038d5613ac892925b06f605ec05a8003018202f404380851e2e392c2d48f0300263c4a07dc8b70cae0c0a06ec8e7119e251445240bf9cea0bf2052c9091189025e0078870805700ac019845305a9017e01a813509ea259a023c0dd014a005c5438047014a005c36487f90f82037404b85f3046216343228f470b320da400c900705d60a8486580bf00be09da05fca83159237845764047814a005c15a864b01ba025c2f982310b1a02fc00c900705d642c415090cb03ea0ec45858f47213e09dc00081c9156a2b7457686270afa412429b8047053502fe0528017150e0372052c0dd0be608c433580fb023e1b243fc87c1024614ac2c6813505aa2e842cc80a506d2213c05f8c468247037407d852b0462163409a85b2823f03ec06e82310cd60bcc1e740fb8be6192c118847103b2322436487f7210e025c07d8a6f14ca15342ac8e8681f71b2440187650fd22a8206ec0fb002e08c42c6900705d6432c09182a101ba01ac2f9864b0d921cc484f8f470ff20c2c3138795069a11e413b8c4481bb01ac2f982310b1a043433380fb200e42c461090cb024607d418a81db01ba3d1c1858bab0ce63b2c3fc86270f2a11e48468c4481f703741878a6701f6037433987f90f8208c441785c516d503ee03585f30cd603ec23d8c7281f701ac33987f918da037418791dd181a1fe403585f310b2321206ec64b00d617cc0ec409782ea01bc18985f30462163404b851b0542037400c900705d6432c6c2806b0a1a01bc7a386210cde1fe43e0859906d220cc13b862c81bb0c4c2f980970d92200c3b280f1245a322206cc0d90be2037407d83130eb103ee06e80d901f629bc558830f05021b2412087f881f717c428c8471012d037606c85f101ba29fc325851908e2076206ec5f10a42025c18889b281b303645ce8b690bb6284c06e84ed16b503763af923b1e8617145d140d98bea0fc4575879a81ab01542c784d901961f0c13380d48197032c03a80d91f5a035404881c081b302442c781c081ab00d42588dc6819702445e981c0816301d400c409180ea1bf401a85b9026a118404891c524521b8c10f8048812304d4048852b17a61bf401a82f316c2307c73982b2812304d403a8019006a01d4048852b17a6032c05880a9019f125c3cb92891071032e295917500ea01f2058c52b08c248a403a8f7d07390246295917501ae0bcc5e98461245200841c387970336439419980cf01b902365978075127a06aa03ac08d071e136c01a84611a7e01d401580d502960244439806f10c501d62e281e7011a0e0444191990d2a1a5c1ea84611b6e358469f838f00ea00d42ae865f05e60a54207861e8123197c25d408d89b600d42c78d7507a21fcc87b82a680eb136c01a862f08c218ec31b813d17ad00d62308667054200d458584db00be0e0403a863717ae0fb403b80910cce448427c80590cce0232048c0590cce3934046c1472186036203ac2a103de00d402f866708c2435c26d85a31c9a051c4b780cb00b20e0486e87330a62052445e80750aa22f4c29182b10fe6199c40c85b505c20c5493c8d7f049639bc048405f89b6199c230858f096a43a43f983d080931ac43dd403583de00d403a85d0806b07b402480b1006a0ac42404035854200d445e866708c2435c04680b10092051c17486010a5212041a2805f0056479c14440c7877601fa02fc6010a520a84096805e816300d404686010a520a848788cfa811b012423082a1006a37ec33381ef073a02c424a812f0bf6) (ReplayFast.packedGroup 6 0x23ba02fc2ed006a23bc27a80770519006e02c802d003607d4294860121e1016e150801900b619946ea82e324f2080c332804d043e0a84036810f072e00aa02dc2a100b60b8c330843e80b710fc150866122420b92029c28d09e9012e8768d31105e2e62020c1ed1091008e17885c30075004e009906d084e41ca010c04b085e10947c9842f084a41ac0108023085e1094219841f206a41bc215804106ca016c029922a80b7008c04986790b71010601182cb05ae236c5d44021885e109420f8021206a171402d87cf16ee41447de8151056a0b4c10e8fdd1ff205cc108804080b710ac011805b06ca48ac08c81dd0295016e25784a900460b2c91588db00b5012e025803880b716742ae405385963172025c42f084a0a0401080418c324052010c42f00271094219906e801b195c6a940058082030c0108a07001a28dc00280131486012c3088a54809700840618041001a28dc002801314862644530805514b6293432385eb0ef5004e06a81c0801b29840258a550c9201040618021140e0c640ef805314b6004c2f5800d0b022642029c0210b7e297c30280788097012c2f5805514b5012e025864901860084503831903be1f8a025c511149901064e38021140e030c01c808f14c1008601085b714bd008625e8a5b004228a42f88def0f7e1cd4530805b19e5008600c80c3149a172c52d8647004200140068a37138e11645308101061615ec23589df0cae1e2491b4021803229344c880211616012c02089de80972c2c51b84590186057428a830d0b820c045948a550a62137c3e1404180320a84175866704da2dd2010ca4d018626440ae8515061a290c1ac85050f5e1d3c8e489df05d6401c929811123463ed4146854a801b17ec08b8a07004203f40064021800a0084061831914aa012c1e98a37149a20f43b785c510421a9452f4021800a28dc00c8af7140e003452a8caf01422932006c0a9051a45f406183190b590016439852b026a1c140068da100820acc2dc80050152062c02f80bb0519001609a800d00820064503870514b600e44e380050f9243b4530400d8e0a296c51485f1001a01fc1b8802123ca436a010c00d0032077a006c8730e0a00340104041813e050a010ca5b0072271c514864714c215ec0108041132201cc290851f140e0064713836900b61642020c9c700a600e451485f10c8e0104503800523ca1a2a029c313061e26440208a068043271c009830b0185004e0018a551452146452d8a610af617ac323886d0e0e1c2439b87530eae1e9c0098a370042271c8eb87ed14320da41bb809f109e293402d9189132201cc85280d112aa100422f821704320564075402194b629845148013146e17ac3238a550a321c243d38021148614dc49b8a4c804302c4065401394aa14642f5864722e100360f681e7024d000e00187f90041000e001866b020e1d24006801280630da409940138026008636480028027211c25e87f90e92000c010801711c2004c47a4021810e021404482eb200e075c79292171f41004e0438089060d000e04b88470006004c41b4003906a000c1888087010a02241408021047a1a140bc87110ec648b2010c4fb0ec248b2001c00310ea025c43f801310f221c404285c90b86225443385790591004e010885d0026021c045808500a61f7c3ee87130e9e1dbc03d85150a1225846c388710d56000c0528097120600c4482407b812e021c04480bc80a721c4355807b00a6021c045895d0a2a14244b0850712821dac4a6405381160224029407b90e2022c044876f00aa01ec029c5e700a501ee00180a5012e24344ae896d0622145432387170be20a34499401380060084448801310e21aac001888d014a021c045850912c2221444580318a460232010c003010e022c010888d12aa004e3d7874f0025008604b8847012e362405a870e8027000c04b8087011221f46de887e801b021c0448dbc800721c404b800300260bb4009800d010e022c0428f39017e3eba009c00d0026021c045808509620cb4010803113da22ec467830f06363edc79f8e170306022c04486a91b7e45b447a8b8311d223f42bd85191b4d00c6009800d00420cb4043808b010a0c647db817d1e7d0086043808b117e239c48588d3061647243a6876f12aa241a006c013010e0084298800d006222fc47388d30616472493389688063003401085310026021c0458089006203746de83030e9a188c32b876f0a162362018c087011203ec45d400d801a00844a38661118a020c0438085222e04ac17682a11e1a236c4298928801b00844a380870112003401882ed1f4100c6473808701120cb446983231f4500360108947018614c4043808906060c6432986570caa3e8c19681ad066209d47d08f9b059e00347b8402190820224057803100420214796818100f6445c19688d306463fd203dc0af0112021c03d8302815f02bc02940bf8302445a057c02102fa008401880af010a022405f8f27065a06942b78f25094636c205fc0e5017e0302072c31b253903064698319119d02fe042808905da3c92057c0af01ee021c04485370ca623b46438904815f00c4010817d010a02245f985ab1e3a02bc9328f26815f021404480c109422ddc7824031817e00860098021045608b40728e448043021c0448fa9006202240438fab0042259430280528043)))) (q (q (ReplayFast.packedGroup 6 0x106c4a5863909ca00a401b845b057a0222028c03705f60ff409a80371616152c01f826f065a014201fc03f0709014617981f32051012e0b286d8807f0434612403b80f20f8a01bc0370c0209c40b28389013e0f4201bc529011200dc1478cef1752172c06980e305aa01440558a87026a100a01bc92323420a3a00cc5350005004635882950bf61b4c001c003002227f2001c0190b9e000a008c003006e00ec1d8801113a900ee01c803b012a292a01dca490b86000a01bc5cf00fd000e002864b0076469c01d8037000a000c0258081007e015403e83fd00d500fe01b8231000a00fc364404b80061c146274037806e00ec00286c90ff21f040f790ed148d00de5ac803716ca03fc002403f90061d9401b808a8077314c00280ff191e00de01b803b000a005c2d386c90ff21f040258015000500ee0028037002e1634001803b037200fc1758019052a43bc136814c807f000c0028037002e0bac0dc8a870a9613c403290450b6e080201dc005006e005c2c690b103ea076c52486652162308411b8315211900de523809b0005009600981ae803f0dcc03f4003803e173c00140239b6a0a54079866c803f00940024003804a000c00240098be2436a001c003148e002403f8023003e28b42438a4a801300640098003001204e40d7867700c2070400981af0b1e01cc5e9400980fe2bdc2d884e705b1000e0f780250b9201545cd8ae9168634ac2e5807f002600646009009192200244a2811b0f6610cc1c2875d0ebe1d8c3a18773006e00ec683803f0aca111c2df8a5f0aaa43f430582c1053e000a01dc0250b9216fc6d982b10aaa00ea01bc72f17360a0404c8ce6804b009400985cb0d92200c3b287f9011e008c01b808b137a01ec149408b967e313c5cb87e9191500de01282a1002600dc04782eb200e46841478bce804b01bc045809317f6313c03c90b50049024e2e5805a811701bc0478645162e2bf45868b3f053a015407888a3168101ee3428037011e192c03786c900261fe40458047234e0224050403780f6024c2a380551a463d1c01b85c50145024e03d80230e6101ee02d808f0b9601ea047c08f012e17ac525408f8126008c39880970d921fe43e087ff0026023c05290ed1595029630e8c710141028e6608ae48143008c573921d1a09025e0f78a468127023c0f7802300de2fec62780790032025c0a9923701261cc469180c90e95025e8458bfa81271754697408f83de08c43258023011e01bc5fd8c4f15c62cfc6ca8d2500f20a7419190b5003241e468b80751a02134416386711a7a1b0c3fc87f70a761d2439f9237058617540b8408f811e1b2440187650cd613b4083408f810a27f2046c27d0861022e19a865112f90226062847c804b16dc6964023811a0984047830d162e30540448c55004a008c2e18543176d0226047830d01160224629408f84c202345578ae3011e2ba436487f90f8243b4573408f94da023401280230b862a3c0fc8ae4811b07bc0458a7d061a2d62045c30b06262a7a044c6c90ff21f048768c4f03de2d62040c30b0101005614a86b10bf60052043c1ef004a0014042c2eb03a20c5480e881681070d3c563407b85760c942f98b7e80f30ad406b4073824a183a036c0a907de1aea030c6390251017e32385f304f100ae29d802a80b7006400980d680b3095c07a802a80a716ec64e404f938217bc52c404d93f614445b240458a2a1c52001c1970005010665d81e7210100fe26a84cf1a0d00f62e78012806f004c086402f8b96004a001c0030ef100ae001810a8043000c145401b848e0d1c5f2816c802701fc008c02b056200fc01b802f07ca006c0158af7006e00fc0178011056a1a4c34b80550c2a186c7ef82a306520934076802105a6463c05986310ada000c12b8195020a0734655842f002500860018011005e2bdc00d8055007e1a5c349802b05da18547ef824d0c360ca407682a3007a17ec2d380370082130400c82b50b7a159c31e806104aa4b24279856d039a12fc022813b059e08ac318869f0332013410886c100421cf2026cd1d09063b2476f8e9b07f615aa022c4bf059e189413d401b805600bc176801a808318cc33392c909e500fe57b8011169d00be01780378022013a017c02b05da004400c84f509ee072c0e0402b80222bdc3e3401b80aa1742008c02f0b7e00bc008866500560b3c169801b0c6e177c923401b80560bb415880590cca0a843eb810f014600fc00d8529051a185c7ef81f5008233a2015c0590cca0134150821f0fae043c37f802b1fbe006c01b4041806a13d2017c02f0b92015403e85b0807f016401f402f8ba20bb4354804503c2138a008c05b05da0044332843e8023016c176843f00b2016c158804d0542006415a85a70b4a004412d839f0732037c57980e7005e1804346869d0bb2175c03b8cbf0d6e226c08282490c3e216c3d886d88023169402d805905620bb402692490542006c0298231006a079c020801112b61f941ae91090242115c1f8889d09ea017c930828d0bae327c2d685d30d7249d420f843703fe4aa407780b880bf180400c8b890e3e093a029c059054208dc0fa82e90b1246142de401180b6169400d805905620a8400c81e700a644244b786f500ee0b3444d8641002216f2029c2a100820064390805f059a014c31b87ef0b79014e176803500a6) (q (ReplayFast.packedGroup 6 0x1c35090210d42001c57b8ea7018e4092007c5cf0d41001e002800f000a00f40054001800200a4009800a800300a4009832d000a004c0008157043e00d401f84e71d4e008c1578007018e4082011c0050cea3a9c087901f0046409201fcea7204e009c8104013800a1aac89284eb0025000601c80050b8620ac00084c500e100ee2e18004806f172400240358b9e0012019c5f100220a42018c25d000500be14e86830d0e07e43d186130e8213f4001402d800a1374016865f027a00bc8ba869109ba36b42e4865f08c201d48cb402f89ba197c084802d805e118401a8667005a04dc00284a5102100b6333803508c2004c8cc8d750d22465a015c6a9000900a60078004804f0ef403f4023878201fa010c3c300fd00761e2807e8037133c03f40178c92301c5d18c9b19e20c3c18d896a80230dc403f4005800a024c00840158a2a000a008c05b003a006c00a8011002e00a45c18d230e61007600a8011002e2a0200dc0150022005c54080110036005c3a587308037009c00ac01714b217ec00a86c90fee421c3258011002e000c2a0801b052a016c1d884310b8a180c16d8e41102e417c02087f30a6206641f8828d0a4a029c6d480230d72137c4a48058803717ec00a80430d5e005c00e8a00802b019c00b8a4e8023005c36487f922ba000c0108c61002230d41ec85e100b6171462f4011804200440018015003601b402d401b8d9248ec00b8645194a006c35e8055186a01946214021802206e40088021002e000c36487f90c8a016c036804b19aa00ac38a830913f6327463c82f70c0a38aa015c01701fe014a010c01700063294010802b01fe3522015c05b005201545e589fa80431b2491d80170c8a2e0c02586bd00aa334a00ac1b9002300ac00b80390022005401089ed01fe324a010c0390056004400a80030042005c0168a008043005c260809d2226328a008c0d70042045406b800302de005c33987f7210e1cfc0088c57180627b401b82c50f4614c468f813b1a6e079c0f680568057016c015852b026a00a42d9402b804e1b243fc80170c8a01ac6ce8714804f005c027401b98c217bc5ad4017804e1b243fc87c1002e43b491d80030036191455b80da804f009c086401780361b2401580170ff21f042f880310b31006e019802b0036005c01d8091040e008463a8c7b0d921fdc8438c7d000614fc32640218042012201dc06f0036005c019808713f100ce19b86c90fee421c3fc87c1003600ac2c68017019600cc8768cdd19da14e461c40338036005c2398c390bf601e2015c6c90ff21f04015803f21da006c513402d9326030a015c6c90ff21f048768a34804f021400b401b821a005c300805b054200a400d80271a6a401c0e0837f0066370c14680e911fe496431784df07ce10c42e291b3047e0774464402786fe24d200dc6c90ff21f04876805b005a149400b8029021a00ac013803b0c02006c2098ba9086e4964218402d802e016c086802b004e00b201dc05b0052005c300810d0056009c00d90bb005b070400b805b05d6083a00dc01703da1b243fc87950f820da400d85970b320274313868508ee28d2013c02700da0bac054852d0562033a015c6c90ff21f04876886a803b1b24401876524d63dac903401b803a32ca00bc01b002e163401d804700b6401c85882eb219630ac16a81f5005600b42988e6f062a0e8c611403b88e62712015c2eb0d6606e44588bd0803701442c6803b00361b242ab88011006011c3b9876500b603641d8804511722d4457a8b550c9600a419f833b16ae095c142831d09a215940158d44808b00ec00d8557008e01440228bcb14e9011601d801b0aae016c36488030eca1fe43d484ed00c600a44fd8363000500ee01d805d1b92014432280450afe013438a4045807601746e480510c8a011438a8bcb118d00ee02e86c910061d946e487c100a2011c02d83b100c200ec05b922d17962c4a030c047051a3c8c1f880470aae17cc1b4806902ca1ae434e842306aa11243c791cf1bde0ea202ec065040e018402e800280c3012c023405d8b1a2e0c364923b00a2191403080db00762d5402e920680c701440238b670d922d8c07087f88077016c36487f90f8200ec4fd811321da31f2025c05b00773d4401d40458bd617cc028858d1a922f2c5af401b80e6014402d801b0052012c19086c90ff2191402280028097016c00d80290b1a012c2f880828097191402886c92476006c02d802900ee018c0258319153501de14b80631555006e028858d0006006c28a80771a921cc203bc5150d921fe40288645016e01142f485eb00f22d7a00dc6c910061d943fc805100f6006c39882930bd201dc539401b9fc20c6400d407b82da0a4c53a40798d92200c3b28077a40e49ac301808c80e701440238b67179627b2032c02900b5018e35e800280c32f1435e8b8080ab144439840518cd6041c6f88d56809707545b6864b234e31f201fc5f10d8900ee272803a8043494c10f8337068616b403b834b0d3a018c118866d04ae465401f8d812272107c0ff8020807f1a4405488391cea0ac45d0403b826a471465b82048053173c014403793da25a460140298b960a3c0b28b0b0052152c01b804b021a0144294803b007e02b2025c02900a214a4585854b070a0704147804b10c900a601486930c020892014c5290712) (ReplayFast.packedGroup 5 0x1a8c007881b002e00a402187c10022419a00ec01b0046002c01b802f00962bdc01c803f003e3adc020904f003a008201fc00f0046276200dc01b00460154324803714ae276c51280050cae17c428e80c3061243aa00ac015007d008600a8020808700540214027802a009a00cc015003100f600a803c806700541b74031802a014a015c02b214d00be00a8398805b00545964029802a2f9a000c0150001006e00a8a32802f00545f74013802a2c22007c02503f20c6c73381bb103a18a42c940098af20eb2002c025007600242fc85fb000a2d1400b80151a210016004803b004a00d42fd85f90d1e004c01986a115ee00c4002839900a2015408e904f001e3ada004c03b005e00940048a57009a00d401986a115ee00b402a85ad1932000c014851100350136012802f0076295c0048035006300cc016805500d6006e01c804700be270a004ca570012294402a8035002a28cc00d801f0061002600a802b006a1a8457b80550b5a1a6484a8c990a1a0474512805d001100560168014805f009401d89da804b008c012860513b900060008a9c804b009401a8037006600e415a800b005a01343298049018615e400f802f03d5009601283090185009601c81f90636009416080150276010425b85311629009618d87430ebe0cea009c0250025012e01186a0801f0074007402980022b52010c0230d420084005904c804b013c01240218046012c014905300423aea014c053003e015a00bc029002d0016081800480bb00a46f3405b8052340a02cc0291609015e0148bba80ab00a45de400b8052002a029c029026101462708004809f197c002404d805227ea025c029065901260148a00808f00a450140458052272a021c0050b922fbc2f58bf0807f0004569403d800229aa013c0011519003e01e92530052003c0118043004e002c01f4027800a003c0118039000e403475d82111faa20ac2e38026808700a400780230aae01ac13e8043000e386c061804513f6274418490ad0cae078c4a185d51469011600285cf003500fe002803f0025010e0078023000a00a4009867f0016414a007c0050046003a020c0050cfe004a01ec0350052008c3508af7007a0c9c75d80050026009c01fc67f20a500f6002802900662bdc01186a109c2002c75d9053004f009c8284033804a004a00ac013006a0092000c015000200dc5184023807a001200cc0050b922cea000c039003228bc00180050b9e170c5198029000a2bdc00082ed0d4204c42d689fb00be0c440198023051a03346174023800a000417686ab169642545f34019800a00f44e8802913f60c4400c8b148027001401e80050b9e))) (q (ReplayFast.packedGroup 2 0x8c2fc800b00b2194c01285ad00b600ac411852f0fc1002e01b8023001e2764011801f001615e401286530d46206c3e085968003012c57b8023006216b401b85f90056009c00a803d0002002601280088023008c00d801d006e004400c8013006600b42bc865b004a073c8f1805a8023008c0188653004a) (q (ReplayFast.packedGroup 1 0xe402480470186002402240018076012c57b80230022000402a85ad0bf200ac01b8023000a008c4ed80c3131a0174006815d00050006000804b15ee) (ReplayFast.packedGroup 0 0x350002008c01b803b000e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok36195 : (runProg 6 (evenMask 217) (s36195,get4 s36195 0) p36195).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H4_R1_H1_R1_H1_R1_H2_R1.H2 := by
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
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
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
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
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
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z603 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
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
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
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
  have Z864 := (m.sepC 17 (by decide))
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
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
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
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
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
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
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
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1359 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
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
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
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
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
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
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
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
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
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
  have Z1713 := (m.upC 33 0 [32, 35, 37] (by decide))
  have Z1718 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1731 := (m.upC 33 0 [37, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1739 := (m.upC 33 1 [32, 35, 37] (by decide))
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
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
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
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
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
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1926 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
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
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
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
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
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
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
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
  have Z2455 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2484 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2486 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2490 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2499 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2515 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2566 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2583 := (m.lowC 49 0 [48, 51, 53, 33, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2590 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2630 := (m.upC 50 0 [54, 58, 34] (by decide))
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
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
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
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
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
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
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
  have Z3376 := (m.bitC 5 3 (by decide))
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
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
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
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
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
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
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
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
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
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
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
  have Z3784 := (m.bitC 50 0 (by decide))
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
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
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
  have Z3895 := (m.poolC true [11] [2, 4] 1 0 (by decide))
  have Z3903 := (m.poolC true [19] [2, 4] 1 0 (by decide))
  have Z3915 := (m.poolC true [26] [2, 4] 1 0 (by decide))
  have Z3939 := (m.poolC true [42] [2, 4] 1 0 (by decide))
  have Z3947 := (m.poolC true [47] [2, 4] 1 0 (by decide))
  have Z3974 := (m.poolC true [11, 13] [2] 1 0 (by decide))
  have Z3976 := (m.poolC true [11, 13] [4] 0 1 (by decide))
  have Z3978 := (m.poolC true [11, 19] [2] 1 0 (by decide))
  have Z3979 := (m.poolC true [11, 19] [4] 0 0 (by decide))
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
  have Z4028 := (m.poolC true [11, 49] [4] 0 1 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4031 := (m.poolC true [11, 50] [4] 0 0 (by decide))
  have Z4034 := (m.poolC true [11, 52] [2] 1 0 (by decide))
  have Z4036 := (m.poolC true [11, 52] [4] 0 1 (by decide))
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
  have Z4154 := (m.poolC true [19, 42] [2] 1 0 (by decide))
  have Z4160 := (m.poolC true [19, 44] [4] 0 1 (by decide))
  have Z4162 := (m.poolC true [19, 47] [2] 1 0 (by decide))
  have Z4171 := (m.poolC true [19, 50] [4] 0 0 (by decide))
  have Z4176 := (m.poolC true [19, 52] [4] 0 1 (by decide))
  have Z4184 := (m.poolC true [19, 59] [4] 0 1 (by decide))
  have Z4195 := (m.poolC true [21, 26] [4] 0 0 (by decide))
  have Z4197 := (m.poolC true [21, 28] [2] 0 0 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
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
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4339 := (m.poolC true [26, 44] [4] 0 0 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4344 := (m.poolC true [26, 47] [4] 0 1 (by decide))
  have Z4347 := (m.poolC true [26, 49] [4] 0 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4379 := (m.poolC true [28, 37] [4] 0 0 (by decide))
  have Z4380 := (m.poolC true [28, 37] [4] 0 1 (by decide))
  have Z4387 := (m.poolC true [28, 42] [4] 0 0 (by decide))
  have Z4390 := (m.poolC true [28, 44] [2] 1 0 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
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
  have Z4482 := (m.poolC true [35, 44] [2] 1 0 (by decide))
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
  have Z4575 := (m.poolC true [41, 52] [4] 0 0 (by decide))
  have Z4576 := (m.poolC true [41, 52] [4] 0 1 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4597 := (m.poolC true [42, 49] [2] 0 0 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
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
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4659 := (m.poolC true [47, 52] [4] 0 0 (by decide))
  have Z4660 := (m.poolC true [47, 52] [4] 0 1 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4680 := (m.poolC true [49, 52] [4] 0 1 (by decide))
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
  have Z4907 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [13, 42, 52] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [19, 21, 52] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [19, 26, 44] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [19, 28, 52] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [19, 37, 52] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [19, 44, 49] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [19, 44, 52] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [21, 42, 52] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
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
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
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
  have Z5535 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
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
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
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
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [37, 42, 52] [] 0 0 (by decide))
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
  have Z5743 := (m.poolC true [37, 50, 52] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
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
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5878 := (m.poolC false [5] [57, 60] 0 1 (by decide))
  have Z5890 := (m.poolC false [12] [57, 60] 0 1 (by decide))
  have Z5902 := (m.poolC false [18] [57, 60] 0 1 (by decide))
  have Z5906 := (m.poolC false [20] [57, 60] 0 1 (by decide))
  have Z5918 := (m.poolC false [30] [57, 60] 0 1 (by decide))
  have Z5922 := (m.poolC false [33] [57, 60] 0 1 (by decide))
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
  have Z6029 := (m.poolC false [5, 9] [57] 0 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 39] [60] 0 1 (by decide))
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
  have Z6585 := (m.poolC false [30, 43] [57] 0 0 (by decide))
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
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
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
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 12, 46] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 20, 54] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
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
  have Z6884 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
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
  have Z6959 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 20, 46] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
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
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 20, 27] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 27, 36] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 20, 30] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 20, 39] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 20, 43] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 20, 46] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 20, 54] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 23, 27] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 36] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [18, 30, 39] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 36, 43] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [20, 27, 46] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 30, 36] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [20, 30, 46] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [20, 43, 46] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [23, 30, 39] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [23, 36, 43] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [27, 36, 46] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 46, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [34, 36, 39] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [34, 36, 46] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [36, 39, 46] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [36, 43, 54] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [43, 46, 54] [] 0 0 (by decide))
  intro h12 h28 h63 h64 h76 h80 h82 h84 h90 h93 h94 h99 h104 h109 h116 h117 h120 h127
  have u12 := negOk (f:=f) (i:=12) (fun eq => h12 ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u82 := posOk (f:=f) (i:=82) ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mpr h82)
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
  have u18 := (R u82 Z864 82)
  have u26 := (R u90 Z1288 90)
  have u52 := (R u116 Z2666 116)
  have u56 := (R u120 Z2878 120)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u122 := (R u126 (R u121 (R u90 Z2998 90) 121) 126)
  have u61 := (R u63 (R u62 (R u57 Z3125 57) 62) 63)
  have good : Claims4 f s36195 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3863,(R (R Z7690 u28 28) u99 99),(R u1 Z3 1)⟩,⟨Z943,(R (R Z4832 u12 12) u76 76),Z943,Z943⟩,⟨Z1948,(R Z5486 u109 109),Z1948,Z1948⟩,⟨(R u126 Z2818 126),Z6532,(R u126 Z2818 126),(R u126 Z2818 126)⟩⟩,⟨⟨(R (R Z193 u76 76) u84 84),Z4080,(R (R Z193 u76 76) u84 84),(R (R Z193 u76 76) u84 84)⟩,⟨Z1193,Z4931,Z1193,Z1193⟩,⟨Z2166,(R Z5609 u109 109),Z2166,Z2166⟩,⟨(R Z3120 u122 122),Z6767,(R Z3120 u122 122),(R Z3120 u122 122)⟩⟩,⟨⟨(R u80 (R u71 Z368 71) 80),Z4423,(R u80 (R u71 Z368 71) 80),(R u80 (R u71 Z368 71) 80)⟩,⟨(R Z1470 u61 61),(R Z5071 u84 84),(R Z1470 u61 61),(R Z1470 u61 61)⟩,⟨Z2313,(R Z5762 u109 109),Z2313,Z2313⟩,⟨Z3428,Z6900,Z3428,Z3428⟩⟩,⟨⟨Z683,(R (R Z4740 u12 12) u76 76),Z683,Z683⟩,⟨Z1740,Z5261,Z1740,Z1740⟩,⟨(R u121 Z2535 121),(R Z6076 u99 99),(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3665,(R Z7248 u28 28),Z3665,Z3665⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),Z3885,(R (R Z7734 u28 28) u99 99),(R u65 Z23 65)⟩,⟨Z1044,(R (R Z4852 u12 12) u76 76),Z1044,Z1044⟩,⟨(R u7 Z1981 7),(R Z5522 u93 93),(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R u57 Z2939 57),Z6592,(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨Z288,(R Z4124 u84 84),Z288,Z288⟩,⟨(R u121 (R u90 Z1265 90) 121),(R Z4972 u93 93),(R u121 (R u90 Z1265 90) 121),(R u121 (R u90 Z1265 90) 121)⟩,⟨Z2207,(R Z5648 u117 117),Z2207,Z2207⟩,⟨(R (R u63 (R Z3232 u61 61) 63) u64 64),(R Z6832 u99 99),(R (R u63 (R Z3232 u61 61) 63) u64 64),(R (R u63 (R Z3232 u61 61) 63) u64 64)⟩⟩,⟨⟨Z436,Z4494,Z436,Z436⟩,⟨Z1565,(R Z5128 u84 84),Z1565,Z1565⟩,⟨(R u62 Z2368 62),Z5797,(R u62 Z2368 62),(R u62 Z2368 62)⟩,⟨Z3515,Z6965,Z3515,Z3515⟩⟩,⟨⟨(R u80 (R u71 Z740 71) 80),(R (R (R Z4759 u12 12) u76 76) u84 84),(R u80 (R u71 Z740 71) 80),(R u80 (R u71 Z740 71) 80)⟩,⟨Z1763,Z5296,Z1763,Z1763⟩,⟨(R u116 Z2598 116),Z6184,(R u116 Z2598 116),(R u116 Z2598 116)⟩,⟨Z3725,(R Z7333 u28 28),Z3725,Z3725⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),(R (R (R Z3995 u12 12) u76 76) u93 93),(R (R Z7760 u28 28) u104 104),(R u1 Z40 1)⟩,⟨(R Z1102 u18 18),(R (R (R Z4872 u12 12) u76 76) u117 117),(R Z1102 u18 18),(R Z1102 u18 18)⟩,⟨Z2041,(R Z5544 u93 93),Z2041,Z2041⟩,⟨(R u121 Z2963 121),(R Z6680 u104 104),(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R u7 Z310 7),Z4207,(R u7 Z310 7),(R u7 Z310 7)⟩,⟨(R Z1362 u28 28),Z4997,(R Z1362 u28 28),(R Z1362 u28 28)⟩,⟨Z2242,(R Z5681 u109 109),Z2242,Z2242⟩,⟨Z3328,Z6857,Z3328,Z3328⟩⟩,⟨⟨(R Z517 u12 12),(R Z4575 u117 117),(R Z517 u12 12),(R Z517 u12 12)⟩,⟨Z1637,(R (R (R Z5168 u84 84) u109 109) u117 117),Z1637,Z1637⟩,⟨(R u63 Z2415 63),Z5906,(R u63 Z2415 63),(R u63 Z2415 63)⟩,⟨Z3574,(R Z7009 u99 99),Z3574,Z3574⟩⟩,⟨⟨(R u80 (R Z807 u76 76) 80),(R (R Z4778 u12 12) u76 76),(R u80 (R Z807 u76 76) 80),(R u80 (R Z807 u76 76) 80)⟩,⟨Z1831,(R Z5429 u93 93),Z1831,Z1831⟩,⟨(R u116 Z2695 116),Z6264,(R u116 Z2695 116),(R u116 Z2695 116)⟩,⟨Z3776,Z7572,Z3776,Z3776⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R (R Z4026 u12 12) u76 76),(R Z7808 u104 104),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u7 Z1146 7),(R (R (R Z4899 u12 12) u76 76) u117 117),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u121 Z2112 121),(R (R Z5573 u93 93) u117 117),(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨(R u121 Z3048 121),Z6737,(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨(R u71 Z330 71),Z4347,(R u71 Z330 71),(R u71 Z330 71)⟩,⟨Z1389,(R Z5029 u109 109),Z1389,Z1389⟩,⟨Z2274,(R Z5726 u109 109),Z2274,Z2274⟩,⟨Z3380,Z6878,Z3380,Z3380⟩⟩,⟨⟨Z620,(R Z4644 u109 109),Z620,Z620⟩,⟨(R u65 Z1695 65),Z5235,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R (R Z2478 u16 16) u64 64),(R Z5992 u28 28),(R (R Z2478 u16 16) u64 64),(R (R Z2478 u16 16) u64 64)⟩,⟨Z3617,(R Z7152 u99 99),Z3617,Z3617⟩⟩,⟨⟨(R u65 Z853 65),(R (R (R Z4813 u12 12) u76 76) u93 93),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1894,Z5449,Z1894,Z1894⟩,⟨(R Z2741 u61 61),Z6448,(R Z2741 u61 61),(R Z2741 u61 61)⟩,⟨Z3818,(R Z7615 u99 99),Z3818,Z3818⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z3873,(R Z7694 u28 28),(R u1 Z7 1)⟩,⟨(R Z966 u84 84),(R (R Z4838 u12 12) u76 76),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨Z1957,(R Z5495 u117 117),Z1957,Z1957⟩,⟨(R u63 Z2842 63),(R (R Z6549 u28 28) u104 104),(R u63 Z2842 63),(R u63 Z2842 63)⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),Z4086,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R Z1205 u56 56),Z4953,(R Z1205 u56 56),(R Z1205 u56 56)⟩,⟨Z2175,(R Z5625 u109 109),Z2175,Z2175⟩,⟨(R u62 Z3193 62),(R Z6808 u28 28),(R u62 Z3193 62),(R u62 Z3193 62)⟩⟩,⟨⟨(R u1 Z398 1),Z4442,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u62 Z1504 62),(R Z5092 u84 84),(R u62 Z1504 62),(R u62 Z1504 62)⟩,⟨(R Z2320 u61 61),Z5768,(R Z2320 u61 61),(R Z2320 u61 61)⟩,⟨Z3445,Z6920,Z3445,Z3445⟩⟩,⟨⟨(R u80 Z693 80),(R (R Z4744 u12 12) u76 76),(R u80 Z693 80),(R u80 Z693 80)⟩,⟨Z1749,Z5266,Z1749,Z1749⟩,⟨(R u121 Z2548 121),Z6100,(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3677,(R Z7253 u28 28),Z3677,Z3677⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3915,(R Z7738 u28 28),(R u65 Z27 65)⟩,⟨(R Z1072 u117 117),(R (R Z4857 u12 12) u76 76),(R Z1072 u117 117),(R Z1072 u117 117)⟩,⟨(R u7 Z1990 7),(R Z5527 u93 93),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u57 Z2946 57),Z6616,(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨Z293,(R Z4142 u84 84),Z293,Z293⟩,⟨(R u121 Z1277 121),Z4979,(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2219,(R Z5659 u117 117),Z2219,Z2219⟩,⟨(R u126 (R u120 Z3301 120) 126),(R Z6840 u28 28),(R u126 (R u120 Z3301 120) 126),(R u126 (R u120 Z3301 120) 126)⟩⟩,⟨⟨(R (R Z464 u12 12) u26 26),Z4516,(R (R Z464 u12 12) u26 26),(R (R Z464 u12 12) u26 26)⟩,⟨Z1585,(R Z5132 u84 84),Z1585,Z1585⟩,⟨(R u126 Z2391 126),(R (R Z5819 u109 109) u117 117),(R u126 Z2391 126),(R u126 Z2391 126)⟩,⟨Z3524,(R Z6975 u99 99),Z3524,Z3524⟩⟩,⟨⟨(R u71 Z748 71),(R (R (R Z4763 u12 12) u76 76) u84 84),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1788,Z5305,Z1788,Z1788⟩,⟨Z2630,Z6200,Z2630,Z2630⟩,⟨Z3735,Z7340,Z3735,Z3735⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R Z4002 u12 12) u76 76),(R Z7767 u28 28),(R u65 Z63 65)⟩,⟨(R u82 Z1114 82),(R (R (R Z4878 u12 12) u76 76) u109 109),(R u82 Z1114 82),(R u82 Z1114 82)⟩,⟨(R Z2051 u56 56),(R (R Z5551 u93 93) u109 109),(R Z2051 u56 56),(R Z2051 u56 56)⟩,⟨(R u62 (R u57 Z2971 57) 62),Z6713,(R u62 (R u57 Z2971 57) 62),(R u62 (R u57 Z2971 57) 62)⟩⟩,⟨⟨(R u7 Z317 7),Z4220,(R u7 Z317 7),(R u7 Z317 7)⟩,⟨Z1369,Z5007,Z1369,Z1369⟩,⟨Z2247,(R Z5689 u117 117),Z2247,Z2247⟩,⟨Z3341,Z6862,Z3341,Z3341⟩⟩,⟨⟨Z538,Z4597,Z538,Z538⟩,⟨(R u80 Z1642 80),Z5210,(R u80 Z1642 80),(R u80 Z1642 80)⟩,⟨Z2434,Z5930,Z2434,Z2434⟩,⟨Z3591,(R Z7048 u104 104),Z3591,Z3591⟩⟩,⟨⟨Z811,(R (R (R Z4799 u12 12) u76 76) u93 93),Z811,Z811⟩,⟨(R u116 Z1858 116),Z5434,(R u116 Z1858 116),(R u116 Z1858 116)⟩,⟨(R u120 (R u116 Z2703 116) 120),Z6280,(R u120 (R u116 Z2703 116) 120),(R u120 (R u116 Z2703 116) 120)⟩,⟨Z3783,(R (R Z7590 u28 28) u99 99),Z3783,Z3783⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R (R (R Z4034 u12 12) u76 76) u117 117),(R Z7820 u99 99),(R u71 (R u65 Z126 65) 71)⟩,⟨(R u71 Z1161 71),(R Z4910 u84 84),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R u121 Z2125 121),Z5588,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R Z3069 u127 127),(R Z6741 u99 99),(R Z3069 u127 127),(R Z3069 u127 127)⟩⟩,⟨⟨Z334,(R Z4379 u93 93),Z334,Z334⟩,⟨Z1393,(R Z5034 u109 109),Z1393,Z1393⟩,⟨Z2282,Z5732,Z2282,Z2282⟩,⟨Z3386,Z6885,Z3386,Z3386⟩⟩,⟨⟨Z626,Z4666,Z626,Z626⟩,⟨Z1712,Z5241,Z1712,Z1712⟩,⟨(R u80 Z2484 80),Z6008,(R u80 Z2484 80),(R u80 Z2484 80)⟩,⟨Z3632,(R Z7158 u104 104),Z3632,Z3632⟩⟩,⟨⟨(R u82 Z897 82),(R (R (R Z4817 u12 12) u76 76) u93 93),(R u82 Z897 82),(R u82 Z897 82)⟩,⟨(R Z1920 u117 117),Z5457,(R Z1920 u117 117),(R Z1920 u117 117)⟩,⟨Z2772,Z6464,Z2772,Z2772⟩,⟨Z3824,(R Z7633 u28 28),Z3824,Z3824⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3877,(R Z7707 u104 104),(R u1 Z15 1)⟩,⟨Z976,(R (R Z4842 u12 12) u76 76),Z976,Z976⟩,⟨Z1969,(R Z5511 u93 93),Z1969,Z1969⟩,⟨(R u120 Z2858 120),(R Z6568 u28 28),(R u120 Z2858 120),(R u120 Z2858 120)⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),Z4095,(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R u120 Z1217 120),Z4959,(R u120 Z1217 120),(R u120 Z1217 120)⟩,⟨(R Z2185 u122 122),(R Z5630 u109 109),(R Z2185 u122 122),(R Z2185 u122 122)⟩,⟨(R u126 Z3198 126),Z6814,(R u126 Z3198 126),(R u126 Z3198 126)⟩⟩,⟨⟨(R u65 Z418 65),Z4471,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u62 Z1516 62),(R (R Z5103 u84 84) u93 93),(R u62 Z1516 62),(R u62 Z1516 62)⟩,⟨(R u62 Z2354 62),Z5774,(R u62 Z2354 62),(R u62 Z2354 62)⟩,⟨Z3456,Z6924,Z3456,Z3456⟩⟩,⟨⟨(R u7 Z719 7),(R (R Z4749 u12 12) u76 76),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1753,Z5275,Z1753,Z1753⟩,⟨(R Z2581 u52 52),Z6128,(R Z2581 u52 52),(R Z2581 u52 52)⟩,⟨Z3696,(R Z7267 u104 104),Z3696,Z3696⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R (R Z3976 u12 12) u76 76),(R Z7744 u28 28),(R u65 Z31 65)⟩,⟨Z1076,(R (R Z4862 u12 12) u76 76),Z1076,Z1076⟩,⟨(R u7 Z1996 7),(R (R Z5534 u93 93) u109 109),(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u121 Z2955 121),(R (R Z6636 u99 99) u104 104),(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨Z297,(R Z4171 u84 84),Z297,Z297⟩,⟨(R u90 (R u82 Z1328 82) 90),Z4984,(R u90 (R u82 Z1328 82) 90),(R u90 (R u82 Z1328 82) 90)⟩,⟨Z2228,Z5667,Z2228,Z2228⟩,⟨(R u126 (R u120 Z3305 120) 126),(R Z6844 u28 28),(R u126 (R u120 Z3305 120) 126),(R u126 (R u120 Z3305 120) 126)⟩⟩,⟨⟨(R u90 Z483 90),Z4530,(R u90 Z483 90),(R u90 Z483 90)⟩,⟨(R (R Z1603 u93 93) u127 127),(R Z5141 u84 84),(R (R Z1603 u93 93) u127 127),(R (R Z1603 u93 93) u127 127)⟩,⟨Z2401,(R (R Z5828 u109 109) u117 117),Z2401,Z2401⟩,⟨Z3531,Z6984,Z3531,Z3531⟩⟩,⟨⟨(R u80 Z788 80),(R (R (R Z4770 u12 12) u76 76) u93 93),(R u80 Z788 80),(R u80 Z788 80)⟩,⟨Z1818,(R Z5420 u93 93),Z1818,Z1818⟩,⟨(R Z2635 u52 52),Z6224,(R Z2635 u52 52),(R Z2635 u52 52)⟩,⟨Z3756,(R (R Z7357 u28 28) u104 104),Z3756,Z3756⟩⟩⟩,⟨⟨⟨(R u82 (R u65 Z67 65) 82),(R (R Z4012 u12 12) u76 76),(R (R Z7777 u99 99) u104 104),(R u82 (R u65 Z67 65) 82)⟩,⟨Z1129,(R (R Z4884 u12 12) u76 76),Z1129,Z1129⟩,⟨(R Z2055 u56 56),(R (R Z5561 u93 93) u109 109),(R Z2055 u56 56),(R Z2055 u56 56)⟩,⟨(R u57 Z3022 57),(R Z6721 u28 28),(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨(R u71 Z321 71),(R Z4316 u93 93),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨Z1374,Z5014,Z1374,Z1374⟩,⟨Z2254,Z5710,Z2254,Z2254⟩,⟨Z3355,(R Z6866 u99 99),Z3355,Z3355⟩⟩,⟨⟨(R Z544 u76 76),Z4614,(R Z544 u76 76),(R Z544 u76 76)⟩,⟨(R Z1654 u94 94),(R Z5222 u93 93),(R Z1654 u94 94),(R Z1654 u94 94)⟩,⟨(R (R Z2451 u109 109) u127 127),Z5956,(R (R Z2451 u109 109) u127 127),(R (R Z2451 u109 109) u127 127)⟩,⟨Z3608,Z7107,Z3608,Z3608⟩⟩,⟨⟨(R u1 Z828 1),(R (R Z4803 u12 12) u76 76),(R u1 Z828 1),(R u1 Z828 1)⟩,⟨(R (R Z1866 u99 99) u104 104),Z5438,(R (R Z1866 u99 99) u104 104),(R (R Z1866 u99 99) u104 104)⟩,⟨(R u116 (R Z2716 u84 84) 116),Z6408,(R u116 (R Z2716 u84 84) 116),(R u116 (R Z2716 u84 84) 116)⟩,⟨Z3789,(R Z7594 u28 28),Z3789,Z3789⟩⟩⟩,⟨⟨⟨(R Z163 u12 12),(R (R Z4043 u12 12) u76 76),(R Z7827 u99 99),(R Z163 u12 12)⟩,⟨(R u71 Z1169 71),Z4922,(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨Z2145,(R Z5594 u117 117),Z2145,Z2145⟩,⟨(R (R Z3094 u28 28) u64 64),Z6745,(R (R Z3094 u28 28) u64 64),(R (R Z3094 u28 28) u64 64)⟩⟩,⟨⟨(R u7 Z340 7),(R (R Z4391 u93 93) u109 109),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R u90 Z1433 90),Z5040,(R u90 Z1433 90),(R u90 Z1433 90)⟩,⟨(R Z2291 u76 76),Z5738,(R Z2291 u76 76),(R Z2291 u76 76)⟩,⟨Z3413,(R Z6891 u28 28),Z3413,Z3413⟩⟩,⟨⟨(R (R Z650 u93 93) u109 109),(R Z4696 u117 117),(R (R Z650 u93 93) u109 109),(R (R Z650 u93 93) u109 109)⟩,⟨Z1724,Z5247,Z1724,Z1724⟩,⟨(R u80 Z2493 80),Z6028,(R u80 Z2493 80),(R u80 Z2493 80)⟩,⟨Z3644,Z7176,Z3644,Z3644⟩⟩,⟨⟨(R u82 Z909 82),(R (R (R Z4821 u12 12) u76 76) u93 93),(R u82 Z909 82),(R u82 Z909 82)⟩,⟨Z1924,(R Z5469 u117 117),Z1924,Z1924⟩,⟨(R u62 Z2789 62),Z6484,(R u62 Z2789 62),(R u62 Z2789 62)⟩,⟨Z3835,(R Z7649 u28 28),Z3835,Z3835⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3881,Z7719,(R u65 Z19 65)⟩,⟨Z1030,(R (R Z4847 u12 12) u76 76),Z1030,Z1030⟩,⟨(R Z1974 u104 104),(R Z5515 u93 93),(R Z1974 u104 104),(R Z1974 u104 104)⟩,⟨(R u120 (R u116 Z2911 116) 120),Z6580,(R u120 (R u116 Z2911 116) 120),(R u120 (R u116 Z2911 116) 120)⟩⟩,⟨⟨Z267,Z4116,Z267,Z267⟩,⟨(R Z1229 u84 84),(R Z4967 u93 93),(R Z1229 u84 84),(R Z1229 u84 84)⟩,⟨Z2189,Z5636,Z2189,Z2189⟩,⟨(R u126 (R (R Z3210 u94 94) u122 122) 126),(R Z6824 u104 104),(R u126 (R (R Z3210 u94 94) u122 122) 126),(R u126 (R (R Z3210 u94 94) u122 122) 126)⟩⟩,⟨⟨(R u65 Z427 65),(R Z4482 u109 109),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u63 Z1557 63),(R (R Z5108 u84 84) u93 93),(R u63 Z1557 63),(R u63 Z1557 63)⟩,⟨(R u62 Z2362 62),(R Z5791 u109 109),(R u62 Z2362 62),(R u62 Z2362 62)⟩,⟨Z3503,Z6929,Z3503,Z3503⟩⟩,⟨⟨(R u7 Z725 7),(R (R (R Z4755 u12 12) u76 76) u84 84),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1759,(R (R Z5288 u109 109) u117 117),Z1759,Z1759⟩,⟨(R (R Z2586 u18 18) u52 52),(R Z6152 u104 104),(R (R Z2586 u18 18) u52 52),(R (R Z2586 u18 18) u52 52)⟩,⟨Z3712,(R Z7284 u104 104),Z3712,Z3712⟩⟩⟩,⟨⟨⟨Z35,(R (R Z3984 u12 12) u76 76),(R (R Z7751 u28 28) u99 99),Z35⟩,⟨Z1086,(R (R (R Z4868 u12 12) u76 76) u109 109),Z1086,Z1086⟩,⟨(R u71 Z2023 71),(R (R Z5538 u93 93) u117 117),(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R u121 Z2959 121),(R Z6656 u104 104),(R u121 Z2959 121),(R u121 Z2959 121)⟩⟩,⟨⟨(R u7 Z305 7),(R Z4197 u93 93),(R u7 Z305 7),(R u7 Z305 7)⟩,⟨Z1355,Z4992,Z1355,Z1355⟩,⟨Z2238,Z5673,Z2238,Z2238⟩,⟨Z3319,(R Z6849 u99 99),Z3319,Z3319⟩⟩,⟨⟨(R Z488 u76 76),Z4554,(R Z488 u76 76),(R Z488 u76 76)⟩,⟨(R (R Z1628 u28 28) u64 64),(R Z5150 u84 84),(R (R Z1628 u28 28) u64 64),(R (R Z1628 u28 28) u64 64)⟩,⟨Z2408,(R Z5864 u117 117),Z2408,Z2408⟩,⟨Z3547,(R Z6995 u28 28),Z3547,Z3547⟩⟩,⟨⟨(R u80 Z800 80),(R (R Z4774 u12 12) u76 76),(R u80 Z800 80),(R u80 Z800 80)⟩,⟨Z1823,(R Z5424 u93 93),Z1823,Z1823⟩,⟨(R u116 Z2646 116),Z6248,(R u116 Z2646 116),(R u116 Z2646 116)⟩,⟨Z3760,Z7367,Z3760,Z3760⟩⟩⟩,⟨⟨⟨(R u82 (R u65 Z71 65) 82),(R (R (R Z4020 u12 12) u76 76) u109 109),(R (R Z7798 u99 99) u104 104),(R u82 (R u65 Z71 65) 82)⟩,⟨(R u7 Z1139 7),(R (R (R Z4890 u12 12) u76 76) u117 117),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u57 Z2089 57),(R Z5567 u93 93),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u57 Z3032 57),(R Z6726 u104 104),(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨(R u71 Z326 71),(R Z4339 u109 109),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨Z1378,Z5022,Z1378,Z1378⟩,⟨Z2269,Z5715,Z2269,Z2269⟩,⟨Z3373,Z6871,Z3373,Z3373⟩⟩,⟨⟨Z603,(R Z4628 u109 109),Z603,Z603⟩,⟨(R u1 Z1674 1),(R (R Z5227 u93 93) u109 109),(R u1 Z1674 1),(R u1 Z1674 1)⟩,⟨Z2455,Z5968,Z2455,Z2455⟩,⟨Z3613,(R (R Z7130 u28 28) u99 99),Z3613,Z3613⟩⟩,⟨⟨(R u82 (R u65 Z845 65) 82),(R (R Z4807 u12 12) u76 76),(R u82 (R u65 Z845 65) 82),(R u82 (R u65 Z845 65) 82)⟩,⟨Z1879,Z5445,Z1879,Z1879⟩,⟨Z2731,(R Z6424 u99 99),Z2731,Z2731⟩,⟨Z3805,(R Z7607 u104 104),Z3805,Z3805⟩⟩⟩,⟨⟨⟨(R Z189 u76 76),Z4055,(R Z7843 u104 104),(R Z189 u76 76)⟩,⟨(R u71 Z1175 71),Z4926,(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨Z2159,Z5602,Z2159,Z2159⟩,⟨Z3107,(R Z6757 u99 99),Z3107,Z3107⟩⟩,⟨⟨(R u80 (R u71 Z362 71) 80),(R Z4404 u93 93),(R u80 (R u71 Z362 71) 80),(R u80 (R u71 Z362 71) 80)⟩,⟨Z1459,(R Z5062 u84 84),Z1459,Z1459⟩,⟨Z2299,(R Z5753 u109 109),Z2299,Z2299⟩,⟨Z3422,Z6895,Z3422,Z3422⟩⟩,⟨⟨(R Z676 u16 16),(R (R Z4736 u12 12) u76 76),(R Z676 u16 16),(R Z676 u16 16)⟩,⟨Z1734,(R Z5254 u117 117),Z1734,Z1734⟩,⟨(R u57 Z2509 57),Z6052,(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3651,(R Z7217 u28 28),Z3651,Z3651⟩⟩,⟨⟨Z926,(R (R Z4827 u12 12) u76 76),Z926,Z926⟩,⟨Z1931,(R Z5481 u109 109),Z1931,Z1931⟩,⟨(R u126 (R u120 Z2812 120) 126),(R Z6508 u99 99),(R u126 (R u120 Z2812 120) 126),(R u126 (R u120 Z2812 120) 126)⟩,⟨Z3859,(R (R Z7668 u99 99) u104 104),Z3859,Z3859⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3864,(R Z7691 u28 28),(R u1 Z4 1)⟩,⟨Z958,(R (R Z4833 u12 12) u76 76),Z958,Z958⟩,⟨Z1949,Z5488,Z1949,Z1949⟩,⟨Z2825,(R Z6536 u28 28),Z2825,Z2825⟩⟩,⟨⟨Z194,Z4082,Z194,Z194⟩,⟨Z1194,Z4932,Z1194,Z1194⟩,⟨Z2167,Z5610,Z2167,Z2167⟩,⟨(R u62 Z3188 62),(R Z6769 u28 28),(R u62 Z3188 62),(R u62 Z3188 62)⟩⟩,⟨⟨Z387,Z4431,Z387,Z387⟩,⟨(R Z1471 u61 61),(R (R Z5088 u84 84) u93 93),(R Z1471 u61 61),(R Z1471 u61 61)⟩,⟨(R Z2316 u61 61),(R Z5763 u109 109),(R Z2316 u61 61),(R Z2316 u61 61)⟩,⟨Z3430,Z6901,Z3430,Z3430⟩⟩,⟨⟨Z687,(R (R Z4741 u12 12) u76 76),Z687,Z687⟩,⟨Z1743,Z5262,Z1743,Z1743⟩,⟨(R u121 Z2541 121),Z6080,(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3668,(R (R Z7250 u28 28) u99 99),Z3668,Z3668⟩⟩⟩,⟨⟨⟨(R u65 Z24 65),Z3886,(R Z7735 u28 28),(R u65 Z24 65)⟩,⟨Z1046,(R (R Z4853 u12 12) u76 76),Z1046,Z1046⟩,⟨(R u7 Z1984 7),(R (R Z5524 u93 93) u109 109),(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R u57 Z2940 57),Z6600,(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨Z289,(R Z4132 u84 84),Z289,Z289⟩,⟨(R u121 (R u90 Z1270 90) 121),(R Z4973 u93 93),(R u121 (R u90 Z1270 90) 121),(R u121 (R u90 Z1270 90) 121)⟩,⟨Z2209,Z5654,Z2209,Z2209⟩,⟨(R (R u63 (R Z3233 u61 61) 63) u64 64),(R Z6834 u104 104),(R (R u63 (R Z3233 u61 61) 63) u64 64),(R (R u63 (R Z3233 u61 61) 63) u64 64)⟩⟩,⟨⟨Z440,(R Z4500 u117 117),Z440,Z440⟩,⟨(R u63 Z1566 63),(R Z5129 u84 84),(R u63 Z1566 63),(R u63 Z1566 63)⟩,⟨(R u126 Z2386 126),Z5800,(R u126 Z2386 126),(R u126 Z2386 126)⟩,⟨Z3517,Z6971,Z3517,Z3517⟩⟩,⟨⟨(R u71 Z742 71),(R (R (R (R Z4760 u12 12) u76 76) u84 84) u109 109),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1764,Z5298,Z1764,Z1764⟩,⟨(R u116 (R u82 Z2599 82) 116),Z6188,(R u116 (R u82 Z2599 82) 116),(R u116 (R u82 Z2599 82) 116)⟩,⟨Z3727,Z7334,Z3727,Z3727⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R (R Z3996 u12 12) u76 76) u93 93),(R (R Z7762 u28 28) u104 104),(R u1 Z42 1)⟩,⟨(R u82 Z1103 82),(R (R Z4874 u12 12) u76 76),(R u82 Z1103 82),(R u82 Z1103 82)⟩,⟨Z2043,(R Z5545 u93 93),Z2043,Z2043⟩,⟨(R (R u121 Z2964 121) u122 122),(R Z6688 u104 104),(R (R u121 Z2964 121) u122 122),(R (R u121 Z2964 121) u122 122)⟩⟩,⟨⟨(R u7 Z314 7),Z4208,(R u7 Z314 7),(R u7 Z314 7)⟩,⟨(R Z1363 u28 28),Z5000,(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨Z2243,(R (R Z5683 u109 109) u117 117),Z2243,Z2243⟩,⟨Z3333,(R Z6858 u104 104),Z3333,Z3333⟩⟩,⟨⟨(R Z518 u12 12),(R Z4576 u117 117),(R Z518 u12 12),(R Z518 u12 12)⟩,⟨(R u80 Z1638 80),(R (R Z5170 u84 84) u109 109),(R u80 Z1638 80),(R u80 Z1638 80)⟩,⟨(R u63 Z2417 63),Z5918,(R u63 Z2417 63),(R u63 Z2417 63)⟩,⟨Z3575,(R Z7016 u99 99),Z3575,Z3575⟩⟩,⟨⟨(R u80 Z808 80),(R (R Z4779 u12 12) u76 76),(R u80 Z808 80),(R u80 Z808 80)⟩,⟨Z1833,Z5431,Z1833,Z1833⟩,⟨(R u120 (R u116 Z2697 116) 120),(R Z6268 u99 99),(R u120 (R u116 Z2697 116) 120),(R u120 (R u116 Z2697 116) 120)⟩,⟨Z3778,(R Z7578 u28 28),Z3778,Z3778⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R (R Z4028 u12 12) u76 76),(R Z7809 u104 104),(R u7 (R u1 Z101 1) 7)⟩,⟨(R u7 Z1148 7),(R Z4904 u84 84),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u121 Z2117 121),(R (R Z5577 u93 93) u117 117),(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R u121 Z3058 121),(R Z6738 u28 28),(R u121 Z3058 121),(R u121 Z3058 121)⟩⟩,⟨⟨(R u71 Z331 71),Z4350,(R u71 Z331 71),(R u71 Z331 71)⟩,⟨Z1390,(R Z5030 u109 109),Z1390,Z1390⟩,⟨Z2276,(R Z5727 u109 109),Z2276,Z2276⟩,⟨Z3382,Z6880,Z3382,Z3382⟩⟩,⟨⟨Z621,Z4654,Z621,Z621⟩,⟨(R u65 Z1703 65),Z5236,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R (R Z2479 u16 16) u64 64),Z5996,(R (R Z2479 u16 16) u64 64),(R (R Z2479 u16 16) u64 64)⟩,⟨Z3618,(R (R Z7153 u99 99) u104 104),Z3618,Z3618⟩⟩,⟨⟨(R u65 Z854 65),(R (R (R Z4814 u12 12) u76 76) u93 93),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1895,(R Z5450 u117 117),Z1895,Z1895⟩,⟨(R Z2743 u61 61),Z6452,(R Z2743 u61 61),(R Z2743 u61 61)⟩,⟨Z3820,Z7619,Z3820,Z3820⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3874,(R Z7696 u28 28),(R u1 Z12 1)⟩,⟨(R Z967 u84 84),(R (R Z4839 u12 12) u76 76),(R Z967 u84 84),(R Z967 u84 84)⟩,⟨Z1959,(R Z5499 u117 117),Z1959,Z1959⟩,⟨(R u63 Z2843 63),(R (R Z6552 u28 28) u104 104),(R u63 Z2843 63),(R u63 Z2843 63)⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),Z4087,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R Z1206 u56 56),Z4955,(R Z1206 u56 56),(R Z1206 u56 56)⟩,⟨Z2177,(R Z5626 u109 109),Z2177,Z2177⟩,⟨(R (R u62 (R Z3194 u61 61) 62) u64 64),Z6810,(R (R u62 (R Z3194 u61 61) 62) u64 64),(R (R u62 (R Z3194 u61 61) 62) u64 64)⟩⟩,⟨⟨(R u1 Z404 1),Z4443,(R u1 Z404 1),(R u1 Z404 1)⟩,⟨(R u62 Z1509 62),(R Z5093 u84 84),(R u62 Z1509 62),(R u62 Z1509 62)⟩,⟨(R Z2321 u61 61),Z5769,(R Z2321 u61 61),(R Z2321 u61 61)⟩,⟨Z3446,Z6921,Z3446,Z3446⟩⟩,⟨⟨(R Z703 u94 94),(R (R Z4745 u12 12) u76 76),(R Z703 u94 94),(R Z703 u94 94)⟩,⟨Z1750,(R Z5269 u109 109),Z1750,Z1750⟩,⟨(R Z2556 u117 117),Z6104,(R Z2556 u117 117),(R Z2556 u117 117)⟩,⟨Z3689,(R Z7258 u99 99),Z3689,Z3689⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3939,(R (R Z7741 u28 28) u99 99),(R u65 Z28 65)⟩,⟨(R (R Z1073 u93 93) u117 117),(R (R Z4859 u12 12) u76 76),(R (R Z1073 u93 93) u117 117),(R (R Z1073 u93 93) u117 117)⟩,⟨(R u7 Z1992 7),(R (R Z5528 u93 93) u117 117),(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u57 Z2947 57),Z6620,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨Z294,(R Z4154 u84 84),Z294,Z294⟩,⟨(R u90 (R u82 Z1316 82) 90),Z4980,(R u90 (R u82 Z1316 82) 90),(R u90 (R u82 Z1316 82) 90)⟩,⟨Z2221,Z5663,Z2221,Z2221⟩,⟨(R u126 Z3302 126),(R (R Z6841 u28 28) u99 99),(R u126 Z3302 126),(R u126 Z3302 126)⟩⟩,⟨⟨(R u90 Z472 90),(R Z4523 u109 109),(R u90 Z472 90),(R u90 Z472 90)⟩,⟨(R Z1600 u93 93),(R Z5136 u84 84),(R Z1600 u93 93),(R Z1600 u93 93)⟩,⟨(R u126 Z2393 126),(R Z5821 u109 109),(R u126 Z2393 126),(R u126 Z2393 126)⟩,⟨Z3525,Z6976,Z3525,Z3525⟩⟩,⟨⟨(R u71 Z749 71),(R (R (R (R Z4764 u12 12) u76 76) u84 84) u117 117),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1789,(R Z5308 u117 117),Z1789,Z1789⟩,⟨Z2632,(R Z6208 u99 99),Z2632,Z2632⟩,⟨Z3737,Z7342,Z3737,Z3737⟩⟩⟩,⟨⟨⟨(R u82 (R u65 Z64 65) 82),(R (R Z4006 u12 12) u76 76),(R Z7769 u99 99),(R u82 (R u65 Z64 65) 82)⟩,⟨(R u82 Z1115 82),(R (R (R (R Z4879 u12 12) u76 76) u109 109) u117 117),(R u82 Z1115 82),(R u82 Z1115 82)⟩,⟨Z2052,(R Z5552 u93 93),Z2052,Z2052⟩,⟨(R u63 (R u57 Z3019 57) 63),Z6715,(R u63 (R u57 Z3019 57) 63),(R u63 (R u57 Z3019 57) 63)⟩⟩,⟨⟨(R u71 Z318 71),(R Z4224 u109 109),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨Z1370,(R Z5008 u117 117),Z1370,Z1370⟩,⟨Z2248,Z5691,Z2248,Z2248⟩,⟨Z3351,(R Z6863 u99 99),Z3351,Z3351⟩⟩,⟨⟨(R Z540 u76 76),Z4602,(R Z540 u76 76),(R Z540 u76 76)⟩,⟨(R u80 Z1649 80),Z5212,(R u80 Z1649 80),(R u80 Z1649 80)⟩,⟨(R (R Z2448 u109 109) u127 127),(R Z5934 u104 104),(R (R Z2448 u109 109) u127 127),(R (R Z2448 u109 109) u127 127)⟩,⟨Z3593,(R Z7097 u28 28),Z3593,Z3593⟩⟩,⟨⟨(R u1 Z823 1),(R (R Z4800 u12 12) u76 76),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1859,(R Z5435 u109 109),Z1859,Z1859⟩,⟨(R u120 (R u116 Z2704 116) 120),Z6284,(R u120 (R u116 Z2704 116) 120),(R u120 (R u116 Z2704 116) 120)⟩,⟨Z3784,(R Z7591 u28 28),Z3784,Z3784⟩⟩⟩,⟨⟨⟨Z141,(R (R (R Z4036 u12 12) u76 76) u117 117),(R (R Z7823 u99 99) u104 104),Z141⟩,⟨(R u71 Z1163 71),(R Z4911 u84 84),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R Z2131 u109 109),(R Z5590 u109 109),(R Z2131 u109 109),(R Z2131 u109 109)⟩,⟨Z3071,Z6742,Z3071,Z3071⟩⟩,⟨⟨(R u7 Z335 7),(R Z4380 u93 93),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R u90 Z1421 90),Z5036,(R u90 Z1421 90),(R u90 Z1421 90)⟩,⟨Z2285,Z5733,Z2285,Z2285⟩,⟨Z3388,Z6888,Z3388,Z3388⟩⟩,⟨⟨(R Z646 u93 93),Z4668,(R Z646 u93 93),(R Z646 u93 93)⟩,⟨Z1713,Z5242,Z1713,Z1713⟩,⟨Z2486,(R Z6012 u104 104),Z2486,Z2486⟩,⟨Z3633,(R Z7163 u104 104),Z3633,Z3633⟩⟩,⟨⟨(R u90 (R u82 Z899 82) 90),(R (R (R (R Z4818 u12 12) u76 76) u93 93) u109 109),(R u90 (R u82 Z899 82) 90),(R u90 (R u82 Z899 82) 90)⟩,⟨(R (R Z1921 u109 109) u117 117),(R Z5460 u117 117),(R (R Z1921 u109 109) u117 117),(R (R Z1921 u109 109) u117 117)⟩,⟨(R u62 Z2777 62),(R Z6468 u99 99),(R u62 Z2777 62),(R u62 Z2777 62)⟩,⟨Z3825,(R Z7646 u28 28),Z3825,Z3825⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3878,Z7708,(R u1 Z16 1)⟩,⟨(R (R (R Z992 u18 18) u28 28) u52 52),(R (R Z4843 u12 12) u76 76),(R (R (R Z992 u18 18) u28 28) u52 52),(R (R (R Z992 u18 18) u28 28) u52 52)⟩,⟨(R Z1971 u104 104),(R Z5512 u93 93),(R Z1971 u104 104),(R Z1971 u104 104)⟩,⟨(R (R Z2877 u117 117) u127 127),Z6572,(R (R Z2877 u117 117) u127 127),(R (R Z2877 u117 117) u127 127)⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),Z4096,(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨Z1222,Z4961,Z1222,Z1222⟩,⟨(R Z2186 u122 122),Z5632,(R Z2186 u122 122),(R Z2186 u122 122)⟩,⟨(R u126 Z3201 126),Z6815,(R u126 Z3201 126),(R u126 Z3201 126)⟩⟩,⟨⟨(R u65 Z421 65),Z4475,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R u62 Z1520 62),(R (R Z5104 u84 84) u93 93),(R u62 Z1520 62),(R u62 Z1520 62)⟩,⟨(R u62 Z2356 62),(R Z5779 u117 117),(R u62 Z2356 62),(R u62 Z2356 62)⟩,⟨Z3458,(R Z6925 u99 99),Z3458,Z3458⟩⟩,⟨⟨(R u7 Z720 7),(R (R (R Z4751 u12 12) u76 76) u84 84),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1755,(R Z5281 u117 117),Z1755,Z1755⟩,⟨(R (R Z2582 u18 18) u52 52),Z6136,(R (R Z2582 u18 18) u52 52),(R (R Z2582 u18 18) u52 52)⟩,⟨Z3707,(R (R Z7273 u99 99) u104 104),Z3707,Z3707⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R (R (R Z3978 u12 12) u76 76) u84 84),(R Z7745 u28 28),(R u65 Z32 65)⟩,⟨Z1078,(R (R Z4863 u12 12) u76 76),Z1078,Z1078⟩,⟨(R u7 Z1997 7),(R Z5535 u93 93),(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u121 Z2956 121),(R Z6640 u99 99),(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨Z298,(R (R Z4176 u84 84) u117 117),Z298,Z298⟩,⟨(R (R (R u90 Z1337 90) u94 94) u122 122),Z4985,(R (R (R u90 Z1337 90) u94 94) u122 122),(R (R (R u90 Z1337 90) u94 94) u122 122)⟩,⟨Z2234,(R Z5668 u117 117),Z2234,Z2234⟩,⟨(R u126 Z3306 126),(R Z6845 u28 28),(R u126 Z3306 126),(R u126 Z3306 126)⟩⟩,⟨⟨Z484,(R Z4539 u117 117),Z484,Z484⟩,⟨(R Z1604 u127 127),(R Z5142 u84 84),(R Z1604 u127 127),(R Z1604 u127 127)⟩,⟨Z2402,(R Z5830 u109 109),Z2402,Z2402⟩,⟨Z3534,(R Z6985 u99 99),Z3534,Z3534⟩⟩,⟨⟨(R u80 Z794 80),(R (R Z4771 u12 12) u76 76),(R u80 Z794 80),(R u80 Z794 80)⟩,⟨Z1819,(R Z5421 u93 93),Z1819,Z1819⟩,⟨(R u116 Z2640 116),Z6232,(R u116 Z2640 116),(R u116 Z2640 116)⟩,⟨Z3757,(R Z7358 u28 28),Z3757,Z3757⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R Z4014 u12 12) u76 76),(R Z7787 u104 104),(R u65 Z68 65)⟩,⟨(R u7 Z1132 7),(R (R (R Z4885 u12 12) u76 76) u117 117),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R Z2056 u56 56),(R (R (R Z5562 u93 93) u109 109) u117 117),(R Z2056 u56 56),(R Z2056 u56 56)⟩,⟨(R u63 (R u57 Z3029 57) 63),Z6723,(R u63 (R u57 Z3029 57) 63),(R u63 (R u57 Z3029 57) 63)⟩⟩,⟨⟨(R u71 Z322 71),Z4319,(R u71 Z322 71),(R u71 Z322 71)⟩,⟨Z1375,Z5015,Z1375,Z1375⟩,⟨Z2256,Z5711,Z2256,Z2256⟩,⟨Z3357,(R Z6868 u99 99),Z3357,Z3357⟩⟩,⟨⟨Z545,(R Z4623 u109 109),Z545,Z545⟩,⟨Z1659,(R Z5223 u93 93),Z1659,Z1659⟩,⟨(R Z2452 u127 127),Z5957,(R Z2452 u127 127),(R Z2452 u127 127)⟩,⟨Z3609,(R Z7108 u28 28),Z3609,Z3609⟩⟩,⟨⟨(R u1 Z830 1),(R (R Z4804 u12 12) u76 76),(R u1 Z830 1),(R u1 Z830 1)⟩,⟨Z1871,(R Z5439 u117 117),Z1871,Z1871⟩,⟨Z2722,(R Z6412 u28 28),Z2722,Z2722⟩,⟨Z3792,(R Z7596 u28 28),Z3792,Z3792⟩⟩⟩,⟨⟨⟨Z164,(R (R Z4044 u12 12) u76 76),(R Z7831 u99 99),Z164⟩,⟨(R u71 Z1171 71),(R Z4923 u93 93),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨Z2147,Z5596,Z2147,Z2147⟩,⟨(R (R (R Z3097 u28 28) u52 52) u64 64),Z6747,(R (R (R Z3097 u28 28) u52 52) u64 64),(R (R (R Z3097 u28 28) u52 52) u64 64)⟩⟩,⟨⟨(R u7 Z341 7),(R (R Z4392 u93 93) u109 109),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R (R Z1445 u76 76) u84 84),(R Z5047 u117 117),(R (R Z1445 u76 76) u84 84),(R (R Z1445 u76 76) u84 84)⟩,⟨(R Z2292 u76 76),(R Z5739 u117 117),(R Z2292 u76 76),(R Z2292 u76 76)⟩,⟨Z3415,Z6892,Z3415,Z3415⟩⟩,⟨⟨(R (R Z651 u93 93) u109 109),(R Z4716 u117 117),(R (R Z651 u93 93) u109 109),(R (R Z651 u93 93) u109 109)⟩,⟨Z1726,Z5248,Z1726,Z1726⟩,⟨(R u80 Z2499 80),Z6029,(R u80 Z2499 80),(R u80 Z2499 80)⟩,⟨Z3645,(R Z7178 u28 28),Z3645,Z3645⟩⟩,⟨⟨(R u90 (R u82 Z910 82) 90),(R (R (R (R Z4822 u12 12) u76 76) u93 93) u117 117),(R u90 (R u82 Z910 82) 90),(R u90 (R u82 Z910 82) 90)⟩,⟨Z1925,Z5471,Z1925,Z1925⟩,⟨(R u62 Z2790 62),Z6492,(R u62 Z2790 62),(R u62 Z2790 62)⟩,⟨Z3837,Z7654,Z3837,Z3837⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3882,(R Z7723 u104 104),(R u65 Z20 65)⟩,⟨Z1032,(R (R Z4849 u12 12) u76 76),Z1032,Z1032⟩,⟨Z1975,(R Z5516 u93 93),Z1975,Z1975⟩,⟨(R u120 (R u116 Z2917 116) 120),(R Z6581 u104 104),(R u120 (R u116 Z2917 116) 120),(R u120 (R u116 Z2917 116) 120)⟩⟩,⟨⟨Z268,(R Z4121 u84 84),Z268,Z268⟩,⟨Z1235,(R Z4968 u93 93),Z1235,Z1235⟩,⟨Z2194,Z5638,Z2194,Z2194⟩,⟨(R u63 Z3229 63),Z6828,(R u63 Z3229 63),(R u63 Z3229 63)⟩⟩,⟨⟨(R u65 Z428 65),Z4486,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u63 Z1560 63),(R (R (R Z5111 u84 84) u93 93) u117 117),(R u63 Z1560 63),(R u63 Z1560 63)⟩,⟨(R u62 Z2364 62),(R (R Z5792 u109 109) u117 117),(R u62 Z2364 62),(R u62 Z2364 62)⟩,⟨Z3505,Z6931,Z3505,Z3505⟩⟩,⟨⟨(R u80 (R u71 Z733 71) 80),(R (R (R Z4756 u12 12) u76 76) u84 84),(R u80 (R u71 Z733 71) 80),(R u80 (R u71 Z733 71) 80)⟩,⟨Z1760,(R Z5290 u109 109),Z1760,Z1760⟩,⟨(R u116 Z2589 116),Z6160,(R u116 Z2589 116),(R u116 Z2589 116)⟩,⟨Z3713,Z7320,Z3713,Z3713⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),(R (R Z3990 u12 12) u76 76),(R (R Z7754 u28 28) u104 104),(R u1 Z36 1)⟩,⟨(R Z1098 u18 18),(R (R Z4869 u12 12) u76 76),(R Z1098 u18 18),(R Z1098 u18 18)⟩,⟨(R (R Z2024 u99 99) u104 104),(R Z5540 u93 93),(R (R Z2024 u99 99) u104 104),(R (R Z2024 u99 99) u104 104)⟩,⟨(R u121 Z2960 121),Z6664,(R u121 Z2960 121),(R u121 Z2960 121)⟩⟩,⟨⟨(R u7 Z306 7),(R Z4199 u93 93),(R u7 Z306 7),(R u7 Z306 7)⟩,⟨Z1358,(R Z4994 u109 109),Z1358,Z1358⟩,⟨(R Z2239 u99 99),Z5674,(R Z2239 u99 99),(R Z2239 u99 99)⟩,⟨Z3322,(R Z6851 u104 104),Z3322,Z3322⟩⟩,⟨⟨Z493,(R Z4559 u109 109),Z493,Z493⟩,⟨(R (R (R Z1629 u16 16) u28 28) u64 64),(R Z5151 u84 84),(R (R (R Z1629 u16 16) u28 28) u64 64),(R (R (R Z1629 u16 16) u28 28) u64 64)⟩,⟨(R u63 Z2409 63),Z5878,(R u63 Z2409 63),(R u63 Z2409 63)⟩,⟨Z3550,(R (R Z6996 u28 28) u104 104),Z3550,Z3550⟩⟩,⟨⟨(R u80 Z804 80),(R (R Z4775 u12 12) u76 76),(R u80 Z804 80),(R u80 Z804 80)⟩,⟨Z1825,(R Z5425 u93 93),Z1825,Z1825⟩,⟨(R u116 Z2648 116),Z6252,(R u116 Z2648 116),(R u116 Z2648 116)⟩,⟨Z3762,(R Z7370 u99 99),Z3762,Z3762⟩⟩⟩,⟨⟨⟨Z88,(R (R Z4022 u12 12) u76 76),(R Z7799 u99 99),Z88⟩,⟨(R u7 Z1141 7),(R (R Z4892 u12 12) u76 76),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u57 Z2093 57),(R (R Z5568 u93 93) u117 117),(R u57 Z2093 57),(R u57 Z2093 57)⟩,⟨(R u57 Z3033 57),Z6727,(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨(R u71 Z327 71),(R Z4340 u109 109),(R u71 Z327 71),(R u71 Z327 71)⟩,⟨Z1384,Z5023,Z1384,Z1384⟩,⟨Z2270,(R Z5717 u109 109),Z2270,Z2270⟩,⟨Z3375,(R Z6874 u104 104),Z3375,Z3375⟩⟩,⟨⟨Z606,(R Z4632 u109 109),Z606,Z606⟩,⟨(R u1 Z1675 1),(R Z5229 u93 93),(R u1 Z1675 1),(R u1 Z1675 1)⟩,⟨Z2459,Z5980,Z2459,Z2459⟩,⟨Z3614,(R (R Z7132 u28 28) u104 104),Z3614,Z3614⟩⟩,⟨⟨(R u82 (R u65 Z847 65) 82),(R (R Z4808 u12 12) u76 76),(R u82 (R u65 Z847 65) 82),(R u82 (R u65 Z847 65) 82)⟩,⟨Z1885,(R Z5446 u109 109),Z1885,Z1885⟩,⟨Z2735,Z6428,Z2735,Z2735⟩,⟨Z3806,Z7608,Z3806,Z3806⟩⟩⟩,⟨⟨⟨(R Z190 u84 84),Z4064,(R Z7845 u104 104),(R Z190 u84 84)⟩,⟨Z1177,Z4927,Z1177,Z1177⟩,⟨Z2161,Z5603,Z2161,Z2161⟩,⟨(R u116 Z3114 116),(R Z6759 u104 104),(R u116 Z3114 116),(R u116 Z3114 116)⟩⟩,⟨⟨(R u71 Z363 71),(R (R Z4405 u93 93) u117 117),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨Z1461,(R Z5064 u84 84),Z1461,Z1461⟩,⟨Z2304,Z5754,Z2304,Z2304⟩,⟨Z3424,(R Z6896 u104 104),Z3424,Z3424⟩⟩,⟨⟨(R u80 Z679 80),(R (R (R Z4737 u12 12) u76 76) u93 93),(R u80 Z679 80),(R u80 Z679 80)⟩,⟨Z1735,Z5256,Z1735,Z1735⟩,⟨(R u57 Z2512 57),Z6056,(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3656,Z7224,Z3656,Z3656⟩⟩,⟨⟨Z938,(R (R Z4828 u12 12) u76 76),Z938,Z938⟩,⟨Z1937,(R Z5482 u109 109),Z1937,Z1937⟩,⟨(R u126 (R u120 Z2813 120) 126),Z6512,(R u126 (R u120 Z2813 120) 126),(R u126 (R u120 Z2813 120) 126)⟩,⟨Z3860,Z7682,Z3860,Z3860⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3866,(R (R Z7692 u28 28) u104 104),(R u1 Z5 1)⟩,⟨Z961,(R (R (R Z4834 u12 12) u76 76) u117 117),Z961,Z961⟩,⟨Z1955,Z5492,Z1955,Z1955⟩,⟨(R u63 Z2836 63),(R (R Z6544 u28 28) u99 99),(R u63 Z2836 63),(R u63 Z2836 63)⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),Z4083,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨Z1199,(R Z4933 u117 117),Z1199,Z1199⟩,⟨Z2171,(R Z5613 u117 117),Z2171,Z2171⟩,⟨(R u62 Z3191 62),(R Z6772 u99 99),(R u62 Z3191 62),(R u62 Z3191 62)⟩⟩,⟨⟨(R u1 Z389 1),Z4435,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R Z1472 u61 61),(R Z5089 u84 84),(R Z1472 u61 61),(R Z1472 u61 61)⟩,⟨(R Z2318 u61 61),(R (R Z5764 u109 109) u117 117),(R Z2318 u61 61),(R Z2318 u61 61)⟩,⟨Z3441,Z6905,Z3441,Z3441⟩⟩,⟨⟨(R u80 Z689 80),(R (R Z4742 u12 12) u76 76),(R u80 Z689 80),(R u80 Z689 80)⟩,⟨Z1744,Z5263,Z1744,Z1744⟩,⟨(R u121 Z2542 121),(R Z6084 u104 104),(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3671,(R Z7251 u28 28),Z3671,Z3671⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),(R (R Z3895 u12 12) u76 76),(R (R Z7736 u28 28) u104 104),(R u65 Z25 65)⟩,⟨Z1047,(R (R Z4854 u12 12) u76 76),Z1047,Z1047⟩,⟨(R u7 Z1986 7),(R Z5525 u93 93),(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R u57 Z2941 57),(R Z6604 u99 99),(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨Z291,(R (R Z4135 u84 84) u93 93),Z291,Z291⟩,⟨(R u121 (R u90 Z1271 90) 121),(R Z4974 u93 93),(R u121 (R u90 Z1271 90) 121),(R u121 (R u90 Z1271 90) 121)⟩,⟨Z2210,Z5656,Z2210,Z2210⟩,⟨(R (R u63 (R Z3234 u61 61) 63) u64 64),Z6835,(R (R u63 (R Z3234 u61 61) 63) u64 64),(R (R u63 (R Z3234 u61 61) 63) u64 64)⟩⟩,⟨⟨(R (R Z461 u12 12) u26 26),Z4506,(R (R Z461 u12 12) u26 26),(R (R Z461 u12 12) u26 26)⟩,⟨Z1574,(R (R Z5130 u84 84) u109 109),Z1574,Z1574⟩,⟨(R u126 Z2388 126),(R Z5817 u109 109),(R u126 Z2388 126),(R u126 Z2388 126)⟩,⟨Z3519,(R Z6972 u28 28),Z3519,Z3519⟩⟩,⟨⟨(R u71 Z745 71),(R (R (R Z4761 u12 12) u76 76) u84 84),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1773,(R Z5299 u117 117),Z1773,Z1773⟩,⟨(R u116 (R u82 Z2602 82) 116),Z6192,(R u116 (R u82 Z2602 82) 116),(R u116 (R u82 Z2602 82) 116)⟩,⟨Z3729,(R Z7338 u104 104),Z3729,Z3729⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R Z3998 u12 12) u76 76),(R Z7763 u28 28),(R u1 Z44 1)⟩,⟨Z1105,(R (R (R Z4876 u12 12) u76 76) u109 109),Z1105,Z1105⟩,⟨Z2045,(R Z5546 u93 93),Z2045,Z2045⟩,⟨(R u62 (R u57 Z2966 57) 62),Z6700,(R u62 (R u57 Z2966 57) 62),(R u62 (R u57 Z2966 57) 62)⟩⟩,⟨⟨(R u7 Z315 7),Z4212,(R u7 Z315 7),(R u7 Z315 7)⟩,⟨(R Z1364 u28 28),Z5003,(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨Z2244,(R Z5685 u109 109),Z2244,Z2244⟩,⟨Z3337,Z6859,Z3337,Z3337⟩⟩,⟨⟨Z519,Z4584,Z519,Z519⟩,⟨Z1639,(R Z5178 u84 84),Z1639,Z1639⟩,⟨Z2423,Z5922,Z2423,Z2423⟩,⟨Z3579,Z7026,Z3579,Z3579⟩⟩,⟨⟨(R u80 (R Z809 u76 76) 80),(R (R (R Z4780 u12 12) u76 76) u117 117),(R u80 (R Z809 u76 76) 80),(R u80 (R Z809 u76 76) 80)⟩,⟨Z1836,Z5432,Z1836,Z1836⟩,⟨(R u120 (R u116 Z2698 116) 120),Z6272,(R u120 (R u116 Z2698 116) 120),(R u120 (R u116 Z2698 116) 120)⟩,⟨Z3780,(R Z7588 u28 28),Z3780,Z3780⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R (R Z4030 u12 12) u76 76),Z7812,(R u71 (R u65 Z115 65) 71)⟩,⟨(R u7 Z1149 7),(R (R Z4907 u84 84) u93 93),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R u121 Z2119 121),(R Z5579 u93 93),(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R u121 Z3059 121),Z6739,(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨(R u71 Z332 71),(R Z4356 u117 117),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨Z1391,(R Z5031 u109 109),Z1391,Z1391⟩,⟨Z2279,(R (R Z5728 u109 109) u117 117),Z2279,Z2279⟩,⟨Z3384,Z6882,Z3384,Z3384⟩⟩,⟨⟨Z623,(R Z4659 u117 117),Z623,Z623⟩,⟨(R u65 Z1704 65),(R Z5239 u109 109),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R (R Z2480 u16 16) u64 64),Z6000,(R (R Z2480 u16 16) u64 64),(R (R Z2480 u16 16) u64 64)⟩,⟨Z3619,(R Z7154 u99 99),Z3619,Z3619⟩⟩,⟨⟨(R u65 Z856 65),(R (R (R Z4815 u12 12) u76 76) u93 93),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1897,Z5452,Z1897,Z1897⟩,⟨(R Z2744 u61 61),(R Z6456 u28 28),(R Z2744 u61 61),(R Z2744 u61 61)⟩,⟨Z3821,(R Z7623 u104 104),Z3821,Z3821⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3875,(R Z7700 u104 104),(R u1 Z13 1)⟩,⟨(R Z968 u84 84),(R (R Z4840 u12 12) u76 76),(R Z968 u84 84),(R Z968 u84 84)⟩,⟨Z1960,(R Z5509 u93 93),Z1960,Z1960⟩,⟨(R Z2848 u56 56),(R Z6556 u28 28),(R Z2848 u56 56),(R Z2848 u56 56)⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),(R Z4091 u109 109),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R Z1207 u56 56),Z4956,(R Z1207 u56 56),(R Z1207 u56 56)⟩,⟨Z2180,(R Z5627 u109 109),Z2180,Z2180⟩,⟨(R u126 Z3195 126),(R Z6811 u99 99),(R u126 Z3195 126),(R u126 Z3195 126)⟩⟩,⟨⟨(R u1 Z405 1),(R Z4455 u117 117),(R u1 Z405 1),(R u1 Z405 1)⟩,⟨(R u62 Z1510 62),(R (R Z5094 u84 84) u109 109),(R u62 Z1510 62),(R u62 Z1510 62)⟩,⟨Z2348,(R Z5770 u117 117),Z2348,Z2348⟩,⟨Z3447,(R Z6922 u28 28),Z3447,Z3447⟩⟩,⟨⟨Z705,(R (R Z4746 u12 12) u76 76),Z705,Z705⟩,⟨Z1751,Z5270,Z1751,Z1751⟩,⟨Z2560,Z6108,Z2560,Z2560⟩,⟨Z3690,Z7262,Z3690,Z3690⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3947,(R Z7742 u28 28),(R u65 Z29 65)⟩,⟨(R (R Z1074 u93 93) u117 117),(R (R (R Z4860 u12 12) u76 76) u109 109),(R (R Z1074 u93 93) u117 117),(R (R Z1074 u93 93) u117 117)⟩,⟨(R u7 Z1993 7),(R Z5530 u93 93),(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R (R u57 Z2948 57) u61 61),Z6628,(R (R u57 Z2948 57) u61 61),(R (R u57 Z2948 57) u61 61)⟩⟩,⟨⟨Z295,(R (R Z4160 u84 84) u109 109),Z295,Z295⟩,⟨(R u90 Z1317 90),Z4981,(R u90 Z1317 90),(R u90 Z1317 90)⟩,⟨Z2222,(R Z5664 u109 109),Z2222,Z2222⟩,⟨(R u126 Z3303 126),(R Z6842 u28 28),(R u126 Z3303 126),(R u126 Z3303 126)⟩⟩,⟨⟨Z473,(R Z4524 u109 109),Z473,Z473⟩,⟨(R (R Z1601 u93 93) u127 127),(R Z5138 u84 84),(R (R Z1601 u93 93) u127 127),(R (R Z1601 u93 93) u127 127)⟩,⟨(R u126 Z2394 126),(R Z5823 u109 109),(R u126 Z2394 126),(R u126 Z2394 126)⟩,⟨Z3527,Z6979,Z3527,Z3527⟩⟩,⟨⟨(R u71 Z751 71),(R (R (R Z4766 u12 12) u76 76) u84 84),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1790,(R Z5418 u93 93),Z1790,Z1790⟩,⟨Z2633,Z6212,Z2633,Z2633⟩,⟨Z3739,(R Z7343 u28 28),Z3739,Z3739⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R Z4008 u12 12) u76 76),(R Z7771 u104 104),(R u65 Z65 65)⟩,⟨(R u82 Z1121 82),(R (R (R Z4881 u12 12) u76 76) u109 109),(R u82 Z1121 82),(R u82 Z1121 82)⟩,⟨(R Z2053 u56 56),(R (R Z5559 u93 93) u109 109),(R Z2053 u56 56),(R Z2053 u56 56)⟩,⟨(R u57 Z3020 57),Z6719,(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R u71 Z319 71),Z4248,(R u71 Z319 71),(R u71 Z319 71)⟩,⟨Z1372,Z5012,Z1372,Z1372⟩,⟨Z2250,Z5696,Z2250,Z2250⟩,⟨Z3352,(R (R Z6864 u99 99) u104 104),Z3352,Z3352⟩⟩,⟨⟨(R Z541 u76 76),(R Z4607 u117 117),(R Z541 u76 76),(R Z541 u76 76)⟩,⟨Z1650,Z5216,Z1650,Z1650⟩,⟨(R Z2449 u109 109),Z5942,(R Z2449 u109 109),(R Z2449 u109 109)⟩,⟨Z3595,(R Z7100 u99 99),Z3595,Z3595⟩⟩,⟨⟨(R u1 Z825 1),(R (R Z4801 u12 12) u76 76),(R u1 Z825 1),(R u1 Z825 1)⟩,⟨(R u116 Z1860 116),Z5436,(R u116 Z1860 116),(R u116 Z1860 116)⟩,⟨(R u116 Z2706 116),Z6292,(R u116 Z2706 116),(R u116 Z2706 116)⟩,⟨Z3786,(R (R Z7592 u28 28) u104 104),Z3786,Z3786⟩⟩⟩,⟨⟨⟨Z160,(R (R Z4041 u12 12) u76 76),(R (R Z7824 u99 99) u104 104),Z160⟩,⟨(R u71 Z1165 71),(R (R Z4913 u84 84) u109 109),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨Z2136,Z5591,Z2136,Z2136⟩,⟨(R (R Z3092 u52 52) u64 64),(R Z6743 u104 104),(R (R Z3092 u52 52) u64 64),(R (R Z3092 u52 52) u64 64)⟩⟩,⟨⟨(R u7 Z337 7),(R Z4387 u93 93),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R u90 Z1424 90),Z5037,(R u90 Z1424 90),(R u90 Z1424 90)⟩,⟨Z2289,(R Z5734 u117 117),Z2289,Z2289⟩,⟨Z3390,Z6889,Z3390,Z3390⟩⟩,⟨⟨(R Z647 u109 109),(R Z4679 u117 117),(R Z647 u109 109),(R Z647 u109 109)⟩,⟨Z1718,(R Z5243 u117 117),Z1718,Z1718⟩,⟨(R u80 Z2487 80),Z6016,(R u80 Z2487 80),(R u80 Z2487 80)⟩,⟨Z3641,(R Z7164 u104 104),Z3641,Z3641⟩⟩,⟨⟨(R u90 (R u82 Z907 82) 90),(R (R (R Z4819 u12 12) u76 76) u93 93),(R u90 (R u82 Z907 82) 90),(R u90 (R u82 Z907 82) 90)⟩,⟨(R (R Z1922 u109 109) u117 117),Z5462,(R (R Z1922 u109 109) u117 117),(R (R Z1922 u109 109) u117 117)⟩,⟨(R u62 Z2780 62),Z6472,(R u62 Z2780 62),(R u62 Z2780 62)⟩,⟨Z3830,(R (R Z7647 u28 28) u104 104),Z3830,Z3830⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3879,(R (R Z7713 u99 99) u104 104),(R u1 Z17 1)⟩,⟨Z1023,(R (R Z4844 u12 12) u76 76),Z1023,Z1023⟩,⟨(R Z1972 u104 104),(R (R Z5513 u93 93) u109 109),(R Z1972 u104 104),(R Z1972 u104 104)⟩,⟨(R u120 (R u116 Z2905 116) 120),(R Z6576 u99 99),(R u120 (R u116 Z2905 116) 120),(R u120 (R u116 Z2905 116) 120)⟩⟩,⟨⟨Z247,Z4099,Z247,Z247⟩,⟨(R u120 Z1223 120),(R Z4962 u117 117),(R u120 Z1223 120),(R u120 Z1223 120)⟩,⟨(R Z2187 u122 122),Z5633,(R Z2187 u122 122),(R Z2187 u122 122)⟩,⟨(R u126 Z3202 126),(R Z6819 u28 28),(R u126 Z3202 126),(R u126 Z3202 126)⟩⟩,⟨⟨(R u65 Z422 65),Z4476,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1553,(R (R Z5105 u84 84) u93 93),Z1553,Z1553⟩,⟨(R u62 Z2358 62),(R Z5789 u109 109),(R u62 Z2358 62),(R u62 Z2358 62)⟩,⟨Z3498,Z6926,Z3498,Z3498⟩⟩,⟨⟨(R u7 Z722 7),(R (R (R Z4753 u12 12) u76 76) u84 84),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1756,(R Z5285 u109 109),Z1756,Z1756⟩,⟨(R (R Z2583 u18 18) u52 52),(R Z6144 u99 99),(R (R Z2583 u18 18) u52 52),(R (R Z2583 u18 18) u52 52)⟩,⟨Z3708,(R Z7274 u99 99),Z3708,Z3708⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),(R (R (R Z3979 u12 12) u76 76) u84 84),(R (R (R Z7749 u28 28) u99 99) u104 104),(R u65 Z33 65)⟩,⟨Z1079,(R (R (R Z4864 u12 12) u76 76) u117 117),Z1079,Z1079⟩,⟨(R u71 Z2018 71),(R Z5536 u93 93),(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R u121 Z2957 121),(R Z6644 u99 99),(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R u7 Z302 7),(R Z4184 u84 84),(R u7 Z302 7),(R u7 Z302 7)⟩,⟨Z1341,Z4986,Z1341,Z1341⟩,⟨(R Z2236 u99 99),Z5670,(R Z2236 u99 99),(R Z2236 u99 99)⟩,⟨Z3317,(R Z6847 u28 28),Z3317,Z3317⟩⟩,⟨⟨(R u90 Z485 90),(R Z4540 u117 117),(R u90 Z485 90),(R u90 Z485 90)⟩,⟨(R (R Z1605 u93 93) u127 127),(R (R Z5144 u84 84) u117 117),(R (R Z1605 u93 93) u127 127),(R (R Z1605 u93 93) u127 127)⟩,⟨(R u63 Z2404 63),(R (R Z5833 u109 109) u117 117),(R u63 Z2404 63),(R u63 Z2404 63)⟩,⟨Z3545,(R Z6987 u104 104),Z3545,Z3545⟩⟩,⟨⟨(R u80 Z798 80),(R (R Z4772 u12 12) u76 76),(R u80 Z798 80),(R u80 Z798 80)⟩,⟨Z1820,(R Z5422 u93 93),Z1820,Z1820⟩,⟨(R u116 Z2643 116),Z6244,(R u116 Z2643 116),(R u116 Z2643 116)⟩,⟨Z3758,(R Z7359 u28 28),Z3758,Z3758⟩⟩⟩,⟨⟨⟨(R u82 (R u65 Z69 65) 82),(R (R Z4016 u12 12) u76 76),Z7791,(R u82 (R u65 Z69 65) 82)⟩,⟨(R u7 Z1135 7),(R (R Z4887 u12 12) u76 76),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z2083,(R (R Z5564 u93 93) u109 109),Z2083,Z2083⟩,⟨(R u63 (R u57 Z3030 57) 63),(R Z6724 u99 99),(R u63 (R u57 Z3030 57) 63),(R u63 (R u57 Z3030 57) 63)⟩⟩,⟨⟨(R u71 Z324 71),Z4322,(R u71 Z324 71),(R u71 Z324 71)⟩,⟨Z1376,Z5016,Z1376,Z1376⟩,⟨Z2259,Z5712,Z2259,Z2259⟩,⟨Z3359,(R Z6869 u104 104),Z3359,Z3359⟩⟩,⟨⟨Z599,(R Z4624 u109 109),Z599,Z599⟩,⟨(R u1 Z1663 1),(R Z5224 u93 93),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R (R Z2453 u109 109) u127 127),Z5960,(R (R Z2453 u109 109) u127 127),(R (R Z2453 u109 109) u127 127)⟩,⟨Z3610,(R Z7121 u99 99),Z3610,Z3610⟩⟩,⟨⟨(R u82 (R u65 Z840 65) 82),(R (R (R Z4805 u12 12) u76 76) u109 109),(R u82 (R u65 Z840 65) 82),(R u82 (R u65 Z840 65) 82)⟩,⟨Z1874,Z5441,Z1874,Z1874⟩,⟨Z2723,Z6416,Z2723,Z2723⟩,⟨Z3801,(R Z7600 u104 104),Z3801,Z3801⟩⟩⟩,⟨⟨⟨(R Z166 u12 12),(R Z4051 u84 84),(R Z7834 u104 104),(R Z166 u12 12)⟩,⟨(R u71 Z1172 71),Z4924,(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨Z2151,Z5599,Z2151,Z2151⟩,⟨(R u116 Z3105 116),(R Z6754 u28 28),(R u116 Z3105 116),(R u116 Z3105 116)⟩⟩,⟨⟨(R u7 Z344 7),(R Z4399 u93 93),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨Z1450,(R (R Z5059 u84 84) u93 93),Z1450,Z1450⟩,⟨(R Z2293 u76 76),(R Z5743 u117 117),(R Z2293 u76 76),(R Z2293 u76 76)⟩,⟨Z3417,Z6893,Z3417,Z3417⟩⟩,⟨⟨Z652,(R (R (R Z4733 u12 12) u76 76) u84 84),Z652,Z652⟩,⟨Z1729,(R Z5250 u109 109),Z1729,Z1729⟩,⟨(R Z2501 u104 104),Z6032,(R Z2501 u104 104),(R Z2501 u104 104)⟩,⟨Z3647,Z7179,Z3647,Z3647⟩⟩,⟨⟨(R (R u82 Z913 82) u84 84),(R (R (R Z4824 u12 12) u76 76) u93 93),(R (R u82 Z913 82) u84 84),(R (R u82 Z913 82) u84 84)⟩,⟨Z1926,Z5475,Z1926,Z1926⟩,⟨(R u62 Z2792 62),(R Z6496 u28 28),(R u62 Z2792 62),(R u62 Z2792 62)⟩,⟨Z3854,Z7657,Z3854,Z3854⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3883,Z7727,(R u65 Z21 65)⟩,⟨Z1038,(R (R Z4850 u12 12) u76 76),Z1038,Z1038⟩,⟨(R Z1976 u104 104),(R (R Z5517 u93 93) u117 117),(R Z1976 u104 104),(R Z1976 u104 104)⟩,⟨(R u120 (R u116 Z2922 116) 120),(R Z6584 u104 104),(R u120 (R u116 Z2922 116) 120),(R u120 (R u116 Z2922 116) 120)⟩⟩,⟨⟨Z269,(R Z4122 u84 84),Z269,Z269⟩,⟨(R u57 Z1248 57),(R Z4969 u93 93),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2196,(R Z5639 u117 117),Z2196,Z2196⟩,⟨(R u63 Z3230 63),(R Z6829 u28 28),(R u63 Z3230 63),(R u63 Z3230 63)⟩⟩,⟨⟨(R u65 Z430 65),Z4488,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u63 Z1563 63),(R Z5115 u84 84),(R u63 Z1563 63),(R u63 Z1563 63)⟩,⟨(R u62 Z2365 62),(R Z5794 u109 109),(R u62 Z2365 62),(R u62 Z2365 62)⟩,⟨Z3506,Z6959,Z3506,Z3506⟩⟩,⟨⟨(R u80 (R u71 Z736 71) 80),(R (R (R Z4757 u12 12) u76 76) u84 84),(R u80 (R u71 Z736 71) 80),(R u80 (R u71 Z736 71) 80)⟩,⟨Z1761,Z5292,Z1761,Z1761⟩,⟨(R u116 (R u82 Z2590 82) 116),Z6168,(R u116 (R u82 Z2590 82) 116),(R u116 (R u82 Z2590 82) 116)⟩,⟨Z3716,(R Z7322 u28 28),Z3716,Z3716⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R (R Z3992 u12 12) u76 76),(R Z7756 u28 28),(R u1 Z37 1)⟩,⟨Z1100,(R (R Z4870 u12 12) u76 76),Z1100,Z1100⟩,⟨Z2032,(R Z5542 u93 93),Z2032,Z2032⟩,⟨(R u121 Z2961 121),Z6672,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R u7 Z308 7),(R Z4200 u93 93),(R u7 Z308 7),(R u7 Z308 7)⟩,⟨Z1359,Z4995,Z1359,Z1359⟩,⟨(R Z2240 u99 99),Z5678,(R Z2240 u99 99),(R Z2240 u99 99)⟩,⟨Z3323,Z6852,Z3323,Z3323⟩⟩,⟨⟨(R Z514 u12 12),(R Z4560 u109 109),(R Z514 u12 12),(R Z514 u12 12)⟩,⟨(R (R (R Z1631 u16 16) u28 28) u64 64),(R (R Z5165 u84 84) u109 109),(R (R (R Z1631 u16 16) u28 28) u64 64),(R (R (R Z1631 u16 16) u28 28) u64 64)⟩,⟨(R u63 Z2411 63),Z5890,(R u63 Z2411 63),(R u63 Z2411 63)⟩,⟨Z3551,(R Z6998 u28 28),Z3551,Z3551⟩⟩,⟨⟨(R u80 (R Z805 u76 76) 80),(R (R (R Z4776 u12 12) u76 76) u109 109),(R u80 (R Z805 u76 76) 80),(R u80 (R Z805 u76 76) 80)⟩,⟨Z1827,(R Z5426 u93 93),Z1827,Z1827⟩,⟨(R Z2665 u99 99),(R Z6256 u28 28),(R Z2665 u99 99),(R Z2665 u99 99)⟩,⟨Z3763,(R (R Z7378 u99 99) u104 104),Z3763,Z3763⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R (R Z4023 u12 12) u76 76),(R Z7800 u99 99),(R u7 (R u1 Z89 1) 7)⟩,⟨(R u7 Z1143 7),(R (R (R Z4894 u12 12) u76 76) u117 117),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R u57 Z2095 57),(R Z5570 u93 93),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u121 Z3046 121),Z6731,(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨(R u71 Z328 71),Z4342,(R u71 Z328 71),(R u71 Z328 71)⟩,⟨Z1386,Z5024,Z1386,Z1386⟩,⟨Z2271,(R Z5721 u117 117),Z2271,Z2271⟩,⟨Z3376,(R Z6875 u104 104),Z3376,Z3376⟩⟩,⟨⟨Z609,(R (R Z4635 u109 109) u117 117),Z609,Z609⟩,⟨(R u65 Z1692 65),(R Z5230 u93 93),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R Z2475 u64 64),Z5984,(R Z2475 u64 64),(R Z2475 u64 64)⟩,⟨Z3615,(R Z7145 u99 99),Z3615,Z3615⟩⟩,⟨⟨(R u65 Z849 65),(R (R (R Z4809 u12 12) u76 76) u117 117),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1888,Z5447,Z1888,Z1888⟩,⟨Z2738,(R Z6432 u104 104),Z2738,Z2738⟩,⟨Z3808,(R (R Z7613 u99 99) u104 104),Z3808,Z3808⟩⟩⟩,⟨⟨⟨(R (R Z191 u76 76) u84 84),(R Z4067 u93 93),Z7850,(R (R Z191 u76 76) u84 84)⟩,⟨Z1182,(R Z4929 u109 109),Z1182,Z1182⟩,⟨Z2162,(R Z5604 u117 117),Z2162,Z2162⟩,⟨Z3116,Z6760,Z3116,Z3116⟩⟩,⟨⟨(R u80 (R u71 Z365 71) 80),(R (R Z4407 u93 93) u117 117),(R u80 (R u71 Z365 71) 80),(R u80 (R u71 Z365 71) 80)⟩,⟨Z1464,(R (R Z5065 u84 84) u109 109),Z1464,Z1464⟩,⟨Z2308,Z5759,Z2308,Z2308⟩,⟨Z3425,Z6897,Z3425,Z3425⟩⟩,⟨⟨(R u80 Z680 80),(R (R Z4738 u12 12) u76 76),(R u80 Z680 80),(R u80 Z680 80)⟩,⟨Z1738,Z5258,Z1738,Z1738⟩,⟨(R u57 Z2515 57),Z6060,(R u57 Z2515 57),(R u57 Z2515 57)⟩,⟨Z3661,(R Z7228 u28 28),Z3661,Z3661⟩⟩,⟨⟨Z940,(R (R (R Z4830 u12 12) u76 76) u109 109),Z940,Z940⟩,⟨Z1942,(R Z5483 u109 109),Z1942,Z1942⟩,⟨(R u126 Z2815 126),(R Z6516 u104 104),(R u126 Z2815 126),(R u126 Z2815 126)⟩,⟨Z3861,(R Z7688 u28 28),Z3861,Z3861⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3868,(R Z7693 u28 28),(R u1 Z6 1)⟩,⟨(R Z964 u84 84),(R (R Z4836 u12 12) u76 76),(R Z964 u84 84),(R Z964 u84 84)⟩,⟨Z1956,Z5494,Z1956,Z1956⟩,⟨(R u63 Z2839 63),(R Z6548 u28 28),(R u63 Z2839 63),(R u63 Z2839 63)⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),Z4084,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨Z1203,(R Z4952 u93 93),Z1203,Z1203⟩,⟨Z2173,Z5615,Z2173,Z2173⟩,⟨(R u62 Z3192 62),Z6776,(R u62 Z3192 62),(R u62 Z3192 62)⟩⟩,⟨⟨(R u1 Z392 1),(R Z4439 u109 109),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R Z1473 u61 61),(R Z5091 u84 84),(R Z1473 u61 61),(R Z1473 u61 61)⟩,⟨(R Z2319 u61 61),(R Z5766 u109 109),(R Z2319 u61 61),(R Z2319 u61 61)⟩,⟨Z3443,Z6919,Z3443,Z3443⟩⟩,⟨⟨(R u80 Z691 80),(R (R (R Z4743 u12 12) u76 76) u109 109),(R u80 Z691 80),(R u80 Z691 80)⟩,⟨Z1746,(R Z5264 u117 117),Z1746,Z1746⟩,⟨(R u121 Z2547 121),Z6092,(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3675,(R (R Z7252 u28 28) u104 104),Z3675,Z3675⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),(R Z3903 u84 84),(R Z7737 u28 28),(R u65 Z26 65)⟩,⟨Z1049,(R (R (R Z4855 u12 12) u76 76) u117 117),Z1049,Z1049⟩,⟨(R u7 Z1987 7),(R Z5526 u93 93),(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R u57 Z2945 57),(R Z6612 u104 104),(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨Z292,(R (R Z4136 u84 84) u93 93),Z292,Z292⟩,⟨(R u121 Z1276 121),(R (R Z4975 u93 93) u117 117),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2216,Z5658,Z2216,Z2216⟩,⟨(R (R u63 (R Z3235 u61 61) 63) u64 64),(R Z6839 u28 28),(R (R u63 (R Z3235 u61 61) 63) u64 64),(R (R u63 (R Z3235 u61 61) 63) u64 64)⟩⟩,⟨⟨(R Z462 u12 12),Z4508,(R Z462 u12 12),(R Z462 u12 12)⟩,⟨Z1584,(R Z5131 u84 84),Z1584,Z1584⟩,⟨(R u126 Z2390 126),(R Z5818 u109 109),(R u126 Z2390 126),(R u126 Z2390 126)⟩,⟨Z3521,Z6973,Z3521,Z3521⟩⟩,⟨⟨(R u71 Z746 71),(R (R (R Z4762 u12 12) u76 76) u84 84),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1787,(R Z5303 u117 117),Z1787,Z1787⟩,⟨Z2613,(R Z6196 u28 28),Z2613,Z2613⟩,⟨Z3733,Z7339,Z3733,Z3733⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R Z3999 u12 12) u76 76),(R Z7765 u28 28),(R u65 Z62 65)⟩,⟨(R u82 Z1108 82),(R (R (R Z4877 u12 12) u76 76) u109 109),(R u82 Z1108 82),(R u82 Z1108 82)⟩,⟨Z2048,(R Z5549 u93 93),Z2048,Z2048⟩,⟨(R u62 (R u57 Z2970 57) 62),Z6708,(R u62 (R u57 Z2970 57) 62),(R u62 (R u57 Z2970 57) 62)⟩⟩,⟨⟨(R u7 Z316 7),Z4216,(R u7 Z316 7),(R u7 Z316 7)⟩,⟨(R Z1366 u28 28),Z5006,(R Z1366 u28 28),(R Z1366 u28 28)⟩,⟨Z2245,Z5687,Z2245,Z2245⟩,⟨Z3339,Z6860,Z3339,Z3339⟩⟩,⟨⟨Z535,(R Z4590 u109 109),Z535,Z535⟩,⟨(R u80 Z1640 80),(R Z5208 u93 93),(R u80 Z1640 80),(R u80 Z1640 80)⟩,⟨Z2432,(R Z5926 u99 99),Z2432,Z2432⟩,⟨Z3589,(R Z7046 u99 99),Z3589,Z3589⟩⟩,⟨⟨(R u80 (R Z810 u76 76) 80),(R (R Z4782 u12 12) u76 76),(R u80 (R Z810 u76 76) 80),(R u80 (R Z810 u76 76) 80)⟩,⟨(R Z1844 u52 52),Z5433,(R Z1844 u52 52),(R Z1844 u52 52)⟩,⟨(R u116 Z2700 116),(R Z6276 u104 104),(R u116 Z2700 116),(R u116 Z2700 116)⟩,⟨Z3782,(R Z7589 u28 28),Z3782,Z3782⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R (R Z4031 u12 12) u76 76),(R (R Z7818 u99 99) u104 104),(R u71 (R u65 Z125 65) 71)⟩,⟨(R u71 Z1158 71),(R Z4908 u84 84),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R u121 Z2123 121),(R (R Z5582 u93 93) u117 117),(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u121 Z3060 121),Z6740,(R u121 Z3060 121),(R u121 Z3060 121)⟩⟩,⟨⟨(R u71 Z333 71),(R Z4371 u93 93),(R u71 Z333 71),(R u71 Z333 71)⟩,⟨Z1392,(R (R Z5032 u109 109) u117 117),Z1392,Z1392⟩,⟨Z2280,(R Z5730 u109 109),Z2280,Z2280⟩,⟨Z3385,Z6884,Z3385,Z3385⟩⟩,⟨⟨Z625,(R Z4660 u117 117),Z625,Z625⟩,⟨(R Z1706 u99 99),Z5240,(R Z1706 u99 99),(R Z1706 u99 99)⟩,⟨Z2481,(R Z6004 u99 99),Z2481,Z2481⟩,⟨Z3620,(R Z7157 u99 99),Z3620,Z3620⟩⟩,⟨⟨(R u90 (R u82 Z895 82) 90),(R (R (R Z4816 u12 12) u76 76) u93 93),(R u90 (R u82 Z895 82) 90),(R u90 (R u82 Z895 82) 90)⟩,⟨Z1898,Z5454,Z1898,Z1898⟩,⟨(R Z2745 u61 61),Z6460,(R Z2745 u61 61),(R Z2745 u61 61)⟩,⟨Z3823,Z7627,Z3823,Z3823⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3876,(R Z7705 u99 99),(R u1 Z14 1)⟩,⟨Z969,(R (R (R Z4841 u12 12) u76 76) u109 109),Z969,Z969⟩,⟨Z1968,(R Z5510 u93 93),Z1968,Z1968⟩,⟨(R u120 Z2857 120),(R Z6560 u28 28),(R u120 Z2857 120),(R u120 Z2857 120)⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),(R Z4092 u109 109),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨Z1210,(R Z4958 u109 109),Z1210,Z1210⟩,⟨(R Z2183 u122 122),(R (R Z5628 u109 109) u117 117),(R Z2183 u122 122),(R Z2183 u122 122)⟩,⟨(R u126 Z3197 126),(R Z6813 u104 104),(R u126 Z3197 126),(R u126 Z3197 126)⟩⟩,⟨⟨(R u65 Z415 65),Z4470,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u62 Z1515 62),(R (R Z5102 u84 84) u93 93),(R u62 Z1515 62),(R u62 Z1515 62)⟩,⟨(R u62 Z2351 62),Z5772,(R u62 Z2351 62),(R u62 Z2351 62)⟩,⟨Z3451,Z6923,Z3451,Z3451⟩⟩,⟨⟨(R u7 Z716 7),(R (R (R Z4747 u12 12) u76 76) u117 117),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1752,(R Z5273 u117 117),Z1752,Z1752⟩,⟨Z2566,Z6124,Z2566,Z2566⟩,⟨Z3691,(R Z7265 u99 99),Z3691,Z3691⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),(R (R Z3974 u12 12) u76 76),(R (R Z7743 u28 28) u104 104),(R u65 Z30 65)⟩,⟨(R (R Z1075 u93 93) u117 117),(R (R Z4861 u12 12) u76 76),(R (R Z1075 u93 93) u117 117),(R (R Z1075 u93 93) u117 117)⟩,⟨(R u7 Z1995 7),(R Z5532 u93 93),(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u121 Z2954 121),(R Z6632 u99 99),(R u121 Z2954 121),(R u121 Z2954 121)⟩⟩,⟨⟨Z296,(R Z4162 u84 84),Z296,Z296⟩,⟨(R u90 (R u82 Z1322 82) 90),(R Z4983 u109 109),(R u90 (R u82 Z1322 82) 90),(R u90 (R u82 Z1322 82) 90)⟩,⟨Z2225,Z5665,Z2225,Z2225⟩,⟨(R u126 (R u120 Z3304 120) 126),(R (R Z6843 u28 28) u104 104),(R u126 (R u120 Z3304 120) 126),(R u126 (R u120 Z3304 120) 126)⟩⟩,⟨⟨(R u90 Z476 90),Z4528,(R u90 Z476 90),(R u90 Z476 90)⟩,⟨(R (R Z1602 u93 93) u127 127),(R (R Z5140 u84 84) u109 109),(R (R Z1602 u93 93) u127 127),(R (R Z1602 u93 93) u127 127)⟩,⟨(R Z2396 u109 109),(R (R Z5824 u109 109) u117 117),(R Z2396 u109 109),(R Z2396 u109 109)⟩,⟨Z3528,Z6981,Z3528,Z3528⟩⟩,⟨⟨(R u80 Z787 80),(R (R Z4769 u12 12) u76 76),(R u80 Z787 80),(R u80 Z787 80)⟩,⟨Z1791,(R Z5419 u93 93),Z1791,Z1791⟩,⟨(R Z2634 u52 52),(R Z6216 u104 104),(R Z2634 u52 52),(R Z2634 u52 52)⟩,⟨Z3741,(R Z7356 u28 28),Z3741,Z3741⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R Z4010 u12 12) u76 76),Z7772,(R u65 Z66 65)⟩,⟨(R Z1126 u94 94),(R (R Z4883 u12 12) u76 76),(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨(R Z2054 u56 56),(R (R Z5560 u93 93) u109 109),(R Z2054 u56 56),(R Z2054 u56 56)⟩,⟨(R u57 Z3021 57),Z6720,(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨(R u71 Z320 71),(R Z4315 u93 93),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨Z1373,(R Z5013 u109 109),Z1373,Z1373⟩,⟨Z2253,(R Z5709 u109 109),Z2253,Z2253⟩,⟨Z3353,(R Z6865 u99 99),Z3353,Z3353⟩⟩,⟨⟨(R Z543 u76 76),(R Z4608 u117 117),(R Z543 u76 76),(R Z543 u76 76)⟩,⟨(R u80 Z1651 80),(R Z5218 u117 117),(R u80 Z1651 80),(R u80 Z1651 80)⟩,⟨(R (R Z2450 u109 109) u127 127),Z5950,(R (R Z2450 u109 109) u127 127),(R (R Z2450 u109 109) u127 127)⟩,⟨Z3596,(R Z7102 u104 104),Z3596,Z3596⟩⟩,⟨⟨(R u1 Z827 1),(R (R Z4802 u12 12) u76 76),(R u1 Z827 1),(R u1 Z827 1)⟩,⟨(R u116 Z1864 116),Z5437,(R u116 Z1864 116),(R u116 Z1864 116)⟩,⟨(R u120 (R u116 Z2709 116) 120),Z6404,(R u120 (R u116 Z2709 116) 120),(R u120 (R u116 Z2709 116) 120)⟩,⟨Z3787,(R Z7593 u28 28),Z3787,Z3787⟩⟩⟩,⟨⟨⟨(R Z162 u12 12),(R (R Z4042 u12 12) u76 76),(R (R Z7826 u99 99) u104 104),(R Z162 u12 12)⟩,⟨(R u71 Z1167 71),(R Z4914 u84 84),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨Z2138,Z5593,Z2138,Z2138⟩,⟨(R (R (R Z3093 u28 28) u52 52) u64 64),Z6744,(R (R (R Z3093 u28 28) u52 52) u64 64),(R (R (R Z3093 u28 28) u52 52) u64 64)⟩⟩,⟨⟨(R u7 Z338 7),(R (R Z4390 u93 93) u109 109),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨Z1427,(R Z5038 u117 117),Z1427,Z1427⟩,⟨(R Z2290 u76 76),Z5736,(R Z2290 u76 76),(R Z2290 u76 76)⟩,⟨Z3412,Z6890,Z3412,Z3412⟩⟩,⟨⟨(R (R Z649 u93 93) u109 109),(R Z4680 u117 117),(R (R Z649 u93 93) u109 109),(R (R Z649 u93 93) u109 109)⟩,⟨Z1723,Z5245,Z1723,Z1723⟩,⟨(R u80 Z2490 80),Z6020,(R u80 Z2490 80),(R u80 Z2490 80)⟩,⟨Z3642,(R Z7166 u104 104),Z3642,Z3642⟩⟩,⟨⟨(R u90 (R u82 Z908 82) 90),(R (R (R Z4820 u12 12) u76 76) u93 93),(R u90 (R u82 Z908 82) 90),(R u90 (R u82 Z908 82) 90)⟩,⟨(R (R Z1923 u109 109) u117 117),Z5467,(R (R Z1923 u109 109) u117 117),(R (R Z1923 u109 109) u117 117)⟩,⟨(R u62 Z2781 62),(R Z6476 u104 104),(R u62 Z2781 62),(R u62 Z2781 62)⟩,⟨Z3833,(R Z7648 u28 28),Z3833,Z3833⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3880,(R Z7714 u99 99),(R u1 Z18 1)⟩,⟨Z1027,(R (R (R Z4845 u12 12) u76 76) u117 117),Z1027,Z1027⟩,⟨(R Z1973 u104 104),(R Z5514 u93 93),(R Z1973 u104 104),(R Z1973 u104 104)⟩,⟨(R u120 (R u116 Z2909 116) 120),Z6577,(R u120 (R u116 Z2909 116) 120),(R u120 (R u116 Z2909 116) 120)⟩⟩,⟨⟨Z261,(R Z4108 u117 117),Z261,Z261⟩,⟨(R u120 Z1228 120),(R Z4966 u93 93),(R u120 Z1228 120),(R u120 Z1228 120)⟩,⟨(R Z2188 u122 122),(R Z5634 u117 117),(R Z2188 u122 122),(R Z2188 u122 122)⟩,⟨(R u126 Z3207 126),Z6821,(R u126 Z3207 126),(R u126 Z3207 126)⟩⟩,⟨⟨(R u65 Z424 65),Z4478,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1554,(R (R (R Z5107 u84 84) u93 93) u109 109),Z1554,Z1554⟩,⟨(R u62 Z2360 62),(R Z5790 u109 109),(R u62 Z2360 62),(R u62 Z2360 62)⟩,⟨Z3501,Z6928,Z3501,Z3501⟩⟩,⟨⟨(R u7 Z723 7),(R (R (R (R Z4754 u12 12) u76 76) u84 84) u93 93),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1758,(R Z5286 u109 109),Z1758,Z1758⟩,⟨(R (R Z2584 u18 18) u52 52),Z6148,(R (R Z2584 u18 18) u52 52),(R (R Z2584 u18 18) u52 52)⟩,⟨Z3710,(R Z7283 u104 104),Z3710,Z3710⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),(R (R Z3983 u12 12) u76 76),(R (R Z7750 u28 28) u99 99),(R u65 Z34 65)⟩,⟨Z1080,(R (R Z4866 u12 12) u76 76),Z1080,Z1080⟩,⟨(R u71 Z2019 71),(R Z5537 u93 93),(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u121 Z2958 121),(R Z6652 u99 99),(R u121 Z2958 121),(R u121 Z2958 121)⟩⟩,⟨⟨(R u7 Z304 7),Z4195,(R u7 Z304 7),(R u7 Z304 7)⟩,⟨Z1352,(R Z4987 u117 117),Z1352,Z1352⟩,⟨(R Z2237 u99 99),(R Z5672 u109 109),(R Z2237 u99 99),(R Z2237 u99 99)⟩,⟨Z3318,Z6848,Z3318,Z3318⟩⟩,⟨⟨(R u90 Z486 90),Z4548,(R u90 Z486 90),(R u90 Z486 90)⟩,⟨Z1606,(R (R Z5149 u84 84) u109 109),Z1606,Z1606⟩,⟨(R u63 Z2407 63),Z5838,(R u63 Z2407 63),(R u63 Z2407 63)⟩,⟨Z3546,(R Z6993 u28 28),Z3546,Z3546⟩⟩,⟨⟨(R u80 Z799 80),(R (R Z4773 u12 12) u76 76),(R u80 Z799 80),(R u80 Z799 80)⟩,⟨Z1822,(R (R Z5423 u93 93) u109 109),Z1822,Z1822⟩,⟨(R u116 Z2644 116),Z6245,(R u116 Z2644 116),(R u116 Z2644 116)⟩,⟨Z3759,Z7364,Z3759,Z3759⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R (R Z4018 u12 12) u76 76) u109 109),(R Z7797 u99 99),(R u65 Z70 65)⟩,⟨(R u7 Z1137 7),(R (R Z4889 u12 12) u76 76),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u57 Z2086 57),(R Z5566 u93 93),(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u63 (R u57 Z3031 57) 63),Z6725,(R u63 (R u57 Z3031 57) 63),(R u63 (R u57 Z3031 57) 63)⟩⟩,⟨⟨(R u71 Z325 71),Z4334,(R u71 Z325 71),(R u71 Z325 71)⟩,⟨Z1377,(R Z5021 u109 109),Z1377,Z1377⟩,⟨(R Z2264 u12 12),(R Z5713 u117 117),(R Z2264 u12 12),(R Z2264 u12 12)⟩,⟨Z3372,Z6870,Z3372,Z3372⟩⟩,⟨⟨Z602,(R Z4627 u109 109),Z602,Z602⟩,⟨(R u1 Z1672 1),(R Z5225 u93 93),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2454,Z5964,Z2454,Z2454⟩,⟨Z3611,(R Z7123 u104 104),Z3611,Z3611⟩⟩,⟨⟨(R u82 (R u65 Z843 65) 82),(R (R Z4806 u12 12) u76 76),(R u82 (R u65 Z843 65) 82),(R u82 (R u65 Z843 65) 82)⟩,⟨Z1876,Z5444,Z1876,Z1876⟩,⟨Z2729,Z6420,Z2729,Z2729⟩,⟨Z3803,(R Z7605 u99 99),Z3803,Z3803⟩⟩⟩,⟨⟨⟨(R (R Z188 u76 76) u84 84),(R Z4052 u84 84),Z7839,(R (R Z188 u76 76) u84 84)⟩,⟨(R u71 Z1174 71),Z4925,(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨Z2157,Z5601,Z2157,Z2157⟩,⟨(R u116 Z3106 116),Z6756,(R u116 Z3106 116),(R u116 Z3106 116)⟩⟩,⟨⟨(R u71 Z361 71),(R Z4402 u93 93),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨Z1455,(R Z5060 u84 84),Z1455,Z1455⟩,⟨(R Z2294 u76 76),(R Z5748 u117 117),(R Z2294 u76 76),(R Z2294 u76 76)⟩,⟨Z3420,(R Z6894 u99 99),Z3420,Z3420⟩⟩,⟨⟨Z657,(R (R Z4734 u12 12) u76 76),Z657,Z657⟩,⟨Z1731,Z5251,Z1731,Z1731⟩,⟨Z2507,Z6040,Z2507,Z2507⟩,⟨Z3649,Z7185,Z3649,Z3649⟩⟩,⟨⟨Z917,(R (R Z4826 u12 12) u76 76),Z917,Z917⟩,⟨Z1928,Z5479,Z1928,Z1928⟩,⟨(R u126 (R u120 Z2809 120) 126),Z6500,(R u126 (R u120 Z2809 120) 126),(R u126 (R u120 Z2809 120) 126)⟩,⟨Z3858,(R Z7660 u99 99),Z3858,Z3858⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3884,(R Z7733 u28 28),(R u65 Z22 65)⟩,⟨Z1041,(R (R (R Z4851 u12 12) u76 76) u109 109),Z1041,Z1041⟩,⟨Z1977,(R Z5519 u93 93),Z1977,Z1977⟩,⟨(R u120 (R Z2928 u104 104) 120),Z6585,(R u120 (R Z2928 u104 104) 120),(R u120 (R Z2928 u104 104) 120)⟩⟩,⟨⟨Z270,(R Z4123 u84 84),Z270,Z270⟩,⟨(R u57 Z1251 57),(R (R Z4971 u93 93) u109 109),(R u57 Z1251 57),(R u57 Z1251 57)⟩,⟨Z2198,Z5645,Z2198,Z2198⟩,⟨(R u63 Z3231 63),Z6831,(R u63 Z3231 63),(R u63 Z3231 63)⟩⟩,⟨⟨(R u65 Z431 65),Z4490,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1564,(R Z5127 u84 84),Z1564,Z1564⟩,⟨(R u62 Z2367 62),Z5796,(R u62 Z2367 62),(R u62 Z2367 62)⟩,⟨Z3510,(R Z6961 u28 28),Z3510,Z3510⟩⟩,⟨⟨(R u80 (R u71 Z739 71) 80),(R (R (R Z4758 u12 12) u76 76) u84 84),(R u80 (R u71 Z739 71) 80),(R u80 (R u71 Z739 71) 80)⟩,⟨Z1762,(R Z5294 u117 117),Z1762,Z1762⟩,⟨(R u82 Z2596 82),Z6172,(R u82 Z2596 82),(R u82 Z2596 82)⟩,⟨Z3722,Z7332,Z3722,Z3722⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R (R Z3994 u12 12) u76 76) u93 93),(R (R Z7759 u28 28) u104 104),(R u1 Z39 1)⟩,⟨(R Z1101 u18 18),(R (R Z4871 u12 12) u76 76),(R Z1101 u18 18),(R Z1101 u18 18)⟩,⟨Z2035,(R (R Z5543 u93 93) u109 109),Z2035,Z2035⟩,⟨(R u121 Z2962 121),(R Z6676 u104 104),(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R u7 Z309 7),Z4203,(R u7 Z309 7),(R u7 Z309 7)⟩,⟨Z1361,Z4996,Z1361,Z1361⟩,⟨(R Z2241 u99 99),(R Z5680 u109 109),(R Z2241 u99 99),(R Z2241 u99 99)⟩,⟨Z3326,(R Z6856 u99 99),Z3326,Z3326⟩⟩,⟨⟨(R Z515 u12 12),Z4564,(R Z515 u12 12),(R Z515 u12 12)⟩,⟨(R (R (R Z1632 u16 16) u28 28) u64 64),(R (R Z5166 u84 84) u109 109),(R (R (R Z1632 u16 16) u28 28) u64 64),(R (R (R Z1632 u16 16) u28 28) u64 64)⟩,⟨(R u63 Z2413 63),Z5902,(R u63 Z2413 63),(R u63 Z2413 63)⟩,⟨Z3572,Z7003,Z3572,Z3572⟩⟩,⟨⟨(R u80 (R Z806 u76 76) 80),(R (R Z4777 u12 12) u76 76),(R u80 (R Z806 u76 76) 80),(R u80 (R Z806 u76 76) 80)⟩,⟨Z1829,(R (R Z5427 u93 93) u117 117),Z1829,Z1829⟩,⟨(R u120 (R u116 Z2693 116) 120),Z6260,(R u120 (R u116 Z2693 116) 120),(R u120 (R u116 Z2693 116) 120)⟩,⟨Z3775,(R Z7568 u28 28),Z3775,Z3775⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R (R Z4024 u12 12) u76 76),(R Z7802 u99 99),(R u7 (R u1 Z99 1) 7)⟩,⟨(R u7 Z1145 7),(R (R Z4896 u12 12) u76 76),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R u57 Z2102 57),(R Z5572 u93 93),(R u57 Z2102 57),(R u57 Z2102 57)⟩,⟨(R u121 Z3047 121),Z6735,(R u121 Z3047 121),(R u121 Z3047 121)⟩⟩,⟨⟨(R u71 Z329 71),Z4344,(R u71 Z329 71),(R u71 Z329 71)⟩,⟨Z1388,(R Z5025 u117 117),Z1388,Z1388⟩,⟨Z2273,(R Z5725 u109 109),Z2273,Z2273⟩,⟨Z3378,(R Z6877 u104 104),Z3378,Z3378⟩⟩,⟨⟨Z615,(R (R Z4636 u109 109) u117 117),Z615,Z615⟩,⟨(R u65 Z1694 65),(R (R Z5231 u93 93) u117 117),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R (R Z2477 u16 16) u64 64),Z5988,(R (R Z2477 u16 16) u64 64),(R (R Z2477 u16 16) u64 64)⟩,⟨Z3616,(R Z7147 u104 104),Z3616,Z3616⟩⟩,⟨⟨(R u65 Z851 65),(R (R Z4811 u12 12) u76 76),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1893,Z5448,Z1893,Z1893⟩,⟨(R Z2740 u61 61),Z6440,(R Z2740 u61 61),(R Z2740 u61 61)⟩,⟨Z3809,(R Z7614 u99 99),Z3809,Z3809⟩⟩⟩,⟨⟨⟨(R (R Z192 u76 76) u84 84),Z4071,(R (R Z192 u76 76) u84 84),(R (R Z192 u76 76) u84 84)⟩,⟨Z1183,Z4930,Z1183,Z1183⟩,⟨Z2164,Z5606,Z2164,Z2164⟩,⟨(R u116 Z3117 116),Z6761,(R u116 Z3117 116),(R u116 Z3117 116)⟩⟩,⟨⟨(R u71 Z366 71),(R (R Z4408 u93 93) u117 117),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R Z1469 u61 61),(R (R Z5069 u84 84) u117 117),(R Z1469 u61 61),(R Z1469 u61 61)⟩,⟨Z2310,(R Z5761 u109 109),Z2310,Z2310⟩,⟨Z3427,Z6898,Z3427,Z3427⟩⟩,⟨⟨(R u80 Z682 80),(R (R Z4739 u12 12) u76 76),(R u80 Z682 80),(R u80 Z682 80)⟩,⟨Z1739,(R Z5260 u109 109),Z1739,Z1739⟩,⟨(R u57 Z2518 57),Z6068,(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3663,Z7232,Z3663,Z3663⟩⟩,⟨⟨Z942,(R (R Z4831 u12 12) u76 76),Z942,Z942⟩,⟨Z1945,(R (R Z5484 u109 109) u117 117),Z1945,Z1945⟩,⟨(R u126 Z2816 126),Z6524,(R u126 Z2816 126),(R u126 Z2816 126)⟩,⟨Z3862,(R Z7689 u28 28),Z3862,Z3862⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p36195 ok36195)
