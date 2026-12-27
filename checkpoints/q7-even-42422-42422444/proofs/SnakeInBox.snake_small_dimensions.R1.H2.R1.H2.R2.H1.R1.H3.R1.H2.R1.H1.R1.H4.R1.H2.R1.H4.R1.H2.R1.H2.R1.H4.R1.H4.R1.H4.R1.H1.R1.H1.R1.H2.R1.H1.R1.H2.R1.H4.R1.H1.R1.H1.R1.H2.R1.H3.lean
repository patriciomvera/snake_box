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
private def s29775 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 16644137080) (lf 57349) (lf 57349)) (node (lf 127005875298467) (lf 9150611967044938924060) (lf 127005875298467) (lf 127005875298467)) (node (lf 121509793849485) (lf 1008918473160212556) (lf 121509793849485) (lf 121509793849485)) (node (lf 1728691) (lf 8191210142822503530532) (lf 1728691) (lf 1728691))) (node (node (lf 109960357789828) (lf 117656804606038) (lf 109960357789828) (lf 109960357789828)) (node (lf 91880723694654925561987088) (lf 7822239236948668891180) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (node (lf 52232775721031) (lf 5682272789415183171592) (lf 52232775721031) (lf 52232775721031)) (node (lf 3211529) (lf 111063023091786) (lf 3211529) (lf 3211529))) (node (node (lf 1812127763) (lf 15301640250) (lf 1812127763) (lf 1812127763)) (node (lf 34638576050203) (lf 864791190053584950) (lf 34638576050203) (lf 34638576050203)) (node (lf 6241820701) (lf 7969660049559096819724) (lf 6241820701) (lf 6241820701)) (lf 3440961)) (node (node (lf 4228112411) (lf 7527046286976412385308) (lf 4228112411) (lf 4228112411)) (node (lf 117111478853827) (lf 136347495645242) (lf 117111478853827) (lf 117111478853827)) (node (lf 15369789637) (lf 882786895523250196) (lf 15369789637) (lf 15369789637)) (lf 3482023))) (node (node (node (lf 1597573) (lf 116557292929064) (lf 1597573) (lf 1597573)) (node (lf 10994520702000933650442) (lf 1116992771199516712) (lf 10994520702000933650442) (lf 10994520702000933650442)) (node (lf 7449862223) (lf 1117009263874228308) (lf 7449862223) (lf 7449862223)) (node (lf 16712130791) (lf 909828290939273254) (lf 16712130791) (lf 16712130791))) (node (node (lf 81000834017446539126980612) (lf 116558702215196) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 1499315) (lf 7527136367765052981292) (lf 1499315) (lf 1499315)) (node (lf 1108004270019068054) (lf 7231871349203642138632) (lf 1108004270019068054) (lf 1108004270019068054)) (node (lf 3195157) (lf 972885277557702724) (lf 3195157) (lf 3195157))) (node (node (lf 117108525670547) (lf 123158724870216) (lf 117108525670547) (lf 117108525670547)) (node (lf 4362592303) (lf 954863182601158710) (lf 4362592303) (lf 4362592303)) (node (lf 6376087639) (lf 7969732107153134878732) (lf 6376087639) (lf 6376087639)) (lf 3162443)) (node (node (lf 15100797085) (lf 9150404801462079504412) (lf 15100797085) (lf 15100797085)) (node (lf 7822338331541218279556) (lf 8486421113790339317824) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 135805726941351) (lf 828753600967917590) (lf 135805726941351) (lf 135805726941351)) (lf 3416479))) (node (node (node (lf 1409392645) (lf 1008906381149601846) (lf 1409392645) (lf 1409392645)) (node (lf 95119232770189) (lf 1026926274868150312) (lf 95119232770189) (lf 95119232770189)) (node (lf 6107619411) (lf 1026943867054456922) (lf 6107619411) (lf 6107619411)) (node (lf 16711884985) (lf 8191327237512327004198) (lf 16711884985) (lf 16711884985))) (node (node (lf 81605370723245044590002182) (lf 15033172008) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 30239992635415) (lf 918828888023990316) (lf 30239992635415) (lf 30239992635415)) (node (lf 123709622509781) (lf 972878683709308936) (lf 123709622509781) (lf 123709622509781)) (lf 3195173)) (node (node (lf 819742003734659206) (lf 136353669906516) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 106115691389105) (lf 9150611981338590085174) (lf 106115691389105) (lf 106115691389105)) (node (lf 1585320401457348696) (lf 882806691430170636) (lf 1585320401457348696) (lf 1585320401457348696)) (lf 3178841)) (node (node (lf 3422871587) (lf 8486367050803601473564) (lf 3422871587) (lf 3422871587)) (node (lf 44535120453641) (lf 9150593972437638709312) (lf 44535120453641) (lf 44535120453641)) (node (lf 15973564586) (lf 999881586957221910) (lf 15973564586) (lf 15973564586)) (lf 123154362793995))) (node (node (node (lf 73735) (lf 105559156588555) (lf 73735) (lf 73735)) (node (lf 7449468967) (lf 1008922871206674472) (lf 7449468967) (lf 7449468967)) (node (lf 102762974726248130400518164) (lf 630578719320277000) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 17249018049) (lf 972874282441424944) (lf 17249018049) (lf 17249018049))) (node (node (lf 1187857) (lf 105565330604086) (lf 1187857) (lf 1187857)) (node (lf 105015642841255) (lf 9150593961442522431532) (lf 105015642841255) (lf 105015642841255)) (node (lf 52232909905947) (lf 972852292208951304) (lf 52232909905947) (lf 52232909905947)) (lf 3211569)) (node (node (lf 15944730714125) (lf 774704900767809564) (lf 15944730714125) (lf 15944730714125)) (node (lf 14161584323) (lf 1008918473160097850) (lf 14161584323) (lf 14161584323)) (node (lf 1876195) (lf 909804095912099852) (lf 1876195) (lf 1876195)) (lf 3539297)) (node (node (lf 10773348921001831055364) (lf 8265096193911231774748) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 13893214411) (lf 9150548940839411433544) (lf 13893214411) (lf 13893214411)) (node (lf 17181819056) (lf 828753601907441700) (lf 17181819056) (lf 17181819056)) (lf 14228185172)))) (node (node (node (node (lf 548869) (lf 954848891969896476) (lf 548869) (lf 548869)) (node (lf 1035927981531652230) (lf 918828887084204072) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 120960038027404) (lf 8412724216084984234060) (lf 120960038027404) (lf 120960038027404)) (node (lf 958549) (lf 972867685371658276) (lf 958549) (lf 958549))) (node (node (lf 106507) (lf 1117010364392734806) (lf 106507) (lf 106507)) (node (lf 106114751783085) (lf 8412535047308448284716) (lf 106114751783085) (lf 106114751783085)) (node (lf 52232641372183) (lf 675614716265152520) (lf 52232641372183) (lf 52232641372183)) (node (lf 3326217) (lf 999917876880851032) (lf 3326217) (lf 3326217))) (node (node (lf 14161191059) (lf 112163071557696) (lf 14161191059) (lf 14161191059)) (node (lf 11584825526706189451290) (lf 9150449851752004452406) (lf 11584825526706189451290) (lf 11584825526706189451290)) (node (lf 15101304989) (lf 7010438364923710062604) (lf 15101304989) (lf 15101304989)) (lf 3178821)) (node (node (lf 6375858207) (lf 8264916049926136627228) (lf 6375858207) (lf 6375858207)) (node (lf 125908377182403) (lf 1035953265466703930) (lf 125908377182403) (lf 125908377182403)) (node (lf 125909249589412) (lf 972858889278636052) (lf 125909249589412) (lf 125909249589412)) (lf 3252619))) (node (node (node (lf 1204363) (lf 125353654517800) (lf 1204363) (lf 1204363)) (node (lf 1417261) (lf 116553870164008) (lf 1417261) (lf 1417261)) (node (lf 44535523156041) (lf 8486529211176512684116) (lf 44535523156041) (lf 44535523156041)) (node (lf 16577781943) (lf 1071957877524906022) (lf 16577781943) (lf 16577781943))) (node (node (lf 95118293049477) (lf 125354795368476) (lf 95118293049477) (lf 95118293049477)) (node (lf 12282388627) (lf 8265006130714777223212) (lf 12282388627) (lf 12282388627)) (node (lf 53332287348821) (lf 8191102041038283653128) (lf 53332287348821) (lf 53332287348821)) (node (lf 3162391) (lf 118753162035270) (lf 3162391) (lf 3162391))) (node (node (lf 14295474325) (lf 116561923440716) (lf 14295474325) (lf 14295474325)) (node (lf 96111964126363120197550110) (lf 9150539923744552026166) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 123710025162959) (lf 7453232280287582666764) (lf 123710025162959) (lf 123710025162959)) (lf 3391821)) (node (node (lf 15101075613) (lf 954848888547131420) (lf 15101075613) (lf 15101075613)) (node (lf 8412670172896167501956) (lf 8265096213702441074752) (lf 8412670172896167501956) (lf 8412670172896167501956)) (node (lf 1892553) (lf 855785094336987158) (lf 1892553) (lf 1892553)) (lf 3539325))) (node (node (node (lf 4630683653) (lf 105557411708939) (lf 4630683653) (lf 4630683653)) (node (lf 96768634470540) (lf 963880277192015912) (lf 96768634470540) (lf 96768634470540)) (node (lf 14295916739) (lf 1117018059967332442) (lf 14295916739) (lf 14295916739)) (node (lf 892989) (lf 7969849217236121141290) (lf 892989) (lf 892989))) (node (node (lf 1433745) (lf 100067101294636) (lf 1433745) (lf 1433745)) (node (lf 11437260579116744491030) (lf 954857685043019820) (lf 11437260579116744491030) (lf 11437260579116744491030)) (node (lf 136904298930391) (lf 855758700689211400) (lf 136904298930391) (lf 136904298930391)) (lf 3260711)) (node (node (lf 7896026205551422750854) (lf 126458199326806) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 12953526449) (lf 105559156588602) (lf 12953526449) (lf 12953526449)) (node (lf 123710025212121) (lf 855760899712466956) (lf 123710025212121) (lf 123710025212121)) (lf 3391835)) (node (node (lf 12013838499) (lf 900805693421453340) (lf 12013838499) (lf 12013838499)) (node (lf 48933166948361) (lf 8265060189303468556360) (lf 48933166948361) (lf 48933166948361)) (node (lf 7315693613) (lf 6272640667264605274138) (lf 7315693613) (lf 7315693613)) (lf 11543863340))) (node (node (node (lf 1122439) (lf 954873081225707592) (lf 1122439) (lf 1122439)) (node (lf 12819243183) (lf 1026938369496236072) (lf 12819243183) (lf 12819243183)) (node (lf 121510330785941) (lf 6051198663690790535176) (lf 121510330785941) (lf 121510330785941)) (node (lf 3162371) (lf 8781623053369664536624) (lf 3162371) (lf 3162371))) (node (node (lf 3288473609) (lf 12214550582) (lf 3288473609) (lf 3288473609)) (node (lf 7010591510958326464662) (lf 900819985864540214) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 12765570287955624935450) (lf 5534689831825006821388) (lf 12765570287955624935450) (lf 12765570287955624935450)) (lf 3359031)) (node (node (lf 10537361557) (lf 900805692213231644) (lf 10537361557) (lf 10537361557)) (node (lf 1017928978064244931) (lf 963886874261880890) (lf 1017928978064244931) (lf 1017928978064244931)) (node (lf 15504007363) (lf 8781650055176219508748) (lf 15504007363) (lf 15504007363)) (lf 3457381)) (node (node (lf 15369347237) (lf 963856088204754972) (lf 15369347237) (lf 15369347237)) (node (lf 44535388921925) (lf 8412724213885960978504) (lf 44535388921925) (lf 44535388921925)) (node (lf 974947) (lf 7010528450110397169700) (lf 974947) (lf 974947)) (lf 1106010)))) (node (node (node (node (lf 286739) (lf 85771235835932) (lf 286739) (lf 286739)) (node (lf 26940786663433) (lf 100059450884136) (lf 26940786663433) (lf 26940786663433)) (node (lf 5436465227) (lf 9150611993433217990732) (lf 5436465227) (lf 5436465227)) (node (lf 8121147479) (lf 828755801064947750) (lf 8121147479) (lf 8121147479))) (node (node (lf 1155211) (lf 1035951068658057312) (lf 1155211) (lf 1155211)) (node (lf 12953460909) (lf 954857684640153644) (lf 12953460909) (lf 12953460909)) (node (lf 135804653084887) (lf 7969687068957837836296) (lf 135804653084887) (lf 135804653084887)) (node (lf 3326221) (lf 7969876249829001691198) (lf 3326221) (lf 3326221))) (node (node (lf 12013756563) (lf 123158187999296) (lf 12013756563) (lf 12013756563)) (node (lf 4094124061) (lf 8265042165009354391606) (lf 4094124061) (lf 4094124061)) (node (lf 1008927826794610844) (lf 6272586616372495335436) (lf 1008927826794610844) (lf 1008927826794610844)) (lf 3162439)) (node (node (lf 1826975) (lf 819740897981153308) (lf 1826975) (lf 1826975)) (node (lf 125908377215173) (lf 900825484630753344) (lf 125908377215173) (lf 125908377215173)) (node (lf 13208400242012121219110) (lf 999880487445594132) (lf 13208400242012121219110) (lf 13208400242012121219110)) (lf 3449251))) (node (node (node (lf 1597587) (lf 94561892663307) (lf 1597587) (lf 1597587)) (node (lf 26941055082509) (lf 125351036928040) (lf 26941055082509) (lf 26941055082509)) (node (lf 53331750363153) (lf 1026938369496268886) (lf 53331750363153) (lf 53331750363153)) (node (lf 1693419988264583256) (lf 882796791127900198) (lf 1693419988264583256) (lf 1693419988264583256))) (node (node (lf 6346382602072256233604) (lf 12214255656) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 12416491669) (lf 7527172396562072010796) (lf 12416491669) (lf 12416491669)) (node (lf 66526963769431) (lf 792708305905909768) (lf 66526963769431) (lf 66526963769431)) (lf 3293463)) (node (node (lf 10256632915856606773254) (lf 125358016593996) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 105565935485086) (lf 9150548930943806783542) (lf 105565935485086) (lf 105565935485086)) (node (lf 123160269340830) (lf 7010528436916257636364) (lf 123160269340830) (lf 123160269340830)) (lf 3244369)) (node (node (lf 123158188507292) (lf 1035913683047759900) (lf 123158188507292) (lf 123158188507292)) (node (lf 98531217785703672605851654) (lf 8265105220901695832128) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 16711983305) (lf 7969849206241004863510) (lf 16711983305) (lf 16711983305)) (lf 3441023))) (node (node (node (lf 13221568645) (lf 9328869434) (lf 13221568645) (lf 13221568645)) (node (lf 3288719403) (lf 1117002666804314152) (lf 3288719403) (lf 3288719403)) (node (lf 963886882651390098) (lf 9150621011627589025888) (lf 963886882651390098) (lf 963886882651390098)) (node (lf 2097372) (lf 101166881488944) (lf 2097372) (lf 2097372))) (node (node (lf 1695883) (lf 112161729380396) (lf 1695883) (lf 1695883)) (node (lf 105015777091763) (lf 963864884297777196) (lf 105015777091763) (lf 105015777091763)) (node (lf 136903762026697) (lf 882780298453483528) (lf 136903762026697) (lf 136903762026697)) (lf 3162411)) (node (node (lf 85231410240267290920763402) (lf 15435874394) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 1153027620231119024) (lf 1116998268757737530) (lf 1153027620231119024) (lf 1153027620231119024)) (node (lf 17248821471) (lf 882782498147827724) (lf 17248821471) (lf 17248821471)) (lf 3539291)) (node (node (lf 15235080355) (lf 7896125283639350624284) (lf 15235080355) (lf 15235080355)) (node (lf 14564270277) (lf 7896161336625625464904) (lf 14564270277) (lf 14564270277)) (node (lf 1648378493358686254) (lf 7969786158045244817434) (lf 1648378493358686254) (lf 1648378493358686254)) (lf 1138746))) (node (node (node (lf 40134926016521) (lf 1008916276754251848) (lf 40134926016521) (lf 40134926016521)) (node (lf 16040452267) (lf 136347495645224) (lf 16040452267) (lf 16040452267)) (node (lf 119311307415701) (lf 7010429355525432049672) (lf 119311307415701) (lf 119311307415701)) (node (lf 3252619) (lf 972881985465417790) (lf 3252619) (lf 3252619))) (node (node (lf 1187981) (lf 136351656640566) (lf 1187981) (lf 1187981)) (node (lf 9076653869361651826838) (lf 1008906378532044854) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 6510321755) (lf 6272559594774731063308) (lf 6510321755) (lf 6510321755)) (lf 3359035)) (node (node (lf 121506572230797) (lf 1008892084880736284) (lf 121506572230797) (lf 121506572230797)) (node (lf 46734412161093) (lf 1035944469373550650) (lf 46734412161093) (lf 46734412161093)) (node (lf 1876069) (lf 738671708118220820) (lf 1876069) (lf 1876069)) (lf 3424615)) (node (node (lf 1368103) (lf 1008892084881145884) (lf 1368103) (lf 1368103)) (node (lf 59928820162629) (lf 954875277229064268) (lf 59928820162629) (lf 59928820162629)) (node (lf 811059) (lf 7010555471708161441828) (lf 811059) (lf 811059)) (lf 15301927012)))) (node (node (node (node (lf 1106053) (lf 100059182333963) (lf 1106053) (lf 1106053)) (node (lf 1400875) (lf 954863182198259752) (lf 1400875) (lf 1400875)) (node (lf 5302214727) (lf 9150548947436481200212) (lf 5302214727) (lf 5302214727)) (node (lf 974903) (lf 7969786164642314584102) (lf 974903) (lf 974903))) (node (node (lf 1155085) (lf 10469457948) (lf 1155085) (lf 1155085)) (node (lf 1466419) (lf 1026915279751823404) (lf 1466419) (lf 1466419)) (node (lf 135804653068439) (lf 828752500516749320) (lf 135804653068439) (lf 135804653068439)) (node (lf 3260687) (lf 972881979022901310) (lf 3260687) (lf 3260687))) (node (node (lf 1243008891726479364) (lf 112163608428616) (lf 1243008891726479364) (lf 1243008891726479364)) (node (lf 1564735) (lf 918834385582129206) (lf 1564735) (lf 1564735)) (node (lf 6510338135) (lf 7453178237092054122508) (lf 6510338135) (lf 6510338135)) (lf 3293511)) (node (node (lf 12819095703) (lf 819740900128636956) (lf 12819095703) (lf 12819095703)) (node (lf 117111747289221) (lf 7896125303430559924288) (lf 117111747289221) (lf 117111747289221)) (node (lf 16577847527) (lf 7010456384819777716246) (lf 16577847527) (lf 16577847527)) (lf 3187075))) (node (node (node (lf 872488965) (lf 864791188308672523) (lf 872488965) (lf 872488965)) (node (lf 90673421238057828838834188) (lf 954868679756480552) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 12396644407632502259728) (lf 8486511197877514797142) (lf 12396644407632502259728) (lf 12396644407632502259728)) (node (lf 16712130777) (lf 91264834388006) (lf 16712130777) (lf 16712130777))) (node (node (lf 253969) (lf 13690830888) (lf 253969) (lf 253969)) (node (lf 11946721428) (lf 8486403088396713525292) (lf 11946721428) (lf 11946721428)) (node (lf 66526426865737) (lf 882806691161735176) (lf 66526426865737) (lf 66526426865737)) (lf 3277083)) (node (node (lf 84023517546408279781031942) (lf 14227816532) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 1441187619047702576) (lf 8412724203990356328502) (lf 1441187619047702576) (lf 1441187619047702576)) (node (lf 1843297) (lf 8781415867995595816972) (lf 1843297) (lf 1843297)) (lf 3424597)) (node (node (lf 1335331) (lf 7822284264148849655836) (lf 1335331) (lf 1335331)) (node (lf 44535120453701) (lf 1035933474257322048) (lf 44535120453701) (lf 44535120453701)) (node (lf 16040681643) (lf 7969876227838769135638) (lf 16040681643) (lf 16040681643)) (lf 9060024331))) (node (node (node (lf 11074183301) (lf 918839882200645643) (lf 11074183301) (lf 11074183301)) (node (lf 3154468903) (lf 1026932871938015272) (lf 3154468903) (lf 3154468903)) (node (lf 102762974726248130400632900) (lf 792710508083281932) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 210014640521278) (lf 7969849220534656024624) (lf 210014640521278) (lf 210014640521278))) (node (node (lf 1433759) (lf 123156845821996) (lf 1433759) (lf 1433759)) (node (lf 105015777091735) (lf 1026915279752085548) (lf 105015777091735) (lf 105015777091735)) (node (lf 1117015867454570708) (lf 909801896486158344) (lf 1117015867454570708) (lf 1117015867454570708)) (lf 3326251)) (node (node (lf 86871888846986) (lf 136354475212896) (lf 86871888846986) (lf 86871888846986)) (node (lf 5033746499) (lf 1117002666804314170) (lf 5033746499) (lf 5033746499)) (node (lf 1859683) (lf 76971183226892) (lf 1859683) (lf 1859683)) (lf 3408225)) (node (node (lf 24741763391493) (lf 8486421093999130017820) (lf 24741763391493) (lf 24741763391493)) (node (lf 118760746287240) (lf 8486457146985404858440) (lf 118760746287240) (lf 118760746287240)) (node (lf 2105583) (lf 7453340374375221149722) (lf 2105583) (lf 2105583)) (lf 13422911560))) (node (node (node (lf 9740205152083120300038) (lf 112156226453515) (lf 9740205152083120300038) (lf 9740205152083120300038)) (node (lf 1450033) (lf 819749694074175532) (lf 1450033) (lf 1450033)) (node (lf 972894631594852500) (lf 666607517010395144) (lf 972894631594852500) (lf 972894631594852500)) (node (lf 3514795) (lf 972885284000301124) (lf 3514795) (lf 3514795))) (node (node (lf 1450129) (lf 14227767354) (lf 1450129) (lf 1450129)) (node (lf 136902151184567) (lf 7379562420672666271798) (lf 136902151184567) (lf 136902151184567)) (node (lf 6510321749) (lf 7231790286609372577804) (lf 6510321749) (lf 6510321749)) (lf 3309887)) (node (node (lf 121506572181645) (lf 6715389547731715719196) (lf 121506572181645) (lf 121506572181645)) (node (lf 97926090784102505085681668) (lf 1117010363385823290) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 13134604257418382426148) (lf 792714902975676436) (lf 13134604257418382426148) (lf 13134604257418382426148)) (lf 3244399)) (node (node (lf 88858040197222780681601030) (lf 8412724189696705167388) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 100344827939109294114947140) (lf 9150539935839179931724) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 2023635) (lf 101166076182564) (lf 2023635) (lf 2023635)) (lf 15435874315))))) (node (node (node (node (node (lf 90117) (lf 85771235426332) (lf 90117) (lf 90117)) (node (lf 819750800901554310) (lf 94561892663336) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 121509793800333) (lf 1026932871938129996) (lf 121509793800333) (lf 121509793800333)) (node (lf 135255098540210) (lf 882795692287361060) (lf 135255098540210) (lf 135255098540210))) (node (node (lf 109960827576454) (lf 117653784674315) (lf 109960827576454) (lf 109960827576454)) (node (lf 11215841098488869093392) (lf 7896026213243641315372) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 52232775720983) (lf 828744803935240200) (lf 52232775720983) (lf 52232775720983)) (node (lf 3227913) (lf 118759604551760) (lf 3227913) (lf 3227913))) (node (node (lf 10134659219) (lf 15435874362) (lf 10134659219) (lf 10134659219)) (node (lf 11584834534455804051498) (lf 8265006136212335362102) (lf 11584834534455804051498) (lf 11584834534455804051498)) (node (lf 6241755165) (lf 8191020978444014092300) (lf 6241755165) (lf 6241755165)) (lf 3506497)) (node (node (lf 6375596059) (lf 7822194192156302082076) (lf 6375596059) (lf 6375596059)) (node (lf 125907571876035) (lf 1026943867054456890) (lf 125907571876035) (lf 125907571876035)) (node (lf 15369789605) (lf 882786896194338836) (lf 15369789605) (lf 15369789605)) (lf 3359091))) (node (node (node (lf 1204359) (lf 117656804573224) (lf 1204359) (lf 1204359)) (node (lf 11745468587) (lf 105557411708968) (lf 11745468587) (lf 11745468587)) (node (lf 14966972619) (lf 8412724220483030745172) (lf 14966972619) (lf 14966972619)) (node (lf 16712130775) (lf 101166210482214) (lf 16712130775) (lf 16712130775))) (node (node (lf 95118293082253) (lf 117658213859356) (lf 95118293082253) (lf 95118293082253)) (node (lf 1466531) (lf 7822284272944942678060) (lf 1466531) (lf 1466531)) (node (lf 1108007568621101206) (lf 747672309632122888) (lf 1108007568621101206) (lf 1108007568621101206)) (node (lf 3227925) (lf 999906875724578884) (lf 3227925) (lf 3227925))) (node (node (lf 14295408787) (lf 125357748158536) (lf 14295408787) (lf 14295408787)) (node (lf 4362592287) (lf 8265096208204882935862) (lf 4362592287) (lf 4362592287)) (node (lf 6376087631) (lf 6272640659568023879692) (lf 6376087631) (lf 6376087631)) (lf 3195211)) (node (node (lf 15101075615) (lf 864776894657544220) (lf 15101075615) (lf 15101075615)) (node (lf 8412634141899923931268) (lf 9150503900445091135552) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 1108016365720846502) (lf 747680006213517334) (lf 1108016365720846502) (lf 1108016365720846502)) (lf 3441021))) (node (node (node (lf 2483134469) (lf 1026920777309929483) (lf 2483134469) (lf 2483134469)) (node (lf 97318390243469) (lf 1116998268757737512) (lf 97318390243469) (lf 97318390243469)) (node (lf 5839151171) (lf 1035951066443415642) (lf 5839151171) (lf 5839151171)) (node (lf 1153058410315055288) (lf 7969786166841337839658) (lf 1153058410315055288) (lf 1153058410315055288))) (node (node (lf 1187979) (lf 15301640232) (lf 1187979) (lf 1187979)) (node (lf 34638307581975) (lf 8265060173910305767468) (lf 34638307581975) (lf 34638307581975)) (node (lf 119311441764553) (lf 999900281473581064) (lf 119311441764553) (lf 119311441764553)) (lf 3227941)) (node (node (lf 963857191810515078) (lf 14362034262) (lf 963857191810515078) (lf 963857191810515078)) (node (lf 12953575609) (lf 900825483422728250) (lf 12953575609) (lf 12953575609)) (node (lf 1585320401457348688) (lf 909828289194442764) (lf 1585320401457348688) (lf 1585320401457348688)) (lf 3227993)) (node (node (lf 6644097059) (lf 9150449837458353291292) (lf 6644097059) (lf 6644097059)) (node (lf 48933166964745) (lf 8486529200181396406336) (lf 48933166964745) (lf 48933166964745)) (node (lf 15168258218) (lf 8191327228716233981974) (lf 15168258218) (lf 15168258218)) (lf 10470088732))) (node (node (node (lf 188423) (lf 1008911878707740736) (lf 188423) (lf 188423)) (node (lf 7449600047) (lf 1026937269984591912) (lf 7449600047) (lf 7449600047)) (node (lf 121510599237843) (lf 630578719991365640) (lf 121510599237843) (lf 121510599237843)) (node (lf 2105569) (lf 999895880608301104) (lf 2105569) (lf 2105569))) (node (node (lf 1140957193) (lf 109963377180726) (lf 1140957193) (lf 1140957193)) (node (lf 105015642742935) (lf 8486529189186280128556) (lf 105015642742935) (lf 105015642742935)) (node (lf 52232909840411) (lf 999873890375827464) (lf 52232909840411) (lf 52232909840411)) (lf 3244337)) (node (node (lf 10478164998020038606860) (lf 819740897712603164) (lf 10478164998020038606860) (lf 10478164998020038606860)) (node (lf 15235326147) (lf 1026932871938015290) (lf 15235326147) (lf 15235326147)) (node (lf 15369789635) (lf 8781559983183671934988) (lf 15369789635) (lf 15369789635)) (lf 3375461)) (node (node (lf 11611185315) (lf 8412670146501176623132) (lf 11611185315) (lf 11611185315)) (node (lf 13758980291) (lf 1008916274136957000) (lf 13758980291) (lf 13758980291)) (node (lf 974965) (lf 747687702794911780) (lf 974965) (lf 974965)) (lf 14227767307)))) (node (node (node (node (lf 155659) (lf 954848888546885643) (lf 155659) (lf 155659)) (node (lf 8486322024707295297670) (lf 954857684640038952) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 990904631520952460) (lf 8486511192379956658252) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 2023543) (lf 972867685371740196) (lf 2023543) (lf 2023543))) (node (node (lf 221195) (lf 123151745499147) (lf 221195) (lf 221195)) (node (lf 11879702701) (lf 864785690750566444) (lf 11879702701) (lf 11879702701)) (node (lf 65426780905495) (lf 7969669054559328321544) (lf 65426780905495) (lf 65426780905495)) (node (lf 3178765) (lf 1071975470918910040) (lf 3178765) (lf 3178765))) (node (node (lf 10403111059) (lf 116561118134336) (lf 10403111059) (lf 10403111059)) (node (lf 11584834533905444192282) (lf 7822320307239519846454) (lf 11584834533905444192282) (lf 11584834533905444192282)) (node (lf 14832804045) (lf 8191029985643268849676) (lf 14832804045) (lf 14832804045)) (lf 3195205)) (node (node (lf 1302683) (lf 8412490002516081475612) (lf 1302683) (lf 1302683)) (node (lf 117111747322053) (lf 1117018059967332410) (lf 117111747322053) (lf 117111747322053)) (node (lf 1892455) (lf 1071938082557181972) (lf 1892455) (lf 1892455)) (lf 3375481))) (node (node (node (lf 1335435) (lf 136348502523944) (lf 1335435) (lf 1335435)) (node (lf 26941055131685) (lf 117653516009512) (lf 26941055131685) (lf 26941055131685)) (node (lf 53331750412361) (lf 9150611997831264501844) (lf 53331750412361) (lf 53331750412361)) (node (lf 16577650871) (lf 7231979452087373643814) (lf 16577650871) (lf 16577650871))) (node (node (lf 112710479093893) (lf 126454307012636) (lf 112710479093893) (lf 112710479093893)) (node (lf 12416606373) (lf 8412580083304722071596) (lf 12416606373) (lf 12416606373)) (node (lf 48934106603593) (lf 7969759126551875895304) (lf 48934106603593) (lf 48934106603593)) (node (lf 3211543) (lf 122052099571782) (lf 3211543) (lf 3211543))) (node (node (lf 14295408773) (lf 117661435084876) (lf 14295408773) (lf 14295408773)) (node (lf 864796144030826654) (lf 8265105215404137693238) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 123710025162911) (lf 7969741114352389636108) (lf 123710025162911) (lf 123710025162911)) (lf 3457357)) (node (node (lf 15101075601) (lf 85767947239452) (lf 15101075601) (lf 15101075601)) (node (lf 56630151028807) (lf 8412670166292385923136) (lf 56630151028807) (lf 56630151028807)) (node (lf 16711999689) (lf 101165136658454) (lf 16711999689) (lf 16711999689)) (lf 3359103))) (node (node (node (lf 9463472261) (lf 112155286781959) (lf 9463472261) (lf 9463472261)) (node (lf 95119165653132) (lf 109957203165224) (lf 95119165653132) (lf 95119165653132)) (node (lf 14295916691) (lf 1117019159478976602) (lf 14295916691) (lf 14295916691)) (node (lf 761917) (lf 8191210146121038413866) (lf 761917) (lf 761917))) (node (node (lf 1695889) (lf 11543199788) (lf 1695889) (lf 1695889)) (node (lf 11437512784544503578662) (lf 8412670155297269645356) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 136903762043081) (lf 855758701360300040) (lf 136903762043081) (lf 136903762043081)) (lf 3309863)) (node (node (lf 1269787) (lf 136353804124246) (lf 1269787) (lf 1269787)) (node (lf 141300197695665) (lf 1008911876090232890) (lf 141300197695665) (lf 141300197695665)) (node (lf 15101321437) (lf 7453340366678639755276) (lf 15101321437) (lf 15101321437)) (lf 3440987)) (node (node (lf 15235063971) (lf 8412616103305648078876) (lf 15235063971) (lf 15235063971)) (node (lf 48933703852041) (lf 8412634141893413404744) (lf 48933703852041) (lf 48933703852041)) (node (lf 7315497005) (lf 828753601236353050) (lf 7315497005) (lf 7315497005)) (lf 12214919222))) (node (node (node (lf 1237127) (lf 963880280480464968) (lf 1237127) (lf 1237127)) (node (lf 16040468655) (lf 1117010363385823272) (lf 16040468655) (lf 16040468655)) (node (lf 117112149942421) (lf 6124985639985762959368) (lf 117112149942421) (lf 117112149942421)) (node (lf 3187075) (lf 882809992917844030) (lf 3187075) (lf 3187075))) (node (node (lf 5435957257) (lf 123157516910646) (lf 5435957257) (lf 5435957257)) (node (lf 9076653869361651925158) (lf 918834384642457654) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 12765561280206010400794) (lf 5682263784414951669772) (lf 12765561280206010400794) (lf 12765561280206010400794)) (lf 3408183)) (node (node (lf 10537361549) (lf 918820090991149084) (lf 10537361549) (lf 10537361549)) (node (lf 1613893) (lf 116554273030202) (lf 1613893) (lf 1613893)) (node (lf 15504007331) (lf 675621312663830548) (lf 15504007331) (lf 15504007331)) (lf 3506533)) (node (node (lf 125905692565637) (lf 8265105201110486532124) (lf 125905692565637) (lf 125905692565637)) (node (lf 44535388921869) (lf 9150593976835685220424) (lf 44535388921869) (lf 44535388921869)) (node (lf 974931) (lf 765702101304426532) (lf 974931) (lf 974931)) (lf 15033491552)))) (node (node (node (node (lf 548883) (lf 1008892084880637963) (lf 548883) (lf 548883)) (node (lf 26940786647049) (lf 864791188308672552) (lf 26940786647049) (lf 26940786647049)) (node (lf 5436465223) (lf 9150621000632472748108) (lf 5436465223) (lf 5436465223)) (node (lf 8121147447) (lf 7969759143044550311974) (lf 8121147447) (lf 8121147447))) (node (node (lf 1269899) (lf 1117015861950873696) (lf 1269899) (lf 1269899)) (node (lf 11879686289) (lf 963864884029112364) (lf 11879686289) (lf 11879686289)) (node (lf 122610110881943) (lf 8191047997842755108872) (lf 122610110881943) (lf 122610110881943)) (node (lf 3162383) (lf 104458973921342) (lf 3162383) (lf 3162383))) (node (node (lf 14161240211) (lf 125357211287616) (lf 14161240211) (lf 14161240211)) (node (lf 4362575917) (lf 9150485880549023481910) (lf 4362575917) (lf 4362575917)) (node (lf 1826911) (lf 6493947545257412608012) (lf 1826911) (lf 1826911)) (lf 3211591)) (node (node (lf 10671579287) (lf 7084369465202851627036) (lf 10671579287) (lf 10671579287)) (node (lf 117111478853765) (lf 8265042170506912530496) (lf 117111478853765) (lf 117111478853765)) (node (lf 13208400238163494748198) (lf 1071938082557263892) (lf 13208400238163494748198) (lf 13208400238163494748198)) (lf 3473785))) (node (node (node (lf 1597603) (lf 864785690750451723) (lf 1597603) (lf 1597603)) (node (lf 59926672416781) (lf 136347495383080) (lf 59926672416781) (lf 59926672416781)) (node (lf 101553310987325458780586000) (lf 1035945568885227606) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 206716307161204) (lf 882796791798988838) (lf 206716307161204) (lf 206716307161204))) (node (node (lf 7526974222789667537028) (lf 475176) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 12349489316) (lf 900814489514475564) (lf 12349489316) (lf 12349489316)) (node (lf 66526426882121) (lf 792708306576998408) (lf 66526426882121) (lf 66526426882121)) (lf 3326231)) (node (node (lf 10256777031044682629126) (lf 126457528238156) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 864796144030826654) (lf 1008906378532306998) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 123160269275294) (lf 765688907164893196) (lf 123160269275294) (lf 123160269275294)) (lf 3342673)) (node (node (lf 1008911880251736208) (lf 1116978477548388380) (lf 1008911880251736208) (lf 1008911880251736208)) (node (lf 98531217821735768226848774) (lf 8412679173491640680512) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 2040009) (lf 8191210135125922136086) (lf 2040009) (lf 2040009)) (lf 3506559))) (node (node (node (lf 10000375941) (lf 125351036928011) (lf 10000375941) (lf 10000375941)) (node (lf 3288719399) (lf 954875276826345512) (lf 3288719399) (lf 3288719399)) (node (lf 1744981) (lf 9150621013826612281444) (lf 1744981) (lf 1744981)) (node (lf 7449862207) (lf 101166881570864) (lf 7449862207) (lf 7449862207))) (node (node (lf 1302663) (lf 116559775957036) (lf 1302663) (lf 1302663)) (node (lf 101717107957927) (lf 8265105209906579554348) (lf 101717107957927) (lf 101717107957927)) (node (lf 136904298930377) (lf 882780299124572168) (lf 136904298930377) (lf 136904298930377)) (lf 3195179)) (node (node (lf 85232590831888008332066826) (lf 16643981402) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 1597507) (lf 954873077803057210) (lf 1597507) (lf 1597507)) (node (lf 15101305049) (lf 7969876222341210996748) (lf 15101305049) (lf 15101305049)) (lf 3318163)) (node (node (lf 12013887651) (lf 918820091930968092) (lf 12013887651) (lf 12013887651)) (node (lf 119310502109321) (lf 954873078205808712) (lf 119310502109321) (lf 119310502109321)) (node (lf 1958119) (lf 909828290133966874) (lf 1958119) (lf 1958119)) (lf 12886007872))) (node (node (node (lf 9740061023700435124228) (lf 1035937874518523976) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 12819226791) (lf 1026943867054456872) (lf 12819226791) (lf 12819226791)) (node (lf 121510330671253) (lf 7231790284410349322248) (lf 121510330671253) (lf 121510330671253)) (node (lf 3260675) (lf 107764488126532) (lf 3260675) (lf 3260675))) (node (node (lf 11879456909) (lf 12885426234) (lf 11879456909) (lf 11879456909)) (node (lf 9076653868811560468630) (lf 1026920777309962294) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 6241869909) (lf 6493920523659648335884) (lf 6241869909) (lf 6241869909)) (lf 3391803)) (node (node (lf 10537312397) (lf 1026906483658653724) (lf 10537312397) (lf 10537312397)) (node (lf 55530505183301) (lf 1117009263874179130) (lf 55530505183301) (lf 55530505183301)) (node (lf 59930162520133) (lf 828753600833699860) (lf 59930162520133) (lf 59930162520133)) (lf 3457383)) (node (node (lf 30239321546787) (lf 1026906483659063324) (lf 30239321546787) (lf 30239321546787)) (node (lf 44535388872717) (lf 8265096220299510841420) (lf 44535388872717) (lf 44535388872717)) (node (lf 679987) (lf 792723699068698660) (lf 679987) (lf 679987)) (lf 15301640203)))) (node (node (node (node (lf 1138821) (lf 100064886702120) (lf 1138821) (lf 1138821)) (node (lf 90067113590792198824411146) (lf 100061598367784) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 6375989323) (lf 1008922871206723668) (lf 6375989323) (lf 6375989323)) (node (lf 7986798679) (lf 855785095410728998) (lf 7986798679) (lf 7986798679))) (node (node (lf 42334217805837) (lf 105563585773596) (lf 42334217805837) (lf 42334217805837)) (node (lf 3959873587) (lf 1035922479140782124) (lf 3959873587) (lf 3959873587)) (node (lf 1108007568621101266) (lf 738665110377365512) (lf 1108007568621101266) (lf 1108007568621101266)) (node (lf 3293455) (lf 999903577189777470) (lf 3293455) (lf 3293455))) (node (node (lf 10182981046450943836164) (lf 116561655005256) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 35738356244535) (lf 8265060179407863906358) (lf 35738356244535) (lf 35738356244535)) (node (lf 53332690001951) (lf 8191048000041778364428) (lf 53332690001951) (lf 53332690001951)) (lf 3342663)) (node (node (lf 14966579351) (lf 8264961085922410414108) (lf 14966579351) (lf 14966579351)) (node (lf 125907840311429) (lf 918839883140268096) (lf 125907840311429) (lf 125907840311429)) (node (lf 16040911015) (lf 8191048005539336503318) (lf 16040911015) (lf 16040911015)) (lf 3219847))) (node (node (node (lf 1409359877) (lf 900819990092513334) (lf 1409359877) (lf 1409359877)) (node (lf 90673421238059478307602444) (lf 963875879145439272) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 1728595) (lf 9150593984532266614870) (lf 1728595) (lf 1728595)) (node (lf 16712130745) (lf 972868784883286054) (lf 16712130745) (lf 16712130745))) (node (node (lf 253963) (lf 14227767336) (lf 253963) (lf 253963)) (node (lf 12349374612) (lf 9150485875051465343020) (lf 12349374612) (lf 12349374612)) (node (lf 66526963769417) (lf 101164197134344) (lf 66526963769417) (lf 66526963769417)) (lf 3375389)) (node (node (lf 118208171532435) (lf 123159530176596) (lf 118208171532435) (lf 118208171532435)) (node (lf 175926223028284) (lf 8486511180285328752694) (lf 175926223028284) (lf 175926223028284)) (node (lf 53332690051161) (lf 7010555458514021908492) (lf 53332690051161) (lf 53332690051161)) (lf 3490133)) (node (node (lf 2617548835) (lf 864776896402423836) (lf 2617548835) (lf 2617548835)) (node (lf 48933166964805) (lf 1116998268757950528) (lf 48933166964805) (lf 48933166964805)) (node (lf 15235375275) (lf 82468741365782) (lf 15235375275) (lf 15235375275)) (lf 100064618266635))) (node (node (node (lf 13221666949) (lf 918839886428602432) (lf 13221666949) (lf 13221666949)) (node (lf 4228243499) (lf 1035940071326973992) (lf 4228243499) (lf 4228243499)) (node (lf 102762974726248130400632852) (lf 5460866824533992112136) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 210014103650366) (lf 882802289357127728) (lf 210014103650366) (lf 210014103650366))) (node (node (lf 1695903) (lf 125355869110316) (lf 1695903) (lf 1695903)) (node (lf 135802505339063) (lf 1116987273641672748) (lf 135802505339063) (lf 135802505339063)) (node (lf 1117012018962530504) (lf 74772159971336) (lf 1117012018962530504) (lf 1117012018962530504)) (lf 3391789)) (node (node (lf 85772310036618) (lf 126459138850916) (lf 85772310036618) (lf 85772310036618)) (node (lf 5570617411) (lf 954875276826345530) (lf 5570617411) (lf 5570617411)) (node (lf 6913040483) (lf 972854491232124940) (lf 6913040483) (lf 6913040483)) (lf 3440993)) (node (node (lf 55528357437477) (lf 9150503880653881835548) (lf 55528357437477) (lf 55528357437477)) (node (lf 1663051) (lf 9150539933640156676168) (lf 1663051) (lf 1663051)) (node (lf 1958065) (lf 8191210137324945391642) (lf 1958065) (lf 1958065)) (lf 13691314252))) (node (node (node (lf 79174032212100) (lf 963886877550231636) (lf 79174032212100) (lf 79174032212100)) (node (lf 35737416622121) (lf 7084369473998944649260) (lf 35737416622121) (lf 35737416622121)) (node (lf 990909030104334484) (lf 7969660047360073564168) (lf 990909030104334484) (lf 990909030104334484)) (node (lf 3547567) (lf 12348686406) (lf 3547567) (lf 3547567))) (node (node (lf 1204243) (lf 14362001466) (lf 1204243) (lf 1204243)) (node (lf 16711688377) (lf 7527136373262611120182) (lf 16711688377) (lf 16711688377)) (node (lf 6510321741) (lf 666609715362562060) (lf 6510321741) (lf 6510321741)) (lf 3350935)) (node (node (lf 990878240020267148) (lf 774704901707366428) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 97926681079912863791333380) (lf 123151745499194) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 13134604253569890156580) (lf 792714903646765076) (lf 13134604253569890156580) (lf 13134604253569890156580)) (lf 3285391)) (node (node (lf 88859811084653856798556166) (lf 8486511165991677591580) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 100344827939107644646129676) (lf 963882476483821644) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 2023603) (lf 101166076264484) (lf 2023603) (lf 2023603)) (lf 16643981319))))) (node (node (node (node (node (lf 155653) (lf 85765799510027) (lf 155653) (lf 155653)) (node (lf 1035923583015338118) (lf 864785690750451752) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 120960038027460) (lf 1035940071327088716) (lf 120960038027460) (lf 120960038027460)) (node (lf 991349) (lf 7969876235535350530084) (lf 991349) (lf 991349))) (node (node (lf 109960827576452) (lf 1008923970718318603) (lf 109960827576452) (lf 109960827576452)) (node (lf 11215908654132681342992) (lf 819749696221659180) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 48934106488855) (lf 7231799291609604079624) (lf 48934106488855) (lf 48934106488855)) (node (lf 3260681) (lf 122058139484240) (lf 3260681) (lf 3260681))) (node (node (lf 10403094675) (lf 16643981370) (lf 10403094675) (lf 10403094675)) (node (lf 11584834534455804051482) (lf 8412580088802280210486) (lf 11584834534455804051482) (lf 11584834534455804051482)) (node (lf 15101305045) (lf 8781316788803793485836) (lf 15101305045) (lf 15101305045)) (lf 3522881)) (node (node (lf 4228112407) (lf 7895981168451274506268) (lf 4228112407) (lf 4228112407)) (node (lf 117111747289283) (lf 1035951066443415610) (lf 117111747289283) (lf 117111747289283)) (node (lf 125909316706469) (lf 909808493555925012) (lf 125909316706469) (lf 125909316706469)) (lf 3391859))) (node (node (node (lf 1335431) (lf 9328869416) (lf 1335431) (lf 1335431)) (node (lf 11611234467) (lf 109955995090984) (lf 11611234467) (lf 11611234467)) (node (lf 16040714443) (lf 8486511196778003169364) (lf 16040714443) (lf 16040714443)) (node (lf 16712130743) (lf 972878685722574886) (lf 16712130743) (lf 16712130743))) (node (node (lf 112710479126669) (lf 10469720092) (lf 112710479126669) (lf 112710479126669)) (node (lf 1466515) (lf 7896071249239915102252) (lf 1466515) (lf 1466515)) (node (lf 1108007568553951382) (lf 747672310303211528) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 3277077) (lf 972885277557784644) (lf 3277077) (lf 3277077))) (node (node (lf 10537312389) (lf 126457259802696) (lf 10537312389) (lf 10537312389)) (node (lf 34638576148527) (lf 8412670160794827784246) (lf 34638576148527) (lf 34638576148527)) (node (lf 6376087583) (lf 828753600296828940) (lf 6376087583) (lf 6376087583)) (lf 3244363)) (node (node (lf 12953297041) (lf 900805692213379100) (lf 12953297041) (lf 12953297041)) (node (lf 8412670170696942895236) (lf 7896161332227578953792) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 1892581) (lf 8191102048734865047574) (lf 1892581) (lf 1892581)) (lf 3473789))) (node (node (node (lf 4630618117) (lf 1026920779927552054) (lf 4630618117) (lf 4630618117)) (node (lf 792728653582860428) (lf 918844280247222312) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 5839151123) (lf 1117015860944044122) (lf 5839151123) (lf 5839151123)) (node (lf 958573) (lf 855785095679164458) (lf 958573) (lf 958573))) (node (node (lf 1187975) (lf 15435874344) (lf 1187975) (lf 1187975)) (node (lf 65425170161703) (lf 8486421102795223040044) (lf 65425170161703) (lf 65425170161703)) (node (lf 136903762043093) (lf 1071957875511640072) (lf 136903762043093) (lf 136903762043093)) (lf 3162407)) (node (node (lf 963870385950048390) (lf 123159664394326) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 12953575601) (lf 918839882200645690) (lf 12953575601) (lf 12953575601)) (node (lf 1585320401457315920) (lf 101164465651724) (lf 1585320401457315920) (lf 1585320401457315920)) (lf 3277145)) (node (node (lf 11208532131) (lf 7527172387765978988572) (lf 11208532131) (lf 11208532131)) (node (lf 48933703852101) (lf 7822338331533634011208) (lf 48933703852101) (lf 48933703852101)) (node (lf 130857051963562) (lf 6272631660065350516762) (lf 130857051963562) (lf 130857051963562)) (lf 1105960))) (node (node (node (lf 319495) (lf 1008911876090232843) (lf 319495) (lf 319495)) (node (lf 11879702699) (lf 1117009263874179112) (lf 11879702699) (lf 11879702699)) (node (lf 119311307530437) (lf 7969624018563054534664) (lf 119311307530437) (lf 119311307530437)) (node (lf 2105537) (lf 972874282441506864) (lf 2105537) (lf 2105537))) (node (node (lf 3288473613) (lf 112162400469046) (lf 3288473613) (lf 3288473613)) (node (lf 135802505322663) (lf 9150611975841031946284) (lf 135802505322663) (lf 135802505322663)) (node (lf 12765570287955625001034) (lf 8191327221019652587528) (lf 12765570287955625001034) (lf 12765570287955625001034)) (lf 3309873)) (node (node (lf 85837127663780156267462668) (lf 85765799608348) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 14161633475) (lf 1035940071326974010) (lf 14161633475) (lf 14161633475)) (node (lf 15369789603) (lf 8191327223218675843084) (lf 15369789603) (lf 15369789603)) (lf 3391845)) (node (node (lf 15369281699) (lf 8486457122796149047324) (lf 15369281699) (lf 15369281699)) (node (lf 927853687049044106) (lf 1026930672914874440) (lf 927853687049044106) (lf 927853687049044106)) (node (lf 958547) (lf 7969741127546529169444) (lf 958547) (lf 958547)) (lf 14228217940)))) (node (node (node (node (lf 286731) (lf 963856091224653852) (lf 286731) (lf 286731)) (node (lf 26940786663461) (lf 1026915279751708712) (lf 26940786663461) (lf 26940786663461)) (node (lf 120960037978252) (lf 9150593979034708475980) (lf 120960037978252) (lf 120960037978252)) (node (lf 991351) (lf 8191327236412815376420) (lf 991351) (lf 991351))) (node (node (lf 352267) (lf 125351037190155) (lf 352267) (lf 352267)) (node (lf 12953460911) (lf 900814488306401324) (lf 12953460911) (lf 12953460911)) (node (lf 103367511432038939215151174) (lf 8191029983444245594120) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 3195149) (lf 882809985267433534) (lf 3195149) (lf 3195149))) (node (node (lf 12013723795) (lf 117660629778496) (lf 12013723795) (lf 12013723795)) (node (lf 4362575931) (lf 7896107283534492270646) (lf 4362575931) (lf 4362575931)) (node (lf 14832803997) (lf 8781325796003048243212) (lf 14832803997) (lf 14832803997)) (lf 3227973)) (node (node (lf 1302679) (lf 8486276978811053899804) (lf 1302679) (lf 1302679)) (node (lf 125907840344261) (lf 7527172407557188288576) (lf 125907840344261) (lf 125907840344261)) (node (lf 61029808136231) (lf 909808493958610964) (lf 61029808136231) (lf 61029808136231)) (lf 3408249))) (node (node (node (lf 1597579) (lf 819749693805658123) (lf 1597579) (lf 1597579)) (node (lf 26941055131661) (lf 6040272936) (lf 26941055131661) (lf 26941055131661)) (node (lf 53331750395977) (lf 9150621005030519259220) (lf 53331750395977) (lf 53331750395977)) (node (lf 1117028512710705334) (lf 855775193363628070) (lf 1117028512710705334) (lf 1117028512710705334))) (node (node (lf 112711552835717) (lf 136349911810076) (lf 112711552835717) (lf 112711552835717)) (node (lf 12416606357) (lf 8486367059599694495788) (lf 12416606357) (lf 12416606357)) (node (lf 66526426882133) (lf 828759097586614280) (lf 66526426882133) (lf 66526426882133)) (node (lf 3227927) (lf 999917870841004102) (lf 3227927) (lf 3227927))) (node (node (lf 954848892909928580) (lf 13690945612) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 105565935550638) (lf 8412679167994082541622) (lf 105565935550638) (lf 105565935550638)) (node (lf 123160269340878) (lf 8191102043237306908684) (lf 123160269340878) (lf 123160269340878)) (lf 3178833)) (node (node (lf 105563720745104) (lf 1008892084880883740) (lf 105563720745104) (lf 105563720745104)) (node (lf 56630687899719) (lf 8486457142587358347328) (lf 56630687899719) (lf 56630687899719)) (node (lf 2040037) (lf 101165136740374) (lf 2040037) (lf 2040037)) (lf 3383707))) (node (node (node (lf 10000343173) (lf 117653516009483) (lf 10000343173) (lf 10000343173)) (node (lf 96768634421388) (lf 1008916274136809512) (lf 96768634421388) (lf 96768634421388)) (node (lf 14430134467) (lf 8486529217773582450784) (lf 14430134467) (lf 14430134467)) (node (lf 1711431637323710524) (lf 8191327239711350259754) (lf 1711431637323710524) (lf 1711431637323710524))) (node (node (lf 1302667) (lf 105564659515436) (lf 1302667) (lf 1302667)) (node (lf 11437512784544503578646) (lf 8486457131592242069548) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 123709622493385) (lf 7969849198544423469064) (lf 123709622493385) (lf 123709622493385)) (lf 3326247)) (node (node (lf 50031738724379) (lf 15033172058) (lf 50031738724379) (lf 50031738724379)) (node (lf 17248559289) (lf 1026926274868150330) (lf 17248559289) (lf 17248559289)) (node (lf 141302345490649) (lf 7969849200743446724620) (lf 141302345490649) (lf 141302345490649)) (lf 3473755)) (node (node (lf 11476983971) (lf 9150485866255372320796) (lf 11476983971) (lf 11476983971)) (node (lf 12101460473106039095364) (lf 8486421118188385828936) (lf 12101460473106039095364) (lf 12101460473106039095364)) (node (lf 1957999) (lf 828755800259641370) (lf 1957999) (lf 1957999)) (lf 1105978))) (node (node (node (lf 1368199) (lf 109960223211592) (lf 1368199) (lf 1368199)) (node (lf 11745452199) (lf 123151745499176) (lf 11745452199) (lf 11745452199)) (node (lf 121510599237829) (lf 6493920521460625080328) (lf 121510599237829) (lf 121510599237829)) (node (lf 3195139) (lf 104465953243198) (lf 3195139) (lf 3195139))) (node (node (lf 5436219409) (lf 125356540198966) (lf 5436219409) (lf 5436219409)) (node (lf 9076653869361651925142) (lf 954863182198292534) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 12765570287405265141786) (lf 6051198665889813790732) (lf 12765570287405265141786) (lf 12765570287405265141786)) (lf 3424567)) (node (node (lf 14832345243) (lf 954848888546983964) (lf 14832345243) (lf 14832345243)) (node (lf 42336097181763) (lf 1008922871206674490) (lf 42336097181763) (lf 42336097181763)) (node (lf 1859779) (lf 675621313334919188) (lf 1859779) (lf 1859779)) (lf 3539301)) (node (node (lf 15369281669) (lf 8486466129995403804700) (lf 15369281669) (lf 15369281669)) (node (lf 59928551710789) (lf 9150611991234194735176) (lf 59928551710789) (lf 59928551710789)) (node (lf 974899) (lf 7969759141945038684196) (lf 974899) (lf 974899)) (lf 15033171979)))) (node (node (node (node (lf 548899) (lf 1026906486276390940) (lf 548899) (lf 548899)) (node (lf 1333091880732508196) (lf 900819985864507432) (lf 1333091880732508196) (lf 1333091880732508196)) (node (lf 6376005711) (lf 963886874530332756) (lf 6376005711) (lf 6376005711)) (node (lf 974951) (lf 828759099599880230) (lf 974951) (lf 974951))) (node (node (lf 1400971) (lf 10469310492) (lf 1400971) (lf 1400971)) (node (lf 12953460881) (lf 94564040261676) (lf 12953460881) (lf 12953460881)) (node (lf 135804250415255) (lf 6125057697579801018376) (lf 135804250415255) (lf 135804250415255)) (node (lf 3211535) (lf 972881979022819390) (lf 3211535) (lf 3211535))) (node (node (lf 7748434236364146507923) (lf 126456722931776) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 4362575901) (lf 7822338321638029361206) (lf 4362575901) (lf 4362575901)) (node (lf 53332690034775) (lf 828747003226963980) (lf 53332690034775) (lf 53332690034775)) (lf 3227975)) (node (node (lf 12819095707) (lf 7527091322972686172188) (lf 12819095707) (lf 12819095707)) (node (lf 125907571875973) (lf 9150485886046581620800) (lf 125907571875973) (lf 125907571875973)) (node (lf 16040911075) (lf 6051225692985136201750) (lf 16040911075) (lf 16040911075)) (lf 3506553))) (node (node (node (lf 7158066364012550996100) (lf 100059450884103) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 90673421238059478307651620) (lf 900825483422728232) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 12396576851988690042896) (lf 1117010363385856086) (lf 12396576851988690042896) (lf 12396576851988690042896)) (node (lf 1693419988264583256) (lf 7969876236634862157862) (lf 1693419988264583256) (lf 1693419988264583256))) (node (node (lf 7527046280383705464964) (lf 12885426216) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 12349489300) (lf 8265042159511796252716) (lf 12349489300) (lf 12349489300)) (node (lf 53332287332425) (lf 7969786148149640167432) (lf 53332287332425) (lf 53332287332425)) (lf 3162395)) (node (node (lf 10256777044238822162438) (lf 136353133035596) (lf 10256777044238822162438) (lf 10256777044238822162438)) (node (lf 105015575691422) (lf 1026920777310224438) (lf 105015575691422) (lf 105015575691422)) (node (lf 1008928926440472734) (lf 7969759128750899150860) (lf 1008928926440472734) (lf 1008928926440472734)) (lf 3375445)) (node (node (lf 123158188507280) (lf 7379562406379015110684) (lf 123158188507280) (lf 123158188507280)) (node (lf 98531217821735768159698950) (lf 1008911876090445888) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 136354878750920) (lf 882787995034877974) (lf 136354878750920) (lf 136354878750920)) (lf 3539327))) (node (node (node (lf 11074117765) (lf 136348770959418) (lf 11074117765) (lf 11074117765)) (node (lf 4228259887) (lf 112156226453544) (lf 4228259887) (lf 4228259887)) (node (lf 46734814781461) (lf 666607519493423112) (lf 46734814781461) (lf 46734814781461)) (node (lf 210014640652382) (lf 972878686393663536) (lf 210014640652382) (lf 210014640652382))) (node (node (lf 1433735) (lf 117659287601196) (lf 1433735) (lf 1433735)) (node (lf 101717107957911) (lf 8412679162496524402732) (lf 101717107957911) (lf 101717107957911)) (node (lf 9150593986187843240136) (lf 7969876220142187741192) (lf 9150593986187843240136) (lf 9150593986187843240136)) (lf 3244331)) (node (node (lf 85232590957989897410068490) (lf 125359358771296) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 4765294659) (lf 109957203165242) (lf 4765294659) (lf 4765294659)) (node (lf 17248821465) (lf 8191237151226128269324) (lf 17248821465) (lf 17248821465)) (lf 3342687)) (node (node (lf 15235113123) (lf 8265060165114212745244) (lf 15235113123) (lf 15235113123)) (node (lf 13490495625) (lf 8265096218100487585864) (lf 13490495625) (lf 13490495625)) (node (lf 1958095) (lf 101165405175834) (lf 1958095) (lf 1958095)) (lf 12885426187))) (node (node (node (lf 9740205138888510980100) (lf 1117002667811340360) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 16040452263) (lf 1117015860944044072) (lf 16040452263) (lf 16040452263)) (node (lf 990910679573217476) (lf 666607516339306504) (lf 990910679573217476) (lf 990910679573217476)) (node (lf 3318163) (lf 909834889216999492) (lf 3318163) (lf 3318163))) (node (node (lf 1187977) (lf 13422362682) (lf 1187977) (lf 1187977)) (node (lf 12953526455) (lf 1035927976698921014) (lf 12953526455) (lf 12953526455)) (node (lf 6241869901) (lf 828743704692031500) (lf 6241869901) (lf 6241869901)) (lf 3506491)) (node (node (lf 14832345237) (lf 1035913683047612444) (lf 14832345237) (lf 14832345237)) (node (lf 55531042054213) (lf 1008923970718318650) (lf 55531042054213) (lf 55531042054213)) (node (lf 59930162274341) (lf 747678906701889556) (lf 59930162274341) (lf 59930162274341)) (lf 3539303)) (node (node (lf 56628540153895) (lf 1035913683048022044) (lf 56628540153895) (lf 56628540153895)) (node (lf 51132458639373) (lf 8412670172889455689804) (lf 51132458639373) (lf 51132458639373)) (node (lf 13651122103079349665842) (lf 7969786163542802956324) (lf 13651122103079349665842) (lf 13651122103079349665842)) (lf 15301959780)))) (node (node (node (node (lf 1204357) (lf 3892641803) (lf 1204357) (lf 1204357)) (node (lf 10994466657705893576714) (lf 1008906378532012072) (lf 10994466657705893576714) (lf 10994466657705893576714)) (node (lf 6375989319) (lf 1026937269984641108) (lf 6375989319) (lf 6375989319)) (node (lf 7986798647) (lf 882806693175001126) (lf 7986798647) (lf 7986798647))) (node (node (lf 80999653353768227677749252) (lf 109961632350236) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 3691405331) (lf 1116987273641410604) (lf 3691405331) (lf 3691405331)) (node (lf 999917878962176150) (lf 7969732104954111623176) (lf 999917878962176150) (lf 999917878962176150)) (node (lf 3326223) (lf 8191327250706466537534) (lf 3326223) (lf 3326223))) (node (node (lf 1243039678052057092) (lf 117661166649416) (lf 1243039678052057092) (lf 1243039678052057092)) (node (lf 4362592315) (lf 8412634131997808754742) (lf 4362592315) (lf 4362592315)) (node (lf 6510338127) (lf 8781343810401557757964) (lf 6510338127) (lf 6510338127)) (lf 3457353)) (node (node (lf 14966841503) (lf 8412535038512355262492) (lf 14966841503) (lf 14966841503)) (node (lf 125908377182341) (lf 8265060184905422045248) (lf 125908377182341) (lf 125908377182341)) (node (lf 16577781927) (lf 6272631657866327261206) (lf 16577781927) (lf 16577781927)) (lf 3375485))) (node (node (node (lf 2483101701) (lf 963870384875814966) (lf 2483101701) (lf 2483101701)) (node (lf 97318390292645) (lf 105559156588584) (lf 97318390292645) (lf 97318390292645)) (node (lf 5839167571) (lf 8486529212276024311894) (lf 5839167571) (lf 5839167571)) (node (lf 17249018073) (lf 999890383050162214) (lf 17249018073) (lf 17249018073))) (node (node (lf 385035) (lf 14362001448) (lf 385035) (lf 385035)) (node (lf 1499191) (lf 7822338316140471222316) (lf 1499191) (lf 1499191)) (node (lf 12691792317210438565960) (lf 909828288926007304) (lf 12691792317210438565960) (lf 12691792317210438565960)) (lf 3391773)) (node (node (lf 118209782145171) (lf 125358553464916) (lf 118209782145171) (lf 118209782145171)) (node (lf 175926223028272) (lf 9150593966940080570422) (lf 175926223028272) (lf 175926223028272)) (node (lf 53332690018385) (lf 7969786150348663422988) (lf 53332690018385) (lf 53332690018385)) (lf 3359063)) (node (node (lf 2885984291) (lf 8265006121918684200988) (lf 2885984291) (lf 2885984291)) (node (lf 40136939708425) (lf 8412724209487914467392) (lf 40136939708425) (lf 40136939708425)) (node (lf 15973761226) (lf 972859988790263830) (lf 15973761226) (lf 15973761226)) (lf 112159246352395))) (node (node (node (lf 13221798021) (lf 954868679756480523) (lf 13221798021) (lf 13221798021)) (node (lf 7449468971) (lf 1117004865827602472) (lf 7449468971) (lf 7449468971)) (node (lf 102762974708232082422267924) (lf 828739306377019400) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (node (lf 2105593) (lf 7969876242132420296752) (lf 2105593) (lf 2105593))) (node (node (lf 1695919) (lf 136350985551916) (lf 1695919) (lf 1695919)) (node (lf 101717107859607) (lf 8412724198492798189612) (lf 101717107859607) (lf 101717107859607)) (node (lf 1117015867454570696) (lf 972852292208869384) (lf 1117015867454570696) (lf 1117015867454570696)) (lf 3457325)) (node (node (lf 86871821664394) (lf 136354743648356) (lf 86871821664394) (lf 86871821664394)) (node (lf 6644359235) (lf 963882476215304250) (lf 6644359235) (lf 6644359235)) (node (lf 6778806339) (lf 999876089399001100) (lf 6778806339) (lf 6778806339)) (lf 3490145)) (node (node (lf 10773096719422698307588) (lf 7896161312436369653788) (lf 10773096719422698307588) (lf 10773096719422698307588)) (node (lf 12175202411205714526218) (lf 963880277460566088) (lf 12175202411205714526218) (lf 12175202411205714526218)) (node (lf 17248936113) (lf 882790194058133530) (lf 17248936113) (lf 17248936113)) (lf 13690830859))) (node (node (node (lf 900799099506311300) (lf 116554273030155) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 35737416605737) (lf 7379517379178834346028) (lf 35737416605737) (lf 35737416605737)) (node (lf 990910679573102740) (lf 8191020976244990836744) (lf 990910679573102740) (lf 990910679573102740)) (node (lf 3383707) (lf 118759604551750) (lf 3383707) (lf 3383707))) (node (node (lf 1543675923) (lf 737338) (lf 1543675923) (lf 1543675923)) (node (lf 136352328261814) (lf 7822284278442500816950) (lf 136352328261814) (lf 136352328261814)) (node (lf 6510321693) (lf 7453151215494289850380) (lf 6510321693) (lf 6510321693)) (lf 3375425)) (node (node (lf 1302559) (lf 7084324429206577840156) (lf 1302559) (lf 1302559)) (node (lf 97926681115943860034904068) (lf 125351037190202) (lf 97926681115943860034904068) (lf 97926681115943860034904068)) (node (lf 107598678076771388835266596) (lf 101165002440724) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (lf 3309935)) (node (node (lf 88859811120685952419553286) (lf 9150593952646429409308) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 121509793849541) (lf 8265105227498765598796) (lf 121509793849541) (lf 121509793849541)) (node (lf 1859795) (lf 855774093852000292) (lf 1859795) (lf 1859795)) (lf 16644104312))))) (node (node (node (node (node (lf 286725) (lf 864776894657298443) (lf 286725) (lf 286725)) (node (lf 1035927981061849222) (lf 900814488306286632) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 112713499443340) (lf 1117004865827717196) (lf 112713499443340) (lf 112713499443340)) (node (lf 958565) (lf 90165322760228) (lf 958565) (lf 958565))) (node (node (lf 1138699) (lf 1035945571099918422) (lf 1138699) (lf 1138699)) (node (lf 11215908654132681310224) (lf 8264961094718503436332) (lf 11215908654132681310224) (lf 11215908654132681310224)) (node (lf 52232641470535) (lf 675614715594063880) (lf 52232641470535) (lf 52232641470535)) (node (lf 3293449) (lf 130854232637520) (lf 3293449) (lf 3293449))) (node (node (lf 12013707411) (lf 109964048269376) (lf 12013707411) (lf 12013707411)) (node (lf 11584834534455803985946) (lf 8486367065097252634678) (lf 11584834534455803985946) (lf 11584834534455803985946)) (node (lf 15101305037) (lf 6272568601973985820684) (lf 15101305037) (lf 15101305037)) (lf 3547567)) (node (node (lf 6375596055) (lf 774704903854850076) (lf 6375596055) (lf 6375596055)) (node (lf 125907840311491) (lf 1117015860944044090) (lf 125907840311491) (lf 125907840311491)) (node (lf 15369543845) (lf 81369229738004) (lf 15369543845) (lf 15369543845)) (lf 3506547))) (node (node (node (lf 1597575) (lf 123154362794024) (lf 1597575) (lf 1597575)) (node (lf 783720904639398026) (lf 112155286781992) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 16040845519) (lf 9150593983432754987092) (lf 16040845519) (lf 16040845519)) (node (lf 16577781975) (lf 999900283486847014) (lf 16577781975) (lf 16577781975))) (node (node (lf 112711552868493) (lf 123155772080156) (lf 112711552868493) (lf 112711552868493)) (node (lf 12282388643) (lf 864785692495446060) (lf 12282388643) (lf 12282388643)) (node (lf 1777753) (lf 7969741112153366380552) (lf 1777753) (lf 1777753)) (node (lf 3326229) (lf 999906875724660804) (lf 3326229) (lf 3326229))) (node (node (lf 117108525670533) (lf 136352864600136) (lf 117108525670533) (lf 117108525670533)) (node (lf 4228341815) (lf 8486457137089800208438) (lf 4228341815) (lf 4228341815)) (node (lf 105784551419033653416149022) (lf 747674508655378444) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (lf 3342667)) (node (node (lf 15100780689) (lf 918820090991296540) (lf 15100780689) (lf 15100780689)) (node (lf 8412670172895966150788) (lf 954868680159297600) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 2040039) (lf 792716002487304214) (lf 2040039) (lf 2040039)) (lf 3506557))) (node (node (node (lf 2483200005) (lf 1035927978913873974) (lf 2483200005) (lf 2483200005)) (node (lf 96768634470564) (lf 954873077803057192) (lf 96768634470564) (lf 96768634470564)) (node (lf 14430150867) (lf 1035953265466703962) (lf 14430150867) (lf 14430150867)) (node (lf 893021) (lf 101166478917674) (lf 893021) (lf 893021))) (node (node (lf 1302673) (lf 16643981352) (lf 1302673) (lf 1302673)) (node (lf 65424633159703) (lf 9150503889449974857772) (lf 65424633159703) (lf 65424633159703)) (node (lf 123709622509769) (lf 7231979435594699227144) (lf 123709622509769) (lf 123709622509769)) (lf 3227943)) (node (node (lf 963870386419851398) (lf 125358687682646) (lf 963870386419851398) (lf 963870386419851398)) (node (lf 17248559295) (lf 954868679756480570) (lf 17248559295) (lf 17248559295)) (node (lf 1585320401323098192) (lf 999900281742016524) (lf 1585320401323098192) (lf 1585320401323098192)) (lf 3359067)) (node (node (lf 11476967587) (lf 7822320292945868685340) (lf 11476967587) (lf 11476967587)) (node (lf 44535120437257) (lf 918844281186779208) (lf 44535120437257) (lf 44535120437257)) (node (lf 7315693645) (lf 6493992588950267789338) (lf 7315693645) (lf 7315693645)) (lf 1138728))) (node (node (node (lf 581639) (lf 1026926274868150283) (lf 581639) (lf 581639)) (node (lf 11879702695) (lf 117653784674344) (lf 11879702695) (lf 11879702695)) (node (lf 121510330785989) (lf 5534689829625983565832) (lf 121510330785989) (lf 121510330785989)) (node (lf 17248821441) (lf 8191327243009885143088) (lf 17248821441) (lf 17248821441))) (node (node (lf 5435957261) (lf 116560447045686) (lf 5435957261) (lf 5435957261)) (node (lf 135802505322647) (lf 864791188308705334) (lf 135802505322647) (lf 135802505322647)) (node (lf 12765570287955625000986) (lf 8781650052977196253192) (lf 12765570287955625000986) (lf 12765570287955625000986)) (lf 3326257)) (node (node (lf 10478164998020038557708) (lf 864776894657396764) (lf 10478164998020038557708) (lf 10478164998020038557708)) (node (lf 15235375299) (lf 1117004865827602490) (lf 15235375299) (lf 15235375299)) (node (lf 1892579) (lf 8781623033578455236620) (lf 1892579) (lf 1892579)) (lf 3424613)) (node (node (lf 11611185285) (lf 9150539909450900865052) (lf 11611185285) (lf 11611185285)) (node (lf 1679437) (lf 1117002666804461640) (lf 1679437) (lf 1679437)) (node (lf 958515) (lf 6494019616045590200356) (lf 958515) (lf 958515)) (lf 14362402902)))) (node (node (node (node (lf 548875) (lf 85767946993675) (lf 548875) (lf 548875)) (node (lf 22542605918217) (lf 1116987273641295912) (lf 22542605918217) (lf 22542605918217)) (node (lf 1695823) (lf 8486529206778466173004) (lf 1695823) (lf 1695823)) (node (lf 8121147495) (lf 8781623046772594769956) (lf 8121147495) (lf 8121147495))) (node (node (lf 614411) (lf 125353654517850) (lf 614411) (lf 614411)) (node (lf 106114751766673) (lf 918828887084318764) (lf 106114751766673) (lf 106114751766673)) (node (lf 122610110882003) (lf 693629114103578632) (lf 122610110882003) (lf 122610110882003)) (node (lf 3244301) (lf 882809985938522174) (lf 3244301) (lf 3244301))) (node (node (lf 14161207443) (lf 12885639232) (lf 14161207443) (lf 14161207443)) (node (lf 4094124077) (lf 900819987072614454) (lf 4094124077) (lf 4094124077)) (node (lf 14832738461) (lf 6051225687487578062860) (lf 14832738461) (lf 14832738461)) (lf 3342661)) (node (node (lf 1564831) (lf 9150359765465805717532) (lf 1564831) (lf 1564831)) (node (lf 112713432342661) (lf 7822320312737077985344) (lf 112713432342661) (lf 112713432342661)) (node (lf 13208400242012121219142) (lf 972858889278717972) (lf 13208400242012121219142) (lf 13208400242012121219142)) (lf 3424633))) (node (node (node (lf 1335443) (lf 94561892663303) (lf 1335443) (lf 1335443)) (node (lf 24741897609229) (lf 123151745237032) (lf 24741897609229) (lf 24741897609229)) (node (lf 53331750395921) (lf 1008923970718351446) (lf 53331750395921) (lf 53331750395921)) (node (lf 2039929) (lf 8191210143922015158310) (lf 2039929) (lf 2039929))) (node (node (lf 112711552966797) (lf 11543085096) (lf 112711552966797) (lf 112711552966797)) (node (lf 12013838485) (lf 9150449846254446313516) (lf 12013838485) (lf 12013838485)) (node (lf 53332287348809) (lf 7231916385199915925512) (lf 53332287348809) (lf 53332287348809)) (node (lf 3277079) (lf 999917870841004112) (lf 3277079) (lf 3277079))) (node (node (lf 1237015) (lf 123158993305676) (lf 1237015) (lf 1237015)) (node (lf 105565935550622) (lf 8486466144289054965814) (lf 105565935550622) (lf 105565935550622)) (node (lf 1008928926440472734) (lf 828755799320117260) (lf 1008928926440472734) (lf 1008928926440472734)) (lf 3211601)) (node (node (lf 123155906789520) (lf 1026906483658801180) (lf 123155906789520) (lf 123155906789520)) (node (lf 98530627489893313900199942) (lf 9150539929242110165056) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 1876169) (lf 855766397270605846) (lf 1876169) (lf 1876169)) (lf 3408255))) (node (node (node (lf 11074084997) (lf 6040272907) (lf 11074084997) (lf 11074084997)) (node (lf 1433647) (lf 1026930672914726952) (lf 1433647) (lf 1433647)) (node (lf 14430134419) (lf 9150612004428334268512) (lf 14430134419) (lf 14430134419)) (node (lf 2105565) (lf 855785096081817648) (lf 2105565) (lf 2105565))) (node (node (lf 1433739) (lf 109962706092076) (lf 1433739) (lf 1433739)) (node (lf 11437512784544503480342) (lf 9150539918246993887276) (lf 11437512784544503480342) (lf 11437512784544503480342)) (node (lf 136904298930389) (lf 8191210127429340741640) (lf 136904298930389) (lf 136904298930389)) (lf 3457321)) (node (node (lf 50031738740763) (lf 15301640282) (lf 50031738740763) (lf 50031738740763)) (node (lf 17248559281) (lf 1035933474257109050) (lf 17248559281) (lf 17248559281)) (node (lf 15101321433) (lf 8191210129628363997196) (lf 15101321433) (lf 15101321433)) (lf 3490139)) (node (node (lf 12013854883) (lf 7822338307344378200092) (lf 12013854883) (lf 12013854883)) (node (lf 12101460473106039078920) (lf 9150503904843137646664) (lf 12101460473106039078920) (lf 12101460473106039078920)) (node (lf 7449927727) (lf 7010528444612839030810) (lf 7449927727) (lf 7449927727)) (lf 475147))) (node (node (node (lf 1122313) (lf 109957203165195) (lf 1122313) (lf 1122313)) (node (lf 12819226795) (lf 125351037190184) (lf 12819226795) (lf 12819226795)) (node (lf 121510599237781) (lf 828743704423596040) (lf 121510599237781) (lf 121510599237781)) (node (lf 3227907) (lf 104465953325118) (lf 3227907) (lf 3227907))) (node (node (lf 9731940489) (lf 126456051843126) (lf 9731940489) (lf 9731940489)) (node (lf 9076626847213796245654) (lf 100061598400566) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 1810525) (lf 6124985642184786214924) (lf 1810525) (lf 1810525)) (lf 3522871)) (node (node (lf 86322065875085) (lf 85767947091996) (lf 86322065875085) (lf 86322065875085)) (node (lf 55530505150531) (lf 1026937269984591930) (lf 55530505150531) (lf 55530505150531)) (node (lf 1859747) (lf 738671707447132180) (lf 1859747) (lf 1859747)) (lf 3359079)) (node (node (lf 1026915284114751620) (lf 9150548916650155622428) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 42336231399437) (lf 7896161338824648720460) (lf 42336231399437) (lf 42336231399437)) (node (lf 811091) (lf 828759099465662500) (lf 811091) (lf 811091)) (lf 15033524320)))) (node (node (node (node (lf 77978150488493595035746308) (lf 94567328481320) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 1333088032240467976) (lf 918834384642424872) (lf 1333088032240467976) (lf 1333088032240467976)) (node (lf 7449747535) (lf 8265105231896812109908) (lf 7449747535) (lf 7449747535)) (node (lf 974935) (lf 792724798580326438) (lf 974935) (lf 974935))) (node (node (lf 1663115) (lf 94568469331996) (lf 1663115) (lf 1663115)) (node (lf 864788446912544912) (lf 1008900880973905964) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 122609976631447) (lf 6272631650169745866760) (lf 122609976631447) (lf 122609976631447)) (node (lf 3244303) (lf 999903577189695550) (lf 3244303) (lf 3244303))) (node (node (lf 1220629) (lf 136352327729216) (lf 1220629) (lf 1220629)) (node (lf 4094009373) (lf 7896125297933001785398) (lf 4094009373) (lf 4094009373)) (node (lf 6510338139) (lf 7010456379322219577356) (lf 6510338139) (lf 6510338139)) (lf 3260743)) (node (node (lf 14966579355) (lf 7822239228152575868956) (lf 14966579355) (lf 14966579355)) (node (lf 125908377247941) (lf 7822338327135587500096) (lf 125908377247941) (lf 125908377247941)) (node (lf 15504007335) (lf 6272586621870053474326) (lf 15504007335) (lf 15504007335)) (lf 3539321))) (node (node (node (lf 1089541) (lf 100059450884107) (lf 1089541) (lf 1089541)) (node (lf 90673421238059478307651596) (lf 918839882200645672) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 12396644407632502292496) (lf 8412724221582542372950) (lf 12396644407632502292496) (lf 12396644407632502292496)) (node (lf 206716307144792) (lf 909818389160575014) (lf 206716307144792) (lf 206716307144792))) (node (node (lf 7527046286980775231620) (lf 13422362664) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 101167016476820) (lf 8412616112101741101100) (lf 101167016476820) (lf 101167016476820)) (node (lf 66526963769429) (lf 855785093397463048) (lf 66526963769429) (lf 66526963769429)) (lf 3195163)) (node (node (lf 10256777044239291965446) (lf 117661971955796) (lf 10256777044239291965446) (lf 10256777044239291965446)) (node (lf 1581121) (lf 1116992771199811638) (lf 1581121) (lf 1581121)) (node (lf 122609909481630) (lf 8191120057635816423436) (lf 122609909481630) (lf 122609909481630)) (lf 3391829)) (node (node (lf 123158188490896) (lf 7527136358968959959068) (lf 123158188490896) (lf 123158188490896)) (node (lf 1646665) (lf 1026926274868363328) (lf 1646665) (lf 1646665)) (node (lf 16040878251) (lf 882787995705966614) (lf 16040878251) (lf 16040878251)) (lf 1105931))) (node (node (node (lf 13221601413) (lf 918839882200645639) (lf 13221601413) (lf 13221601413)) (node (lf 7449485359) (lf 1008918473160097832) (lf 7449485359) (lf 7449485359)) (node (lf 48933972254741) (lf 666609718516678668) (lf 48933972254741) (lf 48933972254741)) (node (lf 210014640652350) (lf 855780690921766960) (lf 210014640652350) (lf 210014640652350))) (node (node (lf 1695879) (lf 11543461932) (lf 1695879) (lf 1695879)) (node (lf 105015777091751) (lf 1008900880974168108) (lf 105015777091751) (lf 105015777091751)) (node (lf 1008925627905638600) (lf 8191237149027105013768) (lf 1008925627905638600) (lf 1008925627905638600)) (lf 3260715)) (node (node (lf 711654513434574986) (lf 126458870415456) (lf 711654513434574986) (lf 711654513434574986)) (node (lf 5033730115) (lf 1008916274136809530) (lf 5033730115) (lf 5033730115)) (node (lf 1153045214564942040) (lf 909804095509413900) (lf 1153045214564942040) (lf 1153045214564942040)) (lf 3375457)) (node (node (lf 1351717) (lf 8412634117704157593628) (lf 1351717) (lf 1351717)) (node (lf 14564270217) (lf 8412670170690432434248) (lf 14564270217) (lf 14564270217)) (node (lf 1958063) (lf 999900282681540634) (lf 1958063) (lf 1958063)) (lf 13422878792))) (node (node (node (lf 79791760605864921497911300) (lf 112156226453511) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 16040583343) (lf 1117019159478976552) (lf 16040583343) (lf 16040583343)) (node (lf 990910679573217428) (lf 7453151213295266594824) (lf 990910679573217428) (lf 990910679573217428)) (node (lf 3350935) (lf 107764488208452) (lf 3350935) (lf 3350935))) (node (node (lf 11879456905) (lf 13690830906) (lf 11879456905) (lf 11879456905)) (node (lf 16711622839) (lf 1116992771199549494) (lf 16711622839) (lf 16711622839)) (node (lf 6241869853) (lf 7010429357724455305228) (lf 6241869853) (lf 6241869853)) (lf 3522875)) (node (node (lf 14832345229) (lf 1116978477548240924) (lf 14832345229) (lf 14832345229)) (node (lf 55531042086981) (lf 1026938369496236090) (lf 55531042086981) (lf 55531042086981)) (node (lf 13134604257418382426180) (lf 747678907372978196) (lf 13134604257418382426180) (lf 13134604257418382426180)) (lf 3162479)) (node (node (lf 56628540137507) (lf 1116978477548650524) (lf 56628540137507) (lf 56628540137507)) (node (lf 59928551661581) (lf 8486457149184428113996) (lf 59928551661581) (lf 59928551661581)) (node (lf 2023651) (lf 855785095276511268) (lf 2023651) (lf 2023651)) (lf 15436144742)))) (node (node (node (node (lf 1335429) (lf 109960223064104) (lf 1335429) (lf 1335429)) (node (lf 10994520702001000833034) (lf 1026920777309929512) (lf 10994520702001000833034) (lf 10994520702001000833034)) (node (lf 7449731143) (lf 1035944469373599828) (lf 7449731143) (lf 7449731143)) (node (lf 7986667575) (lf 101166210400294) (lf 7986667575) (lf 7986667575))) (node (node (lf 81000833945388945089052676) (lf 112160655638556) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 3959840803) (lf 7379562415175108132908) (lf 3959840803) (lf 3959840803)) (node (lf 9076798002144061571222) (lf 828753600028393480) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 3178773) (lf 107757508804676) (lf 3178773) (lf 3178773))) (node (node (lf 10537312403) (lf 13422510152) (lf 10537312403) (lf 10537312403)) (node (lf 4362592311) (lf 9150503894947532996662) (lf 4362592311) (lf 4362592311)) (node (lf 6510338079) (lf 7010501415318493364236) (lf 6510338079) (lf 6510338079)) (lf 3490121)) (node (node (lf 12953313437) (lf 8486322014807327686684) (lf 12953313437) (lf 12953313437)) (node (lf 8412670172896167502018) (lf 8412634137495366893632) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 131407143526567) (lf 738672806958759958) (lf 131407143526567) (lf 131407143526567)) (lf 3391869))) (node (node (node (lf 4630585349) (lf 100061598367755) (lf 4630585349) (lf 4630585349)) (node (lf 97318390292621) (lf 1008911876090232872) (lf 97318390292621) (lf 97318390292621)) (node (lf 6107603027) (lf 9150611998930776129622) (lf 6107603027) (lf 6107603027)) (node (lf 141303956054201) (lf 972868784883367974) (lf 141303956054201) (lf 141303956054201))) (node (node (lf 647199) (lf 737320) (lf 647199) (lf 647199)) (node (lf 34638307680295) (lf 7896125292435443646508) (lf 34638307680295) (lf 34638307680295)) (node (lf 12691900407449987498056) (lf 101164197216264) (lf 12691900407449987498056) (lf 12691900407449987498056)) (lf 3522845)) (node (node (lf 118209782210711) (lf 126458065109076) (lf 118209782210711) (lf 118209782210711)) (node (lf 175926223011888) (lf 8486529194683838267446) (lf 175926223011888) (lf 175926223011888)) (node (lf 12986944728738600517712) (lf 855785093665898508) (lf 12986944728738600517712) (lf 12986944728738600517712)) (lf 3490135)) (node (node (lf 2886000675) (lf 8412580074508629049372) (lf 2886000675) (lf 2886000675)) (node (lf 48933703852103) (lf 8486511185782886891584) (lf 48933703852103) (lf 48933703852103)) (node (lf 15973761194) (lf 972859988790345750) (lf 15973761194) (lf 15973761194)) (lf 117656804573195))) (node (node (node (lf 1105927) (lf 963875879145439243) (lf 1105927) (lf 1105927)) (node (lf 4228243495) (lf 116554273030184) (lf 4228243495) (lf 4228243495)) (node (lf 102762974726246480931749908) (lf 7231754255613330292744) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 17249018081) (lf 96762392526896) (lf 17249018081) (lf 17249018081))) (node (node (lf 7600842271574581133446) (lf 12214288438) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 135802102669479) (lf 8486511174787770613804) (lf 135802102669479) (lf 135802102669479)) (node (lf 1117015867454554312) (lf 999873890375745544) (lf 1117015867454554312) (lf 1117015867454554312)) (lf 3178801)) (node (node (lf 1286173) (lf 136354877866086) (lf 1286173) (lf 1286173)) (node (lf 13624713411) (lf 112156226453562) (lf 13624713411) (lf 13624713411)) (node (lf 15504023779) (lf 1071933684510670860) (lf 15504023779) (lf 15504023779)) (lf 3514795)) (node (node (lf 88255274378863047984037892) (lf 954848888949997596) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 12175256455500754599946) (lf 8265105225299742343240) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 2105521) (lf 6272640672762163413028) (lf 2105521) (lf 2105521)) (lf 13691347020))) (node (node (node (lf 900799099506311300) (lf 1008922874092453972) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 35737416572945) (lf 7527091331768779194412) (lf 35737416572945) (lf 35737416572945)) (node (lf 1761367) (lf 8781316786604770230280) (lf 1761367) (lf 1761367)) (node (lf 3178761) (lf 122058139484230) (lf 3178761) (lf 3178761))) (node (node (lf 1812111379) (lf 15033172026) (lf 1812111379) (lf 1812111379)) (node (lf 34638710399003) (lf 7896071254737473241142) (lf 34638710399003) (lf 34638710399003)) (node (lf 6241820749) (lf 666609716033650700) (lf 6241820749) (lf 6241820749)) (lf 3408193)) (node (node (lf 2080595991) (lf 7379472334386467536924) (lf 2080595991) (lf 2080595991)) (node (lf 112713432342723) (lf 126450683035706) (lf 112713432342723) (lf 112713432342723)) (node (lf 13134604257418382180388) (lf 101165002522644) (lf 13134604257418382180388) (lf 13134604257418382180388)) (lf 3342703)) (node (node (lf 88859811120685952352403462) (lf 8486529180390187106332) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 112713566560397) (lf 8412679180088710447180) (lf 112713566560397) (lf 112713566560397)) (node (lf 1859763) (lf 7969849213937586257956) (lf 1859763) (lf 1859763)) (lf 16643981323))))))
set_option maxRecDepth 524288 in
private def p29775 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x19fa349c0c11fe21a4a33ac061011e19d47f0500f82be06b27abc0611ead403623f8536a0170d240da50098c0a0cba0fec1fd0181401e38987238f361c8a802c29301bd400e07c81aea00301848004f8981823e24099500180ea00241d74fff80da099c06f4ffd878e10ca7fdc18101163fea358c2c30d613fee0808ff985863e7a7fbc3e708693fd601c80a09eaf08447ab4fe1882201841ac8fe09fe701847f0c3c107613d5e7f08f568d2f1a5c0604ff18f321cb421a4fef8cee02727f6c0f101bd1a5e34b868300ed1a7634e80c09fd711c426f4fe98d061cc2338c0610ce13f9e1c385889fcb1a4c0604fe384520a0a7aecf5d03f53f8678482869f2304a423d47858f421e142fa4f69863a28427a9c31d11bd1b8e030820f007a01ca365c6830dc51b167a980788d63018435887530d9607e400880071ed11ac603086870d623e420fec6c503f93f7e19388489fbb08a414b4f73802e03047b9866c9fb71cb421c470d8f121c3238dc6fb0e3519de33b80c08d2b1a540604f75860203047ba81509fb33ef419f4f7d838a3df27ebc06101c6027403a8fd58d061a3a7e9c1010261086e180821a9fa313c4220851509cd3d2e0368f4a9f9f065413483309f9b3ebc10a86cf0f253ebe3028fae9f970c4c13e833e9f930c3418e83389f8f1ebc379c7a10de51b5e3bd86d69f8b065413983309f8701a40268f449f831ccc37d86909f0f024407982431f0d3efe0278ee69f7b1e3c3804fbb83ae0ae27dcc26704053ede3198fb58c9a1e343d0879e8d9f1e043674fb3818e034c7c646798cf21cea7a5c2671e953ec678985409f5f18343194fad8f5e1d263d087488f1f1e443c7469b8d36030231ac6050c1a18d421f84f30f1a116c39bc7a10e6d3eae30b85190cb13ea60ca833482bb064c0ae4fa785360c9c1824f5181e23d42350c6a10f361a027d2c4270a653d7e03581991ebd3e8e10e86d381823dcc36946d18f321b42040c04f01013e860df858d03fd1b1e3c486c68d071e243414f9980ca08447cc407b81de01ea7cfc06301823e2409c46f18f5a1bc27cec0db06691b8636986e105053e6e026807c9f3300ec039468d8f361a3236fc6df05053b4e32c87ab8c9a3b4c3d54f959d821d8a7c3c05501613e063cd86d28d8b3e1c363468b80ca3e5233bc6930f321a2a33ac71b018219dc34e466b8d8a1b2c33586750cfe1c647c047158d2e0302338c0c10d261a5c33586710cfe1c547c0cf8100ed3e5e3c487149f2b06fc0fd4f9382e606b27c8c073000a04c27c7c09d05021a34370c79b0dc13e36026807a9f0b3e140604f8b8f121ab27c4c6ad1f0f1e2434b4f858d323c040984f8381d20a16060869b050a1b9633a86e49f0300241d84f51812205cc7a846a98f321aa27bfc0731ea703047a9867e9efb09cc03682d704053d967b286c49ef705fc0984f7984e60bba7bbc7990d891ade3cd86b68e231e643884f758d6e3dce3cd86949ee3063c1348f6f868a0cc20acc09302b13db606382969ed7065476246c982060502357c6af0ef61b227b4c13100e63d9e3548f658f3219fa7b1c79b0d413d8633a86ca9ebf0b640a04f5d8d96030433a869a9eb70d0c1964f598d1e19c4351811882bb024c0ae4f57837e07e20aec10b02b93d5614086df81821b7c7a9c7990d253d4602980b09e9f032419a4f4d80da09cc7a5c1c504053d260368273038a08127a3c60d0cae3b0c3184f4581ea01ea762c09302b90cbe3068ec4865b0cbc06c832c9e87036c1984f4187161bbe28584748cf719ec3774f3f898a190a79ec1cf03a2180a33cc6790f2919f63c5867d0f563cee30686589e433c843784f398bc209e419c4f3785420ad279ac62505ee190a17cc6250cc20be43214f339dee00d237ec6fd0cfa1eac7964f31838e01540f74f2f888e13147954f2d8c321962795c12908ed3ca637e86e98f5a1ba2793c53f0e6e1e843ac47398f221ce2792c74f0ebe1bd23a3c7ad0e8d3c8e3a38f218f5a1e2a78fc0f9052d3c7624687350e7b1eb439e4f1b852a0a3406f4f1984de089a78bc6311e2b14fc789c78f0f221d6a788c619063e0b2a787c01d00620e82786cd5304623972785c06901ee01ea040c06907ae0202784c6c50f321b7a783c0c7019614ca782c0cb01b606ba03ec06901ea01f2000c009000a000420983bf090a0ebc0998f038e2e3c063bd86ae9dff06442994efd81a2035c01a4efb8c0e15fc77cc64d0ece1e443d14ef78392072c3014ef58c4614b2779c64109bd3bc607a818d03593bbe21380de9ddb064429745438a2e150a775c0f51dd306340d74ee781ea3b96034807a9dc703d403483d300f93b86081812c836f031406981b2836306dc06381b09dbf01a407b807e894701a41ea807e893b128c2fc849c9dbb06440d681af0cce14c62a586508a5b14c406d852c9db7113422786011dae0aca76cc64d06721e7c3d086fe9daf07b40f280349dab143c3284ed38f5a1e72768c1cd044d3b3e30286330af23b363c687658f421d9211ac2350dbb193436e87810f493b2e28386509d9313c42734ec78c0a18342d185cd1d8b18cc32b8ec38f163b063d687aa9d7f181425d86369d7b181430986349d77112422580349d730a6c18d8eb7861a0c0a75ac1cd04da082a759c4f10a2a11042724eb1895e10b475846318c0a18c2758c3ad0799) (ReplayFast.packedGroup 6 0x433e3318650a19b15842de44e98a2e13a2858d0b10eb5432e3ca8630a19310fc3a5873908b5431e1378330a18b1e3431850c38cca1942860c7590eb61cdc85fc78f08b617ac31850bd8aca158c01a416389fa058a85dc4b708b20dac206500585164012855c4f3215542e67de833aa16f04a415c50b589de19427dacfb50c61058e0458089062a058a859cfd10e9642c63c78630a15f199c32850ad85360c9c18550ab887e13aa7d4c26f1f513fb603287191f2e3d8438a800d03f5376e0488fec9b37015c0594d999b3205fc8554d999b3636640c38dda9b3706140c081891b3542ae0c181811b6542a63468712a14f0ec47f88076a14b159c2de4d63807e0ef41d88ff100e9355e6b1858d1aad428e02580b2a143042c817509f8326042c0ab509d8222055a84dc0f7094701442515099830a0b0c0985097820a062c0b48156a12b07bc15182b4a127013c1eb807ea06715bc8195091812205ea847c50d0ca14236046825b0da61a7400a908b8e360eba7bac08d04b63dd2369c08d04b60c043695089860222ca1a7c34f0ca1421e223847486970d2c328503b84d240ea7b2c1bb0dc63d940fc508585420aca841c06b0332037a840c039078e0fcc03a907f9faa027a83ec3cb00ea1a243998438a0f7066c0a050798bbe1942794cf29067141de1a0832aa0eb097438a50738a161942368c30104b61ad4368907100220882838c30103020542837c24b052d3bbe0ce8eeea0db04b408382b2a0d7159c2e14f418986111c7a0506986aa0eba833c5d501bd419623f8142a0c73d5c1d2506189fe1932777c2771ddd417e2b085c2a0bb3d8c08d505b833a14da821d043023141661f9809ea0af142c23b50558c820bf2829c1331e02005a828c6f10f39413e01983a2a08f1d7c34e867f0e36411a826c58303dd412e77b81eea093190426d504780ee00241d750458266410e354869ea083122409c503f88ae046a81ec493028d40ee0c7832aa0731a0c03b47a981d20f2c3d4502b9fca05027fec04f1dc93fee3af902a9feb0d541d84ff384ee0cc2370c2510dc208727f2c10d05693f5e2c383a49f430cdc1954f599eb202727c7c64d1f1b1c1419d4f5d8a0e06ca7abc36306c2180a3d6c1830ebd1ea620b84348f4f09dc19947a1809a3b9235cc1610d71010e129820d01ca010c11887a08f4b1e940a142878d0e1b9414347a58c560baa35cc0ff0d710ba617485fb05e11e860448f8e8cef022433b479f80ca3d720fec06503f919d620c86748f37094c7ab466b80ce19aa35cc25b0d71086e046821a8f3303ac7fe479184be3fea3c4c0671f411e060448fd68eff104c7f9477d81123fd203bc06100ed01ce030807280eb018403a407980c201e22bdc6070af515f6303857c82a3022c0a841f980ca07e2050c08901410876046821c82a7022c0a94155811605521d8c06707610276044809c87bb023c1ee43af80ce0eba1dac06707690ece03383b283ff01940ff41fb80ca07ea09cc063027104ce0318132826b018c09a413780c604da098c0630261027e044809e88bb182422e44618c12118222fc60908bd116e304845a8443023411043df811e0f7a319c6050c6518de302863688b3182422c421f811a087a2bfc6070afd15de30385768af3181c2bc477b80d63e323b8c7910ee11bb63c886ec8ecf1e443b347778f421e7a394c7a10e511b6e3d086da8d7b1e8435e466f8f1219ba3a1c7890e851b0e3c486c28d471e24351475f8f323f92334c7990cd11c863cc87768e0f1e6439047058e0e1c1237bc7070ded1afe38386be8ebb1d7c3ae474f8ebe1d3a39fc75f0e7d1cee3af873a8e3f1d7c38f47738f021dca395c7810e551c763c0871c8ed31e043b446738f5a19ca3b7c7ad0edd1bee37d877e8eab1bec3aa47338df61cca387c6fb0e1d1d4e3a9877c8e8b1dec3a2466d8f3619b2385c79b0e151b063cd86c08c9b1ea432647a38f4e19323cfc79f0c991e763ce864c8f0f1e9432647838f4619322fac7870be919ce3c185f4802f19cc00b466f8cde005a336c66d002d19a63348016a06f0c040c0825b06513dee08080631ef53ee60368fb89e5f14347974f3f8c463cfa78cc0951e310f9604b83e4816f024405b40b5812202d2101c06d0405082e036820a840f01b4103420580da0812104c06d0411089e04a82269da30254768414180d605020a3c06b028d05260358148810701a404140b3812202ca058c091016105160358144828701ac0a1407f80d201fa0abc09302ad056e049815a9dbf013c76f4ee380a23b8a75ac06d1d6940d60c686c980d61b22819c56d00693e660748f98a063199c765502f80d606340a046b9811a060418086b902a101ee025806b00f53d16035818d1e8940b610682828d5b1b543c486ad1fa7060403282c31fa540ae396843683bb08ac0ee50298aa6409e2aa8650a04b06442a781aea047153c0d846d7832214da35cc2210dae1ae237cc7530df14086577831d16012b4628c8ad08e4f1bec39346b58f321ad280fc031074d40560369014a03b07140f746d38da6088234cc069009e01fa060c6990181406e025806900f53c2e0278f0a8cef19dc050501993220c7c4d14f459e8a050280bc06b02863d1600e8f44810b014404246a58ef61a92502ca05063a280a80ac59b0409404e2a784a0a02302347cf4ff18e22)) (q (ReplayFast.packedGroup 6 0x16b41d250a9a152027a6d2ce85237a478c6d2806d23a239028f1cda505e23ab6742806919ca0f0475651c5887a11626d2c06d237a478433082fb0c8645c474286211b821f9c8e28da5090a38f28e8d1d10fad46f631282f72379478606991df818a06d26b1c3551ac5477603680691946378c1098e16a3b701b403483bf0796328a8ecc20d23af083c65a51d58d960a0a178ce8505e137063f587d7095e1f9a443c06b088e1282178c2f11d5e01ac4438dc0a3a71c2c1bc4da580da01ac6d291d18b5647163e291c50f95221e44384851d55221e03582f1110d473e0358887893a1f9a41ec887107a07d4411413983fe1abc09c4e8581ae034c29942f18b66473c31c8641094e01b4035802700323a1426287eb0fae1f8430a84f90a7e1d5c760865906320bc43e585ad0f8a1fc41d281f506ea3872742c0d301ae14d43208e84a39f169c3fb51cda21a1d5a8e5c31f1e5a472619c91c78e0a1ed28e2c1f50fed470e11e8296a3831fdc3eb83ad0fcd37be108820f1bdd46fe10887c4a1e707a487982b2a37b01b403582a105dd46ee0348cbb042239428dcc3d7010540063428717078240028dbc2530f3d19ae33581faa36b0d541dd83aea36706ec8d8c26103f540e621990390e614676025919c8e1b1c3439251af81b6032c0da51ad87fe46ae1af83e4a353095c0728714a34f3cf410151a589c605528d1c063030e1a6a8d0c44d06cf0d9c301519f84b207fa8cec0ef00fd466e10e86d923331bec2e85197873a01642c4519582860bca8c9c06d040a00ac06f51918f1a1d942bb518f888e46363158602a317171c1b98576a3130dd4873510189f244028c1c62b093545be32783e10811454e152812305710e56278851709c90e0e1c183950069407e00e901ea24f015c05b506b812e02548355051993e38741de8e1e9f6b20a46894df18a16430a6f4c1db0afd379e26591709bbf180415a4dc7a24e15026cec4c922e1205630888149a3f04b415a4d13865e025c00d80950056417c2e185ff03de0aca2fac5f5192f1cec22c4c818a1e10223e4c5cd0cad0cbe19787c8911f193437b8fa68f9320a43e4487f812202548c14845899a11d2414c091012a0a44124432f865e1f4240dc09101261434094817a902b12b47da48038a0a130486a432f865e1fbe04b809520bd0cbe1978095012e17023efc2790bc10cbe43f87ef22de0bec40087df0c0a1734401832f045200ac00d81ef019e080c061809501260c6440d81db102a2114772888f029a32046e4481b8036176c7738c9690070c3c401881b10520a6c2e48d131b3a0c22689c4ef0c0a4142687c605064e0cba43fc0cf0452454c11480910686343c1808d1f1b8e21fa687c2291a26343c6e3c2b11bd136760a68824992f033c0158203012a377c6f38d9d192e084440d4d1f845e08ac69d4d138122024c117822b1a2521fe68f822d1be11f9604b809108111f7e0d487e50fbe143c3f7c34d0ca11f9618782290b9621fc6e3850d0fca1fbc6f4517f8f0642fe3c786369bd3025c00d8095005645fa3f7c1170fdd371e43f85cb061e0244049817b022e04a43f287ef8fde181425b87a30f061cec85f487f8122024c27784ff09f605ec094887e9b3b37a46ce82c31bbd371621f845a9a1f024404a80931a1e37141168dc69b2b0ac40bd4c81858632041078d94a30f165430151858f0e1da42bb518383d2092a8c0c2cd22f218ca3d5c7ab0cad45fe82f85c303de17fc15c517b8c2645ea8bec6f30dd545ee166863122f319ec3cb4669837e19a28bbc51709cd45d601c80751faa1df28b9c67908b545c63118642a2df00a40668140a1e343c422c516d8c0a3ed28b5c26d039a08128b4cf670261459e8b281c50b4a07ba8b2c26722b1458e02b80b4a2c3298c5298373148d457e2f485ef0919074e0e981d50c05457675984b10a2a1d243ac8540a2b70234128869aa2b30714102500788320d641da900707bd455e2a78534a2ab01940dd8668a2a703e41a48296a2a316341d9514f82023e2220dc08f08361d7a8a6c25f03121c528a5c0f3047e02d28a4c19502ad451e30a8656a28b03e48a1c18f01bd450607c913f8322037a73cce79078e3a0a89ec265047a44ee0e38226a2730d241a18e56a26f0c4c19d513580d61272795c4471e5544ce02e9062a2630fac1f48cf8a25f0f2c72f4fad9f5a139a896c0fd0d4304643508074859f03c467f42c9859217b4167512b82fe04040a851299fd210d2893c75d0f4540fe024903ea24b03f40808ceaa247044476251218cda1a027c4c0631f11447e02e8034a23b15a488dc6290c05446612881bd0456087288bc1930216052288ac19504de0caa860c4f9218214fa889c4c1098e0e82888c1750ca1443e1938ebd1d861962886cec10ca9442e0fa8e1aa21326a418a8b46a20f156c2bc5101887a4402882c54122071d743d9510189523eac22d90ff8e721ec287ec6610ca143ee2828650a1f3141485750e58a0a11d21d4c30d21c90e7e1cf8021075143de32e8650a1eb015c1ff835f074143ce2ff8588a1e31cec3d150ef8cbe1942876c51721d713c42a050e98f1a3eba873c7370eca15dc2f78458a1cb0c7418350e383d20ae2870c5cd0ca9437e1cb847aa1bb18ac25250db8c560bb286cc44708f1435e3338556a1ab111c23b50d38f1a18da868c3970b11) (ReplayFast.packedGroup 6 0x1292411c82319760f24739482387860eec65c47bf8c2218c2021c04318d61efc06980c502ea06ba3dfc02300321424282812c80870b04289913500da01ac0349079075631ac0218823083a31c465a8ce11916329c076825309121efc15891a3193a3d840dd820d03f20af41618ccd1952381c2ab4ca981a603146544c719046144c24091ce904701a4289913500d633746388c8680870eac289913500d6378c39e8043079636ec72f84831045010e39e851300d63aa47308dbd01d6105412981870562111401e804301a6031402f85570cce06b40af81731ab602241188fee9bc7144c89a806d00d60f0c1e08e3f1b7e378c7324e0781aa034c33383329bc7107402f818709121efc6c7c0e90422094c3af8f890cfe001403948238422208a6c4c3b71b8131c624187e698d731ac6388d890796361a638c3c30782363a635c069240e31d21d5c3ab0887110c1e18c6987823a0a221ce7d058f0f2c73d42c1876e0b0422182c718e231ac1e083bd0786378c6348ea49bc7433c2214dc5837e1e7a635c2c108860b1c63886630e7a31ac1e58e7b1b230ac48f98e0698d70edc75483c718d63a82345c2590d15349e1078f6498ff31f4074806d1bc6349c01e82310efa3f540394c7d84f208448ee4c71858e110c16083b700d231f466e8cdb078a31c46684c7d80d20edc63e8ce1077231c466a4c7d80d20edc1df83bb19a631c63318c6a98db19f47d74c6b8ca231a6013801908e6224628383a0875701a465d8cc1077e32fa0fdc253037608c433b80a107561a3c36381fa905708348db482788e220aa163c89108860b041db8069004e00641638c6919c60ee44138cd698d3153c22142c7912201a422182c719bd31562798dc49123110c44883bd078e153c75548918582110c2a783b7004e006444883c10aaa3a9c238882b0741224601380191d46209e23883a10aaa20aa3e1c20f1bf51f06318910d0f15010e06980c5035e06d40af8173066e010c6ad473d80da38ec8ed8e38888b38241e58e0685830b04221c7c30fd50b06160806918ea361c1e583c701d647943e0806918ea36246be864100da35d43fe84430fc21fa47d784f30f1a1cdc23044438f6e017c40183970fce1fc430886310f1a1e2c3b2873d22be12342bd8443088a00f40dd91210dc51f060348c7523ca01b46ba83b7004e00641d1858723e635ba160c7c305821faa247c211104d0b0616083c30782123a2a6c0d701a614da2a4c5a52381123e6c8854f1b1d0b06034920905820bc42649206858348240348c7d0f8601a4902847f00d231ec247849105820b1e2a4854d0ca10b06034806d18d601ac6338c5518de0edc02f87c1112631e48f2841318e2402c1608c7f058e162c2ed8c6d00d201b463588270b6a08342c38c68858f1f041638890a017034c062806901da402c6364c7180d601a463380d3018a06146548c70858f01a40e1806d18d601ac6338c5500be0b041638c7f0532461a904c06918fa0edc90482f11b82137463d520980d248220e1c06900da31ac130825318fe176c63641c18386070433942c78e2a3e5c1da801306ba0d6c7cf82c724150b062c682610e2a3e5c1da801306ba0d6c7cf82c70582482e31886730f1548262a7920798f648161df8c78a3fb1c5c7cb8f010e2a002c09947c38a721f0a8ccc53309393a1631b87fc904317f42fb84a08f871f0c410482b8046006476a812c904301a47568e8519c51f0e75683b705e201b4410882b1fd61f0c8cc83bd23e638ca6a8c0d3018a01b471991e1035e0d240b9833702be396c0218d50a333035c06985331d551f0e41087c31d5a46641de82b11c0d4666410882b076e0bc47f58ead1c06208415887c290573ab48cc83c323fa20aa901c55b0aed1ac612f86b0905746641e188210f863ab4178806d056220ac705820f1c7d466617891991d5a3aa2443c627110d208675688211b0d480628590d490433ab41de83c31b06363c410846d23ff194433291e0a3fb18dc3ca875d0a8920861e183b7077a360c0368d7705e243046b8820f10411f0e7568d7f1d5a0bc43e187fd09763a0a3e1cead076e0bc425384df0ffa18dc3ca875d0a7e13f43e151fb9cf647e61de8e76a183009c00c8fd6904320ac8608820a3db161c12181ee9bbb3a343c88ddc9d5b47b475651f78f721d7a8f6c3cb05e21ff431b87950eba47b42a050df888e142c86f51f58c1a19528f9c20f0f8947b627887e88f8704a43e1519989761ff2756cc8d00d23a1466f4ce7815e1032654c34303693236218842b07823ab42ec8c8c99270c7479d4c8d81ae034c036806b00d2017c2998ca9191a339c130858d23d2324c045817f23321a728f4c02301a63b12756c3b90782035c06980691d5a14cc66b4f918a1a3e42756c3b723d247b4756514f82fe453a8f6c2f109bd3ab61df8eaca3d30efc8f88eac8f7b01a4044808f0f7a31741ff8cbc9b4b1edc7c44cc584c2094c66285db19590bc61788da50c8247b41db91e9098a47cc2d391c0a3e71904034863d1976478c8f8c46d0ca147a61db8069004e00648f891e9197547c61db8069004e00641e083b923a232e28f7d1e3197547b62d987d6a3d713e42a050a7802a001c8534de98b9237a28f4c3c1078e16b41d28e72a3cb47948f3c3c1078e36028f2c06918e731d41dc8c72a3c70f041e38e72a3a3))) (q (q (ReplayFast.packedGroup 6 0xb0c3dd8f8483c3070c0358dab03be39ec253806d1c3e144c1788ead1126078419e831905860ba4420433d9ca239b41a28863067a3ef431b41e1836e070c73d85131d5a01b42478e1e83bf06dc22181c3836e31dc21481c3225e39820e1c429076e070c02181b70076009c00c80e90a9a03f40ef873d0422094c7cc86810d0e3d8c36086e518fa11140dd8889074a15c40f04889818a0064229811b02be3f8c0584437818a009c00c80b30742057c44441df8a9a03f4074803b076e1cf41088f990cfe1a04354868d1ec61b0463e844503be35641e58d5a83bf06ec0138019086e08c41f381df0ae20e8a21bc025014210dc114822d19b23c646f54c7da182114c08e454d80d636f41e58dba885306dc0218c77076e070c63f854d007601ac63e80eb00e619fc3548429237e369c07e90992272395c8f08c8f0a9e0af47318187026110a61db8c7f18ee00ec036806b1b46385c07e842898ff43042368548885301ac0368da301d61edc02f854d00e619fc3548d511c5a09540c2875f085210443ed8c7f07fe38da6a8c06b00da368c1a18c8f23c20af42a78131030e38f266cc06b1b3e37f407e9098991f03540698343065531f60db8c7700da38e48df8e5e838706dc0218117076e034c0628c7d0c82323c77981af09ba14340e14c8f836e40a463e4c7798ee0d242ed85df191e4784651c5530ca1323e1db80d7004e006463e83a30b020f942de4c7d98fa0f2c1e48e9e98fb3a841e38ea898ef0d2483c80d3018a143c7ae488988a6046a440c06d2376387a43dc50d07412026308848d0e7e432a2a6cc7d23ba083c6f941b780d2010c65d854d00d206dc66e806b190e03f443d8cdb23c201a40358c87068633240c2806d19460d2465882530586202407688811f3e1e440448c8f02d63182440c06901ae034c20a853319bd21ee03481b719ba1554404880d8a121942404c06d00d2328c0358c8701a603140119025035a337c1a483431962332466d80ed082a1e44406463d8c560bca0dbc069076e034c06280270032129c31e845308ae12e466883a1101206dc28381ae901b055c64741b78ca20d340db85510cbe44d44444809876e18f42298027003201a422b8cd10742143c2538651069a202428991ce9013034c062806919be15440da463d80d2129c08b80d3004618f46308809191e055c0b887e121aa1f9a404c06900d6321c08b863d18c2129c07e80d7018a00640bf81330d561adc63b80b3101220346a8887b110211f40a691ad19b246943288cdf0aa23bb26a8c06b093a19441a68551036d2036034840319b60f146684809901a48044044c77894e045c3f087e70a1a435231ec06900d6321c07e91e9191e05fc8228c668a9b01a40358c8708fe18f466e84830a9a337a633c04102c2046a448c02700321414448463d80d218f423f8cbb18ce31d628290ce98cf0edc82446c38bfa11ea31ec3b708fe01a46e08cdd09ba0bc43f585150fd10b0626f84dd0a16070e223847a80870b040e18069008632ec65c83b9197d010e16081c30c7a010c06986c3018a06bc1db81291de51b0e16081c30086409c01180190a0a1424096863c8cef01ac0348c850c7f0ee4644463d80d2479463c434b994632841dc8ca4858301b41a582c1078e38e416083c7069639ec6c88d868a93433c8ff44658c4e129221bc23101410b061a581c300860b047398d8120523a7c320841501d60edc26e847f00da38c40358db501a603140da81af068605a46ee434b87820ef40e182c100d60d2c3f384891b6d0d2e1e083bd0386360c1e083bd038639dc1a58d510562380a1a5c04300460064260812d03f7142486741c3876e009c00c81c3074610dc0fd83b70a9107ee160851300d6010c1db80270032070c1d08465094a17ec23883a30b0e0ae20e1c3b70c7a010c31f81c300d231e4160843703860d2c3618489030e141c20e806d20f207ec67f83ff1aee35ec33b8d8c83f710741f385070d86061c83c81fb1af51b0e0358d6c8697070c21b82c100d60d2c2448d6c8697070c1608437083a18f4021806d00d61b0c6b68d77030e0d2c67f840307fe363483c8d7b0cef023c02f8d8e86970edc1f3803901c607ec6bd8c67069601b46bb80d5018a017c14b85db0452364c130867698cf11b477941fb81c600e40368d7700be0064012821104a607ec33b8d710452209e2c381ee8d8701a463c41c3858210dc20e863d00860edc1e086c3072e070c29c8ef2838701a44138397038601ac633818707ce0edc02f8ffb01ce316c20190271de5209e044808f18b60ffc63b46c3886e0f040348043058201ac6338489076e009c00c83a508da47fc26087e6886f18f41db80430582034c06288271b0e10dc29c81b51de60d348f8443780d231d46bc806b1ad6061c20a80eb00da35d41db805f004e00646be87150d3a1b0c3998d6f07460f9c21b4d6f8ae2161c6b7803d041e06ec0f04d7980da35d412982611af2176c6c54d7d81ae02240478cfb235a3612413c63d00860edc013801908e20e8431fc8270cc618fa33cc6790c6d32a60358c718bfa17dc2524c6f8fd2145c3f5463f9fd618fc413463d808601a431e847118de35f41e08d7e8c7b010c1db8c710c7a35fa638cc71076e01a402183c10c7a31ba638c043076e35f431ec02700320e8441385550c7a137a635c6010bf6) (ReplayFast.packedGroup 6 0x6ca6c5c3271f4e36267e386569b0b14643dd4d8181d640e26bec619221d35ee0c08f748da70604369411d809204726bcc0eb200135de07a80829aeb02248d44d7180ca453233ac0eb0ce91e6e074879a98cf03fc6334d6f883e45426b6c0e720b135ae13491449ab306448ab44e989e213a263ec0e72101086e12d821a8f1309743c4478180721e022a1c4f10a8521162828844839f073c63e482b80ba20aa6a8c19709a9339e0cb815699c7143c6734cd9831a050a662c31f1e591e9e0ce87a68efb038c3be4cc3832e1b8a221c597088532f632f8d9c996b09b47684ca589e213ec43c466b8b1a19aa647c4cd0aad32360e282029917460c81a4c89898611d211bc6db046d320e0ed85c9220d31fe1338208823b115c08e4c7d85a6081a63bc1c5040d317630082ee8cd7429c3354c2d884e067429949d3837e467a450d109061a0c444dc489389e6140427f89d29123228444e84b9115922262828476910324e427b88a090c70ddc1ba8a44908330b41bb8c1281df03bc851482b847a1f162c387c1838e07ba3dec56b00691eee30687c08f6f19942f046e382263b1233bc0f5237115360c680f11f25135621185328993042c7af448f8ada0f8c2de448b82da055a22ac0f9035a07ec0da444585424682221c5f70bfa3cf421bc267040910a602b80b08757022c080817f1ee507860d790af0359070e2e38576836f183c2ad91910c65010e2c691b0802f01ac0db80170086070c1e183c11b7d070e035806919160efc6444043802e070c0db83b703c2009c00c83ab00860e8424791f08757135406980c50a1e06ba0f0c1b7002e010c1db8428808701ac33b83bd078236da00bc1b70756153400b83bd0782010c2a78ea7030e0782021c3ab038606dc00b83c10c82010c01d84a7076e10da1e7c50b08f5078629c8043002e06dc1de83ab094e03f408b841d0912077c3f384450d6613243f087550ffa149c221863683830ee4671405f82d602ca00bc54d0756070c0db8043076e005c02f8ef3022e034c062844708f614340d7405f83c2137200bc3ab0386005c32087fc802f15341d584a7036e010c08b83b700da18bc00b87e72382136c244848b0a0a11ec31885f90bfa1e2c2d18ec121c1005e1d584a7008606dc08b88030fc218dc3c68737002e0ee437140178756129c31b87930e3a1e2c021811710061f8430287b701fa06dc036806900be0f3c1aa804908aa18346528ec10382005c78081df2132196239ec1330d563d8c08e4437886e3c4c74246e38fd21516279843f08b110de25380fd0fd6137c2a284530a8e10dc0ef41e183c20bc2221c78d09e610fc221466d837620aa2a6c3b70756070c2a680d3018a009c00c81af091e3b548f883a08a9b0edc1d58891204d1356328848f869a4782221c73708b10eae1db8443036e0eac1e083c3077a3a94448848f20f23992247c06d237e38fa221c443036e0eac1e083c301ae034c3f384890a5e3aba21bc4fd20ba1aaa1d5c3ab086e3624221c0d701a601ac8cc4437836e0eac1dd83bf00d2334c0218485022e0edc21b87fd0fce009c00c880323a110de0db83ab0086121408b84b90fce200c3f043ab876e01a40db8ce1077233541d584299122433a1d5c1c3036e01a4670804301fa104c8f0806d00d2329c02f8349068632d4666825301da0b0c0c287b71f090cf62fc860105e5070e0db804300d601a400c80250386320c07e8cbf0772104c65c8429030e12242218cad067a01040238c5d23da326219ec3ab086e01a40e183b7008601ac64180fd197e06dc20983b9197210a40c38489067a1aac7b1806d193e017c24790c1193206ec3368359197a0ffc62e80e7198a3e22247c06900d6320c07e811701a60314229811b02be06bc222c8030fcd0eae03481c3076e010c0358c8301fa0eac65f81b708260ee465c8429030e12242218cad067a1aac7b180d3018a009c00c83a10746114c2368587069e3264023900f023510de19e86ab1ec6070c03481b7197e0ee465c804300d6320c07e83b70112000c3de8c5d07ce10da221c06900d6320c0368c9f04a603b46d24429838601a40db8cbf075601b40358cc30a9e3234178889308522104174831918d910a6178889300d201ac641806d193e0b0c636433d838601a40db8cbf0756010c0358c8301fa01b464f909903be330c2a78c8d05e231b444941c3838601c43e241c3836e0f0402183b700da070c1d591fb1c461b8c7cc8dfb1ca6111486041c38d02070c19e8043036e0f040358dad01fa0edc7b1868d0076034c01380230032110c1d0843708a6351408d8c6702be10a2221c0d300460f9c1ff8d45013e057c0b0842982ae375219ec043036e0f040358dad01fa01b471186811ec619fc01d83b71d02023c1ac915518fa37ea0f0c4890fcd077e0c384890265070e0db83bd078239da0dbc1b70386077c8f18e7a83bf077c81481b70386010c0358dab1cf603ac0368e1f00be078473f8187082a0cf4728888104a63e648fb867e867b070c0db804300d636ac07e83b703be39ec07581e11cfe061c20a833d01a603141a281b302be10a4099847f0886111623690788887009c00c83a50b5a1352214c1b703860edc021803b00d636ac73d80eb01fa01b470f86ab1e023d8c342811b0dc6114c8608df8867b01ac6d5806d1c3e017c1748e6d04be)) (q (ReplayFast.packedGroup 6 0x21ec32852498c56113c1548602a46b16b491a4c518cae314432a52438a1a3aec01a812108ed2e8e8248ba3178148d691a85d90bb6194492191468c7b30b4299852d033618f2921c24102f247ce15d82b905420bf28a3c1e90499314673c831d15e2145c577465b8cb6451c625851718a132060578c809b130c741868d89060d306660c8b95175e12d45e04c19983212e425b8b929747490c5d14eb7921615144874c1b863a3ada60bcc170a42306a8e0d1f3129a14844a24d939b264702656ce151bde32b2923c1770ca149165a3832715f92dce18f831d15ed2d9e5b98b8116ce2e1c3a58b58a4872eec28b8bc096532cdc58f8b2916261d2c59e52418dda1ec291fc50921dd041e08381090c0548f6287840aa47747dc1f25239853648de0fa8f10a46b07a42ed824697472e8c5dd8baf0e962e52919c10d09411b4e0df86d2a46329d40fa8c50a45f2d2c5a48df9168d3ab627a8eaca45b01ac069833105d148ae18e9008a45307a42c44dab9b5647d2913c31f1e8d489628490aea44700640138069074e0f62255c4ab1281488646984b9119d36de25c89369b6b235425988ce8957249c255894a990b36dc64283c11b6941ee250907b09353c367e183d89cd3254c27a89349c1f16cc17e4e059e1a38126b3ce691ace08c470751cba3961e7290fc2fd05653eb630b852108823eb432a521d819614da90dc3731bd1486625889468f7b12dc49e45698c4e180c2b487bca42f0e2c2025215870a11ea909c05d074600cc0f752118be6139a33ec60d0cf93b367668578a17f3eac85f87b0a41f11ec1b5857ea3530c4c8d450b3896242ca906c4c321a9482e02e904aa4133f042195207a2e618da902c4ad1289480617e82b4a3ff0ddc1ba8bc88ed70c7c19c471f8e3e1daa8fdc4c521a944168828658a3ef143c87b457d86d615f28e6d1cd0a812b4628b8ad0a3e7145c28c8942a3e313e42788bd2a3db07d42c8452f884614ba8f5cf57074538fe1bb85451c7e15fa8f4c117094e116a8e0d1c1123547962898c6ca393472449050b38c2242ca71ec4f3087e0ae42c481171c7947762268ed686d311341b451db889a180a8e8cf630e25473e17b8f36a3971d1c27351c9895625128e0c4af126d3c9e09281ed05711d2e1b8842d096a3c9c2a247398e961ce42a251bf80ae05ea8d4c27d2395412682491a8a0bb0dc482e51bb82f646e607880b4a363007c01983a0a35346a427d84f117e146a65f984f51835446e2af911aa2ef10fc8bb51a5896e12e44904da58a1e02ac6d251a38c4e14cc21385a288bb19e422e51a189f213cc6224c1998322ea261dc27d0671306625d8b8e97c313e42798bb497b7256449384b512812f561e08a508faf005c3eb4bd197aa2f845e88bda88c313e42304bd597aa30ec60c519f89e230825eacc17184e12cc5ea4c3b895a12e45ef4c1997d612ac61d4bdb983212bc5ed519989ba11d28c8c4b1097624728afc92109662512848c09321212bfe31886130c222bfa8abc4fb09e224b28aac17b01e206d2595c6110c262caa8a8cefd019a14ca8a6d1c90cad451629091f4a273146425887baa25f052c2754e57888e395a751c5171d45395e2628e56a2432cdc18f8bba8ad718a42b58602a21f148428b8c3a93fb443c62284f713f9443e27884fd13ed08062fe85f904014436216853ea21344245ce84f51769442627884fb1735440e278896ea1e326ec27889bc840308042d14c378a4230da870c05b0745434e302917ea197189c30150c9a192276c27d89fca193140c27e8c0c9d0b0c7c742853b0dfb1bf419d50b1a16213ec27e89d6a18343045ce85031379430627d84fd136d42ee2818970a163302428189f8a14f09f476c47df8b9a1f7a78acf150c6d428e2e48776992f325c3b54459896a0dd422c508180ba0e9282ec43f204d41661bb90e6a09313cc27f84f91801351e04d8d46a08b141c2ab473f89fe1e1a39dc55b0c1e3b3a246c75d0e7e1cec30b843d0a32123281cc62905dd378e28c8de2a04f1824878500f8c1e18ca805c5cd0bc1400602a80b686cf0d941b342398dba08e27fdc5890b5e0e8241dc017107527564ea8ffb139e13ec4f04ffb89fa140c5f949d589fe13e428089d49fdf01540594bf993ce140c5fc4fd9863e0cea7eac279048d3b3676686369f27439c8694f7586320ce27b9c4250bc13d9604c824c9ebf171c0db4f5d8a32371a791cef90af13b4613b85e09917322c24e4eaf829a272a756c6170a423b4a755c4bb12453a9e85885409d4714646184875802e21d2742c31f1b7d398e25b8e630c6d39fe7ec86309cf3186418f86569ce717a43184e638a1e1e3439b90ba9caf188c24d4e519e4a42aa71fc73b0ed536ae6d587b09c7b0dac22f4e3b896a43247164e37841a164260ac5170a3230525e8c4b109762f42716c43f072937e621f83950c1a37e2246c459091a0ee429f4e17889e180a61cc5211871381e227813d21b9380e07686929bfb39e46604dfb8e8e1d5a6fccf230c65118625b84609be703640da467d8cfa18c26f5c5190a81378e7d5910323d5377626985569b8301742064dbfa1723af26dec39b03d616226d5c78f1f5d369e14887b69b4b0e6c2064da38eee43a26cfc60d1d9d21a600b88689b3b07d47e64be1896a12dc2548be09b2712d4254891c9b2312c449b4d8f8316) (ReplayFast.packedGroup 6 0x11ea5e0c5d30b7d2ebe2f68658959f189c70b4a938f6a2996382926a85b70b6c43a8027014a158432885a514ca16242ec81e5231a103469e85be94cb009c43d80a511ba2a4c93384090736194443d83db012e497426f85610bbe17642c385bf057245ac08b8f9b159e2ebc5e08a6514a229c48d08e3b14e92f0613e91d71c312ebe64e8df51bca3824705821117a92b3e5d78b9517822b3c5dd4a9395260e841af918d24e12a4e83c865103da016c7939271057605ec15085d91aa23bcc1968a92959f468471d4a978b12016c69a486982f612360c58ec488bb030c06681b485b7169416d4451812e49e216dc87b0c6e1e3439b80270ca2158456780a50bb216fc04a848d22de10346d2848f06d6161c434925d09be0ae4159811f05fa3bfc15c81170c6e1e3439b90cd07b615846a684510c060b6c54b8d651ace30543298e3d08ba118474a8487185d2a5e31b87970e0a2a5c935926c9a9b18dc3cb87050f1a1cdc726843b08ba3adc93588f8891b158401386510bb216fc866887b0c6e2b3c052848d03ca34f678c822701b2037426f83e51dfe00c47458ec51b29123610c85891a6a0dac00f805b1e4e3c6415d817b0c0217ec0a58d511de6126c2468a939aca359c3298dff1cb208c46a6448d8f2a2a4c2464d35a4e63fea690cd211c8634f41178df49a43348411582311a693486690822d1bd935967068d650462399a552c31f063a29e2551c31d060912365518a9f15522a942468aa309f22aa272fc4f90a8d21a643480170a8a21b26c2c0c3019e0a5a5d1c0f903692ca606e8d8495c3099413585be959f009c83c485584ca089a013c50d0a12009c32dc87b18322f6c7d787970e0a48848d28fcb14c212ec5234027804e21ec284850f0a1a13bc3278e5f10ea15842d28ba315c22b3c2f085cd0cb64a2c18e918d10aa0f6c594465b8cb6471c89b4e5f8a1221ec07c8f6d036928ae0fa8bb8804f143c284850d09de193c43d856124ee4a0c945918d0bc20f6c04b83e50b9a009c91786370f2e1c1472f8dab24d62a5c1508c0d1f9628ac517522f8c6e1e343a4922ea517158493892750b1130ee90e85e096cf014403e4b2997462b845678c3b16520c741508c0d16cd30ee189865b0f5e1ed43a48705187629947168a70a45f1814917926d061e368c2e58b9d173638b45cb528985fa39c2943c19302854a167278d3f046237da7b6c0d91ed949de93f9276a503176c86652778ac216242ed90cd0b7e0d7c13283e51b0b032c14b487b83521994847887a9adb01146b6487b8cca194405281a5033e137c93b829104921994148882904464a0c29980df1b4e01ac89a8875002e173443d886b1b0a21c293bd27702ea067c0d2850f0cca4a1494383511e6e4a02943c2f51a2619948c6928307ca009c3db85d701bd4a1693f9276a50717547b990cca5033b4419a51838a66460a93fd13d24fb158493dc5db0b7d49de33292770ca149e61af8034a4ef029492786650a1e05d415c82bb0bfe0a8c1a48589195a49d61af8f7307c92d4e5a98b5709722db25a9c4b716a549ce1af8588a4e343342b0925f24df007c0198ffaa4d303f4099524f852209328eec8ff096e23e2052c0a520bb05dc8614acf958e2b6c567924f24d141261b283e497d70bbc175819902852b86570831317d530368ee8e4c97d741246068beb184e31142e5905c96532e8c8249121063e2cf428b8b28a3bb49848ee52698e962aea90ec5cd2011453e1898c3a9cab330472a82111c4902960fd80a49d87031c90e44e18de61e14270830497a309cc1024a2b8a323f2c5154b798912453a43dc4a7093a2f42052cec316f221ec2b0858900aa463493480a503ca3b542ec85bf1be6089a936caa3155237e4553526b861a0c7419d4a97952e2a546fc8a90a4d302d406583e4a31b158486685c3038e497a726c2a123191e6e6728e4d1cce1e6c72047a58f4a0ba2933c56300660f8c65651b989be1272761c87b1d86143c1f184049d872de401091b89cbf18347d78ec318a1396e6598e5b077a397a5bccb790152024493385ff0aca07a415c811f0fae00d2933c87b24513a2e7388e890ca63a2a5bcc87b0ac648a25b3cb7916cd496e5ae851916c14406523910114992c2e5858b11096e2c4a8c8ced724ba46425b9c629246a180a584cb731611464608f82b4970f0c745744b79970e14645bc4f69807601d26f7c5cb0475284e92d8f69142532b692f90cc993332b464c8def1bc1457e8c8915e96a712ec5a94e499cb237fc1158e48a4cb0bbc0878602a4c7177c76a52618c56385a92fc5c30bae089a51dc11f006921ee51d80570122161c43d90f507fe458c062925495271e343c986f30e3a0ea45468a9b152e2a4c7588a8ea4bb0a8c1528034a4ab0e2492a5235854e48d2916c06d01aa48b243dc581147643342e185d90bae3b5443d5221a4422f6a927cae10a2e2b6a43dc2270066015c43d4cada49e32b291ac2a9006928ee0f49234945729ac515922b1475496e18f83271445496613a8204a4af246c25b8920a4ab04a49284c3589f630d25a8c19122a92c265a88327161130d62168546982f146461a4c15982a305a929c31d061a19647e38306a4a3454c15c82a3006948d602b92350ac243342df90f506be08948d691531df9493e109820d193d493618d830d1b7d492e09482ba90f7)))) (q (q (q (ReplayFast.packedGroup 6 0x16346779257259a340a9a5d16b19e1495e076843904ae14f43298d0119ee3b8c1398c5b22b21a5c1098cec9eb740bc0858ceb03023d6c67b51a58ca6340a8c3c58d06aa107c1da41dd837a0772809d013094916662cc918699c3338466a83c11d4933861dc83bd19c12f6e5ed9257234a12ec49d534985663cdc9a3c05902594d1646d93438b9624c29a0c5c711a12eae5de84b717552c1e5d5831d16dd2bd657a8b05064e2d3257ac31f063a2bca552cb07063e0c7457a4a7b954a29ec1938a8aa67f2c0c1938b4aa67b156c2c9533ba536237299cd23521b54cde09f849f8c56127a99ac50f0809363699a8d8d07de33fa99ac3f307d233f2999c2550d2d4cc602e83a6a2eb038c8ba532f886a1cbc996c72307b91e2615e8788a5470fa4951507d81d641f2995cfc108694ca68b5916504954c9e7c48e8b264b004c1d75323832e05627a9cf5311c14c8618e831f15e12e1e18f8b869f5b05347d6531f862a0c344d24ab18b8e2ac298ec313062a25fa87fd0ff0a894c6e1fe92cca633007c01983a490db145c43653178a02140c5fb5315888e432a989c43d095a116a790cebd1e423ae2988c50b072e102a987c39119114c36048809504954c2e2668888a123033406181b50a124242984c0cf019a0cc2983c091012a0922273c44109cd15f604b80950b8510ee21d85ef0afa4b5a361c50b072e1b0c8685305a60a13dc27989a8a60b26ac2808b6aa6074c0c5bd84fd13554c0e27b84f1135943c687884fd09ee2ed2980c4fb0a0626b297fc42507c903ce12580f301654bf618b84fd0eed4bee07a8698826b03f409a47758cf61dd27f8cff12479029e053824c8e131c4438450a981ce48f41f590a8a5f3061493452f78ab6461297ac0eb1ccd4bce3098da4a5e312dc4ab52ef828200bc105522180924882976c5670b7d47b630e91ec9fab0c3418d8eb9067208647ea40a381460932975c30d1db148ce919907aa34f09cc8d3526585d60bbc0cc9265231e050a873d0e72189413e00f904ea5d3014c05b52e79f723d2c972c2a305654b8e07a81aea5c3142c1cb8474952f2a5c01a4d95884e365296fc3270c2645e68b791791f5d4b762e38f92a2df07d48b74281a58a084c14052958a2e47d20abc50902ad1c36286929486f70d5c1ee870d06f54b6e02d84749e3b471421e8f1ca5b30c9c14d83029783159c5e052d78a1a11ea644c447191142962e990a4960f2d3c1938b068cd7107c33552d58a1611f2969c19b0a6d1ae60df86b8a58b00f496252d1807a01d2016c02d07454b3e080813283a7074c11352cd884646aa965c1cd20294b261b183a28d97074c78c42818d960a02963c5970c054b161098072a587121425e52c1807201d2586c6130c222c3295fc09b11b94ae600e92b8a57b0a6c18252bb8336051a688c08d0116344295cc03107454ade70f82c31cd91a463878690a56b266c4b881f513f54ace0e6826d04053ece0818fb302814ac60c69154a50f042c94352af81ea06d2629cc4d185212dc62952ada03a4aae15082f500b20ad2954c00f002a1e7a953c421082e14fa952c275041143ae28a90eaa547104421a50bf896242fa903c43d095a481a950c1291e6d4a7e21183e4a53b0c547ec529b91b212dc469529997060c9c59c52978a16103294acebb08e93dce7b985d50b794a4e2ea85bea52317346d3528f889e1282946c2f51e6d4a2e1888776a507181418885031b4549e617a9084a4ef03b420a8f54a2ff1814281831522fd49ce02e84509e4b3c94273527181da10d27b7c18f1edd49be0b781568d2f018434b4817812a024412288168dcf03b414184350e661b9a936c187090649a2933c41d2369498620984852369495604a826d01bd48f620c8359075d075611381d50b7948be0858ce6868f0d1c3285041830e4102910c3550776115c1bc521780420f928fec5610b7d477e0748076a26f44dc17851db9ec207fa8ebc4fb0eed46461ed85bc90d7005c4355173829a3f423f8cf5f0fe145be14d82caa2bb1fac89bc5190fcd44763798302a21f3be40e150d589f212dc75350b980da01ac2ff85f705dd428e8b98630a11b0a6c18d82ca8bbb17741264ddd8a0e37726bcc4131af13fee278915c9f0b02bc91e4f278a16485a787c10319b13bce0c0908c9d6f018c7c24e8b80c647f2733c3c7007e01d271dc04f1e650a3e30390a285130a3c14480de9c2f13d43c14e0b80b63c3c0964e09809a01fa6ffc7650afd37ce02d83a09bdb075c2bf4da5a17218ca6cac26b2281359e27e85409acb145c7964d4d8b7e32d42d1440b8122025c2054d3d827a0bba54bd23524c121ee2fc85fb022916862ff85f705d902962d08602804f0294013887b03d2498c126487b814a009c0f4824d20f2029401381e910ea093443d850d0bb616048668a9723e534d60648df2982f443c60b8c44985f386c1078cb697ab159493748758ac21622438c62b23b51ce60f691908cb71ce471642db85424472013c2db094e009c32d812921aa07ec5ea8875002e21c4258886a8cb70b6c0fd865a95c3175c57085e085b707ec16d887b004e0294094817b0316477c5eac027025242446178bd5014a05ec43d8d34985f11ec2fe8c2e9a6b062c1ce925503ca464476b8ebb2486042c17e84dd235e18ac29984a4985f2f5423d858908963b5a5eac3890892) (ReplayFast.packedGroup 6 0x3404320895ea34b46949b38cfb2576167c677858d00ca042c675808b026e060434d8f61057a274c0ff81fd19e206ec9ab8ced227a33ca0a3c0712696189c3148146a697043c08685670c05167e37d859ea58f01c40a390158c4e4b1a7b7c02f0409167e0178202826f3dbc127802f04063dbc2cf8d0504c604da2cfcf6f049e00bc80a40a58b3e02927b7ccef04a633cc12f8cf7049e3dba2b5c53d082a41f2153c0710285080615382010ad51e260c2806321121e24938867f0d061c443548131002633ec209877f04b6162c9a55271a112477e03a83c119f51e260c28009000a00f40988ced0d66459438d858b0efe33ea360ccf7030a33a40c08ceb021601c47624677883e16341d846718422477a22ac07103ba03e41ec854f26be06d21d9c07120ed0306060818919ee1b04038845481830f04844841f00ce097404680c10ebe1a74780867f0e3649c41d9858d19de459463f8ced057a00f403b867719d2122499290408767023412e841f24e2019c844869b1ec21a7438d83c100e219c49ad83b319d211fc33b8cef0f12051a938c06721121a6c7b0869d0e360f04038858b0efe4d6c1d9801519d211fc0a382bd03fe49c2965c25d043908ae046822b0dbd3a2e74583ae80e301c467d51258e6610ca844c0eb033501c6038818d19d141be03a800907613e861dc906880e333fc209807119de07740c58191031e316c6758d0319ee03ac24487909b1b03a40cdc1dd18b504de9ac8cf680e3063c67b81911a0601c49b483d680e3063c67b818b19d601c40e6908919e101c60ee817d01b2316c038915922d60824676936519e20af49658d05011a09746748cff1f4203ac0c591251d6d01c62cd8d050336166c6828cfb083e316c09b80710322340a09bcc5b018e036410192b3038a33b41098cf320de316c67a8213069233ca038ccfb091234142c5817d057a04dc359871b26b60ed4038800f00263adc131825d1b1a33da9b4c0d920294d96676821326c9066e674819919ee066c8d25367882e33fa9adc489076546d61e08cfe9e8b4acc0468cf09e130af4101469781d61a5a772c0f919e536369ad8cf08cef099c8b28209259633b21abc41106ae0f721ebc6531a09077667d8d8d1a0a4d9433b8d01269a03d42518cf91dca33bc6c68d0524aa0f5c8da81dd0e3233a47b08f45057a3c240dd81f9041a4d962ed8cf29e133efc676477984ea341406e80d90ca614dc6814011830a018c16181390e2a3e7c363801103fd04e6005800d02711a2e076824f04e609bc6778cf126a64d5c676868b1e121de2171cce905c633da141c25104560a0a9b1ccff1f43104c67d47a786821e9a140c25104563e84140536188fe12241d55117830e060c88b5333857a41dc67a52ef99ea3df4676425b811a096c38a52cb841e49c667a82dd19dd447e7ab911ea4af066c0a15255849e0944129825719e233bc9658d04a23308340dd825301da109c2128d0319fa023c2098067205a495c38c8f971ec21c540fc818703060af488bcce9214233aa20dd02d00ce33cc0768213007a01dc33f87111eee4464677825303764d440fc8d05057a109c2128d0319fa106c91e8187030611fc674911719d544668168cf301da084c01e80770d121ccc34386e50cfe1c4420791190b1646cc6828427084a340c67e808f247a11fc2448ce925de4a1c1718ceb19ee060499951b399e6084c076825722d60a0c1158cf0a233103c0768fe119fa1094682851b8a3610e280bc0f5059e316c8168213007a456a360c34119e90eae0a48ce883bb3b94677825301ea019c33b84a31a0233e41aa8cf51f7e3b9c67680370376083467f841301da49841d587130e3233ac3608f6103f20af41618cf703ba0d0c88a8cf09dcb363468282750b36081400f8ee69b1b17349388ce91dca36346794ee5a13633e420f90170cee34048da87191ec203d478580831dca33b400f911904ce16a4102511999de09842c681bb03fe33d4161834919ee063c22a4d8d81ea3b9407a84a319f2405c20f8069009e33b48d98cef0cee020c68083b7236a33fc3898f9701da3e0439884350872363429e8d030322108c92a911919e146ce10691870b1a1c647b091b2a4e333fc0c6927119e611549afc34919e949c6682841f202e03d42518cf906aa40b41d78f970e62063433b80ed24e2340421c8d8d0a7214f426a8d02a4af48f480bc47f0cee3404242901687af11fc1eb9257202f33a40c69016a4af11fc24284891a02356468143d788fe036c2138d03090212246808ce907ae050c00e807ca2b703ac03b502d87820efc1dc8c5b1a023b8c67c4779845640b2390d35319de071407687210e5a1de47cb8753083e019c1e084390a36162c8b5915919e209cc8ad8cf7030a33a410386fb85ba33d228dc3c1083e1dfc7f083b30df633f428d92571a05466e12e919aa6bb099414b8601047a0ae29add2b326b30b5c67a4dc5811a37129abc20d26ab33b467f9353a6a23efc62d40438b1a107c7cb86c707620054021535181da0984108934f878219aa9a6c41319fd069e9a68cf7030206146758ce9245e069c6a8534d82fa0d1c19852578826495c3bc87211f2e1cb41d8927106aa0f9c9668cf8a4af095c20985d09eb73d6c67a46fb86b233f41aa8cf90012003c12b80ed0826019c34e86930e661bec1f385d10b16)) (q (ReplayFast.packedGroup 6 0xb0c8084065857e33ec0218ce9090a340423f80b919de051c6818023005201940c28cf703ba153c1ae8c5b1a0a020467f935119e645041a291ae810303746ac4065817233bc67d81ff19ee0194134826f04ee33cc6788d05011a06fc2c69357236d019623f8285008633a405c8cef03fa33d415e81ff19ee33ec2428d0100c604dc03887150d060ec4032835b0cda08440404065817233bc0328ceb008633a40318137005e37143cf8cf103763c6488a8ced227a08a419b8f5519e50ec60fa83ad00f2066a0fec04319d211fc09b80fb03f907fe0218ce908fe02e4677813701f60b0c0fec1fd1a0a0b1475b4081810233b20fec3b3017233bc67d804319d2018c09b858d050a1c540fe8f970d8e4d5c0ff8cf3002a06ec1d88ced19fe0f047858c5a850b051c6818023005201c40478cfd08460a121d9c1471a0601c406e8536817302e41d9827319ee01946758113022240543bc40b9828e340c1d9826d19e2023409b826719e636340218ce904e633dc0c280dd01f600bc038900d01710ece0328ceb022600c400e8023005200bc10182050b2e2dca1aec4271ab10ca62118eec82a314e42194147805e051c677815104e63c240a38cef02a209cc0218ce9030e33ec244806519d6044c088813701f600bc82086b30e360afc7cf808d011e003c6788cfd076a162c10585bb05ca180a0a8c2bf02a106062c5820482a333dc67d80fb008633a40a88187091204dc7cf82c507ad05460a38cef057a010c289806519d6044c0178207040611943bc4147808633a40a882c3028e33da0a8ccfb030234142c6804319d2061c244813701f60afc09c8f9e828f05446798cfb030234142c6814700e24cca0a3ccfb008633a407d826504d233c467b82c3028e41020c0c2c5057e06020a8c04319d2061c67d8489026e03ec6c681511a0a3e24162c08d011e33c42dc8cfc82a336340218ce9030e33ec24481370b1a4d5c0a84181808633a409b818719f6122407d8f8882a33fb495483b480cb01940c040818102316a032c1511a0a0194677804319d205fc0458cfb026e03ec15f8cff082633d45bc8eb71a060af416187a719ed06060218ce900ca33bc16282c319ee0af4679818100e20cd2162ccfb269a33cc1628cf71b1a0544682804319d205fc0458cfb026e03ec7cf847f0912340c213905a858b06046c681511a0a0194677804319d205fc0458cfb00c604dc011802900e24d8c34a87910e4611fc2448d03058a0a1676180de830336340a88d0500ca33bc0218ce919f609dc1388cf719e20b0c9a6867282a30194677804319d205fc0458cfb083e06040a8806519de010c674826919ee0b0c15f828482a30afc67d841f00ca33bc0218ce902fe022c0a88181830233ca0a8c04319d20194677828519ea0b0c67b815107650a1667d841f008633a40bf8137011603ec75b415199f6107c0218ce902fe022c09b80fb057a0afc75b4065805e05440328d8d086e33ca032c14b02a20a14017832904da09cc6788cf700ca19ca194c1511edd0a1667d8043004600a40178071081e107c20e8d051a0609d410580df055204542278ec282a300bc0a8827326b2080a0a8c2bf0b2e166c1ae8cfb1a0a107c021814b10f633a40bf808b026e03ec018801d004600a40178f9f08fe12242428d031a0205446798fb905522dcc1768ebb0c82136c1e8845482a3010c6748cf70b3634142cb835d19f6107c0bf8137011603ec7cf847f0ef200bc3398cf102a2089c1148cfb083e010c674817f0116018c09b831d0509054667d804319d2022c0bf80fb026e3e7c2428d010912340c031869b0df21a5435b83290b3e0542339ccfb008633a4045817f01f604dc7cf84851a02122468180630d361be434a86b720e240dc2cfc15f066e408a1aec2bd256616fa1add07719e5001e003807684d708443388007800e07e20a3c6af13a502e67cf8065857a081a021ccfb028e010c682827519de09ac679813700ca363405c810b19d6022c1ad934d0d290d6e0a380431a0a09dc085827119d633dc678830104ea0d6a021c0b9028e042c675808b026e010c679826706ba33ec6778065083e0afc34a435d821633ac0a3804319e609a467b826519e20c04133835b99de06fc09b8f810441010e0218cef19ea0434087802f05ba4b1c103404380864d5c67d40438172042c675808b0086340c2108cfb030336342c6866d26a9010e9b38d8d033602e4032810b19d6022c09b871500e233ec2c6804303fa0f0c15e903d1a0102e60a380dd0192042c6758137004600a405c81830302340c67b8eef03ba35ac1398d0518b633cc677821119f619ac1e18d0109264b4a0a3c14719ee01c419a82d919e90b162078427084a33ec681835b19f9051e2cf8cef00ca042c675808b026e06040a382bf058a103c21384250d3a33ec6818cfd0e4e0d6e271835907bd0b160a3835b057e042c675859f19de0434087936300ca01c41ae86030b6e0b121aec4990a6d0d6e0a382bf021633ac04581370302167c677806526c61a743938d0306b633f427183df06b233ea1adcceb00ca16e4162c6d319e1051e0a382bfa11233fa0a3cd05021633ac0c0859f19de0194045813718ae051c9b3869b0e2a3d847cb91a508fe33ec2c691871ade0ed467c83b7002a0d741ad81ff058a0afc5b38cf50ce6316c3c583c30c62) (ReplayFast.packedGroup 6 0x3840ee807318b500de005801519d233dc0ee8c5b042600dc67782c3103100de7a2800b99ee01dc6778037018233e467f8011011a33c40e6808f19fa001c062927319da002c15e801519d2061407081dd18b6024c0988cf2826f153c194413182623d9c96240c1806e002c00182bd002a33a40c2800701c2077462d8cff078e45a403a4037802a33a40c2800701c203240ee8c5b00c21d7c38a867f1f2e33fc04980c119e633e401b821319da456467d858b00c9030600a8ce9030a077462d8061000e03843af867f018a030c008809319e633d416982df017233b480b8cfa8173071488f409383ba07f462d4077857a00546748cf7030a001c07081dd18b601843588d27042233b46798cff004b00943af8eb70cfe00148ef4025800e33fc00a8ce901c2077462d808d001633c4098882b1e0233e43428e66802b001c07c8cfb026e11fc012867f0e2201dc679809319de094c0ee8c5b04223ddc0088cff08260ebc00a81f9057a40ba03bc1dd236a316a012c01100e205040ee8c5b19e6024c6778211026e11fc00380e1018a030c00882bd0c5602e46818497092634041e181bb00ee33b401f80251dee447c67c40b984a6077462d8211000e1074167902d054e09ac004908b0d99024e00880710df60502040c4b1096e2e92003c00719f500de01f83c722b50096008807102820b5467a400799fe009401b8cef04a6077462d82111b1a01c49a880070782104c682808119e2025413880df00d633a40ff87b90171020601b8cef03ba316c012821104a6104c1e093511a0a001c0df808119ee09dc06081ff19d2420c049809719d633f41ac81470daa1c94110814f07bd07fe008807102fe33ac2ec848b0ca1030601b8cef011a104c0ee8c5b0782009412982111b1a02e603086c4810300dc67781bf011a104c0ee8c5b0782009412982111b1a0184008807101021c5482386c708fe0afc0fc40818826077462d83c1004a00dc677825304220044038818519d202040fc86cd1eee19fc3388009028611fc8454081830a0b8a01bc0251b1a077462d8037049e09d41368d0519e233fc20b8cfb0782020467687210172162c2e840b983ba316c0128d8d006e093c13a8d0504da33c467f8cfb078202046768279082e02340388cf501721edc2f085550369020601e821300ee1a1c372828280870aac88f403799fe00940ee8c5b19f6104c021858b0b36341412b8081006e084c67687210ba100de6c681dd18b60a9c01b8009007e00f43bf8cf919da1c642c381c50dca3f8c0f740818826077462d83c11b1a19fc34487110e66146a021ccfb004a09e40ee8c5b00e24564676803d04260a9c34386e5236608140ff9192804b33cc0218cfb050a077462d807119fe42241e08413004a33f47f08f970e62020467880951ffe33bc2ed84351a0a44c413082d71056083c676408199f60a140ee8c5b19fe009467e8fe10e323d84162808119de09644e980c10cea0b8e15e8f5b19d1020610c8025008601c404042c58432009467e8cfb19fe010c03882c519de020622180810b890b1614281dd18b63f843898f81037e096433a85db1a0a1b0496582691fb90afe15e82c30755030620981dd18b642240308cf5068233dc36082c304b61b1c4e94025808601c404b8fff19de33fc67d828503ba316c2ed8d0504c20b5c1078ced19ea03041488f1b0682009400c806b19ee07bc67482c30b4a0bd442340c18bb6341467f85df0ca2077462d826105ae083c676826519e20304681841321120a1498d8d6319f1099613291c2808733ec14281dd18b6103c83c82bf058a176c6828cff05c633bc2219329049616742d485a506b633f42118d03018233c49ae80430c050d6e0ee8c5b078242240388fe11f2e1cc421c92a3086a14e467c83e7073e14340d942e38452103c0ee8c5b04c20b5c1078ced047a33c416ec1bf23350b5e0ee8c5b21124d3a162c291057d092e9598f4b04950afe9af8b28854f0f048ad4285850a33bc2ed8d050b1a33ea142c58b00e2099c8c9828526522ca2142d16524f231fa115cf3d0409066e7628cea826f0044153406588260ee47fa400799f633bc0038ced045634149a8819a800f094c0339089081e032c008807126a63414212842719fa340c0478359205a019434d875f0e2a3d8433f8f97075e4d8424082bd1a02001c8498c5a80cb0044038818719d207740328c5b247a1c6438d8f610d1204dc003422b84f2037403891190836316a0ffcd05084e340c0339089081e07140e68ced19e209441159117030e062417141fd99ea0af416e82d719d21e2467b41bb807a038403b81a784263b920a3c2111b1a1a0c03c4137857a050205ccd0107863df463b8cf705ba33a42428185264d020613a859b23250196008807120c9010e1698cf4802333ec9a68cff01720afc67d81dd205a316c008871b0d1201e2008ccfb205a00a401180811a0a051c68180b903ba316c0218ce9026e018c0328011057e0b148238071084e037c018923d075e33f41aa83e519f20ff40d340b98102341405c8cef028e340c011802903ba365462d821119e5020667f8065017233bc09b8cfb0b1a40b46b787190ea61742008c065017233bc67d804319d204dc15f80811a0a16340088cf704d233cc3458cfe8103019405c8cef008633a409b80fb04ee09c467b8cf1030a))) (q (q (ReplayFast.packedGroup 6 0x2b1a6acc4252355349e2ad918a8e97145c3a546598c2a145c32c416581320592688c31b1e5248e2670cce122fa48e2089c15b213e044c2524d058de61d2418285f31d91340e4ca85c71339340644f85c7115133fe58285c715f533f691a80350ade463a016c01b005919e618e8cf288b319e422c4cfb8a2e0fda20dc51708352ebe3a8874f0dee1ecc5d74cf98a564cda134c33104d23b4267bc25301da4bd467ac21123a933ce19d8fbd1f5d33c609e81149347268c27b8b4899df3c9495e441b829a13dc20d4ced819e48d467646fd863e1bf2675d019063a33aa676c62b1ef24ce2675c32713251ac622390e48bdb0c743ce8ed30de217b43584baf975e1ac2674cb6109fa269a670c31b257933762ff869084173ad4105827523f90b46168832c87ef0c7433e43ed87da0fc41fb8d6099a704440ad4c8d864e3eaa62ec3271e591c8e2e3872288b313e422c4c5b85f642421abc3e906ad315e2098fa0986709047984c278a164852606c0e325812f76148824697af12049334b798cbe37721aec17306b92a8e0448d10888b18ac222406980d238ea40ac609102917d630485f4953b019c779463d884e18f2532c5c71c7d1d2e27c874a8d630c3455144ab8d6212aa4e9c4f322ed21ee5ee851917c5218e0788d9a80bf03c402f484780b23cca415c17f259d17e62fc8c5c829f053c67083c3077e0eec669414f829e20ac1e483c519b520ae74f83cb19a1053e0a78ea0903347bc73d47c98a0a133c32f85568f73198c82246878cc21a1a3d3c27304111e7e7dd857e8f2313ec1bb84b721cd1d6e25d84550eb21d6c3b2878f1ce6462a272c4e507b64cd238fc71f1d611e2637682ca8c3f146437245938c3e0eb42ad81f50b251dfe30e916e8ef33ec43df47758a1a32223a9c61121a91c9e27b814d23951c8e27f90588e4318146d146fb8ab647b237cc6070ab6171c77c918a8dcb33148e3929c829f053c75441818cca060236ec7a502811b5618b809b0a061b7411d46d38c0e18245eb46cda092180a363c1e923e51b162e592fc8d8316bc01346b18d6212cc6db46b1923612b448e46af9b26472449d46ad811a3e8a34ec55f21951a6e250810320f51a4617682ef04e608aa345c2f721091a1e17d8675856617ec32146738c0211242258ed710ea11ac15c4671854230322efc29b0f0917463b891ec8b8b198417d8de6886b104c21a459f8952378a2cec04506f21a4404f45558ab217a43e485be8a5f18dc53287968a3712c43df448b863a3eaa232d0330b85115627d910c888710f430890a2885712ec215851d1e2910de2cd92a488373cec3d786f30e924844182440f881e25f4186897a881f0c4c18789a2876b0c5c1888a9c86e30ed41b88a5887bf007c017812c86e345841da8371149d0f5e02d9062876b218c8b043b380b201540bd421b837e1ab410d43b1a2de1dd48f643ab8cba3cfa1ccd0bd24510d76078835b80a602ca1a0c51723990ca62e585c715b10b9660385cb15b50b8e2a08dfb09c90b86019822704e2123a16fc02f003a07ba16bc31122d90b5628590f685a7198c76542cf8bae419a162d25d05710afe1bb81c2852f0e641e742878c9e1032142d2ab24f10a0e0f38281824a0ae213bc2a10566436c0f3813d006909b6150927905ea4a341a882eb00b2459a135c315061a26aa133c5011391096e978893e8443025c211913e83ff30cc28c8c4283fb062c97141f9839a25644a084a9129507760cb852e839b0734902893a839b12dc6c841bb925224bc25b8934834f49642df419b81b208120c0c29106a1053e67083c719b9051e0c581ae8263433496485bc8237111c97040c5862e172c04d8503047103061c592d4817317348fe40938d46046a03cc31f229d01de15c807386d637b2038c50d23310196189828e806f079c09582b8804b46848cf8c26802b17fc2fb82ea802310540c4875e801b09dc8a1400b820a49ba003cf53063e0c9c479400584ce3d2c94682968007000c00380f924aa33ca001d3630006002c677800526b2001c0ee8c5b1e9a069c6764005806e1a1c372867f0e22000c0058cef004a33cc00282e105ca33ec0068ced002233c40e6824d1e31004600380e10505003600382cf019203140618011038a02e467c818100c900160038005002a33a40bf8ceb0006002c677802519e6038406481dd18b60044038800d19e20a04977400da292069488a4005801633bc039801519d2001c07081dd18b601847bf8005007a3adc67682bd001901ce00880710116066a005c00b000e03840128cf300e60cdc143800b006d01ce0018007019201c41984037800e0b3c07081dd18b601e48168cfa804b03e4003400b800e077462d82111dc9000e00a8ce9000e03840ee8c5b00c233dc0c2800319e633fc0058cef0586349c0128cec8017000c679800b19ee077462d8f4b19da00f4003801519d233fc0c280e100c24acc678825b0d0649c2001c00b03ba316c0018213042201dc67681c519dd000e00380e103ba316c00a8ce919ee061400186b119dd000e00581dd18b6000c01e8ced001b071400380c90405000e00a8ce919ee06140ee8c5b00c2001c0708f7f001633dc00a8ce9000e03240468003001a33c401b8ced038e01dc039867f1eee024c6468cee81270b0c0fc4077800e03240ee8c5b0422080c6774073800e) (ReplayFast.packedGroup 6 0x3c6a65ec0171dad328600b8eda81bf005c06f4035802e00d264bc0171d7531be1bb89188ef314543bc4b53a63a26d418b8a9e956344743c64a3b861a0c444da486d8b922ac22efc50109fe27122b9c611087a45b4318878d0e6e177c2b991c490d713fc1bb87910bd217ac64b81c2907b1c8c86247fd96a62d623f5c3db21491fa60578f8502f60f6c89747e7a14a16d23f0c5671a99099e27982668faf3cd48f491ce8f97177c2b985448ddf0e748cb847a8a9302dc893805510e9146e1af83a2870b180c06ac017206501b61bb8b8e80d70e143774023802e049451d40198206050a00bc0d500d60bec03580190046005c65e886a802f005c03642f199421634668406d80d60bc43f5886d004701ac8de801900d6152401184d31a66035403586611bce4572011c0d500d619846f385ab00da20f4712401988fe01ac00c91370fd5006628d87d700321fac035851905e1006606a806b0cc2008c00c84d30c8617ec0d48d1e8bf30ef471945498a92129c03582f10a2644d48ae454981aa01ac17d84a701aa01ac33080230032190c2fd81a9056a04b428dc5050a91072613081c881af0d541bc40d38a0a136a035c7d70fc21fac03587fd0962146c3ca875d21d61fa2035c7fd00d61f842fc80d701a61f9c2999135094e1f2a2fcc7e118dd01ae06a806d00d60bd42fc90b91c9a1f9c3fe806b01aa0bd403682e906321f8485f87ea9aff35fc15c4d91825242dc30092d699cb04a485b860108ed1f367068ce5041e39023e5c7cd1afa1f2a3f0cd910a0e14142a987e0995332a415c4d91a15e03526c6c60d0a06092a654c60111111fde32785e08fa71c148a740d58fae16cc06a87d700da1ff417e8faf0f163b043e98f3b0a2636343f3862b226a32a42638ec70fd61fa432c87f68fa71f4c18e87cc9b1b1ff47d7878b1d823cec29087e89aff180423d4d6f82522742334c6691b65221e258877890e7180485b483b861a1c8240fc5ef0af51fc6057824c8f23171c3c847e18b5e488a3edc5c70ab6443a06ac7d7103e1ff441d87e123c21f6c3f384cd01aa48b43e547db8a0a13347a086b1110e4c3c3ed836b0fe21fda41dc81f0ffa1f5c3e9806d00d621cc41d831905d20c7c3e5483b8fd620ec6b787e69077131c41d4d6f895a1efc3cb870506760c343e648738a72478206ac7d301aa034c15e831f066621ca6b5c1291bbe4b5a439c06b1ad636a42428e709077479489a481fa37a1f4c06a80d30b660ccc41d85a7063e005c03688732216207a6b5c06d00d635aa41dc5b3107535ae95b8dae9ac7045c62a4c8f8a0a323a6b0c5050aad34ce26982f09a3313dc9454cf58426329a669c6691b6132d602d91be98570c3c188898e97f3017484a4bcd861e0c444bf4a978b7a170c13881d294f329e418b899093a3143423e49cf863645e2438c6630bc1003e993800f1d15209e044808f1a31205631584a11042180433547ad8c0e182461540a188220fac2198fc101411b2e26686a38a0a11f234acebb08f519ae4388a968cd319a424484831d2919a674b84851d390b6e1b282da883f273c4ed89d111262052180c31f062a3e3a13ac417087109660c88556843b13ec85d41bf837e096410e42518ade08942df424b8c0a3eda10fc08b0f59086e5e68bf706ea303a0e4c0e30cd5046628184ff138d03a65fc850109fe276a04ec3171521018e20b8e02800b0ad41528f37205e02746bf8dad00c6001408c8e531e6e0aec15a8669039208a41208cd31c8e3754046825102fe406c65f80e90496086c1808e23040609d4743821f0d2a107c73d421f9f02087a125c0e904a239bc7a68e2319ea3e6208cc005013a04467c382ba800b0aec6bf8d45008236b407e809d000a08a415a82a502b637540b081111ca603947ac4111813a001415a82a502b6375479b82291b5a08f41258e471c463dc410d8e6e800b35fc6a280411b5a03f404e86a31ca603e40028e231ee239bc84c86ab1ec6044408c46a39afe35140208dad0d46071c65a913b1e32388c06c8e6f05861b2c6ea816101fa410c7bd46cb813a427415a46a39a8a35fc04e8e470d4604460b08dd502b6044415a46a3845a03946bf80411b5a03f47ac4669813a015407880b0813b363404e436d9e0620aa04ecd611afe32fc01d82bb1e6e057c6d680fd013a34cc08c8dd50d3e1a9435486b50d0a0db47118fd31f3239bc81d8e5286db3d349598e6f20e2391a04ecd7f0076057c07e81190d4a1a14351868f0d3e018415a85fb0c020aec79b816b1a8a02240718c0d013a027c11486cb104e394c73b913d1e960db472386691c4534ce15a82a50576180479b815f1afe06a40cf81411b5a03f46b78dd502d6351402081190d3e1a8c35286a90d1e1a146c68cbf1ac6038c6b58c0d013a39bc699822925f23a0c413847f25ae135a6c6cfbf057535be15d8d6f1f7e32fa6b7cd7f01fa0aec79b815f0076046434f86a50d521ad43428d6b1cde3f4c8388e232566391a6b5c3451ca63e647a68e22904f072402e88269ac7351465f80e31afe01040af83b7205e32fc6bf912d1b591b2e07e80e50082046434f86a30d521a3c04e822d1c8e32d43658e23213239ba6b0c2b51e6e0a948174d33878639ea608d15f124d2b9604680891a6510a624084831b5d1026204842908092b1e5638c110b962b92563c5c90b8e)) (q (ReplayFast.packedGroup 6 0x3c6a20fc893083e140c27b8bf09ca73c9498b8e9e883f192c4498e53083d3d4e4b9850314b13be6188888e9d47130c86c4e8b8726016423e4c379d4630da6d7c0071ce12a6e6d78313061a2a6a740cef91d1530e67a98e80965f183c5974c23864e28b20ffc1ff0a2e30e2444c4cd03522222604c129241926d64da8c2318113a0674089e29e4b4c5c4f24ea19d423c944df498d9f0226341888a9a9f030c5c18789b09eff3dfc4c6831313813dfe18a831715593df659d84b7164d3d9e2868f669ef304a46b58f77856a3dbe1c983811b593d9e31384c3088e1a6c90645f586ee17d27b0c30f11991136018844d20f53d7630092329eb70acc15d81251b593d6601182b89eab008c6d682b49da73b4c27e850316353a163258e84843b087452b84fd12d53d4e28084ff13ad3d3e15982b505be4d1a7a6d29516f937561518dd49da7265427d899a9da33b4458a8503132d3b4628084ff1329296e76985011da125d64ba850314b52cbe3088613165d3d2e27a84fb18853aae75582469e8b03c41244f3d83ca325a799c39d071200d2798c50309ee2c62795c69b10053ca64f984f513ad3c9618b8aaa9e3713dc6014f19863e3c5e25d8dbe9e2b183432b4f0984fa1daa781ca130cad2586188830f12c13be6186831315313bce25c893c9ddf040c92b4eed88f2005c772c50509b93b6e083812c9daf325c23a4e879d0e302c27f8c249da7294c281896c9da313fc4b54ea98ac63aa2764c4f70a06301275dcbc908f53ade25b84ad17f93ac62a388c0834f45ac0d349c596d212c45b6408181022ec42568ba892ff25fc2e589c49d5f06547f94eab9fde0922754c56517912d5e5ab89469d430c4c18a898a9d3f13fc4ec4e8b95560c3c5a64e8789f213ec5fb4daf955a0c3c5a747bd8f7a2552682c3811b5d1b9e2e391d686430c84373440f881e3414188831715153a0e019802103dd3a062818bf49cf7111c2524c37986e3102611c4ff184539de78782e883ab07542e04e7585420bd493c92ad05d539ce17a81809ccf13e427f8a569ca713d44ef4b73992e2dca723cc1523e9376e15a89a52691351625988bc979304ac5e44d05862a103a5bdc4f309f22dea65ad2db08ed2fa630684f10a2e3c5a082c10502b52f962908c9297c717247ae4bdf89e21de25e9c2f525411d4e28c8752979b4d241ef813d10291b562e586d49793048c01a4bc784fa3f225abc4ad1279272628084f313e5271e18c90be936b13ec27c8bf4934b040c17748878a32221a448ce790fbe1daa3fec9b50a062e322b4c44d0ad11d5628b8ab28bbf2f1c6a289c88233177c08c8bc48db30c4c39046b186220c9c6b28517029a34143d7457383ce00d2293c1bf124d106e0c78f4f035d06fe3fe8be511c606fc29385730d6223d45f4891f06220c9c33286050836223c2e3907317911ac663a81be8ae71ff444e45278c6e1e34379889d11ea0c9c1888bdf2579099e26086b0837f238c3fe8267037d106e188841a84cf224447a90e906221bcc5ef8fa6837f238c5f287fd0c6e1e344d288f5037e099c31b878b064e1e3437983111f4e05347a385cd1d822d5c5f142678de60c444e38fa6837f18dc3c686f306224b647d3814d05361e2c3748613064e0b2c6be8f47084245ec0c38539138e0c44302826717a62c3c2b981bf0a4e1d5436c49cb862e0a3a4d2c6370f1a272c4d283271e8e17346d38bcd12fe099c14747cb887e1f2a5f2c7fd1c7e166c679890697bf053448f4b938b8e0b5a585c5c70e411ff63fe8b0b172319948474b118c6e1e543ae90ec96172e445ed8b9116162c4419386370f163b044908d65123d2d5e1938d6523e22c3c6d38ab296232e445ab86370f2a1d748768b5496172e445854b0f861e0a3a585cb0b0c6e1e543ae8b1121da2c3a5c8c1a90ffb1ff447a8b91120e2e4c297487b90f6145c2908bde9727129c2868f2b18212e4647a87fd120e14bc25388898252376c44447fd91c61ff40fd8b9117b614ba5c8cc19172635f428b8b908ffb38fc0fd87fd16ae19f428b8b54911f053427b888e891b12340578cb48fd3143c3f449c79d5e2f92133c267138e140427b8bd29c7f2e1c57c8b87064e2d0a71dc607230938ce27e824a9c1b017464b477989621de2701c14d216537ee223856897db325c23b4be997da3aac5f44bc789ee140c5e34d4589ea271251dc47b1afe112c22481e703c600d22cdd31f14762d0a2cac59b0b2a49926a0c0cb01b606b265ac50d08ee112c43443ef87de32d41f583e91a8132d673a83f31a850fbe6a28e8107de39da246c50d08ee11f42258449091a32d24e8c47b13a2111c26e4cb5996a0e8a6f6c18f22a9379e94392b09bc742849584ddb8252376a6eec5fd0b45376e30092009bab0f7c15c469583ae441a00bc0170d29205600b88148cd7005c3354cfd802e33f2423c017108d33b600b8cec8ce7005c3394465802e1192162c01705890e6600b83988443005c1104277802e09da2b4c0170ad10b3e00b82ce9b8b005c88f4043802e010a6dbc01724e5003600b800c96e7005c5b94db3802e42f2386c0170e190a2600b82889b2b005c6ca4451802e114239cc0170e7119c600b86709b5f005c9214dad802e49726d4c01724a1368e00b92348707005c1c14d93802e45026a6c017200934ce00b8dda9a3f005c7774cd1802e) (ReplayFast.packedGroup 6 0x31d426e858310450ff6087866520e631d42d68cd708363a0c23183fd0c86053c7a88ef510f63512231d0730ca218e4231846f056a17fc5708a9703a64a4c1f2441b883606026a3d2b3086e47f26a2c8cf1232351c44e46738ce6446a66bd28d05f211bc87e4cc19f5a2f9a643d2e7234e0d42642ccd7193d18fe6428dbb0c7d30467a4916506a12ae64a5852112a518fe31f8c86904714b40a78df48b07160c608479b9a8a231a2fccdad2125160e8af90b287fb377c23c4365904637f2087cd770cca194408792791baa0d942c182fb0f6e174c2da862d0ac221d455c8cc124be0ff493a4583a4f2199415983510bfe3f5a1b2c10f1baa0a442ed90bb0d0e2154744410f8bf20bd417d832f05560d0c1a484db09561edc2ea85d70ba610dc2da862d03d2161c2c1814f0c061b5c89d81ed03d20cdc70c8365209232f4818810f10f63a746e18e4105861e6a2fcc6650bf24a3415a85ff1cfa0d447ebc18f15c20cd273ec6650522176c89e90bb217a3a222fcc665022e0f7c02c812d005200c473e83510632063c3db85d324b20b3c0d584d70bf23f5c0a74e7d852239f2744cbc123fa16d273ec3df00b249fc0f74e198b86417c2b781ee9b7b174c3db4cdf8f823792660cdbd10c6451a634ce7d18d2330266bce1f0782388a2fcc6af0bf1070666b81c119bd37d643d8e889bcb16fc2e0809701a933d66fe8526993b33d48ec8c9d042237d267ace1919ea379255cc05b1db52a3653e8abb15724b7c54650d180b60e92586c4ab124e248c48d8919161a20f2865c14f1ca94316491891b1232299448f50bd8b5a190c2fd8f4ea177136c26b855321ed395645b8925124e23d496f88e29493053c293484780b23bdc30188470ac607ba2fcce5514910d2e2fc834a9c730c443934e318062008409642d785ae0c5c4654cb1819203640d74c638622232a630c96122d917e62fc83c7078238c22fcc5f91c71000e01d80390005317e62f8c6307723182524d101149132be65783b9196136ee1e383bd1b7542e602d805d057535fe20d8350865f0bd41974cb99f364bec5b38d7e987f30fc2908c489033206465c91f9197d42ce4ac84af129532ee17a832f1b510b1e1638cbf077e32ea163c3c3058d428e7cd92fb057542767cd92fb16ce426615c860108f1424e5e482b4a123140427989f69973478c1dc8cb89f3b03747ce508b8122025c203502785660ad402c8ee0a01b43cc0f4900d057515de30487870ed20dd42bb85ef204d165e2cb8bd09e973d2c60284f1181527c627d84f50a0627c2844d0890a0613d44c35089930213dc5605083a106140c27a89aaa1072d7c27b89a6a0b7416c5cd84f7136d41e64b784f312d926e64dc84f7174d26fe4df814d176d41de4fd84f7188541c64b884f714d93c4e5ce837717513afe25d8c351e263afa798c1d70af5207e1b581d7103d2656798899509ea26627fac99b09ee2cca670cce11fe941b65768af115e621ac57547cb8e6e1f2a833c077147541963b287370aee17bc22f4fe7895a20f23f4cc550a8a045c3f44dbd83d20ae46de85ff1fcd36f60f4887f05720b142ff8dbca0871404821406d86e601b282dc50309ea26ea82ccb970a8a2e6a051d30d1a9a028c06f441f8c8e107a5b6c5ff054a0a8c2c48387073600d25b0cb6d107a2d825f7cbf309622fba823c0eb00e941168ce909b0499410e27989baa083078c16244f9815e13e25fcc31517f140f628084f3114940ee48584b71221228e45384b1114540de17e90f297f30c7c979439983d20e441cc47398e722fe2039c07324953d762fd8d6b89be3d7239ccd6b10360e2439c503392ca45fc513502d871236b2811c2111c9d3c36671845119012fe6925812917f235aa365c6cb099a3c3280cc1db151d405e1868313151d3de6550830f16893cae2fd8f5c9d53189c22384c11e55338618a830d13211b0e86893111d521b0a1ccd153073216242ff8036852f180414b41bf8c5e06fa4e7c30d19c121ae25b886a84eb03b413a40bd8c1e273a05dc0bd0175398e40d8f7899cb143467248278116209a3d6c6050f59139627884e489f313e473150158c0e1e0a1d8c61d07610b8e27882e2868313c41a0501185424d22031c25700c504e62fe91a2817702ec09c46738fde19ca1ccc87f07311ce639c8f5aa01b016c836409da01a0c4404e500d93520c3c4c15005862225e27ffc313061a232a44dc89b062a0c3444c4ff595ce0c444c9489b91360c444794ff3937a0c445a54fef86260c5444b4fed9fda26dc18b8aa09fdb0c4c18a89809fc73f8c5a28311136d3f8e18a830d134d3f8631385ff0b45309e30082ad184d3f7602d83a69fa70dd41b989289f8300dc8f54fbf8c4e111c261907a9f7b180c7ab846b1be53eee57a85c914f53ede79e8844896712cc486407380e635aa7d8c81b1f4736447b790b69f43075c158920e9f331804613cc27052f0a8c5e482971b593e3e5b584f116d93e0627e892e9e7b0e4c1c08bc9192e4c2a23ec47508fa11245e4496192c2259418b8a028fd30dac3f44f2993f20c5c56e498b931626bc18b8a9893170c3c188898a9e4b3c944d7831516993c961868311137d3c6e90c8954981314346044e6792aa13f445449c9939224f2530ce6714c213ec5294e9f872204a46c892d703da3cf2393c4410a421c9a449cf290a06))))) (q (q (q (q (ReplayFast.packedGroup 6 0x3b2c0f48fc0851318ac1508285251a49e48088edb204e00a417791650abe31c41a485290511097e14a8667016e043c0d1825f0ca2154c2a5849c852b02dc08782950cc2188c79f82c1251a0a1415083df1db6409c2d0859705dd0b061608295858602dc0878295251a0a141a58665105241cc21b434b821e0a54142928d24f20b0c05b862b0542124422381231dee211c98881ee86930a847a7434398560ed44d9432f940231245c58ef916810a5619780b7021e199414a835106860d2c1a643438cca30b42f04295865e02dc087834d016e0cbc1a482af021e0a5476e8342869b3d7415a4349821e3d74159432f9be20b0e05b810f0cca0b0c3118f3f0b4e0cbc1509011204e113c348432f85860b0605b810f0c4616b43328f3f05820a447a78d130c023c14146834919a10b0e05b810f065e0a441619279251a0a14150862b069a124626f902710423b6a21bc2a109be2f321a6c62b0542111c8c78ef720990d2e81a91b88687137c813849c85870b0c782832f016e043c22382950522344c14680df06860ad42fd8349831a364c2524343865e0a4414682951a26037c0c6810f0cca364c643849c865f199405b8351031e043c0d780c3065e137c160928d050a0a848c7812301a90cbe33280b706a2063c0d780c31e0a043c1609279251a0a14150832f1dc2111c8c1432f8c560bbc0e288148583199405b8d7e84bf40d481542118a1e430a05bc0b704220bec0134211816e084434390c2842302dc12f82fb021e07040d484de8383111c7c840b7869202da0c2c4711c1504e618b809b1bdd03961ff85bb049102de087832f030a0aac07282b1016e437c2c381e903ca07b417d82f520620d341608f050f6e04e47748edd093904e61a18c7717b60b0423f80c701c203c4299840707b616e40a7849d2142070409c834b151a0844695822d1c250d2e5238a51149637e4526413998f632446538cab18ca1ae466640e5816e0bec33285b5030a0aac17a810f05a641cc26f84370696113c817849d032204e205bc18501ca161c0f281ed016e043c155832f05f60bd41a690af0aa6432a072c18505560bec072810e88ef159c0ad434d8abe056a1a5c5990f6d07067328e591cc237440e08e42816f02dc161c5112185056e5678569006903962da8627214a159c3328f730d9902de0878447030a0aac1a685610c0607a40f680b705ea080c63b845305620bec23f85870cca3dcc86c8491092a46341f2803102b60d0c6588d9922762a8c0728e548383104c54e40e58c7e0d2c07280030382094e07e873c8383479c6c183bd1b0d03960e08c5f08ee03f4161825301ca039c65942c3883a105466d42538ac632bc1298f9f0586168c66345639cb6332c12a8ff888ef31cc63c4463940e0e1e54b85cb14890d360c2810f0556080c17d85b48407159c98a4185830a40c40c282030cce328a101c34d030a0bd408784770b1231d47058202869b0bec6de85b484bf0bec1a64185830a097c3618dd50cca0bec36184df065e0bd408784770b120e1c1cd8dad006a178415c810308c6127223bc5fd0bfe17dc34d82b884bf0bd4087825f057217ec17d8185065e309c6b5425f8cca11dc02d825f025a0e9601883a488ef0bec12f84df069b0bd4524425fa0e6061617d82f5021e061415c85fb054a097c26f834d205e178473d846383223e9212fc2f5021e0614101cf2b0571061619782fb021e0ab40c284df1fd604ac2b1915308c506161ae82f5206a0d0c17d833708ee2f6c6ea8e0b040621d464e837119aa354c7028ea51d2236e472e8e3500c2022412f8185058649dc50a8a17143a28843ad8a1e88ef19941979153025611dc6d98cd70b1111de0959153021e0ab419782fb08c737ec2da43fd918e12ec460410f87fa043c0d2808288371a1c1cf802d209e04a46728e0d08ed0ff6231841b0b5a0ff4087846308361a1c87b446387fa043c32184628d0f1434287839e8c87199417d86430b5a17ec8fb82b508cf04a41cf4463a1860ff4087850d0a1e009c1cf441b821e06a426e43fd8cca1944087850d0a12135c1fe810f0b5a009a1fec3fd021e143428486af0cca106c79b82b50bf6190c67a441b82ea043a1fec14f05f60bd4087850d0a1e2c32087c10f07fa0bec20d909d1dca32e2101ccb10405106e1fe832f05f6043c20d82b108c6119a2b2d0730745118e0f2858703da118a233c3fd08360aac33282fb021e159432885b50a16119c63492128acb0ff417d82f50d0e149a21bc1c5086d106e1fe82fb05ea106c2b285a51ca915961fe82fb05ea149a2b1c5650ac532ee4c5872088371a1c1fe810f1976106a6a2c863249d32ee332801f006632ec66bc4730ca1106e343810f22a60ff41978f330cca19441fe82fb0b6a043c34382f508e60ae42fd85ff086e106a3f0c5d30fc110de7dc84370f6d321e237865098d316646d345658aca1622343c3fd05f61a1c26e814e8d0f43e408745638b1217fc2b18686952f29145038a5112d2140c4e5c3170e41208e28189ca8fcf1804224868797920ae22d1ccc90772332a231cc971dd90ff685183fc858f0b1c63443fd821e0ff493c82b3057618042fd85ff0cca1944643846f08e61a1c43a85b50837174c2d143fd821e199432883fd00ba11cc236928d056a3ed42fd82a5054636b43218db707121f9a1fec10f07fa) (ReplayFast.packedGroup 6 0x136c2558dae83f307e42f2841f003a487c05b8b77203e3b9c2d480e907b2129c21e441fa43e02dc2d485e503f20ae4084921f16ee045c20f862d0c1a180c2ac87270e42027453c898b0f1325844c681b70e764b7c1bb90188e4f125431992070f1a2ffc3b28ad5057e2afa2f2d15303f113d69808ce8865f13d41978a0113ee26844f789db0c0e0c9c756432f865e181c2f28b310e4e2cda2f2c88f12a50cbe1978b41189230fc2f28327029a33ba0fcc1f9243e157e2d480b6845f47f4866822701ba46aa026c32d25d204b41ef82fd009a081c1178b09088737dc70d8cb7041e231a117c20705fa0cb420784431bee386c69f8cb7041e22bc942822f10aa3912221cfbb0f1107e6221855f0a22430c2af8443065a001c26c81f92511157e15c862d0256487c33284698ca211a41c244438572045c655921f18ea04b4026805b016e107c1ec84a7087a1834318878d0eca1cdc2af8c6121a602744c5898d107a110c6418abe99572ddc90f4817894e0f622ccc2df07670ecc43480550b3102460488c9d102d329e0e88db3019e081240bcd21102d328e6ea820490db0874858886d1923076c8444c878fde32f443a48d591aa237263dd01b1e16092263ccf5718d10296052925895932b244634a5d92ee297404d8a0e87670ecc8dd4c73a08200d2638cae3061e2e22637c4b711753096641933a967328c459c4b61984a20f46054b238c262d82518cb23107a2c6a508cc6f14811e465088a310c261e42637ca37147e21ac51c4791945228bc3c88a26949b434c526824a98d33f7499882b898cb184c14d918094f329e41879004987b07d45bf4b75861a0c544b2420d841a0b2a27acb7513ee13d44ed4b758a0613dc60349bf937e23fa4f5cb75062227aa615c227227637525d9c1db06692dde2d780b6965f0bf48064a73840e31dc9724a69a40630ac3b14a4b84323c82524c9010e4623da3edc3770fb517e601b82b303c617e24dfc4b111f51de65978f2514d226fc3bc8a4905364bcc5a647799cce1de459c4a499e4a292452584b117662ddc05e8c3c949718c43c586e9059607d46df8bc294932ef462680bd170526fe7338b2f149626fc3bccb350ef22cb24dfc9bf096229224dfc9bf0c61271668189c515e526fe3c586e914e626fc524cbb306362dda4dfc7950eba1e343a485151fa2292418d89be94e7311c5be9239176d292e5258bbc94d329bc4b98a3114d2380c5394c5f8fde190c43a4bff8b92172c5ff4c2d9e36076c46ac8d909622352564c8c1096222f216bc2d7112d297e560883d1591140683c84f70a02297a615c6e90efd273e0a689ce984f0b7c66f443d887a2572436d0c910da42c2601d1531f7d292e5258b82873717fc6d6839b0b112f3613c8f64956f141455b8d608beb130c2238f7708f111ee2fe856d074611ea21ec8f1120a0a6c478893512be252c4a0861d0ab610f42fa40f3844a03ca153c5bf0b8215b41f2403d807a0a9a1c4c38917912f2e029812c961b0b3c2df4aeb863a416a4c0c5c9130118fe091812b006a3d5c31f4abd8e76394a55bcec30cc12abe2f48334953b156c2c84a8d92f614045484a47948e140427b8ac8938b2cd48b98b2c895b271425684b716e9293630786131ef9292e18d8b3894932e0c6b389ae948f260c2798986948b235c62a88d2943f236427e88968f131e243904a17a54e14743dd464d8b8e1932503ccff25b22d342e38b4493874c8499f49b98b8e172446849b38652300a2b1c5c70b922a821a5c34b0ac62aba4d1c60725ed157e2af84948ac70d2c2b1498f87164a5a440c30d0eee193437f86f71fa921b639d8f4a908f1cec7bf481588e21ae23c4cceb09ee408418f832713451cf66c685a286930d2486045978066165a366c91b18de248a35cce3121a11a4625390870b05198612c81ac8c7f04ac76b42c18cc218fc16046619d1a331c1e18e908c870e74816463f87920eec66445a38b460c9c18f8b448b472bac18e8afa8a53470429445998b3221a22d0cc050e76300a2ccc0b5018e3b12170c917061a24120e9c56d05c2074a2cbc56d0585161680b8f788ad3186432b87890f61158e18a898e8abf3154989832917f5125624a85c70b922af22a5c86d1796172c55b4529999e3a5c1e08e9a81e703cc12344959596172c5fa4491a122308427b89e6886f410c4dc43b5a48a0c7418f8aec86a317242e38981151e29fc56186b115810d362e4934286970c5c18989c286930c7c76943459d3233341e08e94852b36b41708294866b181c79142c3a4be16f2160cccd077a3a5214ac5ff03a636b2144d03d110109be2be866a83a70f8c2e1410f862e0c3c44c40b79aee02dc087825f251902de08780b703a619943288291030205dc124819f04de0cd2136cf5b03c6079c7aa41d383a602dc33283511a26043c0d28f9d001a1eda0e9c10f016e074c12f82b483a7180414685fb03a617fc93d425f8cca4442087c2950cce02dc087825f24f209b431582a11d9607a41449011204e113c80942899f82099a136c2950cce02dc1368351021e097c31582a1050a4a3493c828905de07141608bd10abe4c5476d42c184be49e4087862b016e0a8414a8289255a0bba144c10f24f218ac1508285204e111c133918f1dee16140f7426d821e097c31582a124f20a5433380b7068a068c144826d04ce)) (q (ReplayFast.packedGroup 6 0x1e2c760890108aa4a0c4ce89f9071a27ca22ac78d0de6192424a441f87e2013420f804d20ba493a20fc0b703922f7410c8455083e25cc4ce89af25be16a44ff441f83923ebc3c69283083d115632481c91f5e1e343798455092b4b6447644558392107e5c18b6f096e29221f8c04d059f20a46d381a3059d0f36557824a85af171c69382d6809b49e402642d789f612ec22a842d06e6145c28c83f9200e0f320ddc62f0375013605b85a900990b0e1bb857e809b0b0c31780b71a263e8c02642c387e2183416188c118de072416b8a611f5e1e341bd8b0f0f210dee504883d14150b5e0e48a6105ae2834187879085873ebc3c6876507e2072431782c30f7a309412d42c387e23ebc3c682c306f61d9420f8acd16e23a1c587441f99062a0496f8a9086f73ebc3c687230eca0dec7438ac5161e2d921bdcc83083e2a3a161c3f1039226d41618495159629341878b6e858707241f889b50c1a3ebc3c6873706f62934161811718aa31c41c1830f16f90b0e1f881c9136a18341bd8a4d057231c42ff82a307060c3c5c182c307b637e45be438395124b7c54c437b9f5e1e543ae878b0dd21e3439b80b7076e072433e89b318aa01241bd929907062ce43bf8c4c87e306a4689862f00990dee3238a1717d237e41f8837a869b4d141a693408cfb18c43c68737092a15144d985c914bd028607380a08ce717348c84643875a356a316c5cb0e41189e2b085c31ab247f22fdc98515a62b446b345e581ba3d0a259c5fd19b90fee286801d024e21a21c6c3271ac903de07b824c8713199c3db8259059f06ac1674387829a0c1a1a1ce6d1cde0f0465b41f38a060fea0e4c62f0d82061631781c90542061443f85ff0b12190c2d780b7165d07260e48b77068507260c282b910ea16bc705887500b621fc36180f3071106160c2862f0d8106162d78875030a49e40e481f306870b4c0d841f38c5e49e470591f2839316940c282a103e60ae4095812324f216246d981c904ce11720f9c18503e60a8433941f3872206141508561231e49e420786c31f5e1e5c38281f3068636d41c3872121062f1c25987fc870f172c484827d1f920e1a1a1cfaf0f2e1c14207834321a6416c2fd85e486873ebc3cb87050c5e0e445b38627071a0c747e4900904f217348fe834322d6198c26e8c9c8c4f24242e588cc871b232c1c3c5cb11ed07ce0c282a10ac2463c1c886c30c5e07cc6da879b070d07ce0c286c324f207cc33181b083e7103c1c681f321a6189c51b850312cd189e18e90328bf72bac841438da01217341a1d0cd0bc22ca48d541f3940a172c513831d146d072615085f71b66329c0669309232906165bb862f0fde013443a838d06d6158420786c31f5e1e343c587970de61cdc7608705030a07240f9834309722be45748bc714f90d0e7d787970e0a07cc3c687370a8a0cbe5808a85178e2bba0f9cafd15022f1c57641c98c5e1fbc02686c3081e158443a836b071a3ebc3c686f30e6e1e2c760818503a60e6c0e481f3097238fc80485cd0b7e086496c8e3d16a907ce207856103923ebc3cb87050f1a1cdc379854503e640242e685bf04324b6454a914f169107ce2a28327063e2d220e4cfaf0f2e1c143c686f3076a40242e685bf04324b645a38f09152106163068a131e0617342df821903924b64183818512c507265148a25145a12e42a24185829a286a026c04d030a07220f8c5c70b9228220e4c32f0c1a0d0c05b8faf0f161ba40f985fb14f218b40e483271a1e0a6c3138c6d18ca0b2c2e68513025e07c46ee84a48c5b3ebc3c687650c5a027446583171bd20ddc4d3462d9f5e1e343b280b71806263464188ca8bf707cc7d7878d0de6183421e824b21062654306824b09de3ebc3c686f30eca4b6496f8219211237a41b58c891782394a21ec5c70b922a3c53f92d925be08645e08ac483e718344c5889304960e0c0f98a890b962c720f9c32703e50d0e4b082d7016e191c2778a5b1ea632241b58c03036e25d2197c343087a0cbc44945e5a29e4222197c32f065a0bf46488df6887b10f42078720887b3eec20789b91f5e1e5c3828383087a07ce7d7878b0dd21e34379900918da108430692df05364b64165821903e62f048cd85cb181d10f667f914f15110e0e5b185cb15310d0e1a1864714b608747a9826706d606dc75489748687103c16bc60d1f5e092c3c682d7051e171c50441c994f24b7c4c6418596ee061419790090b9a21d45ea822e830b351c43a8549065a317c1c882fd05722d9c0c2832f201234fc7388cb71c3607e473683c303910cbe2078a7b19d6168c2e5873c809b0e0c0268ac706860cbc482435190aa49f216bca0d0b9629620fccc2f1bed01360fc8383009a0b5c2af85ff06a210f42f28e5314b63b4439d92df03b62a322f2c60d049602743c48a78887b262c61c8b5721a50d463328350883f4b7c53f435195c230ac2df85cd06a2171c2e48a7f1a1e2a3a1a8cb5713661eec2908bff15a90b5e16b855f00990b5e0fc8383009a02dc30082a31f6e18341a8841f0c96262c4b0898d0e7630b40ed82d6883f183420f435186a23c6c30683510c62240461b878d0cfa35f43a489c5253101361c181f9054a17ec21e91f30fc2013221ec40f070618340fc85fb18ea1f843bc8351083f21b4125438383f22ddc15282a3065a0bf443a8c5f0706) (ReplayFast.packedGroup 6 0x2f2483342159f5e1e5c382809d042a3f643068faf0f163b0462887950eba1e3437982cf09760e544c88cfb13310b3e4e18b3313360e1c57842159f5e1e2c760878d0e920274167821516962d240038d64859f2c044c98b0315ce0534274428d859e1834319878b0dd23b0404e81f105a60a341c6cce1062a0c34135831f1aca26b2167c60d0c661e5c382878b0dd23b0404e81f109ea0a347ec83b70c1a0b4c1f386330f2e1c143c58ec118a20cec3cb87050f2a1d743c686bd19d60c8c4e1831d02c620d4577833f00c6150a146c09d03e20b4c470828d169e27045dc86b1177d0a3604e8547000e196451e92df1691087604e840f071a183431987970e0a16447ec821d071a164430686330f2a1d740f8828d059e2a1c5428f271e820f6c7fd8a828b231834319878d013a43c414788cc871b0b4c0f8421d813a13d45e082190b221b3c7f78faf0f1a1e543cb875d0e0a3f6410e828f07191b3e04e840f013a43c47d787210f1a1e542e486f30eba0e3496c8a8a8b23159c2e986630b1f2b8478f85e08a8f2d2c51f89c30efd13d62b8862f0b690a3630686330f2e1c142e48fcb143a0a344b1439599e6194c6b3438d950e25e453e8a850976145c6b3428d89fa1c8210bca4703ab0e2c365409d816e07c481882171f5e1e2c76087930ee616a404e8da70b9a0754188828d252a28bc2c786fb17090a362a38aee83ab18341c6855b0b224ad494a84f51331027610b81f10cca41cc05b85a9206219247d7878b1d821e343a487370eca18bc0ea8317051a236404e85590bfe15e40eb82b92676045c522409d8ce610fc04e428d9f5e07c481882170cca41cc32480b70b52075418b88d683ab1e2c760878d0e921d9436786e1252a17343db828d0e4e0e541ed81d48e4f17bc21f85791306076c4b646e1931225c464189fa8d9f261c4b78c8313e919ce94a8673072908767fa84fd043919f61b58f30860741c427e9102843b13c44cc4217842e3ebc3c58ec10f261dcc3c690c3016e13bc14785a9043a369c2e683031a1e151c94a8b850df628ba2a3ca2d0df62dfa27ac9f50df625ba181cfaf0f163b04474929511d508760f890c30a16234c7d787950eba235c10e88d8859f2a1c5408a85043b12dc8764217a06207c210acfaf0f1a1bcc68792d90b9a08642df41f1843a0b3c32381d70cfa18342d18faf0f1a1e2c3798ec103e23b3c2f8855504323f8c18184f5079907c67d7878d0de615c433e821d0b4640242e6864903e24bb410c8cf3140d07c63248faf0f261b3c323867d043a07c42d1900918da108411481d70a8e147c6798a3710ae216457d8ba103ea173c10a8f83042d151e33e821d0b460b3c58d92f317390d2627790c2843b02dc2d482cf0cfa07c47d788b90f261dcc14886650692239433282911f5e1e2c760821d08aa30121a4cb1b1816156c80591ec843b1e4c3b9855b252247b20f8c64703ae19f416781f1043a3fb44dc83cd1da60d248608faf1d0a1e5c3e98ac2843b15c42af867d059e08741a6864703ae1c8439d8546843b191c0eb86490e761c9a0f8c96b043a28240f889ca8cfb0b3c33e889b0c8e075c2e389f1079919f616780b70b52171c32381d71f5e1cec3c58ec1071a4a0c481438d93f6267c4fa838d13610b3e32382cf0cfa198c32884ef0dc23f8c39046e18c92198c0eb8faf0f161e5c76087050b4640242e687790dc216a444885e1174228dc13c8d9c8dc31e5c382878b1d821e3439b864918ea198c4488b8d0dc22e5c1ba90588ef319243318f3915f51cf639084ef219d1c9e562831713b10b3e32382cf0cfa075c39d80b70b5224ca167c2cf0b92234433ec67d0cc6194463a84ef0b8e191c0eb83cd0c1a18cc3c687650afe0ddc450467d8cfa184c2e3864703ae18cc3c687650afe0ddc39d80b7219e16a463a84ef13ca0f341888b70835720a46d381810baa06ac006467d816e191c2d481d70c1a31d42e3873b0c662c9c3c683771bfd191e0b281c90cfa24c20b2c1650cfa0724393864718ea42c2393c1c90cfa30e432347239d421c82323c04d039219f4792872082cb172c31787230cfa01340e4872711b647cc08b86470c923ebc480878d0f2e0c7435e87050672253c13c814d02ca0932393c1c91a011c8e02681c9122619f633e804d113518463088fe68dc32e5c25c8b8c88bf0ddc22f46cd9f02227a33ec67d009a242433c88f68cfb19f44f88b0a8cfb31d458584ef219e27522f6c5030799165610c8c1a83ef07dc370458f93360c445784547981613f44ec451186e62f6224acfd30d99121e08b906488b30a84795406b889201aa217c6290b290fc618685ec86df12dc22c42c58a2e2b02026c04d07e1068e018811f058901360268829249e2f741488665016e49e411182250346125484787e71a8a0dbc2f085cd1b560d7423c84c324b6343c58c851716350dbe332908f1a8a2f7411288290fce02dc92782230346430c27782911f5e1e543ae878b1d821e4c3b9878d076e183430285c70e421edc2e685d31b5640241ae82b908f20a6425384c303fe156c0db858f0b221e141b7841d090e27ac1d78547252a3e5c21788831ae112569278bdd0446068c86181770a21068e6d385d5034634ca22ad00b25290fc693c83f0883f37e45f483e90a890fc60e4893107e202dc20f8fb1009a07245ee82191f5e))) (q (q (ReplayFast.packedGroup 6 0x1f041c78055080e10342dc864f227a1782138c649108e0d2a132c26504e20b3c2d787c084e310a43e08059003a071c113913d076609c43fb443598962cdc0fa8a70885316bc132c26503f610a401385b51d06429405b91af07c910a621482cf0f8110a6013826584ca032489d4265816e19740e38265044e175c2f0441d8be216542aa43098622145c0a686550f5e1bcc3a492110611106e0eb91f287eb182439f423b8c0e172c3b286db0eee37a41fa823a86030c343c342c1899a030212cc8bb096e2302122c49709323bda021c02d2572413c021420f8f1a1e2c3a48ec10ce505161dc843482331aa43888489083a4c940ef40d1885219a2051ccc9077e332a048c0b705fa169c05b82fd0c82046405b82fd028a316c158881b019a033c00d807d0056081c06880950146361404883010d5d051608c80cd016e030c0d64119816e0bf432e8145211e051405b82fd023248fc26b4119823202dc17e814523ee1c341cf92fb029e046405b82fd028a1c348fb81d7247e1abc8624145816e0bf43208119055602dc17e870d041e0b540a281190562083c97d86a3029e02dc43d889d11c61b94483420f82320aac38680b705fa083c02e863b20c5083e08c92fb016e083c0a789211236238c483891d063e167a107c11925f6053c05b870d05a6119a0a2d2b9209e18ec6e24119816e0bf432e8145211e051405b82fd02323e6c5b3841a823302dc10781190a5a0cb40038528841f02dc17e865d028a073e28284cf04b219840658542828b1c340a280b705fa47dc1cf8d77023219040a741459aee05140bcc0b70361051605b82fd0c82046438680b705a60e7c1604119816e04640a28179057238fc19681cf010611a40fd88b70a5a21ec1074179828a02dc17e865d023219447cd846d03f605e435784d70a5a21ec12287cd116d11b60a28469816e0bf438681b1016e1de4233c59b1246246c49285571231083e7008ccf041e38ba0a2c0b705fa1974328850d028a11cc2368534828b02dc17e81450837190484c4145816e0bf432e812b055a454c31d846882331c3405b82fd023205148fb86410835051608c870d016e0bf4233839f074a051432080b7065a38fc16986af1d2a36c448e84890e4d119e23380b705fa190429ac0b7195206c2233c1190e1a02dc17e853523ee119a29ac119055a1c3405b82fd102a1ae423982d5209e18ec31f4119816e0bf432081191b2235dc46788b70a6e1abc29a80b7256631fc3d38e3f1c9114d605b8c9d1eda2ca429a887b0f9914de08c8301816e48fc17e4119816e0bf4386830103620b4c08c80b716a61b4c491891b124a1f6c48c43018cba02dc16a854b0bbe2adc43d871f149e25a450a8a350c0e0c020bdc53702f51e162868a3a848b4acc63f82448ef3197c76543a5803a0e9207bc36707c9020e80d80f701051c9e45b871f919e238c8d4890685830cb400382c08e1b02dc2d682fc8dcf193c0bd818b255d1b8670f841d1c4d190e5288a7714d629743cd86428dab273455d86cf84fa1b520a1c2a10c4a006479b812302864212259c5f709650be626882f88b233d14755453783162e8a260c62b0b21102628384cd191e0964204853687c70aa41f1411b8982046a366c5b70b7232b2272c36b09c9196e30a9104838b07140d340e981d23bec19a855b10810e560e283948817290c18a8976856f0d2c3038a75056e283c5648be314d50f7e314840a85df19942d48c1085d718ac94682a105d60bbc0ba834685df0a8431582ef027a1994946828508d2409a1c4c6070dcd0bb618e851703e205345d742b794ea13f44bb419b8a0a13341a78388824b338c640836b07b6196a00cc2a1024a3cdc00c81e321090496150812503360adc16f814397d63d248ac82ed01b2050a092c2a1210a3cdc092811f203a2faa0cdc3df003300645e889a517d5006617682eb033600622d0c8b906ee22ea2c8c2a91a79102606583e10811155e30384ff0fb5151e09e8cfc8a230dcc38f8d2688f3415c1d18478843715c410d83770a21150e29b85568a37142c20244f593e21b3222ec89509ee22fa087c10f18c6225a21eceb717dd102e81c810317d5096e5f0825a843b0dfc10e43fb8e12035a1f1c44f19e102a605483fa872b49648b285e0871b0b6c85242778c560a8415981e31e6e38c481382771e920bba1c3c47b0ca2176412885bd0a36005a1bdc6010cd50da6682870c8577027415d804d0c5e32041f1809706d10aee04e81fb009a18bc04e857105fa3b5422e82bb059e1764613436985fa09b2167c50f0156370215dd21f0576049414a428d87c600d212dcba709e22ea210ec50f08163e141f1826c809b02740d48665013a423c10e80b7013a084402681d70376171c39d85a904b50876332809d211e199405b809d042201340eb85a90c1a18c43c6878b0eca1bcc3a48ec1059e0da4148828d0b8e0874303837b0f961154591437b980a2d7c96f8a5486d31724324843d06f5087610e8bf2859f15c42bc91070ab217bc5b086730b4220f460f429787c60dfc2b68368851b3ebc3c58ec10c1a28c44728455107a2c8210ec45517e108562e48bb283e305344e9409d83e215c410e82d3051a41ac2e98567214a2f04247825107b608642d481bf013a07c47d7878d0f161d9476082150c92192c1c68ff309764624450850b052e) (ReplayFast.packedGroup 6 0x5cc3448c0d1a49011623f8e1f007a389403f8c9f0786049c1f383a51e02388c20980eb00123e5c38d87310d1210cc606853d1a4a389c0b98191016e06ca004c3e71c3e016c01f803d247a0ebc710800921ea01d46928681008a1a346e5809f1056057c1fdcee11b41049e70f803f1be60d7c71085ab0b8901fe02d803d00fd035e01f81090206035c0938e250942188c5ed43a59af2388a093c0d7007e0e9426f86230b02041a06bc03f0206368470f805b01ae135c71240d7807a121448e83c30b6101160b480b71b1d00fe70f80d7007e38947118453007a0efc1fd847f088e190c08185df0a7a389c7cd81910a9a40d424c8c9f1a4a1f640d78045007216ac0af81271c3a11147108da30b39190e1fd847f1c46035c01e8da10c86382464f46439af23c0441585fba12e372a2efc03f1c4a388c1df80d712410fee01f8e251c460efc06b83551239035e01f8e251c46114c1db80d707f6387470f8355008a349470f83fb1c3a0edc01f8e251c46114c62b83d90e2e1d1425e853d1c4e06440b992e287f7035c1db803f1c4a388c229838b07020f5464f8e1f0b8a0d761aa8c0d0d0a1d142d584bd1c4214f4090d29f1c4d035e01f8e25007a11fc7a08e1f07f6049c090877509460e0464f835d1a4a16ac710809701ad0fee01f8e1f1e8211fc1db8e251c46114c01e835b1a4a011470e83d5193e35e43a284bd0a7a389c0c881ae808b315c02283f307f50d5624084851c4e3bbc6d040d787ca4a7c06d8cfd0d92127201fce2308a600f42388e1d01ae0d541f3803f08df1e8464f403f88de00fa06bce2301ae0f9c2fd40d79c4611c470e846f08a600f47048c9f007f00fc97a86810e16035c70f446f8772387a1aac35508e23874711803d098624ac1f98d2502520d6a1aac4711c3a388c229847f08de0edc70f83550bf618fc64f803f0bbe4bd231fc03d0f4117ee2388e1d07e617161ae8d2488df11bc2e245dfa3a61a022e2d0f709b916c603f8c9e8b570f0c7f88c0c869f327c075808b068e0d3c70d8e151af6095470886971932161c619454d816e15321b1c4a3193d0d861b083631c99111623f84451c4242a470f459d812e016c1c2455581ce4cac04f454b99b236821abc417082a38a46ca8e2685cf0fcc2ce4231a0363492116c3f3241235b2078c3d31f35038697a867f01971c4462b8e1e81933b8c71240c7a13e3682050c4131c3d00f601e80f11a4900f60708e1d0142030c065803d0192364c70a80f5193e031c712859f1c4630348ba867f0d1208b438387331c221ea471485b906ae3882070c0a10186032c01e80c91b26385407a8c9f0b3e03848ba40f988223882050c03d1c460f9c05040c7807a032c063854f0a6502861f58e2107e64b3470e406388fe48f201ec03d1c3e031c06480cb1c4e34cc69280a11c420b9c03140e1845208c41168de11c2201743e240638142388406380c90196388c6998d25011203d464f806101f238542cf80e1045a38442dc8e290a3e018a070c0c70192032c7118d331a4a03d464f84150b3e0384995877c8143388c06380c9019634cc692841506b2388c1f5859f01c24cba01ece271c3e03c469280f501f200f40508e20807b03d464f80f91c2a00f471184150b3e038417384330e5e1a342aa877c85cf388c06583e707e646ac70e403d9c5200f407c8e14807b02240338e23082a167c07080cb018e09e412b82750e621cbc39686830d1a1d7c008821f01ea00f40c38e1b1b96327c0508da100723884085854b07ce0fcc0a08e1d05ce412477b8db6807b327c64c803d1bc1028664f80391c2a388c20a859f01920fac0508d81045208b464c913b1c21167e1db8e23190a387c1dc8b671c39166e6738dca8b2b45d42aac22d0b7238422a5c09f02be45221a4c4931b41096e20980eb08661cc47cb868320dd00961a4854b004a192c12d867916f63e3a2a5c4ef21ed061665e81848a8f16c405b4543862a1c1435f833f179a059a29bc50d025228ea29ad0ff1ac9127e28a84f11b8d11ce1328bc085f3111c2a3849e80330bdc31280b708e616ac17c801888e7171405b434596120aec57a40a3876e02dc150832d16120d1423980a28a530d3465d40d181a2334a08ac5fd0bfe045224bc08d20e911ce1e583c31d2506960d280de88db32743214469816e0cb2233c6190596490479644299526122a1d9c1e903910e3617b8090870f0c745ac434b92fe1c82001c00300e90b3e1938904856f02dc17e42718b5e09c42c4909b0bc109c676f85e0847332dc7358e6f1c9e33dc70d423580ce023c20c871481d33c1c24e40c58626429a02cc059071a18a42b3857d0ba61f842b3825101522dca02cc04d0ae218bc15d85670b5215f417e81290a1a1ce492581e7070d0156366822e809f16bc2d987ad04ca013c02a81d7043224c445480c511b5013e132805503ae08642b887c100ba01642d4804f0d963a8c2d984f501d20a1413882390b920f3415b85c90c0e08d413e8916847313d43038571069a23543c187a30f1e1d742fd87bf11b903a627a8571013a2b1c46e809d0c0e22b418b82390136304c2ad8334809f015413285710b521f04027805d03ae0b3c2d9809d158e03a446e831713ee276c4f3881714c90b3e0eb826500aa15c42d485b30f820a1413882cf13722af41e642cf8ae22b1c07440558b5e)) (q (ReplayFast.packedGroup 6 0x34940b5805300823494711803f1c4a14f428980091ae603bc1ff8e1d25aa115c3dc89e080a701046928e23007e389429e8415001235cc0af80ef07ce0ffc70e83c500a610cc3988f8b24da031a029ce23008234940af800901da044470a4041801235cc02080459b9605840094041808200fc7138c9f1c4a387c1e1842301c6388c009815f245e3bfc0298da08083389470f8e23077e387c71280091ae6388c00980e702be05846e580411b42014c0318e270a7a0112031c4231dfd014e29c80451c4e15442984045882604647ed4041831648bc7788eeb0216055c86b403f9c4a00246b98c9f007615ac71140139c46039c0048d73008200fc71280451c3a0f1422b8d6d05ce1a3c0098092808b00fc7128e23001235cc0208e1f077e104c2aa83e707d638849668e231c3e104c712803d1c4e14f483e8362807f387c71180091ae60104209803f1c3a0fcc1dc8554807f00fc01e83d3010900fe71180091ae6010464f8c7d1c3a3214606803f0cfe1a241f383eb0e6638840068e1f008a4b34713404581ce104c21c81191b4233640858044802300f41ff8d9b012e0d7c1369162801b0f44711800d00c6327a006c0e700a6387c0048d73008211fc6bc80750d4a1a04346800d1b960584633809f0f02114c1f3822923620e7c6ac822e801b11fc1af8e1f00a6039c0048d73008201d43448733082619fc38883af002602846d081930926389c0338089012e00f4064842501be003412780111c35032670f8413001235cc02080e700ea19fc03380891c52032470d8263002103260048d730082039c03a86890e661a0c7b88e1504ea147c6ba40a19af23c0420981df1c4e3fdc94f4063807a0212029ce1f077e0324642404587e6387407380091ae6372c0b080ff008200f421684a30d42327a01ccbd723a240fa005cc9f25ea1a047b1811c8013387c0228e1d01c2389401c80090a720eec00584530a0a11d408480531b42121496187410d520464415859b1c4d014e004800b008a099c787400b8072018c692805307f600f40708e25008a38741dd848500162474035c7a107b1002e0708e25090a04bc0318d25008a3874004849d0a56002c6e581271c45018e71180e11c4a011470e83bb0072002429c803d0826040407380a10866327c398877b1f2e49846d040459c46387c0708e25007200f41df80450e621a0c0358e2100c63494606846e80c70ffc1ad40459c3e018c07880e11c4a0efc209805b0072002429c863f193e03ac02280d70866349471083e7181a0e9c34287450b0e191c25f8481024103c601c8e3081af002429c80eb008a04cc219406b81c238941df8f9701ae48f2031ce1f01c238941df84130072002429c803d01f20d7c0358e211b36349407383eb01e210cc64f8731028e3e5c03140f988a6387c0708e25077e00e4004803d01f2051c64f81550e621a0c6068d2505a60d6a0aac0eb01c238941df8413001214e402284331a4a0f9c1ae41479c3e038471283bf06aa0f5448e40f988d6114c70f80e11c4a0efc20980090a7211fc25e87410e861c44398923d1c42322c211929f235a0f9c69280e7086503c60708e2507963034344873301c6002429c8433082e10447148e21012e16541ab8e14808b00e4711803d06b6038471280090a7203ac1e5804481c300f400487a1193e14e470f80e11c46321420980eb0142387423880f107ce096c219858b0e621a0c9688de10a0e161c87785b481e3028470e80eb0072002429c803d1b3637cc692835f181a388434483eb2249038670f8e23007a1e8464f841301e2028601c80090a72040497a8fe90f3100e601c81731a4901161f383ff01f210ca01ccfc3193e00e40228e1d00b6057c0048169034206a46e580a11b4240d47878e2306c2321401f83e707d6444c7108097259a0be46458ca11fb9028664f80e300c2022471180e1014201fa070cc9f0cfe3214606407f82fe1aa435a875f1ef644ac1278325057a0cac70d4045808a038c070404582be002429c803d008a38247118e1f076e104c116404582be327c63e8e22807f3034071907e8013011470e805b007e389c0c88009020640d4787862b054242141228f571dfa14ca004cda11c46028403f8e250012121470f40099c3e00240bf85fa82670fac692400980fe38947118009076e0004099867f1f86411c64f41338e221aa41d780130265035e23f8354807f00f406b8da1020600fc0ba9035031a0a843d283470369035e03f8e25090604bc711853d0a26035a01fce2300fe389429e8513008a387402d803f1dc2368424180d7893a2512022c03d01ae051c713807f1c4a388c0228da10906049c70f4045807a06343bd8044828f3f0c01e81911c46011664f8045035d049e1b68c56820300f41f383f306b6349203fce23001201fc078c3d11c3901fe03f80e19f86327a03fc03d00c203ac97a867f0d521ad40229025035e389c0be818d0316063c20a8da11b96386c41581011ef6087c19288ff0a2a0552022c15f02e601fa004c03f007a002470e80451c12327c26b847f01c2388a06bcdcb02d2051a03fcc7d1a490116712803f17b6011432e9170808b389401f86ae8013011401f80090d5e3892022c03f09ae002601f804501e200241cf85ad09bd002664f8e231c3e11fc6bc8f0101d60f0420980d700b600fc004812d0e36) (ReplayFast.packedGroup 6 0x3b043c68665211e18346f88063052211548ab88fd125a2e4c45240638ae20d340878e330712227a02dc4a7099a130c4a287bf00b6142c4a690c312221e2c7608be511fd016e25384cd098625143df878d0eca16bc4aa892f0b8e016c488917f114e01647d8869512ad016e49785c7009a24bc47f928317a6229a02bc5ad0d81014630a914c8017198c765806303da019c03185ad003e016c2d785a5001615840e48589034e014402b839d0d8212ac26d846c80cf016c03181eb0ac2162402b824c80c716bc03e805b0b5e16b4031806703f602dc33184630016247430b8b530a9217842e6807b039201d45e78abb139a2e5418c85030136172c13e8c590f5501ee0eb866300b617842e685ad0b5e002c031891d03f6019c05b8b530a9201ec7d7878b1d8201fc04290b5069502167d787970e0a1e3c30280851f962e32042c5030b961e0a03fd145156501ee5e78abb139a2e5404d827d18b21b5203ac0b7039229445e78abb139a2e5404d827d070e34ea033c06303d2198c02d85e10b9a07ec2d7800b123a16b40e489cd16b22f3c2818cc080c716b42d7800b00c6034c86740638cc6194402d86630bc21414284805b0b5e053c6ac88630742451c2cb4061926a4afc456405ba502002c2b087ef0cc607ec2d685af0bb602dc1388061003e00740108185190e016c1a8865121c64c6c8d582a101b63e740a48b092052028c068891c80c3176c8fe85af25021584331913d0b120d7c87d83a080ab09f473f405396523dca005c5af00a607a48c685a50ac207143f7867103f640040f281ed0b5a02dc2c3835100c20cb403e82fd00160d9402a8e3f00bd0186196900100fa41540008055000e017e8118cb680ab0cb45098239196e39ac7368d3f1c9e0ef41198a9680a716b42b081c90b1216bc05b8055065a2c246a380531dc60bf4221405380a601562b085af016e16242d682a10c56463c7de862717aa1b1c02a40538ac216942c485af016e16b40e4895f03f631d402f862717aa015482280a300a5017e2d780b70b5a487a029cbe7172a2d644e68b13139e2942025c2a5197a0e6a024c3110f0d011e72f80ed067d011621f820e808310fc3f4403f8cee16348ed8718807b1594840403b94e6000201cc5b3016d004e2ad821480230c4c13e831f229900363cb80098e0a3f2a001c0cd032e045401a40018b3e00440af80131a4a388c000800301d600e2001c0031c42003470f923d0e361a24008815f0026349400080091ae63da401cc07b193d00460008011031a00248154011807a00040c681ad00124a32006c47f000200247f28cd88003387c01e8da1001a000424484851c4e3894812815f2036004c69240018002000c7108e1f06b21064008932d0d5500460018e211c3e36840008011247a0edc1ac8419001a00246b980fd00ce023c01e813510564be415e8dcb1c361a646f0804707ba1c9433781bd1f523842008c0031c420d6420c932d0e25003664f8001190a00246b9803b0006388470f84191c4603ac89480748003368471183e7001235cc07e80031c42387c1ac8067011e00f41f583e91a4a387402b886322c6017c0af81771b9605fc00680eb01da327c70a8ee3047e090c7128e111bc2121400081bd20a500360bf80091ae603f470f80031c4200343558f8b0d6e08d40a9824f09c6389c0c88d33084e38a412b825d1c2a08fc708400d82fe00246b980fd0006388470f841900ce023c93481df090a389c71281911dc6327c642803b00ea0d3c03f867e8007388c70f800d1c3a004464f92f50d121ccc34180eb00c200fc0018d25001601046d08cd9250e063400e8dcb011601140c18038808b104c0068e1d012e00f438a824f01be1094714849704ae38440a28e1507ce452a020c413001600fc020800d1c3a004464f92f50cfe1aa434180eb00c200f40ef8e270a9e07741108dcb049e022c0bf8714808300246b980fb01fa152a01fc00d1c3a00fc33f92f50022327a01fc47f001a032c70e40118462000e0068e1d001235cc008847f0006387c711801301ce0fcc62b84130772057c0b08f971b961cc40a881fc8007004404c8c9f01c6327c23f800d1c3a002c0048d731c3e4144001867f0e221aa483480bf0dc249a41a44011801235cc022800b250e368409b8e27001235cc07e800d1c3a388c70f83b90826077c24486b30e3641a2006c00b001235cc0088d25001a387c711801301ce05846e58ee3193e3214001867f250e368408c8039826e389a005c0411a4a00fc025800b1c4e38940048d73007a387c240803901660f9c1ff8e231c3a315c38492208073002c7138e251c3e00246b980531b9603fc0208d2502be00e40088e1c807f002c01f8e2680170104692803d00c6100400580af03220782005c0091ae638940208d2500c60ffc70e84570092388c1e283e700a6372c07f803d001602c40af903f0d4e1c3c1be8571212a00240208d2500c60ffc70e803d1ae6014c6e580ff07ce388c00580b102be389481f8049078a115c353870f06f20d4c04b8f5a801700246b98e250096002a031c4230082349401e8063242e02d2031c423242e018c70e80091ae6014c6e580ff00823494712803d0166057c81f869f02be108c6e58097007a08841118e110da2386c68f82a680c701040088d2480a7010469280531c4e05ac99140538082)))) (q (q (q (ReplayFast.packedGroup 6 0x19c403b81d303da00d446f804b159e3ebc48181c511fa07d4022800111fe40c417e4041801a240448287d1072e046c223850b1e8202d447f86370f163b042b088750dde23f494a85cd23fa123c0e380a0801b24147d7878d0eca02cc03982bb054200340e08447216e0dac0eb857b0ab23932006c0730166003446588f9120a3ebc3c687490e6e23f4279804103f64772006c8f9120a01cc15d80b30a1e01dc7d7878d0e6e003432888f30cce4a3447e91dd1ac501ce0598077120a3ebc3c6876511ee01cc465921b1bd201541bb8c0911f101ce47b85c7016624147d7878b1d821e343b287d10192237c02688f305fa001c1968e7904da01cc2e6856d11f216f41bb835f1cd5032647b82a101ce23e4094850d006e3024064918e81cf171c3b284ff06ee121c3cf40b3920a3ebc3c687650fa2226404e82a1016623dc32385c71046075c465910703c6079c23b89028167241404e82a10fa202cc087889b016e0bd493c82851e8209dc0f18476816724147d787950eba02cc16988ff01c74774063d0ed11f902ce482809d11321834059824b09ee23f2059c4470c560a843e885c9119600dc8c78385024604f40638114810b02dc489408383c6093202ac0831246021449380b7120e0154471802717f2227202ac077016e241c04289270106248c2b0800b0fb2009c1d981c90ce23fbc46785830c1a0152042c0b30107038c078892701ce020c18688f48107156c07889270cba19442778083066a171c48c91f70ef20b5444e89211236247c17688f48107075c07889270cba0cdc2b8860700ee0214328868b010613bc4718b870b4e23d41968925061a220468885c70aea09e41098919049a100c66340f191ea03ae186867881cf169c49240e3816e241a070c0e10a2e2e9a070c539004a40ec3068ea680ef01dc070850f042222d407190cf1181038e45f80e3118e3ebc3c58ec10a2e324c459407781c6231c070807701f6230c45c81fb11820e2487440e381c248fc46080e7117213ec07140e78cba3b5407040e381c6169c46240e381f6230c45c807701cd038607185a701c2140445d889500ee03ec46188c71f5e1c843c685c70e9222e416988b3118207c445f40e381c2140445d807701f6230c46280eb118e183c7d787210f16155c2e48ec1117222bc16988c104b2038c332829108aa22fa071c8c101f6230c7d787970e0a1e543ae80770e42172444a88b501c63ac46b38da5067e147419040eb918a16cc45b80b7116a03ec46180e11176140444a80770df222e43bc88b311820bb445f40e181d6038405b88b500ee19e445940e38c5e3ebc3ca875d11820ff407c40e181f6231c07880e307560382071c8c7116203c407580b7116a22dc44a80fb11860eac2d388bd118a0c7c07188c109fa1464257865a81e303ac078838c81d703ac2d988c681d7117403b80fb118618bc7d787210f2a171c3ae88b91e82075445e8ac91bd6230203bc0fb1186192407581091176016c08088c71f5e1e343b28077112a0c4445940779f62398c6b78129055601da084c4530c96192407d88c30202231c306810911721684308883d117a129c7d7878d0eca419408b84590f3d042608488af061e22ca084c101118e03ec46182bb01d61f1c459830d062222d444a82f5043a09b2080c5b301d503fe325851909521502075c0b701d503f625c8f9281f7002c2d680fb07fa16bc45b40fb918e18dc3ca875d118203e687688be81e319740789073117103c62d688c30c0e169c46285b3116e0eac2e38d270ece03c470b88be81e30bec075c8b5061a22ca071c65f08fe0cdc07181cf0a01038e44a831501c622e4073c6f901cd038e07183ad01cf16cc45b40e3866e186c23f80e316f21ee43e488b7094e22ec1ba8f1d0a4222fa071cd410dad03862d382f70285004630c801081bf13fc22f40d78052068a069c57d1619034630387da81970f5482240c98ac211ea063d323022502fe18f8c6c816b1a445ed40b38b5a248a058d2311679020e97d8082814714bc47f40a1872e142c64b8eba813f0e2c7a084091ea20a1a04cd14f062608dc37f40938fe22f2c12640859246076c467407f85ee189415090b920c501f68a9907a80b71344261805b129613344ac8801094e0f4403e8e9f025225743c2860712a623742e4849f061e241203ec05b09a201f404288dd0b9201fa042c07d09a2016c261894b099a256428c84a7073225742e389351e4e0f6c4a9844105c501f602d84d1115a130c4a5808507322574303807d12a5021602d84d1099a27f445684c31296256428c84a711ba0c5c2d7895d0c0e371a03fc5af12b901f671c890480c70f9c0b2405b8b5e016c25386370f1a018c261807d115224044a3874922e6253a03ec07f17a601f203fc0630986251c02d84a70c6e1e2c76089130916240203ec063098601f42d7894680fb018c02d84a70b5e23b428c8d7d120101d617e8e6280cf0e2c28584cd09863ec4094901d05be0f3c6f3833d1ed637b2031c06300b6129c31b84c300ce3c9c1ed807511f6243467d894280eb1e2c760878d0e923acc47e848b121d019e031805b094e18dc3c58ec1098601d402c80670a1a1e343b285c71f6201cc09481d71f4210ec88385fd041e254203dc1d71f6101d63c58ec10f1a226c1c480679256242424588f680c7016c25386370f16) (ReplayFast.packedGroup 6 0x19c0268bd3007e019c0268faf0f1a1d9408981110b9208a42b886050c8e075c39d857f06d602dc94682f505424ab405580cf07bd02ae4c689d923ae27ea01fc067009a0af43068113022217241148571015649e405b928d05ea0a1415081d7255a07bc1db8f410e763b3c1ef80010372228c4f689fb0bde157489c8519007e2022055c067009a2f4c089406782261724114862f022a046c7d7878d0eca04742868571025247cc0eb82df10d215fc055836b1ade019c4e8411d8226045428682290ae218bc094859923e5046e08a8113045218bc08cc2fd0e7104562e4860d0452103c12590f11f5e1e2c7608111022a25c44b2852f0a76324a08acfaf0f2e1c145e393028227046402682290ae249e494682f503ae4ab408b82a1022600942e4860d1f5e1c84767873b0f1a0c3c2f78737095a116c1ef8b70822700942e482290ae2044c315811924f24a341428e7503ae4ab408b81ef0632072c08a873b061e477431b8ecd0f1a17bc39b845b1d8e2dc208cc115062640ec08a830f0626288c08c81150c6e1e343b28229190616a454d4119804a172431781190db2306208cc0250b9218dc3c68b0f022a0c4c08c81db1d9a15642f78b430f1a00942e491891276083c5d34119916e462451c4113845218bc026809d0226174c5e08473243e4acc7f04113809a0aec08981158c1a00942e4824a822717242b8831302261cec0ed8a1082272efc5d6886b174104462e4811103b60c5c390815f060504460af809d062e17241148571079a044427e82a1022602dc94682f5255a367c01284ef013a1cec2f486330f1a1d942bf836b19120f7c83b4111813a0c5c2e483cd24f20442089c3170b920f34088cfaf0f2e1c141818fcb21e1018e03181d70222171c0898115062e17b208ac11300c6075c088811512e226f4189827d1f5e08ec3c6411580c6075c2e384fb081e0f32089c1110b8e044c4c4860d09f6103c12541138b8e018c0eb8503079a0c54466411182222b745558ebf1246044c9358a9882271c043c7900f0b522b8a088c5cb07ce0436858872281e7067c0d240ef98ea06c4010cb910252008428688031e5e000c17e8de316a231ac15a4021825203a405b850d23f6111c96b80e90ca21b0407780f300420d7c2ec813081e7111c96b80e901520e8a077c50d23f6200c32886c100060bf407480af0dce34d40c58333068a0d0c29340e981d20e442618003088e30240798029019a05040778801013a1fd2079c5a901e6000c0f180e907022f242fa8e0f1b4e00e4086821901e6078c0748c091e82111c7db84f51ede075c1c8836b000617342db86030c16044402686330f163b040898f4d11fd044e319878b1d82195478a8d0f2532145c59a41118222313c5008c4906122e2a088c95f0ab615ec3b1876f153a10d40588111022607d4184897682270c244d0411194661bec57b410d81e6078c0748381179217d42238fb7072600d46048f410006044408682fc82230e047a080a50986208472b813b253e3e942e040f381d20e4c1c0930d1b524c3460480e907260e047a080f3179103be31184a081d3130c00182671d4603bc1ec8ffd1f6603a2077c5b3000603bc17e84c308b20aca077c2910eea3d04261824d01de0f62087c0330ade0894052410d85221642067c4c30c56111c133849b1e0e3ff41ec40c38782015204bc097051902962df92ff0b85000e3158447054200dc72682030ade15b40618803251a043c086813d07c6000c6a880a505e63e9486385c0814b45ac05285c08187111c726856d0ade0a84101803702462f2477e80c3019a033c98688292612464c15886dd21b5043e7038447054200dc3158385012a4c1c2ed8de4821b45441c2401d827a113c00e83e30c564c8c252401d827a18ac94783d10062007409190d0803b0074227813d055200c4315810d19da130434e822a821b04f4315928f05ee002c7f5410b9a1612146ae4109a56631fc12340df857e17bc06f40fb888e41ec250810d089e00c400e80fb21b104062c3913281f7180c2c0847881f314142838c68807f098401f40f18f8632fa063c1e9056502d6223869a8167206c29b40a18c460ab47ab83d705aa4382039c0730b4e0032039c90300e6185447e80a1094e01141a088fe80e7011447f807309e223f2039c0b50ec21c143ac8765001a240c2e685ad120202cc47b865d0bc209e403b8c8311963b546d38073067e23ca05ac0f10142129c022854111fd02ce481804511fe003405a80550b5a240428888fb0142003426288f9008a23fc26580550e9623f2050c04511fe003405980a111e6226c32e8f3511be031c37e40f1808a032647f80c78a2e23f2059c04511fe02cc287850d11ee23f447c874b00aa02d62d9800c816743dc0064045801a197c02280a1101a226a050c0390019011600685b300aa002c48080a111ee003491f88990a061be402240a18ef20032039c0391135012e02d8368808b169c48140418a0a3cf423e400d801a23ec4828041001623fc89c85cd219a0f6c7fd88fc80830034482804111fe26fc02287950eba031a020c6631202003447d89050ca23b2c28288f70c2223e2006c04b008a1e3402088f7001a240448286050016009c47f88990d8a0ecc465404b801a16bc48040459f5e2412020c00d1202158402088f9120a1f441d981c903ca)) (q (ReplayFast.packedGroup 6 0x34dc0b78053239e0cb441c83271c95014e018808d011602f4929403180a600c2067c16f239d014e06d816b01b600cc0298089011a033c698832d032a1b8c69784c921b9033e07b80cf01b903de18f8fde81bb20e418e8836819f022404682f71a5d014e02980cf0116023428c8615109a362442f40538066036c0b58089011a2b942c68d2300a63f146984053811202340888489250e341a019c5bb005e197457082270066014c91d40db81b616e406d85bb005e19742c740db8cba491c55140cf8116023443288ff1b1202f630a80318b4e1fe2017c0fd005e209c0b690f6805f00bc07e80890062037406d8425066203dc07f815d22461b8c1f085bb0c06033c312862102421fe475a8127017900c601780fd006203dc5518089011a3abc69891f7011a0224551815d1a0e34dc0678ae50912044207bc0fd154603dc7e7824881ef03f4017811a806300bc07e80890b7200c431186250c420cb43fc8eb501fe02f40ae80f681ff00bc07e808b0112346c08e8d1c806316e48fb803081ef049c0904031805e03f404491ab07ca03dc018811502ba3dac06781210222049c6ae8d55021603fc089886481ff329407087570a7e0ee465280e10e6a197484785b301fe21ba093c1110112194c6af84891a1904860448d4f1a92342424488850a2e220a08ac02f01fa022c0448d1b1a3a194c68b82d11a2900be0c880fd09aa3bd44138ec52246330c01786030a66022404780dd084e159c08a87f8823b194c68b411b8112023469c8d370ca634c208acd57040a34a2089c31d11fd044642f831d109903f632e908f004a02bc07e80e10e6a03fc43c8861109e21f418686090f3a171c2d6888c81ff1974045808f09d2145c3a787b301fe212442e8c5d087e1f5c41c40ff8116023c27487510dee02341d487ce81fb022c047808d10ca222c47f893b1ca20ea205fc65d017d0386045808d0de2038443083a9109d03863a3808b011e13a2067c15d0c4631ac25280f701b61b8a05fc1710ca102f66968d690b1a3572055cd77029d02a6416861924a50206424883723522072038c0390ffd01b601480310bf20b7a033c1fb1899011e001812909ba1232007c5710c5e003c03385271d7e003c317804d00da011c04e82bb01de206c03a807100ce171c1b581b7165623fc319878d0f2e1d9437987050afe075c0408bbf1faa2cea040c04700b20272036c0670b8e00fc04e8047001e01b455a8373036e016456f406d80ce00fc007808114fa1d6c306806c81030134309806d0eb602fc54f406d8eaa12ec036863280cf00fc15d806715860b1401f804d0576019c53f86130c661e2c7608cc51541019e00785710c5e149c04e82bb008e013440d80750a1a18bc077800f00ce137465a4067813a18bc0078047009a0aec2b880ef103601d403880670976413c95c845101aa16f42e185cd043244e45cc8b5d1e422c5a03ac44b0892043c054803480cf013402382bb01de2cac31987930ee62ff458d80670b26295a033c09d008e0aec02c8c0a808f0094033804701560aec023893b001e47fc01285710b8e03f40df404780ea21ac0078571037e01d41ba836f0bde12dc31b878d0eca15ec03387970e0a1e543ae80251f261924023878b0dd210fc2f982bb007e2c6404082bb085602fc28f876b1e2221e4336408186de12dc31b878d0f2e1c143ca875d0f161ba42f985eb0576044491b8a2680eb019c00782bb00ea2f1458a808116b602f4529408189760aec58a8bf71782292c5ad40759d7e003c2b881be80db1e543ae8c3480cf009400782bb009a18bc60c806700ea2e5c57e8b8f0b8e01b4309842d036e18c45d6878d0e521fac1fc4075857601344358b8d06de10fc5cd4067801e01343178c19004a0aec5ce8f1325ba24ea007c04d001e019c067808100ea2bfc3c58ec101c20aec02680ff15f632345a240ff809a184457e8c8d168d0386067807500ce0aec0268b9d0c2224ea03ac04d001e019c15d809d0c5e2e6403a8bb110d62e92067c0cf0139019e04e8067019f0134317807480cf003c30686330f1a0094033878b1d8200fc58582bb019e10f43cb87050f2a1d7437483f7182a16a405581ff0916044458b40cf857601342d188ff1f562d72033c2bb009a0c3430686330f161e54760875d00ce045449d83b51f562da2033c30d11fe0c345ad80ff16b9003e00780cf01c2044c2d48066822b21ac47f41138b8e3d7c1bb862f009a403c3c586e90e76075c01282bb0ae21c84186906d061a487c14c92371451019e07080cf001e00942e380670b8e21ac41d8b7081c3302404e40cf801e171c026809d007e033c01087751ece0dac0db8aac819f013406780e11275033e00785c7009a0ddc0db886b0b522efa007c04d057600fc0078b9d15422bec0748b97096e18dc3c58ec10b4635945cd400f813a302406783b7007e00942d4800e82231bcc186831b211a48e475c804703ee0ce2007c2bb001e2c5418f8c6d0a2e2fc2007c2bb096e18dc3ca875d001e43b458c400f896e18dc3c58ec10c1a11fc15d831f1aca003c1868b5e801f12dc91386370f163b04662851f0f2a1d74953831f1aca1e5c38286e90f261dcc15d80470ed6095c602887910ee1b7c0fa933d001e0b22067c2bb007e2b0c074802501570aec58d831f00ce192467940678e420c3447f403f8226) (ReplayFast.packedGroup 6 0x1c60fa8070814f13dc3bb40498092224a017c187005d009e0f485af0b5a2ddc013930d16da00f417e80c681330a4c05340278b5e00f42d68b7705fa16940848099019616bc2d680270b5e002c0e485ad0b4a000405880a90002257c0fa8b13163e10b407840a98392002c2d685a501622ddc5108a4308161bf428b8434813316b45bb9036812f12ec25a8c20811f16cc01e408d807a022e0fd809c80ff16bc01e406da5f62d9c2c4402f805e3e2202ec02f0d25010e2808a47229e10da01ec055005b00b4814803d005b00b4055403d807a0bdc01680b709ba137c0e081b0807b00b440c92fb210900b603f85a500fe00b415086291eae00f4150807f005a42dc021866302f1010e66b82b8807b434415c402d80da0bdc158805d0c520a847ab8101008600f4016850b05a6176410081ef01162fb2036c05d0c520a847ab8101085e01b4100802d0069022e00184dc80ff01fc2d6800b004e05e2044d20b057100f602e803c80ff16d417b865d00fe3cfc0a1402d805a142c3f240618ae647ca025cc770211012683989c8806f00dc64b404785f6169c01d40179846286a009c6191b15002600b89410c12004c004822900e6012448b831d05c201dc3fd81fb00160b4c4a98491115a257449a814d00a6171c1f886f725d6148c2928305060e09ec13f829f0d59005e63a801380120124009894b01de25640398049122e250400b86090096256400480730092245c18e82e1008e015c49a895d00a6171c1c486f706021ebc20e8769057d004e4ac8049122e10a403940098026257400489410092245c039800b0d82256400bc8ad05da254a009c0091282012448b807700e623745e386ff00ca13cc4a940098092245c03b807311ba2f1c37f8009115a004c4ae86070b9234644a940138026142c40086c3072e07b40f280170a36048c04b40138092245c03b807311ba2f1c38286ff04fa0c7417089350b96004c4ae80811282002445680610a064a2c04c85e3043202e48a640818c124182009c9350092245c03b807311ba2f1c37f857100ca004c27f8940809301242af895e80932ddc4ae807300ee156c024927911e20b3c0409291076102065bb895d00e6020449a88dd00260c3c2ab894080932ddc4ae8081126a171c0eb91070ed201244a087630e8e3b040398089011625644a989d305fe1962045c07301120c4491288ac81132ddc4ae8081126a171c0eb91070ed201244a084ff0ece4052024c081126a2ddc4ae85c70c0e01cc00488ad0a060122040c211016e254c45680811e82022c478808924f1022e7a08941087e01cc0a684f706220b3c3588cef12b2144c26387b8811302dc15082f50c560bbc6ed408192a601cc456814d09ee0c444a58ab909ce1d4437b8fa711e20bd494681051bae0b4c296401392ba0024456801311b9012e4fe80090049011e108891705a600240238073063a256464083db1282254c716874f0b521ecc32c895e808f00244a082d312b22f6c09289528013200409486c100963e6404082b5056e00241698046801304a40258081016e245c40086c112ba01dc7cc90b711ba00243b68c8308e6257a025c6c112ba04a449a85c70096015405b837323e6075c0448e691df5022602580b705c1012e40086c10a1a3ec402d804b1d16099416f8e8301aa0292040c05b0181012e7d88e630556012a009c07703b624d43038503062e1b3c48b80b70b52004c4af404b806e42dc0f1804a80e30bf4000402f805e1e34040403183f6003a017c02f0c5e0034379803100e1021e1b580b280e301c4040cfaf005d01c63ea8b770f1a1d243798765005e020493c804d108601c44294081805e022c04790c3010e214c427804d09d20a1417a928d010223fa043c02f010e01340388842810f430c27781d7016e021c045808f011a0bd494682ef05d639dc18c8307061619242f885f30af213ac446408181160234284810503561f046e640718116023485640338c52041c16d8034805f02ec3f6800b005e00cc446807110c20c543ff865f0ca21de42828879015221f2019c7ff0cbe00bc05e80330fe60c5405486510a0a1f8a019c0710116023c04488670066171c855837701021d3205ec7ff0ef21f72019c7ff0cbe01c487d885c805f00bc05d881300661ffc32f802f101e022c04790ab21f6202a05dc02f0116023c05d880f09d200ce3a886f7006502ee03887d500e2058c07086ba8153023c04485c706ee0fd4040c72b03e5014e303864c806700bc038808b011a20141d488068063022c04683a8805f1ffc038923f005e0bdc01780310116023c0448d43019e374a017c031005e022c0478089065a00cc0298837063e376405f8d4a80a700bc0188033065a022c0478089063a37640b58d4a8067022c04788331092219441c830f1f4e1bd43a784e910c100c6017808b0062144c01980531066212441c830f1f4e3f1c62e4053806600c4289802f0116023c046805301020ea492986f50bd618643a784ed107d014e045808d015220c2019c033006235443128087011602248e7811f05ee0a843458d1506ce32f4619403380623544045808d0066014c17b8dcc80a72124045808d065a20e41938dce806700c46a880730a26022c0469253063a185430c86171b9e0cb40ce833104e637346e482d90176365a018c7cf011a00c401980db0112))) (q (q (ReplayFast.packedGroup 6 0x1e5c38280c9a4563f242e680ce818b026c01f8aa90cf223fa05ec34d0eed028e02d803a8143385c008409f8b5200ea04dc62f001a3ffc7b04097854224ec0738ac2803700ec266805b0082006c40d81ef0c8d02462c28cf30ac62a8439e803e811b171c1614085813a02ec582408381462ef2040c9d3002101ee0f18dd480eb07e403b4071829e0f6402a403b807a00ea02dc98f20360e2c02d83d880db17f41bd40478c6a004201dc02d039215843178587016e015417e806d103100b6016808d001d00b601680b7010a011c0258129091a183425386330f163b04038924d007501c605b802d008e021402580210c1a18cc3c58ec115e62cb45f28010808f02dc023804b817623b2023c0b70c5e0464016403b998a07ec06440338a2e0042016c02d0c5e02dc489830d001900b605b80551de623b457a8dbf122500460168011121d00b601680b6802300cc2d68011129d00b62d98032802300cc0238011076e00b4474401180ee00ec15e801100e2162c02581f500660c7c19b832d0cba3b5484786510ae216cc34384951c5501c64a885a70065011e2d98054807700ec27790f7006500ee18f86070076235c0628076807700cc00885c723ee24b2019c071001200cc01880108067002401d8033008e2a9c0758a94808f00247d7803300221b0402381fb007d011e3cb87050076011a038c0110d82253a019c0091f5e1e2c760803b002200cc038850d004201d45db8c31219e31042458b7c80eb00440388075015e263c01e407580e2004428690cf01020044038802100123ebc3c68765103601ec03a808280f7002400880591802310c2e38d270e7601ec02a40839f5e1e2c760808316be122c5fd4083802214347d787950eba1e4c38e878d0e521d942e382d700aa398c7d08fb0810301c4004801100b200ec5dc8b9b010e3d7a038c01100e207ec019808116fa00440048faf0f1a1cdc3b2803b11fe2dac67184f906d617bc230857b022e106a040c07100662df4004807105423ebc3c68b5f01ce2daa038c033001203ac00880091f5e1e343b2803b176e242c0fd8bb510d62e6c28780af24c613e4206881f0fe100ee01d8009009a4a3412f801080a749e417a80b705224c1c17782ea8077253c02b801080670ecc004402f807a0242013c37500a9005e924866b044a020c20084648023005c2d98010802f005c0044011802e004400440198c0e171c0298ed91c763bec33d85f104190046008894f004e015400c8289127200bc25a894d0ef224b406885a712a100be00c802712720a2402a80b70aee171c49687790361009e05b8011004e06c401e809104ce0284401402780aa428c0bc84cf058d00460138017003216b40058adb13ee29c462289fd0b5e015401e80b7166e44845dd8619002246a403c861f0842147c60b86ff0e021c0c38286ed0eba00cc01d8c21012e397c21885a512be10d491b85cf05920a74017403b802e16b42d290df0d860ac421a803a80671b6c35e8adb04fa301c172809b0d8a020409c81670bce076412982cc802f005c01e85af002e3ebc3cb87050f1a00f405e80db003200cc02388d7007e0a3c038809f0a01011e5378b7d15b22f1c5db4033802e0a8401e80bd01b60bd49468f51131e3d3a00bc09d002e011c59a8b7d01764b7c01940478b5e351c0234017813a02f406d8825002e29bc0e481ed03ca002c53690bf14ce158414a85af02b60714023409f817a036c04e8faf007a1e5c04f8705007e01c49828bc7206210da05ec0bd0c8e075c06e84f50016224c39d808d0b52038206ec0bd00321c8205ec64701b602f40f280dd007a011c2d2820a81bb036c2d780bc81b7037407685c7125a0b4c06d40ed80321c8427790cf01b5038676489f481bb0ecc4a740db876608a4306801901b6027459a8b7d14de310405d829b064e4b7c05b90bf186203a460e84b71d7a35f47a3878d0f16147437986e925b20b7416540db81b63ebc3cb87050c5e49ac00640db818e243a067c27910e1027e50f8217211101c604f82c0808f02dc01e80550032002c2d28047147a29b478c8a1a808f0ecc7d787970e0a0cbc0e481d707660064023807104fa0c7c78b8ad680e318bc0388bb8808f3ebc3cb87051f9a1dac51540338abe311a00cc0db04d603741888a2d169200cc5c08019008e169c61e8aee8067037418880db16fa09ac5a48851019e1924306809d251a49e414281d703c63b3c39d855916fe39cc0198319243a16f206ec0cf04d6036c3258649102226ec4f980dd13ee183404e82a1251a49e4142811703ae078c767873b0ab227d423b862913d2180c903803713bd03764b780db0032011c2d3899903ea27d206dc26b019e0ecc06d83111376151c4fb40db9692151c5c040cf819e261c1888a94819f0c3c18b89aa819749e40f480190012031e17a818106324a4480440c19302275a05fd1c118d902f64d983290b922b0205dc2bd013a02ec7928b4d05360af43098a4115ea4b7c5e18bc104322ac431940bb863e0af405d80bd04f2198c61d40bd857a0c7c04e86130c661e5c3828f25067102ee04e831f0c2618cc63687970e0a02ec94e851713e502ee30986330f2e1c1494e89f88173369c2e689551b56145c5378b3525be2df2050c0a1071902c63de803f2535017628e805c81570954076805c815310fc28b84e50a89) (ReplayFast.packedGroup 6 0x6e7d787950eba43b4008400d802e003c025800d0036007429c800f017100760078955003601dc00e92df0089007600788ec8037003c04f895a801b006c01d803100b6027c007800d189a0074614400d801e006c4aa800f007600c402d800d003a2c92006c07725be18bc0064031869a003c00d8faf0f1a42c43908f2911b6003c30292fd1151006e01d862f00860bf48188d130c8e006c16f8e83219e066c02780f9006217f42fb80690aa60f62021c2d3007601dc0218d130036066c7a7401b8c8e3a0c03b8043007617fc151801b009e00c2021c64703ae003c30280bb010a2a2458e86cf13390106007810c806f43b404140358506079c323402389ee0042010d28d022e011a00ec01d0021007e40d80b30a1a04a41e88bec803b12dc58840178b5e00ea007c01f002e008c00785fd0c02112400e864703c600d4052401d8042075c00e402180423ebc011801f0f1a1d942e380870afd007600788730045003e01185710c5e0074016800f1112027200ec0230042171c7d7878d0eca00ec01b801d002e191c0eb857f06d621140d840378a1a3ec47d092a0806b025401b4021806a008c00b801f008200845c88b9918ea2e7488488868083027400b801f006a032c4844035866e008c00f80ef1f5e1e5c3828035063a40242e68251017e3f2413c803b099a4c1c0204035804631d400b8023003e0cdc0778b5d1f5e1e543ae878d0eca23fc28c84b11ace269c02c8b650ab600ec059867d1f61008e011808b001d008e00e8023006a010c2e38faf0f1e181400888a11c2d010e00e80351216005c7d787970e0a49ac5ad4035804600ec1db80351f5e1e343b281d7002e0234029805d113e1e5c382804324d6212a02ec017003a00d47d7878d0eca075c046890880a7005c00e80351f5e1e343b281d7011a24247d7878d0eca075c0468053002e24ba029c663005201ca021c3150f2e1c143ca875d096e359c72f833b067e10540c480aa8047007401a81d7003e079c0f180231f5e1e343b2808d002e07ec0dd8043125e0044026ccfb00e5010e1508faf0f1a1d245ce885b0ea62434315806d070a047c1f1814b0101008e011864903f624ec7d7878d0eca00d40eb85790bde1564107801080473ebc00b81fb004624ea01ac01705420ae401a81170022010c7d787950eba1e3439b81bb18aa43b449d4043803e005c323801d05420ae401a8281022e004406b930d1f5e1e3439b87650f1e18142e380df1c2e242c49d830d17be043c06a826f16d100d60fd864680471e341c48928803b031c00f4017802e007401d801f05a6016c31784d9004600ec02d801f05a618bc26c82bb05420ae404c806a8047008c0158241050e101c2dc85e0805731ec1ec40239e160f6200bc03b003a422c008801f19c60b4c02d82bb05423ebc3cb87050f1a1cdc317862b052e16a4029801707c201ec015828b1a9a008c102813f121640ec1798c55032a045c1f180608057016c14b807b0b5209dc31582d3054200ac0f382b100da00d409e83e31aa21292015c2b90126091c2dd8106804718ac15082790516353409f802306320bcc8ac8ca28047226c19c4017803e00ec15d801d2116014c2d4862b0022338c02d82a11f5e1e5c382878d0e6e101420380ad2036008c00b827905163e1c11f82b91baa119408b8205027a3154179890b11423dd200bc64f0b5218ac16980170bc217f42b780d524b204f431e84a480533ebc3cb87051f921f7c9154023902e00ea00ec03b003e0b4c15d838f0086014c00e802b005203349838f0d200500761bf838f00b60074640850f015e0b4c328802318e605ec0729248804709b415880230bba094200ec01d025a31ca021c03b05a6016c0e6801100760dac02d82bb1f5e1e3439b801f0a8a010c065890a808700ec1b58faf0f1a1cdc008854500860f6c169805b0f163b0402685cd1c8d013601d801f1902429402d82d3057624ec1c7836b004a0a847d7878d0eca1e5c2de85c10bfa15642fb809522d60e142bd81d70572045c081854305e6271c4ee404385a600ec02d893b00223ebc3c687491d6624da00fc01f009a15c401fd279251a0a1417a92ad05be07bc3e0802b1bca17341759009063239da018d0310149007e04d85710062007c7d785390f2a1e5c01f875d0e0a00ec03183b7008620bc5458a03151e183402d833f06762a4412a827f064612dc72f805d21a9010e018801f0a7200fc04d80430cf225f2021c031003e14e401d8faf0f2e1c143c6874924d6010c02d890b03e20042018c1fb00ca15c401890e901360a84053803f012e0e2446840a78a1a42dc048c1290b3101960fd803f21d21d2439b809b00ca016c04880a70cf22aa2053c571012202c4050c01119f602a44854091807e23fc54884b701520042032c03d0061010e04d803f15523ebc55083890f19007e062809b0ae200ec021801b00b6007c32387c10396019405085c7012102867d7878d0c0a029c00840918b92158c2df8a8f0b9a48aa032c03b0086016c2b880650b8e0302032c60501363ebc3c780430076016c03280a101220c744d340658ac602844db404380ca3ebc3cb87050f1a026c0678043051e03244bd4043a60a0c7402140cf886e0a3c4be40658022026c27b80650e420b4c2b14065802213dc7d7878d0136019439085c7019e0b4c54740cf9f5e)) (q (ReplayFast.packedGroup 6 0xdc4ad88ef1266002430c85c709fe01cc18687aa8007000c02140178006005a01ec003007900ee001803a803f000c00f404180060102025c00306e100ce001804e805300a476a402f80060e7a016c00314a500ae0018b148003000c0004023800624fa00ec0031649006e0018a18803300140fa831f1cf215a43d885f10ba100362ad83b080130014004803f12b600644ab8053006a000c49f800d004e00b200cc0030052186401a80530ca23b2c0fd84ef043601dc023893300b60062001c00300450026002803f11dd001601a8031000a01bc01c8469000e0072002c077006a35dc01b8031003623b401a800503ae00c400480390036076c464858b0b9a0944103802f00061164226930d1eb20ae401d90d1004e0bc2002c02b006a00c42c58c77001200e46bb802f08d2000c226803721020bc402a8004805700c401a8d770072162c0158eb5040e08240e8803301b2034a000c001135100ae64a858d1935006e00d8035006e00bc03b82bd000e000c0268615009201cc2ad8027005629a200dc01b061a01ca00dc07703ea0c7c00d82c9004604bc01c849d0a261bf200dc31f0dda1c0419d40098012006a010c03108d1007600e804b001e0084664404b999a030c74a403381ea01c401980372631005e0188469002e001c74740178062012c02a8e99002e332a02ac04f004e0152012c02519c1016e012889a80b300947814057804a284a02ac02515e9014e0128aa4800f0094003404f804a0ed2004c63b00110136012890a809700941964049804a244a023c0251229011601288e0807b002401d865d0b5a2c942e3803c808700044f14041800225b201eced5162900ee000899680730024320801a803b332c74c801d1d2500ce001802f805e006a011c01b006a00ba000c023000200dc49e4031811e002200fc0090b5a298a000c077003e24ec00880090b66169c49f802512160c54018800105a6273c5ad40018012000417b865f1d962c5200fc009011e239c012890b062a00cc37e401b8012023c00485b3002a11a47368469002a35dc65b80c31cdd005600480390012023c00340018002009401e8006800300940004005800a005466480171d29005600a801f199900167488cc7003a3a32000c03d065a002401e803b00023c2c01a8041099e32dc00d82af000a030c736401b801218e465b81011cd6006c7374041996e39c400e8e6c807b002432f8f3509a600f2000c03b00ee00242d38c770002017c2d992fa8077002432f803b09a619d201dc0090b4e00ea01fc5a7001100ee01e80b7000e02dc6bb803d065a29cc03a40378b5a002201ac5b3001100c62e3800b134500b629a801080570a6c322864903ea1dfc23386eb09c20042001c009098a000c31180b50056131486c85ad0c46000c22380e9241601f2015c4c50c4603ec001c07f088e000c315802b02560024825868a805718ac0018447054200f40448ea280531974004402580720022010c3bf00a9007e1de8054803b0f0c02a401b878e015200bc3c900a900561dd8054801f0f2c02a400d896a0152005c37300a90026004800d0766005429c800f003a00ec005800d1f62079c0f1801e802b006c00a800f002e00843328bbc804307ec005401b8016027c007900f00cd005e00581fb0f2e1c1493588fe802b003c005880d002a005c47f80291779005e00a800b00223b54406908f001e006c3c680170e6e2e7c4858bab083d006e005880d211e027c007862f201e314c31b40178016004428b8015211e003c3c58ec11e762c1c25b804c802b003400588291b4e175c2ea80f2801b006c00b8015001601dc007802115e6003418787970e0a2f1c58290c3042213bc3168b1c8043005400b802d0016027c007862f00422e240fd8327189a42fc4a48c0918a600cc6be40218036005c0058077001e403c96f87950f2e1d7438281fb00f223fc5a68665211e038a00dc017002a027c03b800f07062b8a00ac00b00ae01cc00a800f001607ec3de801b0a1e430c7d787970e0a1e343a4873700ee028456e8bc71779006e007803f1d0200547d7878d001618140fd802501790056051800b0c5e1b04286803b01223ec2006c09f001e403c59f400b801a002c063800b004200ec00d864703c600341508035002a0ac401584c704de35042fe856d19f205641f18c73012a4c1c2ed82a68057003400580210766003c33180491e4a1c84008803b0036191c63a90cf05423ebc3c6873716ae00c401b85f718f2154c01540378016006c7d7878d0e6e0ecc0108c750022003c33180491e4a1c845ab80310f163b042df85cd228a251a018c647001e08f412088710b9a16e4018854507da24c2018c00f160e402200ac00b0042004404f801b0c8e198c1ca8c7503c60034150803507663ebc3c68737001e3cdc00a811704de38c48138b57074e02941748c55048217945fa83e507dd008600d800b001a0ecc00790b1001e3ebc3ca875d0042000c78d8c370a82020a010c00f00221ef401b400b8036191c006803b00160a142d78e830f8207bc2b780a48017002c00d803b0b5e0d34020400b8036003c00590cf09de14a200ac01509660664134401b85a600ec02d800d1f5e1e5c3828077001e00c42d787bd003624ec56e80211f962ef200dc00f0076016c2d787bd003500c6007803b00b60ecc00ec7bd12aa) (q (ReplayFast.packedGroup 3 0xc401b803f002a01dc024804700e600340224001807e002c0008029006e00c4004803111de01cc455805b002605340084001800200c400180570c2a001402c80290f6a2dd47c64003806e00c400c88ed0062009c003855b0032001430a80310cae00a43d787b1004a1d943b880511c6e15ea000c031006600dc014803b00060104000800d800a0032005c0310046003c01b800b003e006c025802d0ab6187400281c31f2a0162005c03100661854002865700321ebc00e802b007a1d940059202801f008c0188007006e00bc0108d7700ee010c0138cc700723a4400780168087006401888ec8047008c01880530c12) (ReplayFast.packedGroup 0 0x350002)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok29775 : (runProg 6 (evenMask 217) (s29775,get4 s29775 0) p29775).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H4_R1_H1_R1_H1_R1_H2_R1.H3 := by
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
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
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
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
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
  have Z532 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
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
  have Z876 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1092 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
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
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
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
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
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
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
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
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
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
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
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
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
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
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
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
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2163 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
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
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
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
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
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
  have Z2566 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2579 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2590 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2640 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2644 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2648 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2652 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2657 := (m.upC 50 1 [54, 58, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2698 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2704 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2709 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2758 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2764 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2771 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2789 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2790 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2792 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2800 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2843 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2854 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2909 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2913 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2922 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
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
  have Z3155 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3188 := (m.upC 61 0 [57, 53] (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3192 := (m.upC 61 0 [53, 29] (by decide))
  have Z3193 := (m.upC 61 0 [45, 29] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3202 := (m.upC 61 1 [63, 45] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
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
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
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
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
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
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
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
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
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
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3895 := (m.poolC true [11] [2, 4] 1 0 (by decide))
  have Z3903 := (m.poolC true [19] [2, 4] 1 0 (by decide))
  have Z3915 := (m.poolC true [26] [2, 4] 1 0 (by decide))
  have Z3931 := (m.poolC true [37] [2, 4] 1 0 (by decide))
  have Z3939 := (m.poolC true [42] [2, 4] 1 0 (by decide))
  have Z3947 := (m.poolC true [47] [2, 4] 1 0 (by decide))
  have Z3974 := (m.poolC true [11, 13] [2] 1 0 (by decide))
  have Z3978 := (m.poolC true [11, 19] [2] 1 0 (by decide))
  have Z3980 := (m.poolC true [11, 19] [4] 0 1 (by decide))
  have Z3984 := (m.poolC true [11, 21] [4] 0 1 (by decide))
  have Z3990 := (m.poolC true [11, 26] [2] 1 0 (by decide))
  have Z3994 := (m.poolC true [11, 28] [2] 1 0 (by decide))
  have Z3995 := (m.poolC true [11, 28] [4] 0 0 (by decide))
  have Z3996 := (m.poolC true [11, 28] [4] 0 1 (by decide))
  have Z3998 := (m.poolC true [11, 31] [2] 1 0 (by decide))
  have Z3999 := (m.poolC true [11, 31] [4] 0 0 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4004 := (m.poolC true [11, 35] [4] 0 1 (by decide))
  have Z4006 := (m.poolC true [11, 37] [2] 1 0 (by decide))
  have Z4007 := (m.poolC true [11, 37] [4] 0 0 (by decide))
  have Z4008 := (m.poolC true [11, 37] [4] 0 1 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4011 := (m.poolC true [11, 41] [4] 0 0 (by decide))
  have Z4012 := (m.poolC true [11, 41] [4] 0 1 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4018 := (m.poolC true [11, 44] [2] 1 0 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4023 := (m.poolC true [11, 47] [4] 0 0 (by decide))
  have Z4024 := (m.poolC true [11, 47] [4] 0 1 (by decide))
  have Z4026 := (m.poolC true [11, 49] [2] 1 0 (by decide))
  have Z4027 := (m.poolC true [11, 49] [4] 0 0 (by decide))
  have Z4028 := (m.poolC true [11, 49] [4] 0 1 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4031 := (m.poolC true [11, 50] [4] 0 0 (by decide))
  have Z4041 := (m.poolC true [11, 59] [2] 0 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4043 := (m.poolC true [11, 59] [4] 0 0 (by decide))
  have Z4044 := (m.poolC true [11, 59] [4] 0 1 (by decide))
  have Z4052 := (m.poolC true [13, 19] [4] 0 1 (by decide))
  have Z4067 := (m.poolC true [13, 28] [4] 0 0 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4083 := (m.poolC true [13, 41] [4] 0 0 (by decide))
  have Z4086 := (m.poolC true [13, 42] [2] 1 0 (by decide))
  have Z4091 := (m.poolC true [13, 44] [4] 0 0 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4095 := (m.poolC true [13, 47] [4] 0 0 (by decide))
  have Z4100 := (m.poolC true [13, 49] [4] 0 1 (by decide))
  have Z4124 := (m.poolC true [19, 21] [4] 0 1 (by decide))
  have Z4131 := (m.poolC true [19, 26] [4] 0 0 (by decide))
  have Z4132 := (m.poolC true [19, 26] [4] 0 1 (by decide))
  have Z4135 := (m.poolC true [19, 28] [4] 0 0 (by decide))
  have Z4142 := (m.poolC true [19, 35] [2] 1 0 (by decide))
  have Z4150 := (m.poolC true [19, 41] [2] 1 0 (by decide))
  have Z4154 := (m.poolC true [19, 42] [2] 1 0 (by decide))
  have Z4160 := (m.poolC true [19, 44] [4] 0 1 (by decide))
  have Z4162 := (m.poolC true [19, 47] [2] 1 0 (by decide))
  have Z4168 := (m.poolC true [19, 49] [4] 0 1 (by decide))
  have Z4182 := (m.poolC true [19, 59] [2] 1 0 (by decide))
  have Z4195 := (m.poolC true [21, 26] [4] 0 0 (by decide))
  have Z4197 := (m.poolC true [21, 28] [2] 0 0 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4313 := (m.poolC true [26, 28] [2] 0 0 (by decide))
  have Z4315 := (m.poolC true [26, 28] [4] 0 0 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4339 := (m.poolC true [26, 44] [4] 0 0 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4347 := (m.poolC true [26, 49] [4] 0 0 (by decide))
  have Z4348 := (m.poolC true [26, 49] [4] 0 1 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4377 := (m.poolC true [28, 37] [2] 0 0 (by decide))
  have Z4387 := (m.poolC true [28, 42] [4] 0 0 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4425 := (m.poolC true [31, 37] [2] 0 0 (by decide))
  have Z4427 := (m.poolC true [31, 37] [4] 0 0 (by decide))
  have Z4428 := (m.poolC true [31, 37] [4] 0 1 (by decide))
  have Z4431 := (m.poolC true [31, 41] [4] 0 0 (by decide))
  have Z4435 := (m.poolC true [31, 42] [4] 0 0 (by decide))
  have Z4439 := (m.poolC true [31, 44] [4] 0 0 (by decide))
  have Z4442 := (m.poolC true [31, 47] [2] 1 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4447 := (m.poolC true [31, 49] [4] 0 0 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4482 := (m.poolC true [35, 44] [2] 1 0 (by decide))
  have Z4483 := (m.poolC true [35, 44] [4] 0 0 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4521 := (m.poolC true [37, 44] [2] 0 0 (by decide))
  have Z4523 := (m.poolC true [37, 44] [4] 0 0 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4559 := (m.poolC true [41, 44] [4] 0 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4591 := (m.poolC true [42, 44] [4] 0 0 (by decide))
  have Z4595 := (m.poolC true [42, 47] [4] 0 0 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4628 := (m.poolC true [44, 49] [4] 0 1 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4733 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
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
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [11, 26, 50] [] 0 0 (by decide))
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
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [11, 31, 50] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [11, 35, 50] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [11, 37, 50] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [11, 42, 50] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [11, 44, 50] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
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
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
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
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [19, 26, 44] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [19, 28, 42] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [19, 28, 49] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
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
  have Z5143 := (m.poolC true [19, 37, 50] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [19, 42, 49] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [19, 44, 49] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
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
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5957 := (m.poolC false [3, 9] [57] 0 0 (by decide))
  have Z6029 := (m.poolC false [5, 9] [57] 0 0 (by decide))
  have Z6057 := (m.poolC false [5, 23] [57] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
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
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 12, 46] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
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
  have Z6853 := (m.poolC false [3, 30, 46] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 46, 54] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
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
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 10, 30] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 10, 46] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 10, 54] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 18, 46] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 20, 46] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 30, 34] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 30, 46] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 33, 46] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 43, 54] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 46, 54] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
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
  have Z7174 := (m.poolC false [10, 12, 17] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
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
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 20, 30] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 23, 43] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 36] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 30, 34] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 43] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 30, 46] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 20, 43] [] 0 0 (by decide))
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
  have Z7597 := (m.poolC false [18, 30, 33] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 30, 34] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [20, 27, 30] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [20, 30, 43] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [20, 30, 46] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [20, 43, 46] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [23, 30, 34] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  intro h12 h28 h63 h64 h76 h80 h84 h90 h93 h94 h99 h104 h109 h116 h117 h120 h127
  have u12 := negOk (f:=f) (i:=12) (fun eq => h12 ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u99 := negOk (f:=f) (i:=99) (fun eq => h99 ((cell (p:=z) (x:=34) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u117 := posOk (f:=f) (i:=117) ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mpr h117)
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u16 := (R u80 Z758 80)
  have u26 := (R u90 Z1288 90)
  have u52 := (R u116 Z2666 116)
  have u53 := (R u117 Z2719 117)
  have u56 := (R u120 Z2878 120)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u118 := (R u126 (R u120 (R u117 Z2800 117) 120) 126)
  have u122 := (R u126 (R u121 (R u90 Z2998 90) 121) 126)
  have u61 := (R u63 (R u62 (R u57 Z3125 57) 62) 63)
  have u125 := (R u126 (R u121 (R u117 Z3155 117) 121) 126)
  have good : Claims4 f s29775 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R (R Z4044 u12 12) u76 76),(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z958,Z5045,Z958,Z958⟩,⟨Z1959,(R Z5725 u109 109),Z1959,Z1959⟩,⟨(R u121 Z2963 121),Z7536,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R (R Z191 u76 76) u84 84),(R Z4590 u109 109),(R (R Z191 u76 76) u84 84),(R (R Z191 u76 76) u84 84)⟩,⟨Z1203,Z5212,Z1203,Z1203⟩,⟨Z2194,Z6748,Z2194,Z2194⟩,⟨Z3352,(R (R Z7754 u28 28) u104 104),Z3352,Z3352⟩⟩,⟨⟨(R u1 Z398 1),(R (R (R Z4820 u12 12) u76 76) u93 93),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1461,(R Z5435 u109 109),Z1461,Z1461⟩,⟨(R u62 Z2367 62),Z6897,(R u62 Z2367 62),(R u62 Z2367 62)⟩,Z3616⟩,⟨⟨(R u7 Z719 7),Z4926,(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1740,(R (R Z5564 u93 93) u109 109),Z1740,Z1740⟩,⟨(R u116 Z2589 116),(R Z7145 u99 99),(R u116 Z2589 116),(R u116 Z2589 116)⟩,Z3830⟩⟩,⟨⟨⟨(R u65 Z23 65),(R Z4150 u84 84),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R Z1049 u53 53),(R Z5100 u84 84),(R Z1049 u53 53),(R Z1049 u53 53)⟩,⟨(R u7 Z1997 7),(R Z5766 u109 109),(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u121 Z3046 121),(R Z7591 u28 28),(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨Z270,(R (R Z4741 u12 12) u76 76),Z270,Z270⟩,⟨(R u121 (R u90 Z1265 90) 121),Z5236,(R u121 (R u90 Z1265 90) 121),(R u121 (R u90 Z1265 90) 121)⟩,⟨(R Z2239 u99 99),Z6810,(R Z2239 u99 99),(R Z2239 u99 99)⟩,⟨Z3413,(R Z7799 u99 99),Z3413,Z3413⟩⟩,⟨⟨Z473,(R (R Z4842 u12 12) u76 76),Z473,Z473⟩,⟨(R u63 Z1562 63),(R Z5465 u109 109),(R u63 Z1562 63),(R u63 Z1562 63)⟩,⟨(R u63 Z2413 63),Z6955,(R u63 Z2413 63),(R u63 Z2413 63)⟩,Z3661⟩,⟨⟨(R u80 Z788 80),Z4964,(R u80 Z788 80),(R u80 Z788 80)⟩,⟨Z1760,Z5603,Z1760,Z1760⟩,⟨Z2657,(R Z7217 u28 28),Z2657,Z2657⟩,Z3875⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4342,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1108,(R Z5121 u84 84),Z1108,Z1108⟩,⟨(R u57 Z2095 57),(R Z5817 u109 109),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u116 Z3117 116),Z7627,(R u116 Z3117 116),(R u116 Z3117 116)⟩⟩,⟨⟨(R u7 Z317 7),(R (R (R Z4761 u12 12) u76 76) u84 84),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨Z1355,(R Z5260 u109 109),Z1355,Z1355⟩,⟨Z2269,(R Z6844 u28 28),Z2269,Z2269⟩,Z3489⟩,⟨⟨(R Z540 u76 76),(R (R Z4866 u12 12) u76 76),(R Z540 u76 76),(R Z540 u76 76)⟩,⟨Z1637,Z5497,Z1637,Z1637⟩,⟨(R (R Z2477 u16 16) u64 64),(R Z6993 u28 28),(R (R Z2477 u16 16) u64 64),(R (R Z2477 u16 16) u64 64)⟩,Z3725⟩,⟨⟨(R u1 Z825 1),Z4986,(R u1 Z825 1),(R u1 Z825 1)⟩,⟨Z1825,Z5636,Z1825,Z1825⟩,⟨(R (R (R u117 Z2769 117) u118 118) u125 125),(R Z7284 u104 104),(R (R (R u117 Z2769 117) u118 118) u125 125),(R (R (R u117 Z2769 117) u118 118) u125 125)⟩,Z3947⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R Z4439 u109 109),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R u7 Z1148 7),(R Z5150 u84 84),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z2162,(R Z6724 u99 99),Z2162,Z2162⟩,⟨(R u126 Z3303 126),(R Z7714 u99 99),(R u126 Z3303 126),(R u126 Z3303 126)⟩⟩,⟨⟨Z334,(R (R Z4800 u12 12) u76 76),Z334,Z334⟩,⟨Z1378,Z5296,Z1378,Z1378⟩,⟨Z2308,(R Z6874 u104 104),Z2308,Z2308⟩,Z3546⟩,⟨⟨Z657,(R Z4904 u84 84),Z657,Z657⟩,⟨(R u65 Z1694 65),(R Z5535 u93 93),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u121 (R u117 Z2538 117) 121),(R Z7022 u104 104),(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩,Z3764⟩,⟨⟨(R Z888 u26 26),Z5014,(R Z888 u26 26),(R Z888 u26 26)⟩,⟨(R u117 Z1900 117),Z5678,(R u117 Z1900 117),(R u117 Z1900 117)⟩,⟨(R u120 (R (R Z2928 u104 104) u118 118) 120),(R Z7491 u28 28),(R u120 (R (R Z2928 u104 104) u118 118) 120),(R u120 (R (R Z2928 u104 104) u118 118) 120)⟩,(R (R Z4010 u12 12) u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z4082,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R Z968 u84 84),(R Z5062 u84 84),(R Z968 u84 84),(R Z968 u84 84)⟩,⟨(R (R Z1974 u104 104) u118 118),Z5732,(R (R Z1974 u104 104) u118 118),(R (R Z1974 u104 104) u118 118)⟩,⟨(R u62 (R u57 Z2971 57) 62),(R Z7548 u99 99),(R u62 (R u57 Z2971 57) 62),(R u62 (R u57 Z2971 57) 62)⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),Z4614,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨Z1210,Z5216,Z1210,Z1210⟩,⟨Z2207,(R Z6759 u104 104),Z2207,Z2207⟩,⟨Z3359,(R Z7763 u28 28),Z3359,Z3359⟩⟩,⟨⟨(R u65 Z422 65),(R (R Z4827 u12 12) u76 76),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R Z1472 u61 61),Z5441,(R Z1472 u61 61),(R Z1472 u61 61)⟩,⟨(R u126 Z2390 126),Z6908,(R u126 Z2390 126),(R u126 Z2390 126)⟩,Z3632⟩,⟨⟨(R u7 Z725 7),Z4930,(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1746,(R Z5572 u93 93),Z1746,Z1746⟩,⟨(R (R Z2611 u118 118) u122 122),(R Z7154 u99 99),(R (R Z2611 u118 118) u122 122),(R (R Z2611 u118 118) u122 122)⟩,Z3854⟩⟩,⟨⟨⟨(R u65 Z28 65),(R Z4168 u84 84),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1076,(R (R Z5105 u84 84) u93 93),Z1076,Z1076⟩,⟨Z2031,Z5774,Z2031,Z2031⟩,⟨(R u121 Z3059 121),(R Z7596 u28 28),(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨Z290,(R (R Z4745 u12 12) u76 76),Z290,Z290⟩,⟨(R u121 Z1277 121),Z5240,(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2243,Z6815,Z2243,Z2243⟩,⟨Z3422,(R (R Z7823 u99 99) u104 104),Z3422,Z3422⟩⟩,⟨⟨(R u90 Z485 90),(R (R Z4849 u12 12) u76 76),(R u90 Z485 90),(R u90 Z485 90)⟩,⟨Z1574,Z5471,Z1574,Z1574⟩,⟨Z2432,Z6965,Z2432,Z2432⟩,Z3672⟩,⟨⟨(R u80 Z800 80),(R Z4969 u93 93),(R u80 Z800 80),(R u80 Z800 80)⟩,⟨Z1764,Z5610,Z1764,Z1764⟩,⟨(R u120 (R u116 Z2698 116) 120),(R Z7248 u28 28),(R u120 (R u116 Z2698 116) 120),(R u120 (R u116 Z2698 116) 120)⟩,Z3879⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z4371 u93 93),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R (R Z1126 u94 94) u118 118),(R Z5129 u84 84),(R (R Z1126 u94 94) u118 118),(R (R Z1126 u94 94) u118 118)⟩,⟨(R u121 Z2117 121),(R Z5826 u109 109),(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R u62 Z3192 62),Z7656,(R u62 Z3192 62),(R u62 Z3192 62)⟩⟩,⟨⟨(R u71 Z321 71),(R (R Z4769 u12 12) u76 76),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R Z1362 u28 28),(R Z5269 u109 109),(R Z1362 u28 28),(R Z1362 u28 28)⟩,⟨Z2274,(R Z6849 u99 99),Z2274,Z2274⟩,Z3503⟩,⟨⟨Z545,(R (R Z4871 u12 12) u76 76),Z545,Z545⟩,⟨(R u80 Z1649 80),(R (R Z5513 u93 93) u109 109),(R u80 Z1649 80),(R u80 Z1649 80)⟩,⟨Z2481,(R Z7002 u99 99),Z2481,Z2481⟩,Z3735⟩,⟨⟨(R u65 Z845 65),(R Z4994 u109 109),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1833,Z5656,Z1833,Z1833⟩,⟨(R u62 Z2790 62),Z7320,(R u62 Z2790 62),(R u62 Z2790 62)⟩,(R (R Z3984 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z4474,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R u71 Z1163 71),(R Z5159 u84 84),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨Z2169,Z6734,Z2169,Z2169⟩,⟨Z3317,Z7729,Z3317,Z3317⟩⟩,⟨⟨(R u7 Z340 7),(R (R (R Z4805 u12 12) u76 76) u109 109),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨Z1388,(R Z5419 u93 93),Z1388,Z1388⟩,⟨(R Z2319 u61 61),Z6884,(R Z2319 u61 61),(R Z2319 u61 61)⟩,Z3572⟩,⟨⟨(R u80 Z679 80),(R Z4909 u84 84),(R u80 Z679 80),(R u80 Z679 80)⟩,⟨(R Z1706 u99 99),(R Z5542 u93 93),(R Z1706 u99 99),(R Z1706 u99 99)⟩,⟨(R u121 Z2547 121),Z7035,(R u121 Z2547 121),(R u121 Z2547 121)⟩,Z3780⟩,⟨⟨(R u90 Z908 90),(R Z5021 u109 109),(R u90 Z908 90),(R u90 Z908 90)⟩,⟨Z1925,Z5687,Z1925,Z1925⟩,⟨(R u57 Z2939 57),Z7503,(R u57 Z2939 57),(R u57 Z2939 57)⟩,(R (R (R Z4018 u12 12) u76 76) u109 109)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R Z4092 u109 109),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z976,(R (R Z5088 u84 84) u93 93),Z976,Z976⟩,⟨(R u7 Z1981 7),Z5741,(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R u57 Z3021 57),(R Z7568 u28 28),(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),Z4654,(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R u120 Z1223 120),(R Z5225 u93 93),(R u120 Z1223 120),(R u120 Z1223 120)⟩,⟨Z2221,Z6775,Z2221,Z2221⟩,⟨Z3380,Z7772,Z3380,Z3380⟩⟩,⟨⟨(R u65 Z430 65),(R (R Z4831 u12 12) u76 76),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u62 Z1510 62),Z5447,(R u62 Z1510 62),(R u62 Z1510 62)⟩,⟨(R Z2396 u109 109),Z6920,(R Z2396 u109 109),(R Z2396 u109 109)⟩,Z3642⟩,⟨⟨(R u80 (R u71 Z740 71) 80),(R Z4952 u93 93),(R u80 (R u71 Z740 71) 80),(R u80 (R u71 Z740 71) 80)⟩,⟨Z1752,(R Z5590 u109 109),Z1752,Z1752⟩,⟨(R Z2635 u52 52),(R Z7164 u104 104),(R Z2635 u52 52),(R Z2635 u52 52)⟩,Z3861⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z4199 u93 93),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1088,(R (R Z5109 u84 84) u93 93),Z1088,Z1088⟩,⟨Z2048,(R Z5790 u109 109),Z2048,Z2048⟩,⟨(R (R Z3092 u52 52) u64 64),(R Z7605 u99 99),(R (R Z3092 u52 52) u64 64),(R (R Z3092 u52 52) u64 64)⟩⟩,⟨⟨Z294,(R (R (R Z4753 u12 12) u76 76) u84 84),Z294,Z294⟩,⟨(R u90 Z1328 90),Z5247,(R u90 Z1328 90),(R u90 Z1328 90)⟩,⟨Z2248,(R Z6832 u99 99),Z2248,Z2248⟩,Z3428⟩,⟨⟨(R Z514 u12 12),(R (R Z4853 u12 12) u76 76),(R Z514 u12 12),(R Z514 u12 12)⟩,⟨(R (R Z1603 u93 93) u127 127),Z5479,(R (R Z1603 u93 93) u127 127),(R (R Z1603 u93 93) u127 127)⟩,⟨(R (R Z2450 u109 109) u127 127),Z6973,(R (R Z2450 u109 109) u127 127),(R (R Z2450 u109 109) u127 127)⟩,Z3691⟩,⟨⟨(R u80 (R Z807 u76 76) 80),(R Z4974 u93 93),(R u80 (R Z807 u76 76) 80),(R u80 (R Z807 u76 76) 80)⟩,⟨Z1788,Z5618,Z1788,Z1788⟩,⟨(R u116 Z2706 116),Z7261,(R u116 Z2706 116),(R u116 Z2706 116)⟩,Z3883⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R Z4392 u93 93) u109 109),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u7 Z1132 7),(R Z5136 u84 84),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R Z2131 u109 109),Z5845,(R Z2131 u109 109),(R Z2131 u109 109)⟩,⟨(R u126 (R (R (R (R Z3210 u94 94) u118 118) u122 122) u125 125) 126),(R (R Z7690 u28 28) u99 99),(R u126 (R (R (R (R Z3210 u94 94) u118 118) u122 122) u125 125) 126),(R u126 (R (R (R (R Z3210 u94 94) u118 118) u122 122) u125 125) 126)⟩⟩,⟨⟨(R u71 Z326 71),(R (R Z4773 u12 12) u76 76),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨Z1368,(R Z5277 u109 109),Z1368,Z1368⟩,⟨Z2282,(R Z6856 u99 99),Z2282,Z2282⟩,Z3517⟩,⟨⟨Z620,(R (R (R Z4878 u12 12) u76 76) u109 109),Z620,Z620⟩,⟨(R Z1654 u94 94),(R Z5519 u93 93),(R Z1654 u94 94),(R Z1654 u94 94)⟩,⟨(R u80 Z2490 80),(R Z7011 u104 104),(R u80 Z2490 80),(R u80 Z2490 80)⟩,Z3741⟩,⟨⟨(R u65 Z853 65),Z5003,(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R u116 Z1858 116),Z5663,(R u116 Z1858 116),(R u116 Z1858 116)⟩,⟨(R (R Z2848 u53 53) u56 56),Z7349,(R (R Z2848 u53 53) u56 56),(R (R Z2848 u53 53) u56 56)⟩,(R (R (R Z3996 u12 12) u76 76) u93 93)⟩⟩,⟨⟨⟨Z160,Z4486,Z160,Z160⟩,⟨(R u71 Z1171 71),(R (R Z5170 u84 84) u109 109),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨Z2177,Z6739,Z2177,Z2177⟩,⟨Z3322,(R Z7737 u28 28),Z3322,Z3322⟩⟩,⟨⟨(R u80 (R u71 Z362 71) 80),(R (R Z4811 u12 12) u76 76),(R u80 (R u71 Z362 71) 80),(R u80 (R u71 Z362 71) 80)⟩,⟨Z1392,(R Z5424 u93 93),Z1392,Z1392⟩,⟨(R u62 Z2351 62),Z6889,(R u62 Z2351 62),(R u62 Z2351 62)⟩,Z3589⟩,⟨⟨Z687,(R Z4914 u84 84),Z687,Z687⟩,⟨Z1723,(R Z5546 u93 93),Z1723,Z1723⟩,⟨Z2560,(R Z7090 u104 104),Z2560,Z2560⟩,Z3787⟩,⟨⟨Z917,(R Z5029 u109 109),Z917,Z917⟩,⟨Z1936,(R Z5709 u109 109),Z1936,Z1936⟩,⟨(R u57 Z2946 57),Z7513,(R u57 Z2946 57),(R u57 Z2946 57)⟩,(R (R Z4026 u12 12) u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z4131 u84 84),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1023,(R Z5092 u84 84),Z1023,Z1023⟩,⟨(R u7 Z1990 7),Z5759,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u63 (R u57 Z3031 57) 63),Z7584,(R u63 (R u57 Z3031 57) 63),(R u63 (R u57 Z3031 57) 63)⟩⟩,⟨⟨Z247,(R (R (R Z4737 u12 12) u76 76) u93 93),Z247,Z247⟩,⟨Z1235,(R Z5229 u93 93),Z1235,Z1235⟩,⟨Z2234,(R Z6796 u28 28),Z2234,Z2234⟩,⟨Z3386,(R Z7787 u104 104),Z3386,Z3386⟩⟩,⟨⟨(R (R Z461 u12 12) u26 26),(R (R Z4838 u12 12) u76 76),(R (R Z461 u12 12) u26 26),(R (R Z461 u12 12) u26 26)⟩,⟨Z1553,(R Z5456 u109 109),Z1553,Z1553⟩,⟨(R u63 Z2407 63),Z6926,(R u63 Z2407 63),(R u63 Z2407 63)⟩,Z3649⟩,⟨⟨(R u71 Z748 71),(R Z4958 u109 109),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1756,Z5599,Z1756,Z1756⟩,⟨(R u116 Z2644 116),Z7179,(R u116 Z2644 116),(R u116 Z2644 116)⟩,Z3866⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4319,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1101,(R Z5117 u84 84),Z1101,Z1101⟩,⟨(R Z2055 u56 56),Z5797,(R Z2055 u56 56),(R Z2055 u56 56)⟩,⟨(R u116 Z3105 116),(R (R Z7613 u99 99) u104 104),(R u116 Z3105 116),(R u116 Z3105 116)⟩⟩,⟨⟨(R u7 Z304 7),(R (R (R Z4757 u12 12) u76 76) u84 84),(R u7 Z304 7),(R u7 Z304 7)⟩,⟨(R (R (R u90 Z1339 90) u94 94) u122 122),Z5253,(R (R (R u90 Z1339 90) u94 94) u122 122),(R (R (R u90 Z1339 90) u94 94) u122 122)⟩,⟨Z2256,(R Z6840 u28 28),Z2256,Z2256⟩,Z3446⟩,⟨⟨Z519,(R (R (R Z4860 u12 12) u76 76) u109 109),Z519,Z519⟩,⟨(R (R Z1628 u28 28) u64 64),Z5488,(R (R Z1628 u28 28) u64 64),(R (R Z1628 u28 28) u64 64)⟩,⟨Z2454,Z6981,Z2454,Z2454⟩,Z3710⟩,⟨⟨Z811,Z4981,Z811,Z811⟩,⟨Z1819,(R Z5627 u109 109),Z1819,Z1819⟩,⟨(R u117 Z2761 117),Z7268,(R u117 Z2761 117),(R u117 Z2761 117)⟩,(R Z3903 u84 84)⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4427,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u7 Z1141 7),(R Z5142 u84 84),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z2157,Z6057,Z2157,Z2157⟩,⟨(R (R u63 (R Z3234 u61 61) 63) u64 64),Z7701,(R (R u63 (R Z3234 u61 61) 63) u64 64),(R (R u63 (R Z3234 u61 61) 63) u64 64)⟩⟩,⟨⟨(R u71 Z330 71),(R (R Z4777 u12 12) u76 76),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨Z1373,(R Z5286 u109 109),Z1373,Z1373⟩,⟨(R Z2291 u76 76),(R Z6863 u99 99),(R Z2291 u76 76),(R Z2291 u76 76)⟩,Z3525⟩,⟨⟨(R (R Z649 u93 93) u109 109),(R (R Z4887 u12 12) u76 76),(R (R Z649 u93 93) u109 109),(R (R Z649 u93 93) u109 109)⟩,⟨(R u1 Z1672 1),(R Z5530 u93 93),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2507,(R (R Z7017 u99 99) u104 104),Z2507,Z2507⟩,Z3759⟩,⟨⟨Z876,Z5007,Z876,Z876⟩,⟨(R (R Z1866 u99 99) u104 104),Z5667,(R (R Z1866 u99 99) u104 104),(R (R Z1866 u99 99) u104 104)⟩,⟨(R u120 (R u116 Z2909 116) 120),Z7364,(R u120 (R u116 Z2909 116) 120),(R u120 (R u116 Z2909 116) 120)⟩,(R (R Z4004 u12 12) u76 76)⟩⟩,⟨⟨⟨(R Z166 u12 12),(R Z4523 u109 109),(R Z166 u12 12),(R Z166 u12 12)⟩,⟨Z1182,(R Z5208 u93 93),Z1182,Z1182⟩,⟨(R Z2186 u122 122),(R Z6743 u104 104),(R Z2186 u122 122),(R Z2186 u122 122)⟩,⟨Z3337,(R Z7744 u28 28),Z3337,Z3337⟩⟩,⟨⟨(R u80 (R u71 Z368 71) 80),(R (R (R Z4816 u12 12) u76 76) u93 93),(R u80 (R u71 Z368 71) 80),(R u80 (R u71 Z368 71) 80)⟩,⟨Z1427,Z5431,Z1427,Z1427⟩,⟨(R u62 Z2360 62),Z6893,(R u62 Z2360 62),(R u62 Z2360 62)⟩,Z3611⟩,⟨⟨Z696,Z4922,Z696,Z696⟩,⟨Z1734,(R Z5557 u93 93),Z1734,Z1734⟩,⟨(R Z2582 u52 52),(R Z7121 u99 99),(R Z2582 u52 52),(R Z2582 u52 52)⟩,Z3821⟩,⟨⟨Z938,Z5036,Z938,Z938⟩,⟨Z1945,Z5715,Z1945,Z1945⟩,⟨(R u121 Z2956 121),(R (R Z7524 u28 28) u99 99),(R u121 Z2956 121),(R u121 Z2956 121)⟩,(R (R Z4031 u12 12) u76 76)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),(R Z4052 u84 84),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R Z964 u84 84),(R (R Z5059 u84 84) u93 93),(R Z964 u84 84),(R Z964 u84 84)⟩,⟨Z1968,(R Z5726 u109 109),Z1968,Z1968⟩,⟨(R (R (R u121 Z2964 121) u122 122) u125 125),(R Z7541 u104 104),(R (R (R u121 Z2964 121) u122 122) u125 125),(R (R (R u121 Z2964 121) u122 122) u125 125)⟩⟩,⟨⟨(R (R Z192 u76 76) u84 84),(R Z4591 u109 109),(R (R Z192 u76 76) u84 84),(R (R Z192 u76 76) u84 84)⟩,⟨(R Z1205 u56 56),Z5213,(R Z1205 u56 56),(R Z1205 u56 56)⟩,⟨Z2196,(R Z6754 u28 28),Z2196,Z2196⟩,⟨Z3353,(R (R Z7759 u28 28) u104 104),Z3353,Z3353⟩⟩,⟨⟨(R u65 Z415 65),(R (R (R Z4821 u12 12) u76 76) u93 93),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R Z1469 u61 61),Z5436,(R Z1469 u61 61),(R Z1469 u61 61)⟩,⟨(R u62 Z2368 62),Z6898,(R u62 Z2368 62),(R u62 Z2368 62)⟩,Z3618⟩,⟨⟨(R u7 Z720 7),Z4927,(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1741,(R Z5566 u93 93),Z1741,Z1741⟩,⟨(R u116 Z2590 116),(R Z7147 u104 104),(R u116 Z2590 116),(R u116 Z2590 116)⟩,Z3833⟩⟩,⟨⟨⟨(R u65 Z25 65),(R Z4154 u84 84),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u117 Z1053 117),(R (R Z5102 u84 84) u93 93),(R u117 Z1053 117),(R u117 Z1053 117)⟩,⟨(R u71 Z2018 71),Z5768,(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R u121 Z3047 121),(R (R Z7592 u28 28) u104 104),(R u121 Z3047 121),(R u121 Z3047 121)⟩⟩,⟨⟨Z287,(R (R Z4742 u12 12) u76 76),Z287,Z287⟩,⟨(R u121 (R u90 Z1270 90) 121),Z5237,(R u121 (R u90 Z1270 90) 121),(R u121 (R u90 Z1270 90) 121)⟩,⟨(R Z2240 u99 99),(R Z6811 u99 99),(R Z2240 u99 99),(R Z2240 u99 99)⟩,⟨Z3415,(R Z7800 u99 99),Z3415,Z3415⟩⟩,⟨⟨(R u90 Z476 90),(R (R Z4843 u12 12) u76 76),(R u90 Z476 90),(R u90 Z476 90)⟩,⟨(R u63 Z1563 63),Z5466,(R u63 Z1563 63),(R u63 Z1563 63)⟩,⟨(R u63 Z2415 63),Z6959,(R u63 Z2415 63),(R u63 Z2415 63)⟩,Z3663⟩,⟨⟨(R u80 Z794 80),(R Z4966 u93 93),(R u80 Z794 80),(R u80 Z794 80)⟩,⟨Z1761,Z5606,Z1761,Z1761⟩,⟨(R Z2665 u99 99),(R Z7220 u99 99),(R Z2665 u99 99),(R Z2665 u99 99)⟩,Z3876⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4347,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1114,(R Z5125 u84 84),Z1114,Z1114⟩,⟨(R u57 Z2097 57),(R Z5818 u109 109),(R u57 Z2097 57),(R u57 Z2097 57)⟩,⟨(R Z3120 u122 122),Z7639,(R Z3120 u122 122),(R Z3120 u122 122)⟩⟩,⟨⟨(R u71 Z318 71),(R (R (R Z4762 u12 12) u76 76) u84 84),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨Z1358,Z5261,Z1358,Z1358⟩,⟨Z2270,(R Z6845 u28 28),Z2270,Z2270⟩,Z3491⟩,⟨⟨(R Z541 u76 76),(R (R (R Z4868 u12 12) u76 76) u109 109),(R Z541 u76 76),(R Z541 u76 76)⟩,⟨(R u80 Z1638 80),(R Z5509 u93 93),(R u80 Z1638 80),(R u80 Z1638 80)⟩,⟨(R (R Z2478 u16 16) u64 64),(R Z6995 u28 28),(R (R Z2478 u16 16) u64 64),(R (R Z2478 u16 16) u64 64)⟩,Z3727⟩,⟨⟨(R u1 Z827 1),Z4989,(R u1 Z827 1),(R u1 Z827 1)⟩,⟨Z1827,Z5638,Z1827,Z1827⟩,⟨(R (R (R u117 Z2770 117) u118 118) u125 125),Z7287,(R (R (R u117 Z2770 117) u118 118) u125 125),(R (R (R u117 Z2770 117) u118 118) u125 125)⟩,(R (R Z3974 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4442,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R u7 Z1149 7),(R Z5151 u84 84),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨Z2163,(R Z6726 u104 104),Z2163,Z2163⟩,⟨(R u126 (R u120 Z3304 120) 126),(R Z7715 u99 99),(R u126 (R u120 Z3304 120) 126),(R u126 (R u120 Z3304 120) 126)⟩⟩,⟨⟨(R u7 Z335 7),(R (R Z4801 u12 12) u76 76),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨Z1384,Z5298,Z1384,Z1384⟩,⟨Z2310,(R Z6875 u104 104),Z2310,Z2310⟩,Z3547⟩,⟨⟨(R Z676 u16 16),(R Z4906 u84 84),(R Z676 u16 16),(R Z676 u16 16)⟩,⟨(R u65 Z1695 65),(R Z5536 u93 93),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R u121 Z2541 121),Z7026,(R u121 Z2541 121),(R u121 Z2541 121)⟩,Z3775⟩,⟨⟨(R u90 Z895 90),Z5015,(R u90 Z895 90),(R u90 Z895 90)⟩,⟨(R u117 Z1903 117),(R Z5680 u109 109),(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨(R u57 Z2933 57),(R Z7494 u99 99),(R u57 Z2933 57),(R u57 Z2933 57)⟩,(R (R Z4011 u12 12) u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z4083,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z969,(R Z5063 u84 84),Z969,Z969⟩,⟨(R Z1975 u118 118),Z5733,(R Z1975 u118 118),(R Z1975 u118 118)⟩,⟨Z3018,(R Z7557 u104 104),Z3018,Z3018⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),(R Z4623 u109 109),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u120 Z1212 120),(R Z5222 u93 93),(R u120 Z1212 120),(R u120 Z1212 120)⟩,⟨Z2209,Z6760,Z2209,Z2209⟩,⟨Z3372,(R Z7765 u28 28),Z3372,Z3372⟩⟩,⟨⟨(R u65 Z424 65),(R (R Z4828 u12 12) u76 76),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R Z1473 u61 61),Z5444,(R Z1473 u61 61),(R Z1473 u61 61)⟩,⟨(R u126 Z2391 126),Z6914,(R u126 Z2391 126),(R u126 Z2391 126)⟩,Z3633⟩,⟨⟨(R u80 (R u71 Z733 71) 80),Z4931,(R u80 (R u71 Z733 71) 80),(R u80 (R u71 Z733 71) 80)⟩,⟨Z1749,(R Z5575 u93 93),Z1749,Z1749⟩,⟨Z2613,(R Z7157 u99 99),Z2613,Z2613⟩,Z3858⟩⟩,⟨⟨⟨(R u65 Z29 65),(R Z4182 u84 84),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1077,(R (R Z5106 u84 84) u93 93),Z1077,Z1077⟩,⟨Z2035,Z5777,Z2035,Z2035⟩,⟨(R u121 Z3060 121),Z7597,(R u121 Z3060 121),(R u121 Z3060 121)⟩⟩,⟨⟨Z291,(R (R Z4746 u12 12) u76 76),Z291,Z291⟩,⟨(R u90 Z1316 90),Z5241,(R u90 Z1316 90),(R u90 Z1316 90)⟩,⟨Z2244,Z6825,Z2244,Z2244⟩,⟨Z3424,(R (R Z7824 u99 99) u104 104),Z3424,Z3424⟩⟩,⟨⟨(R u90 Z486 90),(R (R Z4850 u12 12) u76 76),(R u90 Z486 90),(R u90 Z486 90)⟩,⟨(R Z1600 u93 93),Z5474,(R Z1600 u93 93),(R Z1600 u93 93)⟩,⟨Z2434,Z6967,Z2434,Z2434⟩,Z3675⟩,⟨⟨(R u80 Z804 80),(R (R Z4971 u93 93) u109 109),(R u80 Z804 80),(R u80 Z804 80)⟩,⟨Z1771,Z5611,Z1771,Z1771⟩,⟨(R u116 Z2700 116),(R (R Z7250 u28 28) u99 99),(R u116 Z2700 116),(R u116 Z2700 116)⟩,Z3880⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z4377 u93 93),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R (R Z1127 u94 94) u118 118),(R (R Z5130 u84 84) u109 109),(R (R Z1127 u94 94) u118 118),(R (R Z1127 u94 94) u118 118)⟩,⟨(R u121 Z2119 121),(R Z5830 u109 109),(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R u62 Z3193 62),Z7657,(R u62 Z3193 62),(R u62 Z3193 62)⟩⟩,⟨⟨(R u71 Z322 71),(R (R (R Z4770 u12 12) u76 76) u93 93),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R Z1363 u28 28),Z5271,(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨Z2276,(R Z6851 u104 104),Z2276,Z2276⟩,Z3505⟩,⟨⟨Z599,(R (R Z4874 u12 12) u76 76),Z599,Z599⟩,⟨Z1650,(R Z5514 u93 93),Z1650,Z1650⟩,⟨(R u80 Z2484 80),Z7003,(R u80 Z2484 80),(R u80 Z2484 80)⟩,Z3737⟩,⟨⟨(R u65 Z847 65),Z4996,(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1836,Z5657,Z1836,Z1836⟩,⟨(R u62 Z2792 62),(R Z7322 u28 28),(R u62 Z2792 62),(R u62 Z2792 62)⟩,(R (R Z3990 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z4478,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R u71 Z1165 71),(R Z5163 u84 84),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨Z2171,Z6735,Z2171,Z2171⟩,⟨Z3318,(R Z7733 u28 28),Z3318,Z3318⟩⟩,⟨⟨(R u7 Z341 7),(R (R Z4806 u12 12) u76 76),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨Z1389,(R Z5420 u93 93),Z1389,Z1389⟩,⟨(R Z2320 u61 61),Z6885,(R Z2320 u61 61),(R Z2320 u61 61)⟩,Z3574⟩,⟨⟨(R u80 Z680 80),(R Z4910 u84 84),(R u80 Z680 80),(R u80 Z680 80)⟩,⟨Z1712,(R (R Z5543 u93 93) u109 109),Z1712,Z1712⟩,⟨(R u121 Z2548 121),(R Z7046 u99 99),(R u121 Z2548 121),(R u121 Z2548 121)⟩,Z3782⟩,⟨⟨Z909,Z5022,Z909,Z909⟩,⟨Z1928,Z5691,Z1928,Z1928⟩,⟨(R u57 Z2940 57),(R Z7505 u99 99),(R u57 Z2940 57),(R u57 Z2940 57)⟩,(R (R Z4022 u12 12) u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z4095,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z982,(R Z5089 u84 84),Z982,Z982⟩,⟨(R u7 Z1984 7),Z5745,(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R u57 Z3022 57),Z7574,(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),Z4666,(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R u120 Z1224 120),(R Z5226 u93 93),(R u120 Z1224 120),(R u120 Z1224 120)⟩,⟨Z2222,Z6776,Z2222,Z2222⟩,⟨Z3382,(R (R Z7777 u99 99) u104 104),Z3382,Z3382⟩⟩,⟨⟨(R u65 Z431 65),(R (R Z4832 u12 12) u76 76),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u62 Z1515 62),Z5452,(R u62 Z1515 62),(R u62 Z1515 62)⟩,⟨Z2401,Z6921,Z2401,Z2401⟩,Z3644⟩,⟨⟨(R u71 Z742 71),Z4953,(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1753,Z5591,Z1753,Z1753⟩,⟨(R Z2637 u52 52),(R Z7166 u104 104),(R Z2637 u52 52),(R Z2637 u52 52)⟩,Z3862⟩⟩,⟨⟨⟨(R u65 Z33 65),Z4203,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z1092,(R (R Z5113 u84 84) u93 93),Z1092,Z1092⟩,⟨Z2052,(R Z5791 u109 109),Z2052,Z2052⟩,⟨(R (R (R Z3093 u28 28) u52 52) u64 64),(R Z7607 u104 104),(R (R (R Z3093 u28 28) u52 52) u64 64),(R (R (R Z3093 u28 28) u52 52) u64 64)⟩⟩,⟨⟨Z295,(R (R (R (R Z4754 u12 12) u76 76) u84 84) u93 93),Z295,Z295⟩,⟨(R (R (R u90 Z1336 90) u94 94) u122 122),(R Z5250 u109 109),(R (R (R u90 Z1336 90) u94 94) u122 122),(R (R (R u90 Z1336 90) u94 94) u122 122)⟩,⟨Z2250,(R Z6834 u104 104),Z2250,Z2250⟩,Z3430⟩,⟨⟨(R Z515 u12 12),(R (R Z4854 u12 12) u76 76),(R Z515 u12 12),(R Z515 u12 12)⟩,⟨(R Z1604 u127 127),(R Z5481 u109 109),(R Z1604 u127 127),(R Z1604 u127 127)⟩,⟨(R (R Z2451 u109 109) u127 127),(R Z6975 u99 99),(R (R Z2451 u109 109) u127 127),(R (R Z2451 u109 109) u127 127)⟩,Z3696⟩,⟨⟨(R u80 Z808 80),(R Z4977 u93 93),(R u80 Z808 80),(R u80 Z808 80)⟩,⟨Z1790,Z5619,Z1790,Z1790⟩,⟨(R u120 (R u116 Z2709 116) 120),Z7262,(R u120 (R u116 Z2709 116) 120),(R u120 (R u116 Z2709 116) 120)⟩,Z3885⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z4399 u93 93),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u7 Z1135 7),(R Z5138 u84 84),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z2136,Z5855,Z2136,Z2136⟩,⟨(R u63 Z3231 63),(R (R Z7692 u28 28) u104 104),(R u63 Z3231 63),(R u63 Z3231 63)⟩⟩,⟨⟨(R u71 Z327 71),(R (R Z4774 u12 12) u76 76),(R u71 Z327 71),(R u71 Z327 71)⟩,⟨Z1369,Z5278,Z1369,Z1369⟩,⟨Z2285,(R Z6858 u104 104),Z2285,Z2285⟩,Z3519⟩,⟨⟨Z621,(R (R (R Z4881 u12 12) u76 76) u109 109),Z621,Z621⟩,⟨Z1659,(R Z5522 u93 93),Z1659,Z1659⟩,⟨(R u80 Z2493 80),Z7012,(R u80 Z2493 80),(R u80 Z2493 80)⟩,Z3756⟩,⟨⟨(R u65 Z854 65),(R Z5004 u109 109),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1859,(R Z5664 u109 109),Z1859,Z1859⟩,⟨(R u120 (R u117 Z2852 117) 120),(R Z7356 u28 28),(R u120 (R u117 Z2852 117) 120),(R u120 (R u117 Z2852 117) 120)⟩,(R (R Z3998 u12 12) u76 76)⟩⟩,⟨⟨⟨(R Z162 u12 12),Z4494,(R Z162 u12 12),(R Z162 u12 12)⟩,⟨(R u71 Z1172 71),(R Z5172 u84 84),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨Z2180,Z6740,Z2180,Z2180⟩,⟨Z3323,(R (R Z7741 u28 28) u99 99),Z3323,Z3323⟩⟩,⟨⟨(R u71 Z363 71),(R (R (R Z4813 u12 12) u76 76) u93 93),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨Z1393,(R Z5425 u93 93),Z1393,Z1393⟩,⟨(R u62 Z2354 62),Z6890,(R u62 Z2354 62),(R u62 Z2354 62)⟩,Z3591⟩,⟨⟨(R u80 Z689 80),(R Z4915 u84 84),(R u80 Z689 80),(R u80 Z689 80)⟩,⟨Z1724,(R Z5549 u93 93),Z1724,Z1724⟩,⟨Z2566,(R Z7097 u28 28),Z2566,Z2566⟩,Z3789⟩,⟨⟨Z919,(R Z5030 u109 109),Z919,Z919⟩,⟨Z1937,Z5710,Z1937,Z1937⟩,⟨(R u57 Z2947 57),(R Z7515 u99 99),(R u57 Z2947 57),(R u57 Z2947 57)⟩,(R (R Z4027 u12 12) u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z4132 u84 84),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1044,(R (R Z5094 u84 84) u109 109),Z1044,Z1044⟩,⟨(R u7 Z1992 7),(R Z5761 u109 109),(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u57 Z3032 57),(R Z7588 u28 28),(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨Z267,(R (R Z4738 u12 12) u76 76),Z267,Z267⟩,⟨(R u57 Z1248 57),(R Z5230 u93 93),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R Z2236 u99 99),(R Z6799 u99 99),(R Z2236 u99 99),(R Z2236 u99 99)⟩,⟨Z3388,(R Z7788 u104 104),Z3388,Z3388⟩⟩,⟨⟨(R Z462 u12 12),(R (R Z4839 u12 12) u76 76),(R Z462 u12 12),(R Z462 u12 12)⟩,⟨Z1554,Z5457,Z1554,Z1554⟩,⟨Z2408,Z6929,Z2408,Z2408⟩,Z3651⟩,⟨⟨(R u71 Z749 71),Z4959,(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1757,(R Z5600 u109 109),Z1757,Z1757⟩,⟨(R u116 Z2646 116),Z7185,(R u116 Z2646 116),(R u116 Z2646 116)⟩,Z3868⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4322,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1102,(R Z5118 u84 84),Z1102,Z1102⟩,⟨Z2083,Z5800,Z2083,Z2083⟩,⟨(R u116 Z3106 116),(R Z7614 u99 99),(R u116 Z3106 116),(R u116 Z3106 116)⟩⟩,⟨⟨(R u7 Z308 7),(R (R (R Z4758 u12 12) u76 76) u84 84),(R u7 Z308 7),(R u7 Z308 7)⟩,⟨(R (R (R u90 Z1340 90) u94 94) u122 122),Z5256,(R (R (R u90 Z1340 90) u94 94) u122 122),(R (R (R u90 Z1340 90) u94 94) u122 122)⟩,⟨Z2259,(R (R Z6841 u28 28) u99 99),Z2259,Z2259⟩,Z3451⟩,⟨⟨Z532,(R (R Z4861 u12 12) u76 76),Z532,Z532⟩,⟨(R (R (R Z1629 u16 16) u28 28) u64 64),Z5489,(R (R (R Z1629 u16 16) u28 28) u64 64),(R (R (R Z1629 u16 16) u28 28) u64 64)⟩,⟨Z2455,Z6983,Z2455,Z2455⟩,Z3713⟩,⟨⟨(R u1 Z814 1),(R Z4983 u109 109),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1820,(R Z5630 u109 109),Z1820,Z1820⟩,⟨(R u117 Z2764 117),(R (R Z7273 u99 99) u104 104),(R u117 Z2764 117),(R u117 Z2764 117)⟩,Z3915⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4428,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u7 Z1143 7),(R Z5143 u84 84),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨Z2159,Z6713,Z2159,Z2159⟩,⟨(R (R u63 (R Z3235 u61 61) 63) u64 64),(R Z7707 u104 104),(R (R u63 (R Z3235 u61 61) 63) u64 64),(R (R u63 (R Z3235 u61 61) 63) u64 64)⟩⟩,⟨⟨(R u71 Z331 71),(R (R Z4778 u12 12) u76 76),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨Z1374,(R Z5290 u109 109),Z1374,Z1374⟩,⟨(R Z2292 u76 76),(R (R Z6864 u99 99) u104 104),(R Z2292 u76 76),(R Z2292 u76 76)⟩,Z3528⟩,⟨⟨(R (R Z650 u93 93) u109 109),(R (R Z4889 u12 12) u76 76),(R (R Z650 u93 93) u109 109),(R (R Z650 u93 93) u109 109)⟩,⟨(R u1 Z1674 1),(R Z5532 u93 93),(R u1 Z1674 1),(R u1 Z1674 1)⟩,⟨(R u57 Z2509 57),(R Z7018 u99 99),(R u57 Z2509 57),(R u57 Z2509 57)⟩,Z3760⟩,⟨⟨Z877,Z5010,Z877,Z877⟩,⟨Z1871,Z5670,Z1871,Z1871⟩,⟨(R u120 (R u116 Z2911 116) 120),Z7367,(R u120 (R u116 Z2911 116) 120),(R u120 (R u116 Z2911 116) 120)⟩,(R (R Z4006 u12 12) u76 76)⟩⟩,⟨⟨⟨(R (R Z188 u76 76) u84 84),Z4554,(R (R Z188 u76 76) u84 84),(R (R Z188 u76 76) u84 84)⟩,⟨Z1187,Z5209,Z1187,Z1187⟩,⟨(R Z2187 u122 122),Z6744,(R Z2187 u122 122),(R Z2187 u122 122)⟩,⟨Z3339,(R (R (R Z7749 u28 28) u99 99) u104 104),Z3339,Z3339⟩⟩,⟨⟨Z387,(R (R (R Z4817 u12 12) u76 76) u93 93),Z387,Z387⟩,⟨(R u90 Z1433 90),Z5432,(R u90 Z1433 90),(R u90 Z1433 90)⟩,⟨(R u62 Z2362 62),(R Z6894 u99 99),(R u62 Z2362 62),(R u62 Z2362 62)⟩,Z3613⟩,⟨⟨(R Z703 u94 94),(R Z4923 u93 93),(R Z703 u94 94),(R Z703 u94 94)⟩,⟨Z1735,(R (R Z5559 u93 93) u109 109),Z1735,Z1735⟩,⟨(R Z2584 u52 52),(R Z7123 u104 104),(R Z2584 u52 52),(R Z2584 u52 52)⟩,Z3823⟩,⟨⟨Z940,Z5037,Z940,Z940⟩,⟨Z1949,(R Z5717 u109 109),Z1949,Z1949⟩,⟨(R u121 Z2957 121),(R (R Z7526 u28 28) u104 104),(R u121 Z2957 121),(R u121 Z2957 121)⟩,(R (R Z4041 u12 12) u76 76)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z4067 u93 93),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R Z966 u84 84),(R Z5060 u84 84),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨(R (R Z1971 u104 104) u118 118),(R Z5727 u109 109),(R (R Z1971 u104 104) u118 118),(R (R Z1971 u104 104) u118 118)⟩,⟨(R u62 (R u57 Z2966 57) 62),Z7542,(R u62 (R u57 Z2966 57) 62),(R u62 (R u57 Z2966 57) 62)⟩⟩,⟨⟨(R (R Z193 u76 76) u84 84),Z4595,(R (R Z193 u76 76) u84 84),(R (R Z193 u76 76) u84 84)⟩,⟨(R Z1206 u56 56),(R Z5214 u109 109),(R Z1206 u56 56),(R Z1206 u56 56)⟩,⟨Z2198,Z6756,Z2198,Z2198⟩,⟨Z3355,(R (R Z7760 u28 28) u104 104),Z3355,Z3355⟩⟩,⟨⟨(R u65 Z418 65),(R (R (R Z4824 u12 12) u76 76) u93 93),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R Z1470 u61 61),Z5437,(R Z1470 u61 61),(R Z1470 u61 61)⟩,⟨(R u126 Z2386 126),Z6900,(R u126 Z2386 126),(R u126 Z2386 126)⟩,Z3619⟩,⟨⟨(R u7 Z722 7),Z4928,(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1743,(R Z5567 u93 93),Z1743,Z1743⟩,⟨Z2596,(R Z7152 u99 99),Z2596,Z2596⟩,Z3835⟩⟩,⟨⟨⟨(R u65 Z26 65),(R (R Z4160 u84 84) u109 109),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u117 Z1056 117),(R (R Z5103 u84 84) u93 93),(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨(R u71 Z2019 71),Z5769,(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u121 Z3048 121),(R Z7593 u28 28),(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨Z288,(R (R (R Z4743 u12 12) u76 76) u109 109),Z288,Z288⟩,⟨(R u121 (R u90 Z1271 90) 121),Z5238,(R u121 (R u90 Z1271 90) 121),(R u121 (R u90 Z1271 90) 121)⟩,⟨(R Z2241 u99 99),(R Z6813 u104 104),(R Z2241 u99 99),(R Z2241 u99 99)⟩,⟨Z3417,(R Z7808 u104 104),Z3417,Z3417⟩⟩,⟨⟨(R u90 Z483 90),(R (R Z4844 u12 12) u76 76),(R u90 Z483 90),(R u90 Z483 90)⟩,⟨Z1564,Z5467,Z1564,Z1564⟩,⟨(R u63 Z2417 63),(R Z6961 u28 28),(R u63 Z2417 63),(R u63 Z2417 63)⟩,Z3665⟩,⟨⟨(R u80 Z798 80),(R Z4967 u93 93),(R u80 Z798 80),(R u80 Z798 80)⟩,⟨Z1762,Z5608,Z1762,Z1762⟩,⟨(R u120 (R u116 Z2693 116) 120),Z7224,(R u120 (R u116 Z2693 116) 120),(R u120 (R u116 Z2693 116) 120)⟩,Z3877⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4348,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R Z1123 u94 94),(R Z5127 u84 84),(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨(R u57 Z2099 57),(R Z5821 u109 109),(R u57 Z2099 57),(R u57 Z2099 57)⟩,⟨(R u62 Z3188 62),(R Z7643 u28 28),(R u62 Z3188 62),(R u62 Z3188 62)⟩⟩,⟨⟨(R u71 Z319 71),(R (R (R Z4763 u12 12) u76 76) u84 84),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨Z1359,Z5263,Z1359,Z1359⟩,⟨Z2271,(R Z6847 u28 28),Z2271,Z2271⟩,Z3498⟩,⟨⟨(R Z543 u76 76),(R (R Z4869 u12 12) u76 76),(R Z543 u76 76),(R Z543 u76 76)⟩,⟨(R u80 Z1640 80),(R Z5510 u93 93),(R u80 Z1640 80),(R u80 Z1640 80)⟩,⟨(R (R Z2479 u16 16) u64 64),(R (R Z6996 u28 28) u104 104),(R (R Z2479 u16 16) u64 64),(R (R Z2479 u16 16) u64 64)⟩,Z3729⟩,⟨⟨(R u65 Z840 65),Z4991,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1829,Z5653,Z1829,Z1829⟩,⟨(R (R u117 Z2771 117) u125 125),Z7308,(R (R u117 Z2771 117) u125 125),(R (R u117 Z2771 117) u125 125)⟩,(R (R (R Z3978 u12 12) u76 76) u84 84)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4443,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u71 Z1158 71),(R Z5155 u84 84),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨Z2164,Z6727,Z2164,Z2164⟩,⟨(R u126 (R u120 Z3305 120) 126),(R Z7723 u104 104),(R u126 (R u120 Z3305 120) 126),(R u126 (R u120 Z3305 120) 126)⟩⟩,⟨⟨(R u7 Z337 7),(R (R Z4802 u12 12) u76 76),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨Z1385,Z5301,Z1385,Z1385⟩,⟨(R Z2316 u61 61),Z6878,(R Z2316 u61 61),(R Z2316 u61 61)⟩,Z3550⟩,⟨⟨Z677,(R (R Z4907 u84 84) u93 93),Z677,Z677⟩,⟨(R u65 Z1703 65),(R Z5537 u93 93),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R u121 Z2542 121),Z7031,(R u121 Z2542 121),(R u121 Z2542 121)⟩,Z3776⟩,⟨⟨(R u90 Z899 90),Z5016,(R u90 Z899 90),(R u90 Z899 90)⟩,⟨(R Z1919 u109 109),(R Z5681 u109 109),(R Z1919 u109 109),(R Z1919 u109 109)⟩,⟨(R u57 Z2936 57),Z7497,(R u57 Z2936 57),(R u57 Z2936 57)⟩,(R (R Z4012 u12 12) u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z4086,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨Z971,(R Z5067 u84 84),Z971,Z971⟩,⟨(R (R Z1976 u104 104) u118 118),Z5736,(R (R Z1976 u104 104) u118 118),(R (R Z1976 u104 104) u118 118)⟩,⟨(R u63 (R u57 Z3019 57) 63),Z7561,(R u63 (R u57 Z3019 57) 63),(R u63 (R u57 Z3019 57) 63)⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),(R Z4627 u109 109),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u120 Z1217 120),(R Z5223 u93 93),(R u120 Z1217 120),(R u120 Z1217 120)⟩,⟨Z2210,Z6761,Z2210,Z2210⟩,⟨Z3373,(R Z7769 u99 99),Z3373,Z3373⟩⟩,⟨⟨(R u65 Z427 65),(R (R Z4829 u12 12) u76 76),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u62 Z1504 62),Z5445,(R u62 Z1504 62),(R u62 Z1504 62)⟩,⟨(R u126 Z2393 126),Z6916,(R u126 Z2393 126),(R u126 Z2393 126)⟩,Z3635⟩,⟨⟨(R u80 (R u71 Z736 71) 80),Z4932,(R u80 (R u71 Z736 71) 80),(R u80 (R u71 Z736 71) 80)⟩,⟨Z1750,Z5587,Z1750,Z1750⟩,⟨Z2632,(R Z7158 u104 104),Z2632,Z2632⟩,Z3859⟩⟩,⟨⟨⟨(R u65 Z30 65),Z4195,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1079,(R (R (R Z5107 u84 84) u93 93) u109 109),Z1079,Z1079⟩,⟨Z2041,Z5781,Z2041,Z2041⟩,⟨(R Z3069 u127 127),(R Z7598 u99 99),(R Z3069 u127 127),(R Z3069 u127 127)⟩⟩,⟨⟨Z292,(R (R Z4749 u12 12) u76 76),Z292,Z292⟩,⟨(R u90 Z1317 90),Z5242,(R u90 Z1317 90),(R u90 Z1317 90)⟩,⟨Z2245,(R Z6829 u28 28),Z2245,Z2245⟩,⟨Z3425,(R Z7827 u99 99),Z3425,Z3425⟩⟩,⟨⟨(R Z488 u76 76),(R (R (R Z4851 u12 12) u76 76) u109 109),(R Z488 u76 76),(R Z488 u76 76)⟩,⟨(R (R Z1601 u93 93) u127 127),Z5475,(R (R Z1601 u93 93) u127 127),(R (R Z1601 u93 93) u127 127)⟩,⟨(R (R Z2448 u109 109) u127 127),Z6968,(R (R Z2448 u109 109) u127 127),(R (R Z2448 u109 109) u127 127)⟩,Z3689⟩,⟨⟨(R u80 (R Z805 u76 76) 80),(R Z4972 u93 93),(R u80 (R Z805 u76 76) 80),(R u80 (R Z805 u76 76) 80)⟩,⟨Z1773,Z5612,Z1773,Z1773⟩,⟨(R u120 (R u116 Z2703 116) 120),(R (R Z7252 u28 28) u104 104),(R u120 (R u116 Z2703 116) 120),(R u120 (R u116 Z2703 116) 120)⟩,Z3881⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z4387 u93 93),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R (R Z1128 u94 94) u118 118),(R Z5131 u84 84),(R (R Z1128 u94 94) u118 118),(R (R Z1128 u94 94) u118 118)⟩,⟨(R u121 Z2123 121),Z5838,(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R (R u62 (R Z3194 u61 61) 62) u64 64),Z7682,(R (R u62 (R Z3194 u61 61) 62) u64 64),(R (R u62 (R Z3194 u61 61) 62) u64 64)⟩⟩,⟨⟨(R u71 Z324 71),(R (R Z4771 u12 12) u76 76),(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R Z1364 u28 28),Z5272,(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨Z2279,Z6852,Z2279,Z2279⟩,Z3506⟩,⟨⟨Z609,(R (R (R Z4876 u12 12) u76 76) u109 109),Z609,Z609⟩,⟨(R u80 Z1651 80),(R Z5515 u93 93),(R u80 Z1651 80),(R u80 Z1651 80)⟩,⟨Z2486,Z7005,Z2486,Z2486⟩,Z3738⟩,⟨⟨(R u65 Z849 65),Z5000,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R Z1839 u52 52),Z5658,(R Z1839 u52 52),(R Z1839 u52 52)⟩,⟨Z2825,(R Z7333 u28 28),Z2825,Z2825⟩,(R (R (R Z3994 u12 12) u76 76) u93 93)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R Z4482 u109 109),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R u71 Z1167 71),(R (R Z5165 u84 84) u109 109),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨Z2173,Z6737,Z2173,Z2173⟩,⟨Z3319,(R (R Z7734 u28 28) u99 99),Z3319,Z3319⟩⟩,⟨⟨(R u7 Z344 7),(R (R Z4807 u12 12) u76 76),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨Z1390,(R Z5421 u93 93),Z1390,Z1390⟩,⟨(R Z2321 u61 61),Z6887,(R Z2321 u61 61),(R Z2321 u61 61)⟩,Z3575⟩,⟨⟨(R u80 Z682 80),(R Z4911 u84 84),(R u80 Z682 80),(R u80 Z682 80)⟩,⟨Z1713,(R Z5544 u93 93),Z1713,Z1713⟩,⟨(R u121 (R u117 Z2550 117) 121),(R Z7048 u104 104),(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,Z3783⟩,⟨⟨(R u90 Z910 90),Z5024,(R u90 Z910 90),(R u90 Z910 90)⟩,⟨Z1930,Z5696,Z1930,Z1930⟩,⟨(R u57 Z2941 57),Z7508,(R u57 Z2941 57),(R u57 Z2941 57)⟩,(R (R Z4023 u12 12) u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z4100,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R (R Z992 u28 28) u52 52),(R Z5090 u84 84),(R (R Z992 u28 28) u52 52),(R (R Z992 u28 28) u52 52)⟩,⟨(R u7 Z1986 7),(R Z5753 u109 109),(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R u63 (R u57 Z3029 57) 63),(R Z7578 u28 28),(R u63 (R u57 Z3029 57) 63),(R u63 (R u57 Z3029 57) 63)⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),(R (R (R Z4733 u12 12) u76 76) u84 84),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R u120 Z1228 120),(R (R Z5227 u93 93) u109 109),(R u120 Z1228 120),(R u120 Z1228 120)⟩,⟨Z2225,Z6793,Z2225,Z2225⟩,⟨Z3384,(R Z7778 u99 99),Z3384,Z3384⟩⟩,⟨⟨Z436,(R (R Z4833 u12 12) u76 76),Z436,Z436⟩,⟨(R u62 Z1516 62),Z5454,(R u62 Z1516 62),(R u62 Z1516 62)⟩,⟨Z2402,(R Z6922 u28 28),Z2402,Z2402⟩,Z3645⟩,⟨⟨(R u71 Z745 71),Z4955,(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1754,Z5596,Z1754,Z1754⟩,⟨(R u116 Z2640 116),Z7174,(R u116 Z2640 116),(R u116 Z2640 116)⟩,Z3863⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z4313 u93 93),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1098,(R Z5115 u84 84),Z1098,Z1098⟩,⟨(R Z2053 u56 56),(R Z5794 u109 109),(R Z2053 u56 56),(R Z2053 u56 56)⟩,⟨(R (R Z3094 u28 28) u64 64),Z7608,(R (R Z3094 u28 28) u64 64),(R (R Z3094 u28 28) u64 64)⟩⟩,⟨⟨Z296,(R (R (R Z4755 u12 12) u76 76) u84 84),Z296,Z296⟩,⟨(R (R (R u90 Z1337 90) u94 94) u122 122),Z5251,(R (R (R u90 Z1337 90) u94 94) u122 122),(R (R (R u90 Z1337 90) u94 94) u122 122)⟩,⟨Z2253,Z6835,Z2253,Z2253⟩,Z3441⟩,⟨⟨(R Z517 u12 12),(R (R Z4857 u12 12) u76 76),(R Z517 u12 12),(R Z517 u12 12)⟩,⟨(R (R Z1605 u93 93) u127 127),(R Z5482 u109 109),(R (R Z1605 u93 93) u127 127),(R (R Z1605 u93 93) u127 127)⟩,⟨(R Z2452 u127 127),Z6978,(R Z2452 u127 127),(R Z2452 u127 127)⟩,Z3707⟩,⟨⟨(R u80 (R Z809 u76 76) 80),Z4979,(R u80 (R Z809 u76 76) 80),(R u80 (R Z809 u76 76) 80)⟩,⟨Z1791,(R Z5625 u109 109),Z1791,Z1791⟩,⟨(R u116 (R Z2716 u84 84) 116),(R Z7265 u99 99),(R u116 (R Z2716 u84 84) 116),(R u116 (R Z2716 u84 84) 116)⟩,Z3886⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z4416 u93 93),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u7 Z1137 7),(R (R Z5140 u84 84) u109 109),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨Z2145,Z5957,Z2145,Z2145⟩,⟨(R (R u63 (R Z3232 u61 61) 63) u64 64),(R Z7693 u28 28),(R (R u63 (R Z3232 u61 61) 63) u64 64),(R (R u63 (R Z3232 u61 61) 63) u64 64)⟩⟩,⟨⟨(R u71 Z328 71),(R (R Z4775 u12 12) u76 76),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨Z1370,Z5279,Z1370,Z1370⟩,⟨Z2289,Z6859,Z2289,Z2289⟩,Z3521⟩,⟨⟨Z625,(R (R Z4883 u12 12) u76 76),Z625,Z625⟩,⟨(R u1 Z1663 1),(R (R Z5524 u93 93) u109 109),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u80 Z2499 80),Z7013,(R u80 Z2499 80),(R u80 Z2499 80)⟩,Z3757⟩,⟨⟨(R u65 Z856 65),Z5005,(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R u116 Z1860 116),Z5665,(R u116 Z1860 116),(R u116 Z1860 116)⟩,⟨(R u120 (R u117 Z2854 117) 120),(R (R Z7357 u28 28) u104 104),(R u120 (R u117 Z2854 117) 120),(R u120 (R u117 Z2854 117) 120)⟩,(R (R Z3999 u12 12) u76 76)⟩⟩,⟨⟨⟨(R Z163 u12 12),Z4506,(R Z163 u12 12),(R Z163 u12 12)⟩,⟨(R u71 Z1174 71),(R Z5176 u84 84),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R Z2183 u122 122),(R Z6741 u99 99),(R Z2183 u122 122),(R Z2183 u122 122)⟩,⟨Z3326,(R Z7742 u28 28),Z3326,Z3326⟩⟩,⟨⟨(R u80 (R u71 Z365 71) 80),(R (R (R Z4814 u12 12) u76 76) u93 93),(R u80 (R u71 Z365 71) 80),(R u80 (R u71 Z365 71) 80)⟩,⟨(R u90 Z1421 90),(R Z5426 u93 93),(R u90 Z1421 90),(R u90 Z1421 90)⟩,⟨(R u62 Z2356 62),(R Z6891 u28 28),(R u62 Z2356 62),(R u62 Z2356 62)⟩,Z3595⟩,⟨⟨(R u80 Z691 80),(R Z4916 u84 84),(R u80 Z691 80),(R u80 Z691 80)⟩,⟨Z1726,(R Z5552 u93 93),Z1726,Z1726⟩,⟨Z2579,(R Z7100 u99 99),Z2579,Z2579⟩,Z3792⟩,⟨⟨Z926,(R Z5031 u109 109),Z926,Z926⟩,⟨Z1942,Z5711,Z1942,Z1942⟩,⟨(R (R u57 Z2948 57) u61 61),Z7518,(R (R u57 Z2948 57) u61 61),(R (R u57 Z2948 57) u61 61)⟩,(R (R Z4028 u12 12) u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z4135 u84 84) u93 93),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R Z1046 u53 53),(R Z5095 u84 84),(R Z1046 u53 53),(R Z1046 u53 53)⟩,⟨(R u7 Z1995 7),(R Z5762 u109 109),(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u57 Z3033 57),(R Z7589 u28 28),(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨Z268,(R (R Z4739 u12 12) u76 76),Z268,Z268⟩,⟨(R u57 Z1251 57),(R Z5233 u93 93),(R u57 Z1251 57),(R u57 Z1251 57)⟩,⟨(R Z2237 u99 99),Z6802,(R Z2237 u99 99),(R Z2237 u99 99)⟩,⟨Z3390,Z7791,Z3390,Z3390⟩⟩,⟨⟨(R (R Z464 u12 12) u26 26),(R (R Z4840 u12 12) u76 76),(R (R Z464 u12 12) u26 26),(R (R Z464 u12 12) u26 26)⟩,⟨(R u63 Z1557 63),Z5458,(R u63 Z1557 63),(R u63 Z1557 63)⟩,⟨(R u63 Z2409 63),Z6931,(R u63 Z2409 63),(R u63 Z2409 63)⟩,Z3656⟩,⟨⟨(R u71 Z751 71),Z4960,(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1758,Z5601,Z1758,Z1758⟩,⟨(R u116 Z2648 116),Z7203,(R u116 Z2648 116),(R u116 Z2648 116)⟩,Z3873⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4334,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1103,(R (R Z5119 u84 84) u109 109),Z1103,Z1103⟩,⟨(R u57 Z2086 57),Z5802,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u116 Z3114 116),(R Z7615 u99 99),(R u116 Z3114 116),(R u116 Z3114 116)⟩⟩,⟨⟨(R u7 Z309 7),(R (R (R Z4759 u12 12) u76 76) u84 84),(R u7 Z309 7),(R u7 Z309 7)⟩,⟨Z1341,Z5258,Z1341,Z1341⟩,⟨(R Z2264 u12 12),(R Z6842 u28 28),(R Z2264 u12 12),(R Z2264 u12 12)⟩,Z3452⟩,⟨⟨Z535,(R (R Z4862 u12 12) u76 76),Z535,Z535⟩,⟨(R (R (R Z1631 u16 16) u28 28) u64 64),Z5492,(R (R (R Z1631 u16 16) u28 28) u64 64),(R (R (R Z1631 u16 16) u28 28) u64 64)⟩,⟨Z2459,Z6988,Z2459,Z2459⟩,Z3716⟩,⟨⟨(R u1 Z817 1),Z4984,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1822,Z5632,Z1822,Z1822⟩,⟨(R (R (R u117 Z2766 117) u118 118) u125 125),(R Z7274 u99 99),(R (R (R u117 Z2766 117) u118 118) u125 125),(R (R (R u117 Z2766 117) u118 118) u125 125)⟩,Z3931⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4431,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u7 Z1145 7),(R Z5146 u84 84),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨Z2160,(R Z6721 u28 28),Z2160,Z2160⟩,⟨(R u126 (R u120 Z3301 120) 126),Z7708,(R u126 (R u120 Z3301 120) 126),(R u126 (R u120 Z3301 120) 126)⟩⟩,⟨⟨(R u71 Z332 71),(R (R Z4782 u12 12) u76 76),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨Z1375,Z5292,Z1375,Z1375⟩,⟨(R Z2293 u76 76),(R Z6865 u99 99),(R Z2293 u76 76),(R Z2293 u76 76)⟩,Z3531⟩,⟨⟨(R (R Z651 u93 93) u109 109),(R (R Z4892 u12 12) u76 76),(R (R Z651 u93 93) u109 109),(R (R Z651 u93 93) u109 109)⟩,⟨(R u1 Z1675 1),(R Z5533 u93 93),(R u1 Z1675 1),(R u1 Z1675 1)⟩,⟨(R u57 Z2515 57),(R Z7019 u99 99),(R u57 Z2515 57),(R u57 Z2515 57)⟩,Z3762⟩,⟨⟨(R Z885 u26 26),Z5012,(R Z885 u26 26),(R Z885 u26 26)⟩,⟨(R Z1894 u53 53),(R Z5672 u109 109),(R Z1894 u53 53),(R Z1894 u53 53)⟩,⟨(R u120 Z2913 120),(R Z7370 u99 99),(R u120 Z2913 120),(R u120 Z2913 120)⟩,(R (R Z4007 u12 12) u76 76)⟩⟩,⟨⟨⟨(R Z189 u76 76),(R Z4559 u109 109),(R Z189 u76 76),(R Z189 u76 76)⟩,⟨Z1193,Z5210,Z1193,Z1193⟩,⟨(R Z2188 u122 122),Z6745,(R Z2188 u122 122),(R Z2188 u122 122)⟩,⟨Z3341,(R (R Z7750 u28 28) u99 99),Z3341,Z3341⟩⟩,⟨⟨(R u1 Z389 1),(R (R (R (R Z4818 u12 12) u76 76) u93 93) u109 109),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R (R Z1445 u76 76) u84 84),Z5433,(R (R Z1445 u76 76) u84 84),(R (R Z1445 u76 76) u84 84)⟩,⟨(R u62 Z2364 62),Z6895,(R u62 Z2364 62),(R u62 Z2364 62)⟩,Z3614⟩,⟨⟨Z705,Z4924,Z705,Z705⟩,⟨Z1738,(R (R Z5560 u93 93) u109 109),Z1738,Z1738⟩,⟨Z2585,(R (R Z7130 u28 28) u99 99),Z2585,Z2585⟩,Z3824⟩,⟨⟨Z942,Z5040,Z942,Z942⟩,⟨Z1955,Z5718,Z1955,Z1955⟩,⟨(R u121 Z2961 121),(R Z7532 u99 99),(R u121 Z2961 121),(R u121 Z2961 121)⟩,(R (R Z4042 u12 12) u76 76)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z4071,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R Z967 u84 84),(R Z5061 u84 84),(R Z967 u84 84),(R Z967 u84 84)⟩,⟨(R (R Z1973 u104 104) u118 118),(R Z5730 u109 109),(R (R Z1973 u104 104) u118 118),(R (R Z1973 u104 104) u118 118)⟩,⟨(R u62 (R u57 Z2970 57) 62),(R (R Z7547 u99 99) u104 104),(R u62 (R u57 Z2970 57) 62),(R u62 (R u57 Z2970 57) 62)⟩⟩,⟨⟨Z194,Z4602,Z194,Z194⟩,⟨(R Z1207 u56 56),Z5215,(R Z1207 u56 56),(R Z1207 u56 56)⟩,⟨Z2200,(R Z6757 u99 99),Z2200,Z2200⟩,⟨Z3357,(R (R Z7762 u28 28) u104 104),Z3357,Z3357⟩⟩,⟨⟨(R u65 Z421 65),(R (R Z4826 u12 12) u76 76),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R Z1471 u61 61),Z5438,(R Z1471 u61 61),(R Z1471 u61 61)⟩,⟨(R u126 Z2388 126),Z6905,(R u126 Z2388 126),(R u126 Z2388 126)⟩,Z3620⟩,⟨⟨(R u7 Z723 7),(R Z4929 u109 109),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1744,(R Z5570 u93 93),Z1744,Z1744⟩,⟨(R u116 Z2602 116),(R (R Z7153 u99 99) u104 104),(R u116 Z2602 116),(R u116 Z2602 116)⟩,Z3840⟩⟩,⟨⟨⟨(R u65 Z27 65),(R Z4162 u84 84),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R Z1070 u93 93),(R (R Z5104 u84 84) u93 93),(R Z1070 u93 93),(R Z1070 u93 93)⟩,⟨(R u71 Z2023 71),Z5772,(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R u121 Z3058 121),(R Z7594 u28 28),(R u121 Z3058 121),(R u121 Z3058 121)⟩⟩,⟨⟨Z289,(R (R Z4744 u12 12) u76 76),Z289,Z289⟩,⟨(R u121 Z1276 121),(R Z5239 u109 109),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2242,Z6814,Z2242,Z2242⟩,⟨Z3420,(R Z7809 u104 104),Z3420,Z3420⟩⟩,⟨⟨Z484,(R (R Z4847 u12 12) u76 76),Z484,Z484⟩,⟨(R u63 Z1566 63),Z5468,(R u63 Z1566 63),(R u63 Z1566 63)⟩,⟨Z2423,(R Z6964 u99 99),Z2423,Z2423⟩,Z3670⟩,⟨⟨(R u80 Z799 80),(R Z4968 u93 93),(R u80 Z799 80),(R u80 Z799 80)⟩,⟨Z1763,(R Z5609 u109 109),Z1763,Z1763⟩,⟨(R u120 (R u116 Z2697 116) 120),(R Z7241 u99 99),(R u120 (R u116 Z2697 116) 120),(R u120 (R u116 Z2697 116) 120)⟩,Z3878⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4350,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R (R Z1124 u94 94) u118 118),(R Z5128 u84 84),(R (R Z1124 u94 94) u118 118),(R (R Z1124 u94 94) u118 118)⟩,⟨(R u121 Z2112 121),(R Z5823 u109 109),(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨(R u62 Z3191 62),(R (R Z7647 u28 28) u104 104),(R u62 Z3191 62),(R u62 Z3191 62)⟩⟩,⟨⟨(R u71 Z320 71),(R (R (R Z4766 u12 12) u76 76) u84 84),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨Z1361,Z5266,Z1361,Z1361⟩,⟨Z2273,Z6848,Z2273,Z2273⟩,Z3501⟩,⟨⟨(R Z544 u76 76),(R (R Z4870 u12 12) u76 76),(R Z544 u76 76),(R Z544 u76 76)⟩,⟨(R u80 Z1642 80),(R Z5511 u93 93),(R u80 Z1642 80),(R u80 Z1642 80)⟩,⟨(R (R Z2480 u16 16) u64 64),(R Z6998 u28 28),(R (R Z2480 u16 16) u64 64),(R (R Z2480 u16 16) u64 64)⟩,Z3733⟩,⟨⟨(R u65 Z843 65),Z4992,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1831,(R Z5655 u109 109),Z1831,Z1831⟩,⟨(R u62 Z2789 62),Z7309,(R u62 Z2789 62),(R u62 Z2789 62)⟩,(R (R (R Z3980 u12 12) u76 76) u84 84)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4447,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R u71 Z1161 71),(R (R Z5157 u84 84) u109 109),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨Z2167,Z6731,Z2167,Z2167⟩,⟨(R u126 Z3306 126),Z7727,(R u126 Z3306 126),(R u126 Z3306 126)⟩⟩,⟨⟨(R u7 Z338 7),(R (R Z4803 u12 12) u76 76),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨Z1386,(R Z5418 u93 93),Z1386,Z1386⟩,⟨(R Z2318 u61 61),Z6882,(R Z2318 u61 61),(R Z2318 u61 61)⟩,Z3551⟩,⟨⟨(R Z678 u16 16),(R Z4908 u84 84),(R Z678 u16 16),(R Z678 u16 16)⟩,⟨(R u65 Z1704 65),(R Z5540 u93 93),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R u121 (R u117 Z2544 117) 121),Z7033,(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,Z3778⟩,⟨⟨(R u90 Z907 90),Z5019,(R u90 Z907 90),(R u90 Z907 90)⟩,⟨Z1924,(R Z5685 u109 109),Z1924,Z1924⟩,⟨(R u57 Z2937 57),Z7501,(R u57 Z2937 57),(R u57 Z2937 57)⟩,(R (R Z4014 u12 12) u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R Z4091 u109 109),(R u1 Z14 1),(R u1 Z14 1)⟩,⟨Z973,(R Z5071 u84 84),Z973,Z973⟩,⟨Z1977,Z5738,Z1977,Z1977⟩,⟨(R u57 Z3020 57),Z7563,(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),(R Z4628 u109 109),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨Z1222,(R Z5224 u93 93),Z1222,Z1222⟩,⟨Z2216,(R Z6772 u99 99),Z2216,Z2216⟩,⟨Z3375,(R Z7771 u104 104),Z3375,Z3375⟩⟩,⟨⟨(R u65 Z428 65),(R (R (R Z4830 u12 12) u76 76) u109 109),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u62 Z1509 62),(R Z5446 u109 109),(R u62 Z1509 62),(R u62 Z1509 62)⟩,⟨(R u126 Z2394 126),Z6918,(R u126 Z2394 126),(R u126 Z2394 126)⟩,Z3641⟩,⟨⟨(R u80 (R u71 Z739 71) 80),Z4935,(R u80 (R u71 Z739 71) 80),(R u80 (R u71 Z739 71) 80)⟩,⟨Z1751,Z5588,Z1751,Z1751⟩,⟨(R Z2634 u52 52),(R Z7163 u104 104),(R Z2634 u52 52),(R Z2634 u52 52)⟩,Z3860⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z4197 u93 93),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1082,(R (R Z5108 u84 84) u93 93),Z1082,Z1082⟩,⟨Z2045,(R Z5789 u109 109),Z2045,Z2045⟩,⟨Z3071,Z7602,Z3071,Z3071⟩⟩,⟨⟨Z293,(R (R (R Z4751 u12 12) u76 76) u84 84),Z293,Z293⟩,⟨(R u90 Z1322 90),Z5245,(R u90 Z1322 90),(R u90 Z1322 90)⟩,⟨Z2247,Z6831,Z2247,Z2247⟩,⟨Z3427,(R Z7843 u104 104),Z3427,Z3427⟩⟩,⟨⟨Z493,(R (R Z4852 u12 12) u76 76),Z493,Z493⟩,⟨(R (R Z1602 u93 93) u127 127),Z5476,(R (R Z1602 u93 93) u127 127),(R (R Z1602 u93 93) u127 127)⟩,⟨(R Z2449 u109 109),(R Z6972 u28 28),(R Z2449 u109 109),(R Z2449 u109 109)⟩,Z3690⟩,⟨⟨(R u80 (R Z806 u76 76) 80),(R Z4973 u93 93),(R u80 (R Z806 u76 76) 80),(R u80 (R Z806 u76 76) 80)⟩,⟨Z1787,Z5615,Z1787,Z1787⟩,⟨(R u120 (R u116 Z2704 116) 120),(R Z7258 u99 99),(R u120 (R u116 Z2704 116) 120),(R u120 (R u116 Z2704 116) 120)⟩,Z3882⟩⟩,⟨⟨⟨(R u65 Z64 65),(R (R Z4391 u93 93) u109 109),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1129,(R Z5132 u84 84),Z1129,Z1129⟩,⟨(R u121 Z2125 121),Z5841,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u126 Z3202 126),(R Z7688 u28 28),(R u126 Z3202 126),(R u126 Z3202 126)⟩⟩,⟨⟨(R u71 Z325 71),(R (R Z4772 u12 12) u76 76),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R Z1366 u28 28),Z5275,(R Z1366 u28 28),(R Z1366 u28 28)⟩,⟨Z2280,Z6853,Z2280,Z2280⟩,Z3512⟩,⟨⟨Z615,(R (R (R Z4877 u12 12) u76 76) u109 109),Z615,Z615⟩,⟨(R u80 Z1652 80),(R Z5516 u93 93),(R u80 Z1652 80),(R u80 Z1652 80)⟩,⟨(R u80 Z2487 80),Z7006,(R u80 Z2487 80),(R u80 Z2487 80)⟩,Z3739⟩,⟨⟨(R u65 Z851 65),Z5002,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R Z1844 u52 52),Z5661,(R Z1844 u52 52),(R Z1844 u52 52)⟩,⟨(R u63 Z2843 63),Z7334,(R u63 Z2843 63),(R u63 Z2843 63)⟩,(R (R (R Z3995 u12 12) u76 76) u93 93)⟩⟩,⟨⟨⟨Z141,(R Z4483 u109 109),Z141,Z141⟩,⟨(R u71 Z1169 71),(R (R Z5166 u84 84) u109 109),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨Z2175,(R Z6738 u28 28),Z2175,Z2175⟩,⟨Z3321,(R (R Z7736 u28 28) u104 104),Z3321,Z3321⟩⟩,⟨⟨(R u71 Z361 71),(R (R Z4808 u12 12) u76 76),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨Z1391,(R (R Z5423 u93 93) u109 109),Z1391,Z1391⟩,⟨Z2348,Z6888,Z2348,Z2348⟩,Z3579⟩,⟨⟨Z683,(R (R Z4913 u84 84) u109 109),Z683,Z683⟩,⟨Z1718,(R Z5545 u93 93),Z1718,Z1718⟩,⟨(R u121 (R u117 Z2551 117) 121),(R Z7088 u99 99),(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,Z3784⟩,⟨⟨(R Z913 u84 84),Z5027,(R Z913 u84 84),(R Z913 u84 84)⟩,⟨Z1931,Z5708,Z1931,Z1931⟩,⟨(R u57 Z2945 57),(R Z7512 u28 28),(R u57 Z2945 57),(R u57 Z2945 57)⟩,(R (R Z4024 u12 12) u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z4124 u84 84),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R (R Z994 u28 28) u52 52),(R Z5091 u84 84),(R (R Z994 u28 28) u52 52),(R (R Z994 u28 28) u52 52)⟩,⟨(R u7 Z1987 7),Z5754,(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R u63 (R u57 Z3030 57) 63),(R Z7581 u99 99),(R u63 (R u57 Z3030 57) 63),(R u63 (R u57 Z3030 57) 63)⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),(R (R Z4734 u12 12) u76 76),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R Z1229 u84 84),(R Z5228 u93 93),(R Z1229 u84 84),(R Z1229 u84 84)⟩,⟨Z2228,Z6794,Z2228,Z2228⟩,⟨Z3385,(R Z7779 u99 99),Z3385,Z3385⟩⟩,⟨⟨Z440,(R (R Z4836 u12 12) u76 76),Z440,Z440⟩,⟨(R u62 Z1520 62),Z5455,(R u62 Z1520 62),(R u62 Z1520 62)⟩,⟨(R u63 Z2404 63),Z6923,(R u63 Z2404 63),(R u63 Z2404 63)⟩,Z3647⟩,⟨⟨(R u71 Z746 71),Z4956,(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1755,Z5598,Z1755,Z1755⟩,⟨(R u116 Z2643 116),Z7176,(R u116 Z2643 116),(R u116 Z2643 116)⟩,Z3864⟩⟩,⟨⟨⟨Z35,(R Z4315 u93 93),Z35,Z35⟩,⟨Z1100,(R Z5116 u84 84),Z1100,Z1100⟩,⟨(R Z2054 u56 56),Z5796,(R Z2054 u56 56),(R Z2054 u56 56)⟩,⟨(R (R (R Z3097 u28 28) u52 52) u64 64),(R Z7612 u99 99),(R (R (R Z3097 u28 28) u52 52) u64 64),(R (R (R Z3097 u28 28) u52 52) u64 64)⟩⟩,⟨⟨Z298,(R (R (R Z4756 u12 12) u76 76) u84 84),Z298,Z298⟩,⟨(R (R u90 Z1338 90) u122 122),Z5252,(R (R u90 Z1338 90) u122 122),(R (R u90 Z1338 90) u122 122)⟩,⟨Z2254,(R Z6839 u28 28),Z2254,Z2254⟩,Z3443⟩,⟨⟨(R Z518 u12 12),(R (R Z4859 u12 12) u76 76),(R Z518 u12 12),(R Z518 u12 12)⟩,⟨Z1606,(R Z5486 u109 109),Z1606,Z1606⟩,⟨(R (R Z2453 u109 109) u127 127),Z6979,(R (R Z2453 u109 109) u127 127),(R (R Z2453 u109 109) u127 127)⟩,Z3708⟩,⟨⟨(R u80 (R Z810 u76 76) 80),Z4980,(R u80 (R Z810 u76 76) 80),(R u80 (R Z810 u76 76) 80)⟩,⟨Z1818,(R Z5626 u109 109),Z1818,Z1818⟩,⟨(R u117 Z2758 117),(R Z7267 u104 104),(R u117 Z2758 117),(R u117 Z2758 117)⟩,(R (R Z3895 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4425,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u7 Z1139 7),(R Z5141 u84 84),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨Z2151,Z6029,Z2151,Z2151⟩,⟨(R (R u63 (R Z3233 u61 61) 63) u64 64),(R Z7698 u99 99),(R (R u63 (R Z3233 u61 61) 63) u64 64),(R (R u63 (R Z3233 u61 61) 63) u64 64)⟩⟩,⟨⟨(R u71 Z329 71),(R (R (R Z4776 u12 12) u76 76) u109 109),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨Z1372,(R Z5285 u109 109),Z1372,Z1372⟩,⟨(R Z2290 u76 76),Z6860,(R Z2290 u76 76),(R Z2290 u76 76)⟩,Z3522⟩,⟨⟨(R Z646 u93 93),(R (R Z4884 u12 12) u76 76),(R Z646 u93 93),(R Z646 u93 93)⟩,⟨(R u1 Z1666 1),(R Z5525 u93 93),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R Z2501 u104 104),(R Z7016 u99 99),(R Z2501 u104 104),(R Z2501 u104 104)⟩,Z3758⟩,⟨⟨Z864,Z5006,Z864,Z864⟩,⟨(R u116 Z1864 116),Z5666,(R u116 Z1864 116),(R u116 Z1864 116)⟩,⟨(R u120 (R u117 Z2855 117) 120),(R Z7359 u28 28),(R u120 (R u117 Z2855 117) 120),(R u120 (R u117 Z2855 117) 120)⟩,(R (R Z4002 u12 12) u76 76)⟩⟩,⟨⟨⟨Z164,(R Z4521 u109 109),Z164,Z164⟩,⟨(R u71 Z1175 71),(R Z5185 u84 84),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R Z2185 u122 122),Z6742,(R Z2185 u122 122),(R Z2185 u122 122)⟩,⟨Z3328,(R (R Z7743 u28 28) u104 104),Z3328,Z3328⟩⟩,⟨⟨(R u71 Z366 71),(R (R (R Z4815 u12 12) u76 76) u93 93),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R u90 Z1424 90),(R Z5429 u93 93),(R u90 Z1424 90),(R u90 Z1424 90)⟩,⟨(R u62 Z2358 62),Z6892,(R u62 Z2358 62),(R u62 Z2358 62)⟩,Z3596⟩,⟨⟨(R u80 Z693 80),(R Z4919 u84 84),(R u80 Z693 80),(R u80 Z693 80)⟩,⟨Z1729,(R Z5553 u93 93),Z1729,Z1729⟩,⟨(R Z2581 u52 52),(R Z7102 u104 104),(R Z2581 u52 52),(R Z2581 u52 52)⟩,Z3818⟩,⟨⟨Z932,(R Z5034 u109 109),Z932,Z932⟩,⟨Z1943,Z5712,Z1943,Z1943⟩,⟨(R u121 Z2955 121),(R Z7522 u28 28),(R u121 Z2955 121),(R u121 Z2955 121)⟩,(R (R Z4030 u12 12) u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z4142 u84 84),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R Z1047 u53 53),(R Z5096 u84 84),(R Z1047 u53 53),(R Z1047 u53 53)⟩,⟨(R u7 Z1996 7),(R Z5763 u109 109),(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u57 Z3034 57),(R (R Z7590 u28 28) u99 99),(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨Z269,(R (R Z4740 u12 12) u76 76),Z269,Z269⟩,⟨(R u57 Z1253 57),Z5235,(R u57 Z1253 57),(R u57 Z1253 57)⟩,⟨Z2238,(R Z6808 u28 28),Z2238,Z2238⟩,⟨Z3412,(R (R Z7798 u99 99) u104 104),Z3412,Z3412⟩⟩,⟨⟨(R u90 Z472 90),(R (R (R Z4841 u12 12) u76 76) u109 109),(R u90 Z472 90),(R u90 Z472 90)⟩,⟨(R u63 Z1560 63),Z5462,(R u63 Z1560 63),(R u63 Z1560 63)⟩,⟨(R u63 Z2411 63),Z6950,(R u63 Z2411 63),(R u63 Z2411 63)⟩,Z3658⟩,⟨⟨(R u80 Z787 80),Z4961,(R u80 Z787 80),(R u80 Z787 80)⟩,⟨Z1759,Z5602,Z1759,Z1759⟩,⟨Z2652,(R Z7208 u99 99),Z2652,Z2652⟩,Z3874⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z4339 u109 109),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1105,(R Z5120 u84 84),Z1105,Z1105⟩,⟨(R u57 Z2089 57),Z5805,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨Z3116,(R Z7623 u104 104),Z3116,Z3116⟩⟩,⟨⟨(R u7 Z315 7),(R (R (R (R Z4760 u12 12) u76 76) u84 84) u109 109),(R u7 Z315 7),(R u7 Z315 7)⟩,⟨Z1352,Z5259,Z1352,Z1352⟩,⟨(R Z2267 u12 12),(R (R Z6843 u28 28) u104 104),(R Z2267 u12 12),(R Z2267 u12 12)⟩,Z3458⟩,⟨⟨Z538,(R (R Z4863 u12 12) u76 76),Z538,Z538⟩,⟨(R (R (R Z1632 u16 16) u28 28) u64 64),Z5494,(R (R (R Z1632 u16 16) u28 28) u64 64),(R (R (R Z1632 u16 16) u28 28) u64 64)⟩,⟨(R Z2475 u64 64),(R Z6992 u28 28),(R Z2475 u64 64),(R Z2475 u64 64)⟩,Z3722⟩,⟨⟨(R u1 Z823 1),Z4985,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1823,Z5633,Z1823,Z1823⟩,⟨(R (R (R u117 Z2767 117) u118 118) u125 125),(R Z7283 u104 104),(R (R (R u117 Z2767 117) u118 118) u125 125),(R (R (R u117 Z2767 117) u118 118) u125 125)⟩,Z3939⟩⟩,⟨⟨⟨Z88,Z4435,Z88,Z88⟩,⟨(R u7 Z1146 7),(R (R Z5149 u84 84) u109 109),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z2161,Z6723,Z2161,Z2161⟩,⟨(R u126 Z3302 126),(R (R Z7713 u99 99) u104 104),(R u126 Z3302 126),(R u126 Z3302 126)⟩⟩,⟨⟨(R u71 Z333 71),(R (R (R Z4799 u12 12) u76 76) u93 93),(R u71 Z333 71),(R u71 Z333 71)⟩,⟨Z1376,Z5293,Z1376,Z1376⟩,⟨(R Z2294 u76 76),(R Z6866 u99 99),(R Z2294 u76 76),(R Z2294 u76 76)⟩,Z3545⟩,⟨⟨Z652,(R (R Z4896 u12 12) u76 76),Z652,Z652⟩,⟨(R u65 Z1692 65),(R (R Z5534 u93 93) u109 109),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u121 Z2535 121),(R Z7021 u99 99),(R u121 Z2535 121),(R u121 Z2535 121)⟩,Z3763⟩,⟨⟨Z887,(R Z5013 u109 109),Z887,Z887⟩,⟨(R Z1897 u53 53),Z5673,(R Z1897 u53 53),(R Z1897 u53 53)⟩,⟨(R u120 (R u116 Z2922 116) 120),Z7489,(R u120 (R u116 Z2922 116) 120),(R u120 (R u116 Z2922 116) 120)⟩,(R (R Z4008 u12 12) u76 76)⟩⟩,⟨⟨⟨(R Z190 u84 84),Z4564,(R Z190 u84 84),(R Z190 u84 84)⟩,⟨Z1199,Z5211,Z1199,Z1199⟩,⟨Z2189,Z6747,Z2189,Z2189⟩,⟨Z3351,(R (R Z7751 u28 28) u99 99),Z3351,Z3351⟩⟩,⟨⟨(R u1 Z392 1),(R (R (R Z4819 u12 12) u76 76) u93 93),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1450,Z5434,Z1450,Z1450⟩,⟨(R u62 Z2365 62),(R Z6896 u104 104),(R u62 Z2365 62),(R u62 Z2365 62)⟩,Z3615⟩,⟨⟨(R u7 Z716 7),Z4925,(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1739,(R (R Z5561 u93 93) u109 109),Z1739,Z1739⟩,⟨(R Z2586 u52 52),(R (R Z7132 u28 28) u104 104),(R Z2586 u52 52),(R Z2586 u52 52)⟩,Z3825⟩,⟨⟨Z943,Z5042,Z943,Z943⟩,⟨Z1957,Z5719,Z1957,Z1957⟩,⟨(R u121 Z2962 121),Z7535,(R u121 Z2962 121),(R u121 Z2962 121)⟩,(R (R Z4043 u12 12) u76 76)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p29775 ok29775)
