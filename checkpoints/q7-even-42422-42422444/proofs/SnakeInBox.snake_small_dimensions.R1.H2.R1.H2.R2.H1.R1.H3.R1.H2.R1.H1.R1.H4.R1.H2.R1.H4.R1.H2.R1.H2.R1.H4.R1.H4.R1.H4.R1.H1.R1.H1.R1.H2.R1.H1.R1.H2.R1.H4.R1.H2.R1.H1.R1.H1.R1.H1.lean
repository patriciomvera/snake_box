import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1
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
private def s36014 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 3473785) (lf 909828290805055524) (lf 155653)) (node (lf 26940786647049) (lf 900819985864507432) (lf 26940786647049) (lf 26940786647049)) (node (lf 100344827939109294114897932) (lf 8486529204579442917448) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 7315742821) (lf 118756383326216) (lf 7315742821) (lf 7315742821))) (node (node (lf 109960827576454) (lf 963870384875814966) (lf 936853188446388286) (lf 109960827576454)) (node (lf 11215908654132681310224) (lf 112161729380396) (lf 11215908654132681310224) (lf 11215908654132681310224)) (node (lf 14430134467) (lf 138001997799494) (lf 14430134467) (lf 14430134467)) (node (lf 7986798679) (lf 91268860657676) (lf 7986798679) (lf 7986798679))) (node (node (lf 1812111379) (lf 123154362794068) (lf 1812111379) (lf 1812111379)) (node (lf 106115691372703) (lf 900819987072614454) (lf 106115691372703) (lf 106115691372703)) (node (lf 136354476007638) (lf 1130525562596212762) (lf 136354476007638) (lf 136354476007638)) (node (lf 3244303) (lf 6494019607249497178132) (lf 3244303) (lf 3244303))) (node (node (lf 120956816408716) (lf 125354795368476) (lf 120956816408716) (lf 120956816408716)) (node (lf 127008023044291) (lf 15301640282) (lf 127008023044291) (lf 127008023044291)) (node (lf 1153045214430691536) (lf 138003206307928) (lf 1153045214430691536) (lf 1153045214430691536)) (node (lf 3293511) (lf 7969849208440028119066) (lf 3293511) (lf 3293511)))) (node (node (node (lf 1335435) (lf 3473791) (lf 7305703377987562766374) (lf 1335435)) (node (lf 26941055131661) (lf 918839882200645672) (lf 26941055131661) (lf 26941055131661)) (node (lf 8707800064226900869260) (lf 1035940071327088716) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 7449927759) (lf 7969741112153366380552) (lf 7449927759) (lf 7449927759))) (node (node (lf 95118293082253) (lf 15033524320) (lf 1071971072872398928) (lf 95118293082253)) (node (lf 12282388627) (lf 9150449846254446313516) (lf 12282388627) (lf 12282388627)) (node (lf 122610110882003) (lf 1130512367248523272) (lf 122610110882003) (lf 122610110882003)) (node (lf 141303956054201) (lf 828755799320117260) (lf 141303956054201) (lf 141303956054201))) (node (node (lf 5704491029) (lf 9329000538) (lf 5704491029) (lf 5704491029)) (node (lf 140750441922744) (lf 1116992771199762486) (lf 140750441922744) (lf 140750441922744)) (node (lf 6241869909) (lf 16846274670) (lf 6241869909) (lf 6241869909)) (node (lf 3293467) (lf 7674755343157132083220) (lf 3293467) (lf 3293467))) (node (node (lf 999903581552459926) (lf 900805693421453340) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 48933166948361) (lf 8265042170506912530496) (lf 48933166948361) (lf 48933166948361)) (node (lf 13134604253569890156580) (lf 1130522267014070342) (lf 13134604253569890156580) (lf 13134604253569890156580)) (node (lf 3391829) (lf 114360350015526) (lf 3391829) (lf 3391829)))) (node (node (node (lf 4630814725) (lf 85770967531548) (lf 8191327237512327004198) (lf 4630814725)) (node (lf 1062944631225090188) (lf 1008918473160097832) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 14027448519) (lf 1117010363385823316) (lf 14027448519) (lf 14027448519)) (node (lf 17248690353) (lf 999900281473581064) (lf 17248690353) (lf 17248690353))) (node (node (lf 81605370723245044590002182) (lf 900825483422728203) (lf 7969930296323065118788) (lf 81605370723245044590002182)) (node (lf 11437512784544503480342) (lf 1008900880974118956) (lf 11437512784544503480342) (lf 11437512784544503480342)) (node (lf 8191327264458147414166) (lf 1130507969470382092) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 7449862207) (lf 7674701295563557027852) (lf 7449862207) (lf 7449862207))) (node (node (lf 963857191810515078) (lf 918820090991149084) (lf 963857191810515078) (lf 963857191810515078)) (node (lf 8338874188302428700867) (lf 125357211287616) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 6510338135) (lf 1130512369261789222) (lf 6510338135) (lf 6510338135)) (node (lf 3457321) (lf 828752501456273430) (lf 3457321) (lf 3457321))) (node (node (lf 12013887651) (lf 1026906483659014172) (lf 12013887651) (lf 12013887651)) (node (lf 14564335817) (lf 105560230543424) (lf 14564335817) (lf 14564335817)) (node (lf 13208400242012121219110) (lf 6493884492663606050824) (lf 13208400242012121219110) (lf 13208400242012121219110)) (node (lf 3408225) (lf 118760007204926) (lf 3408225) (lf 3408225)))) (node (node (node (lf 581639) (lf 125353386082344) (lf 972878686393663536) (lf 581639)) (node (lf 16040468655) (lf 7114276904) (lf 16040468655) (lf 16040468655)) (node (lf 12396644407632502259728) (lf 1117010363385856086) (lf 12396644407632502259728) (lf 12396644407632502259728)) (node (lf 2056371) (lf 7674755336560062316552) (lf 2056371) (lf 2056371))) (node (node (lf 1187857) (lf 1035937874518523976) (lf 1187857) (lf 1187857)) (node (lf 9076626847213796245654) (lf 109963377180726) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 53332287332425) (lf 138001058545686) (lf 53332287332425) (lf 53332287332425)) (node (lf 3293443) (lf 104463537258516) (lf 3293443) (lf 3293443))) (node (node (lf 10404368998033204142090) (lf 774704904928591900) (lf 10404368998033204142090) (lf 10404368998033204142090)) (node (lf 8412634141899923931268) (lf 125358016593996) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 1585320401457348696) (lf 138001058758704) (lf 1585320401457348696) (lf 1585320401457348696)) (node (lf 3359031) (lf 8191264178321450680342) (lf 3359031) (lf 3359031))) (node (node (lf 1368103) (lf 9150620974244193681436) (lf 1368103) (lf 1368103)) (node (lf 927853687049044106) (lf 1008916274136907848) (lf 927853687049044106) (lf 927853687049044106)) (node (lf 2040039) (lf 7010438362724686807048) (lf 2040039) (lf 2040039)) (node (lf 3391851) (lf 118761215164496) (lf 3391851) (lf 3391851))))) (node (node (node (node (lf 548883) (lf 3219847) (lf 7453340379872779288612) (lf 548883)) (node (lf 1400875) (lf 1116992771199516712) (lf 1400875) (lf 1400875)) (node (lf 114912724082829) (lf 1117002666804592712) (lf 114912724082829) (lf 114912724082829)) (node (lf 7315693613) (lf 828752500516749320) (lf 7315693613) (lf 7315693613))) (node (node (lf 352267) (lf 100064618692662) (lf 936856486981271620) (lf 352267)) (node (lf 12953460911) (lf 123156845821996) (lf 12953460911) (lf 12953460911)) (node (lf 102762974726248130400632900) (lf 1130480481410842632) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 16577781975) (lf 108861046964236) (lf 16577781975) (lf 16577781975))) (node (node (lf 5570256915) (lf 126450682986507) (lf 5570256915) (lf 5570256915)) (node (lf 105565935485086) (lf 9150485880549023481910) (lf 105565935485086) (lf 105565935485086)) (node (lf 52233044189259) (lf 16845717546) (lf 52233044189259) (lf 52233044189259)) (node (lf 3195157) (lf 7453277320681902964756) (lf 3195157) (lf 3195157))) (node (node (lf 2080595991) (lf 7379562406379015110684) (lf 2080595991) (lf 2080595991)) (node (lf 8486466154191170060422) (lf 125359358771296) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 7181492323) (lf 1130514569895690302) (lf 7181492323) (lf 7181492323)) (node (lf 3195211) (lf 96768029491236) (lf 3195211) (lf 3195211)))) (node (node (node (lf 1597603) (lf 9060384779) (lf 909828290939273254) (lf 1597603)) (node (lf 90673421238059478307651596) (lf 1026926274868150312) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 1695823) (lf 8486511192379956658252) (lf 1695823) (lf 1695823)) (node (lf 131407076245678) (lf 828759097586614280) (lf 131407076245678) (lf 131407076245678))) (node (node (lf 112710479093893) (lf 15301959780) (lf 7305793463174249873470) (lf 112710479093893)) (node (lf 12416491669) (lf 8486403088396713525292) (lf 12416491669) (lf 12416491669)) (node (lf 135804653084887) (lf 1130522262853320712) (lf 135804653084887) (lf 135804653084887)) (node (lf 892989) (lf 7969759128750899150860) (lf 892989) (lf 892989))) (node (node (lf 10537312389) (lf 123152416636939) (lf 10537312389) (lf 10537312389)) (node (lf 4765294659) (lf 100062672404534) (lf 4765294659) (lf 4765294659)) (node (lf 6510321741) (lf 138001058660388) (lf 6510321741) (lf 6510321741)) (node (lf 3178789) (lf 91269531746326) (lf 3178789) (lf 3178789))) (node (node (lf 2886000675) (lf 900805694495195164) (lf 2886000675) (lf 2886000675)) (node (lf 114912455614661) (lf 918839883140268096) (lf 114912455614661) (lf 114912455614661)) (node (lf 15369789637) (lf 1130522267282505802) (lf 15369789637) (lf 15369789637)) (node (lf 3539285) (lf 111062083518506) (lf 3539285) (lf 3539285)))) (node (node (node (lf 13221568645) (lf 94560953106443) (lf 7969786166841337839658) (lf 13221568645)) (node (lf 3288719399) (lf 1117004865827602472) (lf 3288719399) (lf 3288719399)) (node (lf 14966972619) (lf 7114276948) (lf 14966972619) (lf 14966972619)) (node (lf 974947) (lf 7674701293364533772296) (lf 974947) (lf 974947))) (node (node (lf 1433745) (lf 1008911876090232843) (lf 8191291226307494019142) (lf 1433745)) (node (lf 105015777091735) (lf 963864884297777196) (lf 105015777091735) (lf 105015777091735)) (node (lf 9076798001593970114710) (lf 1130525561656688652) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 2105593) (lf 8191327223218675843084) (lf 2105593) (lf 2105593))) (node (node (lf 1543675913) (lf 1026906483658653724) (lf 1543675913) (lf 1543675913)) (node (lf 55530505183301) (lf 112163608428616) (lf 55530505183301) (lf 55530505183301)) (node (lf 123710025162959) (lf 1130525563401519142) (lf 123710025162959) (lf 123710025162959)) (node (lf 3244331) (lf 7453277321781414592534) (lf 3244331) (lf 3244331))) (node (node (lf 55528357437477) (lf 963856088204754972) (lf 55528357437477) (lf 55528357437477)) (node (lf 7969930299079227113608) (lf 9150593972437638709312) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 15504007335) (lf 7453115184498247565320) (lf 15504007335) (lf 15504007335)) (node (lf 3375461) (lf 118760409858116) (lf 3375461) (lf 3375461)))) (node (node (node (lf 1630343) (lf 900814492534374444) (lf 7969849220534656024624) (lf 1630343)) (node (lf 12819226791) (lf 1117018059967332392) (lf 12819226791) (lf 12819226791)) (node (lf 14027432137) (lf 1117015860944044122) (lf 14027432137) (lf 14027432137)) (node (lf 1126035161941164210) (lf 8781587002582412951560) (lf 1126035161941164210) (lf 1126035161941164210))) (node (node (lf 3288473609) (lf 1117002667811340360) (lf 3288473609) (lf 3288473609)) (node (lf 16711622839) (lf 12214550582) (lf 16711622839) (lf 16711622839)) (node (lf 5973385289) (lf 1130517865746268182) (lf 5973385289) (lf 5973385289)) (node (lf 3514795) (lf 114359142055956) (lf 3514795) (lf 3514795))) (node (node (lf 85772310036618) (lf 7527091322972686172188) (lf 85772310036618) (lf 85772310036618)) (node (lf 1630279) (lf 14362001492) (lf 1630279) (lf 1630279)) (node (lf 123710025212121) (lf 1130512369932877872) (lf 123710025212121) (lf 123710025212121)) (node (lf 3350935) (lf 91269800181786) (lf 3350935) (lf 3350935))) (node (node (lf 88859811084653856798556166) (lf 864785690750451752) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 113263322349706) (lf 1117002666804412488) (lf 113263322349706) (lf 113263322349706)) (node (lf 1876169) (lf 7969669054559328321544) (lf 1876169) (lf 1876169)) (node (lf 3211631) (lf 828753601907441700) (lf 3211631) (lf 3211631))))) (node (node (node (node (lf 1138821) (lf 3441021) (lf 7969885242734605287460) (lf 1138821)) (node (lf 10994736874783047434250) (lf 688168) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 121510062301381) (lf 1035940071327039564) (lf 121510062301381) (lf 121510062301381)) (node (lf 1941677) (lf 7969732104954111623176) (lf 1941677) (lf 1941677))) (node (node (lf 1400971) (lf 13422911560) (lf 936857586492899398) (lf 1400971)) (node (lf 12953460881) (lf 136350985551916) (lf 12953460881) (lf 12953460881)) (node (lf 102762974726248130400518164) (lf 16845438984) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 2039929) (lf 7010501415318493364236) (lf 2039929) (lf 2039929))) (node (node (lf 14161191059) (lf 117656804606038) (lf 14161191059) (lf 14161191059)) (node (lf 1441187619047702576) (lf 8412634131997808754742) (lf 1441187619047702576) (lf 1441187619047702576)) (node (lf 52232909840411) (lf 16845881406) (lf 52232909840411) (lf 52232909840411)) (node (lf 3293463) (lf 7969849205141493235732) (lf 3293463) (lf 3293463))) (node (node (lf 6375596055) (lf 8265006121918684200988) (lf 6375596055) (lf 6375596055)) (node (lf 44535120453701) (lf 126459138850916) (lf 44535120453701) (lf 44535120453701)) (node (lf 15369789603) (lf 1130534361105285182) (lf 15369789603) (lf 15369789603)) (node (lf 3375437) (lf 111061680865316) (lf 3375437) (lf 3375437)))) (node (node (node (lf 1409359877) (lf 819740903148535836) (lf 7969849215037097885734) (lf 1409359877)) (node (lf 95119232770189) (lf 918844280247222312) (lf 95119232770189) (lf 95119232770189)) (node (lf 7449747535) (lf 1026932872340865100) (lf 7449747535) (lf 7449747535)) (node (lf 1958065) (lf 7674638242969750470664) (lf 1958065) (lf 1958065))) (node (node (lf 7526974222789667537028) (lf 1106026) (lf 7969885257028256448574) (lf 7526974222789667537028)) (node (lf 11946721428) (lf 7896125292435443646508) (lf 11946721428) (lf 11946721428)) (node (lf 135804250415255) (lf 1130488178260787212) (lf 135804250415255) (lf 135804250415255)) (node (lf 2056429) (lf 7453277316283856453644) (lf 2056429) (lf 2056429))) (node (node (lf 5838659603) (lf 125351439925259) (lf 5838659603) (lf 5838659603)) (node (lf 13624713411) (lf 1026920777712959542) (lf 13624713411) (lf 13624713411)) (node (lf 6241755165) (lf 1130517866685792292) (lf 6241755165) (lf 6241755165)) (node (lf 3162407) (lf 107762206408726) (lf 3162407) (lf 3162407))) (node (node (lf 6644129827) (lf 918820091930968092) (lf 6644129827) (lf 6644129827)) (node (lf 14027399367) (lf 9150503900445091135552) (lf 14027399367) (lf 14027399367)) (node (lf 15906676901) (lf 1130525566220091472) (lf 15906676901) (lf 15906676901)) (node (lf 3359067) (lf 13154844740) (lf 3359067) (lf 3359067)))) (node (node (node (lf 11074183301) (lf 105557411561483) (lf 8781505956480817807402) (lf 11074183301)) (node (lf 4228243499) (lf 7114227752) (lf 4228243499) (lf 4228243499)) (node (lf 16040845519) (lf 123152416637012) (lf 16040845519) (lf 16040845519)) (node (lf 811059) (lf 7674728314962298044424) (lf 811059) (lf 811059))) (node (node (lf 1695883) (lf 918844284206678088) (lf 8191291228506517274698) (lf 1695883)) (node (lf 135802102669463) (lf 1035922479141044268) (lf 135802102669463) (lf 135802102669463)) (node (lf 66526426882133) (lf 1130517865612050452) (lf 66526426882133) (lf 66526426882133)) (node (lf 2105537) (lf 7231799298206673846292) (lf 2105537) (lf 2105537))) (node (node (lf 153937533648916) (lf 94568469331996) (lf 153937533648916) (lf 153937533648916)) (node (lf 97926090784102505085681668) (lf 123158724870216) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 123160269340830) (lf 1130507971483648042) (lf 123160269340830) (lf 123160269340830)) (node (lf 3391789) (lf 7969849206241004863510) (lf 3391789) (lf 3391789))) (node (node (lf 11611185315) (lf 1035913683048022044) (lf 11611185315) (lf 11611185315)) (node (lf 58829979623499) (lf 918844281186779208) (lf 58829979623499) (lf 58829979623499)) (node (lf 16577781959) (lf 828743704423596040) (lf 16577781959) (lf 16577781959)) (node (lf 3506533) (lf 114362497499206) (lf 3506533) (lf 3506533)))) (node (node (node (lf 2751602697) (lf 918828891312324652) (lf 7674737344151785357360) (lf 2751602697)) (node (lf 1450033) (lf 7084369473998944649260) (lf 1450033) (lf 1450033)) (node (lf 123709085524113) (lf 9150621011627589025888) (lf 123709085524113) (lf 123709085524113)) (node (lf 2023543) (lf 7453151215494289850380) (lf 2023543) (lf 2023543))) (node (node (lf 11879456909) (lf 112159514902604) (lf 11879456909) (lf 11879456909)) (node (lf 4362575901) (lf 12214681654) (lf 4362575901) (lf 4362575901)) (node (lf 8120967257) (lf 1130494776270176282) (lf 8120967257) (lf 8120967257)) (node (lf 3227913) (lf 6272631656766815633428) (lf 3227913) (lf 3227913))) (node (node (lf 10478164998020038606868) (lf 8412535038512355262492) (lf 10478164998020038606868) (lf 10478164998020038606868)) (node (lf 56630687883331) (lf 15435874388) (lf 56630687883331) (lf 56630687883331)) (node (lf 141302345490641) (lf 972874284387729456) (lf 141302345490641) (lf 141302345490641)) (node (lf 3522881) (lf 108861986488346) (lf 3522881) (lf 3522881))) (node (node (lf 127005875298467) (lf 963864884028997672) (lf 127005875298467) (lf 127005875298467)) (node (lf 59928820162635) (lf 9150548940839411433544) (lf 59928820162635) (lf 59928820162635)) (node (lf 59930564976683) (lf 91268592222216) (lf 59930564976683) (lf 59930564976683)) (node (lf 3482023) (lf 7010528450110397169700) (lf 3482023) (lf 3482023))))) (node (node (node (node (lf 1204359) (lf 3359103) (lf 8781623046772594769956) (lf 1204359)) (node (lf 95668988559498) (lf 15435874344) (lf 95668988559498) (lf 95668988559498)) (node (lf 121509793800333) (lf 963882477557563468) (lf 121509793800333) (lf 121509793800333)) (node (lf 1957999) (lf 7231871349203642138632) (lf 1957999) (lf 1957999))) (node (node (lf 42334217805837) (lf 1106010) (lf 972888582535184458) (lf 42334217805837)) (node (lf 1499315) (lf 7896071249239915102252) (lf 1499315) (lf 1499315)) (node (lf 47834326425623) (lf 1130500272620437512) (lf 47834326425623) (lf 47834326425623)) (node (lf 206716307144792) (lf 828753600296828940) (lf 206716307144792) (lf 206716307144792))) (node (node (lf 12013756563) (lf 123151745499147) (lf 12013756563) (lf 12013756563)) (node (lf 106115691389105) (lf 100061598613558) (lf 106115691389105) (lf 106115691389105)) (node (lf 12765570287955624935450) (lf 16846028880) (lf 12765570287955624935450) (lf 12765570287955624935450)) (node (lf 3522841) (lf 7969876226739257507860) (lf 3522841) (lf 3522841))) (node (node (lf 14966579355) (lf 9150449837458353291292) (lf 14966579355) (lf 14966579355)) (node (lf 44535120453641) (lf 136354877866086) (lf 44535120453641) (lf 44535120453641)) (node (lf 1876069) (lf 1130525565414785092) (lf 1876069) (lf 1876069)) (node (lf 3178833) (lf 12349390886) (lf 3178833) (lf 3178833)))) (node (node (node (lf 2483134469) (lf 900805696441352220) (lf 7674737338654227218470) (lf 2483134469)) (node (lf 130304007577741) (lf 1026930672914726952) (lf 130304007577741) (lf 130304007577741)) (node (lf 6375989319) (lf 1117004865827848268) (lf 6375989319) (lf 6375989319)) (node (lf 15906513073) (lf 891813890416492552) (lf 15906513073) (lf 15906513073))) (node (node (lf 385041) (lf 16644104312) (lf 7969885260326791331908) (lf 385041)) (node (lf 34638307581975) (lf 8486421102795223040044) (lf 34638307581975) (lf 34638307581975)) (node (lf 135804653068487) (lf 1130494775330652172) (lf 135804653068487) (lf 135804653068487)) (node (lf 1941725) (lf 936849886958714892) (lf 1941725) (lf 1941725))) (node (node (lf 100615985488019) (lf 819740897712603164) (lf 100615985488019) (lf 100615985488019)) (node (lf 14161600707) (lf 12885590080) (lf 14161600707) (lf 14161600707)) (node (lf 123160135041180) (lf 1130500274633703462) (lf 123160135041180) (lf 123160135041180)) (node (lf 3309863) (lf 118757322850326) (lf 3309863) (lf 3309863))) (node (node (lf 15235063971) (lf 9150503880653881835548) (lf 15235063971) (lf 15235063971)) (node (lf 14027399365) (lf 105560230494272) (lf 14027399365) (lf 14027399365)) (node (lf 65428391780423) (lf 1130534363252768862) (lf 65428391780423) (lf 65428391780423)) (node (lf 3490139) (lf 14497022040) (lf 3490139) (lf 3490139)))) (node (node (node (lf 1105927) (lf 9060384808) (lf 855785096081817648) (lf 1105927)) (node (lf 7449600047) (lf 1117010363385823272) (lf 7449600047) (lf 7449600047)) (node (lf 12396644407632502292552) (lf 126450951569492) (lf 12396644407632502292552) (lf 12396644407632502292552)) (node (lf 2023635) (lf 7674737322161552801800) (lf 2023635) (lf 2023635))) (node (node (lf 1433759) (lf 963880280480464968) (lf 8781623070961850581072) (lf 1433759)) (node (lf 135802505322647) (lf 9150593961442522431532) (lf 135802505322647) (lf 135802505322647)) (node (lf 6510288983) (lf 1130493676490096662) (lf 6510288983) (lf 6510288983)) (node (lf 3195139) (lf 90169885884436) (lf 3195139) (lf 3195139))) (node (node (lf 50029859676187) (lf 774704903452196892) (lf 50029859676187) (lf 50029859676187)) (node (lf 125907840344261) (lf 136352864600136) (lf 125907840344261) (lf 125907840344261)) (node (lf 1843297) (lf 1130517867088445482) (lf 1843297) (lf 1843297)) (node (lf 3244337) (lf 7674728322658879438870) (lf 3244337) (lf 3244337))) (node (node (lf 15369347237) (lf 8486511165991677591580) (lf 15369347237) (lf 15369347237)) (node (lf 99740291179273090748661770) (lf 918844282260521032) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 135805189808295) (lf 7674512142180183867400) (lf 135805189808295) (lf 135805189808295)) (node (lf 3424615) (lf 114362765934666) (lf 3424615) (lf 3424615)))) (node (node (node (lf 79174032212100) (lf 12214951990) (lf 8191327243009885143088) (lf 79174032212100)) (node (lf 35737416572945) (lf 819749697295401004) (lf 35737416572945) (lf 35737416572945)) (node (lf 1728595) (lf 137998776573974) (lf 1728595) (lf 1728595)) (node (lf 8121147447) (lf 7231799293808627335180) (lf 8121147447) (lf 8121147447))) (node (node (lf 14027202705) (lf 112159515033676) (lf 14027202705) (lf 14027202705)) (node (lf 4362592303) (lf 864791189650931766) (lf 4362592303) (lf 4362592303)) (node (lf 136903762043081) (lf 1130511268944838682) (lf 136903762043081) (lf 136903762043081)) (node (lf 3244301) (lf 7231871355800711905300) (lf 3244301) (lf 3244301))) (node (node (lf 121506572230805) (lf 112160655638556) (lf 121506572230805) (lf 121506572230805)) (node (lf 98531217821735768159698950) (lf 123159664394326) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 1013431976714764496) (lf 138001461477438) (lf 1013431976714764496) (lf 1013431976714764496)) (node (lf 3162439) (lf 828755800259641370) (lf 3162439) (lf 3162439))) (node (node (lf 1035927981531652230) (lf 94565113888808) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 44535388872717) (lf 1117002666804461640) (lf 44535388872717) (lf 44535388872717)) (node (lf 13355938164705535475754) (lf 107761266884616) (lf 13355938164705535475754) (lf 13355938164705535475754)) (node (lf 3375481) (lf 7305703376888051138596) (lf 3375481) (lf 3375481)))))) (node (node (node (node (node (lf 286725) (lf 3506553) (lf 936849888569327652) (lf 286725)) (node (lf 1333091880732508196) (lf 100061195714600) (lf 1333091880732508196) (lf 1333091880732508196)) (node (lf 114912724082885) (lf 1026930673317609544) (lf 114912724082885) (lf 114912724082885)) (node (lf 7315742797) (lf 122054918258696) (lf 7315742797) (lf 7315742797))) (node (node (lf 109960827576452) (lf 100064618561590) (lf 972881985465417790) (lf 109960827576452)) (node (lf 11215908654132547092496) (lf 11543412780) (lf 11215908654132547092496) (lf 11215908654132547092496)) (node (lf 14430134419) (lf 138002266234954) (lf 14430134419) (lf 14430134419)) (node (lf 7986798647) (lf 12349177868) (lf 7986798647) (lf 7986798647))) (node (node (lf 1812127763) (lf 125353386082388) (lf 1812127763) (lf 1812127763)) (node (lf 864796144030826654) (lf 8265042165009354391606) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 136354006221000) (lf 1130534358689366042) (lf 136354006221000) (lf 136354006221000)) (node (lf 3260687) (lf 7231889370199221420052) (lf 3260687) (lf 3260687))) (node (node (lf 990878240020267148) (lf 126454307012636) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 127008023109831) (lf 15435874394) (lf 127008023109831) (lf 127008023109831)) (node (lf 1859683) (lf 138003608961118) (lf 1859683) (lf 1859683)) (node (lf 3342663) (lf 8191210137324945391642) (lf 3342663) (lf 3342663)))) (node (node (node (lf 1597579) (lf 3539327) (lf 7969786164642314584102) (lf 1597579)) (node (lf 59926672416811) (lf 105558753935400) (lf 59926672416811) (lf 59926672416811)) (node (lf 8707854109071898132620) (lf 112157300310092) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 13503516619794991923246) (lf 8781397851398063046664) (lf 13503516619794991923246) (lf 13503516619794991923246))) (node (node (lf 112710479126669) (lf 15301640199) (lf 999917876880851032) (lf 112710479126669)) (node (lf 12416606373) (lf 7527172396562072010796) (lf 12416606373) (lf 12416606373)) (node (lf 119311441748167) (lf 909801899371872264) (lf 119311441748167) (lf 119311441748167)) (node (lf 16711884985) (lf 7010528436916257636364) (lf 16711884985) (lf 16711884985))) (node (node (lf 5704425477) (lf 136347495645195) (lf 5704425477) (lf 5704425477)) (node (lf 140750441922736) (lf 9150548930943806783542) (lf 140750441922736) (lf 140750441922736)) (node (lf 6241869901) (lf 1130494776941264932) (lf 6241869901) (lf 6241869901)) (node (lf 3375389) (lf 7969930269934786052116) (lf 3375389) (lf 3375389))) (node (node (lf 1335331) (lf 8265042150715703230492) (lf 1335331) (lf 1335331)) (node (lf 48933703852041) (lf 900825485704495168) (lf 48933703852041) (lf 48933703852041)) (node (lf 107598678076771388835266596) (lf 1130525565549002822) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (node (lf 3424597) (lf 118758396592166) (lf 3424597) (lf 3424597)))) (node (node (node (lf 9463472261) (lf 85769020735499) (lf 8781623047872106397734) (lf 9463472261)) (node (lf 1062946280693858444) (lf 1026932871938015272) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 14966989007) (lf 123151745499220) (lf 14966989007) (lf 14966989007)) (node (lf 1153052362329948336) (lf 1071957875511640072) (lf 1153052362329948336) (lf 1153052362329948336))) (node (node (lf 1187979) (lf 900825487919087680) (lf 8191327254005001420868) (lf 1187979)) (node (lf 101717107957927) (lf 1035922479140995116) (lf 101717107957927) (lf 101717107957927)) (node (lf 9076798002144061571222) (lf 1130512367516958732) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 210014640652382) (lf 7969849200743446724620) (lf 210014640652382) (lf 210014640652382))) (node (node (lf 963870385950048390) (lf 85767544438812) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 1613893) (lf 126456722931776) (lf 1613893) (lf 1613893)) (node (lf 6376087639) (lf 1130514568285077542) (lf 6376087639) (lf 6376087639)) (node (lf 3522857) (lf 6494001593950499291158) (lf 3522857) (lf 3522857))) (node (node (lf 15235113123) (lf 1035913683047972892) (lf 15235113123) (lf 15235113123)) (node (lf 119311039013001) (lf 1116998268757950528) (lf 119311039013001) (lf 119311039013001)) (node (lf 13208400238163494748198) (lf 828739306377019400) (lf 13208400238163494748198) (lf 13208400238163494748198)) (node (lf 3440993) (lf 108864805060676) (lf 3440993) (lf 3440993)))) (node (node (node (lf 1122439) (lf 126452897726504) (lf 999900284157935664) (lf 1122439)) (node (lf 11745452199) (lf 136347495645224) (lf 11745452199) (lf 11745452199)) (node (lf 14027448521) (lf 9150593984532266614870) (lf 14027448521) (lf 14027448521)) (node (lf 1859795) (lf 7969903241739952013320) (lf 1859795) (lf 1859795))) (node (node (lf 1140957193) (lf 1035937872303685643) (lf 1140957193) (lf 1140957193)) (node (lf 9076653869361651826838) (lf 112162400469046) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 66526963769429) (lf 1130507970141470742) (lf 66526963769429) (lf 66526963769429)) (node (lf 3318163) (lf 107762072190996) (lf 3318163) (lf 3318163))) (node (node (lf 10404368998033136959498) (lf 9150359765465805717532) (lf 10404368998033136959498) (lf 10404368998033136959498)) (node (lf 1026930679425286276) (lf 126457528238156) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 1585320401457348688) (lf 1130507971886301232) (lf 1585320401457348688) (lf 1585320401457348688)) (node (lf 3424567) (lf 7969930271034297679894) (lf 3424567) (lf 3424567))) (node (node (lf 56628540153895) (lf 1116978477548781596) (lf 56628540153895) (lf 56628540153895)) (node (lf 927853687049044106) (lf 1026930672914825288) (lf 927853687049044106) (lf 927853687049044106)) (node (lf 1892553) (lf 7231799291609604079624) (lf 1892553) (lf 1892553)) (node (lf 3441003) (lf 122059750096976) (lf 3441003) (lf 3441003))))) (node (node (node (node (lf 548899) (lf 3375485) (lf 7969849213937586257956) (lf 548899)) (node (lf 10994466657705893576714) (lf 12885426216) (lf 10994466657705893576714) (lf 10994466657705893576714)) (node (lf 121509793849541) (lf 112156226519116) (lf 121509793849541) (lf 121509793849541)) (node (lf 7315497005) (lf 7231862342004387381256) (lf 7315497005) (lf 7315497005))) (node (node (lf 614411) (lf 12886007872) (lf 972885284000301124) (lf 614411)) (node (lf 106114751766673) (lf 125355869110316) (lf 106114751766673) (lf 106114751766673)) (node (lf 102762974726248130400632852) (lf 1130484879457419272) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 16577781943) (lf 111060070252556) (lf 16577781943) (lf 16577781943))) (node (node (lf 10134659219) (lf 7114227723) (lf 10134659219) (lf 10134659219)) (node (lf 864796144030826654) (lf 918834385179476022) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 52233044189211) (lf 11812118576) (lf 52233044189211) (lf 52233044189211)) (node (lf 3162391) (lf 7674638249566820237332) (lf 3162391) (lf 3162391))) (node (node (lf 4228112411) (lf 7527136358968959959068) (lf 4228112411) (lf 4228112411)) (node (lf 8486466157489772093574) (lf 126458870415456) (lf 8486466157489772093574) (lf 8486466157489772093574)) (node (lf 6913024067) (lf 1130517868430622782) (lf 6913024067) (lf 6913024067)) (node (lf 3244363) (lf 12349374500) (lf 3244363) (lf 3244363)))) (node (node (node (lf 7158066364012550996100) (lf 117656804573195) (lf 936849888703545382) (lf 7158066364012550996100)) (node (lf 90673421238059478307602444) (lf 1035933474257109032) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 5436465227) (lf 1008918473831350348) (lf 5436465227) (lf 5436465227)) (node (lf 1958125) (lf 7231916385199915925512) (lf 1958125) (lf 1958125))) (node (node (lf 112711552835717) (lf 15436144742) (lf 7674728344649111994430) (lf 112711552835717)) (node (lf 12349489316) (lf 900814490588217388) (lf 12349489316) (lf 12349489316)) (node (lf 122610110881943) (lf 1130525561388253192) (lf 122610110881943) (lf 122610110881943)) (node (lf 761917) (lf 7010555458514021908492) (lf 761917) (lf 761917))) (node (node (lf 85771907383428) (lf 1117015861950873696) (lf 85771907383428) (lf 85771907383428)) (node (lf 5033730115) (lf 1116992771199811638) (lf 5033730115) (lf 5033730115)) (node (lf 6510321693) (lf 1130507971080994852) (lf 6510321693) (lf 6510321693)) (node (lf 3195173) (lf 96767089967126) (lf 3195173) (lf 3195173))) (node (node (lf 3422871587) (lf 9150485866255372320796) (lf 3422871587) (lf 3422871587)) (node (lf 119310502125765) (lf 8265060184905422045248) (lf 119310502125765) (lf 119310502125765)) (node (lf 15369789605) (lf 1130525565817438282) (lf 15369789605) (lf 15369789605)) (node (lf 3359063) (lf 111062486171696) (lf 3359063) (lf 3359063)))) (node (node (node (lf 10000375941) (lf 100064618266664) (lf 972878685991010346) (lf 10000375941)) (node (lf 4228259887) (lf 6040485928) (lf 4228259887) (lf 4228259887)) (node (lf 16040714443) (lf 136347495645268) (lf 16040714443) (lf 16040714443)) (node (lf 974931) (lf 7969849198544423469064) (lf 974931) (lf 974931))) (node (node (lf 1695889) (lf 1026926274868150283) (lf 8781587036667273412678) (lf 1695889)) (node (lf 135802505339063) (lf 9150548925446248644652) (lf 135802505339063) (lf 135802505339063)) (node (lf 1777753) (lf 1130534357749841932) (lf 1777753) (lf 1777753)) (node (lf 17249018081) (lf 82473304375316) (lf 17249018081) (lf 17249018081))) (node (node (lf 5972877333) (lf 85769020833820) (lf 5972877333) (lf 5972877333)) (node (lf 55531042054213) (lf 13422461000) (lf 55531042054213) (lf 55531042054213)) (node (lf 123710025162911) (lf 1130534359494672422) (lf 123710025162911) (lf 123710025162911)) (node (lf 3260715) (lf 7969786155846221561878) (lf 3260715) (lf 3260715))) (node (node (lf 10773096719422698307588) (lf 8265105201110486532124) (lf 10773096719422698307588) (lf 10773096719422698307588)) (node (lf 1663051) (lf 1026926275271098432) (lf 1663051) (lf 1663051)) (node (lf 16577847527) (lf 7674476113383164837896) (lf 16577847527) (lf 16577847527)) (node (lf 3391845) (lf 122058944790596) (lf 3391845) (lf 3391845)))) (node (node (node (lf 1122313) (lf 900814488306286603) (lf 7305793455477668479024) (lf 1122313)) (node (lf 16040452263) (lf 126450951569448) (lf 16040452263) (lf 16040452263)) (node (lf 15101206733) (lf 126450951569498) (lf 15101206733) (lf 15101206733)) (node (lf 991349) (lf 8191327221019652587528) (lf 991349) (lf 991349))) (node (node (lf 5435957257) (lf 112159246417996) (lf 5435957257) (lf 5435957257)) (node (lf 16711688377) (lf 123157516910646) (lf 16711688377) (lf 16711688377)) (node (lf 8120901717) (lf 1130525562327777302) (lf 8120901717) (lf 8120901717)) (node (lf 3383707) (lf 118757188632596) (lf 3383707) (lf 3383707))) (node (node (lf 86871821664394) (lf 819740899725983772) (lf 86871821664394) (lf 86871821664394)) (node (lf 56629748359235) (lf 737364) (lf 56629748359235) (lf 56629748359235)) (node (lf 123710025212113) (lf 909823889604427824) (lf 123710025212113) (lf 123710025212113)) (node (lf 3375425) (lf 12349292570) (lf 3375425) (lf 3375425))) (node (node (lf 88859811120682653817520134) (lf 900814488306286632) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 1679437) (lf 963880277460566088) (lf 1679437) (lf 1679437)) (node (lf 16711983305) (lf 8191029983444245594120) (lf 16711983305) (lf 16711983305)) (node (lf 3285391) (lf 7305658340891777351716) (lf 3285391) (lf 3285391))))) (node (node (node (node (lf 1204357) (lf 3473789) (lf 7969903257133114802212) (lf 1204357)) (node (lf 783720904639398026) (lf 737320) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 114912724033677) (lf 112157300260940) (lf 114912724033677) (lf 114912724033677)) (node (lf 15906676941) (lf 6272640657369000624136) (lf 15906676941) (lf 15906676941))) (node (node (lf 1663115) (lf 13691347020) (lf 972886383511928902) (lf 1663115)) (node (lf 864788446912544912) (lf 7379562415175108132908) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 1761367) (lf 1130493675550572552) (lf 1761367) (lf 1761367)) (node (lf 1693419988264583256) (lf 7453223273088327909388) (lf 1693419988264583256) (lf 1693419988264583256))) (node (node (lf 10403111059) (lf 1008923973335646294) (lf 10403111059) (lf 10403111059)) (node (lf 175926223028284) (lf 8486421108292781178934) (lf 175926223028284) (lf 175926223028284)) (node (lf 50033349713947) (lf 16845930564) (lf 50033349713947) (lf 50033349713947)) (node (lf 3326231) (lf 7305793440084505690132) (lf 3326231) (lf 3326231))) (node (node (lf 6375858207) (lf 8412580074508629049372) (lf 6375858207) (lf 6375858207)) (node (lf 48933166964805) (lf 15301689444) (lf 48933166964805) (lf 48933166964805)) (node (lf 15504007363) (lf 1130512371275055172) (lf 15504007363) (lf 15504007363)) (node (lf 3391821) (lf 114360215797796) (lf 3391821) (lf 3391821)))) (node (node (node (lf 2483101701) (lf 10470088732) (lf 7305793449980110340134) (lf 2483101701)) (node (lf 130303739125901) (lf 109956800512040) (lf 130303739125901) (lf 130303739125901)) (node (lf 5302214727) (lf 9150611993433217990732) (lf 5302214727) (lf 5302214727)) (node (lf 16040730801) (lf 7969786148149640167432) (lf 16040730801) (lf 16040730801))) (node (node (lf 7527046280383705464964) (lf 868363) (lf 7969930293024530235454) (lf 7527046280383705464964)) (node (lf 12349374612) (lf 918828888023990316) (lf 12349374612) (lf 12349374612)) (node (lf 122609976631495) (lf 9396199436) (lf 122609976631495) (lf 122609976631495)) (node (lf 2056413) (lf 7969786150348663422988) (lf 2056413) (lf 2056413))) (node (node (lf 3691241495) (lf 1117018060974129252) (lf 3691241495) (lf 3691241495)) (node (lf 14161584323) (lf 1035927976967716918) (lf 14161584323) (lf 14161584323)) (node (lf 15101305037) (lf 1130525563267301412) (lf 15101305037) (lf 15101305037)) (node (lf 3211559) (lf 108861718052886) (lf 3211559) (lf 3211559))) (node (node (lf 11208532131) (lf 8412634117704157593628) (lf 11208532131) (lf 11208532131)) (node (lf 114912455614601) (lf 1008911876090396736) (lf 114912455614601) (lf 114912455614601)) (node (lf 15369543845) (lf 1130534362313244752) (lf 15369543845) (lf 15369543845)) (node (lf 3391835) (lf 13289062470) (lf 3391835) (lf 3391835)))) (node (node (node (lf 13221666949) (lf 109960223064104) (lf 7969876238833885413418) (lf 13221666949)) (node (lf 7449468971) (lf 136347495596072) (lf 7449468971) (lf 7449468971)) (node (lf 8781650092566125297862) (lf 1117015860944044116) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 13651122103079349665842) (lf 7969876220142187741192) (lf 13651122103079349665842) (lf 13651122103079349665842))) (node (node (lf 1302663) (lf 918844280247222283) (lf 8191327257303536304202) (lf 1302663)) (node (lf 105015642841255) (lf 94565114265644) (lf 105015642841255) (lf 105015642841255)) (node (lf 5973401685) (lf 1130534358286712852) (lf 5973401685) (lf 5973401685)) (node (lf 17248821441) (lf 7674521155976508391444) (lf 17248821441) (lf 17248821441))) (node (node (lf 153937533648904) (lf 7084324429206577840156) (lf 153937533648904) (lf 153937533648904)) (node (lf 97926681079912863791333380) (lf 125357748158536) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 123160269275294) (lf 1130511270018580522) (lf 123160269275294) (lf 123160269275294)) (node (lf 3457325) (lf 8191210135125922136086) (lf 3457325) (lf 3457325))) (node (node (lf 125905692565667) (lf 85769021243420) (lf 125905692565667) (lf 125905692565667)) (node (lf 58829979639883) (lf 8265060189303468556360) (lf 58829979639883) (lf 58829979639883)) (node (lf 15503777959) (lf 7010429355525432049672) (lf 15503777959) (lf 15503777959)) (node (lf 3539301) (lf 118760544075846) (lf 3539301) (lf 3539301)))) (node (node (node (lf 4899086345) (lf 963864887317676076) (lf 7969885249331675054128) (lf 4899086345)) (node (lf 35737416622121) (lf 7379517379178834346028) (lf 35737416622121) (lf 35737416622121)) (node (lf 14027399313) (lf 1117015860944126048) (lf 14027399313) (lf 14027399313)) (node (lf 991351) (lf 6051207673089068548108) (lf 991351) (lf 991351))) (node (node (lf 14026940557) (lf 1026932874287022156) (lf 14026940557) (lf 14026940557)) (node (lf 4094009373) (lf 136351656640566) (lf 4094009373) (lf 4094009373)) (node (lf 8120901705) (lf 1130496975293464602) (lf 8120901705) (lf 8120901705)) (node (lf 3326217) (lf 6493992585651732906004) (lf 3326217) (lf 3326217))) (node (node (lf 10478164998020038606860) (lf 9150404801462079504412) (lf 10478164998020038606860) (lf 10478164998020038606860)) (node (lf 98530627489893313900199942) (lf 868436) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 123709890961617) (lf 1130522265537675312) (lf 123709890961617) (lf 123709890961617)) (node (lf 3547567) (lf 111061009776666) (lf 3547567) (lf 3547567))) (node (node (lf 819750800901554310) (lf 94564040146984) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 44535388921869) (lf 1008916274136957000) (lf 44535388921869) (lf 44535388921869)) (node (lf 61030076604459) (lf 96766150443016) (lf 61030076604459) (lf 61030076604459)) (node (lf 3359091) (lf 7969759141945038684196) (lf 3359091) (lf 3359091))))) (node (node (node (node (lf 1335431) (lf 3383707) (lf 828755801064947750) (lf 1335431)) (node (lf 1417261) (lf 868392) (lf 1417261) (lf 1417261)) (node (lf 130305886822541) (lf 9150548943038434689100) (lf 130305886822541) (lf 130305886822541)) (node (lf 7449960551) (lf 7305658325498614562824) (lf 7449960551) (lf 7449960551))) (node (node (lf 80999653353768227677749252) (lf 737291) (lf 999910180299456586) (lf 80999653353768227677749252)) (node (lf 1466531) (lf 864785692495446060) (lf 1466531) (lf 1466531)) (node (lf 52232641372183) (lf 138001058430984) (lf 52232641372183) (lf 52232641372183)) (node (lf 16712130745) (lf 7453232280287582666764) (lf 16712130745) (lf 16712130745))) (node (node (lf 14161240211) (lf 125351037190155) (lf 14161240211) (lf 14161240211)) (node (lf 141300197695665) (lf 1008906378532257846) (lf 141300197695665) (lf 141300197695665)) (node (lf 12765561280206010400794) (lf 16846094424) (lf 12765561280206010400794) (lf 12765561280206010400794)) (node (lf 3195163) (lf 8781532965983954173972) (lf 3195163) (lf 3195163))) (node (node (lf 12819095703) (lf 7527172387765978988572) (lf 12819095703) (lf 12819095703)) (node (lf 48933166964745) (lf 16643981418) (lf 48933166964745) (lf 48933166964745)) (node (lf 13134604257418382426180) (lf 1130534361507938372) (lf 13134604257418382426180) (lf 13134604257418382426180)) (node (lf 3244369) (lf 107763280150566) (lf 3244369) (lf 3244369)))) (node (node (node (lf 4630618117) (lf 918820094950866972) (lf 7969885243834116915238) (lf 4630618117)) (node (lf 792728653582860428) (lf 1117002666804314152) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 7449731143) (lf 117653784674388) (lf 7449731143) (lf 7449731143)) (node (lf 2105553) (lf 909828288926007304) (lf 2105553) (lf 2105553))) (node (node (lf 647185) (lf 16643981323) (lf 8191246189211708604484) (lf 647185)) (node (lf 65425170161703) (lf 918828889097732140) (lf 65425170161703) (lf 65425170161703)) (node (lf 122609976533143) (lf 1130496974353940492) (lf 122609976533143) (lf 122609976533143)) (node (lf 140754267504860) (lf 972878683977744396) (lf 140754267504860) (lf 140754267504860))) (node (node (lf 118209782145171) (lf 10469310492) (lf 118209782145171) (lf 118209782145171)) (node (lf 15235342531) (lf 117660629778496) (lf 15235342531) (lf 15235342531)) (node (lf 1826911) (lf 138001058676774) (lf 1826911) (lf 1826911)) (node (lf 3326247) (lf 122055857782806) (lf 3326247) (lf 3326247))) (node (node (lf 11476983971) (lf 963856087936303132) (lf 11476983971) (lf 11476983971)) (node (lf 114912455598217) (lf 1116998268757901376) (lf 114912455598217) (lf 114912455598217)) (node (lf 61029808136231) (lf 76974940848136) (lf 61029808136231) (lf 61029808136231)) (node (lf 3277151) (lf 14899675230) (lf 3277151) (lf 3277151)))) (node (node (node (lf 73735) (lf 5637472267) (lf 882806693846089776) (lf 73735)) (node (lf 11879702699) (lf 123151745499176) (lf 11879702699) (lf 11879702699)) (node (lf 101553310987325458780586000) (lf 1117019159478976596) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 2023603) (lf 7969885227341442498568) (lf 2023603) (lf 2023603))) (node (node (lf 1695903) (lf 109960223211592) (lf 8781650096957661364312) (lf 1695903)) (node (lf 7010591510958326464662) (lf 1026915280154820652) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 66526426882121) (lf 1130494776001740822) (lf 66526426882121) (lf 66526426882121)) (node (lf 3227907) (lf 91269397528596) (lf 3227907) (lf 3227907))) (node (node (lf 50029725442067) (lf 7895981168451274506268) (lf 50029725442067) (lf 50029725442067)) (node (lf 125907840311429) (lf 13690896460) (lf 125907840311429) (lf 125907840311429)) (node (lf 53332690051161) (lf 1130522265135022122) (lf 53332690051161) (lf 53332690051161)) (node (lf 3309873) (lf 7969876227838769135638) (lf 3309873) (lf 3309873))) (node (node (lf 125905692565637) (lf 1008892085552283676) (lf 125905692565637) (lf 125905692565637)) (node (lf 99740291233317385855918090) (lf 9150503904843137646664) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (node (lf 9076870067985174806694) (lf 7969660047360073564168) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 3457383) (lf 118760812511306) (lf 3457383) (lf 3457383)))) (node (node (node (lf 900799099506311300) (lf 864791193341919286) (lf 8781623053369664536624) (lf 900799099506311300)) (node (lf 91880723694654925561987088) (lf 9150404810258172526636) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (node (lf 5839167571) (lf 137999716098084) (lf 5839167571) (lf 5839167571)) (node (lf 974951) (lf 7453160222693544607756) (lf 974951) (lf 974951))) (node (node (lf 936845489248239752) (lf 117656804573268) (lf 936845489248239752) (lf 936845489248239752)) (node (lf 4362592287) (lf 8412580088802280210486) (lf 4362592287) (lf 4362592287)) (node (lf 136904298930377) (lf 1130512368456482842) (lf 136904298930377) (lf 136904298930377)) (node (lf 3293453) (lf 7305658332095684329492) (lf 3293453) (lf 3293453))) (node (node (lf 121506572181645) (lf 10469670940) (lf 121506572181645) (lf 121506572181645)) (node (lf 118210990497987) (lf 14362165334) (lf 118210990497987) (lf 118210990497987)) (node (lf 1153045214564942040) (lf 138001998348358) (lf 1153045214564942040) (lf 1153045214564942040)) (node (lf 3211591) (lf 909828290133966874) (lf 3211591) (lf 3211591))) (node (node (lf 26940786663461) (lf 1116987273641295912) (lf 26940786663461) (lf 26940786663461)) (node (lf 51132458639373) (lf 8412724213885960978504) (lf 51132458639373) (lf 51132458639373)) (node (lf 13355929156955920744490) (lf 108860778528776) (lf 13355929156955920744490) (lf 13355929156955920744490)) (node (lf 3408249) (lf 7453277329477995986980) (lf 3408249) (lf 3408249)))))) (node (node (node (node (node (lf 548869) (lf 3539321) (lf 972878685588357156) (lf 548869)) (node (lf 1333091880732508168) (lf 100061598367784) (lf 1333091880732508168) (lf 1333091880732508168)) (node (lf 121510062301387) (lf 9150611991234194735176) (lf 121510062301387) (lf 121510062301387)) (node (lf 7315742765) (lf 6272631650169745866760) (lf 7315742765) (lf 7315742765))) (node (node (lf 106507) (lf 1008906381149601846) (lf 891820490707484740) (lf 106507)) (node (lf 106114751783085) (lf 117659287601196) (lf 106114751783085) (lf 106114751783085)) (node (lf 117661905731730) (lf 138002668888144) (lf 117661905731730) (lf 117661905731730)) (node (lf 16712130775) (lf 104463000387596) (lf 16712130775) (lf 16712130775))) (node (node (lf 5570224147) (lf 125351037141003) (lf 5570224147) (lf 5570224147)) (node (lf 105565935550638) (lf 8412616117599299239990) (lf 105565935550638) (lf 105565935550638)) (node (lf 1117015867454570696) (lf 16845668388) (lf 1117015867454570696) (lf 1117015867454570696)) (node (lf 3293455) (lf 7231916391796985692180) (lf 3293455) (lf 3293455))) (node (node (lf 120956816359564) (lf 10469851164) (lf 120956816359564) (lf 120956816359564)) (node (lf 7896134315035445444742) (lf 868442) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 6913040483) (lf 1130511271360757822) (lf 6913040483) (lf 6913040483)) (node (lf 3408201) (lf 8781623041275036631066) (lf 3408201) (lf 3408201)))) (node (node (node (lf 1335443) (lf 9060024331) (lf 855785095410728998) (lf 1335443)) (node (lf 24741897609229) (lf 963875879145439272) (lf 24741897609229) (lf 24741897609229)) (node (lf 8707854107422429315212) (lf 1117004865827717196) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 16040911055) (lf 6494019600652427411464) (lf 16040911055) (lf 16040911055))) (node (node (lf 112711552868493) (lf 15301927012) (lf 1071975470918910040) (lf 112711552868493)) (node (lf 12416606357) (lf 900814489111822380) (lf 12416606357) (lf 12416606357)) (node (lf 119311441748119) (lf 1130514566271811592) (lf 119311441748119) (lf 119311441748119)) (node (lf 1153058410315055288) (lf 7453250294686092181516) (lf 1153058410315055288) (lf 1153058410315055288))) (node (node (lf 10182981046450943836164) (lf 1026943869403299936) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 140750441873584) (lf 1026920777310224438) (lf 140750441873584) (lf 140750441873584)) (node (lf 6241869853) (lf 1130496975964553252) (lf 6241869853) (lf 6241869853)) (node (lf 3391773) (lf 7010456384819777716246) (lf 3391773) (lf 3391773))) (node (node (lf 2617548835) (lf 8412616103305648078876) (lf 2617548835) (lf 2617548835)) (node (lf 12101460473106039095364) (lf 9150485886046581620800) (lf 12101460473106039095364) (lf 12101460473106039095364)) (node (lf 13134604257418382180388) (lf 1130534361642156102) (lf 13134604257418382180388) (lf 13134604257418382180388)) (node (lf 3473749) (lf 122056931524646) (lf 3473749) (lf 3473749)))) (node (node (node (lf 10000343173) (lf 1116978478555529244) (lf 828759099868315690) (lf 10000343173)) (node (lf 1433647) (lf 1035940071326973992) (lf 1433647) (lf 1433647)) (node (lf 16040730831) (lf 125351037190228) (lf 16040730831) (lf 16040730831)) (node (lf 958563) (lf 7231979435594699227144) (lf 958563) (lf 958563))) (node (node (lf 1187975) (lf 105558753935371) (lf 8781623064364780814404) (lf 1187975)) (node (lf 101717107957911) (lf 94565114216492) (lf 101717107957911) (lf 101717107957911)) (node (lf 9076770979996205891734) (lf 1130514566540247052) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 210014640652350) (lf 7969876222341210996748) (lf 210014640652350) (lf 210014640652350))) (node (node (lf 963870386419851398) (lf 85767947091996) (lf 963870386419851398) (lf 963870386419851398)) (node (lf 55531042021443) (lf 12885770304) (lf 55531042021443) (lf 55531042021443)) (node (lf 6376087631) (lf 1130517866820010022) (lf 6376087631) (lf 6376087631)) (node (lf 3162411) (lf 7969741119849947774998) (lf 3162411) (lf 3162411))) (node (node (lf 8338730055520019054755) (lf 85769021194268) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 14027399305) (lf 8486511185782886891584) (lf 14027399305) (lf 14027399305)) (node (lf 16040911075) (lf 7231754255613330292744) (lf 16040911075) (lf 16040911075)) (node (lf 3490145) (lf 111063828348996) (lf 3490145) (lf 3490145)))) (node (node (node (lf 1237127) (lf 136348502523944) (lf 1071957878195994672) (lf 1237127)) (node (lf 12819226795) (lf 1117015860944044072) (lf 12819226795) (lf 12819226795)) (node (lf 15101206735) (lf 1117010363385987158) (lf 15101206735) (lf 15101206735)) (node (lf 1859763) (lf 7969930263337716285448) (lf 1859763) (lf 1859763))) (node (node (lf 3288473613) (lf 109960223342664) (lf 3288473613) (lf 3288473613)) (node (lf 9076653868811560468630) (lf 12214501430) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 6510288981) (lf 1130512368188047382) (lf 6510288981) (lf 6510288981)) (node (lf 3350935) (lf 108861583835156) (lf 3350935) (lf 3350935))) (node (node (lf 711654513434574986) (lf 100066027552796) (lf 711654513434574986) (lf 711654513434574986)) (node (lf 1026932878448541828) (lf 13691076684) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 1585320401457315920) (lf 882802291840155696) (lf 1585320401457315920) (lf 1585320401457315920)) (node (lf 3244351) (lf 8191327228716233981974) (lf 3244351) (lf 3244351))) (node (node (lf 56628540137507) (lf 819749693805658152) (lf 56628540137507) (lf 56628540137507)) (node (lf 113263389532298) (lf 1035937872303784008) (lf 113263389532298) (lf 113263389532298)) (node (lf 16711999689) (lf 7305586267904576503816) (lf 16711999689) (lf 16711999689)) (node (lf 3457387) (lf 122060286967896) (lf 3457387) (lf 3457387))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3391869) (lf 7969876235535350530084) (lf 77978150488493595035746308)) (node (lf 90068884478223274941366282) (lf 13422362664) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 112713566560397) (lf 1008918473160163404) (lf 112713566560397) (lf 112713566560397)) (node (lf 1941733) (lf 7305649318299359805448) (lf 1941733) (lf 1941733))) (node (node (lf 1155211) (lf 12885426187) (lf 999906881764573252) (lf 1155211)) (node (lf 12953460909) (lf 126455380754476) (lf 12953460909) (lf 12953460909)) (node (lf 102762974708232082422267924) (lf 1130485978969063432) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (node (lf 16577650871) (lf 114358605185036) (lf 16577650871) (lf 16577650871))) (node (node (lf 10403094675) (lf 136348502523988) (lf 10403094675) (lf 10403094675)) (node (lf 105015575691422) (lf 918834385582129206) (lf 105015575691422) (lf 105015575691422)) (node (lf 51133398212635) (lf 16845766704) (lf 51133398212635) (lf 51133398212635)) (node (lf 3227927) (lf 7969786154746709934100) (lf 3227927) (lf 3227927))) (node (node (lf 6375596059) (lf 864776895999770652) (lf 6375596059) (lf 6375596059)) (node (lf 8486466157489704943750) (lf 15033253984) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 15504023779) (lf 1130522266477199422) (lf 15504023779) (lf 15504023779)) (node (lf 3260747) (lf 107763145932836) (lf 3260747) (lf 3260747)))) (node (node (node (lf 1089541) (lf 85770966990876) (lf 972878685722574886) (lf 1089541)) (node (lf 97318390292645) (lf 105560230330408) (lf 97318390292645) (lf 97318390292645)) (node (lf 5436465223) (lf 9150593979034708475980) (lf 5436465223) (lf 5436465223)) (node (lf 2105583) (lf 7305703361494888349704) (lf 2105583) (lf 2105583))) (node (node (lf 112711552966797) (lf 15436177510) (lf 7969876249829001691198) (lf 112711552966797)) (node (lf 12349489300) (lf 9150485875051465343020) (lf 12349489300) (lf 12349489300)) (node (lf 135804250415303) (lf 1130534357481406472) (lf 135804250415303) (lf 135804250415303)) (node (lf 1711431637323710524) (lf 7231916387398939181068) (lf 1711431637323710524) (lf 1711431637323710524))) (node (node (lf 1237015) (lf 1035953267681312868) (lf 1237015) (lf 1237015)) (node (lf 5033746499) (lf 8412724203990356328502) (lf 5033746499) (lf 5033746499)) (node (lf 6241820749) (lf 1130512369127571492) (lf 6241820749) (lf 6241820749)) (node (lf 3227941) (lf 12349259798) (lf 3227941) (lf 3227941))) (node (node (lf 6644097059) (lf 918820091528314908) (lf 6644097059) (lf 6644097059)) (node (lf 13490512069) (lf 8412634137495366893632) (lf 13490512069) (lf 13490512069)) (node (lf 125909316706469) (lf 1130534361910591562) (lf 125909316706469) (lf 125909316706469)) (node (lf 3408215) (lf 118759067680816) (lf 3408215) (lf 3408215)))) (node (node (node (lf 11074117765) (lf 1105960) (lf 999900283755282474) (lf 11074117765)) (node (lf 7449485359) (lf 123151745450024) (lf 7449485359) (lf 7449485359)) (node (lf 14966972615) (lf 1026943867054456916) (lf 14966972615) (lf 14966972615)) (node (lf 974899) (lf 7305793433487435923464) (lf 974899) (lf 974899))) (node (node (lf 1302667) (lf 105560230330379) (lf 8191327255104513048646) (lf 1302667)) (node (lf 101717107859607) (lf 1008900880974168108) (lf 101717107859607) (lf 101717107859607)) (node (lf 53332287348821) (lf 1130488178797658132) (lf 53332287348821) (lf 53332287348821)) (node (lf 17249018049) (lf 6493929535256949604372) (lf 17249018049) (lf 17249018049))) (node (node (lf 5972877321) (lf 1116978477548240924) (lf 5972877321) (lf 5972877321)) (node (lf 55531042086981) (lf 117661166649416) (lf 55531042086981) (lf 55531042086981)) (node (lf 123160269340878) (lf 1130500274902138922) (lf 123160269340878) (lf 123160269340878)) (node (lf 3309867) (lf 936849887629803542) (lf 3309867) (lf 3309867))) (node (node (lf 88255274378863047984037892) (lf 1008892084881145884) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 50033081294923) (lf 1116998268758081600) (lf 50033081294923) (lf 50033081294923)) (node (lf 16040911047) (lf 7969624018563054534664) (lf 16040911047) (lf 16040911047)) (node (lf 3424613) (lf 130855037943876) (lf 3424613) (lf 3424613)))) (node (node (node (lf 1140924421) (lf 900814492802809900) (lf 7674728336952530599984) (lf 1140924421)) (node (lf 16040583343) (lf 136347495776296) (lf 16040583343) (lf 16040583343)) (node (lf 14027432081) (lf 1117019159478976602) (lf 14027432081) (lf 14027432081)) (node (lf 958565) (lf 8781623031379431981064) (lf 958565) (lf 958565))) (node (node (lf 5436219409) (lf 112159514853452) (lf 5436219409) (lf 5436219409)) (node (lf 136352328261814) (lf 125356540198966) (lf 136352328261814) (lf 136352328261814)) (node (lf 66526963769417) (lf 1130534358420930582) (lf 66526963769417) (lf 66526963769417)) (node (lf 3178761) (lf 122055723565076) (lf 3178761) (lf 3178761))) (node (node (lf 1286173) (lf 819740900128636956) (lf 1286173) (lf 1286173)) (node (lf 56630151028807) (lf 15033172052) (lf 56630151028807) (lf 56630151028807)) (node (lf 123710025179345) (lf 1130514568956166192) (lf 123710025179345) (lf 123710025179345)) (node (lf 3408193) (lf 104463939911706) (lf 3408193) (lf 3408193))) (node (node (lf 88859811120685952419553286) (lf 918828887084204072) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 44535388921925) (lf 8265105225299742343240) (lf 44535388921925) (lf 44535388921925)) (node (lf 2040009) (lf 84671522357256) (lf 2040009) (lf 2040009)) (node (lf 3309935) (lf 7969741127546529169444) (lf 3309935) (lf 3309935))))) (node (node (node (node (lf 1335429) (lf 3506557) (lf 7969930278730879074340) (lf 1335429)) (node (lf 95669055742090) (lf 15033172008) (lf 95669055742090) (lf 95669055742090)) (node (lf 121510062301325) (lf 1117004865827668044) (lf 121510062301325) (lf 121510062301325)) (node (lf 15906676909) (lf 828753600028393480) (lf 15906676909) (lf 15906676909))) (node (node (lf 1155085) (lf 688139) (lf 1071965575314260038) (lf 1155085)) (node (lf 1466419) (lf 7527136367765052981292) (lf 1466419) (lf 1466419)) (node (lf 52232775721031) (lf 1130494775062216712) (lf 52232775721031) (lf 52232775721031)) (node (lf 206716307161204) (lf 7674584201973245181964) (lf 206716307161204) (lf 206716307161204))) (node (node (lf 12013723795) (lf 1035945571099918422) (lf 12013723795) (lf 12013723795)) (node (lf 175926223028272) (lf 918834386655871030) (lf 175926223028272) (lf 175926223028272)) (node (lf 12765570287955625001034) (lf 16845946950) (lf 12765570287955625001034) (lf 12765570287955625001034)) (node (lf 3424537) (lf 7453367392674450538516) (lf 3424537) (lf 3424537))) (node (node (lf 10671579287) (lf 8486367050803601473564) (lf 10671579287) (lf 10671579287)) (node (lf 40136939708425) (lf 136354743648356) (lf 40136939708425) (lf 40136939708425)) (node (lf 15504007331) (lf 1130517868833275972) (lf 15504007331) (lf 15504007331)) (node (lf 3457357) (lf 118758262374436) (lf 3457357) (lf 3457357)))) (node (node (node (lf 4630585349) (lf 10469212171) (lf 7674728331454972461094) (lf 4630585349)) (node (lf 97318390243469) (lf 963880277192015912) (lf 97318390243469) (lf 97318390243469)) (node (lf 6375989323) (lf 1035940071595622476) (lf 6375989323) (lf 6375989323)) (node (lf 1941713) (lf 855785093397463048) (lf 1941713) (lf 1941713))) (node (node (lf 7527046286980976582794) (lf 1138794) (lf 8781623061066245931070) (lf 7527046286980976582794)) (node (lf 1499191) (lf 8265060173910305767468) (lf 1499191) (lf 1499191)) (node (lf 122609976631447) (lf 16845471756) (lf 122609976631447) (lf 122609976631447)) (node (lf 2105581) (lf 882806691430170636) (lf 2105581) (lf 2105581))) (node (node (lf 5838921751) (lf 1117019159478976523) (lf 5838921751) (lf 5838921751)) (node (lf 15235326147) (lf 109964048269376) (lf 15235326147) (lf 15235326147)) (node (lf 15101304989) (lf 1130534359360454692) (lf 15101304989) (lf 15101304989)) (node (lf 3227943) (lf 111060741341206) (lf 3227943) (lf 3227943))) (node (node (lf 11476967587) (lf 8486421093999130017820) (lf 11476967587) (lf 11476967587)) (node (lf 14564270279) (lf 1026926274868314176) (lf 14564270279) (lf 14564270279)) (node (lf 1062975421309026468) (lf 1130525566756962392) (lf 1062975421309026468) (lf 1062975421309026468)) (node (lf 3440987) (lf 13557497930) (lf 3440987) (lf 3440987)))) (node (node (node (lf 13221798021) (lf 112159246352424) (lf 7969903260431649685546) (lf 13221798021)) (node (lf 4228243495) (lf 1026938369496236072) (lf 4228243495) (lf 4228243495)) (node (lf 1712209) (lf 1035953265466703956) (lf 1712209) (lf 1712209)) (node (lf 2056439) (lf 8191237149027105013768) (lf 2056439) (lf 2056439))) (node (node (lf 1433735) (lf 109960223162440) (lf 8781623067663315697738) (lf 1433735)) (node (lf 105015642841239) (lf 1116987273641672748) (lf 105015642841239) (lf 105015642841239)) (node (lf 53332287348809) (lf 1130488178931875862) (lf 53332287348809) (lf 53332287348809)) (node (lf 3162371) (lf 8191029990041315360788) (lf 3162371) (lf 3162371))) (node (node (lf 153937533632520) (lf 7379472334386467536924) (lf 153937533632520) (lf 153937533632520)) (node (lf 112713432342723) (lf 126457259802696) (lf 112713432342723) (lf 112713432342723)) (node (lf 1008928926440472734) (lf 1130512369530224682) (lf 1008928926440472734) (lf 1008928926440472734)) (node (lf 3178801) (lf 7305793441184017317910) (lf 3178801) (lf 3178801))) (node (node (lf 15369281699) (lf 1116978477548650524) (lf 15369281699) (lf 15369281699)) (node (lf 58829979607107) (lf 8412634141893413404744) (lf 58829979607107) (lf 58829979607107)) (node (lf 127008828350631) (lf 7231790284410349322248) (lf 127008828350631) (lf 127008828350631)) (node (lf 3359079) (lf 122059079008326) (lf 3359079) (lf 3359079)))) (node (node (node (lf 4899282953) (lf 94567328989228) (lf 7969903263730184568880) (lf 4899282953)) (node (lf 35737416605737) (lf 7527091331768779194412) (lf 35737416605737) (lf 35737416605737)) (node (lf 15101206673) (lf 137997837049864) (lf 15101206673) (lf 15101206673)) (node (lf 8121147495) (lf 6272568601973985820684) (lf 8121147495) (lf 8121147495))) (node (node (lf 11879456905) (lf 1026932871938015243) (lf 11879456905) (lf 11879456905)) (node (lf 1564735) (lf 7379562420672666271798) (lf 1564735) (lf 1564735)) (node (lf 123709622509769) (lf 1130500273828397082) (lf 123709622509769) (lf 123709622509769)) (node (lf 3178765) (lf 7453223277486374420500) (lf 3178765) (lf 3178765))) (node (node (lf 10478164998020038557708) (lf 105563585773596) (lf 10478164998020038557708) (lf 10478164998020038557708)) (node (lf 98531217785703672605851654) (lf 16643981396) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 141302345441489) (lf 1130525564072607792) (lf 141302345441489) (lf 141302345441489)) (node (lf 3178821) (lf 114359544709146) (lf 3178821) (lf 3178821))) (node (node (lf 1035923583015338118) (lf 1026915279751708712) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 42336231399437) (lf 1026930672914874440) (lf 42336231399437) (lf 42336231399437)) (node (lf 58830516477995) (lf 12349145096) (lf 58830516477995) (lf 58830516477995)) (node (lf 3391859) (lf 828759099465662500) (lf 3391859) (lf 3391859))))) (node (node (node (node (lf 1597575) (lf 3408255) (lf 7969759143044550311974) (lf 1597575)) (node (lf 26941055131685) (lf 16643981352) (lf 26941055131685) (lf 26941055131685)) (node (lf 8707854109071898132676) (lf 1008918473160212556) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 7449960527) (lf 7453232278088559411208) (lf 7449960527) (lf 7449960527))) (node (node (lf 81000833945388945089052676) (lf 1138778) (lf 972891881070067792) (lf 81000833945388945089052676)) (node (lf 1466515) (lf 8412580083304722071596) (lf 1466515) (lf 1466515)) (node (lf 103367511432038939215151174) (lf 1130507969201946632) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 17249018073) (lf 7674593209172499939340) (lf 17249018073) (lf 17249018073))) (node (node (lf 7748434236364146507923) (lf 126450683035659) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 106115624272048) (lf 1026920777310175286) (lf 106115624272048) (lf 106115624272048)) (node (lf 1810525) (lf 16846143582) (lf 1810525) (lf 1810525)) (node (lf 3244315) (lf 7674737328758622568468) (lf 3244315) (lf 3244315))) (node (node (lf 14966579351) (lf 900805693018800156) (lf 14966579351) (lf 14966579351)) (node (lf 48933703852101) (lf 900825484228100160) (lf 48933703852101) (lf 48933703852101)) (node (lf 13134604257418382426148) (lf 1130514570432561222) (lf 13134604257418382426148) (lf 13134604257418382426148)) (node (lf 3342673) (lf 108862791794726) (lf 3342673) (lf 3342673)))) (node (node (node (lf 2483200005) (lf 1026906486007955484) (lf 7969903258232626429990) (lf 2483200005)) (node (lf 1062946280693907620) (lf 112155823800360) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 7449862223) (lf 1008923970718318676) (lf 7449862223) (lf 7449862223)) (node (lf 2105521) (lf 936849886690279432) (lf 2105521) (lf 2105521))) (node (node (lf 385055) (lf 16644137080) (lf 8781541999571487998020) (lf 385055)) (node (lf 11437260579116744491030) (lf 9150503889449974857772) (lf 11437260579116744491030) (lf 11437260579116744491030)) (node (lf 135804116066455) (lf 792710508083281932) (lf 135804116066455) (lf 135804116066455)) (node (lf 7986864191) (lf 999900281742016524) (lf 7986864191) (lf 7986864191))) (node (node (lf 118209782210711) (lf 864776894657396764) (lf 118209782210711) (lf 118209782210711)) (node (lf 14161633475) (lf 12885639232) (lf 14161633475) (lf 14161633475)) (node (lf 53332690034775) (lf 1130507971215212582) (lf 53332690034775) (lf 53332690034775)) (node (lf 3408169) (lf 6272631657866327261206) (lf 3408169) (lf 3408169))) (node (node (lf 12013854883) (lf 85767947452444) (lf 12013854883) (lf 12013854883)) (node (lf 14564270277) (lf 8486466149786613104704) (lf 14564270277) (lf 14564270277)) (node (lf 65427854647335) (lf 6051162634893771505672) (lf 65427854647335) (lf 65427854647335)) (node (lf 3318163) (lf 111063425695806) (lf 3318163) (lf 3318163)))) (node (node (node (lf 188423) (lf 117656804573224) (lf 891813893100847152) (lf 188423)) (node (lf 11879702695) (lf 125351037190184) (lf 11879702695) (lf 11879702695)) (node (lf 12396576851988690042896) (lf 136347495776340) (lf 12396576851988690042896) (lf 12396576851988690042896)) (node (lf 2056419) (lf 8191246156226359771144) (lf 2056419) (lf 2056419))) (node (node (lf 1695919) (lf 1008916276754251848) (lf 1695919) (lf 1695919)) (node (lf 9076653869361651925158) (lf 1116987273641803820) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 5973401673) (lf 1130496975025029142) (lf 5973401673) (lf 5973401673)) (node (lf 3252619) (lf 96766955749396) (lf 3252619) (lf 3252619))) (node (node (lf 10404098780955983101962) (lf 774704903854850076) (lf 10404098780955983101962) (lf 10404098780955983101962)) (node (lf 1026932878649893058) (lf 13690945612) (lf 1026932878649893058) (lf 1026932878649893058)) (node (lf 53332690018385) (lf 1130525563669954602) (lf 53332690018385) (lf 53332690018385)) (node (lf 3326257) (lf 7674737329858134196246) (lf 3326257) (lf 3326257))) (node (node (lf 15369281669) (lf 9150593952646429409308) (lf 15369281669) (lf 15369281669)) (node (lf 99740291233317385788735498) (lf 963880277192114248) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 1892581) (lf 82472499068936) (lf 1892581) (lf 1892581)) (node (lf 3539303) (lf 122059347443786) (lf 3539303) (lf 3539303)))) (node (node (node (lf 900799099506311300) (lf 900819990092513334) (lf 882809992917844030) (lf 900799099506311300)) (node (lf 11215841098488869093392) (lf 105564659515436) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 6107603027) (lf 138000521404464) (lf 6107603027) (lf 6107603027)) (node (lf 974935) (lf 7674521151578461880332) (lf 974935) (lf 974935))) (node (node (lf 1204243) (lf 9060434004) (lf 1204243) (lf 1204243)) (node (lf 11732417495893667069982) (lf 7527172402059630149686) (lf 11732417495893667069982) (lf 11732417495893667069982)) (node (lf 1117015867454570696) (lf 1130514567479771162) (lf 1117015867454570696) (lf 1117015867454570696)) (node (lf 3162383) (lf 7674593213570546450452) (lf 3162383) (lf 3162383))) (node (node (lf 86321998758028) (lf 10469720092) (lf 86321998758028) (lf 86321998758028)) (node (lf 127008023060679) (lf 136353804124246) (lf 127008023060679) (lf 127008023060679)) (node (lf 1153045214564942032) (lf 138002266783818) (lf 1153045214564942032) (lf 1153045214564942032)) (node (lf 3227975) (lf 936849887898239002) (lf 3227975) (lf 3227975))) (node (node (lf 22542605918217) (lf 12214255656) (lf 22542605918217) (lf 22542605918217)) (node (lf 100344827939109294114947140) (lf 1008916274808094792) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 13355938164155175485482) (lf 111059801817096) (lf 13355938164155175485482) (lf 13355938164155175485482)) (node (lf 3424633) (lf 7969786163542802956324) (lf 3424633) (lf 3424633)))))) (node (node (node (node (node (lf 286739) (lf 3187075) (lf 1071957877390688292) (lf 286739)) (node (lf 1333091880732491784) (lf 1026920777309929512) (lf 1333091880732491784) (lf 1333091880732491784)) (node (lf 130306155323595) (lf 9150620998433449492552) (lf 130306155323595) (lf 130306155323595)) (node (lf 7315693645) (lf 6493992579054663139336) (lf 7315693645) (lf 7315693645))) (node (node (lf 221195) (lf 1026920779659116598) (lf 909834889216999492) (lf 221195)) (node (lf 11879702701) (lf 11543461932) (lf 11879702701) (lf 11879702701)) (node (lf 51132995625029) (lf 138004682154094) (lf 51132995625029) (lf 51132995625029)) (node (lf 16712130743) (lf 107761535320076) (lf 16712130743) (lf 16712130743))) (node (node (lf 3422773267) (lf 126452897726548) (lf 3422773267) (lf 3422773267)) (node (lf 105565935550622) (lf 900819988146356278) (lf 105565935550622) (lf 105565935550622)) (node (lf 136354476007624) (lf 16845684774) (lf 136354476007624) (lf 136354476007624)) (node (lf 3326223) (lf 7305703368091958116372) (lf 3326223) (lf 3326223))) (node (node (lf 1302559) (lf 136349911810076) (lf 1302559) (lf 1302559)) (node (lf 8486430125394151096454) (lf 16643981402) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 7181475939) (lf 1130512370872401982) (lf 7181475939) (lf 7181475939)) (node (lf 3457353) (lf 91270471270436) (lf 3457353) (lf 3457353)))) (node (node (node (lf 1597587) (lf 100064618266635) (lf 882806693175001126) (lf 1597587)) (node (lf 26941055082509) (lf 105559156588584) (lf 26941055082509) (lf 26941055082509)) (node (lf 8707854109071898083468) (lf 8412724216084984234060) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 16040911023) (lf 7969759126551875895304) (lf 16040911023) (lf 16040911023))) (node (node (lf 95118293049477) (lf 15301640203) (lf 1071978769453793374) (lf 95118293049477)) (node (lf 12013838485) (lf 8412616112101741101100) (lf 12013838485) (lf 12013838485)) (node (lf 122610110881991) (lf 1130517864806744072) (lf 122610110881991) (lf 122610110881991)) (node (lf 893021) (lf 7674611223571009454092) (lf 893021) (lf 893021))) (node (node (lf 10537312403) (lf 1035951068658057312) (lf 10537312403) (lf 10537312403)) (node (lf 1597507) (lf 1035927976699183158) (lf 1597507) (lf 1597507)) (node (lf 6510321749) (lf 1130500274499485732) (lf 6510321749) (lf 6510321749)) (node (lf 3490077) (lf 8191048005539336503318) (lf 3490077) (lf 3490077))) (node (node (lf 2885984291) (lf 8486403079600620503068) (lf 2885984291) (lf 2885984291)) (node (lf 12101460469257547055112) (lf 918839882737614912) (lf 12101460469257547055112) (lf 12101460469257547055112)) (node (lf 15906676963) (lf 1130517869235929162) (lf 15906676963) (lf 15906676963)) (node (lf 3490133) (lf 108863060230186) (lf 3490133) (lf 3490133)))) (node (node (node (lf 11074084997) (lf 1116978477548142603) (lf 7010555475006696325162) (lf 11074084997)) (node (lf 3288719403) (lf 112157300195368) (lf 3288719403) (lf 3288719403)) (node (lf 13893198023) (lf 126450683035732) (lf 13893198023) (lf 13893198023)) (node (lf 958547) (lf 7305766411889671651336) (lf 958547) (lf 958547))) (node (node (lf 1302673) (lf 105559156588555) (lf 7969930297422576746566) (lf 1302673)) (node (lf 105015777091751) (lf 1116987273641623596) (lf 105015777091751) (lf 105015777091751)) (node (lf 9076798002144061472918) (lf 1130517865075179532) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 210014640521278) (lf 7674737324360576057356) (lf 210014640521278) (lf 210014640521278))) (node (node (lf 7896026205551422750854) (lf 1008892084880736284) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 46734412161093) (lf 136352327729216) (lf 46734412161093) (lf 46734412161093)) (node (lf 105784551419033653416149022) (lf 1130522264866586662) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (node (lf 3195179) (lf 6494019608349008805910) (lf 3195179) (lf 3195179))) (node (node (lf 1351717) (lf 1116978477548601372) (lf 1351717) (lf 1351717)) (node (lf 14564270217) (lf 1008911876761583680) (lf 14564270217) (lf 14564270217)) (node (lf 15504007367) (lf 7305541231908302716936) (lf 15504007367) (lf 15504007367)) (node (lf 3514795) (lf 114362363281476) (lf 3514795) (lf 3514795)))) (node (node (node (lf 1368199) (lf 11543863340) (lf 7231979457584931782704) (lf 1368199)) (node (lf 16040452267) (lf 125351439925288) (lf 16040452267) (lf 16040452267)) (node (lf 123709085556937) (lf 1035951066443415642) (lf 123709085556937) (lf 123709085556937)) (node (lf 1728691) (lf 8191291192222633558024) (lf 1728691) (lf 1728691))) (node (node (lf 5435957261) (lf 109960491778120) (lf 5435957261) (lf 5435957261)) (node (lf 12953526455) (lf 117659958689846) (lf 12953526455) (lf 12953526455)) (node (lf 66526426865737) (lf 1130514567211335702) (lf 66526426865737) (lf 66526426865737)) (node (lf 3449251) (lf 111060607123476) (lf 3449251) (lf 3449251))) (node (node (lf 86871888846986) (lf 7379517370382741323804) (lf 86871888846986) (lf 86871888846986)) (node (lf 1026932878649892996) (lf 136353133035596) (lf 1026932878649892996) (lf 1026932878649892996)) (node (lf 1585320401323098192) (lf 1130511270421233712) (lf 1585320401323098192) (lf 1585320401323098192)) (node (lf 3277119) (lf 90170288537626) (lf 3277119) (lf 3277119))) (node (node (lf 88858040197222780681601030) (lf 11543085096) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 112163810721930) (lf 109958277005384) (lf 112163810721930) (lf 112163810721930)) (node (lf 2040037) (lf 7674521149379438624776) (lf 2040037) (lf 2040037)) (node (lf 3506539) (lf 130856380121176) (lf 3506539) (lf 3506539))))) (node (node (node (node (lf 1106053) (lf 3416479) (lf 7674737337554715590692) (lf 1106053)) (node (lf 10994736874783114616842) (lf 13690830888) (lf 10994736874783114616842) (lf 10994736874783114616842)) (node (lf 130305886871693) (lf 1026932871938080844) (lf 130305886871693) (lf 130305886871693)) (node (lf 1941709) (lf 7674584199774221926408) (lf 1941709) (lf 1941709))) (node (node (lf 1269899) (lf 13422878792) (lf 1071964475802632260) (lf 1269899)) (node (lf 11879686289) (lf 11543593004) (lf 11879686289) (lf 11879686289)) (node (lf 102762974726246480931749908) (lf 1130488177992351752) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 1117028512710705334) (lf 118756651761676) (lf 1117028512710705334) (lf 1117028512710705334))) (node (node (lf 12013707411) (lf 136347495596043) (lf 12013707411) (lf 12013707411)) (node (lf 1581121) (lf 8265060179407863906358) (lf 1581121) (lf 1581121)) (node (lf 52232909905947) (lf 2056376) (lf 52232909905947) (lf 52232909905947)) (node (lf 3277079) (lf 891813891221798932) (lf 3277079) (lf 3277079))) (node (node (lf 4228112407) (lf 864776896402423836) (lf 4228112407) (lf 4228112407)) (node (lf 1646665) (lf 136354475212896) (lf 1646665) (lf 1646665)) (node (lf 15369789635) (lf 1130525565012131902) (lf 15369789635) (lf 15369789635)) (node (lf 3293515) (lf 108862657576996) (lf 3293515) (lf 3293515)))) (node (node (node (lf 872488965) (lf 774704906874748956) (lf 7231979452087373643814) (lf 872488965)) (node (lf 97318390292621) (lf 1116998268757737512) (lf 97318390292621) (lf 97318390292621)) (node (lf 6376005711) (lf 8486529206778466173004) (lf 6376005711) (lf 6376005711)) (node (lf 1958097) (lf 7453277314084833198088) (lf 1958097) (lf 1958097))) (node (node (lf 6346382602072256233604) (lf 868359) (lf 7674737351848366751806) (lf 6346382602072256233604)) (node (lf 101167016476820) (lf 918828887621337132) (lf 101167016476820) (lf 101167016476820)) (node (lf 119311441649815) (lf 1130485979237498892) (lf 119311441649815) (lf 119311441649815)) (node (lf 2105595) (lf 7305703363693911605260) (lf 2105595) (lf 2105595))) (node (node (lf 3691175955) (lf 1035953265466703883) (lf 3691175955) (lf 3691175955)) (node (lf 13356277955) (lf 9150593966940080570422) (lf 13356277955) (lf 13356277955)) (node (lf 6241820701) (lf 1130514568150859812) (lf 6241820701) (lf 6241820701)) (node (lf 3309861) (lf 104463671476246) (lf 3309861) (lf 3309861))) (node (node (lf 3422904355) (lf 7896125283639350624284) (lf 3422904355) (lf 3422904355)) (node (lf 119311039013063) (lf 918839884214009920) (lf 119311039013063) (lf 119311039013063)) (node (lf 15906676933) (lf 1130522267685158992) (lf 15906676933) (lf 15906676933)) (node (lf 3539287) (lf 12752191550) (lf 3539287) (lf 3539287)))) (node (node (node (lf 13221601413) (lf 1138728) (lf 7969849217236121141290) (lf 13221601413)) (node (lf 3154468903) (lf 125351037141032) (lf 3154468903) (lf 3154468903)) (node (lf 16040714439) (lf 1035951066443415636) (lf 16040714439) (lf 16040714439)) (node (lf 811091) (lf 7453367386077380771848) (lf 811091) (lf 811091))) (node (node (lf 1433739) (lf 1116998268757737483) (lf 8781623065464292442182) (lf 1433739)) (node (lf 135802102669479) (lf 1026915279752085548) (lf 135802102669479) (lf 135802102669479)) (node (lf 48934106603593) (lf 16845537300) (lf 48934106603593) (lf 48934106603593)) (node (lf 2105569) (lf 7010438369321756573716) (lf 2105569) (lf 2105569))) (node (node (lf 5972860937) (lf 6715389547731715719196) (lf 5972860937) (lf 5972860937)) (node (lf 55531042021381) (lf 13422510152) (lf 55531042021381) (lf 55531042021381)) (node (lf 1008928926440472734) (lf 138001058709546) (lf 1008928926440472734) (lf 1008928926440472734)) (node (lf 3326251) (lf 972878684648833046) (lf 3326251) (lf 3326251))) (node (node (lf 10773348921001831055364) (lf 1026906483659063324) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 50032947060803) (lf 918844280784126024) (lf 50032947060803) (lf 50032947060803)) (node (lf 16040911015) (lf 81372987424776) (lf 16040911015) (lf 16040911015)) (node (lf 3457381) (lf 111063962566726) (lf 3457381) (lf 3457381)))) (node (node (node (lf 4899020805) (lf 918828891043889196) (lf 7969876242132420296752) (lf 4899020805)) (node (lf 8781505959783715651750) (lf 100067101294636) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 15101206729) (lf 1035951066711900256) (lf 15101206729) (lf 15101206729)) (node (lf 958549) (lf 81373255860236) (lf 958549) (lf 958549))) (node (node (lf 9731940489) (lf 963882479503720524) (lf 9731940489) (lf 9731940489)) (node (lf 4362575917) (lf 126456051843126) (lf 4362575917) (lf 4362575917)) (node (lf 6510288969) (lf 16845586458) (lf 6510288969) (lf 6510288969)) (node (lf 3211529) (lf 130851816718356) (lf 3211529) (lf 3211529))) (node (node (lf 15944730714125) (lf 8264961085922410414108) (lf 15944730714125) (lf 15944730714125)) (node (lf 56630687899719) (lf 15301640276) (lf 56630687899719) (lf 56630687899719)) (node (lf 141302345490649) (lf 1130517867491098672) (lf 141302345490649) (lf 141302345490649)) (node (lf 3440961) (lf 107762474844186) (lf 3440961) (lf 3440961))) (node (node (lf 88859811120685952352403462) (lf 94563637493800) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 51132727140427) (lf 963880278534307912) (lf 51132727140427) (lf 51132727140427)) (node (lf 136354878750920) (lf 90169080578056) (lf 136354878750920) (lf 136354878750920)) (node (lf 3342703) (lf 828755800930730020) (lf 3342703) (lf 3342703))))) (node (node (node (node (lf 1597573) (lf 3539325) (lf 8191327236412815376420) (lf 1597573)) (node (lf 94569476931722) (lf 15301640232) (lf 94569476931722) (lf 94569476931722)) (node (lf 130306155323533) (lf 963882476483821644) (lf 130306155323533) (lf 130306155323533)) (node (lf 15906480301) (lf 7010510420318724866056) (lf 15906480301) (lf 15906480301))) (node (node (lf 24740152582149) (lf 1138772) (lf 936859785516154954) (lf 24740152582149)) (node (lf 1378131176212152338) (lf 864785692092792876) (lf 1378131176212152338) (lf 1378131176212152338)) (node (lf 52232775720983) (lf 1130496974085505032) (lf 52232775720983) (lf 52232775720983)) (node (lf 1693419988264583256) (lf 7969732107153134878732) (lf 1693419988264583256) (lf 1693419988264583256))) (node (node (lf 14161207443) (lf 1117010364392734806) (lf 14161207443) (lf 14161207443)) (node (lf 175926223011888) (lf 9150503894947532996662) (lf 175926223011888) (lf 175926223011888)) (node (lf 12765570287955625000986) (lf 16845979722) (lf 12765570287955625000986) (lf 12765570287955625000986)) (node (lf 3490073) (lf 7674728321559367811092) (lf 3490073) (lf 3490073))) (node (node (lf 12819095707) (lf 864776897476165660) (lf 12819095707) (lf 12819095707)) (node (lf 48933703852103) (lf 15435907174) (lf 48933703852103) (lf 48933703852103)) (node (lf 1035953273856082082) (lf 1130522266879852612) (lf 1035953273856082082) (lf 1035953273856082082)) (node (lf 3490125) (lf 96768163708966) (lf 3490125) (lf 3490125)))) (node (node (node (lf 1409392645) (lf 10470121500) (lf 7969876236634862157862) (lf 1409392645)) (node (lf 130304007577765) (lf 1008916274136809512) (lf 130304007577765) (lf 130304007577765)) (node (lf 7449731147) (lf 9150621000632472748108) (lf 7449731147) (lf 7449731147)) (node (lf 1941681) (lf 882806691161735176) (lf 1941681) (lf 1941681))) (node (node (lf 7527046286980775231620) (lf 16643981319) (lf 7674737355146901635140) (lf 7527046286980775231620)) (node (lf 34638307680295) (lf 8412634126500250615852) (lf 34638307680295) (lf 34638307680295)) (node (lf 118211661586583) (lf 1130493675819008012) (lf 118211661586583) (lf 118211661586583)) (node (lf 2105565) (lf 909828289194442764) (lf 2105565) (lf 2105565))) (node (node (lf 84023517546408279781031942) (lf 774704900767809564) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 13624729795) (lf 112163071557696) (lf 13624729795) (lf 13624729795)) (node (lf 14832738461) (lf 1130496976098770982) (lf 14832738461) (lf 14832738461)) (node (lf 3260711) (lf 114359276273686) (lf 3260711) (lf 3260711))) (node (node (lf 12013838499) (lf 918820093004709916) (lf 12013838499) (lf 12013838499)) (node (lf 13490512009) (lf 1035933474257272896) (lf 13490512009) (lf 13490512009)) (node (lf 1892455) (lf 1130534362850115672) (lf 1892455) (lf 1892455)) (node (lf 3473755) (lf 13960151120) (lf 3473755) (lf 3473755)))) (node (node (node (lf 7231862348606289805445) (lf 112155286634507) (lf 8191327239711350259754) (lf 7231862348606289805445)) (node (lf 7449468967) (lf 1035945568885194792) (lf 7449468967) (lf 7449468967)) (node (lf 53331750395977) (lf 1117018059967332436) (lf 53331750395977) (lf 53331750395977)) (node (lf 2023651) (lf 7453376393276635529224) (lf 2023651) (lf 2023651))) (node (node (lf 1695879) (lf 109956800512011) (lf 8191327260602071187536) (lf 1695879)) (node (lf 105015642742935) (lf 8412724198492798189612) (lf 105015642742935) (lf 105015642742935)) (node (lf 66526963769431) (lf 16845553686) (lf 66526963769431) (lf 66526963769431)) (node (lf 3187075) (lf 7231817312605183361044) (lf 3187075) (lf 3187075))) (node (node (lf 1269787) (lf 7527046286976412385308) (lf 1269787) (lf 1269787)) (node (lf 125907840311491) (lf 13422641224) (lf 125907840311491) (lf 125907840311491)) (node (lf 122609909481630) (lf 1130514568553513002) (lf 122609909481630) (lf 122609909481630)) (node (lf 3211569) (lf 7453367393773962166294) (lf 3211569) (lf 3211569))) (node (node (lf 11611185285) (lf 8412724189696705167388) (lf 11611185285) (lf 11611185285)) (node (lf 99739700883462732043010058) (lf 8486421118188385828936) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 131407143297191) (lf 7305577260705321746440) (lf 131407143297191) (lf 131407143297191)) (node (lf 3408231) (lf 130855172161606) (lf 3408231) (lf 3408231)))) (node (node (node (lf 79791760605864921497911300) (lf 12214255623) (lf 7969930285327948841008) (lf 79791760605864921497911300)) (node (lf 26941055115281) (lf 8412535047308448284716) (lf 26941055115281) (lf 26941055115281)) (node (lf 8265082710607389065360) (lf 137998105485324) (lf 8265082710607389065360) (lf 8265082710607389065360)) (node (lf 8121147479) (lf 6493929530858903093260) (lf 8121147479) (lf 8121147479))) (node (node (lf 14026940553) (lf 112157300195339) (lf 14026940553) (lf 14026940553)) (node (lf 4362592311) (lf 7527136373262611120182) (lf 4362592311) (lf 4362592311)) (node (lf 136904298930391) (lf 138001058578458) (lf 136904298930391) (lf 136904298930391)) (node (lf 3195149) (lf 7674584206371291693076) (lf 3195149) (lf 3195149))) (node (node (lf 86322065875085) (lf 109961632350236) (lf 86322065875085) (lf 86322065875085)) (node (lf 98531217821735768226848774) (lf 14362034262) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 9445746397716005191888) (lf 1130534360165761072) (lf 9445746397716005191888) (lf 9445746397716005191888)) (node (lf 3227973) (lf 118757591285786) (lf 3227973) (lf 3227973))) (node (node (lf 1035927981061849222) (lf 1035922479140667432) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 59928551710733) (lf 109958277054536) (lf 59928551710733) (lf 59928551710733)) (node (lf 13355938164705535475786) (lf 104462731952136) (lf 13355938164705535475786) (lf 13355938164705535475786)) (node (lf 3252619) (lf 7010555471708161441828) (lf 3252619) (lf 3252619))))) (node (node (node (node (lf 1204363) (lf 3441023) (lf 828759099599880230) (lf 1204363)) (node (lf 33538393350187) (lf 900825483422728232) (lf 33538393350187) (lf 33538393350187)) (node (lf 8117504253868195217548) (lf 1026932871938129996) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 7449960495) (lf 7674593206973476683784) (lf 7449960495) (lf 7449960495))) (node (node (lf 81000834017446539126980612) (lf 15033491552) (lf 999913478834339920) (lf 81000834017446539126980612)) (node (lf 12282388643) (lf 864785693569187884) (lf 12282388643) (lf 12282388643)) (node (lf 103367511432038939215151126) (lf 1130511267736879112) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 17249018041) (lf 7969741114352389636108) (lf 17249018041) (lf 17249018041))) (node (node (lf 1220629) (lf 7114276875) (lf 1220629) (lf 1220629)) (node (lf 1153027620231119024) (lf 100062672355382) (lf 1153027620231119024) (lf 1153027620231119024)) (node (lf 6510321755) (lf 15972868206) (lf 6510321755) (lf 6510321755)) (node (lf 3277083) (lf 7969885233938512265236) (lf 3277083) (lf 3277083))) (node (node (lf 14966841503) (lf 7896107269240841109532) (lf 14966841503) (lf 14966841503)) (node (lf 44535120437257) (lf 900825484630753344) (lf 44535120437257) (lf 44535120437257)) (node (lf 13134568224772871192612) (lf 1130517868967493702) (lf 13134568224772871192612) (lf 13134568224772871192612)) (node (lf 3375445) (lf 111061815083046) (lf 3375445) (lf 3375445)))) (node (node (node (lf 4630683653) (lf 1035913685262712860) (lf 7969930279830390702118) (lf 4630683653)) (node (lf 1062946280693907596) (lf 112156226453544) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 14027448523) (lf 117654858416212) (lf 14027448523) (lf 14027448523)) (node (lf 1712305) (lf 972878683709308936) (lf 1712305) (lf 1712305))) (node (node (lf 647215) (lf 900825487650652224) (lf 7969903274725300846660) (lf 647215)) (node (lf 11437512784544503578662) (lf 94564040474668) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 9076798002144061571270) (lf 1130500272888872972) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 7986733119) (lf 7453340366678639755276) (lf 7986733119) (lf 7986733119))) (node (node (lf 819742003734659206) (lf 900805692213231644) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 15235375299) (lf 123158187999296) (lf 15235375299) (lf 15235375299)) (node (lf 6510338139) (lf 1130511269750145062) (lf 6510338139) (lf 6510338139)) (node (lf 3424553) (lf 6493992586751244533782) (lf 3424553) (lf 3424553))) (node (node (lf 15235080355) (lf 1008892084881096732) (lf 15235080355) (lf 15235080355)) (node (lf 13490495625) (lf 1026926274868363328) (lf 13490495625) (lf 13490495625)) (node (lf 13208400242012121219142) (lf 6272523563778688778248) (lf 13208400242012121219142) (lf 13208400242012121219142)) (node (lf 3375457) (lf 114361960628286) (lf 3375457) (lf 3375457)))) (node (node (node (lf 319495) (lf 123154362794024) (lf 909828291610361904) (lf 319495)) (node (lf 12819243183) (lf 126450683035688) (lf 12819243183) (lf 12819243183)) (node (lf 12396644407632502292496) (lf 117654858448982) (lf 12396644407632502292496) (lf 12396644407632502292496)) (node (lf 2056403) (lf 8781541966586139164680) (lf 2056403) (lf 2056403))) (node (node (lf 7600842271574581133446) (lf 1026930675263766600) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 9076653869361651925142) (lf 105565330604086) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 8120901719) (lf 1130500273559961622) (lf 8120901719) (lf 8120901719)) (node (lf 3260675) (lf 12349243412) (lf 3260675) (lf 3260675))) (node (node (lf 85232590831888008332066826) (lf 8412490002516081475612) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 918844288368394372) (lf 123158993305676) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 12986944728738600517712) (lf 1130534359763107882) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 3195187) (lf 7674755344256643710998) (lf 3195187) (lf 3195187))) (node (node (lf 1026915284114751620) (lf 1026906484061798428) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 113813212455107) (lf 109957203263560) (lf 113813212455107) (lf 113813212455107)) (node (lf 15504023753) (lf 828744803935240200) (lf 15504023753) (lf 15504023753)) (node (lf 3359083) (lf 130855440597066) (lf 3359083) (lf 3359083)))) (node (node (node (lf 109960357789828) (lf 100064618512438) (lf 891817192172601406) (lf 109960357789828)) (node (lf 11215908654132681342992) (lf 109962706092076) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 6107619411) (lf 138001863581764) (lf 6107619411) (lf 6107619411)) (node (lf 974903) (lf 90169349013516) (lf 974903) (lf 974903))) (node (node (lf 1543675923) (lf 9328869460) (lf 1543675923) (lf 1543675923)) (node (lf 106115691372719) (lf 900819986669961270) (lf 106115691372719) (lf 106115691372719)) (node (lf 123159866687688) (lf 1130517866014703642) (lf 123159866687688) (lf 123159866687688)) (node (lf 3211535) (lf 7969741118750436147220) (lf 3211535) (lf 3211535))) (node (node (lf 120956816408724) (lf 123155772080156) (lf 120956816408724) (lf 120956816408724)) (node (lf 118211393151171) (lf 15033172058) (lf 118211393151171) (lf 118211393151171)) (node (lf 1153045214564909264) (lf 138002669437008) (lf 1153045214564909264) (lf 1153045214564909264)) (node (lf 3260743) (lf 972878684917268506) (lf 3260743) (lf 3260743))) (node (node (lf 26940786663433) (lf 864791188308672552) (lf 26940786663433) (lf 26940786663433)) (node (lf 100344827939107644646129676) (lf 9150593976835685220424) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 1941613) (lf 114358336749576) (lf 1941613) (lf 1941613)) (node (lf 3449251) (lf 855785095276511268) (lf 3449251) (lf 3449251)))))))
set_option maxRecDepth 524288 in
private def p36014 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x10dc21d92379a8644f46a051eb80ba03048f58136a46b03a40728c95235232e2919c0db061948c6049913d07ca330c2048d9ea45f03a4648522d831233ba8f7c74723de09f2915c21d196d48a66a185bb1b3947c68f8809e8def202437b5197a32e09f287cc6530d5a43e43f947458e8a0842913c6c70d5a43e440c5225a1ca1f22911cd9f243a36c2910c04d015d487e40487468eb71d6c39a521d889a47fa90dcd43194a48240749138a4331bf440386f4a42f1acc0218045030546be21f91aea3cb10dc21d8d9c8dcb1e0c06086e50e0d1b8e39887390dae1b8c376878123c9485636e92138e020302908c0c10dfa1c0436b86dd0dda1df48f2d1e500ed483e3fb877ca41b017c0308d40a417068c10c5209835207a2903c5bb065a0de28d7c08d235d481635786610caa0b841928304a4070cb424d8378a403017c0f3919d034635341328218a3ff12ec2ab51fd886e10ec8fdcd6d227a35a28fcd13d1b45358607e8103236a33ca3c6cd210f1a358468751f7808e444a8fac0ed086209fa8f9c42904fd47c637b91ef90121d5a8f1c04500f135868e4919f04d2019c163830d03e6033406d819f032e00a40d983e91a1a342468b91e3043a088465b478d84d2019c3c681b31ac2343a8f6c7f70e1947ae386875b8fee1c0213fc0c10e0a09fc371875aa3d3479c680819119a9479e0c4818d19d547960028374a3c317cc67351df810e0224679470b900e1c2a3c6c78d04d2019c33091df03e5476624d81369ac30b1c0f9478d8d6209a404691d5047a348400a802923b2358406380db030e067c05980af07d20fac0b68d09004a46d400a86b104d2475411e80670112478468291e519ea35d46b68103087a14442f983db0f1a057a8f2c201043a478c03c8ca4a3c717cc5698cef23bb144468e4d6184d2019c18682c723ba01e46948d610402326a8f0c6b104d2475411e91e1061a0b1c16b8ce0a3c300948da802901b6067c0cd83e919be336466a8ce719d608742f9851115a54766690866123b2477e16382aaa3bb1abc0639180a3b7186c50c49f793f2186c4fb51d9805209a404691d5061a036c1f48d091a2e475e2f98a1aa3ab06ec10c51d386320b1c18251d18492017c06091990e020c3c36e83050e6a0ad40f351cf84d20b828e6c27b226e079a8e5c8070e614726358823f0486024413291c4a38f090c8e2c1b50431131e1f5913d081a10246d28d9b1b6601842168329072247046dc84490aa6155c2ac8493098d470e4038778a38310b4030818d01821bf438086d70dba1e643be845b0a7a0dca8dfc8090dfd1e3638f87eb0f1946b68d68704a3071abc8c151bd811e059a8ddc6af060a0c3412f8324a373198432a806500ce0b848c751b7818e0a4a8dac19722f946ce085813ea3631fac39b470990121c228cfc091233d46be20483e4a24b024c89251ad83ce46ae3718738a353010c03c51a7903a469640787e0a3470b2409f51a18e7203043718704a33f099410a519b811e466a8cec1a903cd466e089816aa33309ec8cbc0c10eaa201c37e5195809602ba8c9c439086a46466d2913d1b59463e06980d50619463606380c90619462e0338269231306cc0f9518780c601fa8c2c06704d206cc0fa5183819203d48c0c325061145fe33986c521ce43721ddc049077545f6047816aa1d319cc87443078cbe19541c38389089a130a182c30701b20c128bdc26d0c5245e606d8308a2ef06f40df8668a2eb122c3d386970dd31ba440151738a5615828b8c67521b91bae3fc86eb103245be33986c68dcf1ff4373876f06211a06340836f093945b614c82aca2d71a1c17486a4a2d31aac1895167836e00aa3b5c76b0dd620648b2c67f0d8d458e3b5876190361d828b0c55f22bf1e8440787c0a2bb0e041a0515b8c1e1aea3d1c7ff0f451ec63d8881b0e451c5e3748716a2b3206c3d85157893a45563cf87ab90361eaa8a9c2910512037a8a8c62b0d75453e01280270b2d127e09a849ea29b098c109514ba1ba157c8a4c7fd0ffe1f0a8a3c66f099e11ec24451458026009c1af514384ca084a8a0c06301ea01e289fc063078e01fa1f0c33707c144f60498447066e0fa289dc5c70cd144e613e91378e62201c3aa51358efe44ce3f5870ea2630e1c897c5c70ba219a2896c0d101ae00aa895c6ad0f9a1ffc40841b7836e06e4334512980d2111c1c25127812632ac892c44907d1448e3518506a243114406f511f8222121288ec5330845446e32b86630985117e215845e8ac714fc2b1511980c601e288bc10b025544562998426a227018c1e2807ca223185c35d510f80c603d403e510d80c6442e1df807c898f0dcc22d8779100e1e621f0c093088e0f82260c4c70cb21302884c6af0d6616022b8c5710ad61aea882cca50a2232aa2a8c093066244121d4c44100d20ea419783868a9b154406d854ca20f018c22083b3070d0eee03180f7077601ea882c403087e0f82881c4810906199c87f82aaa2031ab4188880d101e1db287fc1dd03aa00aa87ec65f21f714dc35d50f99036202a87bc66b0d2a167487ac7fb0f97203c3e550f38d5a1d4c3f88812a1e3185c877c5330d7543b633381290559046e088811b02fd43ae33586730bb61864874c6950d8a439e3fc90e590362062871c66b0cee137c34b50e18cd619e434b50df83c6080a86ec66b0d25) (ReplayFast.packedGroup 6 0x49de92286f8a4eb019c8c4527384be0c22938d18f04061d04400518f8cd6463a937c2ef04ea0c5a4adc25b04311a5e38286fb018210bc21a843924a2345a0b5c69702d60b9c4ad526d8fd61d2a8ead17d021a460c882495b99de460c34b86610caa256c16f5105a20a335a0b5ccef23061a5c330865502d60b7c170819704d20c220b5ccef0d2e286c8c1926d2306023c33086550d62343466b8149199e468c8c0810d05ca05ac12e80c723aa0a4c1548240a4db080466b8d05029249ae1548ccea46f018c91b52698e9a1ef437d526781e208d41495221811a03c411a9220a4cb1ff43b75263838e0ac292fc1bb04c6086292cc74d001a1ef43704ce199d61b046764cd584ba07ca666c69518f31ab43fd880f10191d063f8874096f7011c15848b18026010c0c281689113335c0a68c908f67031c06991e28d2f222491a8b4505ea2e1445892590d2e33545bd810b027e06743d98d0096f71a5c6668b730d6605fc5bd47b38d8214fc68187b317192dee09089848f671acc35787b306451a5e8c19259170a222491a8b4505ea1acc3578697021a45f4191819919d61b0429f8ced171a1ece319857c8d2f460c5788a1b16e6497c0f18b9724b233845c2852108fa31e4578867f111248d45a286550cbe0bac5cd84eb0d2e1fec40787b30a2e14ec360854319da2dec930c5cd0991497e8c192591162222491a8b4505ea19843578cdb05624624191525991122bc415c867f11622e1491a8b4505ea1abc190832305d62e6c92c811f16e645d6335847d09d614848ba46e98dd21e9a92cc6610562341c8c4c25d2311495e8a4856094d70c64182488994d62224688918d19de460c8d191b5002601e466b9105192148ee33082b0a31f19cc34a4a6ba4ae48ec68892590552463c5358ceea4b3198492c82b0a4bb207492dc80f0f6529ae8c18319032e46d48c6830d002609b403c8cd7026644145358c98a4b333bc8d18d10a477198491d8d78a4af0c1468847fd8ffe1ff2925c705018133de08f82ac99c333848c18cf6a48f19ac339869708fa14843fd848b0f43203c3d0523b855a468c67b523781ea478a91ac2f715e1481635786b123e711ac32151d98cfa1504363519b811e085c10a802501b245f28c1c19523354606047810d02ee05a2882c149199d34a6012801303be0ac203fc07f13cd256e8d182ac84e733cc2f98cfc80ff09c4139878d00fe34ec0fd81ff1a52326c4ad8d61818e460a4adc2710d5e1ac48fb864284f34414647427384e609b403f86af04e24602139c26d00fe467c13886550d5e197c06d8187032e066c0cf862923be0c9490285d7060a132415a895b1af6360c13989f30a8627c2139c43904e609e46708cf709362a6608191ea92b72a6c54c85431b0509fe12382491a6d059e02e8d5d1aaa35840c891d880ff09c40b3924104da279c8f9895b04fe0b1c03f8c9504020aa4691407f808a01fa13fc16704e249048f9826d243648b48cf91df060a0c3418780db033e18a42e78cdb1a6e48d46a4805d048e09fc21c8435246d256e136921b0d66195432f817f1a0e019c163918d061a07e40f980cd033e175c00a84c9015e27dc4ae894f12b604d42a18ceaa437066c164830ca3e709c4920826d032e48ea8d1c10d2369465606380cd232927de6678cef02de32d20b3c9f702ce09b4138924700ff018c03c807f0196178c314513980ca066c8d149f7a33e486c8da91df02ce48bc4fb8d09227207fc64851d1a3e618a289cc26d0492017c0d491d1085218a42db91392411486e0b3826d245e27dc12481e100be467c330865f003e009c92b80db033618a41f485b7032e477c08e82a9249634244f989f9232e0f4c90d525782ce09b491d49f782ce09b40c3923a82cf494c4fb9257030e45f40868013011e059c03186b3247a061292bc063030e495c00991a32459495e031922d0592463403c49f7951e494c0c38d21233e34244fb922d011e495c06e923ba4760c32916d22d19ad27de690919f24a634242f9818703c2197432a82c923360c3406e9259031a34746488557097607fc4fb525983c2197432a8c8f19fa07fc89e89f78bb627da92bc24903c2017c32e86550be6495c0ff89f70b6e176c89e921aa4af061c6468ca503120fa4647802722f9188602f87030e6e030431081eea4a709c4535522b818246fc3a34d259a4a48ac65d523b85ce0c228fac6b10d5e1154321513f808e44fa8edc06301ee0f1404046dd9aae44f46aa46d780be093406087010dba1cd437e86d70eaa48ea535d2411a421e3432e865523ea48bc64881ff24a6345c89e85db1a2a16ec8ed8a6aa4a7017c126808b086e030437e87010dae1b743aa873524a6342492ac09104ca085410c821b03464742929c05f049a48ee91d919ca4a30f9491883eb005e0272927c75b233949363fb8734a49707ec0ff8c929a4b089c1108d24a493004c8be51f580c6017c126924700f2031c06480ef01ee0c248e48cb51a320c3c8cf808523ea088468452478d66004c0218047008a46d48e48cb5030234146678cef02de089c0fd8936a3af066c164918d061a033c06e826523ae3422922c7f70de1475e032813f0026009c03c83e91922345c0ff91d6a487329489e8ca0a46b03840748c9500c648d2920c78d1a0d48fe2f98d42a47b03bc03c523b856a0c141878280a473)) (q (ReplayFast.packedGroup 6 0x4b3617990f8a5970944004800b02c60f541085293a5263432957c6c11ae94a4e3109293255d484602d9210a55f4abc31092810f1a1b8434b91df030e016c3578d21253e03043808d0906461fdc5a2877d0be64b2a957cd2100b61a5c310878d25021b848ef8187255e34242f9929f01821c043fb877d25974a7c06d80cd00b6186c68b913d07d23454193833106ea0e5468952afa3be4abc68452c98d823572957c187255e1d1c40486ff253e0302963d13d1b554abe107827514354aa624d91eaa3cb47946d284331b594a668d78d889a034a4c31046e1a57a092c6a846219a0e1b8468e869719de4a6431080db01b2340431485b7030e016c04392af258e1cdc21a843925514b1e07480eb1a1a18cc68c52af81b203340d181a9258d4ab62e68d68a533340430c81ff25323432944c39908c11886680862103364a2412a82490c62358a944cd010c42066c69e824b25113406310819b1a0248be917825704b234f2917cd4b04aa3642680cd011a41468601981ca9a03468437092ad1a92340421b843b23f347e46d54d01a45e35740d486971a02021c0c380db019a016c06086ff0e0220243fb87470efa08442f98dab227a0fa46d18327066216ec9578d98a45f1a5c6808087030e036c06c80d3019a016c10c8029034606d41f48d331b5607f401984370e6e03042db85bb0dfa368c403922ea577086c13e522f8dda48ba956c62103361b0468842bb8b764aba15bc2bb056e43e2950c5f317094686370869701b203a407180eb19de34746908d0d196a346494191af1a121d9668b85f30a222e1239bd1a103d118863108cd68dc318840ce8cd68c43061c02d8d070e6e1b8412a82b90c424ab439a87f70eca0bf294fc43708764aa2935d13703d9188634b8cef03fa07fc15c8255030e036c06c805b010e343494f92a103520bf43b287670fee1fac39a862103de464c69046e18dc23442905c5f31aa144de89b82808dc34b1468e87371a0e1a5c677926b0dc2482c124824f1a1a3424146919ea4171a5c6778087030e036c06c80cd00b6343c18c8d0d01d24aec69086290b6e0a043ac87f70e6a07a4904920aa58f086468452bb9a1a10f492a86d71a111cde34b8737258a4aec67752c5833e344295dc7371a0e4aec935c1ff03fa343c9358d0ca5771cdc68e830f0dc23442917c387071e01da8d8c80f0e0b1fd432946e18206341c06c805b0d661ac418282b52362345c28886e10492093c12b8d0d1a1234849418cb50c66346421183f3147d1b8602d81032362345c2888435010e04b40c380db01a601ac95687390f7a1c1437087110e42030409b815f245e03ac03688890926126c0b68d191a2a49e41d781a5070a0c9c00651b1830e036c06c80cd227a0fa468a80290936086409b8d090e1e093c8d8919c8e6f0c3c683812d0d2e198432a82f505720b945749235257633bc39b89fd010e09540c380c701b2016c0ff81fd1aea34cc149927d24ce18c410d863f1aba33246dc8db10352038c218922b04151cde15c8255025a01ac39b8888a58706a495fc21b04151cde0818087030e016c95f8d15258634642b6854d092604dc38787eb0e6e4ab40ff863f1a194b0e0c3805b01d60e6421680c123d61bf424988070a9a1e64960c55908c14afe043818700b644f42538d170a9a0f4c1e885590ada346407580c10dfa1c0440387f70f321cd422d807525594aee15c8ae904aa04b434b80db01b2195432f853b25761b042a18d0315ce498431452bb95d2040c043853b025a061c32a865f0a8a14fc2a191eb15d62b9c26184f500e62b8295bc2f715cd4ac617b8ae8a4f7124c2ac854ca32716dc3144ccf9abe49f469a46978d2e341c94092b72306464c667518381123422667d2811a12065c8c18187019a016c958927b1a1e344495d8ccf04a200bc08680c102d21bf40b688070dea026c11282a91a094ac6035922f01c64ac468652bd84a2091c6b152bb996a460466752b182ae05ac0758d19196a46bc9588d16a5730aa419052b7833234722ebc5d70c514ad62f98daaa32710f49499192a56709646af52b18be618cc69052af872a0dd294ec5b703e94a4e06d80d92523173c314469780d64a7434b922f1a191a5e94e869703fe343234bd2930332460c0c380db019a016c948825524f6333c68e9181021a32d40b4808502da4ab439c87bd0d2d4ab606c80cd233a079c905d20b1a114aae21e91928eb71d6c0f652a99a2e4a9e89e8d14a53b4a7494852a58d82357a951c7eb0ecd4a86684927d1a094a7e075863f1a314a760cc929b9a3a1b0494cc6311a414a4e949918319ad4a5e06086fd100e1d541405295861e086c1495293832e0ae46885291832e344268dcd1b1a1d46fe00680c1237e1b62945c10b055947163de874c9a4f349c6a680912389346e68381ff1a363432935d26b1a0929ae1648a6aa4d7344412f921b0552441268dcd0703fa01d435986b124d6047c0a7927b1a3634148c1817f244232d44fb8977077a0f04689842725163462935d26b252149f60da927ca523341c0fe8d04a51f201c3cc8460a51b01940ce84ab02814a2e1fc89788eef1fdc3bb52898c6234e2943c10b22714a163b48782a50702341178214a433486406052818122497a93fd265062d49f6048822d042d49ee0a48cd69113222468d527981c6343468292211969) (q (ReplayFast.packedGroup 6 0x1d1c39a827d0422079c302821f0b120ada8e0c62f253202e435986af0d624bb48e08629248a024c89e83e507d200a400e80170662037c21380a501e215f42ee85e303be49e49708399072a3652970c53f16a1470694c85110d661954357865f089e112c6ce91c109924b8424d853f0afa2de2976c511031a021c05c92ed0c524bbc04983e519ea0fa41f58d591aa21b7400e83270612454c6588d4d0b9e09fa977c0b91b12369c6ab830901d610bc048925f042a350c1468d6d03fe4952976c44b1a2d4a663179298a53b024c236c3e9003a11b267fc0910432006c67f52998d2e0944978869704a24bb4288818d010e016c9708da7020603ac21780c10dfa1bfc380880710121fdc3cc871b0e8e1df439a815d253218a42db92ef1b3a175c6a182b9035207ba94ccda7085e03ac06880d70196113c6ce8399253a4a6410546978a22345c34b8093089600741f452ed8a2202e403292ed088a345c236c09308da0f9267fc6b10122085410c80df036a33fa976c0650d2e094497692f1812644f422583e507d20fac1938d1519623462976c511031a021c02d8da701d610bc06086fd0e02201c3fb87990efa4bb431485b725de17346ce52ef885e03ac02d839908c214f41bb52ed810e14446d380eb031a016c21780c10e021fdc3be86ff10121d1c38d86fd100e1e6403280b901a2032c2278d9d07324a74105929902ba03f4004837325d7124c0a0529d80b6068c00581a906ea4a746a1529982da1acc358821b253202bc05a804f08394a666d3842f198a026429f845a8d2f144468b8cf50d2e1b72949c01d01bd49e696d8d2d1ad2496610e807ea48b144468b51c19b1209b48e051ada35a0302236c46d01bd470690d8d7c99ff03cc1214cf58122099c10c802908960fa234bc62f0a2202e435986b11a2e024c22583e507d20fac01483270662109c04a86971962188413382189963021c075839923811a5e122824b01be08640788d4c82d703040fe803302731c04922807681731a5c09c80e901c603ac05c8cf5196233fc8d7863302d536be2eb8d690c66367a6c8cdb9093633b2689ccc9235e36c2680cccb235e36ca3b2cd8f1b16330428892988c43357465d8d590a2246bc6ab40b9827203a43108d0d19f204e40718cb501d634648d78d170c424a046848d011a4217cc05c832b170a344c1e7841316c902e609c80e3196a03ac68c91af1a2e18849408d091a0234842f980e91a1a02e434b91df01a61acc33086550eca34740ce8cd70206364493c8d051b5e05fa6c8c05b0066069c92c82108273188434b80db01b204e46c88cfb227a175c0b551e1a5d633b26c8cd0123c236448cacb850c3a34826c8d1951a02036406d862102724a4c0cf8d91033a478434b928123be061c02d80c10dfe202438d87470f12348468a913d25d24bae0818162a5d3338c67392cb07b94b9e8e98d4ea52734043109293027247849408cf9231234846888d15170a44f495ac6c1256946268c48d508e0f1c1c06052e58d8236aa970cceb0a22339a96ecda50d82368a8f0c1390c42036c06c92e1033e36448f092dd0bae4b8a962cced086e339a6c8d2c504a2094c6c385d71b214b169408d511aaa175c95951e1a58a4b840ce81390d2e188494091df030e036c06c805b01821bfc404871b0e8e4b9489e85d7232a057400381030422478467652e599ca040c0ae52c5a58a3404971d29f1a414b16970819f0c424a0468092c525a34acc96852c5a5c234040b681390d2e188494091df030e031c066805b01821bfc404871b0e8e1e248ca8d15227a34849628d17259617cc1ec820f07d6026410d80b519694b8668e851125ba44f468b52dd8272345296dcd871b1e44f42888d88a5a71b742888d5ca5a335441298d90a5930fa496983311b0904e609c92930c4233e68e98d0e827334449688d010d2e188494091df030e016c95980c1027233e2670d1df02c6040c6705189a592357a6d7d18905520b7a67cd2d11a02188434b80db01b2034c066816b07d24b4c1988cf8827318849408d0902724b7434b86212502477c968818700b6340495980c10e061fac3b386ff10121d1c38d9293018e036406986b30d5e057400480070206082c10d92db071e0e6c1cc8daf19d24b640ce85e125bf15f428352bf87d60f928cac621220b4a0468441398c424a0434b91df1a024acc968818700b6030437f88090e8e4a4c38087f70efa4b7409c92e102da4b7c0ce91050d2e188494091df196a34246829195034e4afa970cd091a0a069c112820aa5bf18849408d0125664b44949869723be061c06d80c701b2034c0668d211a12347494a87651a260cc41f4413982da188417a869701b2034c066805b0d66198432a86af036648840fa81f313ee16dc02885e30bc20aa416f819d027a04e42be850500560c9c1ba839b073236ba96ec63f25254b6e34b86212502477c968818700b6340495980c10e061fac3b387010fee1df494980c701b2034c1ba85b725b307e414982b5061e0bf294ac05b01821c0c3f587670e021fdc3be86ff10121d1c1ca832906ea16dc0fa81f903460ad4105929505f94b5e00a81f484e7126c673416b8c424a0434b816b04e6340a96accc5199614441eec5f307b94ace12892b2a5a71c043fb877d064e00a402d8395253a0dd2968cd0108763482967d1d31b05) (ReplayFast.packedGroup 6 0x1df439a8d13243635546cc82672325486e22885570926062c043921d242a34dc1e78cdca42b099c2e686289b33016c6a08d551ad20244133821903fe068c0f44d13817211442ab84930aa6016c68b832d06f20dcc2db839b073218a41338ceb9ab215b46ad43cf82060ae48f543539b720f3c129843b010e016c0d483530b76366439b4cbf99d6021c0c58cbe99d7038c0758d12997f36e4129913d1b4610ec049805b01821bf440386f5197e35d48fa8db1235e10fc34b8cc8997f44f465f8db91b4610ec129805b01821bf440387010fee1df439a8ceb00ce1bfc40487470f3202e412e84c71b6248548e085b703ea068c30d8210a42b024c19383e724230fac22e4ceb9b72094c6d1843b0172016c32e86551a92176c0d485bb03de22ac1bb82b50572124c0a28cea9b3307fc6ba4cbfa27a368c1ca83991b3215446d84cb19a9236e432e86551b46176c3b2c5bb172d143e12d9282879f3524967878c849b093468e43538172097c65f830885774bd404d83cf056f056c006424d856e02e4922824d0576143c1a980e301d61d9413487750f190d4e12682b7248a0aec2878d2104a6024c955818d010e016c06086fd0e02201c3fb86f50f321df4908878d1ac64b6c1a98d8b19621d9234bc2210d2d484615b92ab010e063412692450576143c690825300b6030438087f70efa1bf440387990172097426392111a4b362c8e98d7e8a1f0634043850f04ba4bf4287825d2429143e69282510a1e485636092ab04a2016c06087010fee1df437e88070f321bd489e8da51aee0d4c0498d011b6632c6110843f0d2f4afc97a450f8d8202e426392ab00b6030438087f70efa1bf44038799227a36941a98db28a1700cc03b42bba48a0adc2858cb1057603a407180eb0eca097c34b42bb856e4914126850b1962348404980dd07d20cc41938245227a4aac0c6808700b6030438087f70efa0aec12f92150a1e16ec92042bb856e348402d92db1a7a0aec6c24cb1812603741f48331064e091489e92ab031a021c02d8cb10182349607180eb0d823402658c6c10e021fdc3be92ab00b636946cd83950a860dca285d2450172142c07480eb0d2e1dd62638d188a17093415b850b1a42094c922913d25560634043805b01821bf438088070fee1e6469292150e6a1df405c83530eea32c290acd211b0e35049788d689a4b0adc9558087031a09342858d2104a6016c06087010fee1cd43be86fd100e1e64922913d0172131c6929211a27a02e41a98d3b9b0e0c2418c8d7a9a4b32c46cf46219a7a188418444c78126131a658c2530172016c6a28d8b035216ec18682b503dd142e15b9245049a063404386c10a151dd621f929c8a17142c07180eb1a01142e6a581a904a244f404992ab00b6030437e86ff0e02201c40487f70dda1e643a3877d0416142c6bb92f904420cc4665840d07cd142e89e8da501264aac05c83531b66131e21f80f925260fa21a9c05b0732024c2a1853f06e6116c19383eb07cd093688282b706a6348492280932556063404384c7049a0374122826504b60fa496d8d3d1ac60cc42dd80e903fe49e46c2424d898e0adc690924501724bdc285922f049a095c1848d390c430c6469d450b8126086401483e707d60fa421f81b5042a086c89e92ab031a021c02d86af0d62030437e88070dea4bd490892830c85131e1a99245227a0adc955818d010e016c6af8d371aa2095c28592f7242a131a285c2b71abe34dc12b83531aa24b4c922809301ba097c1f283e907d60c9c1988cb10a15131e38680b9061a0ad40b38cdd2436353a1a9d24501260adc955818d010e016c35884c701ba09141f283e907d600a400b832706624a94940825d25a6354c6a68cb1006a0e5407486210182025437e823f100e1bd43ba809f06a634942cc81dea54b491426380dd048a4a9412d92fb25fb03a407586978d2e46bc6b752fb856e491489e809307d20cc4955818d010e016c06086fd100e1bb436092f980b6352c6d28d771b3607fc01a839500ed4a9615b92a4898f491415b92f7098e4a0495252f7812602e407080e901c603ac31082190036037c21f8d6f2506331a263c2b705ea48bc92292ab031a021c02d80c10dfa201c37a86c1098d4bd6017809ea423331c65c8cc3196e0e642dd81fd2421131e04980870172357c10a8219043600a40da83e71a6a0fac2638033013e332a979c49302894bc60ff86d6a5df016c8ce81ff1afa0c646b652ed8d8236b2236c093089611b2970c1ff1a650ade15b8d1c9acf10ac02d832d1acd470602d8d6787320dd2699d137233932fe18c8d8282d7016c92f82191a9206d412a816b1a650ade31782b68a1f016c21c92150a1d1a5e07480e3197d143e02d877d0e6a0dd41ca8d3f1ace06a40ff81e88a1714440c6808700b618846a686dd1a6e354c071802f087207fc976421f843e43e215bd1c104da091406e80cf0a220adc96d8d891b160f941f483eb064e32c215bd1c104d6098412280dd019e142c2878511031a021c02d8697056e44f41f283e907d60c9c19892e11a8a35bc6cf8d9503fe03a421c803525db0e5409cc13901814b860c6808700b603ac2178cb10182364c37e839f2533201c3cc845ca4f30e549084c8383fe1cda15bc05b1906369c6b68d4301d610bc0d481ff01821cdc37e86ff0e02201c40487f70eaa)))) (q (q (ReplayFast.packedGroup 6 0x36520d8c24d017206c4214855708be0f346ce921d094e3404673451384d6175a1e6c24d0362117c05c84290aa610dc21583cd07a62d942898d4708d636ca6a3c26b1a8d144e05c82f50cc219546ad863123ca144c6a5921d05720b945784d5b85ea02e433086550d5e345490e82e5246a0c8c5a24d478c5211ac2e68d9e88bf0da4219842d248a47920d8c1ed04a2062c12680870172016c06086ff10121c6c3a387890362117c0d78d9d243a11346738557094e34060a68da888bf06c40f68251049a02e42868557092631dc949830708be0f3c6ce921d19cd31de05c850d0aae369428984a7029a36da22fc24d017214342a985590aae124c0f68251010e062c02d80c10dfe20243a386fd100e1e6429d8307035208441e883cf0a26117c31786bda44633a22dec05b0b6e1cdc0ff92ac8a27369490e8cec879f062c04383ce8a1b11342288da48a170e6c1cc8da90ada369a0d8c1ed04a2021c0c5805b01821bfc404871b0e8e1e242858d17035f09440c580870a26143496585f307b2084445a820f07d6182c00381a7036206bc10d86bd02ba05b4179809921f231dc63d804d016d142e12685bd0a1636b422892928a1707b412880870316016c06087010fee1df437f88090e8e1c6c12680b92596356c06e826b0aae154c249837307360e6428545bd9a8e07b412880870316016c06087010fee1cd437f88090e8e093429d8d011a8635b40d481ff0422082c90486050b1217dc2de87e18fc2203c8f8c81d0d8534060f68251010e062c02d80c10e021fdc3be86ff10121d1c38d86fd100e1e6410482f5049a4b2c6808ceb04de18bc68c4d4783da0944043818b00b6030437e88070f32093405c8d4704ba356c6d684510c5e154c6d385592511356e03381ed04a2021c0c5805b01821c043fb877d0dfe20243a3871b0dfa201c3cc824d01724b2c67583991ace09f41b985b707d60f441f9849325ae22d410785570436032c22880b31995351e6a386311b59351e0f68251010e062c02d80c10e021fdc3be86ff10121d1c38d86fd100e1e6412680b9259634042368ceb0aae154c13084931b660dcc2b68d3f873636da680c0b900b60e6413e837307a2124c1088557035211446a54ceb8172016c23685570aa6124c1b98379073616dc314850b9b6615b46db446d888611446d9427d80b60e641b9927b08b507b60c5824d010e07b41e58093227a11241f283e907d600a4198846d1a12497c67a8219042e096c10d850b232235046b48d93086207fc01a923123e209f2285d13d087610b46cd8d0125f200d493b809e88db02e422485570926024c1f48331064e0074014913d05ea016c236925f19ea0864917825b01821bf438088070fee1bb43be92f90a164bcc6a0450b80b60dcc1bc83950b7634fa236c0b90892154c2ac809307d20cc419383e507d60f2c02d86dd1aa6142c1ca87790efa201c3fb87990e02116c0608d59048a11b495941eda5a607b421b8d1683db4b4c12c818b049a021c05c805b01821bf438088070fee1e643be81ed2502355c15d8d55243a113466e8557094e05346ad42bba5020cb415d850b8172016c2ab855309260dcc1cd839919d50aee196928100b6110c6ac8399056f0dcc24992c10a9907b696982590316093496782b703da09340c5808705760c1e05c8d41243a113466d8557094e05346a342bb8122096402d80c10dfa201c3aa80b90576035406e855725e6487425392f703fe0c1c95d8216860f1c043fb87350dfa201c376805b0052068c0da81e903ce16dc15c830719b20e3c28552f79ae6053466f52f381221c043fb87350dfa201c3aa82590172016c6b481ff04fa086c10b80250346079c15a82b9027e339213ec25904f90aee04880b90d661abc10a82190436068c0da82bb089a155c2a98cff2343129c2c042bb8dfa201c3948d691a5a07fc8d041ed81220964043818b00b6030438087f70e6a1df405c83690576350c9148d6d03fe07a40f681a300160ad415c821906f2339c06a92f28577021c02d80c10e021fdc3be80b9065a0aec69c8c8301ba155c2a9849306e60e6c1cc92f19a8e15b46a24c8381221bf44038729042a086410d81a3036a348c019820103950aee196809100b6030438087f70efa02e42dd8d6706f2124c2ab80dd088608646b781a319050ade048808700b6030412680b904b649f428782150432086c00d81a3056e32dc15d8d9c996f1acc357844d0aae154c06f84a701f2160215dc6ff10121b6437e88070dea021c02d8d2d198600cc15d42b7810e016c06086ff10121b6437e88070dea32dc0198d2f1a8632e419682b69a5f016c2dd81fd0e6d32de37f88090db21bf440386f5010e016c6978cb7065a00bc15bc2b701354b3e12c80870316016c06087010fee1df405c8d571a6e4bc46aa921d089a4b3c66e52f18172016c19685bb06f2359c2498d5925b7110c2ab52d3849a344c69052cf8aae040c15c92bf892647aa952c4430ada154a667c7010fee1cd46af809124be352c17a922f0172016c667825b03fa069410c81e70036009415a82b9027e33b2689c4511a264a4e13592909a2702e422885570c62486c6899279243a129c90a92839ab6053466e5279a4f23674215862f1b3d49e6219842d248b18bc6d3521b8496095469c4d13817218c4228818b010e016c06087010fee) (ReplayFast.packedGroup 6 0xdcc36bc00902c51b5602d87010fee1df40ad83728b73035c126c1410316021c07e816282b70cb468b409d817209340ad809d01c203a407180eb1a22343465a825f0612023468c83190886491204ec5b90dae027436a826925221e3204ec6d70eba027412680b90b72154c2ab806b04ba1b5418682d70f0615b444447838d661abc8d08d9e8daf1d7404e824d017216e42a985570a7601ac3c186d510321b5c2b68a991a8f48744444a998caa197c6a08d69098a475c6bd46d7810e02e46a28d6f1b3e1af40ff913d0312369c21b86d724aa356240cc6d5013a093405c85b90aae198432a825f06120c3418c82e1097634523c1c75d013a16e469086310daa1e0c6a28d6f04921d123c1c62f1a411d762dc875d25261e0c3c686d48f07056c2dc824d0172155c2a9809d0eba4a4c69084312502115424980870d661abc12e86d5061a0ad416b8d250b02129c6aa8ce504a62a623aec455049a02e42dc86af0d621d7436a86430aa6155c35986610caa1abc12f8309061a160418c84ab05c11d7604e85b90c621d7412286290b9a4ab41248d408ebb16e4318809d0daa1d1605c805b04da0c241868629061e0ad42db85cd255a35040ff926a8dab027412680b90b72155c0ad83e99b0e48742538ce3029a363204ec5b902b602741f492930f1a34421f4c09d06d2197432a83e91a42176c6868d070b7607fc50c46938d5e1ac432143e98d26027412680b90b72154c0ad87830eba10cc36a839b072a142c3a2809307d209b4198929d1b291e0e3178d45049235ba3aec693013a093405c85b90aae124c2a9815b00b61b541cd874504da0c24314830f0b6e18bc40c8d451ade0de40ff878305021da43ae4819864e0cb493d8da68e8b362c2b68d8c8dab1a4c04e85b902b6343436a826d1a211b5631485e30c5e28340ff8d448d27027412680b90b72154c2ac85570926056c8fa8159873210b402d815904da18841b98327065a49ec6c4409d86d2093405c85b90aa6155c0ad808700b6195432f809d08be097434986d51a4247943ba82531a4a030440c8d890e8a369a40cc5f3103134960ab922d1a22340616b830c90330cb412e8067092602e402d86ff0e0220243fb87890efa0f641b9837907d60e3c1ca85b703ea005401080291a8e03e41af8d948eeb4a042a985570caa197c6ac8d510e8b15b418682d709891b563198d248d27027405c824d0b72154c22f8d1700b616e412680b90aae124c2a98559073210b43494159885a18a42db8744813b056c05c8819013a345c688825f0ee902762dc86311a4210ec04380b9103249dc02d824d1afa1df43fb8701018205643bc88070dea055c35983cb1a021b5404a802f013a0f440c089849afb10ec1b480b90aae124c2a9805b1afa0c9c196927b2452142c1bb527b81260fa293bc24504a6095c91783091a6e351418c809101f249168dc80de9afb10ec05c85570926154c02d837306f20e6c2dd92f0903318c469088191a7716ec683481980b616e412680b90aae124c2a985590c6234841cc843b0e8b18841bb4693865a0dcc310d28f0ef116e612686af0d62110c2288643017203740ad824d089a34ec126845108861abc3588643017203740ad824d088616e46c58309063235fa2dcc24d08a2110c35786b10c86056c12684490c4216e46c491d31af916e6310815b049a1144690924504a60e6421480dd01ae14ec043805b065a17cc5ab9277172e16e42f485ed172607d45cd866d034645bc108874510321d24403881b0fee1e643fc877d08c21a4c26b8372a4ef0e642f18b568c43056c12692450892037405c86211b120c2418c8d7c8c4309342288655089a19742ed815b1a42037405c85f3172e16ec3105245849a114422186af0d62190c0ad924525024b9c6a8524582b609342288d210892113422180dd01a202e432e86550bb6491436a92518d661ac404a83f3084606c2922cd571b120854146830883632d9430d8b6282b7093405c86610caa0bd40ad80e101d2038c0758d0d0daa32d404681b11ab6351c9188d171a2a341c90e863105ca43e666b8d211b530ae46cbc5f315e1356e221844d1b3d06c60ad80e301d632d404680e91a1a1b5407080b90362351c68091af1a31351e033825d01bd06c61268449036134061b4865d0caa18c42ed8d171a42341c398c5f30ec91b56684850f196906c60ad80eb01c603a4126844308da369c6b78cc70a1e35642f98071143506be38d87470f1206ba0adc1b102b64a9a0f6c431252646420adc15b049a06c422481ed087610b46909293079b024c22483e906620c9c013801d0172154c1f2863108d60f322ebc39b072a365a1e6c251010e02e402d8d451ade36540d481ff006a0e5403b86ed100e1b54398800d233a040c15a813f19d1056e12680b9036211242a985590aae124c04983e906620c9c1f283eb227a07b4128818b010e016c06086fd0e02201c3fb86f50f321df41e68d93006a056c183845f1ad2175c9188221013d175e1cf845a88bf024c1f48331003a0f94358825d098e037c078911482b706c4049824d08920fa4198913d0172154c1f283eb064e155c24981ed04a2021c0c5805b01821bf440387990e021fdc3be83cd1b2600d437f88090db21bd42ac81a9079e0034672815b095649446d083a308b50f3602d827d06e60e6c1ca8d970ada)) (q (ReplayFast.packedGroup 6 0x2a6603592810c624b4404e808700b6030454c86ff10121e246438d8f1a4211246c4832d1b21321e03592810c624b44043805b01821c0c3f587670e021fdc3be86ff10121d1c38d8a9901960974033809d1652058c00480072382082c2db821b25b12ca69408d5d08920aee38087f70efa1bf4403879925020aec6ab4a99873218c4035809d010e02e402d80c10e021fdc3be87831a422a643adc75b1af12a6629d83690caa197c2648ce30936317c30d83768f07021c02d80c10dfe202438d80cb00d60974033809d0f064a540b081630d82366c0b680fd0202334c029812a8f071b04667475b84ba019c1668cd503f200942db814709260dda36bc3d70a62001c0848107259a082a310c18b031a363a2ebc5410da9056e38087f70efa056c8e045518c6635fa1f2c66b21d101ae05c806b04be0c2418c8d0e84fb1d6c060424d849e46720b5c09124162482035c16b00d618fc6c5406b82d6027405c86610caa01ac126863104fa345489e921d05ca4b1463b923905721874594427d885202e42a9809d06d210ec8f28db301260f942a8856d08ce175c5a7424d8c624aac6dc843b086e4b1c96e406b831605ac043805b04fa1884318922f01821c043fb877d049a35f4183827d02d618840c5808700b602e4318922f01821c043fb877d049a35f42a98557092614ec03583cf0d7a15b46a38d14849b02e42ab84930aa6016c6d98c770ada34fc1264621813a197432a8443089a11442368d5b1a8a116e2ed83e884fb18c4670816b04fa18c4917809d08b60da489e86210dae4ad45c246d780d202e43608db11aba03e43c146218316021c02d80c10dfe20243c487470e3602746d98ccf232203e40d492cb07ae22740b0820b07d602640b6821b016a332a22dc09d0cba19542ed92dd07d2348213ec16b0c6248bc13e92dd088236c43608db284fb197432a83690bb6338404e827d07d316ec5c1427d8316021c02d80c10dfe20243c487470e3602746dc8c871b66333c21f92ed03524b2c5c2816102c6082c1eb85f10bea1afc2988109020e4b320b5c45b04fa34f40b580b91532155c2a98631092615641f483990c421b5a54cc09d010e113422884491b0e34846c485bb065a359c6c8877b111320243c4427d84fa116e2168431085618c48c8427d82d6115405c86b30d5e09f42ab85530c6248bc8d0845a8f07024412d80de88b702e42ab84930c62021c0c5805b01821c043fb877d0dae1bfc40487890e8e1c6c37e88070f321bb42a985591a8236941e78ce5095636841d1845b07d61e0c6ce881981260f923c1c09d010e1e0c1f983dd1986143c6aa46d780b60e64126427d831605ac04e808700b611342288449245e030437e86ff0e02201c40487f70f321e243be86d71a82350c6a5832d103209f236bc0870316016c06086ff10121e243a386fd100e1bd4224844d01ba034404e86d7073214346ce888907b60f5c2f9800515311b5e043818b00b6030437f88090f121d1c38d86fd100e1bb432a84510cba11342ed844901ae027436b8d9d11121e0c1eb46d7810e062c02d80c10e021fdc3be86ff10121c6c04e80b902c62e0c07e8009020616ec1b992eb19d905ae22a809d010e016c0b586d71a5e33646c78d3d1b0e0634034913d1b1218c49178d2101821bf437f880710121bb438d87891b220c9c0058d2d071e0e1c2db80750e6d34be217842b23f133660b58631245e4b74043818b00b6030489e86ff10121e2404e808719b234bc69d8d209a5f44f437f88090f1202740438d2f199d32e614780de8daf05ac04e808700b610a465c8d8f1b0e063489e844f1b1248bc69080c10dfe202438d87890dae36461ee83d71aa20fcc2878cc09a5b44f46c4809d010e016c35986b1064e0014004832b00ee057c6c281fd02da34ac1d685b300aa48842118360997310a40b5809d010e016c0c58cb9245e030437f88090f124b7489e8cdb1a5a34bc69dc3dd25c934be3608dab1aba0f5c28783f3199134b60b5805b013a32e42148087031648bc06086ff10121c6c36b4cdb8dfe20243a3871b0316021c8c88ccf2596336a670cd490d82352a66dc6ff10121e2438d818b0852032c068809d010e46441eb83eb07da0fcc0b08d9b199605b402780b099b31bfc404871b0316027404386d69973062c21480dd01a2021c225844f1b3a350412a80c10dfa1bfc40388090dea1c6c3a3878911120f5c00292cb1533355428782151986086c04f488984aa032c068808707d60fb41f98d931986143c0278d55258602ca3c1c18b010e016c00292cb00ee35540fe927d1a5905ae043805b085a0e640b58631245e1e0c6c7818d01821bf438088070fee1e643be84610a8209323c1c16b0c6248bc216808700b6062c3c180c090330f741f98d370a1e32e23c1c42d073218c438087f70efa1bf440387991a421e0c049921107c91e0e216815b1a764702126c36906e60ddc193832d24f648a46d6416b873210b4043805b02d6363c69e818d0c62348491785bb01821bf438088070fee1e643be84610a820dda0b5c399085a021c02d818b0c6248bc06086ff10121c6c3c1849302d6035c04e80b9049905ae043818b00b6030437f88090e360374068809d02ae33846c8816b24fa086424d8cd9034634bc66d47838e021fdc3be86ff10121c6c0c58399085a0274043805b0ebb) (q (ReplayFast.packedGroup 6 0x2f494980b902b6062c31085570aa6124c2ac815882b70e64035808700b6056c95e80c10dfa1bfc40388090dda1c6c141c09d010e016c0b180011a3601da0b3c08700b601ac95e80c10e021fdc3be86ff10121c6c04e80b91132058c07e800902060dcc9758cde82b701ac0b3815b2436092469e415b82ce02f41cc808700b603041398cf504ce464c0ad4273810e016c06086ff10121c6c37e88070dda027469b81ff00ee00040b1416780d6358c6a68cf51a2615446ba40bd88aa01ac35786b10c8602f406e80b908a2059c3108d0123cd059e2258451017a4a0406e839906d201ac04e80b900b6195432f8283061a0ad416382d70992059c139824708ba2dda139c399010e016c06087010fee1df43868cd91b06131c139445d9aea126c66f416786d235746ab8cdd065a059c24d8713250a0dca141c44b08a202f406580dd01ae03441cc806b013a021c02d8283257a030437e86ff02b6201c40485b70f321c6c96b846108ba0fac22f8dab07e633240b0816d0161117e1cc85d68507112c22880bd25020e64035808700b635446ae8d4d0496117a05ec45500d61abc35880bd0c8504e66b186c11aed02f606e806b0172016c2288139017a06343108d491aea0c2418681ff061e0ad41418d331ab90a0e06e80d1043208540d1821b239904e622880dd00d6021c05c805b02720c3415a82831a9235d40ff82490182493c2dc428380d60a0c104861d04fe18ce1278d388c3b0a0c05c80dd02720c3415a83090896021c02d80c10e021fdc39a84c725de350a263c08700b6030438087f70efa1bf4403879907320274196837309262a64230428381ba02e409c8309061e112c068839900d6021c02d84c70432085401281b5043616e430e82491a4600cc10080770de21fdc3ac82828c3b037406b806b0172016c69c8d6d1a4e0cb401981fd00ee1bb4403877906e6124c24d814119bd16e606e80d101720c2418784c7042a086c225805b01821c043fb877d0e6a16e48e891990b6e07fc6b38d428b7302e406e830d056a034469c8d2703fa4802263c05b1a9a34dc12481ff252d04e6228806b013a04e46a48d7504a707fc509413988960374068839900d6021c02d84c704a608640da85511a7a358c695824903fe00cc09c4551873201ac043805b2436117a263c44b073201ac043805b257a117e06086fd100e1e642eb846084a7112c035809d010e02e402d8d4d1aa2092c06086ff0daa2024249849b0e3616e466e406b813a02e4138806b00ce097412984290aa2131c6d792ab1a4210dc22f80f901be187449044c78aa210a412e8369086610e422f84c70c66479222fcdb11b4e117c2a94551885210b4218842b1a5e46442a9851308be3672129c06b04ba02e463b875b00d60974940806704e2027405c82530aa236bc6908d091a3203e426380df124217cc68b45519a32110468a43539ab60aec1a9846d0a171b0469d446d9b1611046c34353857636cc2208da4857711142278d9e84a71d6c035825d2502027404380b906d20aec17a830d23a60ad416b846d0aa234843ae81030a160d4c2ab87750926094c8f5446d857601ac05c825d061a0b5c15a875b25020274043805b08da34843ae850b06a6110c2248d591b4e094c36b461f8c3e0302285c3690caa197c29d84c90a151d7615d806b0172097418682d70eb64a0404e808700b633a466e84c704a6339c36bc0c119b6187e44486fe8a17021c081849b18be187c8f5446d86d21acc32a86af0cbe114422287830afa132466742bb8eb601ac12e9281013a021c05c805b08da18c496880c10dfe1c0440487f70f121df464286d70eba32fc2a9845f0576142c1968cdb19d51b5e035825d0eb611b43188067013a02e444e86c101be03e46d9446d8eb601ac940808700b61b5c3c192d1018211b46c584431b1d11b637f88090f121d6c3c1806b250202740438b29197e110c224846d19b6369a3c1c451088a36c236bc75b00d60974940809d010e02e402d86d725a2030437f88090f121e0c642cd511b1634842638cdb1b111b5e043844b088a369c6c58c851ab20cb412880c1170a1bfc2f885f50d7e202438d87470f12058c36b81608eb701ac12e80b90eb631de0c58d248eb71d6c67c806a8eb71d6c0358d2d190e4a4c12e928100ce027405c8d3b0aae154c63b845f1a7e2e1444e85f3196e367269fcd550976129c9414d3b9b4635746dc913d254236aa643c06b1a5a4a0404e86311a1e321a696c75b00d64a0404e80870172016c1cc8d2d0c624b4406086ff10121e243ae8d511a42363c66d855308be36223aec7010fee1df437f88090f121c6c0359281013a021c05c805b197e155c249875c997f02740438db91aba32fc66d8daa9a5b1d6c035825d2502019c04e808700b618c496880c10dfe20243c48d0f1aa2348466d8d8901264b22687c6c11a411d6e0358cf90eb533862278d7a99b70cb41ee4cd986e60024196813719cd0d4e1a98d5c999f2dfc54cc54116ed1d6e3ad8a99031618842268d8695331d6c03592810c62027454c8c879aa2361c690913d2542362254cc06b250218c4968808700b603043ad809d19b61b0454c8b850be6186c5c185d31b4611246ce4a999aba11346aa475b8c6201ac04e80870172016c1cc8a99031606243108d2119c611246c4832d1b221e2c3fb877d0eb5) (ReplayFast.packedGroup 6 0x330407980b482c30d4c3708159010e2e1444e816302c21a4c0038101020605b4105821b0442087491881ed25d21b042f98d3b243a36720b3c15b027202f40ac808700b602fc035810725021b8406086ff10121e2437e88070dea02740b38d8b1a42336c6c48093235e10fc34b8cc082cf056c09c8159010e016c05f806b020e4a0437080c10e021fdc3be86ff10121e243a3871b013a02e45c2889d02c605840048007020205b4105821b04420874349816703da1b0430d8cbf06f2124c2ab41ed99a6332c69a805104b1059e04e889d010e032c221843f197e4b5436080af19a6014469a415b827202f40839281013a02e46af8d511a9e056c1a981670aae142a0b3cd5f013a34fc285415b82b6041c9408d510272056405f806b0dc2027405c86af02ce4ac41918b3c82cf4a0404382b5059a462466e855702064afa0adc107250202f46ac8d510272357c0ac808700b602fc03586e101821bfc404878908861b0465f4139817a0564043805b017e01ac08392810dc2030437f88090e8e1c6c09c80bd013a021c44e816302c2001c080816d0416086c110821d0c5e33446638d312526014406580ae827309ac9408d59088a4a42083c159017e021c02d8139245e030437f870110121fdc38d87470e6a059c083809d017a08241a9922f02b2021c5c28163000e082c110923102b648fc6a5415b82b2021c04e816301fa226405c805b03fe467490482b5044604fc8f0410782ce02f40ac808700b604e491780c10e061fac3dd86ff10121e2437e88070dda02fc035809d0172041c6c58d8708da34f46a88069227a33fc0ff8d890192056c1d48d85006a0cac03b83d7071e0e841f5838b1b1a11dc24984a70ab2151c6c7415b812216dc0f6410782ce04e40838d4b060e056a083c16702b2021c02d8139245e02fc035809d03fe1a4c13f8091020e09f406a80dd0b6e087c111c61b1709087e05f81ff010e016c06086fd100e1bb48c88da5043e0ea403b8d9b071e0e841c582231b6d09fe0b38139013a357c36e83cb259e142a13ec09101821bf4403875504fa1cdc15a81a32562085c10d827a820f024408380be82cf0564043805b027248bc06086ff10121d1c38d86fd100e1bb405f806b06d21a4c0b386550cba176c035809d010e2e1444e816302c22e0c003810102da186c1058cd325f2086c11080531996096607980ae82cf04e49178159017e021c02d81671a7a354469081ff012216ec0f6c7370346085c10d919682cf02f409c8159010e016c91780c10e021fdc3be80bf02ce352c69b81ed1afa056a0f6c0dd1905059e04e81390caa19741b485db02b2021c02d922f01821c043fb87350dfa201c3aa80bf03fe059c04891970502086c9588217056a068c0f3416787d2357a083c219020e08520acc18b1a2104e631780bf017a0274084c2531a89041e0d1821b021102fe05e806b013a02e46b78107017e35dc09c8d6923f611040ac8d4d0be629841d8807517ed05661328cfe82731e3469c8d770cba19541b4845a820f02f40358d6f017e04e46b484411ac6041c6bb413980d6358c0c5808700b602fc6bb825901821c043fb877d0dfe20243c480bd1ade02e40ac92811a9a059c09c839b197e4a946b941599aee35bc0ac84431af902fe03580bd0c5e35ba05ec06b013a02e43308655017a10a405f842d086210ac697919103da1d148fd8283227a48746c4827f1a850a0e216809d04a6350213fc2e519ce0ae457440bd88aa01ac35786b1017a190a139c1ff2481088e24984af079e33b210fc08700b6030437f88090f121c6c04e802d000a0004001802f07ae057c0848ccb07d605b410d80b682b71b046a44109810e016c06087010fee1cd404e81ff2332079c15a92b0820f4abc05c85570976129c97b40bd817a02e4083826d061a042494982c719c10426035810902b61d1413f8249242a35020adc0b904da0c3415a808700b611442278d411b4607fc124818d24aa03049278d54821335a422792150a261d143198d4c820f02f4035809d010e016c0ad822325024a4c37084510896113c3108c811b3a368c6c38d5501821bfc5c288090be217d435f871b0e8e1e24965816307ae001c084810707de087c1054223817a056c05c845d0446062c0c486211b0e47fc6714223817a056c22e806b013a021c02d82231b0e34f490a81ff0492354406081a90dfe16f440486290e36033c06491970436088410e8cc11a560134057816d02c1088e05e815b0c3201ac04e808700b6092c06086fd0dfe201c40486ed0e361d1c1398b850506058c1cf80070212041c1058223043a117c5c185890cf616fc3ea87d71036203c3e487f50b3e194c5c08c7b0b6631fa22fc5cd0b7a3502139c06b010e016c05e815b0496030438087f70e6a117422f8d5504e601a42e6838f073e0e1c1978d5288bf099c90a86290b6e366222ec09d010e016c06880dd08a2113c3108d411b0e09540ff80c10dfa1c0440387f70eaa1cd48cb828104364ac410a82b5233a35520adc61900d60274043805b1ac635a463e818b227a113c90a8d6d0a26353469c921b03522e142de80c10bea2e0c37f867b101216fc38d87d702c6203c08481070e0902f622a806b0d5e1ac405e864282b3358c9578d76817b02f41cc809d0c32056417a826d0c52178c2ee85e117ea2fe433690e882b3))))) (q (q (q (ReplayFast.packedGroup 6 0x62c9688067056e082c107844d07aa0edc2e98017070d083e8f280c100c222bc2f98da4841703d412e80670dfe1c0c40487eb0e8e1d9c1ed82930436083c10581a3034e07d418380470be634d21edc0f503160974033830f051a0bf496c82b5060e005466a42b7a5024b4412e80671abe356421b82b71aaa0f6c2e981f4856f03d4030832d01821bf438088070fee1e643be82b72502019c1c7839100fa01246a943d381ea46a21e6c4330856367a1d9d29b1a21042608481f486a748ac108432b80c23452141c44f0a2500b6677802d1a21094e13386288447018c023807c83db0024111402d9a2e07b406c80cd005a0a0c3308655065606741728353042a094c1188d071a1a335c68282b903f627f21a9c6610caa0b9468390f91a1107b668b802d050607b4686832b04fa486c0c5808704a603742ab84931a0e348494f8cb500be039406083cf0e02335c3fb921d0efa481c68a432b850634843608d1c84a7024435891c7042907b6357802d05061ac4137825302be018c0f6808d01de037c221864283db341c016921b03d90a0e01682830d6202441338215043206d4121801b002a48f40af43078bc601f2141c2831a2d0aee076842f01810a0e683802d243607b413ec16702bd096611e80b283db017c0c580870d6208fc68481a91a1a07b465a822101ca2a3c10583d32455094e016815f02ce087e358823f1a1234348ee81ed950e088465a407b871e01ea0b3c04300c648f205fcd19085603040768d0c805b00b405f8009193a031c069866100f21ecc5bd4161808e4502083c043228102fe68b80bf005a0364066810704320f6c0af4107805a198432a816105ca18c405f80c701a6059c08383b303da198432a82e502ce1acc0c08d091a4217cc4c287b313ed041e0b380c701a6041c02183d482c300b40ce8631017e09fc06380d3076e0202083c6b30d62108c12c8af115d20f4457140bf9a2218fc32a802d0c6219742ed8661017e350c6d69229020e0b9413e8ce6820f067497240bf8c62195432e85db0cc202fc17281610a1e348408382531a0d041e6cb810682cf002410f8c9682c3195432e85db1a42341c35886b308460cac18382ba817f00b431880d9019a067413f816702c24622016c02d00120d4c647402d805a00241a98c9c805b021c318802d0122096c10c801b042a086c287927d03160a0c1e68353017d0f6e07a801b002a0f561db807c817f002405f8ca4879b03e422080de86a700b4048825b02c3058410c40bf801232b421b8c9500be02fa195c2b919d2494465742bb85762c9a183c5bb1b3e330c1f9861b16290aee59983d116250a0e016809104b6086400d927d0a1e085410d8631010e062c14180f502110a0e8f2920d0012329405f827f050303e422180de82c303d40b0427f801232b4111c6c11955058600d8109802a01e205fc009192a329c6498c8904aa00e41f980e7012f486404f402d8cba1954016863119de062c0c486211b1234f46a88d2119c648742f985db0eca361a016d1df02c218c46778d0904463444330865505ca02fc0168d4319ce36b402f81a902060ae457886c10c3636ac0f7844d0aae1ce424987bd0e2204da016c6610caa0b9405f8369043e03d412c887710f22ba457883d30a2204242f983d50206352c6dc850d0352155c24983cf026e1c3c38687eb0fee1b7c3a5871d001a082c0ae802d012e086c0b680af1995088e68486310caa19742ed82231b1234f46c387311a41088e32a86310cba176c330816105ca088c6a18ce71b5a48a413ec2b915dd088e68486310cc219540b082e502ce087c13e8443044509f607a80630caa197c2a98557098a13d4040427392ca0bdc4ba42538572339467681090ec9088e1118b8515d217cc1298d4a8447087c11182599a0e094e15c8cd68447032c06b86b30d622bc41e88ae308461074021910a843f002464a8c8d1b5232b20f6c04300f9041e32e86551aaa176c0838aee82d718fc2c0416782ce17cc3608cb082cf343c6dc41619a2e18c46848161243a195432e85db1a4217cc5cb8d070b7634520b0cd1d1a1e34420afc0091921020e0248082817f02fc128824f1a7902fe05f8d508213042467640b988de1602004c009017247520adc5cf03e904e695e86e11a9900260048cee821317cc66e41079abe16ec69b40bf84aa34da05ed1c30dd9027606092990df901ae02d808b0dca359a004c09d142601c404e806b001202fc05e8d210f1a041c1299238817b18bc03580bd001210a404e8d6f2526042205fc009013a465431780bf001210a405e809d0172198432a8d8b2526351409c8d9f227a369c21a86bd24460ae41728ae8827300242149293017a10cc21c8da7079a36c205fc009017e4b8a083d1fd1aed02fe0048d09085233d490a9278801301ac04e80bf0012041c1398a12820f002405f80bd017209b41868107048e04e431782b5010e351416b929319d20aec3c1810303124aa209cc0bf020e091c05c800904da0c3415a8309061e016c9704107801209b405f80bd0c5e02e418682b506120c3c02d8d590122497c8cf82191a8a086c0d181ff04924732004c0bf017a01ac04e80870172016c0ac810725021b8406086ff10121c6c3a387890272056c0b381611b1634846c3913d1b1205ac2f983dd07b6002400583eb02be08340b6821b0442) (ReplayFast.packedGroup 6 0x51425784ab1f9e3f740c680c08eab0ca47e74753889e0cbc1c3473f9f3e06a43a28e8b0442039439f4751808e44623a6c42d1f9d1d1e20b80b2806f3a2c18380371dcd026e3828632806f00dc04d474582ce37f23a1c1a90e7f091c8f7820c8e7344ac2d147378b660d8a39ac0f3082602ca398c039034e026c934820c8e5f18cc396c70506250cd619a83330cd10b8e3868748800300047d5421f808a446203cc16f05c500067d48f731f3e01e415a81a90492087c1088749249a079c0fd8fb51d163ef4072822100020c1c395c2a91f2109363958140843f3eac7d48f9f02ce01e410f81a904920ad41268733243e0842395c68d05b90b8e080815c85b70b6c32d82e28507064c141400184a2000204bc085012d1c9e02f87368e4b01a4898406b886601aa371c0610dc50576128815c879f09541e74721886a480a13cc08525e901de004827880b7016c03b45a18cda16822d1c66d0b45079e02f81e6813f021404f420d811208321bac06106e9026e042809a87b3022c1ec437380c20dca1bcc06106f10dde030837683d7017c0f541ef80be07ba0f4c05f03d104de02e813687af022c1eb448d8cde1232248c66f0921123e337848e891719bc24542118112084234ac66b0d291a663358698891319bc24445a58cda16922cdc66d0b351676336859c8e3f1ffc3ec471d8ffe1d8a38dc7ff0e7d1c563ff87148e331ffc3e6461d901e1872389c80f0f251c4640787508e1f203c392400d8fee0032386c7f70e591c163b987708e071dcc3a147018ee61c6237fc7c70f891bf63e387b88de31f1c3d346e58f8e1e5a370c7c70e4d1b7e3f887e48dbb1fc43ed46db8fe21e5236cc7f10f0d1b5e3f887ce8b7b206c2de46d590361f7a35fc81b0fa91af63b487ee8d5b1da43ce46978f7a1fb2349c7bd0e5d0a5e40482968b7320242dc465390121caa319c8170d59188640a86ac8c3b203435645f590161ab22f8c8130d59175e40886ac8b7b1fcc32942978ebe0a5a006c6db001916e636c800c85fb062c12882fc849b017c126459f80ce33522a8d2351689151e048914c8a8b02448a140b7811a02da059c08d016507ce03381f287c7024c1f143e781260f9a0fbc06703ed07d603381f483f3019c0fc421981220862109c091042508560488214842f024410b438780d20e1a09fc065027d05160328144828f01940a3408180c60202058c08d016102be04680ae816b023405a414380ca050a0a0c065028101f6031807c82cb023c0b24169811e05a21c4c06907110e2e034838a870b01a41c2410987960422289c0092485143e19b91288a1b011c887450b81ee47da263c009195911b60048caa88bf0024654445d8012329a22dc009194911160048ca087df002464f43e9801232621eec009192d0f6e0048c9487ab002464943cd801232321dbc00919150ece0048c88871b0024647432b8012327215dc00918e901e603c8fbc818310e406087370dfa1bfc40388090dda1b6403b836b00190ade03291b280f33eac03c8fa884171fc43a9407980f2082c7cf8f730352017c044824b00ca062c10887490e8e1fdc40486f10e6a1bfc15b8ee7021604fc0a1819d1bfa03a40ff80c1241216dc7ee82bb08723f647e784af07523f6c7e28035074201da15bc24b011206a4108874710121bfc3a487f70e6a1bc436d818b00be04046fe80e903fe00c40609209001a01dc21485b7064e0dac1c783871f9d083e36990ee80f33eac1058f9f00f23ea207ec617047901e615b8f731f6a092c0d480fd00ca083c0fd813f018e1ecc03c8307008e05740808ef481fb03f4085815d060f3a2c0b78ee6841f06a410782211d15083e125808904221d243fb872d1d1603941078001811208443a687bd0df60574000809a841f3a2c0b78ee705520c1c7c8415d8112062c107815c856f010c032923c8417082c7de8fab02ce3e7c7d482b71e690c1e01c81ca856f3dcc15c818f0352022402f824b020608443a4874d0fee1ef439a8721233a05740fd8f911d163ed40b782a91dcd082e1058fbc82c7021c0b1420b84163e7a141c5430a8a47aa105c20b05723cd2105cf7304aa017c0438fa9035208443a487f70e6a4674105821f1c5e3d240fe8ffb02920aa4784425980d20e3210fc1ff1bf9058e0b1820f842249b438f420ba0be07fc71d41af8a822b22084c139005a04248dc80f50cc2478c156413982b60426016825f06320c2406680d3018e04e4016825f06320c2406380d302be46a4016825f06320c240638109052504e64ad801500f2057a084c6b102c20902016c02d02be06bc09c80630d6601e491e80c7021106be08687b322f9056e0048c9a8273011404786b3116104260c291bc805b00b467740bf808a0ac203dc26b00ce056a016cd111a2e00b40af807b0212019c05f40bb8366077a03dc0bb0d2618bc03d41098d661ac40228043242e01244fb842512fa26141e88978817f03dc03c407b805a0a0c13580bb02be062c940813923be019c35986b1252603440658451043e34241958043017e1bfc38088090fee1c6c3a3877d259601ec03e81f5077e06cc20e825880f70a0c19580670b6e01ec1e683751a2902ee6888d170c6200b40af820b220a02ec07a928125a209740338d210be62e140d788090fd2188c2db8108841718fc016928123be0ecc318815f01ea)) (q (ReplayFast.packedGroup 6 0x97464a4c9b809e02ca64cca4f147a0d245194c978382070c3344c95836607d23e2c32f0f89324e0728dba992307f40d281ca991f19ec3624c8da1160e7c84e4c8b889e0e2a12dc25b0425322687a8694990f0bbc18944b9890212e419d86688583019416045a38b0e168a642c05505b123ce64188d1069623ca641c34d068e237a640c66b21c20bbc63c4c7f8f461f8a326d25d0a2d0dde29a875c858301a426040bd885a0e6405e8376857b0af432682c087af14441eb4c7d84be0a4a63dc6ff0c4131de048826501bd31d613481f2882f105c30880b298bf04648be4bf580aa00aa5bdc59316ef1a2c3344b298b6a184c30a80b6828f0654089814690ef11341c54447888e21da593c5270f32157a589c4f506bd2b2607880b29533097c1864935926a0c92535d0e50d85256e355888911c524d61408580925f078c812492192f60bc459c491d8b0a1672484c6bf0f91238e23d84cd23b2122c3d1881e916319cc8ba47f5851a0c923f7c7f50fde17b449a48af8caa1aea444c2f5064121de19b83869037184435d4367902212421aec35d002e0d9a40bc6c90d75205607980b2901b013c206833106bd1fd64718909010e022c40687f4902719942da48118de21882407c6cb0d752036484891d0fde24d4406852108fa1ed43d184e9091120361a585e7125d202e29f851f0ac120263fd918e8df7180437d48078f421f2c2cd864f09111fde30686ba8fdf1fbc3fd925b0fed1ffe0ec82b08fef021c04589090feb1bd448e47f38d1a13223f8c68d05bd02e636780b88fdf242427586988fdb17c436f85fa8fd70a6415747e98ff61a623f2c6cf0d751f7e36983208f231b543c847c38a7e1462386c70d0f851f563d1848a8f77099418447af8ff643723cec6d10d751e663e087c30f421ff4245864b21b91e562c8858f00551c8629587208f0f11542af475589c6122c08f81848e970a1c65c46f58a421bd23a4d26506251d1e63c90dc8df7022c04486fa8e631ff43f14721810e021417881728e1b1ff486e470b888611d406f46fb8b0e17ea37bc6d30d751bd623e851a8aff013c0584579903249ec1989114893b15e40c4849c8af315e479281911f0515e60c7818b03263c9a24ec18d03163d4a1e9c6f70ef50ebe1ba80bd817a016a17ec05d09361c8489a813685071c2c37a42618a6a061211cc21120e60e848354211872a0e6c83741a1832a044c0b2415d8c2e1092083c05503be00a41b241038afe1adc2bc410182320592070c0f500924432036c195027d00de073803b07f2027a000c0011f510036043805f04aa062c8d6400180023e7c01b80e1020e01c4075806d01c63f647458fb50012093c0d4805f001a012c11c8786801b3dcc00487311dce053c7ed800d14d63ef2006c10101120574108816d0e924884386800d1f22072c10d80af0026013c08187551f89041e01b81a1020d09462ba86ba834337f40708746820f00dc083800082c70f0c04041079bfa041c3ea4037806e3dca081c4af075e050c3ef876280f3067c2aa403780023e7c01b863f049e06a402f80790206031c0c3819f04be02241308fb524960c6437d410380f2097c7da8319061101e603c87950506040c0ce8798820701e414187950352017c1388fbd0342094429d81a9049e08443a592a30e9247b47ec8f35085a040c0a682b902ba058c09b82fd05e219f423f849d062e1c143d742838f2a06a402f8283021605041e987999f7a06a402f826104a10f4e3ca84bb0f3a09447de42838f2a093c0d4805f01123ef4128879907a6040c15c816305063f723ccc1a91f7a1e5402f825108523f6479a842d029a3f3c7ed84a70aad01e631f805f03523ed43988a6b0e621e547de825100f20674130cfd9085e3f7203cc4290e62019477380791fb23a2c218808d01e23f7c13080de8e633cd40a48ee68df747143cc43d39ebe10bc7b040379bfa00047cf9237006e3dca183c537016500de0b0824f035200dc0b383070e6100de0b080f500c60f4c18387bb0fca097c18c8293043608348e286fb006d1cc675b873120011f9675f873120111eee0ae87bb02021cc473847df858a0b441a9c33b067219a2128c08904a20d4a3edc53308391f6622083868e8f0f14040423984721d1a3eace8b01ce3f623e7c31b0d751f3614c82aa8f8f1b4419047c5875a0e1a3dec0650336037a230c6f30d5a11823ddce9300f23bd23dcc19d027d1e9e31e86ba8f0f1d143c347998f320a4a3cec74d1fb11e6610d820c8f2f0984149479583163ef2320c6410c721aea3c9c2930f1b037423b47898c2209023c3c6410d750a0612f819f05011e0e0cf877485c7069c10682e303991df6095810f05551de619483728e77188c35e873a85b30cd41b142d585b20b54334477584da44823b9c7450eb91dc686a843d21a500060008faa8ed3067c2ab4731844a1cc23b3c0f7222500067b980011f511d9635182ec8ec711041c242598b9a09623afc44108ed1d7631d875b8c6a1aea3acc0c9018e0c223a2c0f302f61054058474385ce0c3239fc1b703bd1cae24d813680033e7c0d48247000207ec3958e8b1f223ed411080e5041a471437d82a9006d1cae0ff8744818312dc39240019f6a000404482471f3e06a439f80e901823b9c0748743043a1caa060c05f020200c40a4814f1e6a3ed47ed82c90336) (q (ReplayFast.packedGroup 6 0x38cc0fd8b269a83018c6b78d411ccd361631b87a6825f092402c924b235604bc0f34623871e36146b78d97073636543114d938b0a166a311cd970736188c6c98d6f0266019c15488651b3336640fe8201207e18fc8114d999fda40540ff863f1ff9365e2778d6f1afe04cc0348067218e40ec31f907303fe21940348d97218d188e6b78d7f0266188c6cc8d9b89da13844864d9980ce01a477d8f1d0c7e3c1c0ff88651b2f1a6440186ff0abe14743ae46239ade0e3c6bf83950c463ba26cac69910061bfc2b2462381ae031423b863f0c7618bc0338d951df23c6c78280e903fe188c6cb8f148c47019c77c85bb04ae10ec0328ed101ae031423b83eb1a7e035406980590032006c045832d0c4617cc78182130436465c35d81890a6e059476b4d97880a1d726cac4110eb9364e1c7813309de36462838fb89b1f0e548444737803a003c39b4b2790ca2c9c42c4d739ee205bc7444d6f9ae60e8c1c781330a0e35ba6c6c06900ca3ccc0a48ee49b1719cc3614d739ae6018c0348d411cb9362630b80ad084d35ce1c78d851ae5361e069801921f605926c2c1330a0d35ce1cb8d729aff035c06980630aa611b26b3cdcf1aa336ec0b78dec9a5f360c71c4cef8a4e15821d7c00b00060eba673c60919dd1a0623d8680826735a4099488780d2221c1cc839f1e25221e03480631bae0e446ea41339afe04cc6b385ed003a003c69785e706c61a8c443885300c621646738860910f179c2f0801d001e0d8c03480631aa2221c6c281e31c6e38e41c888e09b0b018c43e8ce7869638da099cd670266339a6a8cd5110b104ce6978d7f0bce359c351801d001e13e41b18d8510fa214c0f185e111c104be099812f237d36160348d8387320e7c8424d7f9ace1a8c0338f989afb1bb48e183729af7007400785af06c535de30a86ba9aeb07f47ca4d679a82359c7f24d739a8201a40318e6b073243326b7c06907323f4a6b6c47b091135a634382e91a61359e2f68d529ac7019c032814d1e51357e7f58201204124b6034806700c60e5c1d18e1a91bb237426684e111b1237646e84cf1225221e44381e3125935760fd81fd1c65356e03480631cda16ec72d4d2f9a8234ba6acc0671f4535566aa891309de23626aac4d909ba23726a9cd5309d2139446e4d53920213bc46a4d51920e078c43f4d2f9a8634bc0328f3a9a5f34bc0a68fe49a9f245444081e310b935260328d491f7235360a68f2c9a5f35046974d4b80ca351c6a4c0631be9351e76f81491e59350606b80d30aa534fe06b80c50c1e11da697cd3f09fe1a14351806500d2132403386631a823edc317863f0bb6179c6978d4703fe418a6a3c0631c8135160a48eec9a87018c7014d3f81ae034c27c85551a7d35060338fa49a7f1a8c1e0909e9a7b0bdc8b28d3b86221c144114d3980d23eca425c85d026a212a69bc1ff03fa3fd269ac61503b234ce40982aa9a63019c032829905c134be00e800f06c601a4033885310b22184431834b1f9a3e6c2dd8fc29a5b09243934d2b8dc607a2693d163062534963318667038933860d2825703d109de02182768e9f113c1c3473b8196032431446bd881a0cc41f14697a2ee07ca311c3d90c461a5c3c7405d80ba0644925418f867e19a209bc18f026d09de077807c80c301842dd808b0be606a413b873b03d109de13b820d0e9e1af4311427784ee33843114d238e921a62690c7a30edd34760c08261021a45f268dc5f10dbe17da3dbc6df0f6d34660a082e48f631fec3e5859a82e71ec40b94d178d1a19a268ac045230d344e1a58d118b0e166a687c5350af91f863f085f69a1b0d2c40348e38a4e238a684c6b91a0f06040bf804b0165341637287d09a031a3425f4cff8a3e14fc28a4cf98c120bbc0e482750455329617b8c86915b013c05b4893a11e390c1ca909490f3186c2e04867913a213e41b886710f232940678011004207cc427889303c622b42ee88a903be07247a08879019e033415c830d1ffd224e4338093011a0044048802120363a648148221044a407c7f486370c7e077c2d984212056409c1f6889299df07242d24ced8c7e0c92675c4f9194d33a66748e7d07da39e2674c3f307ea3d62673c5ed09fd339627b8ca699c743943624cb18de2122247cc537084521d630588f890e321c43018874917b02340488615196120de41b8867113b0234048828d196d225e35c823e906f0bac45e8cd710f220dc44e889699ab02340478cd4913b19e4046808f113a45d408f817c906f3394335883705e6338c450852b18f219e434a4ce58c0a22d2671c8371992225c44e86d319c61aec29988930132024c04688b502420f447384ce3909e086c049808d00220084306860f116a22a40ef8893039202641e88e9299c31a5c9254cdf844a08747554cdd9d2208847fb4cdb8b0e167266cc30d0645335e06780cd01260c340164cd58a6a0602669c5d70ffa1a6247cc60511f133461e885f6999f11f42454ccb88f6134c2454cc9803e00440954cc788fa13942454cc3811a33060478180997f0aa40c14cb98b8a19a265bc611047d32d62f886d70b3532c60ec8240995b32b47b64caf9e2205bc7614cad9dc205bc7424cab8a7e145a654c6e90915329e34286a4994b007c066813e8fab1f542eb4811902212223a3c66b0e8d32860b78e8e993f098c0dd81f4993b) (ReplayFast.packedGroup 6 0x3c2a0f2c063076e3612097c53300c60edc1c7806504a23b4a037c40b0d420842003c24903fe03a402c921300de483c0978379000e07948f546a1871e448a04fc0e3005e019c77e8059001e006c0ff8249013e025c77b821b0b66077a34ec5a700c60e646e745a780d23b940348063088a102c108838f003a003c1af84979b461b3c24b45118dd21a6224bc5070d42368a205c06302b6102c3ae849684a335ec1284497835a0e3c20582110a7601a40328737092e15f434e850306d60aaa24bc06302b635ec35d869d0a0d102e031815b071e01a435b849708162494787449780c6056c35b89251ba1102e031815b0d720e3c00e800f06be1adc6c3840b082206b429d806900ca0e647a690971efa126c2888737055624441b5c6670cb61322108c211071e007400c800f06d614cc29a835f092e04ac2d3469f8cee437224bc019001e04ac0348063092e375c1d08f12892f0e6c1c98dd486d70dac10881ad0a760b041c780d7018a11dc20884971aaa169e03480631bb63c7c1ca8f18892f084435986b9071e0dac06b80c508ee1adc6a0436b842206b429d82c100d2169c37c836b0d3e36747e9838f00d2019446e83a31eba125c47d469f8a760dac160838f0d3e237424a88fa8d3f14ec160806700ca07a41cc903f1ec60aa424d901503fa21721b5c019001e14d40954211835a084459385a70df20dac0f489130a760b041c784951aaa0b0434f491380d2018c29d82c100ca396472d8de50aba125c489869f8aee1a7c279891686d714ec160806900ca0dac4968d2d07463d7483884971b3d34b60348fd286d7169c29d82c100ce019421c839b073240fc7b190770552064424d80e903fe4054415806f034a34b41b5812e9b3f07fc42e4b27835a084429d80d701a60194031801d003218bc3ae927b22fa47a4016925307d124061c78d548df301a437c89011e3e0e8c78e490187360e6479146f980d2018c5938dd68b4f01a437c85a707360e6484e45a7a1260e8c84842118c7a36846ad41e980c638020d6c38f042206b40f485a707320e541cd89010eae430c2b590c0920307a42d38211035a1b3c480839b072a0e64004838f1b4a43022d3c211035a07a4367806900ca169c6cf83a3029a3d726cfc06900120e3c863839f1b5242e22d3c1e9042206b42d3856b1201221600486ba8b4f00241c78069219a0e841d190bb219222143ae41e9835a08441c7806900c6169c6cf81e91b5e396c72c839d1b5a39326d7c0630b4e367c1c78daf1cca0e446d68e529b5f018c2d38d9f071e0e5c1c98e511b5b1b3c6d44dab8dd6463a6d4c7571b4b35ec35d4925803a003c4924757803a003c299835e8df301a40318e391c7e0e5c71e41e9842206b40f485a686db194c3ab41e99b3e35ba04fc249034a089c04b809f06da1be492681e89b3f035c069806900ca197c32a84c50aad169e1c7806900c639ac72e83970726399c72a85a7110b0074007841106bd169e03180691cba39ac1cb85a71ccd06b610881ad0ada15cc4424d5b8c6e1aea442c0630b4f11b43ae41ad910a08440d6838f00c600740078d5b0b4e11b473383911caa0d7c6bd86cf1a81169e0d68211110a356c1c785690ade169c1c88063003a003c6cf815b124a38da6d1cd7b1a81367e06b80d500c60074007801b1b4636941af8d41055249ec6d083d5043200b411e8d9f1b4f49641ee4da580c60fbc35d4da380c635ec6fc4da181ae018c00e927b0271367e03183e90d75366e73083f51b95169e4428063035a084471e80630d4611742b78569071e140c35d82a5095212846bd86691ca2169c307890391e623ac1a489029ab7018c44280691cba007400c8d5b094212126adc88500c601a41088e5d035a0e3c6ad4d7f8a42333a6adc06300d238e42b78569088a035c069855709521aec15482a51c1a19a42d3806900c635ec72680671c3618dc716860f03f623cc64c4885842222141ca839f001224ac535c5730eb924ae0348fd0910b06b44428210924f3f0c1cc8fc6924b0d8c1af86131a812406004875c910b00241c78069003a0064007888506c60d7c095861321f615d42b78fe307323f52442c069110a0e647e148859f8e15b47e5485fa1ba200c38b815484230844099838f0a0d188e0fe90028933437453587f8842335fc31181331256019c031890109ce084471084991ca60e441a58e6510be249224cc0670c4604cc495890109ce018c1088e2100ca37a46bf806906861a643fd87f90f42439424684790c96126448984c50d1a2214363485f8c5e17746ad89268423188c099892b1202139c6bf838f0732084439b806710bd08461ca839900ce430481b863f1b3608426bfcd7f1b3b01a40318dfa90bf366442f492d80d2019c81d892d207135fe3118d7e835b06b40348ee49adf15ac3ae41ad9ade188c0d68d7e9b3707fc42f4d7f80ea217a442c2b9110906b66b7839b073201940d68d459a8a3b520d6cee90ada3baa0d5c1ad035616f2593cddb072e3762311c5590c462c9c6b7c0631b9d2c9e2ac8b269a7f154c2604b2789de366c6b78623164e0e3c0318d3f0552383a69fcd7f01ae031423b8d3f0c7635026cdc1330c460e3c03185071c7d365e2c386010b393656331865709892c9e1c781330a0e2c9a6a0c019001e43ec0954b278c46350431f8d6f0266366c03380631c42)))) (q (q (ReplayFast.packedGroup 6 0x792733d0b321620e448564e618b0e180472ed12b0b39395613686429a37161c3008d1a9c871a242ed4e41a4f610fc213470d8e1a158271dc00711d122fe00388be9b3f0bdc6cf48e5800e2392717c0db027d37f601280270432037493d4dd781b2036c6eb4ded86b233ea6f5c4810055379e93f90dc9bbf115467d4dd98cfe0bdc3624d41867e49ea3aac5370ff61e843aa47ed891e191e37887d08c8b1fb432286470bf61edc28d47ed8bea1fb48ac8d409baf0864014927a9b3b367440f4dd58cc6195c25f4d2b8ce634ac3f14dd18d4637d26e1c1fb0b8136ee07380969b7314fc2a08c3a9b6f135c2768bdc99ff11f467f4db3890619a26d8d0e523b136be241813b0fe536b66468e3e9b5304848ba4da589c612426d1d1490d311bae37590dc8b7f0dbc2df45fd8b12186c2fe4da1836a16d26cfc74921c1076e1ad81db0b6936763fe918e9b1b0a3437c4d8986b6109a6c3c61d101136162c38d7b8ce643da6afc007107134fe00388d49a2719b46894d2d83c649c2266c4e109c613345f84d1d8c362e2a689c6010b0e1fb2681c54109310186123806099fb14d468e4cdf89e2348a66eccdf19b902f607580bc85fb064417e406b81d601aa489c60112251dd60468774998f14846634c918c02344a20bc0f3082d1f0e0198c908ac7147c3e142c38a3e158a0dec1bd05851a860cc86a099f714dc6c447f58da21fd22d1c6010b45324e0748c9280db044c036427981c609e2679c009224d33c6043808b19fa44f467d808919e64a046788cf51a06197432a8d2c99cb05a401391bd01b649ec0cb802c8b4f17242d347458d963392207c04b0e8908ce20782331a7e02cc00a8017042603741f14d558b7624aa6a0c64f0a3534fe06480cb042600a41f14d2d8b76176c3f74d2b8ffa1a52657c1c90c122472650c25d03f11cf63e5873c85870b0c0fb4c7b836607da593c0e912552c4e33382e0925b03cc05a492b875e34aa492c451122f067c2a949038a42240a489c34d0b45240e297852d136124066578f8091bb32847bb48858d1a1a2c1c4482b869a0d2c518477580c603bc3ba47b192ae257c1a689588eb706d40ef475781ce10c404b474f8b2a00aa24cc67309311be636886428dd317343a745478376151a037cd5f03fe01ba350c4490aa51a4e29a86cf1035169e32b865d0cc645dc12e81f48aeb06940f381cf0ca61cca2b7c04f015d125626984d909be314a183c081230e032c00b838483d3181c2cd41e58cea16143d88694839b181c87b403d818a003c18380ae800f00f400381e500ca07341cd8f38839b019403183cd071e37a41cb83931bce378c6bd88850eae07341608deb092a07a4407891683d3019403184f31bd107360328063079a15c201ec06500c6001c0f2803d1bba01941c780d7018a0e640e684771e6d07361ca8399039a019479b806508223cc20e6c06500c60f343ae839900ca3cda01ec007007a15cc2ba806500c60f343ad403d800e07941c7803d1af60794003803d00ca018c1c78757079a1f92097c5b305320ac201ec0650b4e0e541cc8f58800f001c0a481e90df2018c02e86a1007a15d42b68573025d00f601e86e8825f04bc701403d83d21be4003803d0399106e290847d09110736351838f00c605246ff8d7b0a0e094402ec06302bd00f61c781e90df2448c46e81e503d2001c1c78757085a0e64062806700c600740078df102be36ec6c28df301da092420d836101662c4c2cc85af0b66086c6f786bb007a06940fd856f039a380c349849b1056017220dc063073236ec20d838f0eae018c0af87e491bb07a437c809511ba23ee00e80d724f523761c78d7b003a003c1af8455223a448a373c6e70d31224e63d8566910f121433441e9800e05240f4488592021dce06b80d300d2019469f41e9800e052c0f447378cb2199c17246f9800e047c6a54379a14e426c2f9904c84a315d42b986ba84230ad43b241e5800e367408f8d8c835b10543ae406f83fa3fe2003c38f0422079489186f900de001c0d6806900ce01940318059001e056c6e88e391c2a377c71b84390322126c194862f0c7e224c71485bb06f24a1412887731b851be6003806f0dd301a4031869d9bf237fc1c88dfa825f1aec29d812e84a3021412480e50e0d07960378007042206b412881e500d2018c222853b0eba027a0f2c211035a14ec003806f04a204bc0f242518032003c2b98535025609422d3c06500c6378c24bc3911bcd102e1c7890283cb06b40f287e484a3018c4438dd883cb14ec06b80d300d20194031801d0032197c32a83cd24f645f4264849b00ee2442097c6b50d7218d42be406f84220794097806f0aea15cc442406f84220e3c891806f1a7104be097839f00de24aa0f2c12f073e01bc31a892a825f001c03780691f8501be0f28399072a001c037812f1e2d01be0f2846b00dd07961ca800704220e3c8918fb080df0e641ca8009000e08441c7806f1f8d04be0d6853b0032003c0958535013f1b3c2be406f81ae03145358476800f0e3c00e800f06be102c10881ad0a760e3c03480650d46140c003865f0caa1322003c38f0816084424b869d00de018c003846b1bb1001e10881ad0b4e1a74037812f09360644299843900ce079404f8e6f0826103477e8f0b1e42022c1968006813f10e41f58533025e06440f2846b013e) (ReplayFast.packedGroup 6 0x3f367e68b209b6f36dc5d28bbb09c22f226dbcdb709ce138c5d051c1a3821a628d6d1d12359476659c86990ff61e8420d8b3c9ea347647a84c43987a150c62151d98292392a885d10b1dd54236272908ca03f407c69b8e28a3ab014c8ea835ea3af0bdc57951d585320cd28e9cb75170e2d9c5c78ff916b147465e1853f179147365b4854316d5471e59e8523166d470660e87fb0f422b9420d8ae8901f14d4407410f821e0444334464d967a193459d51bf8a6e05728dcd17d02f946ce318823ca35b2ec45e18bbb1ff22e928d3cc4b17f2469c61251a9822a13128d3c457234d31c653281e318e133f606f80a119f9469e1a384e1218136760ec85b49a0736746c54c1d85ee45fa60bcc1d1a06305a8d0c5350ded3d56007801d00c601a41b283c897e33d5427484d317e115e62bc911ca33b108c2bcc57907be44928ccc4eb09e62a925f7c4eb09e62f9a26dc4db09ce13445f744db97ce136c61f4407880e1aea7acc34b21753d5662084dd17d1378e7ac8de307323d528cac4c50f7212fa809c5350b0121a600388688bf708242fd500787a24352495c399125517ee1e585faa0033fcc80985f320313fbe7f790070be640028c9c32f071117de2c385f699b70f4460d447f8a8611fa24fc67319b511fe23f849ea2630d348985129823e44a28c8c535231313d405c5105a20a106a8b1c535217d458629a915f89ee15ea8a6c2ed0555452617583208c9b19f42a1847f0c9a1b0a8a1c0cb0aad44d689a85210a46305289acc4b0a5a3092898c34b17b544ae23e847f188144a604a81849f8b40a47e251278da2454c192474f8d1219a42c9c5930e9d448e2758ac0a24319e478c436180aa0d84889c02903bd336e30081c919b53c662c386011e311bae33986ea9d233a442ce4d3d85de34f2887c60119b544363078426a1eb12042c98f4c8c8f191c20d4ca999521a62618c66d1861336e86e90f519b544063e587a119b64404245510b9c02052479c409b85de026c64349138c8e244a882c6470b45440608f9262a1f3014405d50e9a2be106a864c537217d06be29f81aea17f183c40b45f98b0e17e285dd12b1a21429e0f185c0a13f1bd43dbc7b70bed3b9e38a876e87fb0f441fe4c319862175a56dcee715b5426e54d81c9144d39863368e60a12b0d3420d86470b49423e1a390c1217e0fcc762508d89de13645ee508589d2134c5f64d219a421242839c4ef17d141ae06d8476a0c7120487f48938cde1394449505f89020dec1a04ce399c61e7a826c2ef20573c14319502988922062813c4810cd1408621f88188a1314247b1500980ea39b2801c3cb068610727fdc12903ba0ac27fcc34708ae13848b0841a8f6b1ed43d1841a9a7b09d469e4ff78c3a47c27edc15702fd3c5678a8fda8db711f41e884e1068e115c24483fd0db61e927f5c34710213f8e7f1860b0c062b127f1cc130c0a2aba7efc0151fbb00a41af4ba9973e0d1c5d44fdb9fb614a428f8c0a9fb730342918c4296ef16345bb4cab88fa32aa6c4d13d097d02a629b8613015236227eac4e509d22ffa7e6cb2f09c22c22288c511091936de6db8bb2862309d41884db789da2e72639cb1b09ce2c0a26acbff18e6318c638836f0c36433a266cfcd099a36dc26a4da58a4e36927e6cfdb1faa3f327edcc3d18a6136c5f04fd589a2139c5f64fcd97fe133c63144d5988213545f44fcb89be13cc5f64fc5a27a2064717ce2f09913906720842495bb2b74301860515792b7656e860b18713af684d908d07ea3af27dec60d102d34ee69d86c48a13463c6c387f921ca142478e4fb582ae146a7d5c52b0a5226da7d4c33107cd3e7e02580ae82e314ac0b84f918c1207927c1c9df0c122582744c0991d113e067c085230a3e30b27c0cc690a5230927bec68b0b2a19a27bbc04b01e202ba7b9c5430a7e318a7b8c6630cb23dc2449c2ef11253dc60f885da9edb43d486e4f639a563bb27b0c66b19a53d36344866892bf1804302895e953b180454e455b85ee367c2ad876b8ed60c4a5d5cf4d0a5214ac4d949919ec22eac29889909ec314a4295898a9ea714c44a34f4d984e14c44eb4f498fc61c7c2e04f4184ea4402647c61b1dda469c6474da19b42084a6c6c6111b1926fe7a0851f0a4a26fa7a0cc430a5626f2644c6011912344279aceed234e3c72793c6090c3932c665887d09e4b11ec6304f218a5e3c82791cee1103136862c88da09e43148429389cc9e2710fc78947198e321dba78ec61b0cf61b0a408c47d10213c6e1a688069e33072487b4f1788d233ea78ac5210a5a149c60e4f1388d6206254ec605153934162998d049d173a2c3e84f0f802a167a785c52d0be13c262c2867521ed16fe2c4861b0b7d3c1e34582e09e0b1c1493748118cde20423d4c46b0af91c063d4870102a93c0e1a18095084d3416235857687ff0ffc6828d109dfb19d434a4efb88aa3be630c86429def013405b418f867a063a77ac5f10dbe3bb2600c5e10bda3002773c6011dcd3b8606e80cb1dc13bb62c4861b0bed30c638c891295b72b6c304860715752b6e56d860b18613b9e3028603156d3b861498e7c9daf1b941ff4ed58b6a17a41af4ed3800e21f2768c04d01613afe4e3853118293aae17b83129d2703cc0584e91a1ea1a62745c6f109213a1619f85969cfb10fc22586429cf302541214e718c0e)) (q (ReplayFast.packedGroup 6 0x154c32186b70b5643fc24e812702360ab40bf81130aba401626584c109991576016855d05d93d460ca800d011a18342da86651b3b16447fd8d9c9e4b321c7c24d178a0e4272680c2990499326e14c8d168abb0a6428386690d1a155484e42d18d823f9a126c24d05b5065601480a70c1a00342ee8277032a132c2668db709020b4429b82171b22111c20483df1e4a12fc680865521f618b41828db705da062c8f38c9b2142157468e4f25888e1334265853b0aa60674262868d23ce062a6c8d073083a1d741ee84c708b617cc5f7818a85a306546db80a7002e1834006858f0b6a009c2ee881501663c5406380f122fa1cec32186b702fe0aa4168818b05de13f63358bef0c0a361a0cac0a70c1a00342c785b50bba09dc7928537032a41c43ae41958c1a09dc0538027001a163c2da85dd1e4a14dc851841d07be0cf48028537083a111c7a88d9122fa065406c8629201213f484ecfe5213a3f9a851c63d0d7641c6283845ea00b0c1480282990a0e19a41658fb8a013141c2604f518d423642792c017004e205405980c701e21cec8be86430d6e36460bf82a91b213c4678a91d2993719cc8c790e70d8524ae718906d072a41c2053c92b014e023464d86650b2207646cec2b1024e223c0154c9b8c1a00346ce4bb7a106428c36090a4946f44ac7928c4a92570034306858f1b39238e35b880d9cfa206236dca6314761b6c52447359466238c51b451195fe2c0c2718b08801b177400644799ea23c42122d0ff093a0912171c68b1fba19a2167d1d7168d091609382ac80c3182c115400d80c2086c02782770c1a0034078863d0166103409c90fa801b018410d87350c1a203400685350d9e41cc321400d80c200341228b471b6e20342d985a9009e0d0c13b808d0c1a463c3fd87a123c6141c447811f024e05ec64d845f20e60bb415282e300560714167917708f214445ce8a2317722edc03a861b1cd90b8e1a18357238d09160068061048a062c030800d048a20342d982770c1a478c283817b20e646cc5ac9009143909168c788050e0a091493791d0848b463c40287050b6616a4027834304ee02348f18507111e047c0938c9b08be0bb4152824500560714167917708f214449378a10848b463c3fd87a106860d5c19a91ed0d1a3c5417141a3865e1272006c80d0b66018410d8735009e09dc3068209193e085c01481a305360d7c15582b10a6e05dc283907305da0ad48cf821501b203741228553070e43344958db7001943360c5800c92570bbc13b8095231e1fec388800d17de1814114827523a10036495800d213b1b047e04fd59faa27f270ad1e723d138268e091d89a6f38547048d371fd13f2e2788fcaa09f13b45a5500ba0d2402c10e904ea0f70b84821c1170cd14016357917b0c85326e8309005043a412a171c4911885028601981fd05c5018613b80a1009e018407880b3081a04e4306863d21f52b363468db285a3141c82b90428383049c0154061901a07042d985a901421cd4027808d0c1a21a4030853706ae41cc32186af0d9e0b448a6849d85360a7401542d190d2013c1a1808d05321f348f19057023e049c01581c5059e45dc23c8a910a222a0a0d7cf850931018639a804f19360d7c06380cb0e760cbc32186cf0aa60184176850720ae3ee2030cc9b0192031c184802d0e761cd43e691e3023e05dc283905723aa0b3c168868d093a01840d78c4315b222c45664061a1b6435c21880609fbb0a7c7ee50738c5a36e435d4735809e1cd2821cf852149406606d83869f0b2a3430d8a8e8aeb12c4252866883830284027860d042a032413380b30826190c367804f042a0324059841304ca03743e28267048a036410b81c10346151c2d982770b320aac15881770a0e154c17682b520ae24ac00686c1201640c4725906903f600cc2ba400da03241ec73690b521aa410c86c8f8501da080421a800ca0af46640c5501f95b214fc56a4e159c2a407a7eec2a10055110e2218476814307640504fd585ee282a7bfc00710a53d8e13581f49b7345ec0164061a0f2415c86990cd00c2410231dc64b0911028640680a089ab180c7b143338a52115c2b340a1809e02b47ee82770c1a0d7c01491e5066608f405082190fca099401643338c7a04e435d40a1809e02b41af8029014208f48f88c9f043218ec06c80dd048a141c02780ad06be0ccc1979145068609dc7bf84cd0aaa24ac78a91e3023e310c24886f11006463c7b984d50a823182621cdb918853dfe28385531a0204fc260418b9faa41cc629406ba13a42648169083212638fc8528f7f04ae16ec0c5806aa3e308f4321878d043147be8f78db723d22f228f7d1e723a52f165e3861b178947b68c7849910061bfc0d88d1d0a5215828f4c499168a186c5a151e7a31e36ac3fc82f721ca2bc478e8aee9a3b34745c651b39736186c5cc50a1a1421b04840492ba1b6405c83c90d3219a410473590d7086e16ec0fd80e912551b6e30186da9c2b08040fd8e14911f001c4474fdd8c1a46cc1338fdd0431474650e91cd89e228528d6c68d09060a8433446c3a3be1b0a3f2c5350fc92f2678a91ad1791423e29d8d02982f12648e891cd211e305c29f8b5ea3cb05ec8f1c2b305620a6417651e183b2090a8efcdd915d614fc57448f9815a23e28eec66705b9471e8e38491167147465a785431699) (q (ReplayFast.packedGroup 6 0xaac68a82ed0f261e9c2da858f198234723d3c11f0686475434686990ff61e8478a81af0a9a124462187a6814f01ac006860d117e029c2d984270eba02a62859070814f22fc1e586990ff646942ee806b0c1a2af4330866505360a743ae85b50152024c4728869014e22aa55ec8bf00d6003430685070562049c68a845f0eba109c198927b01b6238e8be8180917f003403583dd11c60f9c01385dd0abe18342838c691032037406d8449061222fa471c60d21ad024e04990a0917f2edc8be8cbe911f223c8248eb3044a3ff2447c88f043a089c754488f9d2e08847f947a7a02e3b2411390788f2f0bdc53741af8d321fec3d081af150e106c29f8ac08f270fa401686c39b4e0f52326ca0f0a5a28422afc06b07ba00343068c7d02ae126401687a6897f030c06782928933183431f927b10320d5c21342d1a1861b04862415781ba30b2024c049230d01ae29a90e70c1a01ac29b88e305a20f7429a851d001a055c56e8bc90a221b6c55e8275097e16cc24c44bf8a6a14dc28e904d179112663378cbd1ad635941fa8c1482af1774168860d0a6a14dc03585b30b560f7434c87f921ca238c28e86b3001a19cc25f81570d860a64283888f1f723f9c154862f02fa305c0478d9082af126434c87fb24b61e8445f8797023e05f404781570abe0a646c8864c8abf2ce47048ba919562cfa25fc5350d32201438285370a3a1adc30c864308aa12fc8f686c11e4912fe34c88030dfe2f142af853f16790b4603583dd0c1a1774168853521cd0b4629a85370a3a0b445e48add0a221b6c55e8b750cde4132168c6b70a6a14dc471851d0d321fec40187a10dfe12fc14c82b10a0e047c3c982d10c3212643cb8d0116fe22c45b64d019f5a14fc7c2827514251e5e59f853f0f2e2daa168c69910061bfc321900708aa0b442af4797975236923c9c3e50c32401225fc5350d321fe48728537060a385425f86c123be382459c8ba90a7e2cfa25fc5350a0e0bb48414207818e41aa089c275040d01ae29b85350a3a0f7463e806b02f2044c25f916d024e34042ee8c9c897f439c28385dd18fa420c3cb90a50d8247ba0d8c29d2371044e1ee817900d6143429a86b3001a0a8c154817d22fa044c2d582ed159a141c266910a82f303648db406b87ba14dc63e85350f2618342ee90d70f2e06c469982ab0f9a0acc8a280e100a60d7c19786670cb6141c6508179232a133403541b1801a14d41ee85370bba1e5c3c986b3097e0a4c06180c7019606c225fc00d0a6a0f7429b85dd0f2e1e4c35980cf01b203740d8c5531a060a94094850705da06c4266868d1a3a0d4c24084be836314d4283860d0a6e435c2ee851d200e436c0d8853f1e2134763068d9d1da9340e0be8c5f056131f63ac8c7c8f2703e43c947978e761e5a616c0cb05250f76006860d0da230b429a8d0280ff467c03f822107b9340e35d865d21aa34742da4c2d801a340c61686d11a3941d60da82169a3b06040c291a3257130b687385370a3a340c368800d03ba461c83a8321064a347428385b30c7e42746168bff14ca01d4729509da13a469a68ec2f50a0e1774318863f0d3245fc3fc90e522de347429f90daa0eb0aa4173817d0a0e336e036910a88ef032406e84770c8531866308cdb18c940f681e8e6303fe41d2681c6d1001a183468186bb0cba16d486ac05d030206140479009021a468c029802d21430cc401550058c8611542b390069a0714dc28e860d0bba1b4486b8d031a660aac3e682b306420c941a185a90cce196c08f812905ea0a2428386311daa0c34197819f03361324802900721421a643f487f90f4243942488c4322dd340e2ee86d105ce4354283860d0a6e435c28e85dd1a06439e0c5904fa09e2d442738b6ca09f138c8274d039a06401e5af8b7f1a3a401c5c64d03a142340c17a917f1b5614fc5c2861b1705340e36883230c7e06c634c88030dfe1fe487290db0a7e340c2af81b108ae2d5c78e8b54a1b72d745c28b4f1706115c30d90d8a1af0f9c2c783310b694356318832321a7046c1369232a19b00540148ed4a14342745c35063851a090a006c00d214214d483150a384da0c32850c00d04ee42840ec804d0da2183483086d1011a14dc01e80b30192031c06580f1224e1d0c19150a1801a418c30682770a6e05ec15886670cb6199414e82990b6a141c027835f065e46542668c538286442a616cc53185a0d1c5ff509d8a7e474a80fc6d1051a08f41918d1784ca086255ecabd15aa2b1c80f8d168db7294c36d8a6c9f0b3e14543853f1a05418e30686d104ee41860af86ba9b4f467c6d35009805200948be91b501b63fe693d802c9ea30cf41f14c7385c20b740cd814098d318b440690728a232b641778c6889db31cc27685109b23364464d4c699e2a30b45ff8c5318d2182c7f54d91959a418a68bcff915590c46177831091f738fc83081ff2059003613b860d001a057c3f2455d818e450a204c46b1029065613481f4823709b431440a78c0a3bb2051c44d070d00360538f5103aa085c08d8537032a00342ee82770c1a16ac05184090eba364483840a3814614dc026808d083a49ec47d912501ba112c896849d0526190c3578127055a1574266848319360bb22aec0dd01b60c2468b411b9ea201340ca80a70bba023430683e7102a02cc06280c7019603c43ac873b070e) (ReplayFast.packedGroup 6 0x105422150bb83ea0b92606c0f71819267e85d89bb09d2267a85dc4dd09a626726a8c14f1aa1429e17b8ae09ecf0bc44bb4ef38c0e2a8a4aac2ef05e22552775c0f501013b6600a802906c53a0629f88da91ff14bc2988c1091cf21b430288e68453082c11448ed88f6134424548dd88fa048424547b791ba3baa3c4c08d01221e22276c4ed11fe148c476451587a2180c3db85149cff08941108ef29c4b19bc7fb4d1b8cda346a711c61721f5384e73f8f6702de3b62066c0cf019a0c2265bc08d012232da703c16f1d0136fe45e84be9ae735cc7724dbd9b7e381c6de821d1b81381e11082251c0d381670985f31c4536fe6df8e05044e3892852c65b0555205e3088816a143180c298861c9e733ce43518f2c9edb3db43ba509da13a1494290897aa13b25f42978b6aa133090407880b0a1170bcc295861ca0f30d343ba507582c20c92839c585196941c630090ba8e9319e43a44c4f89e2313a835c68b05c9415e34190a6a09746a48ca50498392365a823c2690d2d409e40387ae85a719a42ed917705a5401e707839b201d0b4e13482d303e5401602580b69ff7167c93a8f3b85360aaa408c39f20dd0db6408802a831306240c68f3a848f03a4123427b8d6208f43c9424781da37fa0e5c0e9048e069c019821d040209ec1b681ca9b1714fc6c54ff38a6a0592077c04301dd2aee1fa822515753fc67fc8331005935b66b6847b22ad3d167a28e829f9b1ccc32981ca8fb711ac3ed4f858cb247726aac43b1aa9038e071805a9f03099c10c4f6f88820e2a7b5c66f0a5e1872743cf6f02de3a1a7a2c16f1ed53c9e0ff8f449e4b18d42c04f2387a226a2109cc9704253c86369832293b333941c6416381ee058a4a3c6cb0b01098e4b7894703c627620ddc1bb04c607ca78ac0c922313c4605d8ee185320b9c02882ac8b4f169c64e85b49dab1ad411e4ec98c2208f275dc10b02853ace13581f89d57066c0a24ea98a5e04842484ca988f613446544ea38e02124274bc2f11d5538fe333865b0985385656384e515b1382627891229b771b744104db3890613126d3c2e722d9369617387cc8413161c36b86df041216726cec28d1b131b441914cd38cd614c41788cd29ae344946c44d6b80aa024a593c249164d3596219832d06e51cae0c8872a8f0b1e843c24d4581d2016a6a1c0651a8635140a48f3a83df46ac0f74d1d800e2362082c10501fe122a488c89f0a8214fc4884d11800e340e2a088d891031504440470d8a4e138c3864d0180ce0194332865705c13376297874699830a542de4cbf89f20b022fcc6010f96469448e82098bf2071c104823c99571a2c6984c8d85ce0b6a0b8c2f102e131a605691be8bef18042fb45f98c0217e2616c6d31a1d26fe79089be83b7185c0ed47758c023442210c19f0ee9107e21086b9083d0a2e3368f26850b0a2c14280de8baf148c2eb4c1780a645140954c0d808a01f21afc05306bd2f2614e82ac8e931d2434a4bb78a7e4592566c13b098a028c26148f182760b82408cfdd159915de047808d02f903be07780b289db148429688f08933148440843dd8cca195c16f428f88fa123a006c4ed1f990026306800d07ba00240ec85dd0482090c64f828f179215dc1ad807d03b2183412185370aee0fac12085dd043609145db8025093218fc31e8631088e036c214844921f645f43dd846d07aa48bc90683b308ba0e340c680391b752f26006800903b215dc30685a905a209125e2c7bb032e0602313c62704312ede29b842321aa19025d4d02503fa38d255ec8190059239631f8dac91c712041a047b5840e154a2bbc60d0482090c2da82870b220862288c68d204d109639d8642848b090412182870431062e0ee8244814f1ed467f40098bba002203fc1850302049c212406b85322dea004c0a7099601ac006860d0012144403f818a8a231b3c235919d0aed01fe82780a68013029c1ee800d0c1a00240c586cf0fca19847fd8f23230e00b41d98c7d00fe0fa2004c0a700d60f74006860d11c61b3c3f2866100123fec7918bef230e14446dc802d08b60ecc83a84c718fa17cc03f8e2491c7029c1ee8db71e2a19ac82b84eb05de361c30587a789e23032053c5dd014d088e6a38df4814f183405386cf07ba0034111846b222a44741ab8ee124f5088e30680a70d9e01ac1ee800d0fca3c8c288802d0eb231f411186db87d201fc1d945118c1a1f9432e85b50d9e41cc28887e50f4e190a2afc60b0c0a2d92288c63d18fa00b435d40a98d1236ca053c06b001a183428880a7084e1d7432e80a90b691096047802a814f00341ee80a7152201ac2128127030914460538a910abe0d5c03583dd001a18342d98511084618fc4724511a4f603740ab8507042a223a212cf8115ba2f2428884250db609d42838d712099157e00683dd00d6029c54891450b6616a41688217084a141c447442582f2238a168c60d219906be16890ac814f1834035800d014e06bc2d9842520ea0f742ee90730a0e157c1548d1502b64264845904b1d76429471f875d07ea17cc6468bd88abf00340358184835f029c2af806b001a18340d78425084623963ae87a787761e4a0d7c5dd0abe0f74006860d0f4e199414d82990b6a085c1828e15068638240d786c1117f33748238ea3044e3fc23d3c60d07ba177403580a70abe00347fd85070562)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x214e6b4888b01aa034c2f6830b11aa178417b800700ce2384497885291ab17b4769440b91e6102c46a51cf80ba0064007880f02554726367846f0c85434627d81329ebf019c03282ed053241aa78ac2011c41273653782f312c9272e297812111d910f6746816f1dd110de4e68543139510c6218843d086e4342203c407241139ee2ae810299d31a342628d950cbe199c1b644078366178c78a44058cda19bc62b436d8a220db219ec405080d01ae19e806a947333a451c8e7b07f23d7a82ac08901164152397c2f705e21cba78ac0471e2946ae22885569e2b3c540fa4f538a523d4a666c4750c8508360d4824f04190f4e3358ccc806f3b241e98036a2372f5c608834b185d4336866911aa2ef14c4296899c9d7f3afc297852d1371459e1798a829cff39fc73747c783361f1c0bc5161a36a05f27e5d16d060913662498fcb09b22ffa8a3c52d069a3a2c8ff4785833211248be802724f515be211856f08390e9626791470f0a0e9286dd21b0bb541c633d853f0d8d3b3e336907081cf138c6bf409781ce025a72ac4eb09e626726e9cdd3029a3b3a12fc30904be395208ec13b023943360518d949d83033c7ee8ec08ed70bdc3b541a7834e069480e4ec18d1a473c866409787e610ac04b4ea78b8e1f1274ec52b0e5d3a5633292308f4f13ac3d340e581ca025a1fbc6650bb50fc650b86011435028630586070c0600041fb83f11d4e3b046e58e9d1d2a09540504119823205a278dc6071e35237629088dc90f319ec43c50c784aa45da831c6d324813b2621690da997303d465c44158ad6105236dd1c90db51f6e30787da81c70a34764402f805e038a606c61120c50f0e1e18c0c8a1319ac284501f8c22407a83dc2a120f542e630882449863181c61850b78d96458223fc67d08fd4256303909497e32f745f84beb97d615045f9509180a2459a732c235235539660cb8c76962719645894e4d9c9a39941cd839707263942726d0911c9a0e841ce8e589c9b42dc1d18e4ca123431c85c4d2f9a5e4242927c6570cca19747cb4d058d9e3412915c6cd2455493613481f8a497498c2d250278a520d3427190269b4713c46d191728e3b1c7415f524582423a8a921d2570d3d3f6e00485ee99df139467741c583e207123eac66f0fa924d63698535126a1f7a28bc47d199e145c08f8fda9e3714b478d51e98cde47a26c3c66b1b0d490629a857aa47f161482b523d8c221bda8e9c52f024232a23d4c6cf0a661ea2863d1d3218d476636891d89f9b07ec0d2822700723f32879c6010c122a7a43cc58910f1423617980990a6243cc1154be38cda19bc5f150858b2a086279ec1d923c539d6305908a987b17a40044bdd89e6137c2758bdc89bb42348428be109ba30f210ecf3d043a39d291cc58d1e9948d6262810b232948c616f82e104d2449a916c2e90f9948ae17592298556196c3524d9185323642911c71f20ad487e36682eb19d548762788698a3e349bc50b5149a2a636227acc181234606127abc6011eb13ace36691488b9f173c759497592a20bbc4ba4f47889247c20d1c06903450d9e33783669c9f39441f98e4e947333a47ab482b905628e45214f3d812a087479e82271e8d486e1a9838499330054012812a9473326441583471471486609481270b25485e02982d8905720ac64c5143a4f6107a21ac3b10ebd0f5e21a83d69afb450c2168d7ca42b0604025817e9bd704446f5521380963a4a908c04b01613e5e1a983889027204c1584f89893a3fe43344acf8c16181c5674def9bde3e246f981fd1f2d3e2610081fb1be137be7c48def03fe3e1a860c6112181482e012801303bd48260239186a40f0cfc1f350ef8c1e1b3c87752038c0e18046115201893a0ac28ffc34d03d147f635b84269dc33b846d251fb83ae47e609482b0a3ef0a6415587f103ae04ec0154f058d32054438b88028b3b0724304859d1e0a1f4a8facda50eb147c6198927aa3df0bc44be51e98a5e47a28f6c52f134147a609087d4a3cb12548f284eb09e230f2627c4eb189d479624a91e518c5479e2339114a3cb12542728c40a3bf06648be4f499dda16247a451dd81b207d28ecc28d063d475e7358e6d0d82392a8e9ce65073e396a8e8c6150b6944063009100a38f150c5bf51c185ee0c428dfc3431e2d46e6177828aa36f03cc05748f98c2e23e28d9c6650cae0b728d5c0f1009a02cc91085370f3a499a8d4c40d1f51469e35b8184a33b065c0be517ba27a107a8bbc2b903cd45be1978384a2cb00d41cf805aa2af173464551438732016a230c46100b544ae03480df00460e1a893d17703e9435e19790d68bb317542ec8668a2470ec43b14f7d853e3dc47be511d887616ec1ba4d4583fe3512883c0f70101436e1c88778a087325c10c4f0f8ba607d208ac11520851d9e3b3910697eb0cd45fa419d833a050202dc0eb00b532e6787807c8ecf005c3b345cb8b9632e286bc3ad0dd143063078d089ccb39947298399218139961c883951cc94356155916d1e8b01440954c4d89d613c46264edf9e8a3b7a73bcb411ce70bdc5764aef96860bdc5774e15895a128c33447978f2e29f26a6cfb91a9a37d2110c14d029e3b2a10ec221044a087473b42219ce6088479f4e099c123852866cfdd0fe10b4629b841c837f00a40df82d106c9430e2ed85ee888706648de441581e6) (ReplayFast.packedGroup 6 0x1c1402d926f10d1016e445830b00161a8c00385e911d2132c34c88050e0a000c033806303b237bc138831705e2102c6af40338e0a0c42005c30b00ca018c019800b007f0aa48854033861600fc005c00b000600c603380631bdd002e00580310c7e17a405c85331ea9002e018889f001613c427285ed1219002e001806500c6002a018c00300ca018c0188d53001738048858d59001635d2018c00700ba034c0628019001e00cc018863d0c7e1a4c41c85810a663fcc058812b11e61eda018c03100060c2c03380631bde00fe15488f28063018c7008003061600fc02c814900b600c41548f0c80b7000c185806711aa07fc7f682a91dfd016603380651e4e3d2a01fc003007e07fc6b1403f829a053c185806500620aa476640338006222c06a80c500ca018c149886904ea37cc795814d1f5900c60018067006205347fe81fd204500c603380651e7e07f47a1402f9b7a223c0a6821c80170aa4185400585ca199c262400390b200c40178131026a064c33b81e5099621844458f7f000613d400288050e0a200c38b87fb0f421fe4075866b000e01a4031805908f6002c0a4812310c600cc0d590c70e6620942dc83711bf500ce43080311efe079400184f510c6222c00384cb032603ac00287f90ff61e844018717100a1c1401781350016048c23d81310cee19ac02c8315049206ac0f38733052e46c42c588250b71002e33b800b02a900be0f28f7f000613d442e400b8cd6209c665847b04aa1aac0d5848d03ce0c5c01a91cb0dda3512002d0dd0d3e19d448a40039efe07941e08193000607943488500800700fc7bf81e500c6000c1de8df88007124c01f8031000e035c034814900061ca432991c30dde00bc0028fd11f8e3a346b286bd1fb10016249830b000e01a402d80050066002c77282a91f1d002e2168372800700c40a48493007e03ac1858007024a02f40058003034a35f477482a91f2502f601f81e51efe00c40a4830b017a054415483bd1dc505467bf81e5077a3e3205ec0eb113e222c01f81250926064c43080330f86073c3048f91017a241c2938892824b3dfc0f28069077a3f0a01fc88b01d600c40c981e509960c2c03480630d322014382803f1bf63f440a491651dca1bb437791cb0ca60aa47c781a50f86431c643403f83ca132c0c9830b00c61a6440186ff0e2e227c018817102da05446ff815501fe00fc0c88ec90ef61dfc899812519de084439541258e1204920c8c0d701a6018c249849b0a9e380a0a8c1930d220794280803506520794265888b0326018c34c88050e0a200c37f889f01d600c40038059092635f42b28567032210e435585270ef20c4c18b8829250a0954123870681d7064c34881e5000e01a4033806301d63e746f881511f4207ac7cd8035065235f4249850083d73dfc1de81e482a33dfc1e081e481d73dfc23781e5006205442ac830b000e019c0f581491f423b6c07582a91f0e00cc23041eb80ce018c6f8415180d2019c0a881eb085a3e720f5c0671f41054603480670ada3e7421c8fa480632184431806900ca3ccc0f28193099619d486e88030e2e054c0a8803103261a447bf81e5000e01941e083bd1e6e3cc4075842d00b60ca43798d7d0d5a124c9608500832721947bf81e509f213ec0f284cb0616019428082e910963ce204dc609013505c67bf81e5000e01a40318019001e237c24984f9025620b40b8890d0242373c772885507820ef44998ee91dc60d141a78d7c82e33dfc0f288df09ea227c416852b11160bc443084cb000e0164335817103d619d46f390dd0ff6200c402870f0dfe1c1439091730ace0c4c21780ed0496064c8cb8e75013907ae090890682e33dfc0f288df09ea227c416852b11160bc400c800f0256124c265800700d2019c03280631d96373c76d8ee510b21e648b98567087203ac0b88b270dc60ebc6f3867903d505c6178867521ba348c3fd83cf0e1e05c246fc82d0032003c0958f7f03ca237c44f84fb10ba21948e9885891bf079418580650ab21404174884b10b20484765440b800e23a402e85070a6a1b3c87787f711a2237c2058e70925f02cc0be41e583ca218c430c5e31efd07960f2886110c923ce032806311db08846ee814b1b9d21862f68f7e90ab17ac43241e583ca3dfc2f4886083cb3bf440186ff03ca01a40318f7f079211542378469113e215427885290acd07962c2830b1dfa1fec3e587a10d220d0c2d081e5038e1a9c17682990562216408f84eb092123560338063040207ec7104883815a185c121487f8c0e409a429c5e91ea9145e2908516904f134434f87fb100a1e84382916911d90c2e44580d501a6019c03280631a9a3e6469c84cb1a020c2c41388d510fd209e033806505b632ac17a892f120d0c2e0318065061634046a5811f1a9a132c44586eb00ce019417a82db11620bdc441430b80ca018c6a6830b0032003c6a5812b10a6140429a853b013e01940318d4d10a60c2c280846f11e50c2e29d830b0fe701a4033806516261fca185c06311e601946a684f5113e37d429384cb1a02352c08f87990ace03ac7968191092634e421c80671f320354069830b1f5e095415c88270d3247ac3fd87a10209340642988b8925f16ec8bf48f390a623cc680806500ce2c4c02e80631a9a326c28148f3800e21f444580d501a6235618582f71f5d)) (q (ReplayFast.packedGroup 6 0x181c1a6852d080244a4248400d82662c14339800d05ea36745398a011e322c1a006c67315fe36ac006853b03061ea457e470997d614fc2a18bec82670c143778ae116a61c240998b510dd614fc5a747098a6a1b3c33c8b570c021c2453f8f1914191c265ab86110d76195432e802d06560f2c89e8c8f16aa43ac9408407197208f2383c53f0ed51c0e2758b4a89f3335427c90628de713ac57f40eb899603ac827400d89960034075c0eb1b55049629b812481a7034c4ce852f0a4a2f7a377d0a716691bb664b82168dc719b465a46bd86a61c92107c4d7041d146e0b9851a87eb3d9c59a43f383fa3e2a1f6c3f50d7a0fcc1f68eb48d7b421c1fc8eb6800f001c6cd83ed07f237221faceb9212e0fd484446ad902a160215bd019056d1a7e59a82ef14fd194e036817e8c97002c17245b98cc6199c86d459399320ac22c5c0f1016915960e48caf04ea1f4c38190de8007000c674436d80060db22b0c0032121153e0018ec08a7b000c72c44f9800624d2262c0032401127600191f68937000c6f5448d8006164a230c0030e9d10e60019218885f000c7c4440b800645221e7c00317e90ebe0018d6a85c7000c171437380061e52142c0030509024e001809280ff000c03f418b8006062a1b8c0031b210d46001849c868b000c7ee430b800633f2160c00318ed0ae6001874a852f000c385429380061e0a140c0030501092e0019152848f000c87f42378006440a06fc00301bd00ae001802a843b1f5c82b421185e20c5a107c53d248507ae4aa898905e62a4a0f3c34d133507963048ef2839f181c3008bd8838314bc296899a835714bc29389a2834b0b2475541938a5a0d3443f86490c9632c40f441839e361eba0b8c3431bbe159a02dc4eb00b504ce8278b58824b02b4634818307963ed208ac6090c022aaa069c52123d9019e30b80ad0481019633c83d280b73c6c3f4403797d244c4602401d8c1e445200dc49b006d006600181290381003e0858140801704540a040079c9e3712001c0d30006002c00382eb1ad2016c54c87de800f002c099853b000e32fc4884007800e002c00182eb001e0aac099853b003a340c44f400f8006002c175800b001e006400d87451a39006e003800b0266227c7408019801635a4007800b024a006427d90d10006002c3668ceb12210066001800b0d9a33ac2f280671a9e40b2007c00f0032227c00585410265006600584fb00c9003e001800b0d9a006400781711a9604ac29a801a82e3124c0b84191872a40d20b8c00b0266344444f41258996352400582eb00050196001800b0d9a1a9432d800300161b34156801b0d72473a031c32906a1002e005884c80bb184c107405b8006016636983248017002c71d800b000e018c43e8d3f09d643843fd87a100b2227c69f800700ba43bc468806500b6357c46e88da80cb14b400186d100ba0064007811f0256124429a87f7190501660058d3f09d6001c031887d0ab2149c28390e110061bfc003805911b20b0429d856080c7002c001806700ca34fc0318c8d09d6000c17a86eb0a760b9c3f940638a06000c032806305ce3532075c53b20c5016603281351e9e03ac02c40e78c06334206bd2572439035608f80e6818b405c73581fd208101a636887f68037000c02e800f00361aec1928237018900c60fd8e30803b01a4032836a8017002c44f801d0062132c45c921d10061bfc06a880b0ce61c3447e40d58a7e226201ec60f0f3900c6005806500c600f48f28031221500f600587728063227c06b80d300c647942aa8d49055204946ac80eb1aea2204735401d8016000c032806305ce34c434685011a99002e001805d0da6002c40d800301aa034c00c800f0a6a04ac6d3830d1b39002e2f4801d003200c4237853310a613d42b484cb001e14d409580d707c600f40698ff30a3a000c00d81df06ca369456d81711c260644439886f0016350a0c8c2f303923d844994171908a20bc41e883122422102018c05d00061b4c35d87f70c6e003c00d81df0061054623e91e8826304ac158412580ce0194031910b055237ba075c00300ca018c18c8d5922160aa46ba8de90572392a02cc06500c601646f440c58fee077a05ec3951fa1016e02e80c5001e098434990ef0165002e03480651ae6126c51c40038616002c351805b0006178c71d40038616002c351800300b63d7c17a84cb000e222c02e86991006201437f87050622348c17880bd01d6357c349889f1016236a075c5e300b502f602d85e310d1016e185800b0d4622e4339830b0016132c34c88050e0a02f435182ed0532222c02e806700ca016c1388de7062a0bc417a82e50d1a20cc349850080b7000c00584cb1116019c03180eb1bde071c0928d230616002c35182ed0532019c03282f505ca1a3402d84cb0d321fec3d0805d0262140487781510c0e22920a8c8eb11de272c41d41318616002c35182ed0532019c03282f505ca1a3426586990ff61e84098883f122a272c4834131838e016c78488a4824b016c44586a905e220fc784883c81d70c2c001800b0d46016c033806300ba02f43498def038e132c176829911160194280868d05ca0bd469186a901d5048e35b864281d7229478488aa817b000c02d80d5018a019c031800f00360a4c0ef8dee80b70c2c001800b0d46132c003888b0bd223a44708699100a) (q (ReplayFast.packedGroup 6 0xafc33c869105da43743fd87cb1b2e071c1f9d1e305560a6c85c804b0ef90afe30086790d220bb415f90e1221e1fe40e3914d0cce198414a865b0cca0a741f988e321de121c7e287610cf23db41a1910f038e18040c989c100ca13b48ae890c890f43843fc8679221e18045428065090e2a0c0e48a1091c71a4433c82bf221e071c8a683f321c21fec14a91e3023e1e843fc860111c6121c6bf8c81150d238e300819300ca156c5b647618306121c63b806487e71a4433c910f038e453414e86650cb6198433382ed1eda0d0c87087fb234a30c43c48693159224343868fb90a020dec7e288e2857f19e434890dd057e1fec3e587a11b2e071c8f1811f1b2e2ce46bf909a857f1a4417686790b0e180486e87fb0f9646946cb8775038e0d0c8a68067052a0a6c85c816719060c1433c90dd0ff21d8415f8a9d03062cda15fc2bf07e638d2643cd810d25320e511818314412bde0338af682e305c45c94c7785de2a024e0c9c116e131a632d891106f60d42618c601221e161c7b68c2f838e0d0c033492f85e20bbc4ac4147828a051c75d80c7125d25961788964929f0bc4177894e983b18148454c138abe2a3a607c2f11b3d21162c688448f2b195c3ca400d8d220032602c6cf199906fe0d981be98071b4c809401d88d60072202c66b0809010e3598043008a06123aac5270ea92fd630d8f4897db0a6486a4beb873235f20dfc015037d145629185149793095c6aa45fb8a5a30c20c5c18b1219019e03385fb18d12ede029877c9687459c4bd4b319d762f240a14b27951e0bcc4c24ae789d613cc5ce419396720bbc54141718d561aa45c68b730326201c0b88b64950b2b9c86e87f90ff61aac3358587150a2ce45938b3a950b2b9c2c390dd0ff21fec355866b05de2a0c5428b2788f633048804a9f968a0bbc547498b953e262c1798a94953f0bbc178895692c3258454f82f3132d258617782f112c12c6e27584df16d12b9e33b867915cd2c3e5878b368cb32c4c5a245b98cb216e2589c2f113092c3e1788978960b0d548f34a7d8d12199453e835086cb014c1b2435f866a0d7a566c34b16152b261a5834916b52a7659c82f715c9121e33585871912121c2de4a7d8702176a53cd13d1e8e132253bca770a5e14844b64a77963214944b54799899616048f2451f8f322dac28f8b6c90d33eac4348531185528e649d82f313cd27a629a8261021a0602092c3430249275e4eb82f315ad276e4c082f31515272e4c082f11681270630d8c1c92df08d4564495f89e225ba47fc525181521064af88ff108126264c489c50a5a26da4c4c52f0a62304a00dcfbb1f6e3a0c7d88fb300363cb24c1c69305da35e2426c611109a038a4bacb4305de2a321d5c4c307561322475cedb1c0e3da2439c873163922064408b40906723ac419496f89d62c6a419c8331381257e47f89c292ab2a3417989829127224c49e82ef126d24d64a08603129504c60148027002e077c09849338a5a2bda48ac7c70642067c26449118cce412a486c2ab056604a41a8490780320d4415648fd833e066c260440b8192031c065830d081523ce56f82ef14dd14a6294852b0a622c3a2adc6ab0ab523be7a98a410a562502475c52f0a5a26ca474c8e914ee180453c48e98c0a182459848e1a1e62a745e548db8556236c15648df92be3e0a46dd20b1e89164e14d859291b3005c057452992d214a44b748699f56276a432c8690a5e219246acbad0a62264a44cc09911312346426823c86cf0d1c1b348b9a412056a455c8ab1546180c55548ab8c0a182c5ec4115822a2a9c3028c02914b03cc768489f8db60c8a44cc1211cdd224e17982f113d1222e7ea86c491030bbc545487d860a39dc84148738a422c920cec10b0339218664f8860821f043c095486f8906214a3bfc6b50efd21a651e853112852196296894090c718548f048558cae199432e86632462042c0a080d903362152430c1f504ba08f242ec3ed14612166414802c90ab16440fa91b289af2da426b8b6c90a71a34566484d9da208fa425c2470b1e0dc2422c58f2199210629689b4907f180c1e88ef4907b453c8d647af92ea1ebc1798a7c907700a400b81de90730fb461748338a62303a418c29905ce369478882dc905f0b9c8ec47838f060b82416c5210a5a28fa414c1390db5209e231847301bd209613290848fd300543f4481580a60ac23f9d20b09091fa60eb82b1009642e23e9c61104851f0e15690f90f991e0e14c82c9251605020e7c783039e300a3d7c2f112e91e66290852716fd175e85085d713791e5633185d509911e0e0e7860317a91dfe35c85808ef719cc28f853f22951dce0868168841f147c1074003a1aa326409d80028e9f182c846474b82160b82399c30101bd1cae1788f6a8e53126c7a6470b890211820d5c1ab0e1626720e0c1c122ee2f3a389c2ef1b0d1c360068b588e070bd46ce400d8e060032385c1ab0a562f82006c00d12ee1a643fd87a1169623745a744018d9e1002375c6071b0d100623582098a661602099c53500b21f7c3fa8a99033e065c61687a90302485440a400d801a439c099800d15c219e45a9840105ea2d4434c87f921ca2edc5a740eb8c020822006c133001a19e45a980eb05ea10066ce8a7f141a3c645ab40eb969603ac29a86990dd61fec29d87130f4230b43d484551692) (ReplayFast.packedGroup 6 0x2cc414c887a8f070a6434582dd06020a643458782932f1734726499586a644b490d49938ba20d4a1d7c3af066207541b1498d9c1a383c1c88e0a92e3387c70c83911c3510661ae91110832225a0c8c191073e0e648194191832240e24b5cdc51b960e446e347358e6a28d22f9ce271cda17cc7314965871639324afce051c39256e1cf83951eb9254e0298055056520de1738836929f11741f783910889236669788d91b1e38f249ccd1524120aca499c2eb1b4a0a6434382ff060232543c1492f94920f4453149078a5e048447fc34b1d163242474c135165d238e297852113a923666c183911c6d21f606e923290f70aac1568051222d21ce2ea82e08fab11ec4ad87d490270fb45ec48079a6a07643d8cbb705651d562e481948e93374470043a586de0e92069c4f301a514262848a3e8e571f6c355d1250f510fce35583f311fe26b21ffc60107fd1bce37985310a4625f2379cb5d0a4a25e2350ca870a422a0a329c9450a42250a2fbc7cb234a1dd480185f68bbf11ac2bc8d0485c72dec24682e28baf19d433b8bbc8b3713c42758bb28aef259456f45518f961e842cd864f091d04966bf841b023e0492046c091011a0902276cd7f0836047c1a1881289bf161c6448c2f1b2d131630d905687e7180c2eb42838cca0a7414d85b506ae0d6c01542798c062a020b8c27701c2090a09bc8d9083d04160e884c4817318fc9098242806b00d408280b909d62c7a05cc105006a13ac05c8bb904f2271205cc105006a13ac2798be709e202e46284105820a00d427984eb026e2be437981710c0217a458e417192d60bc453b8d86826f00d427981050de6041401a895f0173132c05c4105850619e401a84f309d605c408286950ff2439426f84ed026e0fcc3028b4b125e19e41e9851d231113b633c8695100a1c1427584f1158249bc52644df8cf21a54402870509d6137c74b89ba87e746646ec861b0bbe2b0a141c137006a13ac0b886790d2a1fec1f986790d2a2014382828287e700d4348866b131a2b9c49090a1174e0d6415fc2ed1a690a0e74b897a84f30bc40c5c2f70e9102e629a80b882e31a4461e81378cf2041401a84eb09e61a543fc90e50d221c346ec861b0bc62dc2082c03509d62ce201ac03515e2041409b80351626367a09bc1050cf243743fd87a1006a265c5dc88dd1781041601a8105026e286c33c90dd100a1c149378a8e826f19e486e87fb0f4200d434882ed026e22f479e8d350316047c1a1835716e62d942968490826f04146cf869105da00d409b867921ba200c37f81710ff504de3498551060a35e2082c035020a2a7c3488c3d11c204da082c0350d22041461e8bca820b00d408280350cf243743fd87a1026e1a9c3038baf015a2ee413c84890eaa0d0c00e8bc684f311f45e041379772361c2908bc0820b19e486e87fb0d521aac5dc8f1b1a1a201c5d791bf174500d62768699100a1c1401a8105026e0a0c13c8275062208441394279806a041409b827909d90a0e34c87fb13ca18142bb4279929e1e5c6914137820a00d409b82790d220a0c61e88e885071a4461e8a6f05de127c4398f6084f3279417786051ec2280c2908a04826f041401a89ff14e21a4424f8c3d15f5041634882ed07e60afc01a83f309da259434c88030e2e1fec3d0870f043629dc7b086010c0625c458e8d230242474c782815502ea041409b828304f115de501872b127113b601a8ade87e71a4461e83f2890f00242348dec87e70fcc01a869105da184427684870d5218045968e7719bd121e57686990ff646943e585871d221dd40e3834300ce2b9478d8ae287e700d434882ed10f61a641f987fb15f61e8479e8d3503162be408f834306ae24cc24843f38b0e180434886991d221fec0e387cb234a478c3ba811f15f20d0c8a38af6878f482468a91e280cb09dc68a8184806b0f1c6078065078e1a441768035057e0fcc33c90dd100a1c14937895087e719e486e88050e0a329449b43c78cf243743fd87a10d220bb401a8065057e200436e83c707e618143d7867919ba2ce21f9ca9711ba2a6a1e3c93d068217744ca434183c621e215fc1d907e5019601a8691001217a401ac065006a0afc33c90dd100a1c144e58e7706250afe33c90dd0ff61e844c98bb511ba2efa01ac065057e00d433c90dd100a1c148f88a8a806b1a441768035190e121c349403580ca19e434890dd0ff61e8417688e303a2075c4a983410a6e00d4329434180ca19e434890dd0ff61e84471895303ae074417683c7055a199c32d829d1f8a15dc332865b0cce1a444838341122231a41c085ee86831a44283837b077a0d02329c2ad0cca196c3338cc30ca621f44838507077a0ed41a084c90d4205fa1e3c67921ba1fec3d087b0806b0a9c093849303ae074430882ed198621f41828e77120e141c6bc83270e160ef41da83c707821aec63d907d20fe38d4840863d204a00d45f581ff20b1254e34882ed0a0221f2471d1e30f63047c5b78d7f17011d8667d809311f113b63f28c87090f19840ad913f22990afe5a080658cf2180415f848709da43847b6910f0ff620141a191a50e0a1ebc03289bf0d9e1d84307846b0fb60f2c2fb86190c8609c418b476190ca07243d8872b19a62aba276c487057e19e486e87fb0f96365c30087af09da3d84292909a89db254c0e4893c890f)))) (q (q (ReplayFast.packedGroup 6 0xc7c0d743f78a6e0d7218fc6d105d61a942f38655036f43241ae41af835e040400480690da22fc41ae845f22b506be03481010a6e00241ae406980d21b440db850305d6178427f80590fbe24cc31c809f033e46ec6ad40698da206dc08081af09f2137422f86bb0c6e0c7c1fb80690bc245ac4e0406987ee1b440d781b7020213e426e845f0d7618dc18f881b00d217443c1916d0c551e0e1fb86d1035e06dc08084f909ba117c35d8637063e174440d806902521e0c315c83b16250fde36881af036e040427c84dd08be1aec31b831f05ea1d7440d80690ba2393431585e122d61a9463d865b19ee0fda315ce4d15ce1c320d7c5d10da206dc08082e705d600242f78bf108be1aec40d875d0c6e18ac307883b0e1a39342e98385152e113443e91d7102207fc41581ae8ba31b440db8101061e36949158bf10012117c35d875d0c6e18ac307870d01d339342f785b70ba62dec54b882b201a394c862906f19c2095c0749136836f040429a84ff036e0404242c5e7001106de3f981010a6a137436881b722da0ab432d86a50e1a27c46d641b78fe6221c08085350d661b440938129064a1fd431f883b03be12140db88e50ba20e22472c54d1c9a1c247dd47f3910e1acc17582a30bde23944c68e4d0b8e17442e6866906a636343f948e585ce040429b8535040e051444382a909ba442a443d22b1b4a040429a84dd0da2221c38688e50649221e6d281010a6a13744438bb493df2dec47fc82b1f910b4e332865b0cce1acc1698322910f48ac2f788371b4a0404359812708720a9447f870d1c9a17441a9888691ff05ec606811f0a6a137429b851d0da218bc31f832320421c348cf888f0be627bc4fa88ff13f1263617582e70e1924ae366806f03fe0e6449546cd931a07ec3664c31946227ac51d893f0a622aee1798d868be701d47298e270be6398c6e68abb1c2130be70981fd11d5303e5348c3317d701d40034bbd83220e541cf8ec700de24ac80790cb1f9a338257cce47072239223c1c0bb0f05256e31590c2892f378c4ad84968bbf183c2ef4ae79e221e0e3c185ee95c71b4c31c8324959b461464e831e892f125c6f249f18da233b21bcc3791d7a2f6239ac5bb17ad1b36716892b072238aa347c68f1c3e0e8481a468f87460e7470c442f8da248240408da50192031c1488cd887ef137439a4217959a2c420d2c2eb0d9a0c92080c42f034a09dc60685931272345404082eb0562031c148850317e2040410b87b7111e2542112c59f18ea0c8a0d2c3f715f20bac2818bf1085e164c6d286d113e218342ee81f7044a0c8c37c81a515c61a3c5738a0d16f72dec6ae8e1103fe3ff25bdd0231e2a3fb2573c45f1c9a16a488589bb80a6043a112caf905d6140c5f8842f1b4a2ed457c82eb0a062fc422f86d113e21fdc148842f1b4a2b9c1fb8593042e18342ee851d044a16a402989ba9537384480a8399202108962c981f717e2140c2da8665249e0ac4726811f153629fc7ca8f9f16f607f46e682251c4d2dee7f68e9f044a40724f8c3f715f20bac2818bf115ce10bc6d286d10bde1c344f88323034a2dec5db910a96f71b4419181a505d6140c5f8845f085e369472685d110fa2dec90d49f195f20bac2818bf115ce10bc6d289f1176a2ede152805302620d8a4f8caf905d60c6431b850317e2117c3e7851d085e164c6d2859f0c621c34573821707ee27c45dac2b1053a314a4f8c5ef0a0639342e885c70a1e2fc454b845f023e0a94087921b0096113420f91d7176620ac4f8900d20a608947624bb39b3207f41cf900c93e327ec4f88ca913dd0fde1fb842f1b4a164c368863f064631d457c81a505d6140c5f8845f0eba2b9c10b8bb30822305c8854bb38a062fc422f875d0c7e18d42da86650562103c572c88f1bde279a1fbcaf90da218fc19181a505d6140c5f88ae707ee2b945bdc2a522150fde57c82eb0bde10bc6d285930da218fc1918c750c5e2dec32d83f696f72be4175842f1b4a1c345738593042e1b4431f832318ea140c5f8845f0eba0ac42078b7a974f014c1b14b7b8c7e2cde4478def126f27d44fc8937120e27ba596ca39143627d47ab89ee95f310bc6d286d1064a0c8415582b30f6218dc318863f1ff6198432d86650efa34cc35d801700962be491585ef0bb62c4e43e838495f3140c27f85e1138214cc1f38af791b20fb45a44ae7885e164c80f442fa41210ba572c76308820e2c2ee813095c717746454adf8b663932561ce4d0e1926ee347810e885f26ec56182eb0a062fc421786d1064606948854811902241da20cc6110da21c3468b8419047e2b7c72685cd1b192b7e0d68e92885f26ec17588371586369c14683190a062fc4217801318a510be5f885032216050c0a28117004e482c06d85dd0b561a3c21749bb958626ec1114ac385520a9c4dd87f511b6179c2818d4c8c7311ac31c8251204204e254bca971c41264e7b7899322452b0602881b70cd215842c781de953728d45198ca914752a5e81b839f207d2a162d98a4c94e333940cb8ff30f3929be7f48e99044a406a4e0c87d071525c64b88e1f072e386a4b8c39b074640e247dc1e317ad1cd647d873484ab2704710424f849e095c12a9050832306444b84a4da2260d8a4ffc4271031279693a918b063d27160138017025508e611c81ff138340dc1ca903a9377) (ReplayFast.packedGroup 6 0x177431b82b70b69013e05b8319106e0bac17380690bde16dc344828d051218dc31f86310f3a0a4428e81310562199c332829d0536096c38686970bb629f41c1824b030e015c877850721ce046489e8e0100e6013c3db88df044101ce82a8a97049e2ecc50d9001034e442c03987b90e4e1dc4218842b21b1015e05a835d00ad088603a8a39063d04c605b82eb0c6218fc14685ef00d21a2441b82e7054a106412a90ef0a0e164c90b81310442198c24d85db00960e0c8a141fd9f2a07f47d144b3a1660e7c85644199932167a12ac0b705d60a4414680b5054a18dc3ce851d0c6218fc2f7806905ce0954265835d04c61c34152813107ce0bac34e8adb00ea28e47b08c0f14a625344838a6c84c7171c70a4255854a1a2411086630bb608e629c84b302050886344913b2469064602a8a4c816f0644173822103ba076405b86af0646227c8c680ae816f088405b82eb00d220dc0c882a303ba075449986d105ce0aa402e90e70b66141c2d881d9064608e437c826d124a1cec057841f088e39f43de84c084731b441918c7b0a0e11540d68e010ba2009c3ec88fd237a1edc11c89a313561dec4d042398f6e095411c8263111e1dec4a2422182be0bac3688323016e43bc87385070bde064415482e70ba200940098419241503ee07d8af9072a0e7c85740fba15639141cc90a8816f01a441b8191054603ec0ee81d503b202dc44f893305ce1e0c369832323160aa417585b30b62088486986f88b9723ec57e42218da6203444f83230c5e11945358571044201b489c80270fb21b343138a7f0dee172c6a88d7311d639bc77785bb01322f5a37bc7b7207a266c79189a08d9b0ffc36684e909e6271a366c3ff1c023f2411c86f6844313041c3802702d2442c36682211ace172e4ce84eb135517161d08d6681f70644034878306ba1b4c19182a3106e0bac17385ef01f607440eb86110e521be42e285cd092e253c38640fb85d60b9c38681911dee1e0c07d82eb113e29ac3698323241644e426585ef00d20a8c154835d038e46d42e5857d094e0ffc42680750d39213641589491286252c88289448b97227c53585cb0946052207dc2eb0bde01a40c882a30f061b4c191883701f607440eb87292212221a394c4751a2e213207dc1910f061b4c19182a9106e3bdc39489370b02040c07d86b905261be249bc1911dee1e0c3698323241644e417582a905ce462c31a8a710e1a1b36279893709d21b346b389c6926f13a4529493583aa24ce2c68496925728e444788e5926a3d8244fc6af113d223e51d83ff1299221e6c685c5092d172e35c86b30b961be23c1c2eb0f06141c873845f0da214e43fb47f387a22fd23c1c19105520bac36883230a0e439c22f87290a72206a394d20b0ba11c2e34c88030e2e054a1ffcd731ace0e5474383fe8def250c1a38940892f02a4385802a8293125c34e814907fd1b3636681491e5207fc79546cd9dba07fc76d462793d630c43058a3087ff3b8c1ca8ee4863f3d844a6419180d20c7c0c883ff00ba184c32f86550cba19842c985b505620d6c095810b14f200b468b827a87ff064418f83ff0da601a430686270562199c330865b0cca0a7453587f70b6a1be42b490d7064644e426446278c1a1b4c60b85b50cc6197432b858f14d61fdc37c85690dd20c8c94384c887ff064418f86d305ce01a42ee860d056e16d460b82b10cb6244486b83a90c85064618f82eb05ce164c0c890ef08d6198490285ef0e1a0ac42e68627129e03f45db41918b260c7c1ff81910562199c330865b0cca0a7453582eb0bde1b4c17380690646089489c86cd0d72256c253857c8d9b29ac37b86f90ad249820c8c31f07fe0bac2f782e700d2164c38685b7054a132c1ae86d3106e0c8c112887d203e345c09883e30f2629ac39486430d7215f4253854b03220c3406492110f061b345de89268f070d743c147298f261c342f7835d0b8a17343948191009624ac1ae870d0f0720ac49b89271b790ffe173806907fe0ac432d8911053a0d742c9831f106e0bac2f785cd0ba629f402b86d3064644e471f854b061a032480f80b48c57466431541cb9ca641bc80681cb20a50ffe1ae82eb05ce01a42f7868907fe197c1f783d507d248d441581fb0ba60f6a1ffc31f0da60ffc35c8f2487ff0bac18f859305ce3c8463a83ff16f6345c80f870d09e601d431590051b7918ae2748ac687ff20ac18f86f70a3a0bac2c9901f15b628e46c3894d14d2298c4fd8a4914da02641e883fe863f0bac18f862b0a0e439c2c9845f0da2184c35d82eb0a0e20dc17380690bba0adc2da83570fe60d6c20883510056190c158810b0982249419142b78cc6199432b858f108a0ac415b92348c571b4417380690f060ac432d82eb063e141c48886610c561fce307879d0822435c32147838da218ac352c053025618e601383628c570c8c175850721ce0b9c2c9822508be0c7c307879d0c1e2dec22f84050bde1c3431589970c8518ae28e81ad181a467c4478b2c863f0bac28382eb063e0ac414e90e71b12174689c910a863f1b44175850706460b9c2c9822505d6439c60b928700d227bc42281af8c1a16d2080cda5061901a603481011a2a461c0408277002603d48d39161064501a60d785030bce01a408081af0a060bac4a984ff06ba0d8c02c90c9066204e20d7c0690202)) (q (ReplayFast.packedGroup 6 0x43c43d801f05c232742c68795042a1524142410180061b4c003832500061b4c09b810103ba01a4003828d109e0c848778149126a2a6400382ad03ba01a4001828d0256009c60b813f0b16036c2a583e3070e13045718af68293001c146813f054e088a09fc87b0f8e0a7409f4137851a000c08080070da60c8446d82a715321f1c111410180d2001c001828d109e1b4c19090ef05121d1415982ab020221f4333865b122a04643be801703461774386813700ea37d209bc82b1f61000e003815b000503a635986b1005a3fc44ff4003800e01a4001868501d2369c77082991932043c43d83dd0eaa0b82074c00301d2001c3fa8149034a01a434285e711b6199c2f08867052218fc0d38225034644f409b414992a62a143d84003800e01a40a48da51b4e3b840c381d9113a17bc34681cb0005061e03481491dc2369c0038186842b0a6446d4149800e1b44192822101d2001c146884f0292111c10a82b3055a488408c82398c7e107a10ac149051a03a41108f77042a014431f8447150a107a10ac28d0292088442780e90c1e001c1558665023216d42f74149851a213c3688221000e01a41c1824b0f8e0854156814906410856003828d109e0884034868901d23ddc10a806907020e0c146884f0556046431f91428443001c3688221064908de2d985ee844b0a3436889150495088600380690da2141c19088fd1531085615388db054e08dc56086690216141c42241cb8532043c43d8872834f21f475941a3851a1b4412583871229061e14c868d0a0e21ec46d8845021d000e14c8507000505260cf85071c7d03a605b853901d104664a981a281d318dc3ce40b78da2001c19240a981521a3c0ff8e3d073a38da054c0a9016e0e841d1906c816f38c41ce8e2a8153204471940a1a27a1acc32a865f0ada46bc264806d0301015e873845e800f057c003805700bb14dc01e4057800e0bac004835d00ae001c41b806900ba018629a864100e630b202ec05705ce0bac003850721ce017415482890c6e399466d817c80bb015c17382eb00d2141c873829105120174158870d0cce196c34b89110ebe2a5c7008bb311fd01761528069000e0bac2838057106e0b9c14682890252049c2f7863f0872118424b870d1c9a174c10a8d2480af001c02b82eb0011015e1ae82e7000e015c17580690a0e3c84369805d0a6a15f425084a9208e067c25391a1106e1a4c2058d090bde256c8da8c5f087234a202ec2eb000e015c1bb850680af1b4419182eb0da2015c2f780071806439c173830f00ba17343218d8d0d721c3407482a9241646d40bf405d85d60b9c5614057800e015c79091a108ea1a4c86091b5002610244f440578da20c8c02b800705d601a43ae85ef0c5e18d402e85d3086a171c079806105460aa4054916080c30bac87389ee80bb1b4400382e700d20b4c02e82a92316390c6ca8dd500da10540be405d85d6439c173830f0562103c121919f0e1a072c2f9882a80af0bac1738069087e3d442f7868907c60f840139194800f0bac1738069016e0c6c18c80070cbe1954359802d00ae017403080a11e8e100c96f40a18cba1ac42da9221003a141a030c02d227a0cac38680611fe23d1c225827e80c318fc4a7405da27a46540138d7080af3f1401383e6809f097434b4007816e20dc17582e700d2001c15182a92442013c0ee81d50b6624cc31f805700ba107c28390e7088e3934885806d0f6e25da02bc0b705d601a441b80070546013c0ea81dd126618fc2d585b303b20b9c91082a9038e09c402b84cb1c2a15d40a4862700c2269c4b38d2d13550186030869917b62fa444c8aac80c31fec40087110e82080c05085cb05e6026403040a19552078c5394057816e01a441b863f00ae040c039c54b0a92092a02bc007009e02dc2d885390f9d013e05b82e7000e49d415482a305d601a42f7828d0c6e18c43ce920b00ae43bc28390e7009e198c72184b72215015e146920b0c6218fc2f7868924ea488402b82630bb61c3426583610a3a482c903816907fe24ac5f589b3136e255c4dc912112d1015e02786630472390a027c6890cd2171c8ca4007816e0bac1738069009e001c158807300ba141c02b407385d601a417380b70632013c00382b10cce196c14d831b044a01cc28381870b5e09443e7851d0ad204641a184cb0bba0a3431888ad04b63ea40508d670442069c33990dd10021b6412a8369074e25da12ac4c9025a0952050c0a10c4e30bc4bb42559ace088438581a793c2278c0d38972844328e4472894c830f19940d74073816e0b9c00382b1009e01a402bc65b12220a742ee8057065e1f1405180db027e38fa003c04f016e0c6c17582e700d2047c2c98225000e017428390e70bba015c15b8343137619c470081fd143a26fc86e87fb0f4212445084007816e0c64175831b009e01cc2658c1705ce164c112811f0bba0a3414486370c7e18c43fb82911b4216d428e80b50ee6160c9038007030e189c4558b4916ae08846038b0917f2093e34181e30fe5088633990dd0ff620043d086dd0442131457f8ccf160108864aa8f60830f132c050c075014104c64978a6c814328e409880a11ec22872003c5b5240e132c0038131030e30dc58b8c39034f078c4af41878ce6217a098ca39148a291c4f68a490c0a1422039c04f00d202dc60b82e700af) (q (ReplayFast.packedGroup 6 0x42e21f9c6cf21de36e409c8642827f04fc90880c9043108e6265885317e1034e06986911879034e2ee85e901a506ae34c88010dba19cc5b98b69169616fc5b840d38d3a36943d781ab17de466430280d31b0d06ae34884c3035e163c32b8663087e1a741f981ab0e56141c42288530e4e3454095804b0f9a0b346b8823916f506ae34884c307e606bc2c7843f0d3a369428183890e4e345442a840103563934347863f16f61534163807523ad06ae3d781ab1b0e2d5c3028a7e87e71a746d287af0d221a643fd87a10ce60fcc26288ab1fc60d1c329811f1afe2acc3028c2289a302d439d84d089871be434e8da50d2214e41ab835b0e4e04ac08888530986141a29cc6910a7113162628fe308362acc3018ad28df31a7434880490686140c5f8845f0df21c9c08f90ef0d321fec3d0854d137e12446218fe48df31a446d28539982e478a261c6cf0a660d6c306846b082a130c211443f8bd21a746d287af087e2fbc8cc860509ae361a21fc69d1b4a1be40d7858f0d321fec306870b0cd61c7421f85330a711c2e33987af10ca1c2c3a346f98d3a1ce439483430d321fec3d086f88e7336943d788650e16361a394c4cb0802413a393c69d0e3b369434891e28e17279c3058a0e8df328445068a130def139c20d455f8d3a157a373c6070c1229d236cc6070c1227b22afc55f0db21b9c8c787fb0f962d0c37b8a8109d63c6a37bc2f319ce0d344bc46e78ce62b6c37983d28db319cc4ed883315b60f4a2afca3910ca19cc8c783d30ff61b34145860713d909e6609855f04f11b364fa860b14851afe5d48ffe8d3b14bc01a46978bc6000a0c2c17f030a0134112468f8c5e39322ebc6e70bae2e7c8ba8b9c8d132d9c1e88b8684ff09fc68a45978042008c2cb467188d20f2232dc16702c208fa329cda723c519264a68a49013227ea0fdc06f1c3607ec716463385e23a72313cbb1179a0f445e145f3820a00aa2e8c04d12dd17366578e088b9727f450b86791422285443f8a0e8b83190c23485ee8b63078c5c1458185e224ea030c1c900c114e64f38a151436307449d452f8bd2000a284c2ed100d13e60fb8c7b1e7508762c385f90439138e7558d9c89af194c292852f149509fe13f911889a3162c4968642898b3f8c30586050836308a238c471168d130e892857c896709c473c4419880e106403e41379882316c1b78be8806f04dc01b44a98cda1ce2250cac7182a02644e3449b9d0e3b8a242c50721ce442a238c2f1130d1186015849b0216130a21fce41009646dc057841d01963502218c3f30cea21021f9c66b0e8e43744c489030ff61ff41f9442f9cfe3bc220cc75905b9105605780f106f10f8e0cf825e87bb1afc2fa43d98c9201821dcc5850b810e7e1cf852f0a4a2afa1d3c4d709a2138c5bc439f92b214844ae43818c0e18ca1bfc6070c122ad21bcc73b18090dde78e861b0bf220721b0cacf183d0d4626584c117e1069630386091529046608c81a515410c7e3369072863738047d68fe71f463f4c7e48c93072a2f22091c1230839069608c81a4817b1a74493839f01790b4e6048bdb07a22fe215bc34d0fda47fa0a6cdf7029a3cba144c7971d1e3e541138fac850b3f247f0839f1c0108861108a90816f02dc4c841e7933a079c4d2427f88e21602131c3b90b01016613f826300b109fe8548e45073642b2131c3a10726391a12dce6704b642ac1cb90a884b70e4c1ce90ae844b08940c2425598423c2460f40a19bea02847d842258166031c8be422185de2d1a10bcc5d0c36316a10ac24102f61aea0f2c67f0d8a1c7440f41cba56e2cea0d3c1a7072e0e8c72f41a79cd20e6c86541a585e2258a0d1c1e517aa182c553413fa13208f209bc137027e315a0c3c8e3189614944e3414990ea21c209fc347069630ca09bc3490696305208cc2f305de266205bc2f70a5102861ca8fb280d312cc72540618cda397202cce4b072a42c202bc661009f482468a82b0800710bc0014007a08608ea001c15f00061214003804f0fea369477080570da2000c0278da7024e01a434682991dc236940038059194e02ec56084a505c10166034804f0d1a1b440018da7024e0a647708da5000e077c05d8ac10bde0b8425b8f710c620c9202bc02103bd00061ec8000809f000c0038069009e13e402c87df00ae46ec2a58c2d014204e202bc00300d2013c0038cd500c20162027c04f00ae179c00387f5009e198400380570556335c32a865f1076178403481a51d6621f40d140578a0e015a027c0070fea000c242804f016d040633f81e317e9013e027884f1076000c0038101055a00640dc8129149a1d6c14480690da2071c31f86310c6e0c8487d8e6507ce0c340cf81370e1a329c265811906f20fb429f8bd0826f04dc65390e71b5904de70a88d88203013c0038003109e0a9c41d8351009a04dc3688100826f1b44125919d064104665f98be117f642545e9404f909e000c003806905660aac48681290cce196c14d825b0da20a24148804f026e04641bf8381066e44ac190811b032e430487d875f016604fc53f885d10263fbc0e48b52827f3ec4415813f02920fb455b414986920d2c557413f959220e409f81e314dd04fe1f68216826f1b44112810190fa0c82001c15f00061b4c00383250202000c369800700d20c84180868d05323b846d38da517da) (ReplayFast.packedGroup 6 0x4e419244a58532326c2ba84b70791127636885370c1e41820cac2990d1a21ec17040a799f623e41a183cb014d003e14c819522da003c0e887cc86673c6c3e08332891f19ec33e8a56860336c43e442af94460d2c50f419585320c040ca82af241631cc8c28c9505be03640a0430185321f348b68129024e02ec63941959932003e00781950e9631ca007c2df05ba477400741638102058c21242279cde39fc1138f0085b70c0409e82da85ab129416a440d854223c20c7c18f07cd102e489843486c3166488d834d06c10f06783810b18e50476241811c871b3d8c64e864286ff1a3414c82ab03a245b44e2887b093a09368c282e0839b325412641a5824e1d820c5cd1725020b720c1c0d901b618a2075c63d1c4502fe01a803d80061a4400686d1007a14d48c8846f0ce630b43cc90dd0ff61fe43e587a10f5602fc03c81c71b2e060a05fc00308de183c877827d0af100f607186910b32003401e8079038e1b440018673231e443c3fc90e5017e0a3430880eb0c0e480c29c8c2a81d71664348800d007a1b440018079038e19cc88780bf051a18448c787f921ca1fec3e5891d091d02fe8c787fb0f9619cc887859915b624742f18b96807b1b44001853708d2183c01e90fd115e219c205818b017e117c0ad850103120ed42f183bd241620ec07582d11ff24494717418b8cc20ac410f815e8307062c0c18b15183211fc611418b963e30fc23f8c48807f00fc6a64189877a0f0467d40eb8da2183c43e831902361702071c4f109d62db2030c60900c1003600680348067185c146846901c50036019800d000611a4284403381d6000c8c788010dba00cc59382f3147227341a085e3151903ae339898512a23c6449d4033a31e1fec33980330a4a0a2c6c380b78c022a3a019ca87170a3c64509400d806a0f940e380330d523c242cc8003001a178c5b140338b320f940e381a500660dfc1ec40338006178c2cc81a5001a00cc8c787f921ca06242ff828d0da22d7c07584f10da20a348c787f921ca17fc05b8539184103ae0758b0c831317fc520828d0da213c429c8a3e816f200c37f88010dba1a9c2c290570c32363422a8566806716641f281c7001a06940e681891316062c1ec8529016e26448c7855b100a00cc55a418b8b3200340c5437f87ca071c6c288688313166434b800d034a10340c483e5038e361c784838c831300340d2860906fe255c0c48da2881b0f940e386a91e1210320e6c94111de27b436c8aba801b07341f28691038e181c784918f0ff61f2c2d28349001a0bb42f1830515de3eba12ac541139107360d282550399123e2f18c6b01d631ba12ac0030bc60a3430886d10c0e0f940e3918f1e121fe48728b8b01d62e0a0e6c3e50c0e06940e38673039a161c4348b271b0d069612a80348317262c0d2818b0dcd103655c82f313690956001840d07ca071c24785e30ce63c2412a89b51b523042247c00308de142456d440d806a103433c80030c0e0f940e38f09039a1a542c387fb0f9616941a685e318b1103600183e50bc6071c3398607039a3c242c38b3287cb034c206883300f2034c206848f175a0f948c788050e0a1fec387829913660bc46c385ff15b60ac408f84b2891f146c069840d00f220cc247451b80f200d414c851b081a034c35485ff0d4e180c56d89df231e0ac43fd8805023e1c3c38284b3842212cc0ba451b881a01e406988d51796180c247c9cb1b0d103603c840d091e2c3a09fc13f0489123e206807900b6248221ac34d091d103620686f31b0d10363008b650de61baa1f2c07900690e36614852b13690d861a48be4861b047c2a84105802a041214fc02710dd07162ca81c482d744f4016844d122e1abc359819f0aae129c0b540bfa232011c33080be8537149428d42658cf62fd20c4c18904ca0d8429f8ad684cb0dfc303853f1565062630483610a7e1032075c4f10a71038e6c6861901d501e6001829f0c221b4414683e50c8611bc44e8c0d01c60a3436886110006369432180f308c610d41e283c10abe0a6c158817b02ee206c6ce838d07d2494c132830d0f7a23f403c81888abf303407980b1002a407a29ccd8b1df61dea14dc29b203d14266c683e58c321c0c1f243d987b20f4a0c1c52d069a18ec0c1429f9b4a0a7a206cbab184e275c206429f8006178c14f44c5869a169214fc29f098a034c2e544c5a31e1fec3e5829f01a61a442628c4d0b9a313a262d18f0ff6131428487cb16e232bc5414509a31e1fec78d87cb16c632bc54044c581a6463c40086dd17222bb41a08b92853f213c001855f0a6a11bc04f853b1b560bd47908291053e06641258449005a18dc8d044c38db21b3221fc13b246104fe025813e881b182c6c341fb81ba45e2037c06f03f638321f9c6630cba3a5214fc5351a0d071614f81c484c70ef4131423996fe106c5b640f581ea090a0d5c1cb0dde0dbc577411184ae1d5a069c691187a1a44088829901a617a400185088223034c158852f0bba1a442f487e9006a271409581110472034c15887e9087e14bc01a812b021604442c990b90c2a177443085e91a2a271408f86910356474432e8657035a43bc172850705ea345c42980fd071209c472683f50bad06ae8c787fb0f42044401a811f0d220d0c209840d07e6141c4df8853092206aa21fc0d3056218543f48c99027e))))) (q (q (q (ReplayFast.packedGroup 6 0x86c1fc835906ae05c44ec83d507b6017c0488243076604e401c840319ea33cc22e84c7031a0442048d28107b6017c04883eb23520294209822f005a116c22e83e9085603b41248ef9098e1ba4149844508da0cb41eb818d0c3d038632e81db090e18540ec8241165203f48d480e10271121e2f38486891f375c8be44798bd6000a21fc5ef0012218c908857f0acd10be55e86ba863b0b9c3fa41b585ce36940da927d1a2e0c72007c2e90d0e000c21785e5001d10be90f800287f316d4358866887770e3c2da868f0b1e1ba21ccc66b0bd2463c4558c78844f16cc1ae41f3989630941a38bf883db089c21740d981b207b46ff83971c0107b61cc839b1fc103667e88dfb07463f4a049c017005203dc1dd80d907f20f6c32e86550d5e005c0138029079644f40498513129e46bc31f862f0db6131c2ed832b0b760c8c57740d98d5e1ac463a859f03e60cac0168e7d01b209ac40684c70c8611ac2a981ec87f30fec01643bb874a005c07b802907761c342f081f707f20f6a1fdc00306090fe65708a0d03c62d5207bc27700fa032c07b918d01d10eee2f38b58874b000c01a431b80062bd2183c1d901a50c0e174804e854b2a6c80383a3072e3832144c6031dd9096e2b887b48477000c176422b8bd2183411585b507760384321422b8a1614343214225980e186c60440058d1a00120fec6b523f906c690481b083cf0bbc7a041cb85d21faa0dec62d22a106de31285da834731b459581e314c5053e300866d1d9e39842f88343038e1b7c033414d8a4620fa0a5c66f1e150516336860b0f961c4430e8ce707f608aa05cc305005901b63468556809f000c17685e1000601b4330804f060a00b41e5832b0356144a036c00305da1a8c05c800305da01b4864857906ba0aa41519209029616540a7820709ba0514885414b800615e418286ef01720bb403690c906ba0a8c9048c7b0d363e5c2eb84dd141a42b47259031216207fc83485d10c7e18c476190b3216a0fe439a40c59f923f4c1ca8e0080db000c17686a301720aa4904857900da17040d1406d81720aa4151920900060bb403684dd018a16547b781ca818b1bbc1828fc080db02e41549209000615e4877814d0dde0c140a5806d028a031c76880c5195a267a0a5c6ef060a052a062d0ad1202079a05cc0c500060bb42bc80b9219206c41ae81b709ba13fc0de8f6f040e05143ae863f0c6a442c0bd8243060a0a2402c41bd80060bb42ca829d054a314a0dbc5790172000c17690c906ba06c406286a3029f1a4c29a880f2192053c14e82a50eba0894726414f8c6a165205cc0c5000602e40a7808101ee0c1c0b38049230e004c063816501920c0c17686a3087e09cc12d414f8172053c27f82b1053a068e0a1855e829f000c17686a3017203142bc800321de0d740a6c1cb10ee3dbc08140b9818a15e400182ed054a345435289c519320e240fb80b9029a137427f85950d1e14e43ae840f16f60c6a0a6c00305da1a8c00182ed018a15e435280b921de32640fb89c51a2a0a942ca869b0a7211543ae851d223e19a42c1814d1bde224c41584c3074a0bdc3718a06829b37bc449882b098616fc24792270dc629742a18a54817334541528611029e13fc2ca80b9035a05320a7c2a50b961a8c05cc611017216520a6c63f048503160a780c5056203d4001829d02860c1437782ed0d46052a07ac61101e9052e0a58478818b000c17686c9029e206c2bc8ebb1a2a053486483f70d2605ec26e84ff0a9a1c2411d80c50c7505360a78ebb00060bb42bc86a30b9a164c0fb86a51a2a000c2e5863b0dde0c140a681fd1c95053e0db81a30af2000c17685c102861a8c024855e8297374c0a7814b1bc106de0d1857900060bb40db81a30af21a920d1c00305da1a8c2bc800305da068c86481b10c720ac414e81bd028618ec2eb84dd0aa9175e40785350bad18e60d181b100060bb486485791d7629fc31d863909ba155400181bb19424934377900a8aab000c5bd817902ae155438480c48c7728cc5008a35105604d42698f5a8c73068c29a800305da203c2ebc635128d068e00181a3060a1bbc2eb84dd1f81175e158829d0286157c04091db1cf5068e2bc81a30b9b13742a687091fc9068e2c981f717c6345400190ef0382068c2e6893f14021cbc50f45cd800637bc31f817902ae155c081423b8376328411d41b19a2a059c04082b1018e06c22e5c6cb21e117060098638855f0abc51445bf8cda19bc52740f582ce03d404042258712005c112817e8b4f03243c641cb860a072a2cace4d0d363e5a0e5c05904e62bbc54e81cb06de04842748f1e8af3000c2f382ec8acf1ffc0ec866523a1157e476910a8ab744642038d6105b90d168b6805103aa0d141b8423f8f7649cc11f4551974a2f6c2a0c9ab155a09d43a7453982ae18fc4b2452983b21f3228dc687001d0fce32b83f2887f126c6b98391087b10f47ba43a59456288c1d28a24868b198c32e858f0689095629f8254868b1a341a2843f00551036346840c83eb05e40ab8556837f18342d381bf03e90476150811c8a2b162428a4509a2aa35fa1adc35706b60d12278c1b3071912ce03a8be8893b28bc178894c87831a2c1e042db8da2178c5664107832a1fd416d800305321a3416e82ff104e0b843688da520ea3b840ef883b0372127408383e7094a) (ReplayFast.packedGroup 6 0x395403740838bd2177401880050c1a1b3c317875322ae1ba42be81031a1e12b42578017067612043598669021e16d4151822280d317742f380310bd20014078806902063c4c317808301a616cc05a84f3018902d67e78fd309d62fbc5ef83d1179d020e0418e571cb6397c16984e9042d020e7e782d300ea04c2034c5e90bce140c034868d04763eca034c031088a183412885e70bd2140c03480050992120c240866306d603c401884450c1a1b3c68780830bba183400182b1055a091c066876503aa0e34172408386be04ac0ee85b480d300c422285e70bd20014078860d0d9e030c03480b50106343c60b82a71a65020e306825080d3030c2f385e90a0612c42658031088a0014078860d0d9e15d40c785a90b2216ac06982510216343c0958003009611c409f8a1d15ba01a40418beb0459030e2f385e90a0600c406180cf8006478a061c4450b5615d47d980b5858a08ea054c9e313aa0f444dc40a38a06040a041cc2502a23052037c9ab09d2271a034cebf135627544dc8feb138d00ee01a8b9902ba3e62018c5e9000a183436785dd23b63bac0b18102800b01a40789029033e00b42ee81830c1a1b3c01d85e700d217740c180310bd221dc051800501e214ec1158b9905a228dc054836f1fad01a601885dd0bd221dc2f380a3000a14ec078860d0d9e15748d592db00de08ac5cc82d100d215a451b80a906de432c86781a7073a020c85e4069806246ac03492db1b1a155c06e86cf01e240a4184802d1aed02a65cc8c0917b614545fc40698bce03c40348add0a5e00c4002853b0c1a1b3c0fa85e900123afc08c85dd173219ec03781831a3e3fda037d1ab25b6190a036c46f000501a6002908e806314bc01880a3018603c400285e70bba30f41158ebf01e2179c56e8c3d02322e6429d8b750cf63892018c60d0bba17a41bc80810d9e01b4306864301e240a42ee85490c5209ac6dc85e70bd201a40698a1d065a00c42b481bc806317a43068b7b07761d4c03782a512e20e6c1cb803080d3152407880a301861774367806d0c1a190c2f38c3d09a217a42a585ab0b66071c314826b205236e408d80b5006a0b3c1ab8a1d01f61ba425384b900d20a8c054406d81e240a42a4860d0d9e11bc23a856b0c5e18fc0368570818715242a5860d0572030c2ee83788187179c2a4854b057230f4078860d0d9e037c468835904ce15ac32140a3917a17a40018011018601f4002860d0d9e12fc2ee80cf098e00ee6b78642800b001406880c30c3217a407890290c1a1b3c01d86430ad601b43ae403b8bd2000c6df400581e2001401d85dd037d00ee00280f1044a15242a582b9045609a42f385e90012162c01d860d050217745cc902904ba129c25d80a30f8a211401384b907da16d40b282a71dbe26e212ecf990b763eca112c6cf0bba17a443b803b000a08ac13485e7173203c429d822505a20dbc3fb8569042e133c849403b800a08ac134852f0bce1b3c30682810bba2e642f4853b01e21f941128ebf04ba21dc33d82d1007615a43fb403b973208941b7826f042e00ec2678d6d0f5a07cc3d084ec84bb15242a5860d0fca1b3c2ee85e901e206fc77582ed05321a3412e84ab04be0b9212ec68d053e212c8f191d5138a0e1c72641bf84ba06fa140c00504d215ac320426f8a1a2b7a134c5e901e240a430686cf005a0a040cf800304bd08ae2f480f12052034c11585d10a1a2162115c0d303b2034c0018157006a05e42d580b586e2155a036c60d0bce190c32e802d001208ac0cf882906b224b2002c5e900061b3c30c860d0c8615ac23280f1000a067c21740058d9e18643068643052e179c2328c0501e215ac2f480090bba10fc05a902900da0014134842e80db17743b388590fed001630c860d0d9e179c07886430ad617a4004829708ca155c60285dd087e02d42b69029076601b48ed800510521fda002c02d04de001425a86ec8767183436780f10c861194182842e86b310bc16088d085a30d6463240f18bce30f43d4846b0a66183436782d10bba1aec457865f0cba198401c83f91e8e03c2168c5330c1a1b3c35d803905a10ea628e84fd23310dfe3ec83a906fd0ec633d8d3a86ff0cec2da41a7834e433a1acc5890cf6306c63086030c361f82067c0cf01a218a21abca3b17b62ab44d58ba5013209d465e8540865b034c5ac42d188d6183c2d985dd221a013420a42499e3a36ec43c40f18c1e108c2b780f1084909068648fbd06b908be0f18f98845b2ab47448bda83df0d0c168412588fa04920c5d11d0b7607bc3c0405f8f9a075c02f868703a214a48b682990d92178440b916b0a3608b465b837f02f6062c44b422d8f9a074429482990c6218fc64e82dd05c2103416a819b251a12bc742859708a60ae20edc4f91f31074e2f6800280c3161403041a585de09d417b8d3a831b14cc29a83e482bb0fb452481e3162d056662e812113c5044620b875f0fca02c2072c44101c903b62f7863f0b6634da075c3b5095a128c35e40e587621c92070c719195d029623481a4812303ac441405f8cc21954174922d0ab6056a01dc4cf0d0100e6359848707d6185410d80e1250200e40e9822d0b6608c468b8f8102ba109c91783cb227a142c289920d07de27641f483b3098e10ec01d815901c900e60709281090e339467886610cba195432f83eb0c2a)) (q (ReplayFast.packedGroup 6 0x8b611682ef0b3608b41778a0b045e08b434c87fb0f96086c65785e312e908be28f86090d2208bc3898db6845f147c30486990ff608b4177822f093e2cd43fd851f0c1234345dc422f941a3434511422d8ce6147c30483d28457119c104422585fe1cca0dec60f23e505ae0b58285073a06f20b5c16b1bf105660ac815a837706ec1988d708377056c89c802c80fb056c6b0807c82d70a141d181bc803f04ec241801f023a1a3422183aa803f007c09d868d02d60eb46d9416b877a007e009801f004a05ac3528c1703760aa445c416b804e05ac5d3422389060a84206815b0bb105ae0099187090604ec15080270d1a05ac2a7840d02b648e4893416b8026461c241813b0542009c00f80250d1a45141118db308c20a7c2268b7724f600e40b5879284470ba4002850683770d6c2d6836c82bb15d43f841478376328411e41438286138c0098146816347fc327815c815f02bc07e80b0840316cc64241f5893617143db41f38eba39320eec6b300ca117a021c3db008603da0c5c257031507563118e3c8397076415541bfa27e34543f541bd850a37fc1d08fc6834f069c215874c834f3f442198fd8834b181c3e5852d069a0c3492540e181c20c420cfc81900ed017e174805e831f13bc2748b6c82e30aac1a2858d06e105be309828282c719fc0d2415d8a5a10d2082c02102090566023841882af011413f4151877e05c20a6c65f0b71052629682b68247183c091413f89d2241a09bc38f0c5504c602a8a84824b01541d7410189ca47fc1a6864681f7179c5a940f58c02137a01cc6af007103c66388b2e81cf162407340dfa41203d2051c7a124b60492047ccaf12120d0202dc05b167e037c5c7808f171200f46d2918f0ff2439417386730146228436882db020e2de419082f5238e1b1a05ac4f9045d016e02d80df171d016e02d830f0d2202d202dc05b1712023e2f480a280b7285406f8b8f231e201438288030e2e1fec3d08299011e071c0e48a890562047c02d897f04220804071815480b7028c5b6851f01c6016c0788490811f037c5c7918f011e1fea078c3431e2e2d7a06fc5ed0147285406f8b8f209e03c45c5867521ba201438280a30006034c0ec8b3f24de2a22078c5dd0145037e2f380a3971203c406f80a281e32d445c784f30d321fec27987a117122db41a5823881bf28545a882e900ea37d49048d150395030e1748687053201240ad895305b1028e05f8b8f014617b45a840a3942a0e3c57580bf171e000c59f80a30bc22e2a05ac035171d028e0418b8c811f1f2c6cb8b8c80d32df409a8af2807723a463140318b0e12a2002c0f10bd2028c06980a90062262403481d9000a136c13c8f60800b03c430686cf0152177405180d30bd216ac018803b00d214bc0ec84d103ba00d44c48369000a36bc5f7812b1ec205241b88ce513ee2612034c00303b22582018c0c3015203c405180d30b6600ec1b485dd006217a430686cf0006076426887af01be01a41cc80b5011e33241ff40df8d4e10c205ac6cf01e217a42ee80a301a616ac0548003006a0a6430681d909a207540ee803b06d2001403480b51b5e0db4095816913ed02d607880a30bd2000c06981d90152030c3d7839900d219ac01d86730d3202d43fd874706de42843028ab08187030c3678005099615ec35980a301a616ac2f48003019a00d41b88bdc81871b3c00284cb0af6040c31f80a90146034c2f4832303b21ebc1d440b58146177407883d30c062d8a054c5e7187901a605185dd0bce03c461e8069135a270c05a89bc80d3179c61e80f1014600ec2ee85e9000a01a43788803231d01a603480a9068e26844d380b587a21352054c66b0ce626c44cd8941136a186c23e84e706de45c41ca858922fe26bc3fd880110060bd48d886dd0e2e0a541a0887912d2078434682e5025a054a034c0a900d226c437b899a8153269c37b89d080d325f41e880690f220a22051c5dd0bce17a400280f1173244d461e80a313c626e44d589c713aa02a41a382890fc61f9c3d186e500d1028e2f380f10bd217745cc80a3016a2e6c30180c31896294c1278b208187180c89a80c303e60d1c1e88a3b02022c22061c6030186037c0d18b2b04ca020c00186268187180c30d85890262298c144909f01861f9c0b78ed6816b028c07885e7226a17745cc85e9016a294c51d8a6314da0d1c06fc121018502d605185e7187a177401d80310bd203c400180b481870f441478c7f051102d689a80b5181231741a3815909d201d475140b5973202d43138ba517862eec14487e30f4613a446e40b585e22e6414c80b518962fa409b83d1029a1a3415d818f00ea328a05ac60302961b7c34482888147179c2f480f1149230945ed8c15024213a403a87011afd020e30d83411b763762034c60307fa106c22a84cb020500ee2ee85e9000a03c430686cf00d2020c31f8d0f007632644e28003070e055c0ec813e807701a404185e90bce177401d8027070e000c79e8156807701a436780050bd2020c31f85e701461774223803101e206fc09c8d0f020618340018f3d23c613440ab84bf0b6603ac42582a30075020e04185e90bba111c2f38031000a03c430686cf0c8630147b7837f0fb216ac00b8c3d01622164128844710b212044e280b50a2219a411d84bd044502d64e28e3f0546068476f8fb900df) (q (ReplayFast.packedGroup 6 0xcdc025802d06da0ce4171838b01b60504065808106a61a1c2f78005035e1414266803e8097006419d8339002e009c01180290532000c8c3804b00fa0db417181fb0715012e14c82cb02be0d4a00cc003009600643ac808080330064001804b03f60a640af80eb0709006607482e90096000c00c91e3241202ba00ccd15003205aa025c8850532012c2878385071200b406d85d30b8e192a025c8850532029c25784a305ca03941c18ff9009503962238387005a037489340a78032029c0b5402f870e3fe401740a7a412020468a80cb247600bc1c340198ec61f64883815f003200ba025c299095e38542ea906a805f0a6489784b70ba641aa00cc63f01e6000c06680e90fb2441c3b1815f0532012c0178019032e029c072804d004a46d2072c0030c2208fa053c44101e6006429e8003019a00bc07487d905d20714015810d23c5006607480f30096000c06687d90ec6029c07282a9003207143dd8bc50a6e14d410340e5823a4582053d10702be029c074802f0fb2441c0af8885015e171c087402fa20e057c017875c814f0a6405340af8592157a017c00301d203cc14c844100961d8c3ec82c7059202bc072910702be0ba435c85dd01f20b0411f80eb005e0aa42af402f966e00bc09b40f98d72039400a82c9058e441c17480f90486151408885330a0e439c57241118d72090c10383e504a237bc01789fa81f31ae488382a901f2081c128855e81f30ba4299848481cb04a40be40af802646d2025c7630096441c0af829901ca46d2026c4970b1a077a025c003019a1f64883876302be0a6407c804d00960aa400c8497104a02ba026c2e900061d8c07c80cd023a00ac02691e281f3441c0af8015035a0442079d107088203cc07c81710db63fe2072c48301c905c60b887d90ec60a64001875920d612dc07241718ba61f62074c0e902e222143ec8763220e056c0b98003019a088c14c81f10bb200ac8768bec82e322143ec8763220e056c0b98003019a088c14c8f07096e05c42b082aa82e3000c7e540e9910a05c413b808101960e1c1c280e902e648248fa417385321fc40b982dc81d3032c6b080e882e3221414c815b037206fc14c85ef07120e1c0688170837f221414c86c90bc245ac1c484af094648c20dcd12f0b8e174c83d8f851e0e066c25b8140828f31ec0a341b5a40624740da8349184106d62d1891d18d5061606480cb061505de17585e103b505ce25b85d881df369c8c640a7888203ac4c940a385de0182045c0a3014e1f043c340898dae41e2043c4b314a5021604280ef02ee22ca042c0ef010a021c8c787fb0e1e24c400289290e4202a4421408781de34ac07780890fde177440480870116496c48d86f51209022604580890bf902160b9852f01de021401e88a6810b021c042808905ce369c0da8ea123023de20b9c173000a232c07788cd02ef463c39886fa82e7232407780870116463c3fd925b03e503be0b9822901de2db448c81b911920bc4043808b010a11f414d40ef8452021c045808901de1f9c37e81bf000a226c29286f50a3214ec0bb82f10c8a344c30187a911e905de0dc88c481df06140778177037f021c045891f0dea242a0bbc08b011205da077c1850116022437e800501de05de2fe81cc81df03bc0df81b9119a247c49882f10a4a19b4310860721de23da0b9c229037205cc178888c82e714ac0dc8087011602140bb88c702e6158a0bbc72102ee1c8a115c66d070108a60778834830b248c0dc88cf01de211c1788087010a14940b9818481df03bc45d4185810e022c37a890e81df03bc0c241f38ac6231a0e6c5e10fdd061602d81770f7e226c29f8cef112905de44d9159010e022c2b140ef8a6a03bc40b808b010a0224678817719760734662417799e2402405691831a2e086401680dd103103be365808b010a02240778cf1233632ec6ab91af0f0a343a077c1b9101e17b430781770a6a03bc27b830305660ab414e818481df203c2ff8229045608b407785350bc207cc4a38409002e1f62116c17704c108ae2d7835c82ef1b2c11581770a6a09020bbc11f101e17fc29a822d00ca458c11781770452093411c863704650936424885710b62144177852d09d20d9a11cc23900ea021431a896a8473022c042808907c23a946e4854703fe3a6a119c08b010a3ab47588dc1072a0f847574229810a0224460886b141a235c46982ef04ea08a40a5422f8a6a06048b18535045a04a440786cb0d5a13dc1818087011208bc1198f78845f021c0458f7a845b1b2c115c4fb04561b2c27d85350252049c356818123be15ea0e6cdfd091d06fe6728cf08373074c45d417b84be13c416e415d8a361b248b586870bda06fc0ad82990f9a45b4028815d0cc60fcc39f817b10f614dc40b417b8d0e1b248b585ed037e056c3e6815d0b0645b408f84cb02f606e20aec29902ba0b54126417b8f9a45b402886c922d61a1c2f681bf02b6030c3a2800f0532198c1f9873f021604f4257887b0c22205c46c817b0b4e08fc0e641b98bda30045f2914717ad038e116803d043616646d28da705ce071c788811f0532038c28f86090ce6463c87b8f090ff6193c3d083a709160f045b840e38a3e182410d8599017e1a341168da50006369c7708831038e3c4408f81df05ea06e478480e30d323a443fd864f0f42122c5b8837d21d5) (ReplayFast.packedGroup 6 0x146001800b0069013600583a500a20134556405197f2000c0058a0d174a2c243868d3d000a14fc5ff404d8012002c386404b8a4a1872024c005141202a4531830f093a1c1c532403f84aa10da01cc53f00b500de19e8642801307642f485e70a5e1854004808d02de002c17681ca801317a400585e70a5e0bb430a80050bba17a401c803702a2002201ccc9f0b9e07e46508ed508ed00262f485e7001217a400280d30bce177401b8f9901e200e47cc8b9903c603b45848b1708ae075201cc0d3000a179c2ee80f10a5e2824517849d0ed614fc0d140378bce14bc15f402f8bda002a012c5e30015008e2f4800a80330c147d74015810a0272005c01500160ba400c8b4d0046438c3fd87cb004a0c1c5a9802f0d9e00dc0e38d9716ad00de06f86111636063435d850308bd00be0118025060e00545a9801916362d3433b829916ae443c0e382b1023e147c6548b4a804b005400c8b4d0006008c87188050e0a283453f926f1669008e00a800b05d22d6200cc01516ae008c0e3801500322d4c2c3860100160ba46bd8b588047005400582e905322d641588b4b023e22c45a740198bba005400582e90bde2d6406983070006005400582e9004617bc50692090b562d640af83710cd6147c461886d11ce4132005c2990016009400a82ad023e2d645a78b4b17ba491a005c0151122002c14c8019055606cc001868d02b245b40938129004a0db442585c90bdd0066346800b004a45b400c85290f9a17bc0eb84070b92056c0874019a2da002c00a8299112200643e680510366461403e804c80330054448916d00160a643f8813b1a2a056c1558051109602ea005c00b032a0062005c0030532006434682dd019a0b8409e840d00160094155916d0252056442585ef0e7e10e425b8e4312b618b4317825e8033006401b916c80330a64012802f00463c1c34582dd0336002c00a8a0d000631f40fd875906120204136815b1a6e05345bb86cf037a006201bc02505320f047ed402f802a2d3401284d90a0a3ee2005c0250532000c15685290f9a01442f781d10d163c1c16e810b019a01f40cd802b091a43d4005402580be1a1c14c80250d92178415580030c6e18fc0bc829902f5009600a8a0d000600bc01282751669009600a85e716a6283401781c9000600943ac80810d0e0a647fa8e29006e0b8405d80511a8d00de2f3801516a6283401781c91fea20ec9058003004a1d64040815b03f62244343829905ae066c3de8f990f7609b48229065035200dc01c80c1243500e683282b520ba3df40c583cf0652416a01bc38702ba16ec82e402f802a29fa012c5e70d0e0a643e182dc803300545a9866d022a000c0f581c7141a00641ec85508033070400ac02f006e00542b980490eb9005600c8015017a00941748003078d00de01282e900060f1c00c80371bf200fc01b8019002a3934024802f004a0ba401c82a90c6a1f9431f83e52426021c3e9807509d219247624039804a0ba400191e3005e006401f80151c9a012401282e908ca1d7431a825b0a6a229401c806f06a206840fa403f80320054726846b005d00de00c80151c9a00bc235802f002a00dc002882b00ea37ea01bc019002a3934024802f004a0ba401f82a908d600143ae818d006d00fe1c9839500320054726802f004a0ba4067846b004a006400a8e4d009200bc232868f0c6a096c7368e6b0d820164164803e8093015c0af402f804a0ba401790e70073006400a80c51f923f4c88383911fc100be01282e90a0d009600c8015014248243e64023800a17ba00cc0230bba008c34580490032005414c8025005e056c90b87ea805f005400c8023004a0a6434582c9059a00e419a8ba705610096345802f05920b3401280398cba06dc7f840258d160092011c0150096008c2f38005001200e2025c12f0047030c2f74019802a012400c82e9004617bc0028009090a00e6024815f0a0e03643ae8411182d008e011801905d2000c8f1868b00920a642ee815f242d008e00c82e900461a2c11b402380320ba411b805500320aa402480150532000c15a85b70b6617041b1835d03220b6409280230c2e1abc22283cd076e00b442c845b0eb203fc11a84130c860a4c17e846c80330a6400c82ab005f1a2c024815b004b0a6410040198532006416f8687046e429200cc049003217bc00285071a99006614c868705c246149164015804a005400c8049065e221414c800302be00e401780cd079e2054015402f80320cbc0018299110a0054012804b00a600ba025c039065e01240af88850532000c4ca8055009500e619788850532000c01c916f01ba07ec78782e480730cbc4428299000600e4029c0dd03f60e0c85d4039865e01240af91ad070e16342e0402580320cbc44282990006009401c813b022e45bc287866903f600b201cc049065e221405384b7193612bc0dd4025803200942e39192804b006400a813b1d4e197419788850532000c06880532259005600c832f110a0a6400a8021004a00e432e837305b100e60128049065e221414c8039014e12dc25781bb0cd1029e8b780db028100e60128021002a0cbc14c80a71fbe0d8c12387cd05d2140c70a913d005a04e41f480390d85029e00a832f1a9a157c17482a90b2600241b14053879e012e029922d23c5006600c80270676005c14c80230052)))) (q (q (ReplayFast.packedGroup 6 0x1174289842d065211643cd920f0eee0dd448e8041017a018a061c035231e0a643fd87cb167206945108a9520922eba05bc6010c122a3a025c0b50b3200340618525009623846c3404b8a4a463c3fd80b50cd646e405b804a8187463c3fd80b5213a0a2c4a840bd8a42361a05ac193016a463c3fd82990ce61f2c05e82b1023e03068ba800c817b071c6cb8a9e8177129439b8c9a816b02d447940b98c0e131205ac2b5017d02be1a380428147028c358828d04fa090a053c6b30d62091480481808147057c050c1610d661abc19181671eb1027648b819e808b1b4c29a8003013a059c1308157008a13d41e19141223230b479080cb0ed1027629a815f2479026e15a80b51731024e0148104809b0134030408983a2164a02cc6bf00b1021e72683c90085020e2a68d0500b501e6354817480e30a6417383c080df1a4410f875100f2478a032c53f001901667ea8fae801b01640068b3c80b30164001400d80e2179c5c0800d15d200bc03840598bda01c2006c087001a01c4364806f1c46016451f8a4b061e0ad417b806514b6139404d406f861e01c415a80b90796016417b8a610bc218046478a5e80cb14d434983050bda0194195405980b2020c624807100b2021c0f182b50b6e1844006814705ee166418785ed008601bc1fb80df069601d470c40598112021c03882f7056a0c3c00685ed00860164633806f0a6e308462384e10665016629a86930172024c02c83e6813717b4199804281131784038408780e2021c4f9808915a5021e04382f7056a0c3c04d91c103921db43e5851d00e2178402c8071036a17b4021409b810e147403882f7056a0c3c02c882d1495016685f83050bda0162043c2f7010e27cc5698071011317840418ad0810f19b404d4071970a021c0388b86810f2e04054800c809f002c027404d80be002a007c34b0085003600685ed001d00360068b86801f00340058003001e298c11d804c80a70724089400f8006002c0218087013a003c4e78b25177e311403a84e9024205547738e96801f000c021800f131e2ce409f8bc0801f010c04e80750016003c4b68a7716320d2c2749244801f0bdc021800f06261db43e58053137a32444e94053801e0bdc18987050ed614ec0218053099613a40c780890456341460540899a0a0222029c00f05ee0c4c3b787150ed614ec021809d00ea05540a98121026a30ec029851d0a3e1b2c8af40538086027403a800f05ee0c4c3b7871502aa04840298abf01be1d2204ec0030016010c043894514ba289c52584d7140a0d2c27481211a423a5a043c009010d02264818c0b0a6226f2043c00d0bce2b5453185e90086002c0018b2b1786470413a876f0e3617740d1807504090036006800b0bd2463c3fd8087001e2e04543828b0112135a006c00d1702022e2f4805081131a9c0438673231e1fec1cf8f190111021e04580870c022e12045c00f213a361a044c00f13a63dac6244087860e2e02007c08b23de284c59e8087170e003c0bb85e10b622ba2043c08b170247bc59e8089001a36940438b84811747bc0458307167a11e45c3408b950e0226179897c810f463c3fd87cb038e365c5c08307150d01c605f86730d2a1fec3e58d97038e0a6430087a100e20ac408f8b5d01622daa038c0bf0ce61a543fd87cb1b2e071c6d28587234a01c407a8a8721361674509407192fa02fc33986950ff61f2c6cb81c71b4a01440b683e500e214746c382f1167901c630784690bee186c2f18b82802b09c418e8015173626145a2918f24ca084200ac087063a002c1c786010c06228c4c083f11682209c15c8cad1ace10f4038842905f60be400a4087916a18044544085889e0962030c2cf060a260a02ac4e500a9017e05681890bbd0136021800b127201d416783051c69010e02680430bc22d5202ac53f0115014e336860903cd010e001805500a61db40058043160e26a474b8ba280ab014c50687d700160d04570405380860fd402685e716a619b4005805f00aa16dc029861d039e18045838ba3141a051c5fb81e301be0f6c3b585cb0a7e2ff2021c00b009a010c58080610a7614fc2a18b03216e2d32030c04d00a6017c0218b01010a186c2f38b530b0a0184354867b0fc20ddc1e8810921922bf2021c0850c3601342db805f141a179c5a98053028e078c10e8083008609241468b9f101e14fc5d04085809a16dc02f8a0d0bce2d4c2c28053028e2c1c5fb81e30086203c8648bfd17b204045f3406180c22c1c30d858900be015402685e716a62c0468d83d1029e2bf2030c00300a616dc02f8147141a01340f18043101e01845d18bfd0ed614fc5fb406180a616dc02f8147141a078c0218055009a186c2f390c916a6073c5f183dd247d017e02685e7141a01545a9805f0146002c53980831555017e001805f16a62a4c02a8a0d0d3e018202fc5e70099015628e804d00aa017c001800b14e61bbc037c3050d92206c330832b0fd203da02fc2b50a3a014c02686c900061aec377830500b3015c195405580aa283402685e716a60164070800b214d0166005831a80ab283402680fb0aca000c59a405380a6013435886b9102d014e35c86b1009a42fc0298b5300061a7c2ff805515462aac5528089029501565ab8a0d00a62d4c0e486b90d62013485f80030d3e2d242fd8b4a80a71ae43588fbd0099) (q (ReplayFast.packedGroup 6 0x1b629a806d013d007e2f3801e80870e5402140c38736010a060c3a1008501d603a8042817f13a402140bd8726010a051c3a30085011e32a804680e301c46d340938a56024a04dc5270fa9011e023855a81270bc40ba40898a5a102a024c3490085007e024801e80ef13d420040338006006c29780bb0da20a3403b86110bc602d423486430c3217e43eb8033104202242288d9d001a0c943d482f5016a0b9c33d83b920e202da044c5e300ee11a414686d10c22190c08d8d9c80ef0a3430880bd1b1a11cc04988d10bc602d48e48463017e0f14368800d2042026c6ce8917011214f403b86ba812702f42f180b50c220a348e48d8d08c611cc05f86d10146003435d809b011302d429780bb0c020a3430880890f9224740e38c0d203e103c0494089816a1b5430d821d01ce022205fc89d044a20ba05ec5e3051a1b446ce826d064a060c3a1409b80fe14bc05d828d0c2214fc1bb40018002026a05dc00117290136000804c8077000401d406180020182024c001009102e600084a0816f00040784069800201a205ac001173102c60008470815b000408c40ab8002061a053c001042d02960008220813b00047b9409580022c8a048c00116f902360008c62811700045a3408980022c5a043c0011761021600089dc81070004590407f8002299203dc001158d01e60008ad880df0004550406b80022cba033c00116cd018e0008a9080bf0004579405180022dd2020c001116d00fe0008a7a807b00044cc40378002261a01ac001143900ae0008aca804f000452c401f800228ba00ec0011411006e0008b9a802f17a441d40018116000200ac5250019000600a800d0ce600044c08da916dd0056000918f0ff646940068b93002a2d841e8828900a2178c5c84015802e003400d801500be014200ac0011102005405e8b6e8037006c00b80450081006e0068001006a005c1d29191231e1fec92d87a108de30b429d8b1b0a6a145c5b7401780b600348c788030dfe202c0008c4c802b2e4c3028a8a800302fc8c787fb0f9600540e380170172365c0008b64802f463c3fd87cb002a071c6cb8b72802b014400e8001011a0a641588015023e463c40186ff0ff61e843e5800d003602c400b8b6d239a202a00dd18f10061bfc3fd87a10f4e35fc4058b6c802f166400e800107ca023414c82b1002a18448fc8017023e003400f82710036463c402870510021b743fd87a10f9602c459c8b6d041e0c5417a8027050e0a6415886110c7a18fc10a82190052070c5b483650175009e2f181e116e621e45b8401f8c220a64158801b047a4a046f7401ba46e059c12140178d5e1acc00b842f019644640af4017801a1d648d181fb2232027200ac3e50f1218443f286cf08de00542f180171b72116c08491c8802f40a4687401580de1ecc0c24001817e463c3fd91a50f96007430b83eb04361a440288299071e00f400a8029004e0c9c1aa801b003e071c01589c508d200dc32d803f02d2057c00b841f083a488435b864300f6178c0c180630926417c1bd8583034e1684000878b0f1e483c8e287791f3a08347d340638d2214040a0855e802f005c0148337067e021c1b68500807f0d540138b0521de10043ed92210caa13d41ef91c90bc64a4c08d81831a3100ae1aa8f16803f005c0148299056202944e2401b8c02161c6cb81c70562019c4e24015817e0a6400e918f0ff61f2c00a8d97038e0ac48d286010b0e1dd41a1806700a2164c01e8617048a02ac01581671b4a1a4400f86ab0035007e08f87db0a3e00346c388b112410056028803f08ce14cc00e80bf007a018c0448015015600ac30b801f083a449493d8dfd089601ac91091c880d714cc07e863d0af9007e0068051231e1fec3d0801d0686007c58d841b16e500fe00e80510d2202fc8c787fb007a018c00a80ab012a0a64387851f00fe007c0358b1b0a02369415880830cb2047c06b8d8700f200fa03fc691003a014405f918f0ff61e8401e806301120054055802b02ce0a6440287050b320034046865902be006c03f827124420c5c1588bc701aa2ce203fc4690246178c41e8501010a0f2200dd13d224a19c46d78500802b00740288691017e00f403180890c2e166412281d7005601ac8f3851f00fe1adc04686591b0e006c154861701120914234841f228637f406e80db1cfa07ec32d91bd0029006e028801d0c2e02fc01e8063011209140358299043621ec234917b083e449400d408d863a007203fc61708d2109a035c01d03ae071c028918f0ff61e843e58343003e16842d28b1b0c9e1a9c2448b7280c70a648fd80ad00c6029c0484063815a14dc0e8807e807b00748c787fb0f96185c04681c71b2e22d201bc61724fa08c488681fd083e1acc01b8e7d00d6094a00fc01f025617ca00ec01d007a166403180e300831b440288da505ce11bc90580410a7622246d5406380c62b1400e803d1b4e047c33980c080c7007401e918f0ff61f2c6cb804b838e3692020c2e7185a2fb200ec04b003a202405a866b016e1a8430e401d817e463c402870510021d0440487110f9602d4071853500a20a641c7846f003a030c8dc864d209207241888caf04ea33e410182f5028a02540f0809f231230d4130819d20d50076071860921de003400e877519ce02f4528401d87d6038c2ac8609068600743ed81670796) (ReplayFast.packedGroup 6 0x284405f800f09320032026c61b002a01140088a66808b47040f182750ede1c6c102800900e9005630d8015008a186c17b82b50b6e1844004814707f6001c50d81e300ea385a00ac0110029007603a801c802b005402681e300160ad42db8009000e2a2c5b78611017e01d40a38e20809b004450b40158c36286c0f182f7009a0af400a858503c60bdc33d804f0b861cb43ee404f825a002c1b484c10a761daa026c2f71a4d012e00b83fa805b000c4e14021804200b403a8e50805b005c016803d21660304724403d806e003c01e40318066003c0578030803300641574047803215da022c019153d010e00c888a808300647ea403f803209ca01ec0191ced00ee00c8aee807300643cb403780322a72000d0c9000100d636480008067006459c403180322eb2017c019127900b600c830480570064516402780322bea012c0191455008e00085e7163a180458f400b80021a8c00540218032005c1fd8fd51f7d007e00c83fb017e0d747ea90ac803b02fc7254015801600240274003802a000c0088b6e802f00bc00040058002179c5274003802e2db400085ed0bc22dc400c8001000e000c17483fb153a0cac59c82f1000a43bc5ad40178002006401785ed000e0fec54e8df7002e01d4501401780322ce417880650ed5002e000802f0002002c2f683fa80173ebc00081d3000200bc00480071faa01d46fa4003800217b400080170032002c00186cb000e3f540ad8075153a004473b800f1c6e04c48788226802f006400b401b8036007472380c12161007605e80431c95006e8568e45018642a200cc1d30001005e00c800b80021b2c8b584fb0015000e00086cb000613ec91440038002178400140138bc20002001c001000e002c001874500262a747ea81ab00ea38e48c98e37001e179c73b40138006001c005830509f20162003c939000209dc0058003060a013c90481b11a2a461c04080571dd61a1400980c9018e05941588667000e084c00b8cad117e256405f86a31f81005e54e82730f2e04840f640118bce0002004c5ed000100163038049063d000600b8005000200448f280091b4a0044598850100d23d3a000c009000617a401a8009002e001436883210012006c00180330002007401f400185ea0024368801b13ca3e6405d8011005a02d405b8001195e0c0404a401b8022479400880091b4e047c28f803300362db403c807f011a007c23d80bb1e220084245401b80360142010c7a50dae32bc03880b4803700246d3811f00221b4401c809b012100460048033003e006c010801110ce077c3e6401b803e0024019801b1b4a3c44083401b8012000c2f180350002017a002c017001200cc00d800309ea4644237800511b60a6403681028037005c00480450006014400d800d0bc6000401b80268037005c02880050176002402280330036025409980ab11b6332c14a879f00fa008a00dc0170012369414c801b008e43ba00dc00900960144048801b000a02ec004804508f60224033401d8bc6000200bc05100120b9c00b8031003a01ac04684950a0200ec006809d0a9a00dc7b28db5004a01740a1401d8012000c2f180050176002402282e7006602d4015803f003a025465787d10de201bc665402b806602d400280bb007a009c015808f003500f6022800d006f134c284847e80630024001801b00b6001402280bb001a161c23e814900ee019a012c0450242021200bc025024200dc00d800909ca009408f8003006600c4307805d08d217a4006923b014202ec29f81c7002e33cc0f79104806300e401880bb001a177429f80b51e6a0f440334031801200cc173802d016a017c031808f006900b634b8008804b002400185e3001a02d429f8cc70f3e439478e801a804719bc23d867d0b79002601c8023001202ec20280510116010401680ab016200dc30e85f50c421f048ac86e10de20094007834d069e019c0908469043600346bf84cb0062016c3678208806318cc0498cff05f20bec04b82c2804b00e42f886d70c3a1db46c980b51d2e009402f402d80460144016851f001a00b402d803100aa019a018c02d00b6002405d834d0a7e01ca016c6110d9e1a4c0268061001611bc687902907c600b2011c06300460014202803d0116029401c800d006214840284031800a02ec23585330c1e17c41058035039233e478180308047018c01a808b0a3e00e4826866f080a01ec011808280f7058c2ee80a680df1484006403d813e02b401a8039007a01ec59c80b904ea02a4685858b196500f604f8035007202cc043806f007a026401e80ab015a19bc31086e1024205d2059c0ad0cde018c054c0ab2055027e04f80a90809027e0528051013e14b4033409f807200d430e876d00c649bc0454039803e02ec300801a803f00142f4800300160024006801f0116018c02f80391a7901f62c3801a806300c400d4047808e056a039c05b09ca43a4677406d909e01cc2a586d30efe0c8c8518642808b01140e98050808b074c0228121006d011629a811f02fe01b40cc917d00da047c29a817f0da601f413080451e42027c877801301de02ca04fc199000a1ac48be919b0f0a004c905827b08121084321407d8a6a05fc0cc804519aa098436982910496112404f917d005a004c18c80b30fb6098c03e409f8a6a05fc0cc8291008a098487792490165))) (q (ReplayFast.packedGroup 4 0x5450c40038006012c00380170c1e003c020867b001a0cac021804510461604396401580960072007c011000e005c015800f00160052007c60f002e003c00d8075017e009c01c806f248a00fc01a80218016077200dc5850056003433d804b000e005c19586c5008a207440f80470f961c7c1d88dc30b41000e0258007002e00dc195860f008a000a002c017009a006c0088021000a280c4158a3d0b0a1a0c00681e9244a010a010c017006e19ec00686c50056207458e8b0b00461f2c0248d9280370134003801700220d7400d8041007a01d405f801f8016394a00dc01106ba012c0038017003e013c0078e450016006c85680a3004218fc3ec9067005207fc0fb902e809f00ac1ae804b000e005c5888075015e391200fc011002e20ac005801e809b286400b803b0096001c026801100ea31541ae83611c89013600b803b0096001c008835d009a01d4722404d815e446a01ac0351c45011601a90fa805700340f182f71bb2079440f86512445009e673873d00a500760038044801b005c006861b15e1005601383fb1ce6007458e4003800625ea006c61b001a00240058011000e0ad41fd802b00660ad42db81e3009a00f403a80bf1ca60054710404d803a00ca022c075017e002c72540159db207da006c009002a0114177804d0c12) (q (ReplayFast.packedGroup 2 0xc0258007006600141958011017e0034000835d0062002c856400d806602fc009800500220054017802500323aa433d800d19c500160088007002e010401e80bf00ea007c1ae8005007e1a94090800b1bb5001601080008007004c0258007002e0014001803b0656003c000802c801f005c00280030076) (ReplayFast.packedGroup 0 0x12)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok36014 : (runProg 6 (evenMask 217) (s36014,get4 s36014 0) p36014).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1.H1 := by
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
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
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
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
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
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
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
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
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
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z455 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z465 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z550 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z561 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z603 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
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
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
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
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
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
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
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
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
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
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1359 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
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
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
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
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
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
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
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
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1739 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1768 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1802 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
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
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1876 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1926 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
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
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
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
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2297 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2299 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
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
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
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
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2486 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2488 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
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
  have Z2521 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2583 := (m.lowC 49 0 [48, 51, 53, 33, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2590 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2630 := (m.upC 50 0 [54, 58, 34] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2633 := (m.upC 50 0 [58, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2640 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2644 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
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
  have Z2729 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2738 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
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
  have Z2840 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2857 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2905 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2909 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2910 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2916 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2917 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2920 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2921 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2922 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2923 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2924 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2935 := (m.upC 56 0 [57, 48] (by decide))
  have Z2936 := (m.upC 56 0 [57, 40] (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2946 := (m.upC 56 0 [48, 24] (by decide))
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
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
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
  have Z3229 := (m.upC 62 0 [58, 54, 30] (by decide))
  have Z3230 := (m.upC 62 0 [58, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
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
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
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
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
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
  have Z3820 := (m.bitC 54 1 (by decide))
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
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3903 := (m.poolC true [19] [2, 4] 1 0 (by decide))
  have Z3915 := (m.poolC true [26] [2, 4] 1 0 (by decide))
  have Z3935 := (m.poolC true [41] [2, 4] 1 0 (by decide))
  have Z3939 := (m.poolC true [42] [2, 4] 1 0 (by decide))
  have Z4050 := (m.poolC true [13, 19] [2] 1 0 (by decide))
  have Z4054 := (m.poolC true [13, 21] [2] 1 0 (by decide))
  have Z4062 := (m.poolC true [13, 26] [2] 1 0 (by decide))
  have Z4066 := (m.poolC true [13, 28] [2] 1 0 (by decide))
  have Z4067 := (m.poolC true [13, 28] [4] 0 0 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4074 := (m.poolC true [13, 35] [2] 1 0 (by decide))
  have Z4078 := (m.poolC true [13, 37] [2] 1 0 (by decide))
  have Z4098 := (m.poolC true [13, 49] [2] 1 0 (by decide))
  have Z4102 := (m.poolC true [13, 50] [2] 1 0 (by decide))
  have Z4106 := (m.poolC true [13, 52] [2] 1 0 (by decide))
  have Z4107 := (m.poolC true [13, 52] [4] 0 0 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4115 := (m.poolC true [13, 59] [4] 0 0 (by decide))
  have Z4123 := (m.poolC true [19, 21] [4] 0 0 (by decide))
  have Z4130 := (m.poolC true [19, 26] [2] 1 0 (by decide))
  have Z4134 := (m.poolC true [19, 28] [2] 1 0 (by decide))
  have Z4136 := (m.poolC true [19, 28] [4] 0 1 (by decide))
  have Z4139 := (m.poolC true [19, 31] [4] 0 0 (by decide))
  have Z4142 := (m.poolC true [19, 35] [2] 1 0 (by decide))
  have Z4146 := (m.poolC true [19, 37] [2] 1 0 (by decide))
  have Z4147 := (m.poolC true [19, 37] [4] 0 0 (by decide))
  have Z4150 := (m.poolC true [19, 41] [2] 1 0 (by decide))
  have Z4151 := (m.poolC true [19, 41] [4] 0 0 (by decide))
  have Z4154 := (m.poolC true [19, 42] [2] 1 0 (by decide))
  have Z4162 := (m.poolC true [19, 47] [2] 1 0 (by decide))
  have Z4166 := (m.poolC true [19, 49] [2] 1 0 (by decide))
  have Z4170 := (m.poolC true [19, 50] [2] 1 0 (by decide))
  have Z4182 := (m.poolC true [19, 59] [2] 1 0 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4206 := (m.poolC true [21, 35] [2] 1 0 (by decide))
  have Z4207 := (m.poolC true [21, 35] [4] 0 0 (by decide))
  have Z4208 := (m.poolC true [21, 35] [4] 0 1 (by decide))
  have Z4210 := (m.poolC true [21, 37] [2] 1 0 (by decide))
  have Z4212 := (m.poolC true [21, 37] [4] 0 1 (by decide))
  have Z4218 := (m.poolC true [21, 42] [2] 1 0 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4313 := (m.poolC true [26, 28] [2] 0 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4320 := (m.poolC true [26, 31] [4] 0 1 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4338 := (m.poolC true [26, 44] [2] 1 0 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4346 := (m.poolC true [26, 49] [2] 1 0 (by decide))
  have Z4354 := (m.poolC true [26, 52] [2] 1 0 (by decide))
  have Z4370 := (m.poolC true [28, 31] [2] 1 0 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4374 := (m.poolC true [28, 35] [2] 1 0 (by decide))
  have Z4376 := (m.poolC true [28, 35] [4] 0 1 (by decide))
  have Z4380 := (m.poolC true [28, 37] [4] 0 1 (by decide))
  have Z4383 := (m.poolC true [28, 41] [4] 0 0 (by decide))
  have Z4384 := (m.poolC true [28, 41] [4] 0 1 (by decide))
  have Z4390 := (m.poolC true [28, 44] [2] 1 0 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4394 := (m.poolC true [28, 47] [2] 1 0 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4397 := (m.poolC true [28, 49] [2] 0 0 (by decide))
  have Z4398 := (m.poolC true [28, 49] [2] 1 0 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4400 := (m.poolC true [28, 49] [4] 0 1 (by decide))
  have Z4402 := (m.poolC true [28, 50] [2] 1 0 (by decide))
  have Z4404 := (m.poolC true [28, 50] [4] 0 1 (by decide))
  have Z4405 := (m.poolC true [28, 52] [2] 0 0 (by decide))
  have Z4406 := (m.poolC true [28, 52] [2] 1 0 (by decide))
  have Z4407 := (m.poolC true [28, 52] [4] 0 0 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4413 := (m.poolC true [28, 59] [2] 0 0 (by decide))
  have Z4414 := (m.poolC true [28, 59] [2] 1 0 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4423 := (m.poolC true [31, 35] [4] 0 0 (by decide))
  have Z4424 := (m.poolC true [31, 35] [4] 0 1 (by decide))
  have Z4431 := (m.poolC true [31, 41] [4] 0 0 (by decide))
  have Z4439 := (m.poolC true [31, 44] [4] 0 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4447 := (m.poolC true [31, 49] [4] 0 0 (by decide))
  have Z4455 := (m.poolC true [31, 52] [4] 0 0 (by decide))
  have Z4463 := (m.poolC true [31, 59] [4] 0 0 (by decide))
  have Z4470 := (m.poolC true [35, 37] [2] 1 0 (by decide))
  have Z4471 := (m.poolC true [35, 37] [4] 0 0 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4475 := (m.poolC true [35, 41] [4] 0 0 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4482 := (m.poolC true [35, 44] [2] 1 0 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4495 := (m.poolC true [35, 50] [4] 0 0 (by decide))
  have Z4498 := (m.poolC true [35, 52] [2] 1 0 (by decide))
  have Z4500 := (m.poolC true [35, 52] [4] 0 1 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4514 := (m.poolC true [37, 41] [2] 1 0 (by decide))
  have Z4516 := (m.poolC true [37, 41] [4] 0 1 (by decide))
  have Z4518 := (m.poolC true [37, 42] [2] 1 0 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4530 := (m.poolC true [37, 49] [2] 1 0 (by decide))
  have Z4531 := (m.poolC true [37, 49] [4] 0 0 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4540 := (m.poolC true [37, 52] [4] 0 1 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4558 := (m.poolC true [41, 44] [2] 1 0 (by decide))
  have Z4560 := (m.poolC true [41, 44] [4] 0 1 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4566 := (m.poolC true [41, 49] [2] 1 0 (by decide))
  have Z4567 := (m.poolC true [41, 49] [4] 0 0 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4571 := (m.poolC true [41, 50] [4] 0 0 (by decide))
  have Z4575 := (m.poolC true [41, 52] [4] 0 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4583 := (m.poolC true [41, 59] [4] 0 0 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4631 := (m.poolC true [44, 50] [4] 0 0 (by decide))
  have Z4635 := (m.poolC true [44, 52] [4] 0 0 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4659 := (m.poolC true [47, 52] [4] 0 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4674 := (m.poolC true [49, 50] [2] 1 0 (by decide))
  have Z4675 := (m.poolC true [49, 50] [4] 0 0 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4703 := (m.poolC true [50, 59] [4] 0 0 (by decide))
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
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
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
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [13, 35, 52] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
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
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [19, 21, 52] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [19, 26, 44] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [19, 28, 49] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [19, 28, 50] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [19, 28, 52] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [19, 31, 50] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [19, 31, 52] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [19, 37, 50] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [19, 37, 52] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [19, 41, 52] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [19, 42, 49] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [19, 42, 50] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [19, 44, 49] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [19, 44, 50] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [19, 44, 52] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [19, 49, 52] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [19, 50, 52] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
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
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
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
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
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
  have Z5521 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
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
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 52] [] 0 0 (by decide))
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
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [37, 42, 52] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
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
  have Z5743 := (m.poolC true [37, 50, 52] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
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
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 52] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5874 := (m.poolC false [3] [57, 60] 0 1 (by decide))
  have Z5878 := (m.poolC false [5] [57, 60] 0 1 (by decide))
  have Z5886 := (m.poolC false [10] [57, 60] 0 1 (by decide))
  have Z5898 := (m.poolC false [17] [57, 60] 0 1 (by decide))
  have Z5910 := (m.poolC false [23] [57, 60] 0 1 (by decide))
  have Z5922 := (m.poolC false [33] [57, 60] 0 1 (by decide))
  have Z5926 := (m.poolC false [34] [57, 60] 0 1 (by decide))
  have Z5930 := (m.poolC false [36] [57, 60] 0 1 (by decide))
  have Z5934 := (m.poolC false [39] [57, 60] 0 1 (by decide))
  have Z5950 := (m.poolC false [54] [57, 60] 0 1 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z6004 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6005 := (m.poolC false [3, 36] [57] 0 0 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6041 := (m.poolC false [5, 15] [57] 0 0 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6057 := (m.poolC false [5, 23] [57] 0 0 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6152 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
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
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [12, 27] [60] 0 1 (by decide))
  have Z6264 := (m.poolC false [12, 33] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [12, 34] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [12, 39] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6305 := (m.poolC false [15, 23] [57] 0 0 (by decide))
  have Z6308 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6312 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6320 := (m.poolC false [15, 33] [60] 0 1 (by decide))
  have Z6324 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6332 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6336 := (m.poolC false [15, 43] [60] 0 1 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6345 := (m.poolC false [15, 54] [57] 0 0 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6364 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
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
  have Z6436 := (m.poolC false [18, 43] [60] 0 1 (by decide))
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
  have Z6501 := (m.poolC false [23, 33] [57] 0 0 (by decide))
  have Z6504 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6509 := (m.poolC false [23, 36] [57] 0 0 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6517 := (m.poolC false [23, 43] [57] 0 0 (by decide))
  have Z6520 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6536 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6544 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6548 := (m.poolC false [27, 36] [60] 0 1 (by decide))
  have Z6552 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6556 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [30, 43] [60] 0 1 (by decide))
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
  have Z6660 := (m.poolC false [36, 43] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6676 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [43, 46] [60] 0 1 (by decide))
  have Z6700 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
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
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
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
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 36] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 33, 54] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 36] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 23, 36] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 36, 46] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 36] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 43, 54] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 36] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 36] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 46] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 20, 34] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 20, 36] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 23, 36] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 27, 36] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 36] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 36] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 36] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 36, 39] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 36, 43] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 36, 46] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 36, 54] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 30, 36] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 43] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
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
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 30, 33] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 36, 43] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 43, 54] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [20, 27, 46] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [20, 30, 43] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 30, 54] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [20, 36, 43] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [20, 43, 46] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [23, 30, 33] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [23, 36, 43] [] 0 0 (by decide))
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
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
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
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 43, 54] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [36, 39, 46] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [36, 43, 46] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [36, 43, 54] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [43, 46, 54] [] 0 0 (by decide))
  intro h12 h16 h28 h29 h63 h64 h76 h80 h84 h90 h93 h94 h106 h109 h116 h117 h120 h127
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u29 := negOk (f:=f) (i:=29) (fun eq => h29 ((cell (p:=z) (x:=28) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u26 := (R u90 Z1288 90)
  have u52 := (R u116 Z2666 116)
  have u56 := (R u120 Z2878 120)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u122 := (R u126 (R u121 (R u90 Z2998 90) 121) 126)
  have u61 := (R u63 (R u62 (R u57 Z3125 57) 62) 63)
  have good : Claims4 f s36014 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z3862,(R Z7525 u28 28),(R u1 Z5 1)⟩,⟨Z982,(R Z5090 u84 84),Z982,Z982⟩,⟨Z1950,Z5693,Z1950,Z1950⟩,⟨(R u62 Z2777 62),(R (R Z6789 u16 16) u80 80),(R u62 Z2777 62),(R u62 Z2777 62)⟩⟩,⟨⟨(R (R Z192 u76 76) u84 84),Z4334,(R Z7736 u28 28),(R (R Z192 u76 76) u84 84)⟩,⟨(R Z1207 u56 56),(R (R Z5224 u29 29) u93 93),(R Z1207 u56 56),(R Z1207 u56 56)⟩,⟨(R u121 Z2123 121),Z5926,(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u57 Z3032 57),(R (R Z6933 u16 16) u80 80),(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨(R u1 Z392 1),(R Z4562 u106 106),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1585,(R Z5446 u109 109),Z1585,Z1585⟩,⟨(R (R Z2291 u76 76) u106 106),Z6284,(R (R Z2291 u76 76) u106 106),(R (R Z2291 u76 76) u106 106)⟩,⟨Z3385,Z7107,Z3385,Z3385⟩⟩,⟨⟨(R (R Z702 u80 80) u94 94),(R (R Z4973 u29 29) u93 93),(R (R Z702 u80 80) u94 94),(R (R Z702 u80 80) u94 94)⟩,⟨Z1805,(R (R (R Z5560 u29 29) u93 93) u109 109),Z1805,Z1805⟩,⟨(R Z2506 u80 80),(R Z6556 u28 28),(R Z2506 u80 80),(R Z2506 u80 80)⟩,⟨Z3649,Z7366,Z3649,Z3649⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3884,Z7581,(R u65 Z29 65)⟩,⟨Z1079,(R Z5116 u84 84),Z1079,Z1079⟩,⟨Z1973,(R Z5727 u109 109),Z1973,Z1973⟩,⟨(R u63 Z2842 63),Z6814,(R u63 Z2842 63),(R u63 Z2842 63)⟩⟩,⟨⟨Z287,(R (R Z4396 u29 29) u93 93),(R Z7762 u28 28),Z287⟩,⟨(R u121 Z1277 121),Z5245,(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2216,Z6004,Z2216,Z2216⟩,⟨Z3116,(R Z6972 u28 28),Z3116,Z3116⟩⟩,⟨⟨(R u12 Z453 12),(R (R Z4636 u109 109) u117 117),(R u12 Z453 12),(R u12 Z453 12)⟩,⟨(R (R Z1655 u80 80) u94 94),(R Z5471 u106 106),(R (R Z1655 u80 80) u94 94),(R (R Z1655 u80 80) u94 94)⟩,⟨(R u62 Z2354 62),(R (R Z6348 u16 16) u80 80),(R u62 Z2354 62),(R u62 Z2354 62)⟩,⟨Z3447,Z7158,Z3447,Z3447⟩⟩,⟨⟨(R Z754 u80 80),(R Z4994 u109 109),(R Z754 u80 80),(R Z754 u80 80)⟩,⟨Z1833,Z5591,Z1833,Z1833⟩,⟨(R Z2584 u52 52),Z6640,(R Z2584 u52 52),(R Z2584 u52 52)⟩,⟨Z3708,(R (R Z7418 u16 16) u80 80),Z3708,Z3708⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z4106 u117 117),Z7627,(R u1 Z45 1)⟩,⟨(R Z1127 u94 94),(R Z5141 u84 84),(R Z1127 u94 94),(R Z1127 u94 94)⟩,⟨(R u71 Z2010 71),(R Z5759 u106 106),(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨(R u120 Z2924 120),(R Z6845 u28 28),(R u120 Z2924 120),(R u120 Z2924 120)⟩⟩,⟨⟨(R u7 Z317 7),Z4423,Z7808,(R u7 Z317 7)⟩,⟨(R Z1366 u28 28),(R Z5270 u106 106),(R Z1366 u28 28),(R Z1366 u28 28)⟩,⟨Z2237,Z6068,Z2237,Z2237⟩,⟨(R u63 Z3231 63),Z7004,(R u63 Z3231 63),(R u63 Z3231 63)⟩⟩,⟨⟨(R Z541 u76 76),(R Z4910 u84 84),(R Z541 u76 76),(R Z541 u76 76)⟩,⟨Z1706,(R (R Z5515 u29 29) u93 93),Z1706,Z1706⟩,⟨(R u63 Z2407 63),Z6424,(R u63 Z2407 63),(R u63 Z2407 63)⟩,⟨Z3512,(R Z7205 u28 28),Z3512,Z3512⟩⟩,⟨⟨(R u65 Z854 65),(R Z5015 u106 106),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R u116 Z1861 116),(R (R Z5628 u109 109) u117 117),(R u116 Z1861 116),(R u116 Z1861 116)⟩,⟨(R Z2635 u52 52),Z6720,(R Z2635 u52 52),(R Z2635 u52 52)⟩,⟨Z3759,(R (R Z7457 u16 16) u80 80),Z3759,Z3759⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R Z4166 u84 84),(R Z7693 u28 28),(R u7 (R u1 Z101 1) 7)⟩,⟨(R u71 Z1165 71),(R (R (R Z5168 u84 84) u109 109) u117 117),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R Z2055 u56 56),(R Z5794 u109 109),(R Z2055 u56 56),(R Z2055 u56 56)⟩,⟨(R u121 Z2960 121),Z6869,(R u121 Z2960 121),(R u121 Z2960 121)⟩⟩,⟨⟨Z334,Z4494,Z334,Z334⟩,⟨Z1391,(R (R Z5419 u29 29) u93 93),Z1391,Z1391⟩,⟨Z2253,(R Z6196 u28 28),Z2253,Z2253⟩,⟨Z3325,(R (R Z7073 u16 16) u80 80),Z3325,Z3325⟩⟩,⟨⟨(R Z623 u29 29),(R Z4933 u117 117),(R Z623 u29 29),(R Z623 u29 29)⟩,⟨Z1761,(R (R Z5536 u29 29) u93 93),Z1761,Z1761⟩,⟨(R (R Z2477 u16 16) u64 64),(R Z6496 u28 28),(R (R Z2477 u16 16) u64 64),(R (R Z2477 u16 16) u64 64)⟩,⟨Z3572,Z7280,Z3572,Z3572⟩⟩,⟨⟨Z917,Z5049,Z917,Z917⟩,⟨(R Z1919 u109 109),(R Z5665 u106 106),(R Z1919 u109 109),(R Z1919 u109 109)⟩,⟨(R u120 (R u116 Z2697 116) 120),Z6755,(R u120 (R u116 Z2697 116) 120),(R u120 (R u116 Z2697 116) 120)⟩,⟨Z3803,(R (R Z7479 u16 16) u80 80),Z3803,Z3803⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3868,Z7533,(R u1 Z16 1)⟩,⟨Z1023,(R Z5100 u84 84),Z1023,Z1023⟩,⟨Z1954,(R Z5703 u117 117),Z1954,Z1954⟩,⟨(R u62 Z2790 62),(R Z6796 u28 28),(R u62 Z2790 62),(R u62 Z2790 62)⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),(R Z4354 u117 117),(R Z7743 u28 28),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u120 Z1217 120),(R (R Z5228 u29 29) u93 93),(R u120 Z1217 120),(R u120 Z1217 120)⟩,⟨Z2157,Z5956,Z2157,Z2157⟩,⟨(R u121 Z3058 121),(R (R Z6939 u16 16) u80 80),(R u121 Z3058 121),(R u121 Z3058 121)⟩⟩,⟨⟨(R u1 Z405 1),(R Z4571 u106 106),(R u1 Z405 1),(R u1 Z405 1)⟩,⟨(R (R Z1603 u93 93) u127 127),Z5452,(R (R Z1603 u93 93) u127 127),(R (R Z1603 u93 93) u127 127)⟩,⟨Z2297,(R (R Z6304 u16 16) u80 80),Z2297,Z2297⟩,⟨Z3413,Z7122,Z3413,Z3413⟩⟩,⟨⟨(R u7 Z716 7),Z4979,(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1815,(R (R Z5566 u29 29) u93 93),Z1815,Z1815⟩,⟨(R u57 Z2518 57),Z6580,(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3663,(R (R Z7400 u16 16) u80 80),Z3663,Z3663⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),(R Z3935 u106 106),(R Z7591 u28 28),(R u65 Z33 65)⟩,⟨Z1100,(R Z5121 u84 84),Z1100,Z1100⟩,⟨Z1977,Z5733,Z1977,Z1977⟩,⟨(R (R Z2877 u117 117) u127 127),(R Z6829 u28 28),(R (R Z2877 u117 117) u127 127),(R (R Z2877 u117 117) u127 127)⟩⟩,⟨⟨Z291,(R (R Z4400 u29 29) u93 93),Z7769,Z291⟩,⟨(R u90 Z1328 90),Z5253,(R u90 Z1328 90),(R u90 Z1328 90)⟩,⟨Z2221,Z6016,Z2221,Z2221⟩,⟨(R u62 Z3192 62),Z6978,(R u62 Z3192 62),(R u62 Z3192 62)⟩⟩,⟨⟨(R u90 Z483 90),(R Z4659 u117 117),(R u90 Z483 90),(R u90 Z483 90)⟩,⟨(R u1 Z1663 1),(R (R Z5484 u109 109) u117 117),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u62 Z2362 62),(R Z6364 u28 28),(R u62 Z2362 62),(R u62 Z2362 62)⟩,⟨Z3488,(R (R Z7189 u16 16) u80 80),Z3488,Z3488⟩⟩,⟨⟨(R u1 Z823 1),(R Z4998 u117 117),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1845,(R Z5600 u109 109),Z1845,Z1845⟩,⟨(R u116 Z2589 116),Z6660,(R u116 Z2589 116),(R u116 Z2589 116)⟩,⟨Z3715,(R (R Z7428 u16 16) u80 80),Z3715,Z3715⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z4123 u84 84),Z7639,(R u65 Z65 65)⟩,⟨(R u7 Z1135 7),(R Z5146 u84 84),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u71 Z2018 71),(R (R (R Z5764 u106 106) u109 109) u117 117),(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R u57 Z2939 57),Z6851,(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨(R u71 Z321 71),Z4443,Z7824,(R u71 Z321 71)⟩,⟨Z1373,(R Z5277 u109 109),Z1373,Z1373⟩,⟨Z2241,Z6092,Z2241,Z2241⟩,⟨(R u126 (R u120 Z3301 120) 126),Z7031,(R u126 (R u120 Z3301 120) 126),(R u126 (R u120 Z3301 120) 126)⟩⟩,⟨⟨(R u12 Z548 12),(R Z4915 u84 84),(R u12 Z548 12),(R u12 Z548 12)⟩,⟨Z1724,(R (R Z5521 u29 29) u93 93),Z1724,Z1724⟩,⟨Z2432,Z6440,Z2432,Z2432⟩,⟨Z3521,Z7242,Z3521,Z3521⟩⟩,⟨⟨Z877,(R Z5021 u109 109),Z877,Z877⟩,⟨Z1866,Z5636,Z1866,Z1866⟩,⟨(R u116 Z2643 116),Z6725,(R u116 Z2643 116),(R u116 Z2643 116)⟩,⟨Z3775,(R (R Z7464 u16 16) u80 80),Z3775,Z3775⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z4206,Z7701,(R u71 (R u65 Z127 65) 71)⟩,⟨(R u71 Z1172 71),(R Z5181 u84 84),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R u120 Z2068 120),(R Z5821 u109 109),(R u120 Z2068 120),(R u120 Z2068 120)⟩,⟨(R (R u121 Z2964 121) u122 122),Z6877,(R (R u121 Z2964 121) u122 122),(R (R u121 Z2964 121) u122 122)⟩⟩,⟨⟨(R u7 Z340 7),Z4506,(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R u90 Z1424 90),(R (R (R Z5423 u29 29) u93 93) u109 109),(R u90 Z1424 90),(R u90 Z1424 90)⟩,⟨(R u12 Z2257 12),Z6216,(R u12 Z2257 12),(R u12 Z2257 12)⟩,⟨Z3337,(R (R Z7077 u16 16) u80 80),Z3337,Z3337⟩⟩,⟨⟨(R (R Z650 u93 93) u109 109),Z4955,(R (R Z650 u93 93) u109 109),(R (R Z650 u93 93) u109 109)⟩,⟨Z1765,(R (R (R Z5542 u29 29) u93 93) u106 106),Z1765,Z1765⟩,⟨Z2481,Z6508,Z2481,Z2481⟩,⟨Z3613,(R (R Z7294 u16 16) u80 80),Z3613,Z3613⟩⟩,⟨⟨Z940,(R Z5060 u84 84),Z940,Z940⟩,⟨(R (R Z1923 u109 109) u117 117),(R Z5670 u106 106),(R (R Z1923 u109 109) u117 117),(R (R Z1923 u109 109) u117 117)⟩,⟨(R u120 (R u116 Z2704 116) 120),Z6760,(R u120 (R u116 Z2704 116) 120),(R u120 (R u116 Z2704 116) 120)⟩,⟨Z3820,(R Z7491 u28 28),Z3820,Z3820⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3876,Z7548,(R u65 Z20 65)⟩,⟨(R Z1049 u29 29),(R (R (R (R Z5105 u29 29) u84 84) u93 93) u106 106),(R Z1049 u29 29),(R Z1049 u29 29)⟩,⟨Z1961,(R Z5712 u106 106),Z1961,Z1961⟩,⟨(R u126 (R u120 Z2813 120) 126),Z6802,(R u126 (R u120 Z2813 120) 126),(R u126 (R u120 Z2813 120) 126)⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),(R (R Z4376 u29 29) u93 93),(R Z7749 u28 28),(R u71 (R u65 Z232 65) 71)⟩,⟨(R u120 Z1228 120),(R (R Z5233 u29 29) u93 93),(R u120 Z1228 120),(R u120 Z1228 120)⟩,⟨Z2162,(R (R Z5972 u16 16) u80 80),Z2162,Z2162⟩,⟨Z3071,Z6950,Z3071,Z3071⟩⟩,⟨⟨(R u65 Z422 65),(R Z4590 u109 109),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R (R Z1628 u28 28) u64 64),Z5458,(R (R Z1628 u28 28) u64 64),(R (R Z1628 u28 28) u64 64)⟩,⟨Z2310,(R (R Z6316 u16 16) u80 80),Z2310,Z2310⟩,⟨Z3428,Z7141,Z3428,Z3428⟩⟩,⟨⟨(R u7 Z723 7),Z4984,(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1819,(R (R Z5572 u29 29) u93 93),Z1819,Z1819⟩,⟨(R u121 Z2542 121),Z6600,(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3671,(R (R Z7405 u16 16) u80 80),Z3671,Z3671⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4062,Z7601,(R u1 Z37 1)⟩,⟨Z1108,(R Z5127 u84 84),Z1108,Z1108⟩,⟨(R u7 Z1987 7),(R Z5739 u117 117),(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R u120 (R u116 Z2911 116) 120),Z6834,(R u120 (R u116 Z2911 116) 120),(R u120 (R u116 Z2911 116) 120)⟩⟩,⟨⟨Z295,(R (R (R Z4406 u29 29) u93 93) u117 117),Z7778,Z295⟩,⟨(R (R (R u90 Z1339 90) u94 94) u122 122),Z5259,(R (R (R u90 Z1339 90) u94 94) u122 122),(R (R (R u90 Z1339 90) u94 94) u122 122)⟩,⟨Z2225,Z6040,Z2225,Z2225⟩,⟨(R u126 Z3197 126),Z6986,(R u126 Z3197 126),(R u126 Z3197 126)⟩⟩,⟨⟨(R u12 Z497 12),(R Z4679 u117 117),(R u12 Z497 12),(R u12 Z497 12)⟩,⟨(R u65 Z1692 65),(R Z5495 u117 117),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u62 Z2368 62),Z6384,(R u62 Z2368 62),(R u62 Z2368 62)⟩,⟨Z3498,(R (R Z7194 u16 16) u80 80),Z3498,Z3498⟩⟩,⟨⟨(R u1 Z830 1),(R Z5004 u109 109),(R u1 Z830 1),(R u1 Z830 1)⟩,⟨(R u116 Z1850 116),Z5606,(R u116 Z1850 116),(R u116 Z1850 116)⟩,⟨(R u116 Z2599 116),Z6680,(R u116 Z2599 116),(R u116 Z2599 116)⟩,⟨Z3733,(R (R (R Z7445 u16 16) u28 28) u80 80),Z3733,Z3733⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z4139 u84 84),Z7659,(R u65 Z69 65)⟩,⟨(R u7 Z1143 7),(R (R (R Z5153 u84 84) u106 106) u117 117),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R u71 Z2023 71),(R (R Z5770 u106 106) u117 117),(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R u57 Z2946 57),Z6858,(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨(R u71 Z326 71),Z4470,Z7834,(R u71 Z326 71)⟩,⟨Z1377,(R Z5287 u109 109),Z1377,Z1377⟩,⟨Z2245,Z6152,Z2245,Z2245⟩,⟨(R u126 (R u120 Z3305 120) 126),Z7045,(R u126 (R u120 Z3305 120) 126),(R u126 (R u120 Z3305 120) 126)⟩⟩,⟨⟨(R (R (R u12 Z569 12) u16 16) u28 28),(R (R Z4923 u29 29) u93 93),(R (R (R u12 Z569 12) u16 16) u28 28),(R (R (R u12 Z569 12) u16 16) u28 28)⟩,⟨Z1734,(R (R Z5525 u29 29) u93 93),Z1734,Z1734⟩,⟨(R (R Z2450 u109 109) u127 127),Z6460,(R (R Z2450 u109 109) u127 127),(R (R Z2450 u109 109) u127 127)⟩,⟨Z3528,Z7261,Z3528,Z3528⟩⟩,⟨⟨(R u90 Z895 90),(R Z5031 u109 109),(R u90 Z895 90),(R u90 Z895 90)⟩,⟨Z1879,(R Z5655 u109 109),Z1879,Z1879⟩,⟨(R u116 Z2647 116),(R Z6738 u28 28),(R u116 Z2647 116),(R u116 Z2647 116)⟩,⟨Z3782,(R (R Z7469 u16 16) u80 80),Z3782,Z3782⟩⟩⟩,⟨⟨⟨(R u12 Z158 12),Z4212,Z7713,(R u12 Z158 12)⟩,⟨Z1182,Z5209,Z1182,Z1182⟩,⟨Z2074,Z5845,Z2074,Z2074⟩,⟨Z3018,Z6895,Z3018,Z3018⟩⟩,⟨⟨(R u71 Z363 71),(R Z4524 u109 109),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R u62 Z1516 62),(R (R (R Z5427 u29 29) u93 93) u117 117),(R u62 Z1516 62),(R u62 Z1516 62)⟩,⟨(R u12 Z2261 12),Z6244,(R u12 Z2261 12),(R u12 Z2261 12)⟩,⟨Z3353,Z7083,Z3353,Z3353⟩⟩,⟨⟨(R Z675 u16 16),Z4960,(R Z675 u16 16),(R Z675 u16 16)⟩,⟨Z1779,(R (R (R Z5546 u29 29) u93 93) u106 106),Z1779,Z1779⟩,⟨Z2488,Z6517,Z2488,Z2488⟩,⟨Z3619,(R (R Z7300 u16 16) u80 80),Z3619,Z3619⟩⟩,⟨⟨Z958,(R Z5064 u84 84),Z958,Z958⟩,⟨Z1927,Z5678,Z1927,Z1927⟩,⟨Z2729,(R (R Z6780 u16 16) u80 80),Z2729,Z2729⟩,⟨Z3830,Z7503,Z3830,Z3830⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3880,Z7563,(R u65 Z25 65)⟩,⟨(R (R Z1075 u93 93) u117 117),(R (R (R Z5110 u29 29) u84 84) u93 93),(R (R Z1075 u93 93) u117 117),(R (R Z1075 u93 93) u117 117)⟩,⟨Z1968,(R Z5721 u117 117),Z1968,Z1968⟩,⟨Z2825,Z6810,Z2825,Z2825⟩⟩,⟨⟨Z267,(R (R (R Z4390 u29 29) u93 93) u109 109),(R Z7755 u28 28),Z267⟩,⟨(R u121 (R u90 Z1265 90) 121),Z5238,(R u121 (R u90 Z1265 90) 121),(R u121 (R u90 Z1265 90) 121)⟩,⟨Z2204,Z5988,Z2204,Z2204⟩,⟨(R (R (R Z3097 u28 28) u52 52) u64 64),(R Z6961 u28 28),(R (R (R Z3097 u28 28) u52 52) u64 64),(R (R (R Z3097 u28 28) u52 52) u64 64)⟩⟩,⟨⟨(R u65 Z430 65),(R Z4623 u109 109),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1637,(R (R Z5465 u106 106) u109 109),Z1637,Z1637⟩,⟨(R Z2319 u61 61),(R (R Z6332 u16 16) u80 80),(R Z2319 u61 61),(R Z2319 u61 61)⟩,⟨Z3439,Z7148,Z3439,Z3439⟩⟩,⟨⟨(R u71 Z746 71),Z4989,(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1825,(R (R Z5579 u29 29) u93 93),Z1825,Z1825⟩,⟨Z2560,Z6620,Z2560,Z2560⟩,⟨Z3689,(R (R (R Z7413 u16 16) u28 28) u80 80),Z3689,Z3689⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4074,Z7613,(R u1 Z41 1)⟩,⟨Z1118,(R Z5132 u84 84),Z1118,Z1118⟩,⟨(R u7 Z1995 7),(R Z5748 u117 117),(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u120 Z2920 120),(R Z6841 u28 28),(R u120 Z2920 120),(R u120 Z2920 120)⟩⟩,⟨⟨(R u7 Z305 7),(R (R Z4414 u29 29) u93 93),Z7799,(R u7 Z305 7)⟩,⟨Z1358,Z5263,Z1358,Z1358⟩,⟨Z2232,Z6052,Z2232,Z2232⟩,⟨(R u126 Z3207 126),(R Z6996 u28 28),(R u126 Z3207 126),(R u126 Z3207 126)⟩⟩,⟨⟨Z531,(R Z4906 u84 84),Z531,Z531⟩,⟨(R u65 Z1700 65),(R (R (R Z5511 u29 29) u93 93) u106 106),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R (R Z2396 u106 106) u109 109),Z6408,(R (R Z2396 u106 106) u109 109),(R (R Z2396 u106 106) u109 109)⟩,⟨Z3505,(R (R Z7198 u16 16) u80 80),Z3505,Z3505⟩⟩,⟨⟨(R u65 Z847 65),Z5010,(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R u116 Z1856 116),(R (R Z5613 u106 106) u117 117),(R u116 Z1856 116),(R u116 Z1856 116)⟩,⟨Z2630,Z6708,Z2630,Z2630⟩,⟨Z3739,(R (R (R Z7449 u16 16) u28 28) u80 80),Z3739,Z3739⟩⟩⟩,⟨⟨⟨Z88,(R (R Z4150 u84 84) u106 106),(R Z7688 u28 28),Z88⟩,⟨(R u7 Z1149 7),(R Z5163 u84 84),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R Z2051 u56 56),(R (R Z5779 u106 106) u117 117),(R Z2051 u56 56),(R Z2051 u56 56)⟩,⟨(R u121 Z2956 121),Z6864,(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R u71 Z330 71),Z4478,Z7845,(R u71 Z330 71)⟩,⟨Z1386,Z5296,Z1386,Z1386⟩,⟨(R u12 Z2249 12),Z6180,(R u12 Z2249 12),(R u12 Z2249 12)⟩,⟨Z3319,(R (R Z7068 u16 16) u80 80),Z3319,Z3319⟩⟩,⟨⟨Z603,(R Z4927 u106 106),Z603,Z603⟩,⟨Z1750,(R (R Z5530 u29 29) u93 93),Z1750,Z1750⟩,⟨Z2454,Z6476,Z2454,Z2454⟩,⟨Z3547,Z7267,Z3547,Z3547⟩⟩,⟨⟨(R u90 Z908 90),Z5037,(R u90 Z908 90),(R u90 Z908 90)⟩,⟨Z1894,(R Z5659 u117 117),Z1894,Z1894⟩,⟨Z2659,Z6743,Z2659,Z2659⟩,⟨Z3787,(R (R Z7474 u16 16) u80 80),Z3787,Z3787⟩⟩⟩,⟨⟨⟨(R (R Z188 u76 76) u84 84),(R (R Z4316 u29 29) u93 93),Z7727,(R (R Z188 u76 76) u84 84)⟩,⟨Z1199,(R Z5218 u117 117),Z1199,Z1199⟩,⟨Z2083,Z5886,Z2083,Z2083⟩,⟨(R u57 Z3022 57),Z6909,(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨(R u71 Z370 71),(R Z4540 u117 117),(R u71 Z370 71),(R u71 Z370 71)⟩,⟨(R u63 Z1562 63),(R Z5433 u106 106),(R u63 Z1562 63),(R u63 Z1562 63)⟩,⟨Z2276,Z6264,Z2276,Z2276⟩,⟨Z3375,Z7099,Z3375,Z3375⟩⟩,⟨⟨Z685,(R (R Z4968 u29 29) u93 93),Z685,Z685⟩,⟨Z1791,(R (R Z5552 u29 29) u93 93),Z1791,Z1791⟩,⟨(R Z2502 u80 80),(R Z6536 u28 28),(R Z2502 u80 80),(R Z2502 u80 80)⟩,⟨Z3642,(R Z7333 u28 28),Z3642,Z3642⟩⟩,⟨⟨(R Z968 u84 84),(R (R Z5069 u84 84) u117 117),(R Z968 u84 84),(R Z968 u84 84)⟩,⟨Z1937,(R Z5685 u109 109),Z1937,Z1937⟩,⟨(R Z2741 u61 61),(R (R Z6785 u16 16) u80 80),(R Z2741 u61 61),(R Z2741 u61 61)⟩,⟨Z3858,Z7515,Z3858,Z3858⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3863,(R Z7526 u28 28),(R u1 Z6 1)⟩,⟨(R (R Z992 u28 28) u52 52),(R (R Z5092 u84 84) u106 106),(R (R Z992 u28 28) u52 52),(R (R Z992 u28 28) u52 52)⟩,⟨Z1951,(R Z5694 u117 117),Z1951,Z1951⟩,⟨(R u62 Z2780 62),(R (R Z6790 u16 16) u80 80),(R u62 Z2780 62),(R u62 Z2780 62)⟩⟩,⟨⟨(R (R Z193 u76 76) u84 84),(R Z4338 u109 109),(R Z7737 u28 28),(R (R Z193 u76 76) u84 84)⟩,⟨(R Z1208 u56 56),(R (R (R Z5225 u29 29) u93 93) u106 106),(R Z1208 u56 56),(R Z1208 u56 56)⟩,⟨(R u121 Z2125 121),Z5930,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u57 Z3033 57),(R (R (R Z6936 u16 16) u28 28) u80 80),(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨(R u1 Z398 1),(R Z4566 u106 106),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R Z1600 u93 93),Z5447,(R Z1600 u93 93),(R Z1600 u93 93)⟩,⟨(R (R Z2292 u76 76) u106 106),Z6292,(R (R Z2292 u76 76) u106 106),(R (R Z2292 u76 76) u106 106)⟩,⟨Z3386,Z7110,Z3386,Z3386⟩⟩,⟨⟨(R Z703 u94 94),(R (R Z4974 u29 29) u93 93),(R Z703 u94 94),(R Z703 u94 94)⟩,⟨Z1808,(R (R (R Z5561 u29 29) u93 93) u109 109),Z1808,Z1808⟩,⟨Z2507,(R Z6560 u28 28),Z2507,Z2507⟩,⟨Z3651,Z7367,Z3651,Z3651⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3886,Z7584,(R u65 Z30 65)⟩,⟨Z1080,(R (R Z5117 u84 84) u106 106),Z1080,Z1080⟩,⟨Z1974,(R (R Z5728 u109 109) u117 117),Z1974,Z1974⟩,⟨(R Z2848 u56 56),Z6817,(R Z2848 u56 56),(R Z2848 u56 56)⟩⟩,⟨⟨Z288,(R (R Z4397 u29 29) u93 93),(R Z7763 u28 28),Z288⟩,⟨(R u90 Z1316 90),Z5247,(R u90 Z1316 90),(R u90 Z1316 90)⟩,⟨Z2217,Z6005,Z2217,Z2217⟩,⟨(R u116 Z3117 116),Z6973,(R u116 Z3117 116),(R u116 Z3117 116)⟩⟩,⟨⟨(R u12 Z455 12),(R Z4643 u109 109),(R u12 Z455 12),(R u12 Z455 12)⟩,⟨(R (R Z1656 u80 80) u94 94),Z5479,(R (R Z1656 u80 80) u94 94),(R (R Z1656 u80 80) u94 94)⟩,⟨(R u62 Z2356 62),Z6352,(R u62 Z2356 62),(R u62 Z2356 62)⟩,⟨Z3451,Z7163,Z3451,Z3451⟩⟩,⟨⟨Z811,Z4995,Z811,Z811⟩,⟨Z1836,(R Z5594 u117 117),Z1836,Z1836⟩,⟨Z2585,Z6644,Z2585,Z2585⟩,⟨Z3710,(R (R Z7419 u16 16) u80 80),Z3710,Z3710⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z4107 u117 117),Z7629,(R u65 Z62 65)⟩,⟨(R Z1128 u94 94),(R Z5142 u84 84),(R Z1128 u94 94),(R Z1128 u94 94)⟩,⟨(R u71 Z2012 71),(R (R Z5761 u106 106) u109 109),(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨(R u120 Z2928 120),(R Z6847 u28 28),(R u120 Z2928 120),(R u120 Z2928 120)⟩⟩,⟨⟨(R u71 Z318 71),Z4424,Z7812,(R u71 Z318 71)⟩,⟨Z1369,(R Z5272 u106 106),Z1369,Z1369⟩,⟨Z2238,Z6076,Z2238,Z2238⟩,⟨(R (R u63 (R Z3232 u61 61) 63) u64 64),Z7005,(R (R u63 (R Z3232 u61 61) 63) u64 64),(R (R u63 (R Z3232 u61 61) 63) u64 64)⟩⟩,⟨⟨(R Z543 u76 76),(R (R Z4911 u84 84) u106 106),(R Z543 u76 76),(R Z543 u76 76)⟩,⟨Z1712,(R (R Z5516 u29 29) u93 93),Z1712,Z1712⟩,⟨(R u63 Z2413 63),Z6428,(R u63 Z2413 63),(R u63 Z2413 63)⟩,⟨Z3515,Z7216,Z3515,Z3515⟩⟩,⟨⟨(R u65 Z856 65),(R Z5016 u106 106),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1862,(R Z5630 u109 109),Z1862,Z1862⟩,⟨(R Z2637 u52 52),(R Z6721 u28 28),(R Z2637 u52 52),(R Z2637 u52 52)⟩,⟨Z3760,(R (R Z7461 u16 16) u80 80),Z3760,Z3760⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R Z4170 u84 84),(R Z7694 u28 28),(R u71 (R u65 Z115 65) 71)⟩,⟨(R u71 Z1167 71),(R (R Z5170 u84 84) u109 109),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R u120 Z2062 120),Z5800,(R u120 Z2062 120),(R u120 Z2062 120)⟩,⟨(R u121 Z2961 121),Z6870,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R u7 Z335 7),Z4495,(R u7 Z335 7),(R u7 Z335 7)⟩,⟨Z1392,(R (R Z5420 u29 29) u93 93),Z1392,Z1392⟩,⟨Z2254,Z6200,Z2254,Z2254⟩,⟨Z3326,(R (R Z7074 u16 16) u80 80),Z3326,Z3326⟩⟩,⟨⟨(R Z625 u29 29),Z4935,(R Z625 u29 29),(R Z625 u29 29)⟩,⟨(R Z1762 u106 106),(R (R Z5537 u29 29) u93 93),(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨(R (R Z2478 u16 16) u64 64),Z6500,(R (R Z2478 u16 16) u64 64),(R (R Z2478 u16 16) u64 64)⟩,⟨Z3575,Z7283,Z3575,Z3575⟩⟩,⟨⟨Z926,(R Z5052 u117 117),Z926,Z926⟩,⟨(R Z1920 u117 117),(R Z5666 u106 106),(R Z1920 u117 117),(R Z1920 u117 117)⟩,⟨(R u120 (R u116 Z2698 116) 120),Z6756,(R u120 (R u116 Z2698 116) 120),(R u120 (R u116 Z2698 116) 120)⟩,⟨Z3805,(R (R Z7480 u16 16) u80 80),Z3805,Z3805⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3873,Z7535,(R u1 Z17 1)⟩,⟨(R Z1044 u29 29),(R (R (R Z5102 u29 29) u84 84) u93 93),(R Z1044 u29 29),(R Z1044 u29 29)⟩,⟨Z1955,(R (R Z5709 u106 106) u109 109),Z1955,Z1955⟩,⟨(R u62 Z2792 62),Z6798,(R u62 Z2792 62),(R u62 Z2792 62)⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),(R (R Z4370 u29 29) u93 93),(R Z7744 u28 28),(R u7 (R u1 Z207 1) 7)⟩,⟨Z1222,(R (R Z5229 u29 29) u93 93),Z1222,Z1222⟩,⟨Z2159,Z5960,Z2159,Z2159⟩,⟨(R u121 Z3059 121),(R (R Z6940 u16 16) u80 80),(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨(R u65 Z415 65),(R (R Z4575 u106 106) u117 117),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R Z1604 u127 127),(R Z5454 u106 106),(R Z1604 u127 127),(R Z1604 u127 127)⟩,⟨Z2299,(R (R Z6305 u16 16) u80 80),Z2299,Z2299⟩,⟨Z3422,Z7123,Z3422,Z3422⟩⟩,⟨⟨(R u7 Z719 7),Z4980,(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1816,(R (R Z5567 u29 29) u93 93),Z1816,Z1816⟩,⟨(R u57 Z2521 57),Z6584,(R u57 Z2521 57),(R u57 Z2521 57)⟩,⟨Z3665,(R (R (R Z7401 u16 16) u28 28) u80 80),Z3665,Z3665⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3939,(R Z7592 u28 28),(R u65 Z34 65)⟩,⟨Z1102,(R Z5122 u84 84),Z1102,Z1102⟩,⟨(R u7 Z1981 7),(R Z5734 u117 117),(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R u120 (R u116 Z2905 116) 120),Z6831,(R u120 (R u116 Z2905 116) 120),(R u120 (R u116 Z2905 116) 120)⟩⟩,⟨⟨Z292,(R (R Z4402 u29 29) u93 93),Z7771,Z292⟩,⟨(R (R (R u90 Z1336 90) u94 94) u122 122),(R Z5254 u117 117),(R (R (R u90 Z1336 90) u94 94) u122 122),(R (R (R u90 Z1336 90) u94 94) u122 122)⟩,⟨Z2222,Z6020,Z2222,Z2222⟩,⟨(R u62 Z3193 62),Z6983,(R u62 Z3193 62),(R u62 Z3193 62)⟩⟩,⟨⟨(R (R Z488 u76 76) u106 106),Z4666,(R (R Z488 u76 76) u106 106),(R (R Z488 u76 76) u106 106)⟩,⟨(R u1 Z1666 1),(R Z5486 u109 109),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R u62 Z2364 62),Z6368,(R u62 Z2364 62),(R u62 Z2364 62)⟩,⟨Z3489,(R (R Z7191 u16 16) u80 80),Z3489,Z3489⟩⟩,⟨⟨(R u1 Z825 1),Z5000,(R u1 Z825 1),(R u1 Z825 1)⟩,⟨Z1846,Z5601,Z1846,Z1846⟩,⟨(R u116 Z2590 116),Z6664,(R u116 Z2590 116),(R u116 Z2590 116)⟩,⟨Z3716,(R (R Z7438 u16 16) u80 80),Z3716,Z3716⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z4130 u84 84),(R Z7648 u28 28),(R u65 Z66 65)⟩,⟨(R u7 Z1137 7),(R (R (R Z5149 u84 84) u106 106) u109 109),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u71 Z2019 71),(R (R Z5766 u106 106) u109 109),(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u57 Z2940 57),Z6852,(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨(R u71 Z322 71),Z4447,Z7826,(R u71 Z322 71)⟩,⟨Z1374,Z5283,Z1374,Z1374⟩,⟨Z2242,Z6100,Z2242,Z2242⟩,⟨(R u126 Z3302 126),(R (R Z7038 u16 16) u80 80),(R u126 Z3302 126),(R u126 Z3302 126)⟩⟩,⟨⟨(R u12 Z550 12),(R (R Z4917 u84 84) u117 117),(R u12 Z550 12),(R u12 Z550 12)⟩,⟨Z1726,(R (R (R Z5522 u29 29) u93 93) u106 106),Z1726,Z1726⟩,⟨Z2434,Z6448,Z2434,Z2434⟩,⟨Z3522,Z7244,Z3522,Z3522⟩⟩,⟨⟨(R Z885 u26 26),Z5022,(R Z885 u26 26),(R Z885 u26 26)⟩,⟨Z1871,(R Z5639 u117 117),Z1871,Z1871⟩,⟨(R u116 Z2644 116),Z6726,(R u116 Z2644 116),(R u116 Z2644 116)⟩,⟨Z3776,(R (R Z7465 u16 16) u80 80),Z3776,Z3776⟩⟩⟩,⟨⟨⟨Z141,Z4207,Z7705,Z141⟩,⟨(R u71 Z1174 71),(R (R Z5183 u84 84) u117 117),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R u120 Z2070 120),(R (R Z5828 u109 109) u117 117),(R u120 Z2070 120),(R u120 Z2070 120)⟩,⟨(R u62 (R u57 Z2966 57) 62),Z6878,(R u62 (R u57 Z2966 57) 62),(R u62 (R u57 Z2966 57) 62)⟩⟩,⟨⟨(R u7 Z341 7),(R Z4514 u106 106),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R u90 Z1433 90),(R (R Z5424 u29 29) u93 93),(R u90 Z1433 90),(R u90 Z1433 90)⟩,⟨(R u12 Z2258 12),Z6224,(R u12 Z2258 12),(R u12 Z2258 12)⟩,⟨Z3341,(R (R Z7078 u16 16) u80 80),Z3341,Z3341⟩⟩,⟨⟨(R (R Z651 u93 93) u109 109),(R Z4956 u106 106),(R (R Z651 u93 93) u109 109),(R (R Z651 u93 93) u109 109)⟩,⟨Z1768,(R (R (R (R Z5543 u29 29) u93 93) u106 106) u109 109),Z1768,Z1768⟩,⟨Z2482,Z6509,Z2482,Z2482⟩,⟨Z3614,(R (R (R Z7297 u16 16) u28 28) u80 80),Z3614,Z3614⟩⟩,⟨⟨Z941,(R Z5061 u84 84),Z941,Z941⟩,⟨Z1924,(R Z5672 u109 109),Z1924,Z1924⟩,⟨(R u116 Z2706 116),Z6761,(R u116 Z2706 116),(R u116 Z2706 116)⟩,⟨Z3823,Z7494,Z3823,Z3823⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3877,Z7553,(R u65 Z21 65)⟩,⟨(R Z1072 u117 117),(R (R (R (R Z5107 u29 29) u84 84) u93 93) u109 109),(R Z1072 u117 117),(R Z1072 u117 117)⟩,⟨Z1963,(R (R Z5713 u106 106) u117 117),Z1963,Z1963⟩,⟨(R u126 Z2815 126),Z6806,(R u126 Z2815 126),(R u126 Z2815 126)⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),(R (R Z4380 u29 29) u93 93),(R Z7750 u28 28),(R u71 (R u65 Z233 65) 71)⟩,⟨(R Z1229 u84 84),Z5235,(R Z1229 u84 84),(R Z1229 u84 84)⟩,⟨Z2189,Z5976,Z2189,Z2189⟩,⟨(R (R Z3092 u52 52) u64 64),Z6953,(R (R Z3092 u52 52) u64 64),(R (R Z3092 u52 52) u64 64)⟩⟩,⟨⟨(R u65 Z424 65),Z4594,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R (R (R Z1629 u16 16) u28 28) u64 64),Z5459,(R (R (R Z1629 u16 16) u28 28) u64 64),(R (R (R Z1629 u16 16) u28 28) u64 64)⟩,⟨Z2313,(R (R Z6320 u16 16) u80 80),Z2313,Z2313⟩,⟨Z3430,Z7145,Z3430,Z3430⟩⟩,⟨⟨(R u7 Z725 7),Z4985,(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1820,(R (R (R Z5573 u29 29) u93 93) u117 117),Z1820,Z1820⟩,⟨(R u121 Z2547 121),Z6604,(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3672,(R (R Z7406 u16 16) u80 80),Z3672,Z3672⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R Z4066 u29 29) u93 93),Z7605,(R u1 Z38 1)⟩,⟨Z1112,(R (R Z5128 u84 84) u106 106),Z1112,Z1112⟩,⟨(R u7 Z1990 7),Z5741,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u120 Z2914 120),Z6835,(R u120 Z2914 120),(R u120 Z2914 120)⟩⟩,⟨⟨Z296,(R (R (R Z4407 u29 29) u93 93) u117 117),Z7787,Z296⟩,⟨(R (R (R u90 Z1340 90) u94 94) u122 122),(R Z5260 u109 109),(R (R (R u90 Z1340 90) u94 94) u122 122),(R (R (R u90 Z1340 90) u94 94) u122 122)⟩,⟨Z2226,(R (R Z6041 u16 16) u80 80),Z2226,Z2226⟩,⟨(R u126 Z3198 126),Z6988,(R u126 Z3198 126),(R u126 Z3198 126)⟩⟩,⟨⟨(R u12 Z499 12),Z4686,(R u12 Z499 12),(R u12 Z499 12)⟩,⟨(R u65 Z1694 65),(R Z5499 u117 117),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u126 Z2388 126),Z6392,(R u126 Z2388 126),(R u126 Z2388 126)⟩,⟨Z3500,(R (R Z7195 u16 16) u80 80),Z3500,Z3500⟩⟩,⟨⟨(R u65 Z840 65),Z5006,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1851,(R Z5610 u106 106),Z1851,Z1851⟩,⟨(R u116 Z2602 116),Z6688,(R u116 Z2602 116),(R u116 Z2602 116)⟩,⟨Z3735,(R (R (R Z7446 u16 16) u28 28) u80 80),Z3735,Z3735⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z4142 u84 84),Z7663,(R u65 Z70 65)⟩,⟨(R u7 Z1145 7),(R (R Z5155 u84 84) u106 106),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨Z2024,(R Z5772 u106 106),Z2024,Z2024⟩,⟨(R (R u57 Z2948 57) u61 61),Z6859,(R (R u57 Z2948 57) u61 61),(R (R u57 Z2948 57) u61 61)⟩⟩,⟨⟨(R u71 Z327 71),Z4471,Z7837,(R u71 Z327 71)⟩,⟨Z1378,(R (R Z5288 u109 109) u117 117),Z1378,Z1378⟩,⟨(R u12 Z2246 12),Z6168,(R u12 Z2246 12),(R u12 Z2246 12)⟩,⟨(R u126 Z3306 126),Z7048,(R u126 Z3306 126),(R u126 Z3306 126)⟩⟩,⟨⟨(R (R (R u12 Z571 12) u16 16) u28 28),Z4924,(R (R (R u12 Z571 12) u16 16) u28 28),(R (R (R u12 Z571 12) u16 16) u28 28)⟩,⟨Z1735,(R (R Z5526 u29 29) u93 93),Z1735,Z1735⟩,⟨(R (R Z2451 u109 109) u127 127),Z6464,(R (R Z2451 u109 109) u127 127),(R (R Z2451 u109 109) u127 127)⟩,⟨Z3531,Z7262,Z3531,Z3531⟩⟩,⟨⟨Z897,(R (R Z5032 u109 109) u117 117),Z897,Z897⟩,⟨Z1885,Z5656,Z1885,Z1885⟩,⟨(R u116 Z2649 116),Z6739,(R u116 Z2649 116),(R u116 Z2649 116)⟩,⟨Z3783,(R (R Z7470 u16 16) u80 80),Z3783,Z3783⟩⟩⟩,⟨⟨⟨(R u12 Z159 12),Z4218,Z7714,(R u12 Z159 12)⟩,⟨Z1187,Z5210,Z1187,Z1187⟩,⟨(R u120 Z2075 120),(R Z5848 u117 117),(R u120 Z2075 120),(R u120 Z2075 120)⟩,⟨(R u63 (R u57 Z3019 57) 63),Z6903,(R u63 (R u57 Z3019 57) 63),(R u63 (R u57 Z3019 57) 63)⟩⟩,⟨⟨(R u71 Z364 71),Z4530,(R u71 Z364 71),(R u71 Z364 71)⟩,⟨(R u62 Z1520 62),(R (R Z5429 u29 29) u93 93),(R u62 Z1520 62),(R u62 Z1520 62)⟩,⟨(R u12 Z2262 12),Z6248,(R u12 Z2262 12),(R u12 Z2262 12)⟩,⟨Z3359,Z7084,Z3359,Z3359⟩⟩,⟨⟨(R Z676 u16 16),Z4964,(R Z676 u16 16),(R Z676 u16 16)⟩,⟨Z1787,(R (R (R (R Z5547 u29 29) u93 93) u106 106) u117 117),Z1787,Z1787⟩,⟨Z2491,Z6520,Z2491,Z2491⟩,⟨Z3620,(R (R Z7301 u16 16) u80 80),Z3620,Z3620⟩⟩,⟨⟨(R Z964 u84 84),(R (R Z5065 u84 84) u109 109),(R Z964 u84 84),(R Z964 u84 84)⟩,⟨Z1928,(R Z5680 u109 109),Z1928,Z1928⟩,⟨Z2735,(R (R Z6782 u16 16) u80 80),Z2735,Z2735⟩,⟨Z3833,Z7508,Z3833,Z3833⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3881,(R Z7568 u28 28),(R u65 Z26 65)⟩,⟨Z1076,(R (R (R (R Z5111 u29 29) u84 84) u93 93) u117 117),Z1076,Z1076⟩,⟨Z1969,Z5723,Z1969,Z1969⟩,⟨(R u63 Z2836 63),Z6811,(R u63 Z2836 63),(R u63 Z2836 63)⟩⟩,⟨⟨Z268,(R (R (R Z4391 u29 29) u93 93) u109 109),(R Z7756 u28 28),Z268⟩,⟨(R u121 (R u90 Z1270 90) 121),(R Z5239 u109 109),(R u121 (R u90 Z1270 90) 121),(R u121 (R u90 Z1270 90) 121)⟩,⟨Z2207,(R Z5992 u28 28),Z2207,Z2207⟩,⟨(R u116 Z3106 116),Z6965,(R u116 Z3106 116),(R u116 Z3106 116)⟩⟩,⟨⟨(R u65 Z431 65),(R Z4627 u109 109),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1650,(R Z5466 u106 106),Z1650,Z1650⟩,⟨(R Z2320 u61 61),(R (R Z6336 u16 16) u80 80),(R Z2320 u61 61),(R Z2320 u61 61)⟩,⟨Z3443,Z7151,Z3443,Z3443⟩⟩,⟨⟨(R u71 Z748 71),Z4991,(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1827,(R (R (R Z5582 u29 29) u93 93) u117 117),Z1827,Z1827⟩,⟨(R Z2581 u52 52),Z6628,(R Z2581 u52 52),(R Z2581 u52 52)⟩,⟨Z3691,(R (R Z7415 u16 16) u80 80),Z3691,Z3691⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4078,Z7614,(R u1 Z42 1)⟩,⟨(R Z1123 u94 94),(R Z5136 u84 84),(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨(R u7 Z1996 7),(R (R Z5753 u106 106) u109 109),(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u120 (R u116 Z2921 116) 120),(R Z6842 u28 28),(R u120 (R u116 Z2921 116) 120),(R u120 (R u116 Z2921 116) 120)⟩⟩,⟨⟨(R u7 Z306 7),(R (R Z4415 u29 29) u93 93),Z7800,(R u7 Z306 7)⟩,⟨Z1359,(R Z5264 u117 117),Z1359,Z1359⟩,⟨Z2233,Z6056,Z2233,Z2233⟩,⟨(R u126 (R (R Z3210 u94 94) u122 122) 126),(R Z6997 u28 28),(R u126 (R (R Z3210 u94 94) u122 122) 126),(R u126 (R (R Z3210 u94 94) u122 122) 126)⟩⟩,⟨⟨Z535,(R (R (R Z4907 u29 29) u84 84) u93 93),Z535,Z535⟩,⟨(R u65 Z1701 65),(R (R Z5512 u29 29) u93 93),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨Z2401,(R Z6412 u28 28),Z2401,Z2401⟩,⟨Z3506,(R (R Z7199 u16 16) u80 80),Z3506,Z3506⟩⟩,⟨⟨(R u65 Z849 65),(R Z5012 u106 106),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1857,(R Z5615 u106 106),Z1857,Z1857⟩,⟨Z2632,(R (R Z6716 u16 16) u80 80),Z2632,Z2632⟩,⟨Z3754,(R (R (R Z7450 u16 16) u28 28) u80 80),Z3754,Z3754⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R (R Z4151 u84 84) u106 106),(R Z7689 u28 28),(R u7 (R u1 Z89 1) 7)⟩,⟨(R u71 Z1158 71),(R (R Z5165 u84 84) u109 109),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨Z2052,(R Z5781 u106 106),Z2052,Z2052⟩,⟨(R u121 Z2957 121),Z6865,(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R u71 Z331 71),(R Z4482 u109 109),Z7850,(R u71 Z331 71)⟩,⟨Z1388,(R Z5299 u117 117),Z1388,Z1388⟩,⟨Z2250,Z6184,Z2250,Z2250⟩,⟨Z3321,(R (R Z7069 u16 16) u80 80),Z3321,Z3321⟩⟩,⟨⟨Z606,Z4928,Z606,Z606⟩,⟨Z1757,(R (R (R Z5532 u29 29) u93 93) u106 106),Z1757,Z1757⟩,⟨Z2455,Z6480,Z2455,Z2455⟩,⟨Z3550,Z7268,Z3550,Z3550⟩⟩,⟨⟨Z909,(R Z5038 u117 117),Z909,Z909⟩,⟨Z1895,Z5661,Z1895,Z1895⟩,⟨Z2665,Z6744,Z2665,Z2665⟩,⟨Z3789,(R (R Z7475 u16 16) u80 80),Z3789,Z3789⟩⟩⟩,⟨⟨⟨(R Z189 u76 76),Z4320,Z7729,(R Z189 u76 76)⟩,⟨Z1203,Z5220,Z1203,Z1203⟩,⟨(R u57 Z2086 57),Z5898,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u63 (R u57 Z3029 57) 63),Z6911,(R u63 (R u57 Z3029 57) 63),(R u63 (R u57 Z3029 57) 63)⟩⟩,⟨⟨(R Z386 u80 80),(R Z4554 u106 106),(R Z386 u80 80),(R Z386 u80 80)⟩,⟨(R u63 Z1563 63),Z5437,(R u63 Z1563 63),(R u63 Z1563 63)⟩,⟨Z2285,Z6268,Z2285,Z2285⟩,⟨Z3378,Z7100,Z3378,Z3378⟩⟩,⟨⟨Z696,(R (R (R Z4969 u29 29) u93 93) u106 106),Z696,Z696⟩,⟨Z1793,(R (R (R Z5555 u29 29) u93 93) u117 117),Z1793,Z1793⟩,⟨(R Z2503 u80 80),(R Z6544 u28 28),(R Z2503 u80 80),(R Z2503 u80 80)⟩,⟨Z3644,(R Z7356 u28 28),Z3644,Z3644⟩⟩,⟨⟨Z971,(R Z5071 u84 84),Z971,Z971⟩,⟨Z1942,Z5687,Z1942,Z1942⟩,⟨(R Z2744 u61 61),(R (R Z6786 u16 16) u80 80),(R Z2744 u61 61),(R Z2744 u61 61)⟩,⟨Z3859,Z7516,Z3859,Z3859⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3864,(R Z7527 u28 28),(R u1 Z7 1)⟩,⟨(R (R Z995 u28 28) u52 52),(R (R Z5094 u84 84) u109 109),(R (R Z995 u28 28) u52 52),(R (R Z995 u28 28) u52 52)⟩,⟨Z1952,Z5696,Z1952,Z1952⟩,⟨(R u62 Z2781 62),Z6794,(R u62 Z2781 62),(R u62 Z2781 62)⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),Z4342,(R Z7741 u28 28),(R u7 (R u1 Z195 1) 7)⟩,⟨Z1210,(R (R Z5226 u29 29) u93 93),Z1210,Z1210⟩,⟨(R (R Z2131 u106 106) u109 109),Z5934,(R (R Z2131 u106 106) u109 109),(R (R Z2131 u106 106) u109 109)⟩,⟨(R u121 Z3047 121),(R (R Z6937 u16 16) u80 80),(R u121 Z3047 121),(R u121 Z3047 121)⟩⟩,⟨⟨(R u1 Z402 1),(R Z4567 u106 106),(R u1 Z402 1),(R u1 Z402 1)⟩,⟨(R (R Z1601 u93 93) u127 127),Z5448,(R (R Z1601 u93 93) u127 127),(R (R Z1601 u93 93) u127 127)⟩,⟨(R Z2293 u76 76),(R (R Z6296 u16 16) u80 80),(R Z2293 u76 76),(R Z2293 u76 76)⟩,⟨Z3388,Z7120,Z3388,Z3388⟩⟩,⟨⟨(R (R Z704 u80 80) u94 94),(R (R (R Z4975 u29 29) u93 93) u117 117),(R (R Z704 u80 80) u94 94),(R (R Z704 u80 80) u94 94)⟩,⟨Z1813,(R (R (R (R Z5562 u29 29) u93 93) u109 109) u117 117),Z1813,Z1813⟩,⟨(R u57 Z2509 57),Z6572,(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3653,Z7394,Z3653,Z3653⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z3903 u84 84),(R Z7588 u28 28),(R u65 Z31 65)⟩,⟨Z1082,(R Z5118 u84 84),Z1082,Z1082⟩,⟨Z1975,(R Z5730 u109 109),Z1975,Z1975⟩,⟨(R u120 Z2857 120),Z6818,(R u120 Z2857 120),(R u120 Z2857 120)⟩⟩,⟨⟨Z289,(R (R Z4398 u29 29) u93 93),(R Z7765 u28 28),Z289⟩,⟨(R u90 Z1317 90),(R Z5248 u106 106),(R u90 Z1317 90),(R u90 Z1317 90)⟩,⟨Z2219,Z6008,Z2219,Z2219⟩,⟨(R Z3120 u122 122),Z6976,(R Z3120 u122 122),(R Z3120 u122 122)⟩⟩,⟨⟨(R Z465 u26 26),Z4650,(R Z465 u26 26),(R Z465 u26 26)⟩,⟨(R (R Z1658 u80 80) u94 94),(R Z5482 u109 109),(R (R Z1658 u80 80) u94 94),(R (R Z1658 u80 80) u94 94)⟩,⟨(R u62 Z2358 62),Z6356,(R u62 Z2358 62),(R u62 Z2358 62)⟩,⟨Z3452,Z7179,Z3452,Z3452⟩⟩,⟨⟨(R u1 Z814 1),Z4996,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R Z1839 u52 52),Z5596,(R Z1839 u52 52),(R Z1839 u52 52)⟩,⟨(R Z2586 u52 52),Z6652,(R Z2586 u52 52),(R Z2586 u52 52)⟩,⟨Z3712,(R (R Z7420 u16 16) u80 80),Z3712,Z3712⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4114,(R Z7633 u28 28),(R u65 Z63 65)⟩,⟨Z1129,(R Z5143 u84 84),Z1129,Z1129⟩,⟨(R u71 Z2013 71),(R (R Z5762 u106 106) u109 109),(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨(R u57 Z2935 57),Z6848,(R u57 Z2935 57),(R u57 Z2935 57)⟩⟩,⟨⟨(R u71 Z319 71),(R Z4431 u106 106),Z7814,(R u71 Z319 71)⟩,⟨Z1370,(R (R Z5273 u106 106) u117 117),Z1370,Z1370⟩,⟨Z2239,Z6080,Z2239,Z2239⟩,⟨(R (R u63 (R Z3233 u61 61) 63) u64 64),Z7012,(R (R u63 (R Z3233 u61 61) 63) u64 64),(R (R u63 (R Z3233 u61 61) 63) u64 64)⟩⟩,⟨⟨(R Z544 u76 76),(R (R Z4913 u84 84) u109 109),(R Z544 u76 76),(R Z544 u76 76)⟩,⟨Z1720,(R (R (R Z5517 u29 29) u93 93) u117 117),Z1720,Z1720⟩,⟨(R u63 Z2415 63),Z6432,(R u63 Z2415 63),(R u63 Z2415 63)⟩,⟨Z3517,Z7223,Z3517,Z3517⟩⟩,⟨⟨Z859,(R (R Z5017 u106 106) u117 117),Z859,Z859⟩,⟨(R u116 Z1863 116),Z5633,(R u116 Z1863 116),(R u116 Z1863 116)⟩,⟨(R u116 Z2640 116),Z6723,(R u116 Z2640 116),(R u116 Z2640 116)⟩,⟨Z3762,(R (R Z7462 u16 16) u80 80),Z3762,Z3762⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R Z4182 u84 84),(R Z7696 u28 28),(R u71 (R u65 Z125 65) 71)⟩,⟨(R u71 Z1169 71),(R Z5176 u84 84),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R u120 Z2064 120),(R Z5812 u117 117),(R u120 Z2064 120),(R u120 Z2064 120)⟩,⟨(R u121 Z2962 121),Z6874,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R u7 Z337 7),(R Z4498 u117 117),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨Z1393,(R (R (R Z5421 u29 29) u93 93) u106 106),Z1393,Z1393⟩,⟨(R u12 Z2255 12),Z6208,(R u12 Z2255 12),(R u12 Z2255 12)⟩,⟨Z3328,(R (R Z7075 u16 16) u80 80),Z3328,Z3328⟩⟩,⟨⟨(R Z646 u93 93),(R (R Z4952 u29 29) u93 93),(R Z646 u93 93),(R Z646 u93 93)⟩,⟨(R Z1763 u106 106),(R (R (R Z5538 u29 29) u93 93) u117 117),(R Z1763 u106 106),(R Z1763 u106 106)⟩,⟨(R (R Z2479 u16 16) u64 64),Z6501,(R (R Z2479 u16 16) u64 64),(R (R Z2479 u16 16) u64 64)⟩,⟨Z3609,Z7287,Z3609,Z3609⟩⟩,⟨⟨Z932,(R Z5058 u84 84),Z932,Z932⟩,⟨(R (R Z1921 u109 109) u117 117),(R Z5667 u106 106),(R (R Z1921 u109 109) u117 117),(R (R Z1921 u109 109) u117 117)⟩,⟨(R u116 Z2700 116),Z6757,(R u116 Z2700 116),(R u116 Z2700 116)⟩,⟨Z3806,(R (R Z7483 u16 16) u80 80),Z3806,Z3806⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3874,Z7542,(R u1 Z18 1)⟩,⟨Z1046,(R (R (R Z5103 u29 29) u84 84) u93 93),Z1046,Z1046⟩,⟨Z1957,(R Z5710 u106 106),Z1957,Z1957⟩,⟨(R u126 (R u120 Z2809 120) 126),Z6799,(R u126 (R u120 Z2809 120) 126),(R u126 (R u120 Z2809 120) 126)⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),(R (R Z4371 u29 29) u93 93),(R Z7745 u28 28),(R u71 (R u65 Z221 65) 71)⟩,⟨(R u120 Z1223 120),(R (R Z5230 u29 29) u93 93),(R u120 Z1223 120),(R u120 Z1223 120)⟩,⟨Z2160,Z5964,Z2160,Z2160⟩,⟨(R u121 Z3060 121),(R (R Z6941 u16 16) u80 80),(R u121 Z3060 121),(R u121 Z3060 121)⟩⟩,⟨⟨(R u65 Z418 65),(R Z4582 u106 106),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R (R Z1605 u93 93) u127 127),(R Z5456 u109 109),(R (R Z1605 u93 93) u127 127),(R (R Z1605 u93 93) u127 127)⟩,⟨Z2304,(R (R Z6308 u16 16) u80 80),Z2304,Z2304⟩,⟨Z3425,Z7124,Z3425,Z3425⟩⟩,⟨⟨(R u7 Z720 7),(R Z4981 u106 106),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1817,(R (R (R Z5568 u29 29) u93 93) u117 117),Z1817,Z1817⟩,⟨(R u121 Z2535 121),Z6588,(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3666,(R (R Z7403 u16 16) u80 80),Z3666,Z3666⟩⟩⟩,⟨⟨⟨Z35,(R Z4050 u84 84),(R Z7593 u28 28),Z35⟩,⟨Z1103,(R (R Z5123 u84 84) u117 117),Z1103,Z1103⟩,⟨(R u7 Z1984 7),Z5736,(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R u120 (R u116 Z2909 116) 120),Z6832,(R u120 (R u116 Z2909 116) 120),(R u120 (R u116 Z2909 116) 120)⟩⟩,⟨⟨Z293,(R (R Z4404 u29 29) u93 93),Z7772,Z293⟩,⟨(R (R (R u90 Z1337 90) u94 94) u122 122),Z5256,(R (R (R u90 Z1337 90) u94 94) u122 122),(R (R (R u90 Z1337 90) u94 94) u122 122)⟩,⟨Z2223,Z6028,Z2223,Z2223⟩,⟨(R (R u62 (R Z3194 u61 61) 62) u64 64),Z6984,(R (R u62 (R Z3194 u61 61) 62) u64 64),(R (R u62 (R Z3194 u61 61) 62) u64 64)⟩⟩,⟨⟨Z493,Z4674,Z493,Z493⟩,⟨(R u1 Z1672 1),Z5488,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R u62 Z2365 62),Z6376,(R u62 Z2365 62),(R u62 Z2365 62)⟩,⟨Z3491,(R (R (R Z7192 u16 16) u28 28) u80 80),Z3491,Z3491⟩⟩,⟨⟨(R u1 Z827 1),(R Z5002 u106 106),(R u1 Z827 1),(R u1 Z827 1)⟩,⟨(R u116 Z1847 116),Z5602,(R u116 Z1847 116),(R u116 Z1847 116)⟩,⟨Z2596,Z6672,Z2596,Z2596⟩,⟨Z3718,(R (R Z7440 u16 16) u80 80),Z3718,Z3718⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R (R Z4134 u29 29) u84 84) u93 93),(R Z7649 u28 28),(R u65 Z67 65)⟩,⟨(R u7 Z1139 7),(R (R Z5150 u84 84) u106 106),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u71 Z2021 71),(R Z5768 u106 106),(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R u57 Z2941 57),Z6856,(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨(R u71 Z324 71),(R Z4455 u117 117),Z7827,(R u71 Z324 71)⟩,⟨Z1375,(R Z5285 u109 109),Z1375,Z1375⟩,⟨Z2243,Z6108,Z2243,Z2243⟩,⟨(R u126 Z3303 126),Z7042,(R u126 Z3303 126),(R u126 Z3303 126)⟩⟩,⟨⟨(R u12 Z555 12),(R Z4919 u84 84),(R u12 Z555 12),(R u12 Z555 12)⟩,⟨Z1729,(R (R Z5523 u29 29) u93 93),Z1729,Z1729⟩,⟨(R (R Z2448 u109 109) u127 127),Z6452,(R (R Z2448 u109 109) u127 127),(R (R Z2448 u109 109) u127 127)⟩,⟨Z3524,(R Z7252 u28 28),Z3524,Z3524⟩⟩,⟨⟨Z887,(R Z5029 u109 109),Z887,Z887⟩,⟨Z1873,(R Z5648 u117 117),Z1873,Z1873⟩,⟨(R u116 Z2645 116),Z6727,(R u116 Z2645 116),(R u116 Z2645 116)⟩,⟨Z3778,(R (R Z7467 u16 16) u80 80),Z3778,Z3778⟩⟩⟩,⟨⟨⟨(R u12 Z152 12),Z4208,Z7707,(R u12 Z152 12)⟩,⟨(R u71 Z1175 71),(R (R Z5188 u84 84) u117 117),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R u120 Z2072 120),(R Z5830 u109 109),(R u120 Z2072 120),(R u120 Z2072 120)⟩,⟨(R u62 (R u57 Z2970 57) 62),Z6880,(R u62 (R u57 Z2970 57) 62),(R u62 (R u57 Z2970 57) 62)⟩⟩,⟨⟨(R u7 Z344 7),(R Z4516 u106 106),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R (R Z1445 u76 76) u84 84),(R (R Z5425 u29 29) u93 93),(R (R Z1445 u76 76) u84 84),(R (R Z1445 u76 76) u84 84)⟩,⟨Z2259,Z6232,Z2259,Z2259⟩,⟨Z3351,(R (R Z7079 u16 16) u80 80),Z3351,Z3351⟩⟩,⟨⟨Z652,(R Z4958 u109 109),Z652,Z652⟩,⟨Z1771,(R (R (R Z5544 u29 29) u93 93) u106 106),Z1771,Z1771⟩,⟨Z2485,Z6512,Z2485,Z2485⟩,⟨Z3615,(R (R Z7298 u16 16) u80 80),Z3615,Z3615⟩⟩,⟨⟨Z942,(R Z5062 u84 84),Z942,Z942⟩,⟨Z1925,Z5673,Z1925,Z1925⟩,⟨(R u120 (R u116 Z2709 116) 120),(R (R Z6764 u16 16) u80 80),(R u120 (R u116 Z2709 116) 120),(R u120 (R u116 Z2709 116) 120)⟩,⟨Z3824,Z7497,Z3824,Z3824⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3878,Z7557,(R u65 Z22 65)⟩,⟨(R (R Z1073 u93 93) u117 117),(R (R (R Z5108 u29 29) u84 84) u93 93),(R (R Z1073 u93 93) u117 117),(R (R Z1073 u93 93) u117 117)⟩,⟨Z1965,(R Z5715 u106 106),Z1965,Z1965⟩,⟨(R u126 Z2816 126),(R Z6808 u28 28),(R u126 Z2816 126),(R u126 Z2816 126)⟩⟩,⟨⟨Z247,(R (R (R Z4383 u29 29) u93 93) u106 106),(R Z7753 u28 28),Z247⟩,⟨Z1235,Z5236,Z1235,Z1235⟩,⟨Z2194,Z5980,Z2194,Z2194⟩,⟨(R (R (R Z3093 u28 28) u52 52) u64 64),Z6954,(R (R (R Z3093 u28 28) u52 52) u64 64),(R (R (R Z3093 u28 28) u52 52) u64 64)⟩⟩,⟨⟨(R u65 Z427 65),Z4602,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R (R (R Z1631 u16 16) u28 28) u64 64),(R Z5460 u117 117),(R (R (R Z1631 u16 16) u28 28) u64 64),(R (R (R Z1631 u16 16) u28 28) u64 64)⟩,⟨(R Z2316 u61 61),(R (R Z6324 u16 16) u80 80),(R Z2316 u61 61),(R Z2316 u61 61)⟩,⟨Z3434,Z7146,Z3434,Z3434⟩⟩,⟨⟨(R u71 Z742 71),Z4986,(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1822,(R (R Z5575 u29 29) u93 93),Z1822,Z1822⟩,⟨(R u121 Z2548 121),Z6612,(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3675,(R (R Z7407 u16 16) u80 80),Z3675,Z3675⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R Z4067 u29 29) u93 93),Z7607,(R u1 Z39 1)⟩,⟨Z1114,(R Z5129 u84 84),Z1114,Z1114⟩,⟨(R u7 Z1992 7),(R Z5743 u117 117),(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u120 (R u116 Z2916 116) 120),(R Z6839 u28 28),(R u120 (R u116 Z2916 116) 120),(R u120 (R u116 Z2916 116) 120)⟩⟩,⟨⟨Z297,(R (R (R Z4408 u29 29) u93 93) u117 117),Z7793,Z297⟩,⟨Z1341,Z5261,Z1341,Z1341⟩,⟨Z2228,(R (R Z6044 u16 16) u80 80),Z2228,Z2228⟩,⟨(R u126 Z3201 126),(R Z6993 u28 28),(R u126 Z3201 126),(R u126 Z3201 126)⟩⟩,⟨⟨(R u12 Z503 12),Z4703,(R u12 Z503 12),(R u12 Z503 12)⟩,⟨(R u65 Z1695 65),(R (R Z5509 u29 29) u93 93),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R u126 Z2390 126),Z6400,(R u126 Z2390 126),(R u126 Z2390 126)⟩,⟨Z3501,(R (R Z7196 u16 16) u80 80),Z3501,Z3501⟩⟩,⟨⟨(R u65 Z843 65),Z5007,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u116 Z1852 116),(R Z5611 u106 106),(R u116 Z1852 116),(R u116 Z1852 116)⟩,⟨(R Z2611 u122 122),Z6692,(R Z2611 u122 122),(R Z2611 u122 122)⟩,⟨Z3737,(R (R (R Z7447 u16 16) u28 28) u80 80),Z3737,Z3737⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z4146 u84 84),Z7674,(R u65 Z71 65)⟩,⟨(R u7 Z1146 7),(R Z5159 u84 84),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z2030,(R Z5774 u106 106),Z2030,Z2030⟩,⟨(R u121 Z2954 121),Z6860,(R u121 Z2954 121),(R u121 Z2954 121)⟩⟩,⟨⟨(R u71 Z328 71),(R Z4474 u106 106),Z7839,(R u71 Z328 71)⟩,⟨Z1379,(R Z5290 u109 109),Z1379,Z1379⟩,⟨Z2247,Z6172,Z2247,Z2247⟩,⟨Z3317,Z7050,Z3317,Z3317⟩⟩,⟨⟨(R (R (R u12 Z572 12) u16 16) u28 28),Z4925,(R (R (R u12 Z572 12) u16 16) u28 28),(R (R (R u12 Z572 12) u16 16) u28 28)⟩,⟨Z1739,(R (R Z5527 u29 29) u93 93),Z1739,Z1739⟩,⟨(R Z2452 u127 127),Z6468,(R Z2452 u127 127),(R Z2452 u127 127)⟩,⟨Z3545,Z7265,Z3545,Z3545⟩⟩,⟨⟨(R u90 Z899 90),(R Z5034 u109 109),(R u90 Z899 90),(R u90 Z899 90)⟩,⟨Z1888,Z5657,Z1888,Z1888⟩,⟨Z2655,Z6740,Z2655,Z2655⟩,⟨Z3784,(R (R Z7471 u16 16) u80 80),Z3784,Z3784⟩⟩⟩,⟨⟨⟨(R u12 Z161 12),(R Z4240 u117 117),Z7719,(R u12 Z161 12)⟩,⟨Z1193,Z5211,Z1193,Z1193⟩,⟨(R u120 Z2076 120),Z5874,(R u120 Z2076 120),(R u120 Z2076 120)⟩,⟨(R u57 Z3020 57),Z6905,(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R u71 Z366 71),Z4531,(R u71 Z366 71),(R u71 Z366 71)⟩,⟨Z1553,Z5431,Z1553,Z1553⟩,⟨Z2273,Z6252,Z2273,Z2273⟩,⟨Z3372,Z7089,Z3372,Z3372⟩⟩,⟨⟨(R Z678 u16 16),(R (R Z4966 u29 29) u93 93),(R Z678 u16 16),(R Z678 u16 16)⟩,⟨Z1788,(R (R (R Z5549 u29 29) u93 93) u106 106),Z1788,Z1788⟩,⟨Z2497,Z6524,Z2497,Z2497⟩,⟨Z3632,(R (R Z7302 u16 16) u80 80),Z3632,Z3632⟩⟩,⟨⟨(R Z966 u84 84),(R Z5067 u84 84),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨Z1931,(R Z5681 u109 109),Z1931,Z1931⟩,⟨Z2738,(R (R (R Z6783 u16 16) u28 28) u80 80),Z2738,Z2738⟩,⟨Z3835,(R Z7512 u28 28),Z3835,Z3835⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3882,Z7574,(R u65 Z27 65)⟩,⟨Z1077,(R (R (R Z5113 u29 29) u84 84) u93 93),Z1077,Z1077⟩,⟨Z1971,(R Z5725 u109 109),Z1971,Z1971⟩,⟨(R u63 Z2839 63),Z6812,(R u63 Z2839 63),(R u63 Z2839 63)⟩⟩,⟨⟨Z269,(R (R (R Z4392 u29 29) u93 93) u109 109),(R Z7759 u28 28),Z269⟩,⟨(R u121 (R u90 Z1271 90) 121),Z5241,(R u121 (R u90 Z1271 90) 121),(R u121 (R u90 Z1271 90) 121)⟩,⟨Z2210,Z5996,Z2210,Z2210⟩,⟨(R u116 Z3114 116),Z6966,(R u116 Z3114 116),(R u116 Z3114 116)⟩⟩,⟨⟨Z436,(R Z4631 u109 109),Z436,Z436⟩,⟨(R (R Z1653 u80 80) u94 94),(R Z5467 u106 106),(R (R Z1653 u80 80) u94 94),(R (R Z1653 u80 80) u94 94)⟩,⟨Z2348,(R (R Z6340 u16 16) u80 80),Z2348,Z2348⟩,⟨Z3445,Z7153,Z3445,Z3445⟩⟩,⟨⟨(R u71 Z749 71),(R Z4992 u106 106),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1829,(R Z5588 u106 106),Z1829,Z1829⟩,⟨(R Z2582 u52 52),Z6632,(R Z2582 u52 52),(R Z2582 u52 52)⟩,⟨Z3696,(R (R Z7416 u16 16) u80 80),Z3696,Z3696⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4098,Z7619,(R u1 Z43 1)⟩,⟨(R Z1124 u94 94),(R (R Z5138 u84 84) u106 106),(R Z1124 u94 94),(R Z1124 u94 94)⟩,⟨(R u7 Z1997 7),(R Z5754 u106 106),(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u120 (R u116 Z2922 116) 120),(R Z6843 u28 28),(R u120 (R u116 Z2922 116) 120),(R u120 (R u116 Z2922 116) 120)⟩⟩,⟨⟨(R u7 Z314 7),(R (R Z4416 u29 29) u93 93),Z7802,(R u7 Z314 7)⟩,⟨(R Z1362 u28 28),Z5266,(R Z1362 u28 28),(R Z1362 u28 28)⟩,⟨Z2235,Z6057,Z2235,Z2235⟩,⟨(R u63 Z3229 63),(R Z6998 u28 28),(R u63 Z3229 63),(R u63 Z3229 63)⟩⟩,⟨⟨Z538,(R Z4908 u84 84),Z538,Z538⟩,⟨(R u65 Z1703 65),(R (R (R Z5513 u29 29) u93 93) u109 109),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2402,Z6416,Z2402,Z2402⟩,⟨Z3509,Z7203,Z3509,Z3509⟩⟩,⟨⟨(R u65 Z851 65),(R (R Z5013 u106 106) u109 109),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u116 Z1858 116),Z5620,(R u116 Z1858 116),(R u116 Z1858 116)⟩,⟨Z2633,Z6717,Z2633,Z2633⟩,⟨Z3756,(R (R Z7455 u16 16) u80 80),Z3756,Z3756⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z4154 u84 84),(R Z7690 u28 28),(R u7 (R u1 Z99 1) 7)⟩,⟨(R u71 Z1161 71),(R (R Z5166 u84 84) u109 109),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R Z2053 u56 56),(R (R Z5784 u106 106) u117 117),(R Z2053 u56 56),(R Z2053 u56 56)⟩,⟨(R u121 Z2958 121),Z6866,(R u121 Z2958 121),(R u121 Z2958 121)⟩⟩,⟨⟨(R u71 Z332 71),Z4486,(R u71 Z332 71),(R u71 Z332 71)⟩,⟨Z1389,(R Z5308 u117 117),Z1389,Z1389⟩,⟨(R u12 Z2251 12),Z6188,(R u12 Z2251 12),(R u12 Z2251 12)⟩,⟨Z3322,(R (R Z7071 u16 16) u80 80),Z3322,Z3322⟩⟩,⟨⟨(R Z620 u29 29),(R Z4929 u109 109),(R Z620 u29 29),(R Z620 u29 29)⟩,⟨(R Z1759 u106 106),(R (R (R Z5534 u29 29) u93 93) u109 109),(R Z1759 u106 106),(R Z1759 u106 106)⟩,⟨Z2459,Z6484,Z2459,Z2459⟩,⟨Z3551,Z7273,Z3551,Z3551⟩⟩,⟨⟨(R u90 Z910 90),Z5040,(R u90 Z910 90),(R u90 Z910 90)⟩,⟨Z1897,(R Z5663 u106 106),Z1897,Z1897⟩,⟨(R u120 (R u116 Z2693 116) 120),(R (R Z6749 u16 16) u80 80),(R u120 (R u116 Z2693 116) 120),(R u120 (R u116 Z2693 116) 120)⟩,⟨Z3792,(R (R Z7476 u16 16) u80 80),Z3792,Z3792⟩⟩⟩,⟨⟨⟨(R Z190 u84 84),Z4322,(R Z7733 u28 28),(R Z190 u84 84)⟩,⟨(R Z1205 u56 56),(R (R Z5222 u29 29) u93 93),(R Z1205 u56 56),(R Z1205 u56 56)⟩,⟨(R u57 Z2089 57),Z5910,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u63 (R u57 Z3030 57) 63),Z6912,(R u63 (R u57 Z3030 57) 63),(R u63 (R u57 Z3030 57) 63)⟩⟩,⟨⟨Z387,(R (R Z4558 u106 106) u109 109),Z387,Z387⟩,⟨(R Z1574 u29 29),Z5443,(R Z1574 u29 29),(R Z1574 u29 29)⟩,⟨(R Z2289 u106 106),Z6272,(R Z2289 u106 106),(R Z2289 u106 106)⟩,⟨Z3382,Z7102,Z3382,Z3382⟩⟩,⟨⟨(R (R Z699 u80 80) u94 94),(R (R (R Z4971 u29 29) u93 93) u109 109),(R (R Z699 u80 80) u94 94),(R (R Z699 u80 80) u94 94)⟩,⟨Z1799,(R (R Z5557 u29 29) u93 93),Z1799,Z1799⟩,⟨(R Z2504 u80 80),(R Z6548 u28 28),(R Z2504 u80 80),(R Z2504 u80 80)⟩,⟨Z3645,(R Z7357 u28 28),Z3645,Z3645⟩⟩,⟨⟨Z973,(R (R (R Z5088 u29 29) u84 84) u93 93),Z973,Z973⟩,⟨Z1945,(R Z5689 u117 117),Z1945,Z1945⟩,⟨(R Z2745 u61 61),(R (R Z6787 u16 16) u80 80),(R Z2745 u61 61),(R Z2745 u61 61)⟩,⟨Z3860,Z7518,Z3860,Z3860⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z3866,(R Z7530 u28 28),(R u1 Z15 1)⟩,⟨(R (R Z996 u28 28) u52 52),(R Z5096 u84 84),(R (R Z996 u28 28) u52 52),(R (R Z996 u28 28) u52 52)⟩,⟨Z1953,Z5700,Z1953,Z1953⟩,⟨(R u62 Z2789 62),Z6795,(R u62 Z2789 62),(R u62 Z2789 62)⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),Z4346,(R Z7742 u28 28),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u120 Z1212 120),(R (R (R Z5227 u29 29) u93 93) u109 109),(R u120 Z1212 120),(R u120 Z1212 120)⟩,⟨Z2141,Z5950,Z2141,Z2141⟩,⟨(R u121 Z3048 121),(R (R Z6938 u16 16) u80 80),(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨(R u1 Z404 1),(R Z4570 u106 106),(R u1 Z404 1),(R u1 Z404 1)⟩,⟨(R (R Z1602 u93 93) u127 127),(R Z5450 u117 117),(R (R Z1602 u93 93) u127 127),(R (R Z1602 u93 93) u127 127)⟩,⟨(R (R Z2294 u76 76) u106 106),(R (R Z6300 u16 16) u80 80),(R (R Z2294 u76 76) u106 106),(R (R Z2294 u76 76) u106 106)⟩,⟨Z3390,Z7121,Z3390,Z3390⟩⟩,⟨⟨Z705,(R (R Z4977 u29 29) u93 93),Z705,Z705⟩,⟨Z1814,(R (R (R Z5564 u29 29) u93 93) u109 109),Z1814,Z1814⟩,⟨(R u57 Z2512 57),Z6576,(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3656,(R (R Z7398 u16 16) u80 80),Z3656,Z3656⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3915,(R Z7589 u28 28),(R u65 Z32 65)⟩,⟨Z1088,(R (R Z5119 u84 84) u109 109),Z1088,Z1088⟩,⟨Z1976,Z5732,Z1976,Z1976⟩,⟨(R u120 Z2858 120),Z6825,(R u120 Z2858 120),(R u120 Z2858 120)⟩⟩,⟨⟨Z290,(R (R Z4399 u29 29) u93 93),(R Z7767 u28 28),Z290⟩,⟨(R u90 Z1322 90),Z5252,(R u90 Z1322 90),(R u90 Z1322 90)⟩,⟨Z2220,Z6012,Z2220,Z2220⟩,⟨(R u62 Z3191 62),Z6977,(R u62 Z3191 62),(R u62 Z3191 62)⟩⟩,⟨⟨(R u90 Z472 90),Z4654,(R u90 Z472 90),(R u90 Z472 90)⟩,⟨Z1659,(R Z5483 u109 109),Z1659,Z1659⟩,⟨(R u62 Z2360 62),Z6360,(R u62 Z2360 62),(R u62 Z2360 62)⟩,⟨Z3456,Z7185,Z3456,Z3456⟩⟩,⟨⟨(R u1 Z817 1),Z4997,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R Z1842 u52 52),(R Z5598 u106 106),(R Z1842 u52 52),(R Z1842 u52 52)⟩,⟨(R u116 Z2587 116),Z6656,(R u116 Z2587 116),(R u116 Z2587 116)⟩,⟨Z3713,(R (R Z7427 u16 16) u80 80),Z3713,Z3713⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4115,Z7634,(R u65 Z64 65)⟩,⟨(R u7 Z1132 7),(R (R Z5144 u84 84) u117 117),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u71 Z2016 71),(R (R Z5763 u106 106) u109 109),(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R u57 Z2936 57),Z6849,(R u57 Z2936 57),(R u57 Z2936 57)⟩⟩,⟨⟨(R u71 Z320 71),(R Z4439 u109 109),Z7823,(R u71 Z320 71)⟩,⟨Z1372,(R Z5275 u106 106),Z1372,Z1372⟩,⟨Z2240,Z6084,Z2240,Z2240⟩,⟨(R (R u63 (R Z3234 u61 61) 63) u64 64),Z7017,(R (R u63 (R Z3234 u61 61) 63) u64 64),(R (R u63 (R Z3234 u61 61) 63) u64 64)⟩⟩,⟨⟨Z545,(R Z4914 u84 84),Z545,Z545⟩,⟨Z1723,(R (R Z5519 u29 29) u93 93),Z1723,Z1723⟩,⟨Z2423,Z6436,Z2423,Z2423⟩,⟨Z3519,Z7227,Z3519,Z3519⟩⟩,⟨⟨Z864,(R Z5019 u106 106),Z864,Z864⟩,⟨(R u116 Z1864 116),(R Z5634 u117 117),(R u116 Z1864 116),(R u116 Z1864 116)⟩,⟨(R u116 Z2642 116),Z6724,(R u116 Z2642 116),(R u116 Z2642 116)⟩,⟨Z3763,(R (R Z7463 u16 16) u80 80),Z3763,Z3763⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R (R Z4200 u29 29) u93 93),Z7697,(R u71 (R u65 Z126 65) 71)⟩,⟨(R u71 Z1171 71),(R (R Z5179 u84 84) u117 117),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨Z2067,(R Z5818 u109 109),Z2067,Z2067⟩,⟨(R u121 Z2963 121),Z6875,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R u7 Z338 7),(R Z4500 u117 117),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R u90 Z1421 90),(R (R Z5422 u29 29) u93 93),(R u90 Z1421 90),(R u90 Z1421 90)⟩,⟨Z2256,Z6212,Z2256,Z2256⟩,⟨Z3333,(R (R Z7076 u16 16) u80 80),Z3333,Z3333⟩⟩,⟨⟨(R (R Z649 u93 93) u109 109),Z4954,(R (R Z649 u93 93) u109 109),(R (R Z649 u93 93) u109 109)⟩,⟨(R Z1764 u106 106),(R (R Z5540 u29 29) u93 93),(R Z1764 u106 106),(R Z1764 u106 106)⟩,⟨(R (R Z2480 u16 16) u64 64),Z6504,(R (R Z2480 u16 16) u64 64),(R (R Z2480 u16 16) u64 64)⟩,⟨Z3610,(R (R Z7293 u16 16) u80 80),Z3610,Z3610⟩⟩,⟨⟨Z938,(R (R (R Z5059 u29 29) u84 84) u93 93),Z938,Z938⟩,⟨(R (R Z1922 u109 109) u117 117),(R (R Z5668 u106 106) u117 117),(R (R Z1922 u109 109) u117 117),(R (R Z1922 u109 109) u117 117)⟩,⟨(R u120 (R u116 Z2703 116) 120),Z6759,(R u120 (R u116 Z2703 116) 120),(R u120 (R u116 Z2703 116) 120)⟩,⟨Z3808,(R (R Z7485 u16 16) u80 80),Z3808,Z3808⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3875,Z7547,(R u65 Z19 65)⟩,⟨(R Z1047 u29 29),(R (R (R Z5104 u29 29) u84 84) u93 93),(R Z1047 u29 29),(R Z1047 u29 29)⟩,⟨Z1960,(R Z5711 u106 106),Z1960,Z1960⟩,⟨(R u126 (R u120 Z2812 120) 126),Z6801,(R u126 (R u120 Z2812 120) 126),(R u126 (R u120 Z2812 120) 126)⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),(R (R Z4374 u29 29) u93 93),(R Z7747 u28 28),(R u71 (R u65 Z231 65) 71)⟩,⟨(R u120 Z1224 120),(R (R (R Z5231 u29 29) u93 93) u117 117),(R u120 Z1224 120),(R u120 Z1224 120)⟩,⟨Z2161,Z5968,Z2161,Z2161⟩,⟨(R Z3069 u127 127),(R (R Z6942 u16 16) u80 80),(R Z3069 u127 127),(R Z3069 u127 127)⟩⟩,⟨⟨(R u65 Z421 65),(R Z4583 u106 106),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1606,Z5457,Z1606,Z1606⟩,⟨Z2308,(R (R (R Z6312 u16 16) u28 28) u80 80),Z2308,Z2308⟩,⟨Z3427,(R Z7130 u28 28),Z3427,Z3427⟩⟩,⟨⟨(R u7 Z722 7),(R Z4983 u109 109),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1818,(R (R Z5570 u29 29) u93 93),Z1818,Z1818⟩,⟨(R u121 Z2541 121),Z6592,(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3668,(R (R Z7404 u16 16) u80 80),Z3668,Z3668⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4054,Z7597,(R u1 Z36 1)⟩,⟨Z1105,(R Z5125 u84 84),Z1105,Z1105⟩,⟨(R u7 Z1986 7),Z5738,(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R u120 (R u116 Z2910 116) 120),Z6833,(R u120 (R u116 Z2910 116) 120),(R u120 (R u116 Z2910 116) 120)⟩⟩,⟨⟨Z294,(R (R (R Z4405 u29 29) u93 93) u117 117),Z7777,Z294⟩,⟨(R (R u90 Z1338 90) u122 122),(R Z5258 u106 106),(R (R u90 Z1338 90) u122 122),(R (R u90 Z1338 90) u122 122)⟩,⟨Z2224,Z6036,Z2224,Z2224⟩,⟨(R u126 Z3195 126),Z6985,(R u126 Z3195 126),(R u126 Z3195 126)⟩⟩,⟨⟨(R u12 Z496 12),Z4675,(R u12 Z496 12),(R u12 Z496 12)⟩,⟨(R u65 Z1689 65),Z5492,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u62 Z2367 62),Z6380,(R u62 Z2367 62),(R u62 Z2367 62)⟩,⟨Z3495,(R (R Z7193 u16 16) u80 80),Z3495,Z3495⟩⟩,⟨⟨(R u1 Z828 1),Z5003,(R u1 Z828 1),(R u1 Z828 1)⟩,⟨Z1849,(R Z5604 u117 117),Z1849,Z1849⟩,⟨(R u116 Z2598 116),Z6676,(R u116 Z2598 116),(R u116 Z2598 116)⟩,⟨Z3724,(R (R (R Z7444 u16 16) u28 28) u80 80),Z3724,Z3724⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R (R Z4136 u29 29) u84 84) u93 93),Z7656,(R u65 Z68 65)⟩,⟨(R u7 Z1141 7),(R (R Z5151 u84 84) u106 106),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u71 Z2022 71),(R Z5769 u106 106),(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R u57 Z2945 57),Z6857,(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨(R u71 Z325 71),Z4463,Z7829,(R u71 Z325 71)⟩,⟨Z1376,(R Z5286 u109 109),Z1376,Z1376⟩,⟨Z2244,(R (R Z6112 u16 16) u80 80),Z2244,Z2244⟩,⟨(R u126 (R u120 Z3304 120) 126),Z7044,(R u126 (R u120 Z3304 120) 126),(R u126 (R u120 Z3304 120) 126)⟩⟩,⟨⟨(R u12 Z561 12),Z4922,(R u12 Z561 12),(R u12 Z561 12)⟩,⟨Z1732,(R (R (R Z5524 u29 29) u93 93) u109 109),Z1732,Z1732⟩,⟨(R Z2449 u109 109),(R Z6456 u28 28),(R Z2449 u109 109),(R Z2449 u109 109)⟩,⟨Z3525,(R Z7253 u28 28),Z3525,Z3525⟩⟩,⟨⟨(R Z888 u26 26),(R Z5030 u109 109),(R Z888 u26 26),(R Z888 u26 26)⟩,⟨Z1876,(R Z5653 u106 106),Z1876,Z1876⟩,⟨(R u116 Z2646 116),(R (R Z6733 u16 16) u80 80),(R u116 Z2646 116),(R u116 Z2646 116)⟩,⟨Z3780,(R (R Z7468 u16 16) u80 80),Z3780,Z3780⟩⟩⟩,⟨⟨⟨(R u12 Z156 12),Z4210,Z7708,(R u12 Z156 12)⟩,⟨Z1177,(R (R Z5208 u29 29) u93 93),Z1177,Z1177⟩,⟨(R u120 Z2073 120),(R Z5843 u117 117),(R u120 Z2073 120),(R u120 Z2073 120)⟩,⟨(R u62 (R u57 Z2971 57) 62),(R (R Z6886 u16 16) u80 80),(R u62 (R u57 Z2971 57) 62),(R u62 (R u57 Z2971 57) 62)⟩⟩,⟨⟨(R u71 Z361 71),Z4518,(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R u62 Z1515 62),(R (R Z5426 u29 29) u93 93),(R u62 Z1515 62),(R u62 Z1515 62)⟩,⟨(R u12 Z2260 12),(R (R Z6236 u16 16) u80 80),(R u12 Z2260 12),(R u12 Z2260 12)⟩,⟨Z3352,(R (R Z7081 u16 16) u80 80),Z3352,Z3352⟩⟩,⟨⟨Z657,Z4959,Z657,Z657⟩,⟨Z1773,(R (R (R Z5545 u29 29) u93 93) u106 106),Z1773,Z1773⟩,⟨Z2486,Z6516,Z2486,Z2486⟩,⟨Z3616,(R (R Z7299 u16 16) u80 80),Z3616,Z3616⟩⟩,⟨⟨Z943,(R (R Z5063 u84 84) u106 106),Z943,Z943⟩,⟨Z1926,(R Z5676 u117 117),Z1926,Z1926⟩,⟨(R u116 (R Z2716 u84 84) 116),(R (R Z6779 u16 16) u80 80),(R u116 (R Z2716 u84 84) 116),(R u116 (R Z2716 u84 84) 116)⟩,⟨Z3825,(R Z7502 u28 28),Z3825,Z3825⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3879,Z7561,(R u65 Z23 65)⟩,⟨(R (R Z1074 u93 93) u117 117),(R (R (R Z5109 u29 29) u84 84) u93 93),(R (R Z1074 u93 93) u117 117),(R (R Z1074 u93 93) u117 117)⟩,⟨Z1966,(R Z5717 u109 109),Z1966,Z1966⟩,⟨(R u126 Z2818 126),Z6809,(R u126 Z2818 126),(R u126 Z2818 126)⟩⟩,⟨⟨Z259,(R (R (R Z4384 u29 29) u93 93) u106 106),(R Z7754 u28 28),Z259⟩,⟨(R (R Z1256 u26 26) u29 29),(R Z5237 u106 106),(R (R Z1256 u26 26) u29 29),(R (R Z1256 u26 26) u29 29)⟩,⟨Z2196,Z5984,Z2196,Z2196⟩,⟨(R (R Z3094 u28 28) u64 64),Z6955,(R (R Z3094 u28 28) u64 64),(R (R Z3094 u28 28) u64 64)⟩⟩,⟨⟨(R u65 Z428 65),Z4614,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R (R (R Z1632 u16 16) u28 28) u64 64),Z5462,(R (R (R Z1632 u16 16) u28 28) u64 64),(R (R (R Z1632 u16 16) u28 28) u64 64)⟩,⟨(R Z2318 u61 61),(R (R Z6328 u16 16) u80 80),(R Z2318 u61 61),(R Z2318 u61 61)⟩,⟨Z3437,Z7147,Z3437,Z3437⟩⟩,⟨⟨(R u71 Z745 71),(R Z4987 u117 117),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1823,(R (R (R Z5577 u29 29) u93 93) u117 117),Z1823,Z1823⟩,⟨(R Z2556 u117 117),Z6616,(R Z2556 u117 117),(R Z2556 u117 117)⟩,⟨Z3677,(R (R Z7412 u16 16) u80 80),Z3677,Z3677⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),(R (R Z4068 u29 29) u93 93),Z7608,(R u1 Z40 1)⟩,⟨Z1115,(R Z5131 u84 84),Z1115,Z1115⟩,⟨(R u7 Z1993 7),Z5745,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u120 (R u116 Z2917 116) 120),(R Z6840 u28 28),(R u120 (R u116 Z2917 116) 120),(R u120 (R u116 Z2917 116) 120)⟩⟩,⟨⟨Z298,(R (R Z4413 u29 29) u93 93),Z7798,Z298⟩,⟨Z1352,Z5262,Z1352,Z1352⟩,⟨Z2230,Z6048,Z2230,Z2230⟩,⟨(R u126 Z3202 126),(R Z6995 u28 28),(R u126 Z3202 126),(R u126 Z3202 126)⟩⟩,⟨⟨Z519,(R Z4904 u84 84),Z519,Z519⟩,⟨(R u65 Z1698 65),(R (R Z5510 u29 29) u93 93),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u126 Z2394 126),Z6404,(R u126 Z2394 126),(R u126 Z2394 126)⟩,⟨Z3503,(R (R Z7197 u16 16) u80 80),Z3503,Z3503⟩⟩,⟨⟨(R u65 Z845 65),(R Z5008 u117 117),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u116 Z1854 116),(R Z5612 u106 106),(R u116 Z1854 116),(R u116 Z1854 116)⟩,⟨Z2613,Z6700,Z2613,Z2613⟩,⟨Z3738,(R (R (R Z7448 u16 16) u28 28) u80 80),Z3738,Z3738⟩⟩⟩,⟨⟨⟨Z87,(R Z4147 u84 84),Z7682,Z87⟩,⟨(R u7 Z1148 7),(R Z5160 u84 84),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z2041,(R Z5777 u106 106),Z2041,Z2041⟩,⟨(R u121 Z2955 121),Z6863,(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R u71 Z329 71),(R Z4475 u106 106),Z7843,(R u71 Z329 71)⟩,⟨Z1384,Z5292,Z1384,Z1384⟩,⟨Z2248,(R (R Z6176 u16 16) u80 80),Z2248,Z2248⟩,⟨Z3318,Z7060,Z3318,Z3318⟩⟩,⟨⟨Z599,Z4926,Z599,Z599⟩,⟨Z1744,(R (R (R Z5528 u29 29) u93 93) u117 117),Z1744,Z1744⟩,⟨(R (R Z2453 u109 109) u127 127),Z6472,(R (R Z2453 u109 109) u127 127),(R (R Z2453 u109 109) u127 127)⟩,⟨Z3546,Z7266,Z3546,Z3546⟩⟩,⟨⟨(R u90 Z907 90),Z5036,(R u90 Z907 90),(R u90 Z907 90)⟩,⟨Z1893,Z5658,Z1893,Z1893⟩,⟨Z2658,Z6741,Z2658,Z2658⟩,⟨Z3786,(R (R Z7473 u16 16) u80 80),Z3786,Z3786⟩⟩⟩,⟨⟨⟨Z164,(R (R Z4313 u29 29) u93 93),Z7723,Z164⟩,⟨Z1194,Z5216,Z1194,Z1194⟩,⟨Z2078,Z5878,Z2078,Z2078⟩,⟨(R u57 Z3021 57),Z6906,(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨(R u71 Z367 71),(R Z4539 u117 117),(R u71 Z367 71),(R u71 Z367 71)⟩,⟨(R u63 Z1560 63),Z5432,(R u63 Z1560 63),(R u63 Z1560 63)⟩,⟨Z2274,(R Z6256 u28 28),Z2274,Z2274⟩,⟨Z3373,Z7090,Z3373,Z3373⟩⟩,⟨⟨Z683,(R (R Z4967 u29 29) u93 93),Z683,Z683⟩,⟨Z1790,(R (R (R Z5551 u29 29) u93 93) u109 109),Z1790,Z1790⟩,⟨Z2501,Z6532,Z2501,Z2501⟩,⟨Z3635,(R (R Z7303 u16 16) u80 80),Z3635,Z3635⟩⟩,⟨⟨(R Z967 u84 84),(R Z5068 u84 84),(R Z967 u84 84),(R Z967 u84 84)⟩,⟨Z1934,(R (R Z5683 u109 109) u117 117),Z1934,Z1934⟩,⟨(R Z2740 u61 61),(R (R Z6784 u16 16) u80 80),(R Z2740 u61 61),(R Z2740 u61 61)⟩,⟨Z3854,Z7513,Z3854,Z3854⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3883,(R Z7578 u28 28),(R u65 Z28 65)⟩,⟨Z1078,(R Z5115 u84 84),Z1078,Z1078⟩,⟨Z1972,(R Z5726 u109 109),Z1972,Z1972⟩,⟨(R u63 Z2840 63),Z6813,(R u63 Z2840 63),(R u63 Z2840 63)⟩⟩,⟨⟨Z270,(R (R Z4394 u29 29) u93 93),(R Z7760 u28 28),Z270⟩,⟨(R u121 Z1276 121),(R Z5243 u117 117),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2212,Z6000,Z2212,Z2212⟩,⟨(R u116 Z3115 116),Z6967,(R u116 Z3115 116),(R u116 Z3115 116)⟩⟩,⟨⟨Z440,(R (R Z4635 u109 109) u117 117),Z440,Z440⟩,⟨(R Z1654 u94 94),(R (R Z5469 u106 106) u117 117),(R Z1654 u94 94),(R Z1654 u94 94)⟩,⟨(R u62 Z2351 62),(R (R Z6345 u16 16) u80 80),(R u62 Z2351 62),(R u62 Z2351 62)⟩,⟨Z3446,Z7154,Z3446,Z3446⟩⟩,⟨⟨(R u71 Z751 71),Z4993,(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1831,(R Z5590 u109 109),Z1831,Z1831⟩,⟨(R Z2583 u52 52),Z6636,(R Z2583 u52 52),(R Z2583 u52 52)⟩,⟨Z3707,(R (R Z7417 u16 16) u80 80),Z3707,Z3707⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4102,Z7623,(R u1 Z44 1)⟩,⟨(R Z1126 u94 94),(R (R Z5140 u84 84) u109 109),(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨(R u71 Z2007 71),(R (R Z5757 u106 106) u117 117),(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨(R u120 (R u116 Z2923 116) 120),(R Z6844 u28 28),(R u120 (R u116 Z2923 116) 120),(R u120 (R u116 Z2923 116) 120)⟩⟩,⟨⟨(R u7 Z316 7),Z4422,Z7804,(R u7 Z316 7)⟩,⟨(R Z1363 u28 28),(R (R Z5269 u106 106) u109 109),(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨Z2236,Z6060,Z2236,Z2236⟩,⟨(R u63 Z3230 63),Z7003,(R u63 Z3230 63),(R u63 Z3230 63)⟩⟩,⟨⟨(R Z540 u76 76),(R Z4909 u84 84),(R Z540 u76 76),(R Z540 u76 76)⟩,⟨(R u65 Z1704 65),(R (R Z5514 u29 29) u93 93),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R u63 Z2404 63),Z6420,(R u63 Z2404 63),(R u63 Z2404 63)⟩,⟨Z3510,Z7204,Z3510,Z3510⟩⟩,⟨⟨(R u65 Z853 65),(R Z5014 u106 106),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R u116 Z1860 116),(R Z5626 u109 109),(R u116 Z1860 116),(R u116 Z1860 116)⟩,⟨(R Z2634 u52 52),Z6719,(R Z2634 u52 52),(R Z2634 u52 52)⟩,⟨Z3758,(R (R Z7456 u16 16) u80 80),Z3758,Z3758⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z4162 u84 84),(R Z7691 u28 28),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u71 Z1163 71),(R (R Z5167 u84 84) u109 109),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R Z2054 u56 56),(R (R Z5792 u109 109) u117 117),(R Z2054 u56 56),(R Z2054 u56 56)⟩,⟨(R u121 Z2959 121),Z6868,(R u121 Z2959 121),(R u121 Z2959 121)⟩⟩,⟨⟨(R u71 Z333 71),Z4490,(R u71 Z333 71),(R u71 Z333 71)⟩,⟨Z1390,(R (R Z5418 u29 29) u93 93),Z1390,Z1390⟩,⟨(R u12 Z2252 12),Z6192,(R u12 Z2252 12),(R u12 Z2252 12)⟩,⟨Z3323,(R (R (R Z7072 u16 16) u28 28) u80 80),Z3323,Z3323⟩⟩,⟨⟨Z621,Z4931,Z621,Z621⟩,⟨(R Z1760 u106 106),(R (R Z5535 u29 29) u93 93),(R Z1760 u106 106),(R Z1760 u106 106)⟩,⟨(R Z2475 u64 64),Z6492,(R Z2475 u64 64),(R Z2475 u64 64)⟩,⟨Z3555,Z7278,Z3555,Z3555⟩⟩,⟨⟨(R Z913 u84 84),(R Z5043 u117 117),(R Z913 u84 84),(R Z913 u84 84)⟩,⟨Z1898,(R (R Z5664 u106 106) u109 109),Z1898,Z1898⟩,⟨(R u116 Z2695 116),(R Z6754 u28 28),(R u116 Z2695 116),(R u116 Z2695 116)⟩,⟨Z3801,(R (R Z7478 u16 16) u80 80),Z3801,Z3801⟩⟩⟩,⟨⟨⟨(R (R Z191 u76 76) u84 84),(R Z4330 u106 106),(R Z7734 u28 28),(R (R Z191 u76 76) u84 84)⟩,⟨(R Z1206 u56 56),(R (R Z5223 u29 29) u93 93),(R Z1206 u56 56),(R Z1206 u56 56)⟩,⟨(R u57 Z2095 57),Z5922,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u63 (R u57 Z3031 57) 63),(R (R Z6932 u16 16) u80 80),(R u63 (R u57 Z3031 57) 63),(R u63 (R u57 Z3031 57) 63)⟩⟩,⟨⟨(R u1 Z389 1),(R (R Z4560 u106 106) u109 109),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1584,(R Z5444 u106 106),Z1584,Z1584⟩,⟨(R (R Z2290 u76 76) u106 106),Z6276,(R (R Z2290 u76 76) u106 106),(R (R Z2290 u76 76) u106 106)⟩,⟨Z3384,Z7103,Z3384,Z3384⟩⟩,⟨⟨(R (R Z701 u80 80) u94 94),(R (R Z4972 u29 29) u93 93),(R (R Z701 u80 80) u94 94),(R (R Z701 u80 80) u94 94)⟩,⟨Z1802,(R (R (R Z5559 u29 29) u93 93) u109 109),Z1802,Z1802⟩,⟨(R Z2505 u80 80),(R Z6552 u28 28),(R Z2505 u80 80),(R Z2505 u80 80)⟩,⟨Z3647,(R Z7358 u28 28),Z3647,Z3647⟩⟩,⟨⟨Z976,(R Z5089 u84 84),Z976,Z976⟩,⟨Z1949,Z5691,Z1949,Z1949⟩,⟨Z2772,(R (R Z6788 u16 16) u80 80),Z2772,Z2772⟩,⟨Z3861,(R Z7522 u28 28),Z3861,Z3861⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p36014 ok36014)
