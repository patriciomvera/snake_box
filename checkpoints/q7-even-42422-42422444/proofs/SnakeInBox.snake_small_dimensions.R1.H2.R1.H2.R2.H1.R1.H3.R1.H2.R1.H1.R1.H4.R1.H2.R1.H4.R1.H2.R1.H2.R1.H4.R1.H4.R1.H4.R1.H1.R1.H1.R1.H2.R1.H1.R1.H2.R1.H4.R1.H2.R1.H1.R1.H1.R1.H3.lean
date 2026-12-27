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
private def s40685 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 3375437) (lf 7010528436916257636364) (lf 155653)) (node (lf 127005875298467) (lf 117656804737110) (lf 8191327250706466537534) (lf 127005875298467)) (node (lf 119310502109321) (lf 100061598400566) (lf 119310502109321) (lf 119310502109321)) (node (lf 16040911015) (lf 1130488178931875862) (lf 16040911015) (lf 16040911015))) (node (node (lf 900799099506311300) (lf 3506557) (lf 828747003898052630) (lf 900799099506311300)) (node (lf 12819243183) (lf 7527091322972686172188) (lf 12819243183) (lf 12819243183)) (node (lf 16040730831) (lf 109958276907066) (lf 16040730831) (lf 16040730831)) (node (lf 958547) (lf 138001058709546) (lf 958547) (lf 958547))) (node (node (lf 1543675923) (lf 9060565032) (lf 122056797306916) (lf 1543675923)) (node (lf 12953526455) (lf 918828887084204072) (lf 12953526455) (lf 12953526455)) (node (lf 122609976533143) (lf 918844281186779208) (lf 122609976533143) (lf 122609976533143)) (node (lf 7986864191) (lf 7674476113383164837896) (lf 7986864191) (lf 7986864191))) (node (node (lf 85837127663780156267462668) (lf 126452897726522) (lf 8191327236412815376420) (lf 85837127663780156267462668)) (node (lf 8338874188302428700867) (lf 819749694074175532) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 123160269340830) (lf 1117018059967332442) (lf 123160269340830) (lf 123160269340830)) (node (lf 3162407) (lf 7674638242969750470664) (lf 3162407) (lf 3162407)))) (node (node (node (lf 1204363) (lf 3539291) (lf 7674737324360576057356) (lf 1204363)) (node (lf 90067113590792198824411146) (lf 136348770959450) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 99740291233317385788735498) (lf 7896107283534492270646) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 2040009) (lf 1130496975293464602) (lf 2040009) (lf 2040009))) (node (node (lf 81000833945388945089052676) (lf 819740903148535836) (lf 7969741119849947774998) (lf 81000833945388945089052676)) (node (lf 11215841098488869093392) (lf 1116978477548388380) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 123709085573325) (lf 126450683035706) (lf 123709085573325) (lf 123709085573325)) (node (lf 1859795) (lf 1130525564072607792) (lf 1859795) (lf 1859795))) (node (node (lf 10537312403) (lf 94567328858156) (lf 122057602613296) (lf 10537312403)) (node (lf 4094124077) (lf 1116992771199516712) (lf 4094124077) (lf 4094124077)) (node (lf 8120967257) (lf 1117002666804461640) (lf 8120967257) (lf 8120967257)) (node (lf 3227907) (lf 7231799291609604079624) (lf 3227907) (lf 3227907))) (node (node (lf 6375858207) (lf 105562445135936) (lf 7969885243834116915238) (lf 6375858207)) (node (lf 13758931077) (lf 94565114003500) (lf 13758931077) (lf 13758931077)) (node (lf 141302345490641) (lf 2056309) (lf 141302345490641) (lf 141302345490641)) (node (lf 3375405) (lf 7305793433487435923464) (lf 3375405) (lf 3375405)))) (node (node (node (lf 4630683653) (lf 3408231) (lf 107762072190996) (lf 4630683653)) (node (lf 59926403964941) (lf 1117019159478976523) (lf 59926403964941) (lf 59926403964941)) (node (lf 51132458639373) (lf 8486466144289054965814) (lf 51132458639373) (lf 51132458639373)) (node (lf 7315693645) (lf 2056376) (lf 7315693645) (lf 7315693645))) (node (node (lf 647199) (lf 1008892084880637963) (lf 93468823470106) (lf 647199)) (node (lf 12282388643) (lf 900805694495195164) (lf 12282388643) (lf 12282388643)) (node (lf 1728707) (lf 8412616123096857378880) (lf 1728707) (lf 1728707)) (node (lf 7986667575) (lf 1130534361105285182) (lf 7986667575) (lf 7986667575))) (node (node (lf 819742003734659206) (lf 900819990360948790) (lf 122058944790596) (lf 819742003734659206)) (node (lf 864796144030826654) (lf 1116998268757737512) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 52232909840411) (lf 1035940071327088716) (lf 52232909840411) (lf 52232909840411)) (node (lf 3244301) (lf 111059801817096) (lf 3244301) (lf 3244301))) (node (node (lf 11476967587) (lf 963880280480464968) (lf 7969885249331675054128) (lf 11476967587)) (node (lf 127008023044291) (lf 8486403088396713525292) (lf 127008023044291) (lf 127008023044291)) (node (lf 15369789635) (lf 1130494775062216712) (lf 15369789635) (lf 15369789635)) (node (lf 3391803) (lf 81373255860236) (lf 3391803) (lf 3391803)))) (node (node (node (lf 319495) (lf 3424627) (lf 7674638249566820237332) (lf 319495)) (node (lf 1062946280693907596) (lf 1116978477548240924) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 8707854107422429315212) (lf 1116992771199942710) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 131407076245678) (lf 1130514568150859812) (lf 131407076245678) (lf 131407076245678))) (node (node (lf 1695919) (lf 3892641803) (lf 7453250302382673575962) (lf 1695919)) (node (lf 11437512784544503578646) (lf 85769021243420) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 120960776175764) (lf 9150548936441364922432) (lf 120960776175764) (lf 120960776175764)) (node (lf 17249018073) (lf 1130525566220091472) (lf 17249018073) (lf 17249018073))) (node (node (lf 50031738724379) (lf 1116992772206690358) (lf 7305658340891777351716) (lf 50031738724379)) (node (lf 140750441873584) (lf 1008923970718318632) (lf 140750441873584) (lf 140750441873584)) (node (lf 15101304989) (lf 1117010363385856086) (lf 15101304989) (lf 15101304989)) (node (lf 3490073) (lf 7010510420318724866056) (lf 3490073) (lf 3490073))) (node (node (lf 125905692565667) (lf 1008918476045942860) (lf 1071964475802632260) (lf 125905692565667)) (node (lf 48933166948361) (lf 1035922479141044268) (lf 48933166948361) (lf 48933166948361)) (node (lf 15906676901) (lf 1130493675819008012) (lf 15906676901) (lf 15906676901)) (node (lf 3195205) (lf 8781343810401557757964) (lf 3195205) (lf 3195205))))) (node (node (node (node (lf 548883) (lf 3211601) (lf 8191120057635816423436) (lf 548883)) (node (lf 1035927981531652230) (lf 1117010363385823243) (lf 7969930296323065118788) (lf 1035927981531652230)) (node (lf 14027399305) (lf 100062672142390) (lf 14027399305) (lf 14027399305)) (node (lf 127008828350631) (lf 1130496975025029142) (lf 127008828350631) (lf 127008828350631))) (node (node (lf 106507) (lf 3408255) (lf 104463671476246) (lf 106507)) (node (lf 16040452267) (lf 8412535038512355262492) (lf 16040452267) (lf 16040452267)) (node (lf 14966972615) (lf 1026932871938015290) (lf 14966972615) (lf 14966972615)) (node (lf 974899) (lf 1130514568553513002) (lf 974899) (lf 974899))) (node (node (lf 3422773267) (lf 136348770959400) (lf 107763280150566) (lf 3422773267)) (node (lf 136352328261814) (lf 1026915279751708712) (lf 136352328261814) (lf 136352328261814)) (node (lf 9076770979996205891734) (lf 918844282260521032) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 210014640652350) (lf 6124985639985762959368) (lf 210014640652350) (lf 210014640652350))) (node (node (lf 121506572181645) (lf 9060565050) (lf 7305703377987562766374) (lf 121506572181645)) (node (lf 97926681079912863791333380) (lf 8264961094718503436332) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 1843297) (lf 8486529217773582450784) (lf 1843297) (lf 1843297)) (node (lf 3309863) (lf 882806691161735176) (lf 3309863) (lf 3309863)))) (node (node (node (lf 1597587) (lf 3408225) (lf 6493929535256949604372) (lf 1597587)) (node (lf 96218878664867) (lf 1035951066443415563) (lf 96218878664867) (lf 96218878664867)) (node (lf 113263389532298) (lf 8486403093894271664182) (lf 113263389532298) (lf 113263389532298)) (node (lf 59930564976683) (lf 1130511268944838682) (lf 59930564976683) (lf 59930564976683))) (node (node (lf 112710479093893) (lf 85771235573788) (lf 7969786155846221561878) (lf 112710479093893)) (node (lf 11879702701) (lf 864776896402423836) (lf 11879702701) (lf 11879702701)) (node (lf 123709085556937) (lf 1035951066443415610) (lf 123709085556937) (lf 123709085556937)) (node (lf 991349) (lf 138001998348358) (lf 991349) (lf 991349))) (node (node (lf 10537312389) (lf 1026915279751708683) (lf 13557497930) (lf 10537312389)) (node (lf 4094009373) (lf 6040272936) (lf 4094009373) (lf 4094009373)) (node (lf 16711885015) (lf 9150593976835685220424) (lf 16711885015) (lf 16711885015)) (node (lf 3318163) (lf 8191029983444245594120) (lf 3318163) (lf 3318163))) (node (node (lf 12819095703) (lf 1026926277217255488) (lf 7010555475006696325162) (lf 12819095703)) (node (lf 1630279) (lf 7896071249239915102252) (lf 1630279) (lf 1630279)) (node (lf 1013431976714764496) (lf 138001460928574) (lf 1013431976714764496) (lf 1013431976714764496)) (node (lf 3522861) (lf 8191237149027105013768) (lf 3522861) (lf 3522861)))) (node (node (node (lf 11074084997) (lf 3391851) (lf 118757188632596) (lf 11074084997)) (node (lf 90673421238059478307651596) (lf 774704900767809564) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 121510062301387) (lf 1026920777310224438) (lf 121510062301387) (lf 121510062301387)) (node (lf 1941709) (lf 16845979722) (lf 1941709) (lf 1941709))) (node (node (lf 1187975) (lf 1035913683047514123) (lf 107762474844186) (lf 1187975)) (node (lf 12013838485) (lf 8412634117704157593628) (lf 12013838485) (lf 12013838485)) (node (lf 14564352197) (lf 7896125303430559924288) (lf 14564352197) (lf 14564352197)) (node (lf 16577781975) (lf 1130525565414785092) (lf 16577781975) (lf 16577781975))) (node (node (lf 7896026205551422750854) (lf 100064618561590) (lf 122059079008326) (lf 7896026205551422750854)) (node (lf 864796144030826654) (lf 1008916274136809512) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 12765570287955624935450) (lf 8486511192379956658252) (lf 12765570287955624935450) (lf 12765570287955624935450)) (node (lf 3211535) (lf 130851011411976) (lf 3211535) (lf 3211535))) (node (node (lf 12013854883) (lf 1008916276754251848) (lf 882809992917844030) (lf 12013854883)) (node (lf 8486466154191170060422) (lf 8265060173910305767468) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 1035953273856082082) (lf 1130507969201946632) (lf 1035953273856082082) (lf 1035953273856082082)) (node (lf 3522875) (lf 6051207673089068548108) (lf 3522875) (lf 3522875)))) (node (node (node (lf 1368199) (lf 3424633) (lf 891813891221798932) (lf 1368199)) (node (lf 3288719403) (lf 7379472334386467536924) (lf 3288719403) (lf 3288719403)) (node (lf 5436465223) (lf 105559156588602) (lf 5436465223) (lf 5436465223)) (node (lf 1958065) (lf 1130496976098770982) (lf 1958065) (lf 1958065))) (node (node (lf 3288473613) (lf 109960223064104) (lf 909828290133966874) (lf 3288473613)) (node (lf 105015777091735) (lf 1008892085552283676) (lf 105015777091735) (lf 105015777091735)) (node (lf 52232641372183) (lf 105560230543424) (lf 52232641372183) (lf 52232641372183)) (node (lf 893021) (lf 1130534363252768862) (lf 893021) (lf 893021))) (node (node (lf 85232590957989897477251082) (lf 105557411708939) (lf 828759099465662500) (lf 85232590957989897477251082)) (node (lf 5033746499) (lf 123151745499176) (lf 5033746499) (lf 5033746499)) (node (lf 1826911) (lf 9150593984532266614870) (lf 1826911) (lf 1826911)) (node (lf 3293467) (lf 7674593206973476683784) (lf 3293467) (lf 3293467))) (node (node (lf 125905692565637) (lf 1035940071326973963) (lf 936859785516154954) (lf 125905692565637)) (node (lf 12101460473106039078920) (lf 8486511174787770613804) (lf 12101460473106039078920) (lf 12101460473106039078920)) (node (lf 56631493189671) (lf 101164465954828) (lf 56631493189671) (lf 56631493189671)) (node (lf 3211591) (lf 12349177868) (lf 3211591) (lf 3211591))))) (node (node (node (node (lf 1138821) (lf 3424599) (lf 909828289194442764) (lf 1138821)) (node (lf 26940786647049) (lf 125351037190155) (lf 8781587036667273412678) (lf 26940786647049)) (node (lf 50033081294923) (lf 7896071254737473241142) (lf 50033081294923) (lf 50033081294923)) (node (lf 1892581) (lf 1130512368188047382) (lf 1892581) (lf 1892581))) (node (node (lf 1155211) (lf 3539327) (lf 114359276273686) (lf 1155211)) (node (lf 8781505959783715651750) (lf 900805692213379100) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 1712209) (lf 117653784674362) (lf 1712209) (lf 1712209)) (node (lf 13651122103079349665842) (lf 1130534359763107882) (lf 13651122103079349665842) (lf 13651122103079349665842))) (node (node (lf 10403111059) (lf 94567328596012) (lf 104465013653546) (lf 10403111059)) (node (lf 34638576050203) (lf 100059450884136) (lf 34638576050203) (lf 34638576050203)) (node (lf 53332287348809) (lf 8412679177889687191624) (lf 53332287348809) (lf 53332287348809)) (node (lf 17249018049) (lf 7305577260705321746440) (lf 17249018049) (lf 17249018049))) (node (node (lf 990878240020267148) (lf 136347495383051) (lf 909828290939273254) (lf 990878240020267148)) (node (lf 125907840311491) (lf 864785690750566444) (lf 125907840311491) (lf 125907840311491)) (node (lf 1585320401457348696) (lf 9150621011627589025888) (lf 1585320401457348696) (lf 1585320401457348696)) (node (lf 3506473) (lf 972878683709308936) (lf 3506473) (lf 3506473)))) (node (node (node (lf 872488965) (lf 3514795) (lf 8191029990041315360788) (lf 872488965)) (node (lf 95668988559498) (lf 1117015860944044043) (lf 95668988559498) (lf 95668988559498)) (node (lf 44535388921925) (lf 8265060179407863906358) (lf 44535388921925) (lf 44535388921925)) (node (lf 13355938164705535475786) (lf 999883787524096026) (lf 13355938164705535475786) (lf 13355938164705535475786))) (node (node (lf 7526974222789667537028) (lf 900805696441352220) (lf 7674737329858134196246) (lf 7526974222789667537028)) (node (lf 11879686289) (lf 864776897476165660) (lf 11879686289) (lf 11879686289)) (node (lf 14027432081) (lf 1117018059967332410) (lf 14027432081) (lf 14027432081)) (node (lf 8121147495) (lf 138003608961118) (lf 8121147495) (lf 8121147495))) (node (node (lf 3691175955) (lf 1116987273641295883) (lf 111063425695806) (lf 3691175955)) (node (lf 4362592311) (lf 7114014760) (lf 4362592311) (lf 4362592311)) (node (lf 15101272265) (lf 1035937872572366920) (lf 15101272265) (lf 15101272265)) (node (lf 3547567) (lf 90169080578056) (lf 3547567) (lf 3547567))) (node (node (lf 1335331) (lf 1035933474257109003) (lf 1071957877793341482) (lf 1335331)) (node (lf 56630687899719) (lf 8486367059599694495788) (lf 56630687899719) (lf 56630687899719)) (node (lf 1153045214430691536) (lf 138002668888144) (lf 1153045214430691536) (lf 1153045214430691536)) (node (lf 3309873) (lf 7674755336560062316552) (lf 3309873) (lf 3309873)))) (node (node (node (lf 13221601413) (lf 3539307) (lf 7231871355800711905300) (lf 13221601413)) (node (lf 97318390292621) (lf 900805692213231644) (lf 97318390292621) (lf 97318390292621)) (node (lf 114912724033677) (lf 8412724203990356328502) (lf 114912724033677) (lf 114912724033677)) (node (lf 15906480301) (lf 15972868206) (lf 15906480301) (lf 15906480301))) (node (node (lf 1302667) (lf 1116978478823964700) (lf 6272631660065350516762) (lf 1302667)) (node (lf 101167016476820) (lf 963856088204754972) (lf 101167016476820) (lf 101167016476820)) (node (lf 14832836805) (lf 8486421113790339317824) (lf 14832836805) (lf 14832836805)) (node (lf 2039929) (lf 1130522267014070342) (lf 2039929) (lf 2039929))) (node (node (lf 5972860937) (lf 1008906378532012043) (lf 130855440597066) (lf 5972860937)) (node (lf 175926223028284) (lf 1117002666804314152) (lf 175926223028284) (lf 175926223028284)) (node (lf 6510321755) (lf 1026932872340865100) (lf 6510321755) (lf 6510321755)) (node (lf 3326223) (lf 828752500516749320) (lf 3326223) (lf 3326223))) (node (node (lf 8338730055520019054755) (lf 1035937872303685643) (lf 972881985465417790) (lf 8338730055520019054755)) (node (lf 44535120453701) (lf 9150503889449974857772) (lf 44535120453701) (lf 44535120453701)) (node (lf 13134568224772871192612) (lf 1130517864806744072) (lf 13134568224772871192612) (lf 13134568224772871192612)) (node (lf 3375425) (lf 6051225687487578062860) (lf 3375425) (lf 3375425)))) (node (node (node (lf 2751537157) (lf 3539321) (lf 8781532965983954173972) (lf 2751537157)) (node (lf 3154468903) (lf 8264916049926136627228) (lf 3154468903) (lf 3154468903)) (node (lf 6375989323) (lf 105560230330426) (lf 6375989323) (lf 6375989323)) (node (lf 15906513073) (lf 1130511269750145062) (lf 15906513073) (lf 15906513073))) (node (node (lf 5436219409) (lf 9060433960) (lf 93469494558756) (lf 5436219409)) (node (lf 135802102669463) (lf 9150611967044938924060) (lf 135802102669463) (lf 135802102669463)) (node (lf 122610110881991) (lf 1008911876761583680) (lf 122610110881991) (lf 122610110881991)) (node (lf 2105595) (lf 6051162634893771505672) (lf 2105595) (lf 2105595))) (node (node (lf 85772310036618) (lf 117653516009483) (lf 855785095276511268) (lf 85772310036618)) (node (lf 13624713411) (lf 136347495645224) (lf 13624713411) (lf 13624713411)) (node (lf 6376087639) (lf 9150621006130030886998) (lf 6376087639) (lf 6376087639)) (node (lf 3440925) (lf 6494019600652427411464) (lf 3440925) (lf 3440925))) (node (node (lf 30239321546787) (lf 117656804606038) (lf 999917876880851032) (lf 30239321546787)) (node (lf 119311039013063) (lf 1026915280154820652) (lf 119311039013063) (lf 119311039013063)) (node (lf 13208400242012121219142) (lf 1130514566540247052) (lf 13208400242012121219142) (lf 13208400242012121219142)) (node (lf 3408201) (lf 111060070252556) (lf 3408201) (lf 3408201))))) (node (node (node (node (lf 1138823) (lf 3391835) (lf 1071957875780075532) (lf 1138823)) (node (lf 1333091880732491784) (lf 7114276875) (lf 1333091880732491784) (lf 1333091880732491784)) (node (lf 58829979607107) (lf 8486367065097252634678) (lf 58829979607107) (lf 58829979607107)) (node (lf 16711999689) (lf 1130534358420930582) (lf 16711999689) (lf 16711999689))) (node (node (lf 1155085) (lf 85764591550475) (lf 6493992586751244533782) (lf 1155085)) (node (lf 26941055115281) (lf 1008892084880883740) (lf 26941055115281) (lf 26941055115281)) (node (lf 101553310987325458780586000) (lf 117654858416186) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 2023603) (lf 1130512369932877872) (lf 2023603) (lf 2023603))) (node (node (lf 14161240211) (lf 918828891043889196) (lf 12349472816) (lf 14161240211)) (node (lf 11584834534455803985946) (lf 100061598367784) (lf 11584834534455803985946) (lf 11584834534455803985946)) (node (lf 5973401673) (lf 1008916274136957000) (lf 5973401673) (lf 5973401673)) (node (lf 3162371) (lf 8781316786604770230280) (lf 3162371) (lf 3162371))) (node (node (lf 4228112411) (lf 918839886160166976) (lf 7305793449980110340134) (lf 4228112411)) (node (lf 112713432342661) (lf 94564040261676) (lf 112713432342661) (lf 112713432342661)) (node (lf 123710025212121) (lf 1117019159479009382) (lf 123710025212121) (lf 123710025212121)) (node (lf 3244331) (lf 7674701293364533772296) (lf 3244331) (lf 3244331)))) (node (node (node (lf 1409392645) (lf 3457381) (lf 93468420816916) (lf 1409392645)) (node (lf 26941055131661) (lf 125353654567012) (lf 26941055131661) (lf 26941055131661)) (node (lf 51132458688581) (lf 9150503894947532996662) (lf 51132458688581) (lf 51132458688581)) (node (lf 1941613) (lf 16845684774) (lf 1941613) (lf 1941613))) (node (node (lf 385041) (lf 963856087935844363) (lf 7969930271034297679894) (lf 385041)) (node (lf 3959873587) (lf 900805693421453340) (lf 3959873587) (lf 3959873587)) (node (lf 8265082710607389065360) (lf 7527172407557188288576) (lf 8265082710607389065360) (lf 8265082710607389065360)) (node (lf 974935) (lf 1130514569895690302) (lf 974935) (lf 974935))) (node (node (lf 84023517546408279781031942) (lf 100064886734902) (lf 108864805060676) (lf 84023517546408279781031942)) (node (lf 4228309039) (lf 105559156588584) (lf 4228309039) (lf 4228309039)) (node (lf 1117015867454570696) (lf 963882477557563468) (lf 1117015867454570696) (lf 1117015867454570696)) (node (lf 3227913) (lf 12349145096) (lf 3227913) (lf 3227913))) (node (node (lf 2886000675) (lf 1116998269764829248) (lf 1071957878195994672) (lf 2886000675)) (node (lf 98531217821735768226848774) (lf 7896107278036934131756) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 6778806339) (lf 1130485978969063432) (lf 6778806339) (lf 6778806339)) (node (lf 3424567) (lf 8191291192222633558024) (lf 3424567) (lf 3424567)))) (node (node (node (lf 7231862348606289805445) (lf 3342703) (lf 7231889370199221420052) (lf 7231862348606289805445)) (node (lf 130304007577741) (lf 1008892084880736284) (lf 130304007577741) (lf 130304007577741)) (node (lf 130305886822541) (lf 1026920777712959542) (lf 130305886822541) (lf 130305886822541)) (node (lf 7449960495) (lf 1130500274499485732) (lf 7449960495) (lf 7449960495))) (node (node (lf 1433735) (lf 100064618266664) (lf 828753601236353050) (lf 1433735)) (node (lf 34638307680295) (lf 9150548916650155622428) (lf 34638307680295) (lf 34638307680295)) (node (lf 120960776290500) (lf 8265105220901695832128) (lf 120960776290500) (lf 120960776290500)) (node (lf 206716307144792) (lf 1130522267282505802) (lf 206716307144792) (lf 206716307144792))) (node (node (lf 153937533632520) (lf 1035927978913873974) (lf 130856380121176) (lf 153937533632520)) (node (lf 106115624272048) (lf 1035940071326973992) (lf 106115624272048) (lf 106115624272048)) (node (lf 6510321693) (lf 1008923970718351446) (lf 6510321693) (lf 6510321693)) (node (lf 3227927) (lf 7969732104954111623176) (lf 3227927) (lf 3227927))) (node (node (lf 55528088969221) (lf 1117002668079775816) (lf 909834889216999492) (lf 55528088969221)) (node (lf 44535120453641) (lf 8486466138791496826924) (lf 44535120453641) (lf 44535120453641)) (node (lf 15369789637) (lf 1130485979237498892) (lf 15369789637) (lf 15369789637)) (node (lf 3506497) (lf 828747003226963980) (lf 3506497) (lf 3506497)))) (node (node (node (lf 4899282953) (lf 3391869) (lf 7674755343157132083220) (lf 4899282953)) (node (lf 7449468967) (lf 9150359765465805717532) (lf 7449468967) (lf 7449468967)) (node (lf 7449862223) (lf 109957203165242) (lf 7449862223) (lf 7449862223)) (node (lf 17248690353) (lf 1130522264866586662) (lf 17248690353) (lf 17248690353))) (node (node (lf 11879456905) (lf 125353386082344) (lf 108862657576996) (lf 11879456905)) (node (lf 9076653869361651925142) (lf 819749693805658152) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 119311441649815) (lf 1035933474525855808) (lf 119311441649815) (lf 119311441649815)) (node (lf 2105565) (lf 828739306377019400) (lf 2105565) (lf 2105565))) (node (node (lf 33537051025421) (lf 123154362794042) (lf 7969876235535350530084) (lf 33537051025421)) (node (lf 14161600707) (lf 1117018059967332392) (lf 14161600707) (lf 14161600707)) (node (lf 123710025162959) (lf 123152416637018) (lf 123710025162959) (lf 123710025162959)) (node (lf 3195173) (lf 7010555456314998652936) (lf 3195173) (lf 3195173))) (node (node (lf 88858040197222780681601030) (lf 1026938369496236039) (lf 7969876249829001691198) (lf 88858040197222780681601030)) (node (lf 13490512009) (lf 864791188308705334) (lf 13490512009) (lf 13490512009)) (node (lf 15504007367) (lf 16845537300) (lf 15504007367) (lf 15504007367)) (node (lf 3244363) (lf 6272640659568023879692) (lf 3244363) (lf 3244363)))))) (node (node (node (node (node (lf 286725) (lf 3391821) (lf 7305676342096147333132) (lf 286725)) (node (lf 819750800901554310) (lf 117654858416139) (lf 7674737355146901635140) (lf 819750800901554310)) (node (lf 13490495625) (lf 1008906378532044854) (lf 13490495625) (lf 13490495625)) (node (lf 16577781959) (lf 16845553686) (lf 16577781959) (lf 16577781959))) (node (node (lf 109960357789828) (lf 3539325) (lf 91269531746326) (lf 109960357789828)) (node (lf 16040468655) (lf 7896026204447548293148) (lf 16040468655) (lf 16040468655)) (node (lf 13893198023) (lf 1117002666804314170) (lf 13893198023) (lf 13893198023)) (node (lf 958515) (lf 1130507971483648042) (lf 958515) (lf 958515))) (node (node (lf 1812111379) (lf 9329000488) (lf 93469628776486) (lf 1812111379)) (node (lf 16711622839) (lf 963864884028997672) (lf 16711622839) (lf 16711622839)) (node (lf 9076798002144061571270) (lf 8265060189303468556360) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 7986733119) (lf 7969624018563054534664) (lf 7986733119) (lf 7986733119))) (node (node (lf 10478164998020038557708) (lf 126450682773515) (lf 828755801064947750) (lf 10478164998020038557708)) (node (lf 1613893) (lf 7084369473998944649260) (lf 1613893) (lf 1613893)) (node (lf 123160269275294) (lf 126450951569498) (lf 123160269275294) (lf 123160269275294)) (node (lf 3211559) (lf 7969786148149640167432) (lf 3211559) (lf 3211559)))) (node (node (node (lf 1335435) (lf 3211615) (lf 8781559983183671934988) (lf 1335435)) (node (lf 90068884478223274941366282) (lf 1026943869403299936) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 113813212455107) (lf 900819987072614454) (lf 113813212455107) (lf 113813212455107)) (node (lf 136354878750920) (lf 1130500273828397082) (lf 136354878750920) (lf 136354878750920))) (node (node (lf 81000834017446539126980612) (lf 819740903416971292) (lf 6494019608349008805910) (lf 81000834017446539126980612)) (node (lf 11215908654132681342992) (lf 7379562406379015110684) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 14027448525) (lf 7114276922) (lf 14027448525) (lf 14027448525)) (node (lf 1859763) (lf 1130534360165761072) (lf 1859763) (lf 1859763))) (node (node (lf 10537312403) (lf 1008900883591462956) (lf 12752191550) (lf 10537312403)) (node (lf 4094124061) (lf 105557411708968) (lf 4094124061) (lf 4094124061)) (node (lf 8120901705) (lf 8412724213885960978504) (lf 8120901705) (lf 8120901705)) (node (lf 3252619) (lf 7305586267904576503816) (lf 3252619) (lf 3252619))) (node (node (lf 10671579287) (lf 1008911878707740736) (lf 7969930279830390702118) (lf 10671579287)) (node (lf 125907840311429) (lf 1116987273641410604) (lf 125907840311429) (lf 125907840311429)) (node (lf 123709890961617) (lf 137999716098084) (lf 123709890961617) (lf 123709890961617)) (node (lf 3391789) (lf 7453367386077380771848) (lf 3391789) (lf 3391789)))) (node (node (node (lf 4630814725) (lf 3424615) (lf 108861583835156) (lf 4630814725)) (node (lf 26941055082509) (lf 1117019160754192486) (lf 26941055082509) (lf 26941055082509)) (node (lf 100344827939109294114947084) (lf 963870382929657910) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 7315693613) (lf 16845881406) (lf 7315693613) (lf 7315693613))) (node (node (lf 647215) (lf 1008892087766876188) (lf 96767358402586) (lf 647215)) (node (lf 12282388627) (lf 9150485866255372320796) (lf 12282388627) (lf 12282388627)) (node (lf 1728659) (lf 8486403099391829803072) (lf 1728659) (lf 1728659)) (node (lf 16712130791) (lf 1130512371275055172) (lf 16712130791) (lf 16712130791))) (node (node (lf 963857191810515078) (lf 918834388870463542) (lf 111063962566726) (lf 963857191810515078)) (node (lf 105565935550638) (lf 918844280247222312) (lf 105565935550638) (lf 105565935550638)) (node (lf 50033349713947) (lf 112157300310092) (lf 50033349713947) (lf 50033349713947)) (node (lf 3260685) (lf 114358336749576) (lf 3260685) (lf 3260685))) (node (node (lf 12013838499) (lf 963880280748900424) (lf 7969930285327948841008) (lf 12013838499)) (node (lf 127008023109831) (lf 900814490588217388) (lf 127008023109831) (lf 127008023109831)) (node (lf 15369789603) (lf 1130496974085505032) (lf 15369789603) (lf 15369789603)) (node (lf 3440955) (lf 7453151215494289850380) (lf 3440955) (lf 3440955)))) (node (node (node (lf 581639) (lf 3252619) (lf 7969786154746709934100) (lf 581639)) (node (lf 1062944631225090188) (lf 6715389547731715719196) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 8707854109071898083468) (lf 900825483422728250) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 1958125) (lf 1130517866685792292) (lf 1958125) (lf 1958125))) (node (node (lf 7600842271574581133446) (lf 9328607272) (lf 8191120065332397817882) (lf 7600842271574581133446)) (node (lf 11437512780695877238806) (lf 1116978477548650524) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 1761367) (lf 1008911876090445888) (lf 1761367) (lf 1761367)) (node (lf 17249018041) (lf 1130534362313244752) (lf 17249018041) (lf 17249018041))) (node (node (lf 50031738740763) (lf 1116992771199516683) (lf 7969741127546529169444) (lf 50031738740763)) (node (lf 1597507) (lf 1026938369496236072) (lf 1597507) (lf 1597507)) (node (lf 1810637) (lf 8412724221582542372950) (lf 1810637) (lf 1810637)) (node (lf 3195163) (lf 7231871349203642138632) (lf 3195163) (lf 3195163))) (node (node (lf 15369281699) (lf 1026932871938015243) (lf 936857586492899398) (lf 15369281699)) (node (lf 48933703852041) (lf 94565114265644) (lf 48933703852041) (lf 48933703852041)) (node (lf 15369543845) (lf 1130494775330652172) (lf 15369543845) (lf 15369543845)) (node (lf 3227973) (lf 91268860657676) (lf 3227973) (lf 3227973))))) (node (node (node (node (lf 548899) (lf 3342673) (lf 8781415867995595816972) (lf 548899)) (node (lf 26940786663461) (lf 1117010364661170262) (lf 8191327254005001420868) (lf 26940786663461)) (node (lf 14564270217) (lf 1116992771199549494) (lf 14564270217) (lf 14564270217)) (node (lf 131407143297191) (lf 1130500273559961622) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 221195) (lf 3441023) (lf 107762206408726) (lf 221195)) (node (lf 12819226791) (lf 8486322014807327686684) (lf 12819226791) (lf 12819226791)) (node (lf 16040714439) (lf 1035940071326974010) (lf 16040714439) (lf 16040714439)) (node (lf 811091) (lf 1130517867088445482) (lf 811091) (lf 811091))) (node (node (lf 5570256915) (lf 819749693805658123) (lf 111061815083046) (lf 5570256915)) (node (lf 34638710399003) (lf 1035922479140667432) (lf 34638710399003) (lf 34638710399003)) (node (lf 9076798002144061472918) (lf 9150503904843137646664) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 210014640521278) (lf 6493920521460625080328) (lf 210014640521278) (lf 210014640521278))) (node (node (lf 86321998758028) (lf 7114014731) (lf 7969786164642314584102) (lf 86321998758028)) (node (lf 112713432342723) (lf 8412535047308448284716) (lf 112713432342723) (lf 112713432342723)) (node (lf 53332690051161) (lf 1026943867457142880) (lf 53332690051161) (lf 53332690051161)) (node (lf 3326247) (lf 891813890416492552) (lf 3326247) (lf 3326247)))) (node (node (node (lf 1597603) (lf 3440993) (lf 7010438369321756573716) (lf 1597603)) (node (lf 783720904639398026) (lf 123154362876000) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 112163810721930) (lf 900819988146356278) (lf 112163810721930) (lf 112163810721930)) (node (lf 61030076801099) (lf 1130512368456482842) (lf 61030076801099) (lf 61030076801099))) (node (node (lf 112711552835717) (lf 864776899422322716) (lf 891813891356016662) (lf 112711552835717)) (node (lf 12953460911) (lf 8265006121918684200988) (lf 12953460911) (lf 12953460911)) (node (lf 14027432137) (lf 123152416636986) (lf 14027432137) (lf 14027432137)) (node (lf 958565) (lf 138002266783818) (lf 958565) (lf 958565))) (node (node (lf 1286293) (lf 1035922479140667403) (lf 13960151120) (lf 1286293)) (node (lf 1564735) (lf 123151745237032) (lf 1564735) (lf 1564735)) (node (lf 123709622509769) (lf 8486529204579442917448) (lf 123709622509769) (lf 123709622509769)) (node (lf 3416479) (lf 84671522357256) (lf 3416479) (lf 3416479))) (node (node (lf 14966579351) (lf 1026926274868150283) (lf 7969786166841337839658) (lf 14966579351)) (node (lf 47833655337027) (lf 864785692495446060) (lf 47833655337027) (lf 47833655337027)) (node (lf 1153045214564942040) (lf 138001863581764) (lf 1153045214564942040) (lf 1153045214564942040)) (node (lf 3178801) (lf 7674737322161552801800) (lf 3178801) (lf 3178801)))) (node (node (node (lf 13221568645) (lf 3441003) (lf 122055723565076) (lf 13221568645)) (node (lf 90673421238057828838834188) (lf 819740897712603164) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 114912724082829) (lf 1035927976699183158) (lf 114912724082829) (lf 114912724082829)) (node (lf 1941677) (lf 16846028880) (lf 1941677) (lf 1941677))) (node (node (lf 1302673) (lf 85769020735499) (lf 108861986488346) (lf 1302673)) (node (lf 12416491669) (lf 8486421093999130017820) (lf 12416491669) (lf 12416491669)) (node (lf 14564352149) (lf 918839883140268096) (lf 14564352149) (lf 14564352149)) (node (lf 16577781943) (lf 1130534361507938372) (lf 16577781943) (lf 16577781943))) (node (node (lf 1543675913) (lf 100061598367755) (lf 114362765934666) (lf 1543675913)) (node (lf 105015575691422) (lf 1026930672914726952) (lf 105015575691422) (lf 105015575691422)) (node (lf 12765561280206010400794) (lf 1008918473831350348) (lf 12765561280206010400794) (lf 12765561280206010400794)) (node (lf 3244303) (lf 6125057697579801018376) (lf 3244303) (lf 3244303))) (node (node (lf 15235080355) (lf 1008916277022687304) (lf 891817192172601406) (lf 15235080355)) (node (lf 8486466157489772093574) (lf 8412634126500250615852) (lf 8486466157489772093574) (lf 8486466157489772093574)) (node (lf 1876069) (lf 1130511267736879112) (lf 1876069) (lf 1876069)) (node (lf 3244351) (lf 6272568601973985820684) (lf 3244351) (lf 3244351)))) (node (node (node (lf 1630343) (lf 3449251) (lf 936849887495585812) (lf 1630343)) (node (lf 3288719399) (lf 7527046286976412385308) (lf 3288719399) (lf 3288719399)) (node (lf 6376005711) (lf 1008911876090232890) (lf 6376005711) (lf 6376005711)) (node (lf 16040730801) (lf 1130500274633703462) (lf 16040730801) (lf 16040730801))) (node (node (lf 5435957261) (lf 112159246352424) (lf 999900282681540634) (lf 5435957261)) (node (lf 135802505339063) (lf 9150593952646429409308) (lf 135802505339063) (lf 135802505339063)) (node (lf 103367511432038939215151174) (lf 1116998268757950528) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 892989) (lf 5460866824533992112136) (lf 892989) (lf 892989))) (node (node (lf 85232590957989897410068490) (lf 109960491499578) (lf 7305703376888051138596) (lf 85232590957989897410068490)) (node (lf 5570650179) (lf 125351037190184) (lf 5570650179) (lf 5570650179)) (node (lf 53332690034775) (lf 8486529212276024311894) (lf 53332690034775) (lf 53332690034775)) (node (lf 3326235) (lf 7969741112153366380552) (lf 3326235) (lf 3326235))) (node (node (lf 15369281669) (lf 112157300195339) (lf 999910180299456586) (lf 15369281669)) (node (lf 114912455614661) (lf 1008900881645305900) (lf 114912455614661) (lf 114912455614661)) (node (lf 65428391780423) (lf 1130507969470382092) (lf 65428391780423) (lf 65428391780423)) (node (lf 3227975) (lf 104463000387596) (lf 3227975) (lf 3227975))))) (node (node (node (node (lf 1204357) (lf 3490135) (lf 936849886958714892) (lf 1204357)) (node (lf 1333091880732508196) (lf 125353654517850) (lf 8191327255104513048646) (lf 1333091880732508196)) (node (lf 50032947060803) (lf 864791190053584950) (lf 50032947060803) (lf 50032947060803)) (node (lf 16711999717) (lf 1130514567211335702) (lf 16711999717) (lf 16711999717))) (node (node (lf 1269899) (lf 117656804573195) (lf 118757322850326) (lf 1269899)) (node (lf 1450033) (lf 918820090991296540) (lf 1450033) (lf 1450033)) (node (lf 53331750412361) (lf 1008923970718318650) (lf 53331750412361) (lf 53331750412361)) (node (lf 2056439) (lf 138001058758704) (lf 2056439) (lf 2056439))) (node (node (lf 12013723795) (lf 864785690750451723) (lf 111062083518506) (lf 12013723795)) (node (lf 32439015923739) (lf 864791188308672552) (lf 32439015923739) (lf 32439015923739)) (node (lf 66526963769431) (lf 8486466154184659615816) (lf 66526963769431) (lf 66526963769431)) (node (lf 2105569) (lf 7453151213295266594824) (lf 2105569) (lf 2105569))) (node (node (lf 120956816359564) (lf 136348770959418) (lf 936849888703545382) (lf 120956816359564)) (node (lf 15369543875) (lf 900814488306401324) (lf 15369543875) (lf 15369543875)) (node (lf 1585320401457348688) (lf 1117015860944126048) (lf 1585320401457348688) (lf 1585320401457348688)) (node (lf 3522857) (lf 1071957875511640072) (lf 3522857) (lf 3522857)))) (node (node (node (lf 1409359877) (lf 3375461) (lf 84672327663636) (lf 1409359877)) (node (lf 1417261) (lf 1117015862219309152) (lf 1417261) (lf 1417261)) (node (lf 51132727140427) (lf 8412634131997808754742) (lf 51132727140427) (lf 51132727140427)) (node (lf 13355938164705535475754) (lf 1130525562596212762) (lf 13355938164705535475754) (lf 13355938164705535475754))) (node (node (lf 7527046280383705464964) (lf 900805696709787676) (lf 8191246163922941165590) (lf 7527046280383705464964)) (node (lf 12953460881) (lf 9150449837458353291292) (lf 12953460881) (lf 12953460881)) (node (lf 15101206729) (lf 126450951569466) (lf 15101206729) (lf 15101206729)) (node (lf 8121147479) (lf 1130511271360757822) (lf 8121147479) (lf 8121147479))) (node (node (lf 5838659603) (lf 1116987274916986924) (lf 114361960628286) (lf 5838659603)) (node (lf 4362592303) (lf 136347495383080) (lf 4362592303) (lf 4362592303)) (node (lf 16711950553) (lf 9150620998433449492552) (lf 16711950553) (lf 16711950553)) (node (lf 3383707) (lf 91268592222216) (lf 3383707) (lf 3383707))) (node (node (lf 2617548835) (lf 105560230330375) (lf 7453340383171314171946) (lf 2617548835)) (node (lf 98530627489893313900199942) (lf 864785693569187884) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 1859683) (lf 138004682154094) (lf 1859683) (lf 1859683)) (node (lf 3326257) (lf 7969903241739952013320) (lf 3326257) (lf 3326257)))) (node (node (node (lf 11074183301) (lf 3211631) (lf 7305658332095684329492) (lf 11074183301)) (node (lf 95119232770189) (lf 918820090991149084) (lf 95119232770189) (lf 95119232770189)) (node (lf 121510062301325) (lf 8486511180285328752694) (lf 121510062301325) (lf 121510062301325)) (node (lf 1957999) (lf 16846274670) (lf 1957999) (lf 1957999))) (node (node (lf 1433739) (lf 94560953106439) (lf 6493992588950267789338) (lf 1433739)) (node (lf 11946721428) (lf 8265105201110486532124) (lf 11946721428) (lf 11946721428)) (node (lf 14832836757) (lf 918839884214009920) (lf 14832836757) (lf 14832836757)) (node (lf 1693419988264583256) (lf 1130525565549002822) (lf 1693419988264583256) (lf 1693419988264583256))) (node (node (lf 153937533648916) (lf 1008906381418037302) (lf 118761215164496) (lf 153937533648916)) (node (lf 175926223011888) (lf 112156226453544) (lf 175926223011888) (lf 175926223011888)) (node (lf 6241869901) (lf 9150611993433217990732) (lf 6241869901) (lf 6241869901)) (node (lf 3195157) (lf 7231862342004387381256) (lf 3195157) (lf 3195157))) (node (node (lf 1351717) (lf 109960223342664) (lf 999903583229689918) (lf 1351717)) (node (lf 48933166964805) (lf 963864884297777196) (lf 48933166964805) (lf 48933166964805)) (node (lf 13134604253569890156580) (lf 1130522262853320712) (lf 13134604253569890156580) (lf 13134604253569890156580)) (node (lf 3408193) (lf 6125012663782550487052) (lf 3408193) (lf 3408193)))) (node (node (node (lf 4899020805) (lf 3187075) (lf 7674737328758622568468) (lf 4899020805)) (node (lf 4228243499) (lf 8412490002516081475612) (lf 4228243499) (lf 4228243499)) (node (lf 7449731147) (lf 1116998268757737530) (lf 7449731147) (lf 7449731147)) (node (lf 2105553) (lf 1130512369261789222) (lf 2105553) (lf 2105553))) (node (node (lf 9731940489) (lf 6040125451) (lf 96768029491236) (lf 9731940489)) (node (lf 105015642742935) (lf 1035913683316555804) (lf 105015642742935) (lf 105015642742935)) (node (lf 135804653084887) (lf 9150593972437638709312) (lf 135804653084887) (lf 135804653084887)) (node (lf 2056429) (lf 6124949611188743929864) (lf 2056429) (lf 2056429))) (node (node (lf 86871821664394) (lf 9060433978) (lf 909828290805055524) (lf 86871821664394)) (node (lf 14161584323) (lf 1026943867054456872) (lf 14161584323) (lf 14161584323)) (node (lf 6376087631) (lf 1117010363385987158) (lf 6376087631) (lf 6376087631)) (node (lf 3490077) (lf 828755799051681800) (lf 3490077) (lf 3490077))) (node (node (lf 30239724216359) (lf 117657073041494) (lf 1071978769453793374) (lf 30239724216359)) (node (lf 14027399367) (lf 9150611975841031946284) (lf 14027399367) (lf 14027399367)) (node (lf 13208400242012121219110) (lf 1130517865075179532) (lf 13208400242012121219110) (lf 13208400242012121219110)) (node (lf 3457353) (lf 118756651761676) (lf 3457353) (lf 3457353))))) (node (node (node (node (lf 1204359) (lf 3440987) (lf 7453340366678639755276) (lf 1204359)) (node (lf 1400875) (lf 9329000538) (lf 1400875) (lf 1400875)) (node (lf 99739700883462732043010058) (lf 864791191127326774) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 2040037) (lf 16845586458) (lf 2040037) (lf 2040037))) (node (node (lf 24740152582149) (lf 85771235426332) (lf 828752501456273430) (lf 24740152582149)) (node (lf 35737416605713) (lf 1026906483658801180) (lf 35737416605713) (lf 35737416605713)) (node (lf 12396576851988690042896) (lf 1117010363385823290) (lf 12396576851988690042896) (lf 12396576851988690042896)) (node (lf 2056419) (lf 1130514568956166192) (lf 2056419) (lf 2056419))) (node (node (lf 7748434236364146507923) (lf 918828891312324652) (lf 107763951239216) (lf 7748434236364146507923)) (node (lf 11584825526706189451290) (lf 1008906378532012072) (lf 11584825526706189451290) (lf 11584825526706189451290)) (node (lf 8120901719) (lf 1026930672914874440) (lf 8120901719) (lf 8120901719)) (node (lf 3187075) (lf 82472499068936) (lf 3187075) (lf 3187075))) (node (node (lf 6375596059) (lf 963875882433953856) (lf 7674728331454972461094) (lf 6375596059)) (node (lf 15369576645) (lf 1008900880973905964) (lf 15369576645) (lf 15369576645)) (node (lf 123710025212113) (lf 137997837049864) (lf 123710025212113) (lf 123710025212113)) (node (lf 3260715) (lf 7969849198544423469064) (lf 3260715) (lf 3260715)))) (node (node (node (lf 2483134469) (lf 3506533) (lf 96766955749396) (lf 2483134469)) (node (lf 59926672416811) (lf 1117018059967332363) (lf 59926672416811) (lf 59926672416811)) (node (lf 42336231399437) (lf 963870381855916086) (lf 42336231399437) (lf 42336231399437)) (node (lf 7315742821) (lf 16845717546) (lf 7315742821) (lf 7315742821))) (node (node (lf 647185) (lf 963856091493089308) (lf 8191327228716233981974) (lf 647185)) (node (lf 1499315) (lf 8265042150715703230492) (lf 1499315) (lf 1499315)) (node (lf 1728595) (lf 7896107289032050409536) (lf 1728595) (lf 1728595)) (node (lf 974903) (lf 1130517868430622782) (lf 974903) (lf 974903))) (node (node (lf 100615985488019) (lf 864791193073483830) (lf 111063828348996) (lf 100615985488019)) (node (lf 96111964126363120197550110) (lf 1008911876090232872) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 52233044189211) (lf 9150548943038434689100) (lf 52233044189211) (lf 52233044189211)) (node (lf 3326217) (lf 104462731952136) (lf 3326217) (lf 3326217))) (node (node (lf 3422904355) (lf 1116998268757737483) (lf 7674728336952530599984) (lf 3422904355)) (node (lf 98531217821735768159698950) (lf 900814489514475564) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 6778806307) (lf 1130488177992351752) (lf 6778806307) (lf 6778806307)) (node (lf 3506487) (lf 8191327221019652587528) (lf 3506487) (lf 3506487)))) (node (node (node (lf 1105927) (lf 3482023) (lf 7231916391796985692180) (lf 1105927)) (node (lf 130303739076749) (lf 1026906483658653724) (lf 130303739076749) (lf 130303739076749)) (node (lf 8707854109071898132676) (lf 9150611981338590085174) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 7449927759) (lf 138001058660388) (lf 7449927759) (lf 7449927759))) (node (node (lf 1695879) (lf 100059182333963) (lf 7453232287984164061210) (lf 1695879)) (node (lf 34638307581975) (lf 1008892084881145884) (lf 34638307581975) (lf 34638307581975)) (node (lf 120960776290452) (lf 8412679173491640680512) (lf 120960776290452) (lf 120960776290452)) (node (lf 17249018103) (lf 1130525565817438282) (lf 17249018103) (lf 17249018103))) (node (node (lf 1269787) (lf 1035927976698888203) (lf 130856782774366) (lf 1269787)) (node (lf 1153027620231119024) (lf 112157300195368) (lf 1153027620231119024) (lf 1153027620231119024)) (node (lf 6241755165) (lf 1026938369496268886) (lf 6241755165) (lf 6241755165)) (node (lf 3277079) (lf 8781388844198808289288) (lf 3277079) (lf 3277079))) (node (node (lf 10773096719422698307588) (lf 963882479503720524) (lf 936856486981271620) (lf 10773096719422698307588)) (node (lf 48933166964745) (lf 9150548925446248644652) (lf 48933166964745) (lf 48933166964745)) (node (lf 15369789605) (lf 1130488178260787212) (lf 15369789605) (lf 15369789605)) (node (lf 3522881) (lf 7010456379322219577356) (lf 3522881) (lf 3522881)))) (node (node (node (lf 79791760605864921497911300) (lf 3416479) (lf 7969930269934786052116) (lf 79791760605864921497911300)) (node (lf 7449600047) (lf 819740897981153308) (lf 7449600047) (lf 7449600047)) (node (lf 14027448523) (lf 1008916274136809530) (lf 14027448523) (lf 14027448523)) (node (lf 1153052362329948336) (lf 1130525563401519142) (lf 1153052362329948336) (lf 1153052362329948336))) (node (node (lf 14026940553) (lf 125351036780555) (lf 111061680865316) (lf 14026940553)) (node (lf 9076626847213796245654) (lf 94561892663336) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 135804250415255) (lf 9150620994035402981440) (lf 135804250415255) (lf 135804250415255)) (node (lf 1941725) (lf 7231754255613330292744) (lf 1941725) (lf 1941725))) (node (node (lf 10478164980977407000588) (lf 123154631229498) (lf 7674737337554715590692) (lf 10478164980977407000588)) (node (lf 15235342531) (lf 126450951569448) (lf 15235342531) (lf 15235342531)) (node (lf 123710025162911) (lf 1117015860944044122) (lf 123710025162911) (lf 123710025162911)) (node (lf 3227941) (lf 7231916385199915925512) (lf 3227941) (lf 3227941))) (node (node (lf 88859811084653856798556166) (lf 1035945571099918422) (lf 7674737351848366751806) (lf 88859811084653856798556166)) (node (lf 14027399365) (lf 900819985864540214) (lf 14027399365) (lf 14027399365)) (node (lf 15504007335) (lf 1130511268542185492) (lf 15504007335) (lf 15504007335)) (node (lf 3260747) (lf 828753600296828940) (lf 3260747) (lf 3260747)))))) (node (node (node (node (node (lf 548869) (lf 3457357) (lf 7453250294686092181516) (lf 548869)) (node (lf 1035923583015338118) (lf 117657073172566) (lf 7969885260326791331908) (lf 1035923583015338118)) (node (lf 14564335817) (lf 1026920777309962294) (lf 14564335817) (lf 14564335817)) (node (lf 16577781927) (lf 1130493676490096662) (lf 16577781927) (lf 16577781927))) (node (node (lf 109960827576454) (lf 3359103) (lf 96767089967126) (lf 109960827576454)) (node (lf 11745452199) (lf 819740900128636956) (lf 11745452199) (lf 11745452199)) (node (lf 14966972619) (lf 112156226453562) (lf 14966972619) (lf 14966972619)) (node (lf 974947) (lf 1130511270018580522) (lf 974947) (lf 974947))) (node (node (lf 3422724115) (lf 136348502523944) (lf 96768163708966) (lf 3422724115)) (node (lf 136902151184567) (lf 94564040146984) (lf 136902151184567) (lf 136902151184567)) (node (lf 8191327264458147414166) (lf 8412634141893413404744) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 7449862207) (lf 5534689829625983565832) (lf 7449862207) (lf 7449862207))) (node (node (lf 86322065875085) (lf 126453166161978) (lf 7453250308979743342630) (lf 86322065875085)) (node (lf 55530505183301) (lf 7379517379178834346028) (lf 55530505183301) (lf 55530505183301)) (node (lf 1008928926440472734) (lf 1117019159478976602) (lf 1008928926440472734) (lf 1008928926440472734)) (node (lf 3227943) (lf 8781442887394336833544) (lf 3227943) (lf 3227943)))) (node (node (node (lf 1597579) (lf 3277151) (lf 8191327223218675843084) (lf 1597579)) (node (lf 90068884532267570048622602) (lf 1026943867054456843) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 927853687049044106) (lf 8265042165009354391606) (lf 927853687049044106) (lf 927853687049044106)) (node (lf 61030211084363) (lf 138001058578458) (lf 61030211084363) (lf 61030211084363))) (node (node (lf 112710479126669) (lf 85770967138332) (lf 7453250300183650320406) (lf 112710479126669)) (node (lf 11215908654132681310224) (lf 7527136358968959959068) (lf 11215908654132681310224) (lf 11215908654132681310224)) (node (lf 14027448521) (lf 136347495645242) (lf 14027448521) (lf 14027448521)) (node (lf 1728691) (lf 104465953628222) (lf 1728691) (lf 1728691))) (node (node (lf 1220755) (lf 1008900880973791243) (lf 13154844740) (lf 1220755)) (node (lf 4362575917) (lf 109955995090984) (lf 4362575917) (lf 4362575917)) (node (lf 15101272279) (lf 8486511190180933402696) (lf 15101272279) (lf 15101272279)) (node (lf 3260675) (lf 7674521149379438624776) (lf 3260675) (lf 3260675))) (node (node (lf 12819095707) (lf 1008911876090232843) (lf 8781623047872106397734) (lf 12819095707)) (node (lf 15369543813) (lf 7379562415175108132908) (lf 15369543813) (lf 15369543813)) (node (lf 141302345441489) (lf 138000118751274) (lf 141302345441489) (lf 141302345441489)) (node (lf 3440941) (lf 7674728314962298044424) (lf 3440941) (lf 3440941)))) (node (node (node (lf 9463472261) (lf 3457383) (lf 111060607123476) (lf 9463472261)) (node (lf 90671650296583557193433100) (lf 136347495776267) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 100344827939107644646129676) (lf 9150548930943806783542) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 7315497005) (lf 16845930564) (lf 7315497005) (lf 7315497005))) (node (node (lf 81605370723245044590002182) (lf 1026906483658555403) (lf 12349292570) (lf 81605370723245044590002182)) (node (lf 12416606373) (lf 918820091930968092) (lf 12416606373) (lf 12416606373)) (node (lf 14430134467) (lf 900825485704495168) (lf 14430134467) (lf 14430134467)) (node (lf 16712130775) (lf 1130517868833275972) (lf 16712130775) (lf 16712130775))) (node (node (lf 963870385950048390) (lf 963870384875814966) (lf 114362497499206) (lf 963870385950048390)) (node (lf 105565935550622) (lf 963880277192015912) (lf 105565935550622) (lf 105565935550622)) (node (lf 12765570287955625001034) (lf 1117004865827717196) (lf 12765570287955625001034) (lf 12765570287955625001034)) (node (lf 3293453) (lf 118756383326216) (lf 3293453) (lf 3293453))) (node (node (lf 15235063971) (lf 109960223211592) (lf 8191327243009885143088) (lf 15235063971)) (node (lf 7896134315035445444742) (lf 9150485875051465343020) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 15504007363) (lf 1130500272620437512) (lf 15504007363) (lf 15504007363)) (node (lf 3473723) (lf 7674512144379207122956) (lf 3473723) (lf 3473723)))) (node (node (node (lf 1122439) (lf 3375481) (lf 855785094202769428) (lf 1122439)) (node (lf 1062946280693858444) (lf 774704901707366428) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 1695823) (lf 918839882200645690) (lf 1695823) (lf 1695823)) (node (lf 2105583) (lf 1130525563267301412) (lf 2105583) (lf 2105583))) (node (node (lf 1187857) (lf 105562176487464) (lf 828759098794573850) (lf 1187857)) (node (lf 101717107957911) (lf 8412724189696705167388) (lf 101717107957911) (lf 101717107957911)) (node (lf 52232775721031) (lf 1026926274868363328) (lf 52232775721031) (lf 52232775721031)) (node (lf 16711884985) (lf 1130525566756962392) (lf 16711884985) (lf 16711884985))) (node (node (lf 85231410240267290920763402) (lf 1116992772475125814) (lf 6494019616045590200356) (lf 85231410240267290920763402)) (node (lf 4765294659) (lf 1035945568885194792) (lf 4765294659) (lf 4765294659)) (node (lf 1810589) (lf 8486511197877514797142) (lf 1810589) (lf 1810589)) (node (lf 3244315) (lf 7305658325498614562824) (lf 3244315) (lf 3244315))) (node (node (lf 11611185285) (lf 1026932874555457612) (lf 972886383511928902) (lf 11611185285)) (node (lf 12101460473106039095364) (lf 1116987273641672748) (lf 12101460473106039095364) (lf 12101460473106039095364)) (node (lf 1062975421309026468) (lf 1130496974353940492) (lf 1062975421309026468) (lf 1062975421309026468)) (node (lf 3342661) (lf 93467883945996) (lf 3342661) (lf 3342661))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3359063) (lf 7969786150348663422988) (lf 77978150488493595035746308)) (node (lf 22542605918217) (lf 123151745499147) (lf 7969930297422576746566) (lf 22542605918217)) (node (lf 7969930299079227113608) (lf 7379562420672666271798) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 135805189808295) (lf 138001058545686) (lf 135805189808295) (lf 135805189808295))) (node (node (lf 352267) (lf 3473791) (lf 108861718052886) (lf 352267)) (node (lf 16040452263) (lf 9150404801462079504412) (lf 16040452263) (lf 16040452263)) (node (lf 16040845519) (lf 112157300195386) (lf 16040845519) (lf 16040845519)) (node (lf 811059) (lf 1130522265135022122) (lf 811059) (lf 811059))) (node (node (lf 10134659219) (lf 819749699509993516) (lf 118758396592166) (lf 10134659219)) (node (lf 33539064422427) (lf 94565113888808) (lf 33539064422427) (lf 33539064422427)) (node (lf 9076798001593970114710) (lf 963880277460566088) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 2105593) (lf 828743704423596040) (lf 2105593) (lf 2105593))) (node (node (lf 120956816408724) (lf 9329000506) (lf 855785095410728998) (lf 120956816408724)) (node (lf 13490495683) (lf 819749697295401004) (lf 13490495683) (lf 13490495683)) (node (lf 53332690018385) (lf 9150612004428334268512) (lf 53332690018385) (lf 53332690018385)) (node (lf 3424553) (lf 909828288926007304) (lf 3424553) (lf 3424553)))) (node (node (node (lf 7158066364012550996100) (lf 3473761) (lf 7231799298206673846292) (lf 7158066364012550996100)) (node (lf 95669055742090) (lf 123152416636939) (lf 95669055742090) (lf 95669055742090)) (node (lf 113263322349706) (lf 9150485880549023481910) (lf 113263322349706) (lf 113263322349706)) (node (lf 61030076604459) (lf 1130514567479771162) (lf 61030076604459) (lf 61030076604459))) (node (node (lf 112711552966797) (lf 864776894657298443) (lf 7305793441184017317910) (lf 112711552966797)) (node (lf 106114751766673) (lf 8412580074508629049372) (lf 106114751766673) (lf 106114751766673)) (node (lf 15101206733) (lf 1117015860944044090) (lf 15101206733) (lf 15101206733)) (node (lf 2023543) (lf 138002669437008) (lf 2023543) (lf 2023543))) (node (node (lf 1220741) (lf 1035922481624170540) (lf 14497022040) (lf 1220741)) (node (lf 35738356244535) (lf 125351036928040) (lf 35738356244535) (lf 35738356244535)) (node (lf 136904298930391) (lf 1026930673317609544) (lf 136904298930391) (lf 136904298930391)) (node (lf 3449251) (lf 7969687068957837836296) (lf 3449251) (lf 3449251))) (node (node (lf 14966841503) (lf 1026926277485690944) (lf 855785095679164458) (lf 14966841503)) (node (lf 56629748359235) (lf 8265006130714777223212) (lf 56629748359235) (lf 56629748359235)) (node (lf 1153045214564942032) (lf 138001997799494) (lf 1153045214564942032) (lf 1153045214564942032)) (node (lf 3211569) (lf 7969885227341442498568) (lf 3211569) (lf 3211569)))) (node (node (node (lf 10000375941) (lf 3457387) (lf 7453223277486374420500) (lf 10000375941)) (node (lf 90673421238059478307602444) (lf 85765799608348) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 112713566560397) (lf 100062672404534) (lf 112713566560397) (lf 112713566560397)) (node (lf 15906676941) (lf 16846094424) (lf 15906676941) (lf 15906676941))) (node (node (lf 1433745) (lf 85771235967004) (lf 111061009776666) (lf 1433745)) (node (lf 12349489316) (lf 918820093004709916) (lf 12349489316) (lf 12349489316)) (node (lf 14832787605) (lf 8265060184905422045248) (lf 14832787605) (lf 14832787605)) (node (lf 16577650871) (lf 1130514570432561222) (lf 16577650871) (lf 16577650871))) (node (node (lf 5972877333) (lf 100064886997046) (lf 118760812511306) (lf 5972877333)) (node (lf 1581121) (lf 1035937872303685672) (lf 1581121) (lf 1581121)) (node (lf 12765570287405265141786) (lf 9150593979034708475980) (lf 12765570287405265141786) (lf 12765570287405265141786)) (node (lf 3260687) (lf 6272631650169745866760) (lf 3260687) (lf 3260687))) (node (node (lf 12013887651) (lf 1026930675263766600) (lf 909831590682116158) (lf 12013887651)) (node (lf 8486466157489704943750) (lf 8486421102795223040044) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 13134604257418382426180) (lf 1130512367248523272) (lf 13134604257418382426180) (lf 13134604257418382426180)) (node (lf 3277119) (lf 6493929530858903093260) (lf 3277119) (lf 3277119)))) (node (node (node (lf 1122313) (lf 3473785) (lf 7453367392674450538516) (lf 1122313)) (node (lf 4228259887) (lf 7895981168451274506268) (lf 4228259887) (lf 4228259887)) (node (lf 7449747535) (lf 1026926274868150330) (lf 7449747535) (lf 7449747535)) (node (lf 1941713) (lf 138001058676774) (lf 1941713) (lf 1941713))) (node (node (lf 3288473609) (lf 112159514787880) (lf 7453340374375221149722) (lf 3288473609)) (node (lf 101717107859607) (lf 8486529180390187106332) (lf 101717107859607) (lf 101717107859607)) (node (lf 103367511432038939215151126) (lf 8412724209487914467392) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 761917) (lf 5682227753418909384712) (lf 761917) (lf 761917))) (node (node (lf 711654513434574986) (lf 112155286781963) (lf 7453277329477995986980) (lf 711654513434574986)) (node (lf 6644392003) (lf 126450683035688) (lf 6644392003) (lf 6644392003)) (node (lf 6510338139) (lf 9150611998930776129622) (lf 6510338139) (lf 6510338139)) (node (lf 3375389) (lf 8191102041038283653128) (lf 3375389) (lf 3375389))) (node (node (lf 1026915284114751620) (lf 112159515033676) (lf 972891881070067792) (lf 1026915284114751620)) (node (lf 119310502125765) (lf 9150593961442522431532) (lf 119310502125765) (lf 119310502125765)) (node (lf 61029808136231) (lf 1130511268005314572) (lf 61029808136231) (lf 61029808136231)) (node (lf 3293511) (lf 107761535320076) (lf 3293511) (lf 3293511))))) (node (node (node (node (lf 1335429) (lf 3539287) (lf 972878683977744396) (lf 1335429)) (node (lf 1333088032240467976) (lf 126452897726554) (lf 8191327257303536304202) (lf 1333088032240467976)) (node (lf 58829979623499) (lf 8265006136212335362102) (lf 58829979623499) (lf 58829979623499)) (node (lf 2040039) (lf 1130517865746268182) (lf 2040039) (lf 2040039))) (node (node (lf 1400971) (lf 126452897726475) (lf 122055857782806) (lf 1400971)) (node (lf 35737416622121) (lf 963856087936090140) (lf 35737416622121) (lf 35737416622121)) (node (lf 53331750395977) (lf 1026938369496236090) (lf 53331750395977) (lf 53331750395977)) (node (lf 2023651) (lf 1130507971886301232) (lf 2023651) (lf 2023651))) (node (node (lf 14161207443) (lf 900814492534374444) (lf 118758665027626) (lf 14161207443)) (node (lf 11584834534455804051498) (lf 900819985864507432) (lf 11584834534455804051498) (lf 11584834534455804051498)) (node (lf 6510288983) (lf 963880278534307912) (lf 6510288983) (lf 6510288983)) (node (lf 2105537) (lf 7674512142180183867400) (lf 2105537) (lf 2105537))) (node (node (lf 1302559) (lf 900825487650652224) (lf 972878685722574886) (lf 1302559)) (node (lf 13758963909) (lf 918828887084318764) (lf 13758963909) (lf 13758963909)) (node (lf 1585320401457315920) (lf 9150621013826612281444) (lf 1585320401457315920) (lf 1585320401457315920)) (node (lf 3162411) (lf 7231979435594699227144) (lf 3162411) (lf 3162411)))) (node (node (node (lf 2483101701) (lf 3391845) (lf 7231817312605183361044) (lf 2483101701)) (node (lf 26941055131685) (lf 1035953265466703883) (lf 26941055131685) (lf 26941055131685)) (node (lf 59928820162635) (lf 8486421108292781178934) (lf 59928820162635) (lf 59928820162635)) (node (lf 13355929156955920744490) (lf 1130534358689366042) (lf 13355929156955920744490) (lf 13355929156955920744490))) (node (node (lf 7527046286980976582794) (lf 918820095219302428) (lf 7674755344256643710998) (lf 7527046286980976582794)) (node (lf 864788446912544912) (lf 7527172387765978988572) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 14027399313) (lf 1117019159478976570) (lf 14027399313) (lf 14027399313)) (node (lf 8121147447) (lf 1130512370872401982) (lf 8121147447) (lf 8121147447))) (node (node (lf 3691241495) (lf 100059450884103) (lf 118760007204926) (lf 3691241495)) (node (lf 34638576148527) (lf 900825483422728232) (lf 34638576148527) (lf 34638576148527)) (node (lf 16711885001) (lf 1117002666804592712) (lf 16711885001) (lf 16711885001)) (node (lf 3178761) (lf 93467615510536) (lf 3178761) (lf 3178761))) (node (node (lf 2885984291) (lf 105560230330379) (lf 855785096081817648) (lf 2885984291)) (node (lf 98531217785703672605851654) (lf 9150449846254446313516) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 6913040483) (lf 1130480481410842632) (lf 6913040483) (lf 6913040483)) (node (lf 3359031) (lf 8191264170624869285896) (lf 3359031) (lf 3359031)))) (node (node (node (lf 13221666949) (lf 3285391) (lf 7674593213570546450452) (lf 13221666949)) (node (lf 97318390243469) (lf 963856087935942684) (lf 97318390243469) (lf 97318390243469)) (node (lf 130306155323533) (lf 1008906379203444790) (lf 130306155323533) (lf 130306155323533)) (node (lf 7449960551) (lf 1130494776941264932) (lf 7449960551) (lf 7449960551))) (node (node (lf 1695883) (lf 94560953106443) (lf 828752501724708890) (lf 1695883)) (node (lf 12349374612) (lf 8486466129995403804700) (lf 12349374612) (lf 12349374612)) (node (lf 14564237461) (lf 9150503900445091135552) (lf 14564237461) (lf 14564237461)) (node (lf 206716307161204) (lf 1130534361642156102) (lf 206716307161204) (lf 206716307161204))) (node (node (lf 1261056275651919880) (lf 1026920777309929483) (lf 122059750096976) (lf 1261056275651919880)) (node (lf 106115691389105) (lf 1008918473160097832) (lf 106115691389105) (lf 106115691389105)) (node (lf 6241869853) (lf 9150621000632472748108) (lf 6241869853) (lf 6241869853)) (node (lf 3277077) (lf 7305649318299359805448) (lf 3277077) (lf 3277077))) (node (node (lf 55528088969251) (lf 109960491778120) (lf 1071961177267748926) (lf 55528088969251)) (node (lf 40136939708425) (lf 8265105209906579554348) (lf 40136939708425) (lf 40136939708425)) (node (lf 107598678076771388835266596) (lf 1130525561388253192) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (node (lf 3440961) (lf 6272586616372495335436) (lf 3440961) (lf 3440961)))) (node (node (node (lf 2751602697) (lf 3219847) (lf 7969885233938512265236) (lf 2751602697)) (node (lf 7449468971) (lf 8486276978811053899804) (lf 7449468971) (lf 7449468971)) (node (lf 6375989319) (lf 918844280247222330) (lf 6375989319) (lf 6375989319)) (node (lf 2105521) (lf 1130514568285077542) (lf 2105521) (lf 2105521))) (node (node (lf 11879456909) (lf 9328869416) (lf 12349374500) (lf 11879456909)) (node (lf 7010591510958326464662) (lf 9150620974244193681436) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 122610110881943) (lf 1026926275271098432) (lf 122610110881943) (lf 122610110881943)) (node (lf 2056413) (lf 6272523563778688778248) (lf 2056413) (lf 2056413))) (node (node (lf 1286173) (lf 6040272907) (lf 936849888569327652) (lf 1286173)) (node (lf 15235326147) (lf 123152416636968) (lf 15235326147) (lf 15235326147)) (node (lf 6376087583) (lf 1026943867054456922) (lf 6376087583) (lf 6376087583)) (node (lf 3522845) (lf 7969759126551875895304) (lf 3522845) (lf 3522845))) (node (node (lf 56628540153895) (lf 1008923973335646294) (lf 7305793463174249873470) (lf 56628540153895)) (node (lf 114912455614601) (lf 9150620983040286703660) (lf 114912455614601) (lf 114912455614601)) (node (lf 13208400238163494748198) (lf 1130525561656688652) (lf 13208400238163494748198) (lf 13208400238163494748198)) (node (lf 3490121) (lf 7453223273088327909388) (lf 3490121) (lf 3490121))))) (node (node (node (node (lf 1335431) (lf 3473755) (lf 7969876222341210996748) (lf 1335431)) (node (lf 58827831877675) (lf 136348502523994) (lf 58827831877675) (lf 58827831877675)) (node (lf 99740291179273090748661770) (lf 9150449851752004452406) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 1876169) (lf 1130494776270176282) (lf 1876169) (lf 1876169))) (node (node (lf 42334217805837) (lf 774704900767711243) (lf 6494001593950499291158) (lf 42334217805837)) (node (lf 35737416572945) (lf 1035913683047759900) (lf 35737416572945) (lf 35737416572945)) (node (lf 12396644407632502292496) (lf 123151745499194) (lf 12396644407632502292496) (lf 12396644407632502292496)) (node (lf 2056403) (lf 1130517867491098672) (lf 2056403) (lf 2056403))) (node (node (lf 1220629) (lf 963864887586111532) (lf 111062486171696) (lf 1220629)) (node (lf 11584834533905444192282) (lf 1026920777309929512) (lf 11584834533905444192282) (lf 11584834533905444192282)) (node (lf 66526963769417) (lf 1035937872303833160) (lf 66526963769417) (lf 66526963769417)) (node (lf 3195139) (lf 828744803935240200) (lf 3195139) (lf 3195139))) (node (node (lf 4228112407) (lf 963875879145439243) (lf 7969876236634862157862) (lf 4228112407)) (node (lf 13490495621) (lf 1026915279751823404) (lf 13490495621) (lf 13490495621)) (node (lf 123710025179345) (lf 137998105485324) (lf 123710025179345) (lf 123710025179345)) (node (lf 3309867) (lf 8191210127429340741640) (lf 3309867) (lf 3309867)))) (node (node (node (lf 4630618117) (lf 3539301) (lf 12349243412) (lf 4630618117)) (node (lf 33538124898341) (lf 126450951569419) (lf 33538124898341) (lf 33538124898341)) (node (lf 59928551710733) (lf 8265105215404137693238) (lf 59928551710733) (lf 59928551710733)) (node (lf 7315742797) (lf 16845766704) (lf 7315742797) (lf 7315742797))) (node (node (lf 253963) (lf 85767946993675) (lf 90170288537626) (lf 253963)) (node (lf 1466531) (lf 8412616103305648078876) (lf 1466531) (lf 1466531)) (node (lf 6107619411) (lf 900825484630753344) (lf 6107619411) (lf 6107619411)) (node (lf 7986798679) (lf 1130522266477199422) (lf 7986798679) (lf 7986798679))) (node (node (lf 118209782145171) (lf 864791188308672523) (lf 114362363281476) (lf 118209782145171)) (node (lf 106115691372719) (lf 1026926274868150312) (lf 106115691372719) (lf 106115691372719)) (node (lf 51133398212635) (lf 1008918473160212556) (lf 51133398212635) (lf 51133398212635)) (node (lf 3178765) (lf 107761266884616) (lf 3178765) (lf 3178765))) (node (node (lf 6644129827) (lf 1116998270033264704) (lf 7969876242132420296752) (lf 6644129827)) (node (lf 118210990497987) (lf 8265042159511796252716) (lf 118210990497987) (lf 118210990497987)) (node (lf 7181492323) (lf 16845438984) (lf 7181492323) (lf 7181492323)) (node (lf 3522871) (lf 8781623031379431981064) (lf 3522871) (lf 3522871)))) (node (node (node (lf 73735) (lf 3359091) (lf 7305703368091958116372) (lf 73735)) (node (lf 792728653582860428) (lf 1035913683047612444) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 8707800064226900869260) (lf 1035927976967716918) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 13503516619794991923246) (lf 1130507971080994852) (lf 13503516619794991923246) (lf 13503516619794991923246))) (node (node (lf 1433759) (lf 100064886702120) (lf 6494019610548032061466) (lf 1433759)) (node (lf 65425170161703) (lf 1026906483659063324) (lf 65425170161703) (lf 65425170161703)) (node (lf 118761350267028) (lf 8486466149786613104704) (lf 118761350267028) (lf 118761350267028)) (node (lf 16712130777) (lf 1130534361910591562) (lf 16712130777) (lf 16712130777))) (node (node (lf 50029859676187) (lf 100064618692662) (lf 6272640672762163413028) (lf 50029859676187)) (node (lf 140750441922744) (lf 1117004865827602472) (lf 140750441922744) (lf 140750441922744)) (node (lf 1843421) (lf 1035945568885227606) (lf 1843421) (lf 1843421)) (node (lf 3293463) (lf 6272640657369000624136) (lf 3293463) (lf 3293463))) (node (node (lf 88255274378863047984037892) (lf 112159514902604) (lf 972885284000301124) (lf 88255274378863047984037892)) (node (lf 48933703852101) (lf 1008900880974168108) (lf 48933703852101) (lf 48933703852101)) (node (lf 125909316706469) (lf 9396199436) (lf 125909316706469) (lf 125909316706469)) (node (lf 3547567) (lf 7453178237092054122508) (lf 3547567) (lf 3547567)))) (node (node (node (lf 79174032212100) (lf 3441021) (lf 8781587009179482718228) (lf 79174032212100)) (node (lf 11879702699) (lf 7084369465202851627036) (lf 11879702699) (lf 11879702699)) (node (lf 14027448519) (lf 1026930672914726970) (lf 14027448519) (lf 14027448519)) (node (lf 974965) (lf 1130534359494672422) (lf 974965) (lf 974965))) (node (node (lf 14027202705) (lf 126452897726504) (lf 114360215797796) (lf 14027202705)) (node (lf 9076653869361651826838) (lf 864785690750451752) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 122609976631447) (lf 1116998268758081600) (lf 122609976631447) (lf 122609976631447)) (node (lf 140754267504860) (lf 7305541231908302716936) (lf 140754267504860) (lf 140754267504860))) (node (node (lf 10478164998020038606868) (lf 125351036928011) (lf 7969885242734605287460) (lf 10478164998020038606868)) (node (lf 14161633475) (lf 1117019159478976552) (lf 14161633475) (lf 14161633475)) (node (lf 123160269340878) (lf 1035953265466703962) (lf 123160269340878) (lf 123160269340878)) (node (lf 3260709) (lf 7305703361494888349704) (lf 3260709) (lf 3260709))) (node (node (lf 88859811120685952419553286) (lf 1035945568885194763) (lf 7969885257028256448574) (lf 88859811120685952419553286)) (node (lf 114912455598217) (lf 918834384642457654) (lf 114912455598217) (lf 114912455598217)) (node (lf 16577847527) (lf 1130517865612050452) (lf 16577847527) (lf 16577847527)) (node (lf 3293515) (lf 7453232280287582666764) (lf 3293515) (lf 3293515)))))) (node (node (node (node (node (lf 286739) (lf 3178833) (lf 7969759128750899150860) (lf 286739)) (node (lf 1035927981061849222) (lf 1117010364392734806) (lf 8191246189211708604484) (lf 1035927981061849222)) (node (lf 119311039013001) (lf 1035927976698921014) (lf 119311039013001) (lf 119311039013001)) (node (lf 15503777959) (lf 1130494776001740822) (lf 15503777959) (lf 15503777959))) (node (node (lf 1138699) (lf 3383707) (lf 12349259798) (lf 1138699)) (node (lf 12819226795) (lf 8264961085922410414108) (lf 12819226795) (lf 12819226795)) (node (lf 16040714443) (lf 1008918473160097850) (lf 16040714443) (lf 16040714443)) (node (lf 974931) (lf 1130512369530224682) (lf 974931) (lf 974931))) (node (node (lf 1812127763) (lf 136347495235595) (lf 12349390886) (lf 1812127763)) (node (lf 16711688377) (lf 1008900880973791272) (lf 16711688377) (lf 16711688377)) (node (lf 9076798002144061571222) (lf 8486421118188385828936) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 210014640652382) (lf 81372987424776) (lf 210014640652382) (lf 210014640652382))) (node (node (lf 121506572230797) (lf 7114014727) (lf 828759099599880230) (lf 121506572230797)) (node (lf 11953832472922519257092) (lf 7527091331768779194412) (lf 11953832472922519257092) (lf 11953832472922519257092)) (node (lf 122609909481630) (lf 136347495776346) (lf 122609909481630) (lf 122609909481630)) (node (lf 3260711) (lf 855785093397463048) (lf 3260711) (lf 3260711)))) (node (node (node (lf 1335443) (lf 3318163) (lf 82473304375316) (lf 1335443)) (node (lf 90068884532267569981440010) (lf 1035951068658057312) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 927853687049044106) (lf 8412616117599299239990) (lf 927853687049044106) (lf 927853687049044106)) (node (lf 61030211084331) (lf 1130507970409906202) (lf 61030211084331) (lf 61030211084331))) (node (node (lf 112711552868493) (lf 85765799510027) (lf 7453277321781414592534) (lf 112711552868493)) (node (lf 11215908654132547092496) (lf 7896071240443822080028) (lf 11215908654132547092496) (lf 11215908654132547092496)) (node (lf 15101206735) (lf 1026943867054456890) (lf 15101206735) (lf 15101206735)) (node (lf 1126035161941164210) (lf 138001461477438) (lf 1126035161941164210) (lf 1126035161941164210))) (node (node (lf 10537312389) (lf 1008900883859898412) (lf 13289062470) (lf 10537312389)) (node (lf 4362575901) (lf 117653516009512) (lf 4362575901) (lf 4362575901)) (node (lf 14564384969) (lf 1008916274808094792) (lf 14564384969) (lf 14564384969)) (node (lf 3293443) (lf 7969669054559328321544) (lf 3293443) (lf 3293443))) (node (node (lf 14966579355) (lf 1026926274868150279) (lf 828759099868315690) (lf 14966579355)) (node (lf 8412634141899923931268) (lf 7527136367765052981292) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 9445746397716005191888) (lf 138000521404464) (lf 9445746397716005191888) (lf 9445746397716005191888)) (node (lf 3457325) (lf 7969876220142187741192) (lf 3457325) (lf 3457325)))) (node (node (node (lf 10000343173) (lf 3359083) (lf 114359142055956) (lf 10000343173)) (node (lf 90673421238059478307651620) (lf 136348770959466) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 114912724082885) (lf 1008906378532306998) (lf 114912724082885) (lf 114912724082885)) (node (lf 1941733) (lf 16845946950) (lf 1941733) (lf 1941733))) (node (node (lf 1187979) (lf 1026906486276390940) (lf 104463939911706) (lf 1187979)) (node (lf 12416606357) (lf 8265060165114212745244) (lf 12416606357) (lf 12416606357)) (node (lf 14430134419) (lf 9150485886046581620800) (lf 14430134419) (lf 14430134419)) (node (lf 16712130743) (lf 1130522266879852612) (lf 16712130743) (lf 16712130743))) (node (node (lf 963870386419851398) (lf 963870385144250422) (lf 118760544075846) (lf 963870386419851398)) (node (lf 105565935485086) (lf 109957203165224) (lf 105565935485086) (lf 105565935485086)) (node (lf 12765570287955625000986) (lf 8412724216084984234060) (lf 12765570287955625000986) (lf 12765570287955625000986)) (node (lf 3162383) (lf 122054918258696) (lf 3162383) (lf 3162383))) (node (node (lf 11476983971) (lf 109960491647048) (lf 8781623053369664536624) (lf 11476983971)) (node (lf 8486430125394151096454) (lf 918828888023990316) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 15504007331) (lf 138001058430984) (lf 15504007331) (lf 15504007331)) (node (lf 3506491) (lf 5682272791614206427148) (lf 3506491) (lf 3506491)))) (node (node (node (lf 1237127) (lf 3408249) (lf 882806691967041556) (lf 1237127)) (node (lf 1433647) (lf 7084324429206577840156) (lf 1433647) (lf 1433647)) (node (lf 5436465227) (lf 963875879145439290) (lf 5436465227) (lf 5436465227)) (node (lf 1958097) (lf 1130534359360454692) (lf 1958097) (lf 1958097))) (node (node (lf 1140957193) (lf 105557411561483) (lf 7453277323980437848090) (lf 1140957193)) (node (lf 105015777091751) (lf 8486511165991677591580) (lf 105015777091751) (lf 105015777091751)) (node (lf 52232775720983) (lf 1035933474257322048) (lf 52232775720983) (lf 52232775720983)) (node (lf 1153058410315055288) (lf 1130534362850115672) (lf 1153058410315055288) (lf 1153058410315055288))) (node (node (lf 85232590831888008332066826) (lf 105562176487482) (lf 7969759141945038684196) (lf 85232590831888008332066826)) (node (lf 5033730115) (lf 1117010363385823272) (lf 5033730115) (lf 5033730115)) (node (lf 14832738461) (lf 1008923971389489238) (lf 14832738461) (lf 14832738461)) (node (lf 3277083) (lf 7453232278088559411208) (lf 3277083) (lf 3277083))) (node (node (lf 15369347237) (lf 1035940073541779532) (lf 1071965575314260038) (lf 15369347237)) (node (lf 12101460469257547055112) (lf 8412724198492798189612) (lf 12101460469257547055112) (lf 12101460469257547055112)) (node (lf 1892455) (lf 1130500272888872972) (lf 1892455) (lf 1892455)) (node (lf 3162439) (lf 96766418878476) (lf 3162439) (lf 3162439))))) (node (node (node (node (lf 1106053) (lf 3408215) (lf 882806691430170636) (lf 1106053)) (node (lf 26940786663433) (lf 123154631229530) (lf 8191291226307494019142) (lf 26940786663433)) (node (lf 1663051) (lf 7527136373262611120182) (lf 1663051) (lf 1663051)) (node (lf 9076870067985174806694) (lf 1130507970141470742) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 614411) (lf 3506559) (lf 111060741341206) (lf 614411)) (node (lf 16040583343) (lf 864776894657544220) (lf 16040583343) (lf 16040583343)) (node (lf 8781650092566125297862) (lf 1117004865827602490) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 679987) (lf 1130525563669954602) (lf 679987) (lf 679987))) (node (node (lf 10403094675) (lf 94561892663307) (lf 122056931524646) (lf 10403094675)) (node (lf 34638576115739) (lf 1116987273641295912) (lf 34638576115739) (lf 34638576115739)) (node (lf 1777753) (lf 8265105225299742343240) (lf 1777753) (lf 1777753)) (node (lf 17249018081) (lf 7010429355525432049672) (lf 17249018081) (lf 17249018081))) (node (node (lf 120956816408716) (lf 136348502523962) (lf 882806693175001126) (lf 120956816408716)) (node (lf 13758931139) (lf 9150404810258172526636) (lf 13758931139) (lf 13758931139)) (node (lf 12986944728738600517712) (lf 1035951066711900256) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 3457321) (lf 936849886690279432) (lf 3457321) (lf 3457321)))) (node (node (node (lf 1089541) (lf 3490145) (lf 7674521155976508391444) (lf 1089541)) (node (lf 94569476931722) (lf 1117015861950873696) (lf 94569476931722) (lf 94569476931722)) (node (lf 1679437) (lf 918834385582129206) (lf 1679437) (lf 1679437)) (node (lf 58830516477995) (lf 1130517866014703642) (lf 58830516477995) (lf 58830516477995))) (node (node (lf 6346382602072256233604) (lf 864776899690758172) (lf 7674728322658879438870) (lf 6346382602072256233604)) (node (lf 12953460909) (lf 8486367050803601473564) (lf 12953460909) (lf 12953460909)) (node (lf 123709085556881) (lf 125351439925306) (lf 123709085556881) (lf 123709085556881)) (node (lf 991351) (lf 138003206307928) (lf 991351) (lf 991351))) (node (node (lf 1237015) (lf 94567328989228) (lf 14899675230) (lf 1237015)) (node (lf 4362592315) (lf 126450682773544) (lf 4362592315) (lf 4362592315)) (node (lf 136903762043081) (lf 9150611991234194735176) (lf 136903762043081) (lf 136903762043081)) (node (lf 3514795) (lf 8191047997842755108872) (lf 3514795) (lf 3514795))) (node (node (lf 999903581552459926) (lf 1035933476472012864) (lf 999900283755282474) (lf 999903581552459926)) (node (lf 56630151028807) (lf 8412580083304722071596) (lf 56630151028807) (lf 56630151028807)) (node (lf 1153045214564909264) (lf 138002266234954) (lf 1153045214564909264) (lf 1153045214564909264)) (node (lf 3244337) (lf 8191246156226359771144) (lf 3244337) (lf 3244337)))) (node (node (node (lf 11074117765) (lf 3506539) (lf 7674584206371291693076) (lf 11074117765)) (node (lf 97318390292645) (lf 864776894657396764) (lf 97318390292645) (lf 97318390292645)) (node (lf 121510062301381) (lf 1116992771199811638) (lf 121510062301381) (lf 121510062301381)) (node (lf 15906676909) (lf 16846143582) (lf 15906676909) (lf 15906676909))) (node (node (lf 1695889) (lf 1116978477548142603) (lf 118757591285786) (lf 1695889)) (node (lf 12349489300) (lf 9150503880653881835548) (lf 12349489300) (lf 12349489300)) (node (lf 14161584277) (lf 8412634137495366893632) (lf 14161584277) (lf 14161584277)) (node (lf 1117028512710705334) (lf 1130517868967493702) (lf 1117028512710705334) (lf 1117028512710705334))) (node (node (lf 5972877321) (lf 1008906381149601846) (lf 122059347443786) (lf 5972877321)) (node (lf 1441187619047702576) (lf 109958276907048) (lf 1441187619047702576) (lf 1441187619047702576)) (node (lf 1810525) (lf 8486529206778466173004) (lf 1810525) (lf 1810525)) (node (lf 3293455) (lf 6493992579054663139336) (lf 3293455) (lf 3293455))) (node (node (lf 15235113123) (lf 1035937874518523976) (lf 936853188446388286) (lf 15235113123)) (node (lf 1646665) (lf 918828889097732140) (lf 1646665) (lf 1646665)) (node (lf 13134604257418382426148) (lf 1130514566271811592) (lf 13134604257418382426148) (lf 13134604257418382426148)) (node (lf 3350935) (lf 84671790792716) (lf 3350935) (lf 3350935)))) (node (node (node (lf 1140924421) (lf 3506553) (lf 7674728321559367811092) (lf 1140924421)) (node (lf 7449485359) (lf 774704903854850076) (lf 7449485359) (lf 7449485359)) (node (lf 5302214727) (lf 1035933474257109050) (lf 5302214727) (lf 5302214727)) (node (lf 1941681) (lf 1130507971215212582) (lf 1941681) (lf 1941681))) (node (node (lf 5435957257) (lf 117656804573224) (lf 91270471270436) (lf 5435957257)) (node (lf 135802102669479) (lf 1026906484061798428) (lf 135802102669479) (lf 135802102669479)) (node (lf 119311441748167) (lf 8486511185782886891584) (lf 119311441748167) (lf 119311441748167)) (node (lf 1711431637323710524) (lf 76974940848136) (lf 1711431637323710524) (lf 1711431637323710524))) (node (node (lf 86871888846986) (lf 112159514787898) (lf 7969786163542802956324) (lf 86871888846986)) (node (lf 13356277955) (lf 7114276904) (lf 13356277955) (lf 13356277955)) (node (lf 6510338135) (lf 1035945569153761366) (lf 6510338135) (lf 6510338135)) (node (lf 3391773) (lf 8781397851398063046664) (lf 3391773) (lf 3391773))) (node (node (lf 1368103) (lf 1117004867103031372) (lf 999913478834339920) (lf 1368103)) (node (lf 13490512069) (lf 8486529189186280128556) (lf 13490512069) (lf 13490512069)) (node (lf 65427854647335) (lf 1130512367516958732) (lf 65427854647335) (lf 65427854647335)) (node (lf 3342663) (lf 108861046964236) (lf 3342663) (lf 3342663))))) (node (node (node (node (lf 1597573) (lf 3359067) (lf 999900281742016524) (lf 1597573)) (node (lf 1333091880732508168) (lf 126450683035659) (lf 1333091880732508168) (lf 1333091880732508168)) (node (lf 58829979639883) (lf 8412580088802280210486) (lf 58829979639883) (lf 58829979639883)) (node (lf 1892553) (lf 1130525562327777302) (lf 1892553) (lf 1892553))) (node (node (lf 1663115) (lf 85770966990876) (lf 6272631657866327261206) (lf 1663115)) (node (lf 35737416605737) (lf 85767947239452) (lf 35737416605737) (lf 35737416605737)) (node (lf 53331750363153) (lf 1035945568885194810) (lf 53331750363153) (lf 53331750363153)) (node (lf 2023635) (lf 1130511270421233712) (lf 2023635) (lf 2023635))) (node (node (lf 12013756563) (lf 900814492802809900) (lf 122057199960106) (lf 12013756563)) (node (lf 11584834534455804051482) (lf 918834384642424872) (lf 11584834534455804051482) (lf 11584834534455804051482)) (node (lf 66526426882121) (lf 9150548940839411433544) (lf 66526426882121) (lf 66526426882121)) (node (lf 17248821441) (lf 7969660047360073564168) (lf 17248821441) (lf 17248821441))) (node (node (lf 2080595991) (lf 900825487919087680) (lf 1071957877524906022) (lf 2080595991)) (node (lf 125907840344261) (lf 963864884029112364) (lf 125907840344261) (lf 125907840344261)) (node (lf 1585320401323098192) (lf 1117018059967381604) (lf 1585320401323098192) (lf 1585320401323098192)) (node (lf 3195179) (lf 7305766411889671651336) (lf 3195179) (lf 3195179)))) (node (node (node (lf 4630585349) (lf 3424613) (lf 91269397528596) (lf 4630585349)) (node (lf 33538393350187) (lf 125351439925259) (lf 33538393350187) (lf 33538393350187)) (node (lf 44535388921869) (lf 918834386655871030) (lf 44535388921869) (lf 44535388921869)) (node (lf 13355938164155175485482) (lf 16845668388) (lf 13355938164155175485482) (lf 13355938164155175485482))) (node (node (lf 7527046286980775231620) (lf 963856091224653852) (lf 8191264178321450680342) (lf 7527046286980775231620)) (node (lf 1466419) (lf 7896107269240841109532) (lf 1466419) (lf 1466419)) (node (lf 15101206673) (lf 136347495776314) (lf 15101206673) (lf 15101206673)) (node (lf 974951) (lf 909831586185822270) (lf 974951) (lf 974951))) (node (node (lf 5838921751) (lf 100059450884107) (lf 122058542137406) (lf 5838921751)) (node (lf 4228341815) (lf 963875879145439272) (lf 4228341815) (lf 4228341815)) (node (lf 136904298930377) (lf 8265105227498765598796) (lf 136904298930377) (lf 136904298930377)) (node (lf 3211529) (lf 96766150443016) (lf 3211529) (lf 3211529))) (node (node (lf 6644080675) (lf 105562445267008) (lf 909828291610361904) (lf 6644080675)) (node (lf 98531217821732469624815622) (lf 7527172396562072010796) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 7181475939) (lf 1130484879457419272) (lf 7181475939) (lf 7181475939)) (node (lf 3408183) (lf 7969930263337716285448) (lf 3408183) (lf 3408183)))) (node (node (node (lf 13221798021) (lf 3309935) (lf 7969741118750436147220) (lf 13221798021)) (node (lf 130304007577765) (lf 85767947091996) (lf 130304007577765) (lf 130304007577765)) (node (lf 121509793800333) (lf 9150593966940080570422) (lf 121509793800333) (lf 121509793800333)) (node (lf 7449960527) (lf 1130496975964553252) (lf 7449960527) (lf 7449960527))) (node (node (lf 1302663) (lf 94567328481320) (lf 7453223280784909303834) (lf 1302663)) (node (lf 1499191) (lf 963856089278496796) (lf 1499191) (lf 1499191)) (node (lf 14832672917) (lf 963875879414054976) (lf 14832672917) (lf 14832672917)) (node (lf 1693419988264583256) (lf 1130517869235929162) (lf 1693419988264583256) (lf 1693419988264583256))) (node (node (lf 153937533648904) (lf 1026920779927552054) (lf 122060286967896) (lf 153937533648904)) (node (lf 141300197695665) (lf 1026932871938015272) (lf 141300197695665) (lf 141300197695665)) (node (lf 6510321741) (lf 1117004865827848268) (lf 6510321741) (lf 6510321741)) (node (lf 3211543) (lf 7674584199774221926408) (lf 3211543) (lf 3211543))) (node (node (lf 55528357437477) (lf 1117002667811340360) (lf 891820490707484740) (lf 55528357437477)) (node (lf 48933703852103) (lf 8412679162496524402732) (lf 48933703852103) (lf 48933703852103)) (node (lf 13134604257418382180388) (lf 1130534357481406472) (lf 13134604257418382180388) (lf 13134604257418382180388)) (node (lf 3473729) (lf 6493947545257412608012) (lf 3473729) (lf 3473729)))) (node (node (node (lf 4899086345) (lf 3375485) (lf 8191246162823429537812) (lf 4899086345)) (node (lf 4228243495) (lf 774704904928591900) (lf 4228243495) (lf 4228243495)) (node (lf 7449731143) (lf 963880277192015930) (lf 7449731143) (lf 7449731143)) (node (lf 1712305) (lf 1130517866820010022) (lf 1712305) (lf 1712305))) (node (node (lf 14026940557) (lf 123154362794024) (lf 107763145932836) (lf 14026940557)) (node (lf 9076653869361651925158) (lf 1116978477548781596) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 135804250415303) (lf 9150611986836148224064) (lf 135804250415303) (lf 135804250415303)) (node (lf 2105581) (lf 6493884492663606050824) (lf 2105581) (lf 2105581))) (node (node (lf 15944730714125) (lf 9328869434) (lf 7453340379872779288612) (lf 15944730714125)) (node (lf 13624729795) (lf 1117015860944044072) (lf 13624729795) (lf 13624729795)) (node (lf 105784551419033653416149022) (lf 1035951066443415642) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (node (lf 3178789) (lf 828759097586614280) (lf 3178789) (lf 3178789))) (node (node (lf 56628540137507) (lf 1008923970718318603) (lf 7674728344649111994430) (lf 56628540137507)) (node (lf 14564270279) (lf 1116987273641803820) (lf 14564270279) (lf 14564270279)) (node (lf 16040911075) (lf 1130534357749841932) (lf 16040911075) (lf 16040911075)) (node (lf 3195211) (lf 7969732107153134878732) (lf 3195211) (lf 3195211))))) (node (node (node (node (lf 1597575) (lf 3490139) (lf 7453376395475658784780) (lf 1597575)) (node (lf 58827831894059) (lf 136347495645195) (lf 58827831894059) (lf 58827831894059)) (node (lf 99740291233317385855918090) (lf 7527172402059630149686) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (node (lf 16711983305) (lf 765696606900404250) (lf 16711983305) (lf 16711983305))) (node (node (lf 80999653353768227677749252) (lf 774704907143184412) (lf 828753600967917590) (lf 80999653353768227677749252)) (node (lf 91880723694654925561987088) (lf 85769020981276) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (node (lf 12396644407632502259728) (lf 125351037190202) (lf 12396644407632502259728) (lf 12396644407632502259728)) (node (lf 2056371) (lf 1130522265537675312) (lf 2056371) (lf 2056371))) (node (node (lf 1243008891726479364) (lf 94564040146955) (lf 118759067680816) (lf 1243008891726479364)) (node (lf 4362575931) (lf 100062672109608) (lf 4362575931) (lf 4362575931)) (node (lf 6510288969) (lf 109958277054536) (lf 6510288969) (lf 6510288969)) (node (lf 3219847) (lf 7010438362724686807048) (lf 3219847) (lf 3219847))) (node (node (lf 6375596055) (lf 105559156588555) (lf 7674737338654227218470) (lf 6375596055)) (node (lf 15369609413) (lf 1035922479140782124) (lf 15369609413) (lf 15369609413)) (node (lf 141302345490649) (lf 137998776573974) (lf 141302345490649) (lf 141302345490649)) (node (lf 3326251) (lf 8781505937789120135176) (lf 3326251) (lf 3326251)))) (node (node (node (lf 2483200005) (lf 3359079) (lf 104463537258516) (lf 2483200005)) (node (lf 24741897609229) (lf 1117019160485757030) (lf 24741897609229) (lf 24741897609229)) (node (lf 44535388872717) (lf 8412679167994082541622) (lf 44535388872717) (lf 44535388872717)) (node (lf 7315742765) (lf 1507445) (lf 7315742765) (lf 7315742765))) (node (node (lf 385055) (lf 85771235835932) (lf 91269800181786) (lf 385055)) (node (lf 1466515) (lf 8486403079600620503068) (lf 1466515) (lf 1466515)) (node (lf 1761491) (lf 8265042170506912530496) (lf 1761491) (lf 1761491)) (node (lf 7986798647) (lf 1130525565012131902) (lf 7986798647) (lf 7986798647))) (node (node (lf 118209782210711) (lf 900819990092513334) (lf 118760409858116) (lf 118209782210711)) (node (lf 106115691372703) (lf 105560230330408) (lf 106115691372703) (lf 106115691372703)) (node (lf 52232909905947) (lf 1026932871938129996) (lf 52232909905947) (lf 52232909905947)) (node (lf 3195149) (lf 108860778528776) (lf 3195149) (lf 3195149))) (node (node (lf 11208532131) (lf 918844284206678088) (lf 7674737344151785357360) (lf 11208532131)) (node (lf 127008023060679) (lf 8412616112101741101100) (lf 127008023060679) (lf 127008023060679)) (node (lf 15504023779) (lf 1130493675550572552) (lf 15504023779) (lf 15504023779)) (node (lf 3359035) (lf 8781650052977196253192) (lf 3359035) (lf 3359035)))) (node (node (node (lf 188423) (lf 3391859) (lf 7453277320681902964756) (lf 188423)) (node (lf 1062946280693907620) (lf 85769020833820) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 8707854109071898132620) (lf 9150620988537844842550) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 16040911055) (lf 1130512369127571492) (lf 16040911055) (lf 16040911055))) (node (node (lf 1695903) (lf 9060171816) (lf 828755800259641370) (lf 1695903)) (node (lf 11437512784544503578662) (lf 1035913683048022044) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 120960373522580) (lf 963875880487796800) (lf 120960373522580) (lf 120960373522580)) (node (lf 16712130745) (lf 1130522267685158992) (lf 16712130745) (lf 16712130745))) (node (node (lf 50029725442067) (lf 100064887128118) (lf 828753601907441700) (lf 50029725442067)) (node (lf 140750441922736) (lf 117653784674344) (lf 140750441922736) (lf 140750441922736)) (node (lf 15101305037) (lf 117654858448982) (lf 15101305037) (lf 15101305037)) (node (lf 3326231) (lf 828753600028393480) (lf 3326231) (lf 3326231))) (node (node (lf 11611185315) (lf 1008918475777507404) (lf 999906881764573252) (lf 11611185315)) (node (lf 44535120437257) (lf 1026915279752085548) (lf 44535120437257) (lf 44535120437257)) (node (lf 15906676933) (lf 16845471756) (lf 15906676933) (lf 15906676933)) (node (lf 3178821) (lf 8191048000041778364428) (lf 3178821) (lf 3178821)))) (node (node (node (lf 900799099506311300) (lf 3473789) (lf 84672461881366) (lf 900799099506311300)) (node (lf 11879702695) (lf 7379517370382741323804) (lf 11879702695) (lf 11879702695)) (node (lf 14966989007) (lf 1035937872303685690) (lf 14966989007) (lf 14966989007)) (node (lf 958563) (lf 1130500274902138922) (lf 958563) (lf 958563))) (node (node (lf 1204243) (lf 126450682626059) (lf 118758262374436) (lf 1204243)) (node (lf 9076653868811560468630) (lf 900814488306286632) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 118211661586583) (lf 7896125307828606435400) (lf 118211661586583) (lf 118211661586583)) (node (lf 7986864223) (lf 7453115184498247565320) (lf 7986864223) (lf 7986864223))) (node (node (lf 10478164998020038606860) (lf 125353654517818) (lf 7969930278730879074340) (lf 10478164998020038606860)) (node (lf 15235375299) (lf 136347495776296) (lf 15235375299) (lf 15235375299)) (node (lf 1008928926440472734) (lf 125351439925338) (lf 1008928926440472734) (lf 1008928926440472734)) (node (lf 3309861) (lf 7453277314084833198088) (lf 3309861) (lf 3309861))) (node (node (lf 88859811120685952352403462) (lf 1035945571368353878) (lf 8191291221909447508030) (lf 88859811120685952352403462)) (node (lf 14564270277) (lf 963870381587251254) (lf 14564270277) (lf 14564270277)) (node (lf 16040911047) (lf 1130534358286712852) (lf 16040911047) (lf 16040911047)) (node (lf 3342667) (lf 828755799320117260) (lf 3342667) (lf 3342667)))))))
set_option maxRecDepth 524288 in
private def p40685 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1cd43f69350a6fb1c8c9bdc74b01894de606287470e961c6c39187350fd64d469a8807aa6ef218c3f5537580c2018c7395373836208c29b8c1b903f54dbe2f6836907754c4e0489312a6db1bc434f869305f60d841a1536b80c207e498081b11cfe0a1c11853698a02161a9b3c47308ee4d9674d928f1d314d8e9478ed28ff703fc083931d1c411cae729872b0ff639029b0c04924d14d7e078846d05454d7623282a2a6b71cfc3d6c8750f594d26023807c8ff74cbc982828b00d20b9c1a5820301a2037c0d681a5005606fc2168e3d1c7639249a4823504723782395c28b00d21cac0df87fb1c814d664318758a6af1d643d8c8630e950a8e062874f05461ca43d85355a6a638cc0cf8e00a6a7065c0cd8e16a6a300141da534f8c5a384a9a5c08b011a38829a2c0f101da37429a1ce21032e3822395c72b051601a434f934304054d0627481388ff70b9c101472b8de60a2c048933d04be394c00a802b0e564d0406580df032a06b405980af085a10bc0ba8e3b004e4c7400a86f305164cf412f8069011a4d1471b934b1c463a8474d810708f21504316841f0ff6059a9a6c8550ecd4d2e1088235269201f46e753498c5a2f8c70d93478a82393a9a0c28b00d20d2c173934100fa396c74982111b8d4d16379828b267a097c9a2834b05ce0bcc7065345804e4c7401580df035a06a42168e0b1c0a38047098e17046a18b42a08be28e57394c34f872b26870b9c16653418de2032c972533f843a19545974b0b961a1954585472b80560a2c048933d03de0cac1a580df035a10b4379825f1c7639243168b1f0c5a2c345988b6f06420ae435d82df0f6e1cac3e083170a82399411a8ea0a67b071c11843eb87d60e9a99dc35526730b9c1a1533784d6018406292fd0e960d3439183430f0a0b5c0fc5335853e4a2c0fc533390e61e02998c8750ec54cbe379826104ca0254143932aa65b0994995c1c10461142e217928f089a112c76a8ecb1dc6018c234836507a24c9c77484850b06161c2c484e30a154ca643987e6a64f11a4031819b018a1d1c3a5871b0e46201c3f584990ad60eca992c8750e911fee3b388550ff54b9e37892e6a647024c0b753218d3e1a4c033806905f64bca98fc0cb05694c760d292e0a63704340a053198eb64c5e42a87868ea721d43a95315910e2172982c09526094c4e2258428a4f3025c93c53118e521e22987c04500f94c36444930b90f62122984c2e902814c1e3c480c50e521d3a982c28704594c0e20092eaa5ff024c97f5301837207e297fc11102e54bf614f92fb818a1eac4398746a5f3013405752f788ea11c497aced5251e3b72979c0d701b20d2a978c0cb019a0d2a977c06905164bb60df8202a5d7019404152e980d20a2c0df8204a5cf033407c92e586c20d1a971c6af0e1248c490b43fd80960ff2970c09302e548ce3579232a5bf1a7434983c7079212242834345863e0d421a1c34501ba0d0a96ec28f0cc24b6e06f8346a5b30e543dec56309b11cc639887bca5af14a437341c98392072c35352a38ace4a8a96ac5590b214b4e3e88350a5a305840be473390ca1ccc44292cf8d5e1c2a35ec6bd076213aa966c2bb059d4b2e36383030dcd0c163638711060a1b9a964c6870e151cbe417872f258f1f641a852c5838600b2961c7330fa14b063e88733110a4aea95fc1c1009e07b295ec4bf0a524ada95dc6bb0e154ae625f8565256f04ac26d52b586a21bb42c847b5910e1ed2959c6a924a54ac609b82e0a55f192437e486190c21a4240bc817110e1db23b0c72f0ec14ab640f88310f8d4aae44388168e5b1cb43dc82e0a553221c40652a785660aac07152a58cc61bf2951c0a5031d4a863608515253f04dc276529d850a08aa94dc387001a1f7c4398718a533485c2c7882b90d221ac41551bd8d760cc416f501da03a090c8de5297812a070494ac28704554a4e03280f900f94a46032840b010510961bb8424a51f025c241837708594a36150928b8f0221cc3d552898196033c2c1528780d60f1c36483c4a50b0f1c941c5f90c061a9a940c0d501b600b293fc6ef106e21ac43e41c383860714353527d80d6120c1e2527b812e375493cc485085949de362857ca4eb123407152738abe117a938c6950d42141a937c4670939164e2b68592a4db019403e526b8abe118a934c06508120202933c6510df9499603280f90101498e032926188060202285c3b309321f9c4398806884b025c24184248a0b142c34b85048b4316842cd86fca4bf373c2a08dd4a4b3025c1b892588b0311f403583eb06de0f1a2bec58101be15f292ec47f0b05496e032847d07ea0f1a1fec06501f60ff403f5259888e11ec21252578dde0d3c43c887b0fa549560f581e30059494e35a85210dad494634e924f8ace1bf2926c553082a18f42a286ef102e492e4438876a4931aa436a85cf248f219c41ac87b1069491612392438dde1e9c42d887ea4831a7491fc651247b157c37e523b8ae615342398706a473154c20a854aa46f15442a352358d521abc307865324671b54384923190ca48be4438884a45b1aa4359851b0dad48ae354851d0db148a635486b50dad489e26084c30059489615c832d24470c7c18a52218aa215ac90fc4bd0a89487690e85130a2e32fa90eccbb0a3a336290dcce119e61444663521983ea084a90bc6a90da5) (ReplayFast.packedGroup 6 0x4f3670d935d1c854ea634f93a91d4d4b4e1a18e428f7f1fec3df888725a54b26964923690d321ac43449018e9e03120b7cb310de205bc195832f066e2cfc58f830106b905be48186f51c86386c46a935d034a4c740b78e031bf2004c0c989012756052c6de53cb902620c444753a9859e4d74712538781f24d229b6c34d270e4db29d2c52509b54e8e6389387866e0cbc60d52c3a5861efa9b6c33118114d0637886f325ff12b433d52e58d7215bc3854e5b9d7211cc7604b0b812608bc116802701ba4b8246ac1a325fd234e049810f030a05c23fdc2b9066e0c5a14ac14b1bf1020e98282930d3e1a6c34986f10de6020c14a8e530e5609bc3fd8afb160a2c3446a88d31616195c307928f0cf6396c972925f25cf4d7416752e582c64e7497d525f9c4218b47164e5b8d3e38349b082cc8ff70a4c14a872b010639b4105820f1cb6371c3fd8e0d81964b9a3fdc2930de21bcc9b0867a853b497c6dd4295852a0a3c04186f105264b9214ac28f01064c1414986930de21a7406f8195034a06a40d6866126960d849b6860b0686143416b87fb1d523ac414a8b050ae22c0a14ac475052a0a747068e2509d229b608393568ff72eac5d485711d610a8e134826b1cd102f602f8e8f1d0e1fec0cf934081070a4c05e93af051e4e1c9d48a6d05460b9c0418dc104220b2c72a4083808e020a151c0bd05264ebc9d4828f276e4e6c982934b06860d2c1a680df035a19843008e071cd24e8c73d805f04d20a8c23a8471274929b614793b70dea1a4c34e818d1c7201a417392f10696082410180d1035a182c00a850d015e15d45378a6314da04dc9e3c5711c2d4ede0d482e906954ea614993af051e06949d45387852602f49d7828f270e4edc0d2834b05ce38e29dbcb0515f61bd40c68a4902c2386a9c1c0f327054e1e5828afb26ba386c0b0812b14914d76087931ca5f3032c06892f88aeb37e470d81771bbd02f62ba80bd051e0a4c9db808380ca01f404180cf0c2e1982984c06703524c222bad305270e4c749a580bd273a15d471d928d041e36f299bd35d0cc14a36147826b00c206e499b84650cc2179c9469370a70f02f4147939d0aea09ac0f78061260a1a7c34e802100524f1c06f81a90cc210b42f381a52696046c16593b91c762c1458692fb082e4e1a9e3c0bd051e4ea22bac0bd051e06549d440bda78602f42ba819525c2043c009809302de019437a93ab032515d603281950aea004c984939a8aeb01949cd82e925e201f205ed3c3017a06541358061260a4f1c5f18b0d1742083c9dc81630aea370c6dd81b925c2088c0138013005203fc087879903da49ec6db88630bc6373c3908dcb06ce010400653c7a786065472993051c764f2c9cd8093278e03849d4d3a906954e6e9cd8e02a797394c98293c31c7618b40ca81ef0d361a4c17492ff069603849e6819b1c9e36f42c38501041e4f2a9e6c1ef0d361a4c6dd8e2d041e4a3c9e5c60f16154f1e13581ef00c21a6c349862d278e083c58585e72793183c9479386a78f06546dc8dcf032e10b46dd802925c1196e030874d0f0e031432d81fea7870a4c5bd5399818a4c943cb4e579cae4e646f253a986020d1a9afc6f30de2124433d529180924a4299fc06501f6102404247239d124a3c743471b80c209bc062874b0e461e143a3871b0f564ea25bdd3af00c2394c137872b0d361a4c9af939d1b7a083c9e18e49251e183c72384770bda23fc5bd93c51c764cfc97d53c380c209bc0478473018a1d1c3a5871b0e461eac3c293c31c764f1604a8287045a08c411981b1266d4f0e030826f27534ea498053c18852112c217803101414efe030930103fa17b474353bd8f624c029ddc8630f094ee6105820f1b7d395e12182391cad4d7e032806104de4edc03e80cb019a03cc07d8347265e377c725834d260a02249af82391c754ede37a8013008a0124023931d265e377c0c78e371bf2386c0bb8243041629229d9c1a905d24bc41a580d301c20a1c9d98e3aa76b218c39c53b3a5fe386c97f80670dea05040098029021a01f4216818d1b7a3924107862d16622dbc0b08a5ea763373c9478dcca74703940768dc100ca4e8a9d7c72b1c714eb63168e74a75703cc03e53a985ae0d0c1a682a4a74f11cc23b93a59cea4a3c739535780be03149ab8138a74703b40748dc1261e378a9d0c8870f7d4e7e06f834a8897025c94784291bde112c767539d81da36f29cdc1971c351eb63cb87ad05414e6611a8de0a72f39d42f68ecca6b74d6c051539590ea1cfa97dd2fb0541492e34886ef249621723cac7470f2a03140b18226a7271c2c9c8c6ef249622129c7cecf27123b8298ac5cf0d224c54419538b809e02ba9c0c08f271601840d493891d1e066c9c080c525fa1d2c1a6872306861e1416b81fca717019c07280f101da03a47458dc3271637929c0c1a927123a3c2a0819b011e018497f82330e3e031407280f101da03a47458dc31bca4e0c1fa93808e3f08cc04780610e921d2c38f87230ec61fdc3c281fd03f60b5c003800b25e20d2c0b3841b01a605d4217809d016a37929c6c8750f2d4e2e02283f500fd1ec63d88784a71312249b453879cea373c9b880ed25194e163a388730e794e0e0488045015d4e06033807f26ff1bd4022804703214c4e23d9312a6a311cc23b8ecc8e531e043c4871b0e52)) (q (ReplayFast.packedGroup 6 0x1b4a1b8789104e1d3c393875d0ed2031409c8167273a03bc03793f709c613a40ba8e4b1c8e4fcc1f881b3078a0d8c0064bff832a037c06e80d1251e10b4723802b09d208c409c8e3b0eb609c498b930084ab0d3471c812f1bf21a7c349832b05b60bfca18936d17fe386c3c3825528a70cbc5884255811609dc0ca80cb01ba0174107820d1d42399415a93fb04aa19a411986771d1e37d47748ee103720c44073846d273208823c3c2db04ee04bc036878727ed51460dc831127af08cc1104787820e022c0ca805d27ae391ca288e4b0b3a15f427181390eb621543c39437041e19dc71e5451832a017407783d908d203149ab874709c621cc2be8807289f162424f53d78116065402e928f09e239242be8417082a16242ce8e4b01de03143a3874b10e6218c4038785093201e4a1b4bff85b650c413b812f1bf2037c06e86930d3a15a4a278705065e15c471a8bff27ae1982a27d431065e041c0458569025e0654349869d0ae615b42b8935718062ffc283852b00ee2feaa26c33117fd512e1989430a893304c19b8c68a88f0c4419d544381be037430a8660a8834ed43d7543b89c616242be52f78bce1982973ce9127f6399a6fcd2e71c724ffca2093f925ee37e29fcc08d1c7537e69ff8e3b034a23540ca80d100ba50ec9fc8e411c86510c6fc82730062043c06281710e8e05d4439873d013e08fc1658e36a87701b49ce80e7287638f2a22c27304d23a52a21cddf11a637e2a1dc15b02de03bc7258ddf262650ec7245441834e393a305c60b0cc150fe3168edaa5ef11e4a0b92f6a87b09ec748543b8c5a19ac729543987aa0ed2a11c5e70409505e06f80dd282b180433052e780da508c973939d1c794b9ea1192e7041e38f2973d417034e23540ca80df01a20174a0a827727f237e472788d3021e377c0b8808902ea50dc3c4882725cd50de06e80d1260207e4a1ad3731c7550ce23c92f68f631ec40fe5431865e3002a17ce49285b4a3c7235423a8465052a15c7051d2150a642a87cca84f38ec9fd8e36a84b03bc33b8e4aa847069ca10ce4f0e0a507e3348e52a82f505c46a8e02a83b0cdc4b4541b818a1d1c43987ab054950661a682330569505e0d282db1c8550560d28e429c9b39347205325801a0314992871ca81f0434167532b904e1e7272cce591cfe02549954e4d9c72083c71e8e39041a39349edd3db1c6d4f3617493cca7b7390c14093b705960a52726ce39041a01e437a86f327b604740a893f91c9a38dc46a93fb031a386c71d938b0622377c2ba8a9107fe10147228463281e392a9edd3db28295046a088e34a7f707049fd54159c72083471b541390e6201c24f541186223a42a07c43f15251f8e43187e2a81b19a4735540b821a4c22a04c7cf0fdd501e048825104594e169c280c4a80b1d240625403832a4c8c9cd54019cfe0c4474a53ff812a4f4a9fed3d506a54fee04a824f045d4fe60a58e02a7ef326472653f5862205929f9c0e71c7a38dc9c58ddea7e34ed43a053ef862208829f6c551097a15ac2a353eb80d24bb29f4c1a527cf0a041a352d38d524b4a9f2c325052e0d4a9f1c31f065e0d3a9f0c27d04614b9e3a78745018a11ac2388475278239220b7c6d702de0c0497353df91121f0643d87c0a7bb21543cd533da5c2043c46a8294a5cf386c46a86d70d3e1a4c97382f8852b0a54701416f9c36235436b869f0d2605bc17c82fb02e70694145834682df386c36b816f11aa4f7446a80930d3e1a4c3798e3d1c06052c6fc935d11a6043c17f817304fe032c99e82b50596098a9eec2111c0638dc0a593db859637e29c3c065270d4f663ce88270e89095607a825505694e2e04880f504aa4e2a9eac8690fa94f4e0e3828504614f1e3ce800d104e1c9a9d2ce170e0a3862700c27f04052dee36a880d8dde219c43d88788f1f216c3c746d7901a1b5c19b8b7a92bb0124169480d92be20345bd86d712ba4db49d1832b0dea1bc41af8e1b1bf22354701814b1b7a03e403e8d9f802601140c98170901b2dec36b936d27460cac70d810f25c2069c7278337189a1c142b68e53101a315264cce03029e36f24aec33712b9262606580d726911b5e5bd936d27460cac651898927a61b5c7008c99021a05040d58d9f1c6532669e986d71c021bd434e93a51c6606ac64c857d09ea136a64cc9891932051a9d2c6d719462dec9b693a3065615a46cfc7050ada38d44068caa99331bd434e93a4901b1bd4378880d06bd1b5e46a93d319462dec9b693a306561bd437886d7021e4b841af81a71c2e1c142b68e191956203633585ac8daf4f4c46a8c0913122dec9b693a3065605bc37a869f0de21a7426d93d5278e32dc2878d9f0d76328c0f781f519661b5c4328887101a22149ec8525193212f42b884eca7b3328c34d8693195615b470b87070afa13c4329860ea78f328c2948533193215f49e353d78bfe14329eace0705a64bb41af53d396f6302416d8989131a4db49d1832b0de20d7c9e9812b024a05c470d53d38d3e0b4c71c92ed84fe4bb29e8c82b0b214f361aa834296f72dec4ae8e4325e2386c46a935d263a004c03e8e03052a36f2979c69f05a54b4e35786d496f74b4c9d48e43279a0b2c9798b7b1c354f3634f93cd05a54f3e444881990f620625bdc8d506aa069498e92f10696004c147807d1c0604d414a8b7b1b89) (q (ReplayFast.packedGroup 6 0x4ffc9a581950196034402e80c50e9221d43b187970fee51e4723928f1ca6516472494610c5a1074112842f013a08cc05a8ddea8eb393c2a0946b251e3922a35c13b1c8d51a675a8ebf251e150475c545f8e46150474753a59d0609d476052ed885a51ac1b88eb2827704eca0b82551bdb4cec720413b9c8651a43c38df904aa4ffc9a5819500ba50f4062813b1bd93b7e9a58edf02d6041c9d24edfa8220c44a2f4e29a8be3a426fdd2ed05960be26f6d4690f0e09546fc80df01ba035c068816f085a51ac1b88e28827709549ff8e3b027651dc6fc825527fe4d2ca34819500ba1e1ca1e80c50e9221d43cb8763282e032c06e80d7062250640b28009000e0884119947507b60f6476f8ec509aa040c6fe4295885e10a209dcdf904aa4ffc9a59469032a01743c3943d018a1d2443a87970ec6505c06580dd01ae03440ba8295027615d471d8311283205ac0038103044237ec1198051015d04ee14a817528ee37e412a93ff269651a40ca805d0f0e50f4062874b10c61fac3a488750f2e1d8ca0b80cb01a251e4188813b02d651ec00480071bda088411980af28ea0f646f9547984aa4f5e9ff8e3a852b09549ff8df926961e1ca1e9469032a0174062874910ea1e5c0b094170e96218c3f59477027651ec0ba947903560a546fc825527fe4d2c6ef8e3b1c6e4be40da93d6a8f738ec71b81b5047e0882a3cc16128f137b612a93ff0f0e50f4a3494171bf24d2c0ca80cb01ba035c02a804d1bca50646f6547984aa4ffc3c3943d065651a4a0b8df92696065406f80cb01ba035c0688e531c76393ca0c874f1c8a0dc4216413b82ea09541958df901ba035c068805d0dea1a7c34986f1037e4e2c10282030aea179c02986170c2a0b2c17c81ab027e04ec2d68539005a0d8c1da83db07b23b7aa3bc677282d51d66fc825527fe4d2ca34819500ba1e1ca1e80c50e9a21543e6874b10c61faca0b80cb01ba035c1da85e728e7082415a82d7069a0ceaa0cc05d018a1d3442a87cd0e96218c3f5874910ea1e5c1ea8365076a179c102820903620b5c1109419067551c600a8204a4bf13a4709416f84aa4ffc6fc816f24be38d2a37cdf11bee1504a36c62d084150f6139943ca8d71d2c43187eb06c600ac02e83d528460ed2a34c78708ee394aa33c42d1d11519699d8eb0a8c70ca4925546184e60c44004800b02d610641135417a82e38f2a2dc7051d41505e12a941728b54de602e9378a8b709543958e4328b609549ff872b0cb637e49a5819500ba1bc47299457018a1d2c70d8e3b06be218c1888c710fd618b4a30545b9ca601746fc82550e564ffc32d8e4326960654a2d8e3b0c5a515c062874b10c61faca30d45701be034402e86551c924a3c2168e4706c60dc41da83d51c89516e9a58e1b28b638eaa2fc7051d1d516e0ca831128b61e5c43a874928ae0312a2ed28f1db5516e1128297166151562749356a6a34d4476a846f1db950be3a380c4a83f4c4c75c4787a82e095232dd44504da3a0a12ace390cb6393c6fc8e1b283e095406f80dd0f0e19842f3819500ba022ca2a945b0e4e11c423a942ea8b703b40778e3d0cd6392aa2ac0dd01a206c40dc945aa87317fc74c541f8f0e194c107941f1c7950361ec849e84ab1e1c12a81a9281a09dc13586691d2950363c38255035239bc136940c8f0f09540d48787284b509413c827b1cdd509673e82771d811e1e3c38e52a60f00d40ed47878f0e09540d4865b1bf24c1c73d8ebf1c6650947478311287211cc23b9363a6c63b6aa1cd4251d1e06e46fc8e330116065406f80d100ba03143a4874b10ea218c3cb87eb044e18b476d928f085a3b4c1b183710bda50e476454259bf238cc045819501be037406b80d100ba08c401581b1038210b47328edb041a00d42398727018a179c2f687471da621cca12543784660a82a12c73528a94c1e12a81a90e0a390a16ec5ed28710b6616e82d924951d3e3a78e428f9718b4651478784aa06a432d8df901ba03b407380ef1c36390c7278e531c7a377c7259407262638ec3a7ce49062218b42a08ca28e4f4c1c0fd425584aa380a32dc2550356380a12ac19501ba017434f8693025e38e412a8727065609dc16d82ff0cb650943a780e728ba1e1ca1b8ddf0f0a501c4318e3b0f96511aa2ec32b025e37e40d7474f865604bc6fc81af032a0b6c13b865b284a022c02e8787286e1e24413874f018a507ca2bc47308ee50ba3c3c2db284a0cac378835f28921e1c60d5435a51607f2a12cdf91c35196e6fc8e1b041a083c16d8277032a037c06e805d011638f4a12942703720c4419d87cb0f9a218c42a87850cb607fc97b8e528e4f1c9c72153db8c5a3a0a945d28b05491c9ea2c8e4f04aa38e46fc8e1b27b61c9ca1a826b04e238f471d82af260950d66fc8e1b0116065406f80dd01a2017472083551c7a03b4a2b8e530cc2179c15287af10c61e140fd93712869516e1188e3aa8af38f423c93c50e3638ea12acdf904aa5164a2b8e1aa8b306b4721545784aa38e4a2b93db841e083472093db1c79515e12a8e4f069a1c9c7215455878e0f3c03d54318256137a98bc87b17ff217c3484727820e38e406e805d0dea1bcc1a182d717fe39242a0872704d609c413c8e3d1c76394ca038ddf0cd6392c22f843716a51c9e02e810717fe39242a08471011604bc0ca80df01ae) (ReplayFast.packedGroup 6 0x4de2285c097011602e4748822d046208cc01581c10856399c217850b006a028c6fb548d89c6051aa45c20f0e35522602e9301041e3aac1aa8e9aa90f1c1476e541f812e121ca0f528b841e38ba052c0a51c9d3996233805d06d2399274bc05d1ccb0f641da4e2fa5164c026f3c3551d6105be02e93d3046239ec0e0827702de3992052c667014914fe02e847526fa14fa6edc0ed01ce379a29fc05d0fd61e141da83d51ce23a5c0dc820f03f50b662a0819b0116017412a8e7f0e4639a474280e7006211d41079488846f08dc92540a59c5e0a3c13380e101a6150405294691d723aec214842d085e0d8c71140a59c5e0a34141826701c2034c29d853f0a82066c052808b00ba376c16c928f085210b4217836306e2521c73b8e9d1d9e3b1410780ed08ea00dca44c3d5027704ec06254878336022c02e80ef08d6388c0628ec30e8e0f7ca3ac873100e126a9dac3d526f136be107872685b301746d78ed71d3639d4077846b0372083c06287270e8e1d243a5887310ea218c3d587970f0a0a8411381f90c7e08dc2de82d89c5f199c71780a501721bd437886f329124ed43309467012e4a3c214842d0056007c00b837101c6118c05380f50b5a184430b81ed290e51d41ec83d51d8951d62b68c7aa76b029471785410dea1a4c378869d0916121c76693b50a1a51d4274856d0b5a324aa44c5410336022c05c94890cc2522c04b8429278e10b42178e8b1d061c8c00f8363068e4a9c7118e7f0c020a8aa45c0b91d723b5c744834701de11ac04a93d3045a39d41578e9b041e4f12a44c4871c9138be3338e2ea847025ca0fc42d003e507a9f9c095046200749f94e2f9bb609cca468ddb04e652242a0819b014a022c02e94751dae041c077846b018a1d1c3a4874b10e621d443188070ec61e5c3f5878502ca38bc33085e729163b343058e7505b606e40ff4e2f9dae11ac07780d501b6033c2458ecd07b2508c71782209bb715047248ddb012e121c00f842ca913150405c806729121204724941f812e507c21453f38de60254116823101c607049f9548980ce02946ed82732912523604b928f090e10a4216842f06c6391c7118e4aa91315040cd808b00ba3b5c077846b018a1d1c3a5887310c6201c3f594890cc2179ca4585ff1d99522e23580ef00ba0f6424f856b0771522604585411dae03bc0cd805d08d603143a588630fd61d2443a87970ec61d1c439880700ce02e406a80cf09163b341ec9423044238bc0b280ff00120ecca3cc4e30285508e02e81b1001606e41da94231ce938be0ba86f50de608cc71780af016a014422d4e2f9dae11ac6f8809d0ada12626edc5411c924f1c6ed8722814b02947274df9803e038a052c6671c5e022c37a86f328ce025c2438429085a10bc1b1837108c602640528267051e1d3c6fc9468814b1bcca338097090e10a437a842d06e2118c1b18017003e00ac21793c7251e38bc05c866101c6029c07a80a50c22185c0f68e3b290e51e47318ebb28fa3a72a43d4691cbe3a64a3ec2350105519e2a08e489c5f15041888e2f003a006400f80d901b608c4a33547982c20f64711821f15814ed675c828f2769507e25880e2a76b4edc7554e2f8a82058c04580b90de60c44717945f012a4f4c144822d046206c40e093c71d9a4ed423e80e30cd64fce07b8264a78f025414482310056121c21653b580ba3b3476b8e751cc2122c077846b04ee083433085e70e4d38be1888ddb8cce150405c86f50de6392404b8487085210b4217802b06c60dc423180991bb6388c12a82890461388e0458df981de0f649934ddb84ce09b4071823101ea39fa0b7c0c5041a00d409dc74b276a01ea05ccdf9027603b407380ef0172388c6ed8e2f262619ac0b7534f8c163a643358ece9c8b3ba42748e189bf737d49898ee08f0f37dc9898ee28e9f3afc75d8deb0a82507a12ace8f1bca3a2c2a093131d1102e609d80ed04aa38f46f6813b01ce377c0778e4b2626392412a93ff1c761e1c729862d1c8602e41888367194639142098451191902e609d80e71bbe03bc72593131c9209549ff8e3b0f0e394c31680ed1c7a02e46fc934b01ae1bd434f86931c861d3c1888e4f0356380c083934f27e638dc6fd818ca69f017401a81b5278e089a09dc2551bf2037c06e813b269e38ac947860b02dd3b0670c8ec1020e505e188816aa69f1e1ca0b81ad269e04eca3c947d1c8e4a3c72d94858622328c32b8e52a8fb51e43c380dd01be095409d9417035a4fd40d5934f1bf24ffc9a5819500ba03143a488750ec61e5c3fb8e531c8e4a3ca41810728fa05aaa41ce0f1c265184a365481a6763a02a0bc78704aa505c09d934f27fe37b47148e531c860c447238ca3251e50fe382943e9c5338a474147518ea20312a3fc7051db551d670b85411c2551ae76a87051da54d3e09d825501be0374a3a81ad27ea4d3ca35860b28f5516670c84731c254fd69fa827304ea3ad43058ec0a7eb4ffc7418e870c1650f29a7d45928ea06ac0d6813b1bf209549ff934b032a037c06e805d018a1d2443a87630f2e4fd4947860b28f251fc0b28007020e089c9a78e18a8ff51d4a3c81ad28fb0c4472153f59c223a1c75a810727e95166a2c878728f7515c72954778e4611cc7485459a8ea06b412a93ff0f0e51649d2d43d27495166a3a878702c205d409d8df904aa)))) (q (q (ReplayFast.packedGroup 6 0x22c02e80c5014a02e413e93fb0e9e08b41188233003a06c412a8de105b23b326f0c6f50de212242c3858301c613c407e85b085b31d2443a871d0e8e21cc39e808b00ba397c6f7803505b10956045805d018a1d2443a871d0e8e21cc39e8de1006a527c73a8de306d20952a4fc05d0bda08343934de18e9221d438e874710e61cf4045805d1cc237841b4803104ab095404f549984f6022c0cc805d018a1d2c43187eb01723a24734949f1d0e4e2424494991c11527e05c805d06d217b41dd8e6509c63a2ca4ec47f0b0d526e0528e231ca552662c3810705b6525e2719356a92711fc2ce8582a5cf1d2c43187851d2202549e98e7d0656509405c805d25ce09f410681b3046207e400e802705ae0b6c0a08e189c4712347119491851a5052711c0b9091a161c33494651c4651a49c484f128be522e746814f1c1151a6a348ecd08ce199c767546988de11a4a33c6671dad519613682771cd5388e05c8669091a0664045805d018a1d2c43187eb0f0a388ca328e871d920a2497b5465891a161c271819901164e24a2f8e6908263822a2fc2890bfe1982764c05d1ce63a1c74c8095051208c410781b103f5388e05c848d0b0e138c2c1805d1c920da41dd83b30bce0f6c1ec8661051237ee745859d1d19104e08382db26ad0b76774841304ea11dc045805d03720b742f68ec90e4d26066fd808b03320c444c04dfb81ce03bc6fd49819dd209d49478ed308ee025c02e80c50e8e21cc39e89811d424d7c770931308f60a546fa4981a51e388c7748ed308ee09d402e80c50e8e21cc3a588630fd61e144c080690e9221d43cb8807017209fc6fc8ee128be3a5c2f3820503621954113545f812e0d8c2159407885e126a4c0cee904ea3b4c23b80b900ba1a6c3498e7b0c1e06e42f681ff13020ee416b82db09c6051c70b4ec9841e3a82711d28f1da60f541ec8ec924b23b826f3ce7b1dd21a6c3498ed30c1e376e2f68cb28e9f09f4a0344139cf6519439540a5814a393a16ec0b90502379c1a342d9a922027c209825582be0032052c0a50172519c12a82dd1bb60b6407380ef0e9e0a2c736872a85b30954052946705ba376c7298275012e50cc0cd808b00ba03143a3874b10e6218c39e88070fd6517c3958e9528d20b6475d8e230e9d0a5611c8294a8bf0294a19808b03360954a3382dd1bb6394c13a805d018a1d2c43187eb0e8e21cc40380b904fe37e4a49937d9d764cec7564ddb8336022c6ed827f2932376c13f937c9bb7517c1398ddb26fb1c14a19827300ba03143a588630fd61d1c43988070e7a4a3c76a8ea305b2025c3c38ee31c4708e423d8295852a52426edc705017237e4a19805d018a1d2c43187eb0e8e21cc403928f1daa0b64771453f806a01ea16ed467014a388c9be82dd01da039c077874f0502376a16ec0a528ce0954711937d1ca6025c070842d06e20d8c133928f2866066c045805d018a1d2c43187eb05ba0a04a45853f0bda4eba16ec0a51ca60174a348e6f05ba3aca9bec09701c210b41b8836304ce4a3ca19819b011601749be80c528bf039c07787050f0d4df6382874b10c61faca19805d1daa3b2c1ea85710765388ea3380b91c4603b40778ddb1cdb37e47254e2384aa02947118e5304ea519c94794330336022c02e80c50e8e1d2c4398863100e517ca4587850fd602e416c8e6d26f9522e7298eb51ce6522c74c545f814a50cc045819b04aa388c729827500ba03143a588630f0a1fac3a38873100e519c94780b91bf2517ca49d28f01720b64a47ceb5068e0d54754545fa6fa3b3aa15c0b91caf39bc72b8346a76b0b5c1a54df9812e37e29bec2750172017473b8ebb037217b41a582d703fd388e052946704aa066c04583110e0a388a736c47b2845388e71180e701de1e1a711ce7d037209cc94780972866017406287470e921d2c439887510c61cd440387970fd608847118ea3292a08e41b88df7089a10aa711d28f1daa025ca1980b905b23b8c6fcc47b01fa37e421642d980ba0f6404b85710ada0ecc24c8363085e10aa12ad3d7014a09547299467012e50cc0cd808b05b2388c0708267050e09f421694691cde3a541b885ed01da083c9da8eb29c470b640528e5328ce02e4a498e23284a09bc13c83471cd6395e1aa8e6c9c47025c118802b085610bc216847b038208b4119928f2866066c045805d0de21bcc062874710e61cf4a48948f280e19ea16cc25528ce4a3c05294330336022c02e8e911cd23a0c13c82d929264df428542d9814a3a44734827904aa3a0ca2f9467012e03841408429085a10bc1b183711c460b62285c75901720d2c16b80bd1c124edc7404255a8ce025c05294330336022c02e86f30a1603841338429085a10bc015801706c60dc4a1593ff04fe517c7428e7f1c4600dc1ea80ed04aa031404c874704c221cc39e87df01460e2472b85cb03d950aea33850b01c2099ca15827d292e526607680ef1bb7376c9898e9ca92f0294a33928f012e10b41b894330336022c02e80c50e8e21cc39a8705292b017473e8ed51d463b2c107803707aa01eaa15c0a52855142ea3380a52926142c9ff942aa927025c05c80e501da039c077825504620074071847b1d3a501c6f9450b814a0caca1294672866066c045805d018a1d1c439873d0e0a142aa48c0310145523e6f98de31bde37841ec85ed041a) (q (ReplayFast.packedGroup 6 0x39c07680a508fe37ec76b8e9d1be61d3c74583110c5a01d459841bd8ec61e5c3fb81bc82bf10440af942c83fb11b4a4892f482bf057c0528411090a07f423b84691ca652443c0c097090a10b41b883630052007c05c8583085219a425687809b3b0f6c1ea8ec68f0309cc04580b900ba39dc74e8ec50372083c01b83d500f61cd443987190f020034980810705ae050470a415f814a02e420884850b0616242c384e3012e10b41b88363085210bc94781fd04e60664045805d018a1d1c3a5887310c61cf440387eb1b3a3b0c01b815f0a7e3b6474c926f089608e4051526f87be126276cc097085a0dc400f84290de609fc6fc80e301ea49aa0afc411012e0294242842d06e24a3c05c8583085210bc1b1858709c607f4139808b03320174062874710e6201c3a588630fd6367476180370e9221d438e873d0b1206e4209800d1c22057c27a93c11da20f8c24c4d9d80ba1e1c1d983db07aa3b1c2ce8ec48823029405c8d9d08ca161c93784111d9a4e242788ed91c25182e146860a882302940fe8d9d24de02e42328583062211cc2338411082e32349b693f1095a3b8a9f8c28d289d4db605c832b0d3e1a4c9b6866926a24fc473e938905b60bfc604536d865602e434f86930de2391c9c482ff26da0d7c638544f8cc212b42ff8ecea4df0ea4237846928ce4d426cec1fd04e60664052808b01720174062874910ea1d8c3cb87f71b3a49bc0de8ecd27121224709858709e23b660a78ed8a4df36740fe8273014a02e4983858709c650eca48853f24de104c76693891c2550ee05c93070b0e3b549f884f1029e3b9a937c0a501724c1c2c185890b0e138c0fe82730116066402e80c50e9221d43cb874710e6201c18885690a7e06e4113841508264fc49378667286f4e3c70a541f80ba179c393820f28714fc676a93891c31104e0cc808b08254c1e244848d1da939c61ed83d91db2167476b4d9d83fa09cc045819900ba03143a488750ec61e5c3fb8e711c9206f618882730332022c2a1853d28c218b420e8227131a08942178645000e06d40de81bb04661c040b28175065202749258d9d1b46013c05b4e71814a4c1c7388edd091a5242738c1fd04e6022c0cc805d018a1d2c43187eb0e9221d43cb8763014a02e4a30941f01c20a342c3858309c60ecc1ed83d91ce14c1e9f881fd04e6022c0cc805d018a1d2c43187850e9221d43cb8311014a15a49838e751d3606e4107822704424dc431f85bd0c6217bc424c84910f650364448706a60f07f4139808b03320174062874b10c61fac3a488750f2e1d8c3a38873100e0c4410d832b014a51849838e8d0522199c72553f183fa09cc045819900ba03143a38873100e029405c93f104fe507c76e848d0cce160c76b85892819507e03481fd04e6022c0cc805d018a1d2c43187eb0e9221d43cb87630e8e21cc4038311014a02e4a308e8d07b239943c383b30bce10bc20a843709c651c44c682250b0e08cc067848d016637da9f8d3f10cd23b729f8c1fd04e6022c0cc805d018a1d2c43187eb0e9221d43cb87630e8e21cc4038311014a02e4a3093071bf63a342c385830506138c77183b30b3a4d6e1ed8ee6a60f02e402e83d90f0e0ecc20a84e3044e161c0dc848d1cf93a3605c805d1bf6161c2c184e307660eec1ed85e70cc239c6771859d1dcd37ee23f848d1dc51e1e02e83d9076650ec24c41fd8332029404581fd081e025c9478485085210b4217802b06e237ec71d93d3278e08c4117827d04661e1c97a8e731d323b0c236820f006e112c9ad93068f0f4a3c23b84691d961e1ca4a803727e2028a6fdc0b9090a161c2718097085a0dc41b1801f00564a3c195805d1bf64f4c9e38231284a09f406287470e9621cc43187350fd65254738948d1ce539c602e83b307760f542f68e709bf702e424285830b12025c216837106c610a4217840f00ba1c8c7428dfb07aa1f9c3f5887310c6201c3a58499018a3a2c133941f287907f6a4d81fd08e639220fed49b04f60664052808b0172017406287470e9621cc43188070fd607f49ff8e891cf23a1c9c484891c12161c278814f1d1939e69ff83691cf237ee05c805d0b0e160c27183b307b60f646fd4e7986d24ffc02e847f1d160f6416cc3b309c6513c2be41fda93609ec0cc80a5293209540fe80a50332022c16c853f817239cc9c484891c0e161c278814f1cf10b6604a827b00ba03143a388730f5602e416c80d901c2161ca46938909e2528c107853f286e08ba29fc74b10c61e143a388730e6a017401581b1038207ec0fc85e705b64b7c70283cf0a7d528e74f814f1c15523604a874b10c61e143a388730f5609ec05c805d1d32083c9838233045e009c0d881f905ae0b6c0a08e10a60f09ec15042d9812a02e437a86f1045a08c411981b103820b6424485870b064fcc3bbc4f10b610b663a388730eee3a6472f820f260d07f604a827b0116066402e80c50e96218c3c287eb01720ea416c8e75272e3a6c10781fb03fa06c400582d705b608c41dd8e1301b2523216cc08b00ba03143a588630fd602e41b482d91cd636bc07085870b06138c1d983db07b2528673c859d1ced36be04a874710e61ddc1168231046606c40e08e55006a08440ed42d986d2025402e80c50e96218c3f580b90bda39941dd84e30b0e038423f82311d3a06c46d74255812a) (ReplayFast.packedGroup 6 0x6641ec8469014a022c02e83b3077200240b58311110a4b9a3cac02702851c6e02e874b10c61fac0ae83b284ab036c0afc1430332038406a808b004e03fc118816b062238ea0aec3691c91029605c80a502be057407280ed01ce03bc7218e3d1bbe0a041a380911c960d5423f8eaa82bb095438d815d0f2a0a2ca0a872a82bb1c6c404815d014a02e412a85830b0e01b413f879506960bcc597859d27ed2cbe37a86f10eee3b3a38dc80902ba029405c82550b06161c2b4806d165e1e54736871b0b3a3b149afd38927ed3b16349869d1ce63a6428493b31d511c6e04580b91cee3a747679437041e4a3c0cb8ed708e61c6c9e28e8a9cdb1e540ae80a5017209542c3869f0d260a041a3834b06aa0bec2808e46965f20240ae82551ca619a43ca8a6d1cee3a7413587ee94db199c729480984aa2024a488a6d0e561e52536c15f04aa029405c85870b06057440494911ca611b49ff849109c6022c37a86f104fe1e541a582d705e64e6c2d884f11d0e384413a8a6c9013124405280b904aa1bc437988090f2a19ec2c185870dea1a7c34986f105020d1c1a585b106aa13d417d480982ba0954334880904ce19842ff943904d639ca404c2550cd205743ca87ef817201741478347069619841a682d70bce17fca1c8e73041e50d23cac15d014a02e412a858702be0ede75a938909e2383c0a78ebc82bb09540af815d076e52443958e42876f1e540ae83a904aa0294045805d0d361a4c1db8e530c1e11dc72b873f0fd6218c3a580c502c638f471c85ed041e2cba216c6f10de619ea1dbc79502ba029405c82550b06057c9e0880908de0edc1ed83d51ce24d7c04b842d051e0dc4a118ec4876f09540ae8795014a02e42c384e302be39b49e080b900ba19842f386671d7639dc74e937d068e083c1db834d0fdd4f063338e7704d63a72404c79502ba029405c82550b0e138c2c1815f00ba20241ed935f051e0d1c330834d0bce199c9be8e771d3a0eec10787ef8fde0a943e787b2a6fb0d8c1b494131dad4d7e75d859d1d7920263ca815d014a02e412a858709c6022c02e8809018a1d1c3a5887310c61cd43f583b306c600141b4941300f63a6c1078e749013057c0b18e3d101239b61478e429013198430b8667164a083c73b479582ba029405c82550b0616242c384e302be4d7c369c3d908d201743ca828f0bd60ecc1b1836928263ae20aec3a9014a02e412a85830b0e057c045805d0d261a740ae8ed904fe1b4c4048e5326a249bc13a939b018a4df475c8e6d1dad4e6e0ad939b1c864ed6179834aa6fb0da413f806909c602e402e86f50de21d2c43187eb0776179c1028023278203f49b6c5250b6149be9ff85830b0e1a4c34e8e8b1d0639b62ce834b05e61422404c66b26f91b4e0ae80b9014a09542c18ed91c92017412a80a50172161c27185830b120f6423486d28f2b11a433085e70f2905760af80b9101205747248e43050239b20aec2550cd2394c23b808b017220249da805d014a395c3f588630e9603140ae81630fce21cc39e815b0dea103c9b6926f013200c40508415031e2a7a72bc477075202e42c384e30b06017472b836306d2504c9cb8e710771504e04b842ca76b099c13a8279284a0d1c7348e7706aa025407e8eaba642038a72bc4770172161c271858300ba0ecc1dd83db0bda5282404c6691ca62024442c5ed1c71202602e8255014a02e42c384e30b0616243348e5307b211dc3cac5eb07711b4e1b483b30bd7504c3f34255814a1bc4379847f091a19ec05c80e102be0294244948f014a123423f86f10de619ec05c80e102be029423f82551d760d1c1aa8eac84ab0294246847f0de21bcc33d815f014a121440482551d724cec75542559cae20240af80a5091a394c12a827507b2119407080db0ad2022c02e83690c5a32049da8cb30bd618743108caf040a32dc35581b1259e089c3ca88850f3221cc4438863100e21943f5849f0da6144c1d953b587b2185c6404e57814a12147248465011602942468e5304aa09d402e8163018a1d2c43187eb0e8e21cc40383d906d20b62404c15f014a095424280e10172202472b8eb9068e0d547554e57814a123434984890d36183c0af8e5301c202e43168cb30bda395a404c15f014a1234729825504ea121423280e1011602e402e8163018a1d2c43187eb0f0a50ac0dc85ed1cca07fc9da8eb884ab0294246847f0de21bcc12a867a8e7f09bc13c8e6a84ab057c12a93ff29023a0a12ac15f014a12347298485091211fc07080d501721a6c349860f04aa1cfc93784118dea1bcc04c843708be104239fce891d7208b415783468823323432a8c8a84ab057c052846501c2022c05c816302c21cfc20882550e9e3a0c1a383551d010956052848d1ca612142328de504aa378a39fc0a5091a394c24284651d1239d412ac27904a910460188369086e02843a0873f10c621d43f588090f0d057e05280b90d3e1a4c195815f01ca03b407380ef1c7a49bc1888ddf012210449f893c1089639247238e39271219a417f8e031ca6513e16d942d8c5a30229f8c47f09123b3a208c15f01ce03bc6ef809101da38f4937831101ca02e420893c126da4c4c72553c180d209fc0714411814a1214208536d87521a6c34986690c1e39247298e390c5a376a937ce3b0e9e377a763cdf30e9e3a2a208c15f01de))) (q (ReplayFast.packedGroup 6 0x10a46fc92590b3a12a413e8d9d282231e22f5c66928663ba423b847328ba51aa1dbc19902be022c02e83b70bd619a4a1280c50e96218c3f587771cae14fc1db815f0bd60664045805d017219a4a1280c50e96218c3f587771cae160c2c384e30ad201b420994370b3a4d7c72347778172161c271858300ba3b8ca1d859d26b620222f5c0a50d361a4c06a80e108fe122424684851bf64fc473b8ed70c1e17b46c18ca10c5a0cbca4c8ce709330abc11643b78cd23b0c0af83b70cd25094052849907524a3c2f58777062250fc651477780d602e43828ee11d1e03f444245eb8332022c02e80c50e9221d43fb87970ec6029477192e725ea03f418881b928c2106c4bb8169044210bc04e8175046602d46fb4499814a02e434d86930c1e51ac72985ed142a3284188870527663a3a1dbc15f0cd250941db946b08fa3b843828ee2876f1a6c34983a90c1e3b0c0cc808b00ba03143a588630f0a038406a80a5076e17b46508311066e1c14747937303fd0ede0cc808b00ba03143a488750fee1e5c3b180a51dd236cc77192e708f6521c18881b928c2328c0b4816b0442106c314862f0e06156c085810928c5057e3bb84991cde057c05c8de30b0e160c33484e30b120edc1ec85eb0f29378e052808b091212342428eb51ca63ae42f683691cca3b943f4878790ea1fda24cc4990eef11a423684670cd24bd224cc15f092202e437a86f10f0e161c2c18669284a1ddc24c4885812a09f407144998172161c27186690116066402e80c50e96218c3f587950e9221d43fb87970ec61d1c43988070e6a160c2c48e731daa104c70884f51da20f8c24c842f110a3b34597c09708512216052808b110a10dca368def0e9e3a1a3cac05d07b220223c3c19902be0294045805d091212342429425018a1d1c3a4874b10e621d443188070fee1fac3ca8e731cea39f41b48b2f0f0d1e56045819900ba03143a488750fee1e5c3a388730e7a121424480e101aa02943ca83d9260e3b346f1841f083618b40028e048f2b022c0cc805d018a1d2443a87f70f2e1d8c3a388730e6a1a4c246869b0912183c24280db014a1e547668de3110a106a3cac08b03320174062874b10c61fac3a488750ec6029405c8795062205ac65080ff0012041c2f683b328f238623cac08b03320174062874b10c61fac97394990bda4fec9bc8e65041a39820afc491014a022c02e815f0f2a39b472f8ebf1cde3ad40cd806b251e3ae433494251ca603143a3874910e621d439a87630fee3b941b1800b1c8a0f3c1e385e700f21c9a736c46b08ce4d8a72fc79502be19a4a12946b1d864a3c045819900ba03143a488750fee029472f83e31d8a39b476f8199011602943a488750ec60c440b580ff00d602e47608ee709f2050a762c3cf00d6022c0cc805d018a1d2c43187850e9221d43b180a506c6002400583c71d8a05aa72fd28f0e9221d43fb80a50116397ca038edf1ca5501e9478e6d8e9221d43fb80a5011639b497353b384fa4eca9e0c05d018a1d1c439873500f6000c39353b3812a08b49bec2b101c51e560af80a50116017406a80e108ca1e5475f8da91d6a066c947848b1d72509472980c50e8e1d2443988750e7a1d8c3cb87f71dca0014004800b06d60db40b5816706464df474183130c5a088c20f86ff0c8a10cc925537d8e9e08b46f58233086e028a772d46d08363a0c21b874f1bd539169478eb9014a022c02e86f50de60d8c002800906ce01ec0b38eb3041a05d472e83ef0bc6015c9c5845f074d1e56232815f014a022c02e81991c8a5094062874910ea1fdca35928f1d561e547368edfa8da51fa736c7051db63a3c20d874f086e37d23cac15f00ba0294722846501160664a1280c51d5651ac05c874910ea1d8c7618e6d07c60f3c3a588630f0a036c1b18009001605ac188879509c60f24762c5e7066e07fa3cac46501c2036c06a84130e0a385c7478ee5046213e43ca4eab8e9221d43cb87630332022c97a92e728c23aaa761ce7b0e0a39f2736d28f0e9221d43fb8e5f1cda3aae3a488750fee1d8c0cc8465019e0354052808b25ea4b9c20d8311085e10c421b81691d9637dc0ba8051016139b60cc846501c20354052808b0e0a05bc76d946d1d1d397e3a488750ec61d1c439873503320294045805d000a002403d816b041a0c44a134e458332119407080d50116121c2458ecd1ce609dc06287470e9221cc43a873d0ec61e5c3fb8de308360014a308e059d0e1d3c1168def0466028a6f1c277019e0354045842f086210dc7618def0e9e01447439451016522160cc808b00ba0014a30807b1d0e08349fd8e5e82bf022c02e846907b2057c3349425110a3afc0cd80c50e8e1d2c4398863100e1fac24f856f101122160af8669284a11a4045805d033222140624b2fa8da10dc734874f1bc5221623483d90cd21d2c43187eb0e8e21cc4038e53110a025ca038428910b11a40ae88851d2d20261d483b307720d8c1b49413272e3b720afc3d908d2022c02e815f1d7e39bc0cd86691ca650942f680c50e8e1d2c4398863100e1fac24f856f0771057e1ec8469011601740cc8669284a03143a488750ec620242718b2f01b6029405c815e965f022c0cc805d018a1d2443a876301c20354052815b1dbe39140b793fb046213a470281b1293e381a404c74b10c61fac3a488750ec6) (q (ReplayFast.packedGroup 6 0x1ce443187af054d1f9e07080db02be02e402e8e6b1d3639641b48035041a01ec39a88730fce0ecc27184e90286382a1b5c0e101aa02e41a3834d02de08b4119848700ba03143a588630fd61e141b5933725fa179c1078e651ce90dae05c80e106960b5c06a8e6b1cb208349b5416f80ba39fc734826b041e506a09dc48d01c203541ec815f014a022c09d8e7b1d423afc107816f1d1e09561888b288277121c07080d507b2057c045805d06d6095411881c10e3639bc74a8e5d04d6083c01a813a8e370f640af808b00ba519416e436b890e0f640af808b00ba511416ec0c50e8e21cc4038c4d093d0956243815f014a022c05c805d1cfe3a0c13680c50e921c6c43a84e309d21d8c12a8e0882bf029405c829302be01a413f82dd08ca0dac442934f2866394c239836d01fa038c32b8a1a910b0dac232827f075211bc23a836d1bf219ac9a8436d9dc23b5c76c858286d71194234846d08ce39b497a85830c163b6476642dd82be09fc05c836d06d6057c13f93ff00d20a4c05280b905ba22149a78e531c76392c07e8df901c6286c3168e48910b392c23e8e46886b4fc42148435091e1e1e38287ca891f3aec23e8eb4886b10a4771847d1da910a6240848b1d9d0b761b5815f04fe4ffc052808b01720ea4214832b06964cec16b82f3086a22147298db3020e123c16e858724de138c13a9356886b10a40af80b904fe0d2c17982d706d64ffc052808b00ba10d47298db3091e0b7423f84851d163b5c13a87868cb31964062448f87521a4c34e85690a1a123a6d9c42902be02e413f834b05e60dac9ff80a50116017470a8e091bf209d47098787818a381432cc7870e91123e045810709d2357c32c9356886b0ea404586f50d261bc434e848d090236c42d6850d1d16385421a810709d2357c10f935688530dac0af827f27fe029404580b900ba10a433493a5018a1d243a5887510c61fdc3f58db31bc23aa44c085831db2123c73883691c0a3a326f0c08b00ba057c9ff827f06d610a433493a5018a01a405280b91c8a0c444bb870501c603f4771442986d6057c9ff808b00ba10a46d893a5018a378475d847f1d7d37863a488750fee0dac6d8815f27fe02940458e5f130211fc2428dfb1c0a3b5a6d8c48d09023b82214c36b02be09fc9ff80a5011602e402e8db1274a03143a488750fee10a46d9ce831d76394c6fc8e051d7110a6045805d018a1d2443a87f70f2e1d8c067836b02be09fc03480a51c8a0c44651941902d605a438287031d960024003810b021236cc77192590442521c194863f0c5e10a420d4db18116121c2408ed71d7636c4745836904e60c440628ca30e9218a4317870310ea1d8c3cb87f702d6378c0b4436b82be09fc05c836b06db06649cd436b86d637b40af436b86da057c13f8069014a02e474b836b29223aac7298ebf1d6a4a3c6f083b71d713aae13f93ff00d2029405c87cb0b0e160ca1d8ed91b520c4465189770c5a37847664da99d0e1404278948a8f973b4c7478ee9251e0c443e58eda86d7022c02e836d02be09fc74b93f5018a1d2443a87f727fe02943348e791b523a0c7298eb5251e0dac75c4e9786da057c9ff80a5011602e402e83d91d2e19a49d280c50e9221d43fb8ea91d06394c75f8e050b063b6475c4ea98e96218c3f5874910ea1fdc3b1815f27fe029404580b900ba26042c3858309c63b641d9848f0012505a4c0c0a501163ba474789811c0a3b6a74bc36d02be09fc9ff8069014a022c02e8669274a03143a488750fee39e47418e531c0a3ae404b92ec9cf31c14729436d82be37b41b64e6189163aa2702c36928d91bfe1d9800906d204e470942dd85ba3a3a21acc9d077315bc648436d87720db40cc8d9d09123ad21b6c3b902be4ffc33493a5014a022c02e80c50e9221d43fb8e051b523a0c75a8e53251e122475c8ebf06d718b47728ca3083e0dac1b68313061a1bfc2198435249538160af93ff0cd24e94045805d018a0ee40528eab0e0a38141888ca30c5a195465086071da612147664e059d1e122474343b98cd2057c052808b017201741ec83b90332065c6ce8e531c1e121475c83691dca1fe443187eb1c090ee60af93ff0cd24e94052808b00ba03141dc874910ea1fdc7308ebf1ca6121475c83691dc939860af93ff0cd24e94045805d018a1d3442a87cd0e96218c3f5874910ea1e5c3b183b9019e09fc03480a51cbe0c440b58009000e3a5c11085e7046651ca72fd3ff1d1e1214247c74b10c61fac3a38873100e4ffc73c8e8887730f64334815f014a022c05c805d018a1d2c43187eb091e394c1dc8e059c0a3a9a1dcc56907521a4c34e850d1c1e13a46af86550771123e045805d018a12441d48569091e0f6406780d502be09fc03480a51c8a0c44a0c8c790e0a3b2c1b883950855391638292e69c0b09fc03482ed1c02082401385e70292138c1dc4de38836156c003810b0212518c1104d9d8332066c75f4c4d8ade1c6a0aec74b10c61fac0ae8e96910b19ac75648098d5248ca3d8c0b90f61057e05c815f0f630a041a383551c811e563d880c48eef066c72745eb84e24c02214c55b24950ede04a93db1435057e0af83b70cee3aea1dbc15f014a02e434f8693076e17ac33484291c8e4a3c9c482ff28b250ec9d382db0cae3132214c4650172160c052815b075211dc9a88ee3012e) (ReplayFast.packedGroup 6 0x2542f6836b8e4e06c4117823325f5095605e810b03fa022c02e9425018a1d2c43187eb017e095473e8e6905ba395c10f42dd81c236ba12ac0a502161a4c34d83a90c1e07f4045805d284a03143a588630f0a1d1c43987ab017e083c12a809525f60a94119944b045e0b5c0d881f884ab0ea474893bf0bda0cdc65041098462042411641fd8332390a085c10b0cce02fc05e80a51cee0b7475d410b8cce02fc05e8e771d163aec13b8095051208c41168199021306c4119810a817f02f40af80a501723a7405f81fd1d46042474c936508fa057473f862d16de0fcc03c8d1e82bb0a1c9f941098e5639ac751869b0d261bcc1d485ed0c1e360c6508b6d041a042410d862d043a3a6c5f0931304c1042673f82871cb102fe05e815f1d3a07f405f8e9908fa3a540848ea2817f057c74a8199011601740fe8ea304f603143a588630fd61d2443a87f7017a3a7405c80bf27fe39fc0ae836b07b62604a498e9e817f3a8c74e80bf08fe395a0fec15f017a199c74e40bd82be029405c869f0d2602f423280c308d211b42338e6d25ea07f43f7936504aa4a3c9c48eb91cea0ee4711425588da11a423392f5014a39cc75a8ecd041e4f1c12a8e3a87730bfc709831105b6300216ec20f04a902f6248815f0de21bcc05e867a8547083c9d7423b89c613e42098e18846f022c02e80c50e9221d43fb8763014a00bc0028001000600c420d8167021637dc2178175046602da10fc7051cf5042e045805d018a1d2c4318785014a083c97e81f905ae512a084d45b0172161c28084f1294502f605e80b902120a3c1a5810b29220b9c730410b82be042c10f87ef054609aca2f8e72843f02e4147834b05ae022c02e848d091639cc769820f04d6066c9e280c5277a3a1a085ce990916517c30587ef0fce39fa084c0bd02be0294045805d0772087c9ff94910cb61234243848b1b3a36b47668ed31d6a3a1c06283110e92328c43a86290c5e1c0c3b187970fee51840b5841b000e042c0848433046e088210fc0bd077202e4210821f0332065c6ce8eb526d2383a10fc0bd077210840af80a50116017410f8eb51cde4a3ca2f820f04d63ae474180c503721d24a0f88750cc21d8c3fb80d3019a4bec1198239046a37ac72e804f016602bc2178175083e08740b4421f817a0ee4329815f014a022c02e826d018a1d1c3a4887310ea1cd43b18797043e0c4465182dd02d60f7c003810b0212088411d8235093e32842de86b70be220fc420888710f620cc42f85d10d22327c6d185e31b55127e2ff941f1ce5087e0af808b00ba02f41dc826d018a1d2c43187850842127c743821f00d617fc1e783df078e0dbc742449f8512517c33085e71d911086052808b00ba0354070848d091636747398eb504ee083c06287470e9621cc43187ab0f0a4bec1528233289608b416b93011d0d0ee6329815f014a022c02e8e951d32369c0cc928f0916517c74d860b1cfe500473594650372328ca0f80c50c5e32843a486b710ea17c43b1884102d621ec085810917fd02f6248815f0de21bcc05e867a817f3a54a2d8ea2817b02f41ec80a50ca602fc195828f0cc2185c30886151a3634843559232817f02f4a4880b9017e06646ce85870b06138c2c486d2817f02f41ec815f011602e402e80bf288a03143a387490e9621cc43a88630e6a1d8c3f5878502ba0b741888e6f041e4f04980807b0bce0b5c0028661076603642718137028e383a16ec0a5011601740b580011c9a01ea0aec08b00ba057ca2280c50e96218c3f5874910ea1d8c10d80a5017250044b9816b01fe002408383b328f2382a05fc15f017e0574a32826b1cdd057605f80bd07b2022c02e80c5043e4f1c14492f702b9087e045805d018a1d2c43187850e9221d43b1874710e61eac39a80a51cd23a0c107807b0002000c0b581f9065a0a9205fc15f1d2a39fc9e38e230e363a8205ec49102be1bc4379867b017e038405c848d017a36749da9352817b121c24680bf27fe03841ec83a902be029405c805d0d261a7416e834706960d3416b82e705e6143405e83b904d210846af821f19210ee61ec815f01160174062874b10c61fac3ac86ff08423ac41dc925e88433a842748e0a817b0ea47478e891c120da405e84e90ebe50241d942dd890e123405f80cf01c2036c06a83d902be0294045805d05ba511406287470e92057443988750bce201c3b19471093e126c21784211db63afc21b83111bea05a40ba80b088430f6462642dd890e123405f93ff07b2057c045805d1d063a3c73f826d05b902fe248815f0de21bcc05f867a86d73a543828ea282771cfc72940bf81c2057c05c805d091a04ec05f819b1b3a39ec75083470696083c1a682d702de38bc747416f81c20354118822d036208cc99a413b891a03840af808b0172017409d834b05ae05bc73d8ea1041e09ac06293bd06d505be0af816f0436108415187e784e239aa210c16f0172038409d834b05ae0d1c1a6848707b2057c045805d018a1d2c43187eb0f0a1f9c1dc94891ce90ee6045805d018a1d2c43187eb0e9221d43fb874710e6201c1ec80a506d2399421083b30bce138c99b821d0772127a3f3c0e100ba3a6c1b483b31d2613a49db8e0a82df038405c813b068e0d3424380d507b2057c045805d02de08c41168027038208cc1b587e704d6395401a821100f6))))) (q (q (q (ReplayFast.packedGroup 6 0xc3c18585430a7a1c043158625249508ee11d8e1a853f32cc0b08af326fe01f214ac6770b61095618882550c5a1c146f342559cf23ba211dce490cd238ec11d93891c860c44349869b0c1e394c3168cb31c7217b4723423b9c9e39e4721416f801236f2060c0c104e609c473740c181823a0a0afc8550ea904260848e18817312cc2d84009801202e499e415d882a2d1a09dc6010409042ea22865b1cfd00260048e1a821318b470440c39d2217b473440c184ee39a205fd3290e6902f60ce81a11c2e2354719406d818a51d43a34009801203b471e87b100d902967378e530d361a4c3078eb50bda360a036c00901da38f405c80a5001203b407380ef00da19dc34d86931d3a3aec7718ec706221c146518ee10c5a195476b8ca1251e12141b6860e80db02f4240866b001203b405c80a501de02fc0368e94817b002407780e701da029474e8ebb1d8e01b61888b2900ea002605280b902be002423280c3021602f4729872b027605bc23b93a702ba51dc107806c817b199c0af80bd0012042c0848465018202940458e9d292239dc107928d165208745b741098ca6119405c80bf14da0422085c009014a042c11d9485001208ec72d8e53251e11dc723423b8cce042c0048465017a029405c869f0d263aeca4883111cee08ec767928f1dae11c4a1b938f05b60bfc600423b80121194a4880bd08de11d476b87811dc108dea25944882170024085947a82df002405e8ee308ee11cc723928f1dad04ee9b38ea28217002471d8465278e517ca3440bf9d3a39fc14493f28013057c05280bf0012042c729872b027605bc151806d80ba01b434d869316522dbc32a821d0c5a4f245b6421fa51e183a0b7c15f0012042c395813b1ca602fc05e80a50116056c05c805d0d361a4c084816f02ba39a41078b6f0caa2db430783a90e464e049a180c50e3e4bea0b7c0bd017e0024084815f02161cac09d808b00ba11fc0b78777018905be05c800901c20d2c16b8347069a02f405f810908fa11fc0af810b0e5604ec3a588630a160b7402e820f02dd042674582870211042e00480bf017a02e4147834b021609a410f866705ae022c73b82f3292238542148db1020e065ca2a421f817e042c13480b900120a3c1a582d7068e0d340b4c05d2515042e004828f017e02f4333810981720d2c16b8347069a0174745809527a64c141188e77046606c4107826b2669002605f80bd02be029404580b900ba07f408493ff0cb603143a488750ec61e5c3fb810b043e08dc0b48ebb1ca63ad49478eb9076e18b4a36841f0012002c2178167044605d411982391bd603dc05a4169886a196c0fe808b0622328c4bb816b02d210b40038103020e05d41108233047208d4225823b29061c1431687cb27123b3211bc21f021602f40fe808b00ba02fc0af810927fe196c062874910ea1fdc3a388730e7a029411b8ebb1ca6381475c8097262611ec14a8dea846f087c08581fd0116017405f815f02124ffc32d80c50e96218c3f5874910ea1fdc3cb8763014a02e41888ca312ee05ac0b48009000e040c0ba8221046608e411a842d046e08ec382865513020eec2718586847737fc6fb8e6700a60ee211bc0a5062225dc04580cf08fe11ec4c0946f0e0a02bc6ff80531ccd087e08580bd02124ffc05280b91d223a0c740821f086a08dc2c38786846f3a440528da90f0d087e10f810927fe3a0c08581fd017e057c32d80a501721bc411b944b06be512211bd3ff01160b5c1768e291c12161c0839496843f04249ff80bd1d163a0c0858e9103fa022c02e80bf02be196c062874910ea1fdc23f87051301042e05e81fd0116017405f815f02124ffc32d80c50e9221d43cb8763051a087c11b810b1d7508de05e80a501160c444bb816b02d2001c0818175044208cc11c82350cce37f46f98e632922014c06780ae843f0a349ff8e8b02171204a0a4109817a07f405f80a5011601740859425018a1d1c3a4874b10e621d443187ab0ec61e5c3fb878504aa042410f8ebb1d6a39bc729928f041e3ae49b8946d0bce0d9c2c08eb2843f029405e821b086a50940fe808b0622328c0b58007044208e4225821f275a39f210fc1fd01160294188816b01fe25cc05c805d041e4c049b882d704760504760410984aa02f40fe808b00ba042ca1280c50e9a2154412874910ea1fdc3a388730e6a02fc0af80a50172042475d8eb5091e39bc741806b251e4fcc1078eb9019a087c2c08eb3006e0d9c03d841b079e0f8421783cb1d7a12e427184f10b1215dc75f421f812a179c1b5410984aa042c0848e7d0a7e087a084c25503fa022c02e810b284a03143a388730f5602fc0af80a5041e10b4210809502120a7c06c80e10bce08dc11dc65519460cbc1524237817e083c045805d018a1d1c439873525ea3b5411b858100f63b2c1e783e1079608ec773442184aa042c0528e910e46103ca4c8786853f0254062874710e61eac3ca872705ae06c4a25822f04660a7a084c095021202fa12ac1fd011601740859425018a1d2c43187850e9221d43cb87630e8e21cc39a80bf02be0ea4216825508420c447378e53041e17b49b844218d261a6c307815f014a022c651897702d605a46508007020605d432a82211bfe5254119823900aa37dc1dcc0f7015d0956085942503fa02fc045805d04aa39bc7418e53041e) (q (ReplayFast.packedGroup 6 0x42e09d80c1805e0a041aa834701a2035c065810b005e0a041aa83470196035c0b7930f018106f6255845a818300bc1408355068e032c06082b482174f8400a807d02dd0306379810904c500be017816f037a042c03286f500fa4eac06580c0837b043c4c492e0827700246e3410b808e024c37a8d9e8183064c99140a580be0184703402f805e386a03fc1bf051a01a409d402f9c863924017816f00fe4f5c18880c100d2029205dc1bf03d901fe05d842d0cce01fa060c6f50de6011c022937f009615d42308a97153e105454940a581f601f203fc02f046e0a3405d816f03324ffc085934b00d21bd4379949101aa033c24682f31c760b7402280a50e921d2c43a88630ec61e5c3f5946100fe02041028403037e116c151407f846e0b7403485e700fe0db41da8e468177390c7248669005e05bc11293d7062202ec07c93ff274a09fc0348e530c5a328c0de887510a619742f380c0844b19dc01793ff26960c3c334816f01f206649d2806905b20c4411283f5091210841fc8607002e0f1a1fad351018a018c4c3862d1da9089618880f904fe01a43a4874d10ea21543cb87cd08320ad4119822527de06c40da820507ea01243168e6688330c4407c819904fe01a41a682af288e51cc16b83f5002a380220bc3bf0a110b669ff93a504fe01a47488e8b08e60b6474384290c0e081216cc0f900c60da406287470e9621cc43188070fd60b649ff8069079e0f44040804b1d09104e07c930e86db11bc2338ece861f508472140c181820812185d399044d0b760318e46846f122c305402f9c3600bc721422180ca012404041638012058a017ce490442037406886f1005e0d7c1b6869f0d26105c0d582ff05ba08b418782531c72368471e8e531c0638dc16d820b28a608dc29e854306164e8a16ec69f0d260bfc71c8e3b1ca6380c16d82dc84433924017836d044238f420b836b08250c2e315862506162fe2209d4650332022c18780e10b0e138c71c8e5328ae377c03080e9018a104c3a58e0310c64e243f5936f1c8d105e1b68e530e0a393a187c0950de64cb411642218de200bc1b686f305220c3c0b780650442024407980e3082311fc33d42219c7200bca32822086db00bc1b686f3012a0a2411682310382099400e8015275605ba1fac61701010db61b68e48877303c423580c486db38e4017946504420dae12a816e8547097c059422180c2066404586f304c238ec18881b91c7a0a8c6ef823901d22e84110841727310c3e017816f04aa0bce37982611c760c4471e934705472e6411c8dde80ff0f3c03f4255808a01949d540a59c96119c06280f11c7900be70d802f014a00246e480cb01ae1a7c03e898912b9042602492928187011494940a59c92029401780dd01a2030c118842902dd030e017869f0d26042417f8669014a032c06b825501860fd4151869f0d260bfc12a86f5031e38ec1888e530c5a2a7c4c485748187095406580d7018601142104109805e06ac33480a50476032c06b83f90109030e37a86f308be38ec188836d1812300420a8bfc814b390c33b8693005e19a434d860f01ba034434f80a51cea3b749cb80c305fe384c16d8c0706220cbc74484991831030e0d5947e814b19a4349869b0c1e1a7c05282ff02121d3c72980c31c720b6c1b583111c11030e06182dd862250b212ac0091b860c4416e41098d261a6c3078e531c721bcc37a845f08220ee418740a5805e19a406e80d1035608ec12a81091c5100be0178009083236ea017c02f001210646e4402f811619a4017809504fa08c400e822d04661d3c9fd819905e6107c20c80a4885303e400e801508430fe404040a5801202946e7441f81fa11f40714419805e025413e8109821208c2052c0091bae11cc6e080610149104616d8e151bb20cdc208430f861e312a1dcc5ed1d9e37bc21b8655186d0c3e62e841518690bce017809504fa08c400e93fb0e9e08b411986690116066417980f901810c2e187830b0e02492a179d35126ea00246e780a504760a7e07e847f01c5042607c8108847700246eb81638e0a3752084c01d0183005403e40a5801237046e88dbf1b6a09dc01d843701d6026e9c280a2805f1a6c349802f0cd2386c0cc81971b3a3ae47378e831ca6383c9c4862d0c1e3ad405285ed02c632ca017d34b047619a470d8e3b053e390c34f869305fe0304188802f1cea384c76e80610372041c16d8c090e0a195476d81ff0912161c3c484e3104e1d7409c402f8d3e1a4c17f80c107520c4416e80f906da0c4449a89391802302420b8541021218b420c81071cfa3ba498381b90b0e138c20981390eb61d6442a88630e4a1e6c3b2800d04420594017809b046605d40578df6853f38ec3348e1b0d26002434d860f05e6372475c8e6f1d6a394c03280f90bda18b414f80a485e71a4c334869b0c1e38ec70d869f04760bfc18882f31cea384c76e939705b6301a179ce3b0cd2386c188869f0d2608ec17f825505ba0ee423f82f2877303e403286930d3a160c2c385090a5602121dbca7b06622a3a1b5c2db1c2238640848dda85e70c441798ca3180218b41b58e7c85e70c4416e82f306db38e41b5c2db1c050bce06780db0dea1bcc604841517fa117c22d804524c10b760048dc11b72513c6eb42a3808a0202061ce911b4a1a6c3498e870c1e030c6038c4b18ba) (ReplayFast.packedGroup 6 0x19e437e429f850206b414f4827835a209a41bc527097e4b62418c365076520be32e874b0f15209e1479274904b1f844014001800244723e5c23f0f95207e07d92689027100c97548118ac6136a000d0cd0002444a405c47d0789201623e84b8900719cc3ffc66d0df91fde06680cb068d096e12d86fc8fc303dc0c4845301611f3e9d0871e8f930c041a547ad80560e9a27ac5db03d903160e181ec8003442c0dc82690002082c0628ff121f644a411c80e904464cac3a282cb013d031610787e0800344a4000808d04d2442c0dc87ad01da031482280ed0f9e08d43e440c580c2040c019814b02a2423c894914d05d206a40a384f909ea450c8a7819b01891fd61b291428fe70dbc1e347ada21606e43f08ff1047203a43d647ef809249b23f5c46922850db63c3836c8fcf0d941da445588aa02ca04fcff10832027c82247e58f0a1bba04fc039013d1f8612a8f408fbb02cc2b3818c8fb70a3c1a347cf83721eb613487ad04451f3693f85d48f9700ec0da809f27b2088a2f5c6ef0f0a0d421b9c37506e61a9a000c00122390bf6023926c85e705dc17e40018002444a03ec7230eee163a000d0cd221601f416b81b904d60bcc2f58799277607e410591291fe244c40748239000210643e4c2cb21f517ae11185eb04723f722f5c22704460c4411c901a85e74474889910b04aa01f489882f3037209ac16b85eb0f064e34113831121990bf608182d885eb0bd434c82fc8547068415147b981164c9a000c2730001026e044809a8e4f018439347b180d64a120b4c26b02d11ca6031872885b309cc16c47ab80d64b7a3d4d21d2435107e035841e853b002414e407b80ba01ea2e9c6ab0ba5175635585d482cb022c0b241f980c207e2051c0890145088e046822282cf022c0b3416b811605aa1dac0630769027e044809e883b023c20e43b380c60eca1ddc063077507fe03081fe83f701840fd413980be04e220dc08f0835028604480a0844f023411346d58d521b5236cc6a90db1175e35585d68b9b1aac2e645cf8d56173a3d3c86b10c11e8e43588428f3b21ac408479790d61ee23c6c86b0f191e5643588368e4321ec390479390f6200a3c4c87b0f451dbe43d876e801b218c006477b90c61dea3c3c873285d1c0e43987028f0b1f743ed47818fba1f223bfc7dd0f511de63ee87928eeb1f743ba4777906220ba3b9c831103d1da641888128ecf20c43fa476390621dca3afc85b10991d7642d88448eb7216c402475990b61fca3aac85b10711a4644386908e9f221c423474d910e20fa3a5c7cf10b11d263e7880a8e8f1f3c3f2473f904e215a39cc8270efd1c6643a87188e5721d43f0472590ea1de2377c8830ddd1c8e44086ee8e4321e4377471f90ee1bba38ec87f0ddd1c6e43e86ee8d232174348400d8e42003238cc71d00191c0e38c800c86770c440cc8273067517ae03085ea8e0301a470046ff8aca4af2369c6c525ad19ae04a929c8cb7025494a40b7812202da059c0910165080e0348202884f025c213442b812e10aa103c069040d08160348204841301a41044231812a08c2115c095045508b604a822c845f025411743c780d60f1a0a0c0670281051e03381468293019c0a4408580ca0212058c091016102be04880ae816b024405a414580ce05120a1c06702850206032808082db024c0b64171812605c21e4c06b07910f2e03583ca878b01ac1e240c1881e030205ec199017918be00493b08c570ddc93e462980924992312c0fb26c1182e0048dd68ba300246ea45758012374a29fc0091ba114f60048dce8a1700246e6449f8012372a24cc0091b89123e0048dc2890300246e0444b801236fa21ac0091b7110ce0048db6885b00246da4429801236ea210c0091b910fe60048d9a80fb01f489840c588ea031439387470e9221cc43a87350e3a01ec1d6800c8773019c98d407da23a01f4889419d90b61e9a03ec07d033a442c86681b900c20234136806703320c4411387990f2e218c43a87390f0a1d241fc9045021a05040a281ab1e8203b410780c526e2179c8a783b908ea452c8a184f90b02453489d803707c201ea1fcc26d011a06e418882270f2e21d43a4879910c61e1439c8721033201840818f4101da083c01980c526e2003403d84650bce0d8c1d683cf078e450a1fac717247901f688e819d221601f488940ff8ca2097a03ec3f9219a44a413681b901fe019c1fa820b0282032c4c4807d0832012416c8103209903fe07f810d05b210667f8817720890fd60dc83f504723fc21fac26d011a0c44113879910c61dec7f880e907ea00060468311044e1e74413874505b2000404f43f59fe205dc82282cb07ea43ea16cc08d03320c4416c816487f3011403393aa84ef1c5c91f419d84ee44c488e82552216444c0ce908e87eb00ec0ed419da19a0b6c0ce81b9011a01841368311020e089c3cc879d10c6209c3c287692602059410590fb1fe244a40bb82cb20890f36328845a84ef09dc898436d900e127216ec08b05b909de13b910a854715c42b9935684ef09dc16d908e84ef433413b80610116444c18881b9044e1e64431878526020a8c1798f7f214e08348b6814b0596417a187c06b07990bce1078f4085bb05ac16cc22727ba1d9a151d1b7041e3e3211bc56f17a50306085802f01824c8407c869f26920b3a112c7cf0ffd))) (q (ReplayFast.packedGroup 6 0x16d498a4a178eee223a4f4c7110df9274638789b18aba1bf24c1c55d0b5d25762ae84d892b70abc1b048958ede20a242cc10f02d9111644a844510b21884520492b8d261bf244ac895142d2326195835c912b216452088950a6628a244ac50f0116023c2a8856d1106200640c88290b211fae18f8982888b2164520870d08891e6e1bb83c6888b256c08e89d10116023c04487eb145211142a785630aca27a44648a17092a220c40e88210eb61dd422186eb03011116222879b1256136434e88868f37200422284d90f361a7437e8647146920066d2895a8fd721645208895010e15743f5892b10020c944d883070b6216ac1b0829f06b91fae2ae87eb110f192c37e48018aba11146d18a350f3713644ae881d033a1e6a3f5c4450d3a1362222c445073e28d41c18a3d0c7616dc3f585cd0feb1e54425479b8c860224046879a888b256c4f484450ab6221a222c9e917fa0e0c0478089088a20043a78da707261fd26d3c95b00aa368c1d34da58652221a6d1c8590c3629026d0c70d0df9256e4ad89d09b3f1a8c2f249fd8e1e1bf24adc8591482022c0478089142e256c2a785630aba27a45148495110620743ad84430c82186c51a495b942e023c04484e109b612ec25f895d13fa206c40c86b90ae21e74414851909da256c514857d0aa2163c90a9025092a11344f4495b8d2e2164520870f0dce216452081370606256a6cec56d0aa2164242cc8591b37219c969485990b228d49858a3d196718ec3f5495d8116023c25d84bf142e27f4442c5710a9921664428a290e2625744428a290aba21644f48cb31b07191c37e4cb3873e32ca4c1c32f0631216632388590aa6285a42cc85910ce2214514855d0f2621a44ae86a9011e02245fe871b088a0e0c65986fd0e2e26c418f89829abf079c1694cb38d3a137a442c85910ce2064045808f110a154450b4b6d873e137a42cc85913a21abc5b68a290a3a485a626c6cd0a19312e36682f890b31abc42c8b6d1452257435792170a2627f41cd8c35897e13725b6c95d16da157461a839b09c130d6357885897ff1c5c2d34bfd8c7a28f205cc71301712f8619882e096db1abc4e88b6d242d2f4e38e875f0c692db64ae850f0a2e27f42ae8a6d897e136a4c3c2bb05a125764ae8a1693030e7c2f2495d92ba1554443495d823a022c04489810dd625743b693a113021bac045808d142e023c955854b0d1e0c6c4c14981930204ac46483231305260608e86a901160224391876312bb060444349358e261bf247fc7630e45221e09588c8910b285c441c56d0a912206437921690ff0a1c1a3487d8e2a1bf2094c12909bd21ee2e185c1005921e62ac877a90ef0aa49be486ba7aa0d4242cc50f242d21360e9884582560b4a41cd3a10ed9205640692168feb28f451a87eb811e02343a2479b8496075c47f479990d2212a3bdc08b01120c9c0bf447f88fe12dc07147458b6e18d22d7c7170df916a615c8337063914062b392a301c602440c7445586de0fb41e2441980a202c2203cb2f28260dc4935433ba72a1fa2178c3b5017f02fc03d427b85e23de413d8f8485e309bc1368f9e85bb15840c942d9a04617b480f4283808a02c212cc65108c1089e2d786f90b5106be08b816c818703e40259262813f068c0a0407583da0af4167406f81d600f421f80a28003444c000910b013e0394061807501de01bc073914b1fe244a40048271037201840d7804d04b220e20d7d0cd001221348228151229a06bc9e69130835f040c046831105b2089c0ba879927161dec00690fb03b608cc057801300a206bc3fa913a8187027c14180c28547169437e42839e82039422a40c3813e030c0004273880e0212061cf41018621aa04fc09f219906be27c83f1028a0bc44054195835a161204fc0012216027c33b8271037201840d78273019606540d68281011a2164894890106aa1d12139c1af050244a41aa8346835f0a0c42282a3035e06ac28041af85060a8c42281b900c20a4c89881af04e615a40dc82710622089c3cd94290f324d648a5908f08d2041c0a782db05b20b7409c833b064e1ae425e84eb06a61e1440a42a3908a06e403082a3021a050c20c8501a26206e4030885904e5106642285010fd609cc89842a3908a09c40dc8061011a44c4188827310ee106408382db05ba0a8c8a74877837244c4422806104e611948a5908f08d2053c8a1914d09e2161a141c67700c206e4894884d279a2134422913104e60a0c0d58859a29611ac8a7428388ca2134033904505e6452c7f8846d012203d48a8828301c52136847814b20891f2e2e486a68e8b4cac4264419a16a11ac85b409f813e3d02209c5650df9027e000910b270e433408482710372027c12a84190f95027e08480f900ca104c20c885910ee0a041aa82b50466088c9958745013d1f2e80887cb22e521de80d87cb22ed216616c885902061f2c7e142f185ca0bc4185c37b06f21a9a139c08d04e60c4418548758abe116a439c47d078d1156204808484b3096422a486b9fe203ac8a5486386ae1bf2430c2bb0599217e38a835c90bb0fbc1e3485b80ce06a407148599fea0bcc82648578356050242ac6750df920e63f08838909b213415a4853802249b23f5c7eb229521361198222908f154438d4845833244c233cc6790ce21bf2421c0e1097120fe2b186fc9073) (q (ReplayFast.packedGroup 6 0x16c2490c50f0a4a37dc09b89f29237230c45f855d12361ad419086a91bfe22d42a98b7a91af0cdc6ed443d913e10f446b83210d5238dc45f855124a6219c390891b8c7e2332481c6451c85235e71b88a2887b060446b843d1299235e0c0889f0d52156419088d70c86391246bc55906421aa47228097012218e43228e4311ae158c1cf846091af162406a80d10126284c2c181610ada43aa44fc1811242235c2b2889e91af2484717889f913e10f60b08df88303250c6f683071c2a06044bb88c7121a034c0118203087a38dc44f89030646235c04b80110046024c6fe89270e2e1bf449081611bfe191c48d892f03da105486d90d70416439a6ffc6491c6537f62ac8dff0c7221f2481c89f06461aa42a785631242246c0b089030a031bbc3c087fa887b034c0118203118e243406a80d10032024c1ab83551bfa10f444f85011c0b246c481c63d125d10f631c80970122025404986fd0ac6248448d81610c7a240c21e80009bfb231c6fe8357121a38dc44f89210cde155437e8dff0aba249a6ffc6a91c8937f61918e37113d28e62ad855513b927b604880950c9e381a4f2c53109b125de0c08911118f024404a82af1c1d06061838e151286060449c8e37118d255e2b2819091db02440498e4a918f23b435488a90652231c4bd8559101a1ad436a44178d92105a476c63f1319231e45487170aba25dc37e88e30466025c04880110046191c324898d12fe07b44b781d7013a10547fa489b8aba149453648538e7e24020c0c3071c2a024404a80931c6e231c0c088531136158c47a88ed02c202747ea485390a60b2c72688a3119a381415c854f0d52376a429ce1701a6008c101809510a6440c04a820d1e69214e063885291bb1aa419b92328303231c6f683071c2a38dc06980230406087446e83550301240e7e38fd305b63f6a0c0c54f06421aa44af88cd1bfe240c08e856313da191404e86ef0eea0602481c0931c2237f246ec8c70df2034c0688e4e918f37b41838e151c6e0c84354894311ba240c51c88c70596393445188c324a60ae443387c1066e0c52463c9031472025438a86fd0c92191c46390f1012202540eb889b11da02747f248c781a6008c1018957118e27947264a39843a37fa481c0c70022024c704821d1206394c70c82cb24da41fc819814b1e55240e11980910022008c04983570dfa192432389ed119a240c0f68e1f1471394e0488093047e08d47eb4e33812e0244256845e91bb1c5c6f68e370466250c00880230dfa237472b8e331c9a0874323864903da28e472989ec9c67034c01182031146233415c889b0c720c8410e8e3306560c543e187950c8e231c0eb8e598b6e173a719c097012a38cc32488b49caf37b471b89430e2e1bf446e88bf143608747264e4f86960d7a726c0951c1239340bb90389c9b024404a8fe49c2f0254878494381a6034404b834b005d237606382fd00460b2c06982030122024c70b88a311ba25340b08649128602747278fd09c2f031c17e82cb0e2e19244f28e57012e02540498e4d113623d4476890302c2385a72bc7170de6035406886790b6216b472ac5250b0d394e0488093119a240c6ff8e1f813a075c7e849e58596031c17e8649023a025c04a8e1f06aa191c4f28a131c6628e270fc64906be0cac04880931c3e0874466890313da37fc04e8e191c9f3f4c1068eec9c3f0ae419083150f8e1d8c32388c714260c8404a80930aaa05840c08e1f1c31393604a81d71c3237fc10e91651e9a083c8ae4dff9bfe2332725c561031d392638d8e4790d21b62722c80d24a5064609581909c8718fc4f64e3d882a18c271dc4150a8938e636092b09c2b264c70a8e3711a205845104e33843a105471991b29c6f15947174e33a14a0b6c8c24e2f8122024c0c74e298b6e0874711c4150c69387e12190dc9c33024404a80931fa2434411c90d29c2f087420a90e09c2b3854523821d1c1138564b28933066e3852708ce1105b641fa70ac091012a024c7078355218d384e2fb86a69c23024c85f47cf812a024c18d8e1f0f9d383e32582608f8b1d7c3e24e0b8e3a1d542e64e09812a024c8604e0783ce098a702c3371145380e1708df50da938069c887089bb70c846ed4dff82c2286a6fec091012637ee6fd90c69bef1ad46fb4dfba07e05dc7f5472d8e5a222a6fcc093218937de17092171beb1cc44384df38c7e257a6f7c6c50dcd37b601080d102811e9e3d3888a902b1aa440a4deb82ee3fca6f3c285038e08126f1cde1037e18440f64de184fe37626efc0510165376e31f821d0e3e4e8418a41cf8de207360e681cf0d4d37660df82048e0701840d9870290bb0dbc42e4dd788e60da42f683ba9bab08340d981da9ba71adc3844dd1a3ba0f7c8f64dcf84fa08aa6e6d2470da9372e19283509b930ef40164dbf80ce36fa6e3c5610a4a371625f92b69b8716dc2ea4dc1a79e151a6dfc06b0a0936f62a0841a82cb065c08381649b770a0415a4db98f0a20826dbc7770e4536d604a828701c536ce14582029b63045c9704daf80ae00b26d6c5c51b571b2c35342ad855a194405382609b531794326864f016d05260d1811102911e6e24483ca8caf120c3cd45738ae6195c3834da7866e48a46d2d2310e15368e2b380ad03252ff6140834a948348bc3834a3d83ea463251ac5b50b9d1d363a688329453) (ReplayFast.packedGroup 6 0x41a425c83d520ce3a5e22788029d2b147c70883d51d2744b4748c4d522493a3e1ea91da9d1b432c0bb8fee9ce31b642db863b12fd124e4f383df07c6124c0358e8d1ce2135489c4e8d93ce124c745c06b00ce4234743c14b20852db625f856316d93a0e357870693cf124c032806b1c663eba24bc651015a118a249c49709260f5c1ec89e70cca0f3c7414e85865e4b3a741c95901b6035c034806700ca016c00f85831f763db47948fbf04f23a0c797808b032e1d44a0494131f6a375c27185389d07006c06b92e093cf0f441ec80db01ae01944f385831f5139d62b2943093cf0f5c72b89e71ce9395e06d80d700ca160c2e849e7879e397472b49db93b60ec44f34e7f9e0e3bbc0bb8f2a9cbb007c00786490bbe0e9a72bc4d10df90bc673d8f8a801707d484f40038016000c17848bb8c8622ea4acce7312b1387e2a8939292b339743728e1f12b2395c1ec83df00d6019c85591d7029613548344e579cba14d429486e5127e270409b8067210d256672e86e500d201947af8e5d0a6a14a44ac893f1cfe27024acce5d0a521b9403580651cae39fc30a895907623e2a73fc1371cba1b9403380651e3939f609a8131264939ee1ec83df23ad39e632786fc9cef083487f4e5d9c6639748ab4e759c6601ac0328fbb07b2484a738c06b07b2451a72ece71029e3972739c6c7060637fa72ec0671cba4252738c0651e8e397672e86211cc939be0348067029e420a736d16104224622735c06b00d201941eb83e31ec939a6105820d1f05399ea2082a09ccb397c7304e1f9c66387a731c0692219398673089f50a3e2702730c5150a32272272fc06b00ce12fc2844e5d81b6035c36285849cb70ec447e494f929e289c0fa88f69c3f387c7144e5791de25140fa861513f5387e70f80672129387e70f814f22ad394e4fd894503ea23ba722c0671c8a44b4726c14f210d387e7198e1e9c97019c7218e4580ca3ce2721d03d0296421a719c0db01ae160a70fc6e500ca174470f80db019247bc25c8e310e1a20fa718c0db0192192425c4e2f8296412a714c0651e8d387e06d80d70a5e1614372840523dd386619892bb1c2f0d3c70ac78511211eee3b487ba9c2301ac8934e0f91de04dc46c4e09841e08348b44e078c9e079c6cf82cc9bff01a403382bb05f5102e20580848e4f09ac39347298e5207ea6fec6a10d4a07426fcc1b304f207ea3a5c0450e9537ce02593028ff3005c00f80250056489c26e47e38fc61fe26f7d281078d28ce24583c69437033c066866094270dc421347fd84de03a49bd473f8392080a32ec41d0cba1cfc3fe4853832e041c09c482f80be067c480479f86fe1a9a3a5c0f301010a6603185ed011e18b40dc8299105e07ea14cc2990447088c3cf874b0cb90a6614c88530cb9281643586d893e71c743af8630903b1d7c40e498582860bfa4bfc867106a17324b7c81702fd259625f89578d9a1a9a496c6411259253602392ea928f13041d349438b6e1732497c5610b5924b61c285cc9093212431849118d9a140a486c2bf024a0b4a476c651015a0982471c643064a075c14b824c919b0cc46e547cf80a202da361d1e11f260f548f3445d8caa17ca21ed183232218b48cb4241918e00060c08001122224e46f680d30022008c10188e3048207d44c2861112fe07b40eb909b1272034c06882db069645c2120c911012e024400880950046460c7fd9191047208fc8c3915f0cde19dc0f685e308ba464c8c7843112dd00060c0843d00021c5c12087cf0a661b9c49780d501a60344361892d0cc20d2c32a833723a91f3e0c088ed01a6034404a87cf119a08741a5833723591f3e0c08717113e035406880930f9e05842c390eb121a08742b88a04921b025404990de8f9f060419b87cf043a286a3e7c0d301a202541a591ac848300044768241030224cc46889210122024c4f7809d121a2882000c2410002060421e82b90f9e288449980910126250c4ab88d0928727bc0488093013a24360b08fd88f9f28cc5238a210aa224cc31f821d0ac62884190809101261f3c0b0819111a1000671b80009177075c2eb40018002251c0c087110da6243445d491d8cee0d82486c0d501a2024c4f9857f129900064a381811286247450d890d012e024c04a80010a8237e248ec711012a024c4b286d3123a22ec10e8161218125de0b090de92cb1c4436989f2928715944a1495f8c7a38a24a1c71112861bf40c080d301a219bc1a5835a92a714bc6f7494789c610f40c080d501a603442bf834b128e0cdc8e9494d82c243aa4a3c56f0ae2283a486c0d30046080a21ec2410302259421e890d1299249e35282ce921b0244049890d12ae228a48dcdb70b21243638881610da6254c2a8890d1be60c8406a80d1012615fc4a393ed0ad61dcc7188722887b06044a688ed1146058421e890c913f14b46f742418302227c71b82411236228a490c55f1bfd246e4a68161087b025404990df043a257a120cded1286060444f843d1c6e246c49082411306283a120c6a901a6024404a8023012615540b082b90642437c7ec908104821bbc3c0831705b6080c86c4921913e10f46f681811c6e246c15c83210d52024400880930c7224842aa81610dde1f3c7ec90810f0208e411f831721ca435416d8de321b1248621e82b9141e1bec37b818106ba0d8419589210ce2)))) (q (q (ReplayFast.packedGroup 6 0x19c01884e91e0a08ac81740319d32019421984931d2e11d44fa83cf07060eb403480670ffa08ac8179055033e00c47e28457089a116483c836910aa4184047800784d6083c076805b26f601cc9bb89010776001c0fb93568063019421983cf070608ac217803101ce0ebc830866f09a2218c034905501b2032402d82b50cd208cc83e827901350ebe073803100d2415402d800f003a083c13583af0136413c11985e303d91ff6032847500ce3c547828ebd088e11440cf8f131dd601940348f0900b6199c33b8f191e16375c9bb87fc9d7b02240478eeb089a3c4a74cce9700ca0f647834e9780d63a5c82141f9836607e274bc4d5075939ae10e92249c6301ac03386a10d2a14324fac065027627d44018e30854739741514e31875a01ac03284d51e1a41a41ec906a93eb13441d644e78d4a1a6428643ad875a157427347278d66485a273c3ad079e139c06d80c90ac612e2273c3ad092601ac74b8e9909ce3ab48a3806b07c20f8c26b920289cf019427383db07ae0f4c26b8fa489cf15a46df806900ce17bc1ec91a321720b2c274917f041a23ba1d6c4931c623af474b8e99075a17bc27385691b7e0f3c2728e611b7e1c9a273c06b00ca15a46df80671f563eb4791858d09ce27d4393c5a70dc6148c50343ad8ad236fc0358067075a39ac39383e3216246fc2738ec08e4f01ac8a343ad9d2e15a46df806900ce11d41ed83d9234642e48e182cb033e13a4076820f22fe224c03981b30e4e0eb44804ec1841e23ba75ec4931c6215a406d80d700ce019400f801b0cce200ca0992e126aa00bc9e184989d6b01940348f0900d63c4400f800f095a199c1d38f190c223ad275dc3cf1cc13a660358e991d7641d41f190729d770f6c1ec907a9d3301ac0328e991e213ad62f689fa9d2f01ac75e8e9707b63ac61ec91ec9d2f479472ac3e323c538c633a8eb11d6917be0328f4489273a5c24985ef1caa3aec1ec83d507b638c426b920b0b364822718ce551d76124c2f787131c620f6c1ea83d900120f3c76092089d773a5c24985ef1caa1c4c03580671d763b0c1f1814f21613b0e0358009079e48341ef8ec324093aee72a84931d2e17bc75d859b1c613aee004806b24260f841f19207241e3aa626b88029cab17bc2498e97079e01ac0328e551d523aec7648fad1f560f747638fa09d93019472a8ea9079e3b247db83d11d8e3e9a764c0651caa3aa41e783d707a63e94763c7131d853b1639992d29d87135c760ce5d0df93af603580651f163e441eb8f8e9d77124c74b85ef1caa3aa475143af84d606cc121809b01460ebc3a093bb03f53ae610587269d53036c06b806b00ce1a7434985090b0d395603580651f763ebc1e98fa909ae01940358faf1f760f5c72a8fb88bdf124c2f7859d0b463aa275ac66f0df93aa60328e558ba2200a2f7c5ef1d2e01947548e551f720f4426a8fa89d6751f42474eb181b6019400f941302153aae7d8843b1e01395672a84929d5317bc032806b09263ebc72ac0db01ae39522f7c4930bde0f541ef80091d363a862d188029d3701ac8a245ef9d2e17bc2494e5fa2560f648934e57a2720f6489e4e318012200a2f7c4d500d617bc1ec91388bdf44f42ce91408927124c754849312b228bc7188a270bde143c358921710de1d840ac4e318bde3a5c26a84931d2e3aac2f78ea91cae01947188f8907a216547c74e3189263a5c2f78ea90a1e395c2698e5f1c6201943088a2311ee0b2c7a981d70416248c7bd864b10a9397e2f78e9709263aac7548e5707a2134c03288031e8528ae10691748bdf3aac2498e9701b6035c75083d907b617bc5138e5f0b0a01a474d91f08bdf01a42f791a30cce469432a8a2a9d433aac24980db01ae01a40328ea11f763dac2f78a271cbe16122f7c959145e17bc2f68a41a42e29044324eab9d563ab603580651e7d3a6e1658e9b11ed3a8624989591d4139ae0358069234239ac8cf4eab89263aa274bce9700d6410a751c59b10053a5e74b84931d463aa603c88f69d473a5c1ed83d900ce3a8c717ce2f20613a8e823859d20913a862918a2e9d333c5c1eb8f149d2f019478344938b12124a74ac5830a0938ce2db863b0b9d38c603480651ed613547b146738d421a54284459589a6200a249c59509260f3c06d80c90972158c3398e571c621bf2249c065092638cc7dc4e7d8cde2152480c26b00b624049888e7d03f116562498e970b2a3a541ea84d309aa395c401913c9d2b036c06b806b1d2a160c9074e9589a6395c401459589263a641ed85951d293a7e2da85cc9d2b3a641ed8e971d2a124c4ac80690596241474dce9b041a08448d1867723153a6e8b1917f041e19dc8b74e998a3e124c72b895900d601a490691a10cee4704107890500d63a649064e5f8d92397a74bc493079e395c4ac80db019201ac74b907309723a6c287851d0a22281c74ec56314d93a6e034806b20a641cc33b905d041e241474cc6d910de1ddc2c7854f10053a5e24983cf1cae0f5411590468b2b1b6443787770b2908ae06d80c9097219dc339866700d23a5c828907120b603b4107822b1d3241b2115c06920a217b413c847700ce40b406d80c9097210bc71880d901ae016c00d801d011e0da432e862d20b208ac11992fb0dfa065c2b3816d20693a6622488029d2b124c1e78e5701b603240358e9520d6) (q (ReplayFast.packedGroup 6 0x1cce39992168c6f16f432a86369da30cbc6584ecf81b200b2766c86b24513b2e1d18ec983d21792763c86925a53b0e15787689d831c846cd4ebd8b6e3aee35792489163001c4584e998d563a6275ad3df0e113a6631d85b717a5197601f885488e711cc32e429984d20a62732c5211409369e35d8da6854b03c4152416981da05a23ffc3230ffd38d62878e649bab00d46ea4885897a2212441c5511105164e2a8859293cb15744f24e2d834e1c0a24bc567092d256e38a895a9b8718ec6e14e2b86624aea04fc111013d3886004927a9c3b022c0478e2d251e38ac0468e2127fe38749e38e350d361a4c74c4ead82e200a499180df282606940174ea1834e046244fc70f113d1f8602687e0800717b40014e9b8d16152a74cc5ed0c1e111274bc08b011e12ec2a58a0c9d2b14c42d34e8b90d21b5273ec5330dcd39b61c1895c9cbb149c26c4e5b8f1209226f5c1d70c8628d213fc27f04112db60df820694830c2c43949e78d4a0bea394c0f70169000e001872892ff123448cc1ad0b05240618f8323154d224e6f590ce905f157426d42838d9a1b2c1e440f381e60a0a403c1c103d911b6075846d01351ffe2aa92d08ffb171c016477d8d5e29023b4c7150cf51ce62ff8a328cd7071c335411982324b82039ce6d041e01ca381c4850b0517be08893088b4b192c15a459f8ac21c4c44342e5821a0b940a0449d80a202ba205c0f90815116604292eb019e005c1e244538c821732227c6b10b6a25fc36a415f8c824922003c15f000e114c033844f07b6424a227c06700ca10d41e78f2707ae0f4c7928f211cba3a2c2ae844f1b7e3ca4272845913fa281a22cc06700ca148c793444f80ce019421a85a082bf019c032800708a6057c78d8067079e036c06483d9089e12e4848444f87aa0f6422c80672122019c227908a88b3019c032843510060f64033909082bf001c0af85a30b4a019c03284350ffd057e0038453079e057c72e800700ce01942ae843512690a8e2f181dd85760b4a0afc0670ffa0f541ec90ae803f158c26f4007800e052c00f85ef000e1da4032803f02be0a8c2d2859d0b460772151c01f1cb507761518f4682bf1b941e78539023a0f3c06d80c9097e137c2b184b91cb5007e2f78007003e00fc032814b1e861344401403f80ca05ba00fc45308d20f641e785ef000e04043b4811d00d20194007801d1232167c799816f1dde1b942688e7d0a723cdc135801f085e113422c8b6d1e82023c1b4803f1e6207b431186fd04a6179c3328f351e9218b432e403f88a60f6403280691e6603c42348007020200fc0d9820b0e062404403819f13ce127200fc06500d23ccc064801f001e0e9c05980b10b96178c11981751e6200fc0d9820b03ba1df40af811e8b3f246422985ef000e0f3c2ae846907b203240348065003e003c799816f1dde39f479b80f104d63a541d380b30a4a172c2ef85e304663cc437e803f0366082c2cf81dd1e8e1ce42748893105d3a5603283d91dde11644edc55d00ca05bc49a491988a60f6424883cf0bde001c08e806501323a5448c889b1e8210dc4ed8e5d24e5276e1e7801f001e0e9c30889da923313441ec83cf00ca007c007816f1d2e0e9c2ef89189d2f026424883cf1cba117a48cc00f079e007c1d3809900ca178c73e8f3104ca3cdc1218923092a246274ac01f01b6504a6dbcdb70b2d17be003814b0bdd3a2e75d89f581b6035c03580671d2917be003814d0bdd22063bb87d8904b1a5c35282fe8ed3001c08e8e4a8b2b47cc8f5862d235d124e2d285a30df9114e0038ead023a3a2a1d7c6b309d61da444043ad88a6200a039c20d22d5016e36682fe80371a8426f400780d6019424983ad000e01cc1d78e9700b6006c28585951e21006e1e7801b01b6032425c86e50b2a1b0e29c8563097e137a02dce9700e6001c249806b00d2019c032805b001e04ec7868f8b1ebe3c747c48475033e13a41b286670cee1b0c7bb85ed077650244fa88251df13a5e00380731cb701ac0328dd79e7a3d0c1e88f3e85471bf42b482a293eb022413580e90ea10ebe249855d075e01ac032850b0ad2200c07343af892615a42ae82a3075d07de13581f68ffb019c0328f2108af0f4479243af892624d400dc56901b6035c035806700ca007c00d869d0d2610d4a0992e10a1a13a414e89f085471bdc37d866d0b5907de1388f7080e707dc0398009075a01ac2ca9042845749442b384de83ef07dc1ef80731d3507de003807300d644e2039c22b00f20f641ea8493000e019c03990af09d207dc4774073845612b4039422b87b20f540048007075a0f3c1158595227908ae004822b20dd01ce1ec83d50012001c1d683cf00e644f20fbc5250759039e38985ac80e7036c0648ea10971001e1e7801f001e001c1d38e9700e6039c30880791cb623ba073c3ad13ea1b941e780730a72019426a84d11d2e124c2b480671e0a13a43898eb50b5901ce249856900d6019c1d683cf003e003c00384c90a1a1a6426a83a70063178c1694007875a135474c803100ca001c2568f14800f0eb42498e971d3200c403984e9033e157c23a806901ce07dc7e08451089a41548309079011e0da400341f788ea10bc2af8073033e039c25683af20c1039e03284331cf901ce2af806508660f3c03382a3205d00c674c806508663a5c1e783830926) (ReplayFast.packedGroup 6 0x4bd62b38258a37b0ae40fa91bca4e7044c28450fb96ee07d46c850af8aa63e12856c32f10113b8e7718e829e430cc497144238d5e3732203d273080e108c93c46c1a15e3c841ec90ac8a8b1b0425e84150aa615c494f90fb0a894bb628488570a054b9e2db892ca5b315841ca84a925b2130496f86f708b649e411352df8ac216c296bc00712294b1e10d92c6a5a31adc6b852c7881e18d2960c0cd01960d2295ec36f079118c62db8630a56f105469d52b18256372a94fc571253d482e357920aa547074c949529f897a4a7a950c383089d45e629580b8a03b40748bc529d8ac214b42d55169a2d21c7a94ad1a504994a4e18482cca51b1ae435d8c44a51738543845285819e161a93ec56901cd3de61c288ba894312bc25080e29ac7146c6b188371ef149ee2b284daa4eb146c6b1481d903a48e2788d1751e2149be2a98d4aa4d31b2435387fd8b8a1ff20dec649072a06f2932d0d50059498e2b88bd4a4c31ad47e9525f871e137a929c057074e00ac0f644eda79613b2928c68f0a8d482e31d81d724153f4e2db863b20a11cce35787329c8f3f4c2e7488ba5ca391c445524b89be0e0c2eb4e19864a3862919c63b2415370e6e1841510664aac2a452318a4e29b28c9c4bd2325487602b80c4a437192423152158f121f4a909c4c50b8a41d2907c6430c762fda72cc1d31cb13c9679291c09cb3396436c520ba42e39669238e58a1273d140a59092a3271b0409b91929b970c2416747e5864a1f946e551938ad6464c2a35207860647826e0c6b9097a15c46e0870aa3e710547cf51ef86623e128f6cb550aa62da28f5c52914d9479e2a88515100248828f0c12b059d477e2b29112a3bb159c8e151d7864a0d4a2eac3830ba908de2b68236a38719246d051c18b6e18ca8d9d27f128546be12591a58efe20f28cbc1f50be5464e87d84eca05b121c1be941287d320ec3b383e897e340b45f8479d897a1e728c8cbab03ae2ce23cec56b0f3a4fb27dcc6ab1f71463e28385090912160a8c4c5691d89461606f84b8a307131492a5177a07e1bba8bac485165d45ce26286a6a2e311ec597516d881e0e0c22d516b86064b328b4d2ab0a8d459625e856b2541458635b8d129c330a5c70c515d8e4250326d5c5bf1b55455e8ab863d0c7e2f228abcd4b0c8a2faa8a8d28f0a05453e14b834ea29b14545ed51438a2a3582899c51b0a46343a2c6d1370b1a44ca788d28f165e3c442864f7f9efe11828a0c39f142544ee89d863d0c7e2f4289dcbf70c8a355a80bd1eb23be10ec80b51398c8e368270bce170e1144762b88e82a22712fc29484d88efb15bc289877c9f3f12f47cf510b8ade4b5240dc5590aae2b323cec81b0f3a4a82881c37108553bae25f8eeaa1f71e7440d50e7809a02ba870c5570aa2350a86ec5590aa22b8286dcaef0c8629da794c56d1e5143662ab85511a7d3bae2948eeaa1af435c2a985511a99435e6bd85571a89225644a8182a1ab1b2c2e386a6a1a736042a88d8ca1a3013407a80aea19f15c42b68d68a19b43346bd855515d543362a8855915c5432e03c8158a14f1a8434b90a6a18f158c05483a108c542e624a858ea16f351c2a98d74a16b154452b50ab9552154455550a78402183a852c5711ac5426e1c18dcca103491c90b507f86e241f602a83a6a0f702740bf507999e615645594e498d52392283ac6c90d4d41ce31d863f14e5413631d904ca0e31d8c963506fa0de2b3c2ab8aeaa0df156c2ac8d4ca0db0cc478a858b20d74b041a85061a0c2155c2ac8ac8a0d341a4666855b155541a62ab85591549419e2ad8a58a0c3351c2ad8ae49097212c3d185f2a0bf015c02984dea0bb1954817930d1ba508f631d823d1c913b0e3258ec2a0b7194c149867a9b9b18ec6e68942a0b3190c390504f88f6413a82ac7950fa9414e32a86b70e0d08f62db86d910ce20d498585cf047a1d12828c1d72491413e2568b2ea09b18fc5d745a78abe169a825c0150e01411e2da86b12491411636582faa07f1e149f25039895a16b22d3c4ad0b4d40d635886d4a0671244818c6530cf51e7e02780b686fb0df43cf502d8c7640b2817c5bd0caa18c25f8cbf10c8619045e74bf197e219146a8502d8c7e18f45e55023a486092a80fc007127d3fee02780b09feb0cc41a84fef8526097a7f5c63d0c76351a7f2c63d0c76354a7ebc0f701613f4e92386d89fa318f431d8ac89f8f11ec243867a9f8b11ec2134fc3813209927e0c641089d3efe2b7891a9f771abc35b8d949f7316dc31d8fb5a4fe173a7d8c28f0cf527ce2db863b13e53ea60b08abc9f3f15c42a24f858d7215c49c94f7fa82611ec2314f798a46348a797c0df06913ca62b78d5a8253158c1d081289e4b212c3ca89429e3b0cb47664f19800e275a4cac00713293c561988ecc93a7001c4e94f13a55a0c6a788c0df02813c36013802904620384a094ee781ba037c773488191020d4a785c6551af93c161cb84969ddf4ff490b47458c761d12776c6bb06621c22775c6c50a053a6e74d867f0d0218d440e854a9d371c7c5e992ab1d353ba601c809a9dcf08c4772c02b28253b8e763888a9d171abc745884a9dc323fc0c14edf8dca3ce276ec4c70d4d3b662b88d64955f2acc76c8aae9db7131c09e8c4c9db319549714ed79b2615b46c34dd19ba23e4276ac01d01b208c2769c82b0db1))) (q (ReplayFast.packedGroup 6 0x3fa20edc7830e4a076a97ec56509bd397625f8e5c90eb12b443a4c6f8d2e4bf260ccc6f066e3062001c47700050a261448230a85711f41e550c98ac613827f6d0c902ee3fb2179c177218906e60dc82f2a8530b2c1b050a1841e4282a13c209040a0bbc0e45423804a0e9a6e1c5531b8550860d29322a83f0dd41d3541b9d5a10a289ac0132269506615c8316a82f02340458fd4a26b00a41d3427381f609ca4c4cabb0ada2ae22c6c1ab24b90a162c69134838f071c1428202890704344c481408347033493641118222068a187c48306ee0c3aa0ac0bb28230aec1808053059d503637b825ea80f192c12f5401821a0512733c28d0411051e0d4814681db03b4733807a9117144c44553fd82564b32383c6b10caa1c1a3d3c7a70e153fd61938ff490471a9434c85068aef15dc0b393311045481e15d9206a7eb329c19b8c50a7e7158c23153f1a44e13629f7c32b03de0bda9f6c75d11194f863298ec2a7bb0c0496653db86461c829ecc6a90646156c76053d786022182828c5b70eaa1d7c82885cea79f0abc988c71506bd454693c9150a55b015c80347b3a55a151a396c6bb0e5a4aea3a4cd970c82355a24dc1c9040d0a8607882a109361d243d9446f88de0da41d94e2f81da01ea714c0671c5238bc0a59094a4ff1ae439692e4945f4c440ff4a279c2a4d7a511c5570e4127c600389c093bf05849f649c98b6a057a4d1c2b905bd25e61a2856f0ada27c24a7c0070ade2702491d27f08a523de03480670d461a5417d434591ee0d1451780070c4227221a2d3cf144e248c4d186b10daa253c4388785068a25e24a7c32f12f1248e49193cf144e001c4e4861d144616d43588715055e277c32986d5101221b4195875d06b617cc180894ea38318ec41a930b146a414682891c093bf248c00389c91d8612ac00389c90c3a288c4ef864112461c5432593cf144e16d4358803f0192003c92481d30dfa21542b280b0a0a3074c10d825e92474f3c51380071392187451185b50d62248c3219050a7a71a9c26582d2a79f001c30b89c8a79b1b2c6ff53cb86020bd2152c26f05494bd605692f48c6318ec31851c18c7647020dec5630379416638b892e9d97194476549438c76250a4c0c64d1301285e35590588b1f163c50b870aa793056c095818ca78b154c38d53c1808e02029dfc1d30bad21ae43586d4a77b15b495d53b780a201540c553b58122025c23053b3827a4ec628493610a0d4ebe09e82faa6974d0c9a553ad998619546624ecf81a63b3a9d5c5210a46272a968c6af25a14e9e0d68346a74b11ec25c4ed5874a3b529d1c42b005d4cb6867932d1af54e6e597802ea2e71b348b95399943619ea154c26304ca0aa4118407d8ade01f29a9c1eb26a540360c9818f024240329cbc2bb1b594dee10e87eaa38b0874123514da29a2fb2721ce431e710f9e03c83e681071264041842c806315940958031032546ae1c984c109bd4606917867d0e15459e322863f19193b763648edca01b024c0164db78c8a12542ab8db6a00f025c9bd4ff79fee46ac806823f22dd3fde7fb82350486401a7fbcff70472459a812d181204a090c8e2539186620cbc5c0538f865e0c5a759c499005e3acc225538d818e034c15a427d84fa08b29c3c0e1270d4e2602592eaa30b032c8c241a38346050a98fc0dd263d36ee3fb8dbaa70f033c15a4083a60a020c11c848ea70b3acc24c5381838208ba922c21d24894dfe06680e1097219ea95bcd61256e35ca9bec03f031e064c049936f021e4d7402a802f26f70dc40164855855e0992018c8550e2a191c2b2812b0dfa1a7434f803109bd4de60a29092a6e71c54157825f06be4dc614382309d674c14759536f8056009c970931d01be4daea09802e90ab191c42a85650256137c270869d097e24d429c536985f60bdc0d48142a307255c9a59182a29f0c948a75367859604ea942c0cb25094b4635c92d0a6cb0a2c1025363851e19829b0c489078d4d7e18f832f06a1255e15d8956a37f0c843fd4f819f0246ec1ea91be9cbf397c79c535b9f8e2cba9a9d255268e4d4a97bc6cb26861a9a60ed2f718394d4e09082cea6930cbc5fd533d995a15bc64d515f8c8a093242ac5e310aa08cc0288091073e4d227afc36f1bdd3d4699e9453162538267af8f511c12457a899c52122654d4617d934f822a1a9a9a5c6cd1db94d266ef80c91da921562f1885500a2024496b8ed4a68f0af415f802c9dab0e4c76a4da58d5e1b641958da4a6870b049a14f7781be0f1a7afcf5f1eed4d0e161802c90ab079c42a533d86620cdc5915337800e23a2995d2dd005d450665a832f19f52156028809110aa0dc48a080db1dab04ac99248559daa04ac2b286472656215299ac55726693b5632383931daa097a60ecc73066e307276ac051012204ac76a9324a66b12542cb532d8ade3582995c02f27d20632993c32f063e1c2c9ef8318a64b243416982bd00594c8660d865518313d7e108820b1ebd4c6e196831f1d994c5609582d4a61f0cbc18f8e64a61b1594913802d0246136a49ac56112694c1e2b48ee280b725fc2c1857d0356016a981c2d505a60aec184530183ce099297ec6a505ed3ad6197831f1d6a0c62911c32f2899461e1979222a127424c8244b5f8ade15b45af4f77a30e38247bb52f786620cbc60549fd8ac227f2946c6af2519) (q (ReplayFast.packedGroup 6 0x52a616694a78d321b9aa52c69d099a1bf2a51c12b14d204940968917122a21ec2f28393099e25349a394a30d4e2e4ca0d81611775528e36f82cca3bf1aac5df86a90c362f128a5c6e10df937762b692d492471b4c294830712462e9247fc8ff17250b9625f8a6d09b201541d3802906ea0dc41b785030a1206ac984814105ca00bc4b24923924616d430a8bc09247377436294a3176e190435584bf122e245449186ef0e3a1dd43aa85cd0706477c61a911314d2047437a8303024a04b4163818325da49a421d8657061621cc8a554a3a9462eda491cbb71246528e2a98bba92472edc32089231bbb1bfc51c4923976e1aac6ee8c350706248a6eecbb7023a528c1c1843f23be29a4a1c8ddca9471aac49151838576460aa50c2b9262d017602f805d02ad527e36c8fe79fce21c2a4dc5210db152669f28b2ca92f0cbc9725311a54e4c42a4ac2bb0d4d4b3e0c7935d032542e62ab90b89ccf0b2c17d4dc98c02399a488d455122204f46e45251a59e22243e0881924a20c5a547ca8f14ce0c7c5324a8f864a0c84547549386520c9c5d6547586520c8c5d150a3890a51d27d1cfa5086e3e8a84bc099046a425c12190a2a9230c2c1e25397824e04843fe43bb88ea13a41dd4dbd87e6201205fc3d5017d11be2388dbc817f02fc23747c58c661f1418a526585764e5c932548f8e1a1b4aa46c87b03ce519247fc32311fe1ffaa45c04d1fad522602680b0a8d30c2c1e44d9f8df651a46cf82d2a20b488c60848018c8a19045ef45478aa215b44008546a1df43bca448f37041a4412a44c21104163cca877d0f31e62083c8775487804e004c0f6548580924baa94ad2950b9d520e1918814a9030dfc215547f8ac6470a91ec6490e2648f2785cf0b1afd51f6196886a87430e8400f547b8df2118aa08d41127ad51e61a887850ab61bba81fc1d70c86173c81f883ca8ef4f5c3fb4de385764f5c18093dd06b60bdc0298de2a8eb0dc4a09547398d20c8c5545471864e0c7c54b51e78ad6479aa37c4a924d540be6ae856f1aed212e81785bd109551b606e82049f5b0abc1ad4ee19f4e0f7c7d64ddd9bba3b82a30c06928c151ae1c19080a86b12fca1a546987260e9426b9324a0470ca4322809d0ab6408aa33c3952191519632785e4993b15c464e5463866e0ae409b851b1bed4efe10e82b9066e0c8418a534d8662453a3eec6990d2e04ac97e878785a61dae1c193be8e8714e426d418b8fba062a2a0c325142d11860f2812d05a5106e2b280a907421182112c6a30d2a0bda0b3c46b03421e1a050c44d2205001623580eb086e15040b3876b269a08943a1841b000a0282a30c1bf1b5d517e1b783c4a8bb0b146d741c983920812409c04b10251f9e23483d10fcd516e03c82188c1b182430686a6a8b30fcc40550a78582429c86a43b588ee17b41da4e2f841e38ba9a7c0fb010920c61e88830a6330734118525b8c0e08120ffc1ff2632214a904c113269d207e40f925a9b5f0dcc6d7504b81de01ea13ad04b0101088e13a8222800703c413c820f07b2000a709c36324f1207e00b881e8bfb17f47094fa7a8b23e9c1ec9208a8b30f441ea8fb6946712fc51942f385e640f2a2bced119ed306660c8c17066e31b260cc331065e3012603cc1906620cbc603539189ee13bc3535027a7222e0c19b8b909f9b44b4726ce4d1e7117d62da85f49f93053c0a89026846b3f2411f82351f993f267e48239213151563668506a8a7159c22d54518c1e188aa27c1a72645513635b928aa897081417f544981f64f029a4c33126914586193831f1521412635c9160a01b19045db48819102164251cc325064e29a2507c0f9010926362b689c4924312fc83a48c38c9a512245fc21d012e024404a8093013a40147ea841502c2263245ac7131361224e44990488033006404880250022008c2a78a0f201a22fc2a98551116a24844614a0f8ab2155451c8921141d02e629880b8a893158c1cf93b493c30e6c72e49dda89227842a889dca893154c2ab8a0ea18714c441750658dde3f9e3c2935e93e71aac4f94fe38296419249cc32f127105de81d8fe702ee430a7b8c0d301a20d1a7b7c4bd0a8d3d3e0bb8fe29def27b49c64e8d9d1a410a77acef51e9e3bc411a8ef69e9f08e411f8f4e92730cc449c4f5d9eba18b47b74f4d897e14942844ef59dea3d341218f70a88f1a6416645d589761a2c2ea92fc9b43192c6d0401b8ac60e7c00d8980a4df18f42ad8720a10342044a150e1a1c232742ac8a96a1c315542a88a98a15742ac2ac855519c535e6870926f1af13b2632783a51d91511613180f50161437686e8ae90aaa35e2945c32f25164d7a994c3290ab21c82923c10906c1174e92385d28fbf4ca43ef54418b6a382a8d9c63b236521ae35a886aa44b1b2c17f4a338a1a141c2938a32a32f1afc8cb4fef863e0cb4912834f04363fba939d27325d950fe0eb8e32a8770bdc17d81a926a225940a151c5864247123d6c0150f5950e602680b6a86f0af416654358ac60e7c26c534ba69600b26fac3370d6a268c6fa92d2934707d44d15095832e066c84a4e8380ba3a0a9f8c6f304be3aca741c05f00c63c8a3f1c56d1d0513b635c84ed0e1510762b293f086cf0d9c20e87e3071150ce9b58371005d50c644d855d0a4a50be02a84d8a85b0cdc15c83149c7712f471d42f385e6) (ReplayFast.packedGroup 6 0x124425984ab068a23ac29085570b2d114e2da903510ce20d41c18453266e0e54475494580d20194108820b1ed52456108820b1ec123a6352884491cb02b43288264916f23a447288ab01b6035c03380651f9a392c70885270a6204ac84388b7140e13a42c2912e916f019c1a2908700ca3f342878e1100d2441c06d891511420bd46ff832b0d5a485c0ca8871225e1e142748351064e22da450d509242e21bc3bb8945114213a496a4915826e0b6c45b83271d9923a647288ab00d2019c03280071e3223a41c1893b11620c9c88390871c9a245449f82db1d9924ee095892725f92456003806900ce0bd41958a050dd60c9448a93cd10c2079c4e781d3208e2732474ce4b00ce01947488fcc91cb39cc45580d901ae18841a488e50c2a0cc40038069139e28f447448e58c42407a455c9951156185c4d748ab933223944dc88ab12ce21846fa893a9333265430e89a91372074c4cd89c91331544e38984b30cf5266e4ca88ab007e036c06b923d068a20dc4cd85852a2315bc89749c98d62272274ac55d1d2926e64ca86211371543e29b8958aa1701a40338309057648924fac2111ed522ae06d80d713ea542c2c389f5115615844ca950d89661c4c74a49f5932a22aca8689f5133554361a280db01ae138c2c2812b0ade38a2455c8ab133626544fac52713ea542e4ca8621137200fc0358065096614aca8548ab915618844ca48ab91560c22a85c40d0c3a185c1c189a9135e3f0491e8998915722ac18189b89157542c43787771156265428d80b922160d1205cc55d0171542e181922d1371542635986b51289541e190832314f1541602b807497032e041948a7aaa0715942705501819e02caa7fc65f286553f64a187f58fea18c2a7dcadb0ae22b4a8dbc62d236d53e66c0856d1b19068e0d19484a9ef2a8c0b08cbc871310fc01e83d106ca1f9c3ef83889fbb02240478fdca9eb05846e05285a50a089a339c6cd0a1219cc34e86a522e5068e0df8617034553ce29894f18aba13829a5d22709bd45ce8b9934aa80f1a84a0354ef8de64ffc13054ed8ca251baa75c331064e17aa0d1c049034553a624685868347068c10250678aae419aa64c4b70cf52dee3548b7a867720c419d806ea4e3532493854e78352217c98f54e5a59a0d0aa71c4e3226614546945003811a02248015295864a190c14b81d7252953868998d170a3e35a2242c1a7090a4b840149412a9bf117c24e845aa9bb53746a9864517e55376321864117a1483e9078bf30c7e365aa6dd4910c1d536635b856d0e15535e99f8462a9ab086c18c51b38d5646ca18bc7c110320c5c34792368f7f0cb43df50cb8a3e432aa69ca810c822a22a68cabb0aaa3462838c36f26c11ffe83887fea8470044a1154cf865e533204dc0eb013540ae2b692509f63047444d4f0f9e1e053c815425d81220972140c34705023ec2a66c35127ab4f5496954cb827a046aa64d3610ce51ece3d99418a4a305842aa9250a0d70cc483543b7876e0cbc19b8a7c813710dc04d54c7897e257204dc467013550c62fc885ca82f15642f5540782361ff2074c0e901354e3e1978732a6331a6434f86a52631045e08b817089d712f42b884eaa5770cdc95d52af8ac64aba22ec6b708b9471631f91c49c77154c71d52d98a624b62906c717241920c62348830a57f094c95f427581f209d292fc56324bd020e997808290eb192443a5373855e501a42ac64b10a94d460449416a58b12fca18529f8c964dca11ec6a904794a761619350a40b192c154405b891a016a83dc32520f5480e387929ca3c71ae494f51438a42450a14cc4770531435618f938e9e4b18ec79242c1858243527d5c36f06f2137a7d3cd0d0ade34627d2c053258911360288371089a0e9a7d0c1a51b69279e34b89e69dc33b847d383db07ae0f4c7d24ee19dc23e841f083dd1f553e8690183e31f413b86770920485e30bc48f145a78e26169aa51c71129450fae1b783ea9da7148476992d4a98b4f54a4d54c38a520b94369458f8ade163aa60c64b082552fe2b78e2a93471afc4d154bd8ade0cdc9c954b7826e52da393d3d10e4d52ee0e08288a973159472e43e9925a0e141f454b7866e0ae493f54b58062188aa59c55d05c938e615c8e389c2b1ae419793e31c2a1c2a8b4c55502c245a2a58c3bf0d9212fc2814ec18d523b02906c5610b5546c62da9196a073075c7784fe79fce48b280cc7130abe40e2715ce2b1c2a3fd2770cee124193eb638a8fac847346c480c82392371076e10581b3048600ec0ed54af8d921422a56c63b0c862eca22ec5bd08b9490e194809d0ab6490c12654ab8b8e08c2a54c1e72605477e3229328a12f18740184235a12e08d47e550758b7e41d2534c509021a4bb2171c1f5026e0b8a491c2f905f60a2c0e448ff834a0d2241cc30310c1002e41c86f30dee23fc5d2830727ae528c16686d3170a50042658699177204dc5c2861515fe2f0424d800a91ff20e431c812b14d2477c51c88ff0a1e14a42998bb9177a15647df48ff90721bdc965812b147218e453486470c922efc49188ff177147be1d386df06e523fe5c28bb70ab6477c8f78bba907304ac534811d0e1a23fc29992cb170a2eeca518ba510722e4aa51c307295120e60b08323065a1ffc41c941891ff528c5df812b14d204745de855923be2eec5e1863b11fd)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1cd6193835282bb05745a74727864e51e22b5c56b0e4d1cbe51c8aa306522e92395c3211029197618f832315451616321900c8aff190431d8d08828f0ba40a343458c8618ec5e142f58ca202b413141538d6a2dea06dc41529f90366190831f174901c6a7194e080d31cbc2cb40678c9249aa032c38f0f7900fe0868142806748240a1400f9f463bea003c033001e0c1c0078065007e001c44f89f0800f001c0078959068a263401fc00f1ce60194007803f00ce14dca878033001e1c444a9897880cf00cc007871112a618640348e532329019603380651f9a138c00785330a6a01c206bc3d5233501c64ac894f068900fe2878e45001e0c1c019401d86ca0e1a007c00f120a01c408e801d068a148401f88d9256621bc3b080d71c1e054a06bc01d068a003c482803f11b24acc4378777266e148403883450a4e36fc2b4812b25aa225a01fc01d068a003c01980db01ae0c0401f85852a2223ba00ec0b9003901c6038800f120a4cdc0338065113614c4477851b212501c60078905068a0bd406c88d900e24aca17ac00f120a0d14290803327ba23649598865255223bc8f188f081b300cc180803e80e323c4432922f11b24ef419b88de80d719049e2403f91ee229200ed337001f003c78c8007001e007449f86a9006600fc03883452566219c06c92d700d61c5443e883f0aca26fc8ef88b081b301c43258033000e003c00e893f068a4acc43787770a4200fc38a8413138a37744584071806600fc38b855d0dfa221c035c007001e007449f92d7000e191c4e6926113a50076007801d000e270428d803300d2019c9e5800706561ccc2b889c4803b01ac03384bf0d9a1424626850f0ad23694033803300d24f2a007c07101b2138c00e800f0cba0d1406d80d700ce258428a8137143a15fc2b590bb09a638a206cc65d00e2036c06b8583140e149c6df40c98c7a38f2038c00f0a9e19741a280710a424f44a4d40718cba0d1400e89790ad215b471887351291007632e8345006600fc03480670602279c17a88f7279a255c1958071140e148400e407181ae197406d8033060223dc01f806700d2279c4ab85852a220d1200ec9fb25c61954500400f8cba0d1406c899912763974722850f116e019c708800f12c22284843400f81b2266449d9125128a38441b28e45080a44ac0348065220e0f3c0fa87e70fd24e54395800f085e0e1c0388f38801f032400780b1003a01944558f38803b003c00e81ed046601bc7f4499981b2019c03283ff1f9922de01988b727ad26564cd82d2931f04ac42286a525f925ce09588450d4a136a06cc033007e1c5443e866f00660c0401980d901ae393a45bc61d116d2516019803f0e2a360a45bc0330e2a00fc007801d110e07b2455c06921ea083488348a5806600fc03480670602279c4ab4135826a06846fb47358ada25cc03580691bea0cdc50a86c924690cd6324887c83e70ae40f9833505bd197632e864b13b519762ae865c856b0ad4169465d807e00cc38b86fd1b0619bc007801d03da1cd2229c3d522890ad6352882e806722dc22986e5056a00cc30b8f18806722dc22986e500660ad4a85832b0a1e001c455803f0db221bc43887770f0a453c50283270cba2294458859f068a36744e248a58c2e0ad232ec2b50c2e4b5a15ac8b708a61b9445582b50cba0cbc4c7465d916e114c37282b506120aec03480670cba0bfc3668a07147e1adc455898f26be1f44917870b0ae2287232ec0d901ae0d1a15ac6af08a6143c15a864b115600fc32e82930cea3bbc193831f0826229232ec03300d2019487788b7059622dc22986e50cba188c05c845301b6035c293857f12f238a215ac0330cba0364064806900ca003c00e82b503da43ba32ec8b70066114c372850f000e22ac30e89d70db221c43c2865d27ca4b5a32ec8b708a61b94323803300d201940f394a921de134c32e48fd8f0a453a475c2cb21251cd6034806521dd114e39a803300d601a403288eb132a114c877866f0cee103426b865c91d700cc033806511f91cd6019806700ca1cd447588fd9e8a424c73184531ced23ae1a28e350a4239843628f188e6b1cd43a9c6750cee1cde2ae85b08e6b1cd401988b700d2019487782cb13291cd60328f45006622dc39b8753029623ac39a82cb20c523ae01988b700d2251410791630596415a3a9c06900ce4284854473780661cdc1078e6e8e6f053c0a888b700ce1cd416590288e6b00cc0348735029e45bc106918a8e6b01a40339099041a4272348cef51fee053c11a45e98e26360a229c2cb116d047e17f86a50a1100ce22993370a6200ca082d3330e6a38ba019c033135204ac082806b00ca3a1c79f4105820a26a409588ef0066035c06d811e876711a41d9411f8afe13a4714410588a6149c99b403380d2019c841899911fa01ac033908d08a623ac28786b1242e21bc3b0815702a617a4019811d11d6114c287921710ca1aa44d48175266e001c033840507fe424497e904b09761cdc3488753020a047a3f2c6430fc926a699b84530a4e114c99b8531068a14d428788ef120a225c2ac856f0e4d266e35284de88a7114c47e89998c2e4cda229c45311d723ac482499580ce019447ccfc91e36053478348eb8c424cda229c453266e187447c4453a06a21bc3bb845311d5259e095950291d701ac0329337081a) (ReplayFast.packedGroup 6 0x274c50e8d9f0dae148468c46d786460cdc38a86a902c2371428086410c76340c36b92ae943b148463d49d3931204c40f88a390b9a143c35a8715143a0cdc63c8cbd0e2a462451f89d2997b0c8c19b86a924a215c428085690c8228fc2d38cfe98f30cdc68d85550646393468d8dc124a234445ddc569147d28762878c7d177628743548d9b0e4218ec6404bbb8aba0ca45c98c810c9616bc34e8e6d1b99262609881f1147217345488da5066e1c548c48e0e8b9b1c5436c886710de1f043bb89890b9a0cdc6d3832325c650642b4865302c23934a318d0d147e32f42ac8bba947f15746e545cd93121b64432922f10ce31f42e68c7b147e348c5c98c79277a391619593ce8b9b1b6443292a910ce20d463c8c810c7616dc8f185cd18ee38f61c18e118a4a531a4c4c7151522369c2b489891c1f1574a318ab71b9714942d54dc5864640aa691c329142d28e609886a91b3629fc5fd8c2714724f6c23cc63b185507c60988e4b0cba348c23c81f1299a148465f4cbd82c234620f8c65d0db21ccc0f8886710e21f043c29419131205849af8cbc88f3348c72584790aba1c4c28791890b5511e632e86d910ce1f040f884792831348e32e8e4b184e2fec53f8c0d1cde527c28786af0d521c4c2ae8a6d0b56307c2b486410ab64e4a3e1cec70f8529b63898a6c9a1f19047604a6d895a1e4e2af85b088f33c54a7b41f18cba3c546314131826207c423c850f0f26148463d8565025629b468747938a42309223ccd2308f21e4c6e583370db2219491793bd10ce1abc3548dc51a3d372e36c86af10ce1aa46938dc58b6e528425d8565025651ac26f447988f2348e6138bfb184a1b64432922f10ce1abc6118e0f0ada1f8c13a92990ca6348c5c24793866e1b64432922f0f252eee13a85971776348e2488ec29a1f518c68747939a464ef468d44798d6a31f46e2832b18f61b64432922f277a31e218ec63b20a109d61908a1683e304c438a85611b9609d40f8850f0b6212b44a342758d6a0cac19b93cf04ea31f20f8c6d910ca1ed443386b50e664b8c2b4847920b2483480c85251c220ae417082df1c8a15fc15c8525094e12443c987c10ac21c5409582dd031a2cbc1398e3d0132056c6fa81f10ff646fc18e86ed044618b429e844329822eda722d4631a2138466408c7518ee151463c4dcb8262309c61586af1c8a0cac6e58e109c8b4f3c5c28fd3162938463998569241a14946108571184537169e7827597262c947e98c808263391413a81311b8a32fc2908e869b8b37147084e539f4e15b42b88d0e9b8b143c2b28dc500e1384615c85652452219c3e093c921a904c672282751c96384409894631b8e32ea098c56502ea394c098850f0aef04ac4df882e82631c4c2c482b90d5248a46d38f211bee219c4348569026a11e4a3181310f8216ac80c90d50a4a33fc03585769ca7518c6e38d109c231c4c708869f256109d67258e45068631f413a8c7b0a4239da13ac56504ea3a4428d8e529d231aa4914873310d215a480c8c750c824f1463c42758e261bac13a80d89d0f369c2b68cbc9cef1ccc2b68c7884eb320432586fd0d261a6c0178421081e4a3c82e8c7f246a4ffc0d1827504bd39ce0568567031d39165fd8c0d1c8a39be9878c249c8b372c6e38e449cc704dc93f4e1f8ada387a396c1370ae21cb23ddcc831a42331c0958565185a26fc26d850f0f76345c6e38d290ada41aa3ddc33723c61eec71c450182c215542804e61937e136a6e5c12b0aca372a729cdc718ed372e2878a6d1b9539367d48d1a9c974d246069349066e318a722cc2d181a2fec6118c210ae24e3a717c21d1c5d38f609b8b449c6b07341174e0b8d56382a718c30b0f6120760b084bd103938be20a84bd02c23c4c2a54e2980ae1fa22b5c5130ad5384606c94c10cb9207640e895e9c1f30942a88c229bff08746624dcb985a146c6104235846a053c77a4dbf82c2464a6dac4bf12f136be3f484da9b4b2b0c2908aba9b3f34bc2908d229a0315542ad8d00956b154c55a4a3f9522156463d4a3d82360e840164a3994fe15546114a1d9522155463c4a15942a156c2ac8d02942b2aec2ab8ab4940f137c4ca84c3098207940ef802c8cbb458432e8c629403158c353902d0992116a2fbc6010bee50ea4fdc565032527c64f889fb086e10c480749fba3b210fc808400f801e3aac218843f1dfd27c680991e90876476a4edc4df13b6540a4f3c1df0fd1276e25f8538928f159409589732a0620bc02b894693af146c67f49d39a42146c68649cf9eee0ee24e6c1110319036606c8c63064a2e4a4dfc12b137d272601982fe938b1a8435294da938306940c649bf8d4a372a4dcc1d71bd60a5c41e87792431001e003934a8ce7001c33949af800e501a4d4c00722e5266e0038fa49333001c7d0498d800e52323fec0070ff925e6003926892c3001c9cb4911800e24424acc0071b3d253e00392649293001c9884945800e36ba49fc00728b9241600392ac91ef001c97b487b800e21ea20ec007083923c6003900691df001c9a948df800e460a46cc007261922de00393469163001c76a44a1800e1282455c0072649229600393429143001c6da4877800e21da23fc00708fd209e0038826853f001c14f489f800e4a9a44bc00724a9038e00380e2805b001c01647e9800e489a3f3c841232d)) (q (ReplayFast.packedGroup 6 0x298a5ebcbd71cd632524c0c63f2651230e5d48aa719b6348c2aa8cd680372604461801aa3c7459c5d0401b9aa2006a562d1e315894cc61938f1491df243447794650d4611821d0c6a50741353e2df8d4e82631b4409853258e265322275c6b909d522c645890599c6e41628c1ce372305414671b905080cf12b403349738aca25ca97ac6f526f93f760458fdca4bf130492f40478de60aa2022c6f5008a011c0c952c78d8a530a425c6551095263618f947c817f00dc05f400583360012477c9ed1319049e477812685eb0bd496392f49bb7376c1948321153d4bee1918a629bb72e841918a76920324046ed92faa62329f41948b82a61b524c5554bf997f20c8c53e530195560c8c63552fb9202319a458ce3711614bde97b8aa506522e9a97bc325064e29aa96fd2df17660ca455852df864a0c9c53b52d7864e0c7c28d8a94a55b4ab4632832315494b569598c7106462ac2962c69713894ace193831f153d4ab6193831f15254a9e32588b4a4d32b347fa8c36a4871b243519269116d436635282c7248542de86c90b6a5331b241df84bf0a4e4bb293fc4cf0d4d49d686189e4a15342a45d3476b8ed624ea939c1d3246549c671b926b931e458442252698782183a925c1d30596492a932c02f251e428c28652558aa2156456e52518d4a490e92f83a0a46b054c62843a1857a28741d088b6a13b42745708553159942762aa855b1a85206e40d909d0ab6352a861c39d071a28743f490c2964f0efc36484bf14d230d2588cb11165245945934a5594b229548b28a569f4f3e9c526832915f5489e572832917cd29ce5398a9b06522e72539c321064629ca90cd21915360c9c6365219863e0c8c556520d8aba436a904c52124e9346e2b28d1aa3d30e5450350598256263c97e81eb20b145a625e857122d1403629394b09f5b40342ad8faca3c7154456351db98a2156454451d994b6156c5ab51bf864614028cdc51b187d46562938c349e53167c1848ea69cdf3ca473750bf9fd6362a763c64b1d8e4dca848c50707da14327a7d0371e9e42fa817c6b121213b66817856d1db1401e25987130a624b7a68dc12b24612e7e68d9007155929d68ca8a7506462e7a8cac32906422a728c9ca4b06522be28c4ca530c7a297a42cc859059d460e095893b22e70b3c8b0c39d071a22da86dc6c9077e149c25f8a69246142ee3529272824f0b3416a8127116d42860d681a90a09252606680cb019e0d2c4a4506da14215642ad8c30a0cf1bb48364b8da0ce2d542ac8a52971742ec5c5863b171942ee31f864318b142a663293bf19a54136a56904d19e941ce83990daa14b146c64950a19502155c543509d90362ba284ccccf0ab62ab25accb5b0ab6297a52eca5d0ab62d62848c6b30d6a310283dc5530aae35da831cec704bd41660f187e8a0af0e941c9802ca0a3159409591ab12e6136c2618896976f41445db863d1785414631f86451a110d161a28bbf0c7e34b2825c651107d40ae1c982bd143915ee2bd8a3ea05303dc7fd501f913633fc1e08a68a0272ebc67a93bf18d9403e60b8c51261e3012806cadd0aa62b22803c329175d3eb62aa8d3e9c5f0ae47174fa996ea2cc452f85cd16dd3e9e191832114913e9626e80071f47157429c4ecd8bba3b327d0c0f529112ce6027805303252c8e5278b2302c22ce26e2c3931b893d863f484d89e43193c9804d518b8235426e2c5bf074a371278cc55d091a16b2789c5550ab63502783cdcb005d3bfe11b8b069ddf06b48c74ed58d9a4eca766c4c90d4d1f6e0d287da9d8f3fec1304eab8d9a12fc7074e91912e170446f4d518b8628726a7c5c124e112c625884a301c52f2e0a182f88c672fc46a78bcb1aa219542de8633043a322268dc325064e29ca0b5c521242e21c43c2886f0eee219c3b788690d52156419392d50b2e3bbc1a8846b01e2068413692fb00da5014322809d20f64cc4a4193c50306040c0b548d9871a23625c8c64114452a3e5478d1b06460ca45c84e878056005c0f64e77897e1432737d0a51ae939b61808fac9c9b50546cfcd9f05f538e686184dd0a4e15f24f3c46113cd383e35386f509b5376e1938a949b97042c0414dc58fd223da6e0c32724dd369602a82d29b3f0aec174940f0285346628d852318ed28760968a1c8aff34642bf8d2c9a370c9c5474d198afe18f46824cffa58a33fa688d42f09b5343635785510ada4a62680d2c50a4a33fe1d394c6909b0bdc42682fa997b11f4a48410f821e05c263cc5711d092ae62a8856a956b0c049fe4a398c8a490a50ec1250059274e14b93e293131554a7a484d867e050a0b3c26d02cd1eee08682fa8f6f0cfc07147a794fe156c60f46d7898a25e22eac7e900c9104e6808ab5157105260988c2d1906052456184131a5234842e6c323066e4ef42b68161062e2222209cc831586348419183370aaa05843fd87c70ec607c46e08d1683e3226c08e817c829307c40988d2f185a320c0a48d290e2a348469a85b70c7604ac15c86ab066e1aec2a893bd0ada376c44487a7178a20d432584130baa1a7c42641498262320c2b08c2d066e04ac6e382dd031a345c0a4874b02b638e409b87b7086a1f042cf91bf178907c60988d2f0b9a331c641831f0d5630b40f88ac30a0234822e6c63b1a6907c60988cc719060c7c3dd4131826207c451c85cd1312) (q (ReplayFast.packedGroup 6 0x49bc5554a4f8612381a4dbc9b7026a143c3688a4f03ce27b415a88ef20564a4a527c1350a4604c435a8a4f0daa21c43c28ff514f505ee31d85b702f6492415b92a294f71ad452786d510ce20d409a898d136e146c4d98a7b152a384441b83831fa2250c99b4a7b8d6a293c36a8867106a26344db89b314f638441c18943153529ee527813513664b5a527c1350a4626cc35a86a90daa219c52781e70036281465c8aa30cba49ba527c1350a4604c435a89b3026a146c4db81f30daa219c41a86a9149e49bc53d8e11106e0e0c4a18cce94f726dc09a851b0d6a336c0bd82b918cd293e0f986d510ce20d41918c671c220e0c4a18c6c83e72a9c0f98aac90d70cc443549b7826a1484291851b13661ad435489b7131a1b544338a4f03ce006c5028d031b822aea527c6b50daa21c43c28a4f1fea2aea527c6b5149e324c41b8feb02a6153c830909b1cb9293e1938a98936f04d429085230a3626cc35a8cd9136e32fa502c1e7073623ba4dbc83720d2333431e930116f526ce3688135135b143c3b5c56502563982235c63d1d81085666c89e1197d07ce71e8dcc82f71b5443386a90b6e373498b8383042904d60bd81351836527c60441358d6a485c438878502f61dac4d692df026a07cc19689b727ca2e820f9cdf3069e297c14b8a76826b29ec0bd8c71135a2ecc3b58ab10d6a485c43387c10da20c2409a8a4f140904d653d86b5242e21943da817b167e31c40f982b90ed626b44338bb3156226d44d9886f0eee1d8436883090d5233c42ac91df1da644b42cb8cd3026a11ac78e839f0c3a04743614a7b82f626b45d9876b15622cfc96f86b5242e219c41a8cf5209a22ec9be838319e238440bd8c71140b518c66f49ad8ed626b40bd92b31e2926de4c68b30935b1dac0bd86d106124b5463889b70da226b48408cf4935b1ad490b88650f6a2cfc0f982b90d6a485c55889b5136e26cc59f886f0eee1d8432589ad19e21564769937d0b2e04d4320846b1fc6334a4dfcb5b278a2dba3b5c6d10612049c5028f150dd61ad490b8867106a1b44184876b137d299e0938b22940b05ec3688a05212e33d2502c17b136e1ad43688309140a1904669812b24a24ac2502d21710ce20d43b5c76b262905ee53e86d910e21e140bd8a6719de1b441848a7b155e281414b914f0e6a0eda502c17b14ce33bc5028a7c955f191c7358af90c7e26b458d4a7b8db221c43c28b8b14f6281414b920b0e6a2a22502ce6b204e281253dce6b14f529f60bd8a6719de29f49888b13170618fc9be8c150da20c249058aaf182d33be5338bf98da20c2436890971645299e36883092196299a53dce491496155458c4a678c962fe436c88710f0a299c0bd86d1061226b453d835319de18ec8074cef9c922c6c8ed8e591fdd2c6e58d937d14952fe636883090c9626b40bd86d10612299c8658c170c7629f460a8bf926f9299e368909714cd2cee01884ab1e09299e0bd86d10612192c53386d910ce20d498a81d31c66403a524c5bf124112eea42894d2605049e49d8e370726049a10ac4bb13c905ee10a93311d5e0854368830902f6432c52486b5242e21c43c2931b27ca2992524c6b5242e21c43c288cd14910856368830902f63abc6fb90cb042a2abe32389ac949f149470894350f9e42a404e901488bb07d422e42158da20c2455786b5242e219c527886f0eee21b43c78b3b0c7e0ca49be8cbf00f208548348e48842b006c0e98611042a07d46774b3b975a2e9403c912d266a3ce45d3929100352abe3688611076e2aba527c6a9149e2cec4c08afca19727b4840c1e72952381c81582cca0270e4c45b4fefa1ea0a4c105825f038e441a757c17b0da200c46fbc61d02f5269e15c82e282f71ad40bd921710ce21c43e08785134e404c4c68df69be70c9c50249a782f637cc4d386b5242e21c43c2921918320d424d3c64b0da20c244d389ad8aba22d49a5938f1d5d269e4d389ab135a2cf455686b50da2485c43787770ec221943da886706121aa46768ed30ab2165c235921918da49bc15c81f3199e04d47f1cf1d023a49441674f1d82b2432c077806c9bef52645ce4df382f626fe36883090aca04ac958893b137e136ca7282b71be630647c38fe31bed2c8e98a812b2a0a24ea533c93526a61a7c09d9291252505ee36883090d6a42041c18fef1c2202e40988b2324e605ec5338a8f2452219c78e883502624b9c9988a929fdf18ec533927302f62a3c0a9931b21c1299e0bd927314cd2c8e03384ad10ea095431582f107a20f547c74a678d6a485c43388351c6618ec5478a671c9215548c84a6794ce075c527417ba4e618ec35a86d10612192c0bd92292466219c437887103a61f043bb878526060b347f7869f057a4c649029489247a43840a9832728e2367454c417b8c9649cc31d86b50da20c2490b886710de20d43b787611c66074c98182cd023a1a7c15e92050132013445a9319016242ac5bd9301272a20dc09890cb2156293c591817aa72b4c042be912f0ade240298cc64b019a0ac498c825ea4e71b4418486b524e64c529c7cdf302754df62ac8e48a6a73abc2cf534b916a1a7409d84df13ca25329a3cff515e54d0e18f8325172931965d3832118c94cde7d68152a1771a6485d83bd116d407e36484bf0a4a407a999c1d307060bd253dc327063e29ea735c327064a) (ReplayFast.packedGroup 6 0x165429c8e4d024a01c436e83cb01be050c7e646dd8afa3b846fb46718e2a01d429c80710aea4abc4ad8e870ce2015c1d3467180ea188c4ad853900e215d438a85951c9a04b405d81ed197e0d84337887d099a070c30186708b2b1c5448e40758c2a1c544ad80750dce186c34986991d0e51fc16783c9025a0e9c05b880724ee10ac6098ee11ca6165203ac61512b6186c74383c912b6186c6098e4f0dba39842be8e530ba201d430d8e870ba251fc21581ed009e4e042cac5950cd237ca2cac595202e342203ac0150386132c03a4e618c36393c1784c138cee37ca038cc1300e139660f1839316b539567be8f8107a23dea727c05709aa01d2621c52318852d6e45b8b5a924f249c26f4c13a266304a726c92709b938f638a9485010a4f5c06680cb0566393a703d1e51d623e426fbce5323e137ce183871106c137063808db306bd27d64fa8e691eb2083c8b749f5a31627d48b14d9f9eb245fc1ec917c9aef2e145e28bc11bea2e4a338cee102910eb61d68fd6892712b4338849322e2042a224c4492749346602981c30d4e266c2e081ec95af2b5c8954d039f522c7a319cd03041e18ca681d1a7236e46e2665cccb1ed531767b591a107b2468a06bc0d718b933e6817881499e3376c7244cef864645a2666c463165d332e8ce83d5234132fe15d86cb05ee0cfc15d86cb1b3d32263018c8586164a04a484c719eaa3d6c7788f4b1eae3d4c2f6838898db3d547ab83d11ea5317662e8f688feb1fd47194c5d9ec60f447b240d781ae0f7c1ec919881af035c8cf4c599df63c041e88efc8c5b3dd47de862d1f6531567ae8f6698a70f7c1ea90b0854b3edc7c182a51f79311e28c8bda988714645b341818602060261dcb67164215145b84c37929a52149c48994983714fc24f83d10a15305e5ae8bd1182b01e477a45df8aba177c1c983a50bc616bc60784d50ae92c4e6b685711b010bc61788b131d1e3e3a09ac4d5071e04d2609c51f0a3235a2607c301030222aa604cc091f1e0f5c7c54c0987b639525ebc94d290a0b525d9c94d290a4e245d6c2d30d4a13725c1d3d705760cfc7264b5b943a0b3a591c13716cd2c6e5ae841516e12c4e73d83d11f112ba6070939e95af0f7c89249b7859626da52fca5f06462cc229bc55d0a6e12fc91886c522260fbc5344ac79dbe3d1255dc87b114a2592300d1ad239a18b430091d4956341ec6a085511a9117c62ab85530ab62b6a272c5bd0caa414c27285f0955f2abc2ad855314dd2abe5358555178d2a8e551855b0aa62a5a551cc850aaa2a4a4c6c98d199615545524a959912156c54d4631906a4c2c4a1916d0c61101e25684070b4d2a1e2aa8553158d2a0e57385551aed23de52c855516d120ae6d687fd11ed147628e9335105648aa257c0af095e16c253ec30f08b529ee5438555188d26de0f1800690b302540488262835f06bc42c49b38b6e37349998e32935b18f4667498d8ab6154c55448cd8c7a32221d1c6a3057e0af42f28391074600b2461c63d17291e9e8d58995074a22aa3b5cd750aaa2b92319cf8d1f2618b47b945778e96030c1324541861e1032235c1df11550e8633b81f3a91609920a9d4f32186077c15a413587420b3a06dc13501b6054c28d85230a42310c6158c55106e1574708920d186e27841c18c5d1f8231620a9c9b302a604d4290852301b61ad40f986d510e21e1423585411fea2b022a0ce110706157435a86d510e21e1441b920d13c249a49a38fc11fea2bba235c6b50daa21c43c28ff515d107ce06d8cc519e220dc906855d1c22334c67c89e107063f0467a4153826a146c06d86b50da2337c36a88710f0a26b47fa8ad681b726cc09a85210a46146c0a9850f01b607cc2a094350aee15744f08a7f0f4e307c193846a8aef50d45438c2520da30c4193839b0c7a2c9c5bd86b118a51506291851b0c3a30820f9cc11181a30542ae89e081b726cc09a85210a46146c0a9850f01b615040f98e11070615dc2118c268aef38441c186a9106e1abc36a8dcd10ce2a246e08c3283e731445438c2503e618ec193854f23662dec1c186b1164e314a2a0c51b150615042aa8c3a8a830c9c8cd863b1d81036e6088c0d182a305c7088837241a0e0c607932101b6304a0f9cc51187a309431d90db1cba4a84629417b8ad2169a0a9c9b70d6a04d428786d10a36148c290817b03e626340a9855d0a8250d44f08bb70aee1cbc2098b7a8a8304d40f9898d1a3218740bd41538a1e324ca1a915718f60e6c4f094b90a9e054c193832514e108563198ad283e705ec09a85210a46146c4db86b503e6157410a89e1174a1b5443387c1277e318a10ac61d197507ce5d682150c7e153c2b2930d16f505ee09a8523136e1ad428786d10d521b5443388350ed615040bd8e110706250c0988b9f106e2fc47d6872082f704d435a81f30daa219c4c6851b136e230c0bd8d1891871f045eb417b8da2150435a817a8a831b4409a850f0ed61ad40f986d510e21e1443385210a46146c4db88c30a8223345de4541906e2fc42a08b9f20c248d22a0c6b50daa219c6e683831cba153c2a08153064e29c2461c13517aa482456985410c6715546ac41f3826a1484291851b136e1ad428786d10d521b544338835261629ec3b581f3118638441c18943173e33049378837241a18ca53dccbf19b220dc95c8ccd261a)))) (q (q (ReplayFast.packedGroup 6 0x13040e8c057255e0e9a0a3c1e30bc607ac42640a580ea003416282cb0e2a060418383010c46076c02b823f014a077c15788870fd23ab42ba8539032e0e3c51e9341028e53fa0cbd103005e4cbc9788ffa814b01d418083070302003416581db047e015c3118715290e3a1c92980bb100e05143fe842f0c924abc0528481091e05c43498e1d085215d421a827103a2065c29c8589054a142c3158455019e537a152c53f0d260ea4234860f06da19a49a28498847f158c268820da26a4de20edc075001a0b2c18387150602083426f84e10d3a1bf438a869d1006076c33185390d421a7434b862305e2271424485ac847b376c9198a72841b01d400682cb060e157429c830109ba07ee261937883b706fc6e041d18cce5164307400d8e2a01d41838301121a051400681d100e215740fd8c991b0507460ed890d00ea0604183820d074a0e4c2ef802d0a7215d40e8420d801a07ee03a8307060205220edc00d00ea06041838301029205960bc89e8801b1c5403a8307060200340b28071188615740ed82af26e6221c24c81c7277212020edc71500e21574621850f03f6360c0ed41fb83f60dc488192790b4d07ee7598355005d076e95787cf0a46311c03c85191a762b646b6809d20710596006838300ea0c0438a8181060e059429c84d509a213242ef82d30d3e1a6486c8b83110e1f3c33786391c6a076c60b81fb182a2f945c78bdb0a8a2fda0fdcc3b16fd076e357921710ce21a441a81db03f62abc7608cf11b9a29ca0fdc8bb1f5a29cc76041db8d523e9c76089bf1b9a3eb20b2c00d0e2a01d41808575255e07440b282af10aa1064978835e83a31c54957801500561eb460784d71b050596006890d00ea060482b80750302292c38a8575255e00343e7890d060e0d3431185e702ca344443e880309b600b43378663058e0dbc1b98d9f0c0a27d462e81b303f61e0c9dd87250f5e0a946ea822f1fed059603a800d060224340a284d72125035e38a86671b82183a006c075060e003428780710aba1b02006c075001a00540158c0f0e2a0c1c18080d70a72134c0b281d110aa221c215948925e200ba0e8c075001a00ac06b83070a7205940e8842b02163aca0e8c00d005601d400a8c0f01ae0c1c38a82bd02f2188c2e3892727a619bc3028a5f03a1035e03a8307001a05e431180150056303c15e87150aea035c42a8887075a13342fe8ec282f3191c2e185e481af003400a87150aea01d40158c0f057a0c0418380d7099a21f4401866f1dc20f14574835e81af188c2e387150aea4abc26c895d0d4e153c35686050c063b84248867713ea0d7c19580d716ee163c5b340d797e2485c43292a91d821ccc8c98a5506523bfa006c07503020c1c525800d0a1e2574038400da53e01d4183818113d2188c2f38a4b060224340a2834d001a14e426e84d90f7a15d409682c7143a02dc64485fd0ffa0d8c77083810d4e15f433b84490c0a03944fa8ccb21fe06cc0fd87830f164eec39294090f5e05e406b914682f337541538f8281af407481283d507763c9a006c075060e06044f4862314962434180855d132a04b41638a1d0ffa059405b800d01ae22d4225849f085a08bc247823f17a20e145f940d78c460514379866f0cda3224353838108ae181420780d702f2314c039820f07b23e020bccb230479059691e8875095a18ac60d400d8d5e0d8c0a28bf1016e076c45a8ead1c3a10a4225849f085a10d411781070086017c247823f036a2abc00688150eca0c340bc816483b702dc5f886230d5e485c43388350ffa179c38a86f30cde198c3368c890d4e0e0430280d705b60e2462981db041a175a629cc6d0416395216dc0d7081e051422b855d047a0b6c39985690b5927a632385e50d4617044f44c1396862bfc5a88a510ab630261948ec083f737e40fd826b238d0e2606b838900e6076c10783d923750e2606b8c5918e2082c7c08f7b07123df252fd30506bd26fe52f89be970701d4183853909a216ba58fc1d714712c5e03c800e95f3156c6914a4b8d4a13044f4ca1d05a5249e03a83070a72134c2d741db81ae0f541ef902100e63e048bd921103b637e248ecf9707a23e62426c7e91f4901d65eb8074895f302470342f18cc6514203ac0750e2e0d8403a82f1059a157434f866f0b5d0bc64ad884d000201d42ae871705e2015c48e8e5900ae157492984af080d247626a8e4f059e1a7c6c142f180ea157417886c192ba1a7438b8493900616c2178c07512b6157449382c9024a2134000853305e205242ae864726950bc638b8493099614cc2ca855d123a0d6c0418d831a32188c30182f088af1b046298456847b2c745258af9163e2c8458b855b0479247638b84930aba24747438d83093e14fc06083d10c5d2476033842b021619bc45a484d80ea1c5c4ad93dd0b2a213426a84070bc6494a203c649080d21369ee8125057601d42ae8717123a360c30886930dba213248ec07512b61c5c48e895d0d2e2e0c6f1491d80ea14cc4ad9415197e188a249c71709260d8236ed2e91bc20d6a2cad38b06c101d603a82cd05aa1a7c2ca84d710fa1c5433783608b2b01d49eb82cd0dba528c35186a509b21bec2f281490b2a01c46e846dd85aa0b3434f853909a627a43378df28ce343345f28b8f17462fb45ed8dbf14f1115e22b8f2280eb01d433885e30c22) (q (ReplayFast.packedGroup 6 0x2fe007800d00cf12fc73a4041a63a0632007c30706020034007835500821a74349802f017e040c08b839f0d361bcc2f282cb2716019c3614117805e4a3c2108149022e50cc85184870475045e33b8c1a82074a3c976802922a102fe788802908550016081800480ef1aac58f405983ae2f12020c00f06ae4abc0078307001a060402c82c50082078c0f580770bc2218c18082cb022e226c05f40d7865202748af40bf8bb64e4428786770bc6079c0e98293097e1a9c35684fb05ca0a9c0ab8213017e2afc0fa8a7e817f079c153850f0a9e04d46bb86450652035c40a80be82af1e443bc877710e2485c6948ac31bba348208bc0590596003402085e318690106007830100b20b2c1628357060e0034337887d255e0abc33486770c461b249f5938b24a630d40dc860f0292143c929854f290e52040b882a500822c5c5648acd14d62b3c9308a8080b3060402c827100b2003c1ab8181060e00341638116817f34cc6168d210d7e07d405f414796362dfa09ac2a7183e31d46858df51a0d045e524813480b3003c1aa835703020c1c180800d0c461b2415782ab0cde19a443e82b3032e0b4c35286a3057a373c0a4873f0c1e490c1e1889f255e188c36486a30c1e153c05a8bf1084a01642bd84d1022e055c0b28079028d059644980791f4e05920abce7f02ae147c2918aea82af18b40ab4197801e0d5c957800f060e19bc43e8623001a06042698196837317e49c84197858e2434096823e82ef0dbc94341579e2e3cb47b58f751e0606e47cd400f82de1c54957800e81af34c46158d351bea320205bc0b7123a0f541ef91fa816f47dc7ca83d923e9003e06b82cb001a226c00740778b7e0bc2020cfa700824624724404196a20a94530400f81ae055c0f381eb016e17842f185db03c6172c16582c503020c1c180800d09c612fc0038c350df21bd4287939106be3704353832b252e13cc27d935b00ee0a9c16d80410ca6199c971800f1a1501060bb8f631eda3d9c7798c551e120104238843b06cd01de1728667032e0b6c03b40bf882a212a03bc2dd00ee422c84680bf211d065e79981779e363d1c0cf817682af003418386230d92035c16281810602055c89a92530f5a065c4a24157801a12fc18080d7060e1c541af92ef0c461b2416582c50302137c37d86f5124217f42fc867b230a055c009930924ba39da0bbcf371e7e3d047a482991e69055e38a84bf09be1bec31186f50bfa19ec24889210bf216cc364830d0a1e0d7c0e98db5075a508408d812f02ae15fc1b68f4f1cfe0e04107817687032d245a88d0d168d0db655e8e471585055e152836d00f2055c57883e9159d055e36c886f0ec2055a152ce8d1cfe0f547f682a486db296c8c48e4714c10c3626e8e0f00ae507a178cedd0dae00b2172c4571bae0b760a582a485b70b6c0a59083041e421216dd03b041e40da153caff182619145a142a5a0820f5482141659c92298206bc0d702ca14940064165854a035c38b818106020034308864702ca179432386110af628fc13888b507260ee49b086931e990a9606b800d0a4a29b406b800d06020c1c80f862282cb1a8435186950b82353c16989cf14d1035e0b282d301ae060486c41658e2a035c096835f28160d7c18092af1d5a500c22592f10932020c5748e1d015e4e749e180ff253e0a3c4bf8661038e4f1c0d885d10bce120429e84711d71035e0b2818104e21c5406b427192b21e9a06bc16505a60d7c18082bd1b820c1c138850f0d461a6434f800d0292035c1c184d10dfa0a9431182f1054e221c1d480510cb60f9c28787f10eb220d4416886d05b648ac60b90b90ada3b5c4a18d8085b71fc441a82db182e36347bc8bec85b71d6443692d2854b035c0b2830704e20c0416982bd1b82134434f86fd07061a8c34c88871f4e18e40a4850f05e20ea468182a5128620ec3aa876710da0f9416d84950db22d7216dc8f71d822dda152ca5b16f24df45b940d7860e059416986a509be1bec180835f057e4c2415e8dc10d461a640068623054e016406b867b0bfe0a9206bc0d701ee36f2153c2d3057e4c240c08c0f0d32490c1e082a592fe39da138c00d02ca0b4c15f86a509b61be41af86990d4a4c24777882282cb1c540b2423f8d9236d437a82e483b7191c2f2416586be0c040b292f129110596096890d001a12fc1af82c703020c1c04189790269051e291851f16ed04d63118d8309ae059203ac56528461eb409589731c52136a006c14700ea076c30d8147001a01d40ed8565060e38dc0959315026a0b3c929869f1b41076e006853902560b740188051047e0e9c1b781da847f04ac2b2818d1c6e1c54957838f026a368c9b781ed181d076e0958565031a00c489a81db24a64c749e741db806204ac16e8051074e0dd49ee87150f5a3704422869f0d320bc445a4075801a01d438a83070dce1a648f04075828e1c540068075006204ac4b981db09b5051e0068075028e08fc138862b001a14e471b812b131e3eac43a8a0705ba2ce4a8083c4847f01d4006823f04e30c1c49d423f8e2a00340188e370256263c97e8a070d2e1a743508b390dfa02ec1784147801a24ec0a3800d0596540a0a3c98f001901d62b2800d80ea0c1c0068bb31f4630da052d185083d003638a807503020c1c00682cb028e029428780710aba20bc27081db8d3a) (ReplayFast.packedGroup 6 0x411c0fa81d7213e04dc6fa8b9685c31abc17042e386da482417145018d5e265426e854f0a1e0b8c724891d14e63e9c53a92170b6a411c0fa886d10ca21bc0eb875d0f6a1ddc8cb82df0e0a1642171c6af06da485c40e8e6f10ce1ccc6d388190cb64fd2170c57b16f509f642680da817f243405f415791a2055c5788ae3151a2b6456786ab066e42ba0abd28d02ae1aac38f87b504fa31148b48c4e84fb0ae419b85010f4e0b820abc15718b636045898681066e05843d940bf817e4a4c11ec617001902fe13e89e9017e1fc44038671102a14548a1823795b2326c2e68c44817f2fc42bd82e30d5e1cac90b886510de1ed43bb882f047a1b5c11b80be84fb0b4c367812d252621ec006839b0bca1bcc37b86a7105a1fa46fe827d14bd27a694989df817200324e7c2972351049e0958565108a049c4e2d48708ab06340c9804f08a926fe6b68d811b2e38ec6a949af95fa18fc59f49a786e61f2a41dcbeb0c762f9a0e5c1cb10f6034c1024793812248122bdcb8d20c215ec0eb8aae894312843c947679076453200cc0191c921d9a4c0c2550c46100ca6b47f18fe22d9c28a8b7692bf29845ae809d161d25660398f6504163df24a4c327282d24ee6a98d81082a365a123c325048e48548a747cb83861f2a3a1ce370256281c1ce838d08d600b2059c12b0aca1d0c41181930166032c493d2e1031902ce0598ddf009e263a411d48712191cae3f8921710ce219440c92a912761cac5868b0716022c1420a89268e571cac41191ec92772c4459548b1a00e00323a1c00d025622c42b290510a4e1d0a093c8b1024e414482c82c51d991efe18f87be924f2c0c9108b048e933f943a446b58d6a0ae4701491d97020c8497d490383ea3282468c8d115c6154c56748d18ab615546a248bf8a42429244fc6a3135d21f60eb82b2817f02fc0eb859090c72bec5958b3113022932426c61d0019212e1038b6d286d1f9e2db91c10fcd20766538c951572327a3b5c5210ed51de623082cd03be2d6a3b5c51b15a515ae3b58c51189215ac61f465ba9a6196c60246d797d22f545c489a7173508f690b8867106a075c6f5823d1c662bcc9be8d8e8ce31b5c6c08cb102c22bc2171c6710ef220740eb82e2900f201c90481d71077148428d8bd48fe3148428d8b608b2316443f8482f94e64184724482d84fe0824145835e904715442ab8b528ef305947d68778903b05945878b7114c215545b88b7f14c22d9c5908b331c5e2d7240ac81d17d9201e90485210d7e38cc419874f047e146c5ea8c9312be356235fc51b1acd0b8e5f8857b102a05943388779103a201c41182e3106638ca171c7b5105a313c6c28ca51ac20ae435f82e2905b1d3c954882d12be30e48b28d3a905b302c8b28c9a904732dc6b98c6115ee36fc6c3481d9ad232b46bd8d9315d620746a6481597e240bc11e8cf88ed749543b5480796e22d9c5908a611b7e2cca2bdd06f0af641823f8cb9b290629c23a1c1e303d6001c3f4839b0e851f3e0968db48c67064c319818c8f9b243494c47af95ee15646c947258e4a2acc1918c728f4f04dc6b0479d85263f0a3c8c0c701011e2e35587cc8f07149c25f917309b9115e22b8d968ef3354c6cb8cb115e2316c6c08bf31c5e35b23b3ca4711a2264c49989ef117e28823b2cfed20811cfea4585b08e4b0c9c18f8aa08daf36346c08d6d0f3a316a360c2c724fd07ce0f9867a8007454c8a3910d223e000c7a245d5825a175450e46ad815e03d43014699865e2632331c64314d51336092812d005a0dcc26645f38d0a0aca2a0c5b50be5116e2a0845a8cb731244ef8c3e8c67014422a45459962323c32085448c5b190437746058c82190c5e4460394364c922ffd0530caa470444445e1900234fa1d6c6410c862e9a1abc357075a2ed22efc6ab28810eb61ab83ac88a7331c61694eb15850f7e6eb8e5707be114a2d6c649095616161ca93f28af7411c558438b815a0e2ca76414f9e76053c8444545954231cc3938c8e89f70e3450e4243a04e3fcc87f8243223d10f689f915307be3d121f4c43d07d10c36186906889eb394c89b44cd825a3d82153c4f5099a0a9a27ad1f51f2a0f6c8fc44f3874a404a266c3e107a63e5a22bccb1043a2fca22ac45503250b7679c82dd2249115605980cb25c110f6190832518e5107e0708f2e87d32e8c18f8bb487cb4d0c63243bba20a0cdc9118c66875b0c9c53c438f8b0a34143228bbe8713511412f4381920638121b6c6430c8229ac5ca8b87179217345e34367926608744c9435786520c94559430d866241b2172cd910ade35c216ec3d5224d0b6e2ac8d3c85671aac7da42ab95ae3ce2153cf9b07aa47f214ccd930ade35ca138c58d081908fe28d85211a6d08ee34f81b9a90a2534169400d9c7a00320cbc30b0a11003e2928e1106de33fa006c00f027600320c0c6f50de600bca198ccc82cb541ca3a8aa082af2bc46c08cb1237e316a09ac6330879038e2f18622817f08f440a400d801a02fc15780e327ae504436682bb097e25940e184f481c702fc38a800f01c6037c09a40e3817e003c15982af00020aac07194e702ae003c7214157817e003c15782ab0566000407194e71f9a134c337887c826b2ff41ae40bf8e2a0d84007c16f001e02fc08bc567066902fe00780bf0aca04ac0c083010e2a221c0c989491bbd))) (q (ReplayFast.packedGroup 6 0x1d7437485b5232e194c76184910b2d057e6188d491bea321a05fc5cb0002074c098879d02be02fc97b836d08da41b4186906925a6419c43888fd17910db62e5813106d90b8600081d31d7a206a05fc5cb047a04c43ce82e1017e00040e98ec1208e1caa05fc1310f3a190c3028a6b017e3b4a170c00103a61bac823873282bf294c5c68b0105c23022098c15f00021b440e98641208e4b4c43388350bae0e1409883090c2e0d0c6039122900f15bc568415f8f3a057c0068617055e192c38a86410002074c969904710ca48bc40393d919520c74650480795ce2a2c56f81f31539057e00086410f3a074c357815f0b6e206c6ed8ec08fff185c53a479d93be036a1b6d2f7075a21ac1b6475995964f6c6454733979a0ca456540018002000c21c857b199e4b4c43887850e664d7c54a47338002000c21c857b199e1ccc96988710f0a219c3b782bb15920c9c760863917e20b4c08e879c8af71d64001843900023eb42bd47598002036c15d87590872000c37586390dd218f45f88aef25a60b4c4338871023a1dbc3c2879d8e6a1e740c147f1973e3b023acc4390002000c84c8cf50c7a15ee90c8ec08873000421c92ad08721ccc15d82d3025a1d642bd8001151e2404916886726164b54325838904361d1420a94708eb310e439982bb05a604b42bd86eb00022a3c480922d10ce4c2c96a85b70c960e2410d8635082a51ca2bdc43900021d642bd47a78706108a3acc4bf064e0c7c96a86af25a6373443787590eee2a642908d9d28e115ee2bd87a700021ccc21c82bb05a604b425f86cd151e4c0496a85210db2219c41a89430706397437d86f507121f8e0e6804d809a0aa23d3c439000238441c1842325a915ee21c80010af6197498092d50a420e14738457b8e661b3443080030a4a52ca21cc43900023b044c6857b299910e631d84390002334ca678c8c8497075c12544398002343c2a9855b0c824b4c4338835213a1e9c2bd92e708724174209861715bd1ece04e88e28f4f108c84e475987060e144f28a908e7f156c23647338002036a395cd490ab22b2a338c5150ce11b5e2f88ac488d7005423546cf8aa22a1a35fc1e711dd01962608064852b4a3c017848912321bc437a81ad0b0e13c414a46b5a4be28f22fbc6cb0bed1a6619187fe8d2b1ae4a5e46718ab236fa2e1c2af1d8d163e828894686971ae42c740bf817e0d2c2f0856d17cd0d2e30286410ada2f1a05fc6430bc215b405f431d8a421a020cacec30ca60c720c4c5210d7d000600680010c961c5415785c30cf612cc463885526e60abc38a864b001a4f5c33d80f7094a36f420484050d2a19c41698189030a221c9e7842909324f0c143834b10b642840ca90948d2b215407b80b1002a4a7a340c7e320663432338c2bd253d196e30b8aec8be73b0c2e1c6531c8a2022236c5f316f500069eb8000817f41846a3922708d90006368800d000249ac05f42e385c20b8a0e5c13d1245013602681ca8a0332046628c791a3d11b63228ec0889f038496d4073876201cc4ac8f5487cf12fc1c98ed5074a0e4c55d438192ca14e213ec52313ad07ce19b93bc81f303e413241ef8776392c1d88c06839f09e423640038da2425c00140198d9a1a9c28482e9005d000e001801913da1a8c27994648007006c00c82d3109a1844327846101b60e246f3827d0056170c0bc861d09ae133c26a894d220607bc00191330d9a25940e7932b021607ca001c2d3129a135426b857512ca221c40183c90cea1994001915884fb072c90241ef916a1c4c085873f04c9072e1c49489019a08c20abcb1916de2c149df8b288033006436890968033184430e827d0576055c169812d024a006c9eb86d103b621ec0e583811c222a3c9d5801882af09f41cd938900364f5c15d86d102ae1b2c2df910307ce113a0abc27d27ae2a3c1cd801b25a621c43c2865b02ae07bc2918bb682af196c96988710f0a09f49eb8a8f0036055c0f7c5011d81055e32d827d27ae0e6c9c483a50706006c15d838102ae07bc338890d10f519c64b2910307cd07be969886d0eb2527c0f7465ba5a621c43c28865245e09f49eb8a8f0036196c76089af26be055a32dca5d16b219542bd8dd28a0326342bd850083df196c3228ba9176207bc5d2465b99a233240f78cb88af71a6455141cb85761a5443d81cb01a23dc44c2444fa4fe4c0a1f3c02f1b763aca0f7c3b107cd02fe05f827d03dd0db63208643170d0b863208643160107be06d86af06da003496988650f6a113c2bd891d0cb60b8419b88dd05721b241df8ec50d6a0b7c3298569025e07bc28686a10c1d196e37592d310ce20d400684bf0f9a29d46f58e9f14ca0e0c4f28b9b173216462b68ed28af7113c5f886af16f6153c9698867106a2abc45d83831cb9113e3578a731f5a2fc45bd436d9f4e0db400686e90a9e476472e83830f9a113c52e4501a29e2aba1b6c6af25a62dec43382e3142e190458042e1923a37d453a4157a3c6459c46140bf86da0b8405f82bd0d4a1404006927529ba05940ab86ab0ce1055e83787230eee055c5508c9b195a151628a910a8a030db41708c1d068653740b283091d4a055c2a2436d817e1a8c27981da85c72c243228b5685c30b8411e80da85c302fc13e80db001a1a9415e927522c20afc0a282b7040e140416382e305c224745398fa714ea) (q (ReplayFast.packedGroup 6 0x29a2123d423226a1eb449f42358f0a08d2121cb5125a621c43c2800d166a08d69af8b24841b1b342c341ef98660cc466741b98c42002a0a8c297048d002e00683090c2a0034005869f03720d0c017840f084207bc317400b801638dc00580d1001a034c1a08021028a0044975809101260c240a886e52126053c7e48e7f114622a419688ae82a3003418486e50016003418480d1041a186c0a8420d8e1a15742d5949d0b610546006830900160044975947f01aa031c25c83bb1282270c4e3896b139619c4459400b801a0c2443e870d00160b2c0a891dd298207ee2b289c482e344fc8a383d51e89054600683090dca002c162800d061221f40a8947f226a1eb436f894482a3002c16582c5290a0034184947f09ba1fe4a7884c3079205c40a8889320520f4c1a183b7054d05467258343071d002e00683090e1a002c8ee898f025653042b2890d0c65002e0068309001625349c484f48017003418486e510fa08d45d6800b041a07ec408400b846a2eb4005800d10fa090c40884c302a1090e89a8151828a054211ac5191d521464006830928fe522ca0082c72856002c38683a109a21b7c33b94a50936090c71a82348a330034005830910fa0eec337881109861462337cbad001a44d428cc14502a2424a1ddc2c7025a224ca3f91ee846b43bc11a41518686054428c83ba846b146411a8b0284870d0c12182a689a319b444944938f3650ac11343a18c960e8444942b58c962292005c00d06121c3400588870926135c2688e4b06860ad2249c00d0612124c27ac6e51759124e005800d06121c3444385652096192c0968389294a1b7c3f1400b801600341a18e4b06121b9415a41519e1e05440a68f1e856b0ad41c7c57d09e9002e00582c710fa003418484d509ae51fc3d686df0999002e00683090dca263c5d6800d0612500443e800b129a1c34006947f28720e3c20984930afa394c475866f038e09fc34848eb9696294458a8b350d5653aa337c94d21de19dc337931f0502392c0a792008927157424948d98aca281a461c70f247d109e1be8426914b095407c80849087033442148939dc21b7ca34487d801a186c184486b9abe079c351946490c723e48494367a71a025448489bd132624cc1b3832f139d04d604b8095121204d4523436786ce291a42dd26d0346383417b41cba59a014c0f181cb11bd20ee6638d0b15862f1414b8a38905f079c43047bba8ae53d4658476585761b1c96681250f762182182c53506090f4e3b2889307a63a32416c8a5005a26a4756868083971a8434d85c10395201e2b6880683971b3445281cb005920760e181cc8fbb1b343ee481ba63e4e1c2c3468185861a0227dc6c709f520569c2844a8fff0a3c30747cf96820c9c53046ed824a1f3a36ec6cb0dd91b5e38a86170db909c655a82bb0d9a0bdc38a93d7248e4f7400694110a4e12fc41b827112b60314a1c802b0dad1f7e3558b908e234e0c22d403f8d8e00fc27dc70f1cf900fe15d80d501a21b1c01f86d3097e160c37886f90d4e3baca189112807f008c01f86c709f500fe9ee82bb0d8e1c4400689530c3200fa3ddd36925d2376417c80dd028500fe01f93650f764da201fc2f905ee51b401f4273810a09cc9cc47dd85864eba3cec37d08551d66968870a8e6736442ab8d548e5720441d384dc839b07341c44547897a151a2f8c16119050b6e2f882da8daf45446e546cf8d5628a2289c5590aa2144c56842db8dae1b3c16d46eda08a04349b4401d8fbe0072340c4c7299519ce04a809104c1198607d846289f70aec01080d11ee22f2a1ccc0ab073253b2112cf710bf60892138c527097e0aec166805316b613ec48883bd251219cc93682708c0b1a7c49a45f381ba037c330425d812a097220ec8d90839096e05980da824f1b0c86440b3817e22c438a800d017e1b44093850f1c6e159409592710456136c4fd80b30d3a096a093c715001a02fc2e59183025649c40e986af242e219c4328835245e38cc11581270c7219045f88d4b1a860abc340412783a60b1409585651c6e175c92587dd07061a74503812684571c5432483950455165e4758fcc892302b4328800d0e2e48fc97a946e880b159c71b812b23d10ffe1ca896686db0ffc2028496863b190c43e40bf817e036a13ac3090ef104c61ca813083e712a42af85310b610656329863082bf194415784ab032904c638b924113c902fe09880bf001a12ac2f94157a7c22372098d2d310ca48bc43387c10d56172c006815f13be055c09893db1a4618ec5c5883b03e62f8a0abd2d310da1d7443386ab02ae218c6ed891d08ba1ffa0afd2d310ca48bc43387c10d5e0c741b6813104ea29c453781f314c504c686e815f277e04c21b6c0bf001a192436885cb0abe0fd430b898102dd0c7654f8a651fa629320abd2d310ce1f0435781570aaa285c760863b1741055e5cc8ca31fa6055a186c323173104c653d855902610b8647b85592169057e0af85510aaa29c20afcbdd0ab229ba098c551150902fe06d800103a602fc37590470dda172c00681310d564b4c43386170eb102fe00081d30f3a02fc170846c817f003430b85cb0f3a04c405f92d310ca48bc1b68639055e1c540af831d0a421c5415792d310ca48bc31c830d0d02350218ec31d185d0db631c8b55055e1c54290868116a50c36437877710da) (ReplayFast.packedGroup 6 0x33ec0dd87d326bd06ee00d8af5062e36541aa86ab035e33ec18f872103760d6439943558c76366218bc01b212e2bd200dc31706aa1f4c3c4801b1aaa2df40d78cfb063e0a5c322809d049208746cc4355835e4d7c67d401b80360c5e18b8bf480370bf40e98b7d03ae006c6ca42fd96fa06bc67d82fd06aa2bd418bc1af19f606ec6c8831f065e4d7c3e98d850ada058418b435586aa06ec84b83551b2a0e2c32083591aa90e2e6ca8355035e33ec18f8a431b3216dc09588d907061e2c6d1873286b31014311435596fa06bc67d82fd97ea274c14b87d30f1247146cc42e5a12e36520ddc1bb035e45020ddc7130c9606ec0d792dd06aa0b9432582fd0cd2180c158435589660b94389864b1e32157419f82fd9b0a0bf457a8713247e32d475683a085fb425c2b082e50e26192c0d7866902524cac210898126b50b96389864b037706ec33d9325096612b4158c62300623c84a44841910d506ee65a87130c9608cc0d78cfb05260ac45be832f27c61f543c68d8505ca037c253828105fa167c57a81bb247e355217ec0090842086417e83ba85cb32d40d78cfb065e0ac4389864b06aa2bd42b089350c0a1184172842126d60cfc1c5808085cb290c43b81ad05c90d5665a81af19f60a4c6c28713046605d40dd81611aaa12b42af85b1247e102ca0d433fa7361bf2172c1af19f632d414987130c9608cc9f490191aaa36140dd8af50ac224d4497818f262612cc3a5829c83774f8c3e8922f0fa620643e0832f063e05843f590d50d061a3c34481bb24de385c91d8222835f32d44268d99035e317c15c82e50e2a0abc3258d85067e35549ad841506aa364400683370b9a398c57a8d1b1ae10d564c1802f0a7a4cbc45880f2867f0cfc6c880b90c450cfe0d78c5f05ca36142e68af5015a16b400642e5996a277c6c882e515ea06bc62f85cd1b090b964588bf5035e317c0068d99196a0cdc9df87811a3622441728758835f2ad415693d703a64f7418081af1aaa2bd45fa9439013a37a438a8a3905260d82156c30112b506be180885f067a0cfc0e08d9915ea32d45218649096206bc5fa821d055a1da41aa8d85264625da156ccb51b322fd410e8af51486286c9b18827090e537c1ac855f1b0a4c8c6c8856d21c506be19f8a43067a12c41958af5196a0ab49b98ec3104e37641ac8301035e079c9d4923d21d609c4172435982c236120e0c30127ae07049fd937106b105461978150862714542a34305860a0032146c5e50de61a9a105cc1d04b63062101c3311629062e9db818a82c7058c1018f4307ae3d12101c3d907b6454a0b1d1451e7e0f8c8a340dd802e00ac3e2820b01ba0c4c240869b0d261bc400b80290056103c94788f10c5e306c98986770cce020c305860f084217b41af8c0681bb1bc43798db30e02080c210802f1f8e0374146935b0c1619ec256858302c50c4e3ff802e84171f8c00b87c5005200ac2f881490c2a081c24087f910fa309c58a8c2b185218ec32a86b70c1619a4a21828909324b84247820b08520c4c36787f50a86308a43ec0170f8a00ac10384810ff20cdc21087ff801a0d0a3fccbfb164a07d463f47c58e96020406780fb25e206022f8c61b1a4200c456185f10f891f8e00680da8f8b1a6c378941b0c6602043088a1a8f37003460647918ae20f52372ca27292d1a460f3800287ab0f5468986910caa3452348c3d5001a1a4419583430f2220243b28d168d231b941ea86910f221d9431146e58f22003465d8b4507aa344c61081f50662212c8c646918f22003465d8b4507aa344c348882f109630840fa833106864632348cbb90d22003465d8b4507aa344c8a787d50c3621a43724691801a1a423c8c00d19760f548248b4500160c0c68b86d510e21e143c8800303ce2ee414b873500622ada3c8c3d500160c0c311475f8606002a372d0351a2d1b2619b89a28d470cdc3e2469199760cbc63b43d58c2a345c96988710f0a003465d935f18ed083e008879081db331c1978c82806f47248c691cb1f0e46d401b826b07aa083c0764671966a38ac528466f801a0c2232fcb41065e2cca319c61d0c8e18a42f283fd018619ea314c6250c5219ea2e9cd330caa34d20fcc26b041607e208fc6cd023d146637b947a89eb4a2428244d18606261a261c25b0d96045a028c05700a20aa224dc56524f6540c2618632822f04ac08b825b0aca172c36893dd26062714368812b04b64f7498181d305764ff471b81170b96077c46c84610fd20e0c93d850f09361a9c2d984d08937159434d91030c2e00bc1d3933913820d1c7d587fe825319949524117822e1a8434d86a3025238dc4b08da3093513462e986d88937172c0628844822f045c24d8117292a096a24dc1290c2e106e975816e843f197c30741178c92159434e86a50836431c220825b0fd2080410f81bd022d087e816821e822f1924863856508821fa410084bf0d4a1a74a2984cf249e045c33289cd258a113c91244418122025c22f441b898212fc352869d0c9212ac65e84a32826106c2208e370fd1110612d8667214d0f4e6c28c4f03ea2dc217ac63b0d5646cc7dc871d0706074c3af82f48777074c98143b787364162126c6ab0c8a20d43c487211176110412643a182c2389a1c7c1d716410d061a1802e832b12b4389855f0c92065433d432d8a62519a153c3bf0d92))))) (q (q (q (ReplayFast.packedGroup 6 0x19045a78243001a2cd441c820302ba417411a41f9871e2c540fc883904850e3e006838f169219c42b68b46871f15741218533001a294459a870f064e16ac2b4906b25962c520fcc1f906ba0ad431d8b4e86bb186c12141f9801a2cd40e98a5104861c340fc8b490ab20d749658b15071e53aa1aeca51169215640068b35064e090c287835d07aa3efc1c7c6ab0717186c15a435d8a52090a0fcc24303f208d630a8b4c83f3001c15a800d166a28d411a883c820b18ec4d94035806a04140fc433f9a52320c3728cc6856b31f40068cc1065e0c7c15a94cd1a5d0ad630a800d19820cbc1588c27169634ac8de87311122374c32a8d2c85630c0c14fc6150523523c3b2428ba1f6315a064c5bd019109c6a4282b4844f18f471141eb872a20dc254853103e6146494290e683c7453c1928e5b0fa505663a5808527121982093c15918d6078c65681eb194e02cc9eb92d310ca48bc18086af024e25ec38a86d704e2324c1ae832b193a1c2a106c329077505660ac81e3195905660ac834d0da20a2a0acc159194e07ae30e812682b32cac0f18cad25a621c43c2886f0ec20aec09381eb03a60b4c08e820d153210e439a821102b220dc45f420da4e2049a0f5c1e3195a4b4c106886683c71884093c291195a31ec595822703c632a4358921710da1e3c093800d0d22000c6358b9b03a60a5ca2d41e3853e0a446568b2b044e049c4bd800303a61b64436878f001a1a4415d81eb03c631ac5cd87e9052e36ac0048218853f0a44006828a844f089c65682918c36049a113c52318f5049e65381270522089a093cc7b165601e46538cad0a461b644378761053e0e0c1c28c87024e04740ac429f995a1abc6e68caa85232cac63d830300f23ce4a42894d09a10a363da8832844f096c65682270c4231ea113cb2b079e300c12d8cad001a31ac113861519510a2e06d8cac84e724349764227807632aa106c8351c6632aa0bcc38f171d047e2e8833481cf16dc3c54041885e15ea00fc3950ac6149c938812b0176521c00f89cd0082209205ad1b10e9a3a7a039c61b212d00ee32a845d27da3bb2003c03b0c8e001c2f2869b1169001e0f580b50aba039c827811f0c8e001c0488f071169001e003811f0c8e0e2c01d855d136d001e01d8713016a15740738677147e184430d861d0c8e01cc0bc85e510f60494003403b8e2602d42ae80e70c22187451f942b0c36047c01d85e3074a000c1c8801a823f187405a86470e26184499f8a0f04e6089a05ac03b22ea1c4c05a811f035a00bc10685991cf1083608f803b22ea06b401786110be6191c38987530419047e2ae811f29d202d4a4e8ec30b0e0384389803b22ea0d1c0178e78816b186c01d828b2276213408f80b50ad2191c389881b0c3a00c446883570c22006c35b828d0be639448ae428da9d2527433d428b816a4c1a08fc713051a00ec8ba85790c8e1c4c25984b70b36199c33b811f0b410836751867a80e7034c0118205004a03541e280c7002202040018a431416242403989d8816b02d406a80c70ca6187401d91750c8e1c4c106867b0b36047c401420d8c3a003477b40b5816a0834389828b0e6e16646c1428d8aba4db2145c0b5041a166c33c420d8c3a00ec8ba86470e2600bc14f81ad001a0a0208fc6470c3619ec34d802f006218cc0d68dcb051a1ca205ac61d001a1c4c32986470cf6166c253803b016a06b419f40b58e26194c323867b08fe186c25393250076166c30e80310c220ac405a9175041a047c145833e841b184440f8f071b05047e32986470e26186c01d867b0b361874018847f094e161c9928611056202d42ce9175072e083499f811f1b96360a08fc02f0522047c27e8e34872f191c389803b0cf6129c1a1833e851b0cfc45090628077186c84b9019095a157c32387130762184437e892b0d3a1a6c34f803b051a428c1cb43b18abe191c38986fd00760ec20a8c21d02a10fde2e98cc7289a320a1edd1d123960f6c7c343f38b8217921ddc55b0c8a1c6a1dacba3065e2ed21d8c4ad0c92178c308921b009e1ab21d0d073054a0d121cbc64908be537c07ac0f527310e3e1c78c5a86cf3dc41b343918bd2440c2f8850b0a7a0ec495b438b827622d21acc3b50bda28bc3f643558616140a18bc84b220d07f62de865503f9098e310800c84b316d418e42518abe158400041fd8c7e087415c86a2839f12349b140e988fa03a20cdd2810b0500f6311867703350076418803d087e00720cdc5e31c1103fe1fb84f709de38c2074c3f30f61030e82a8dea814f4b4c197886710e21f043c28e73069e0a4c0ad94d511d9028647294bb11d9018634f8693060620e442d813a80771bd417e842f0c9e08cc06193ff0076078412785e304a64dc4144825908c65094207928f0c4a18bc9ba849f28361264216860b08ee00f40fe80e88077030c9ff82fd1d5a387434f869b0d261a74217864f04660a341cb83910aee506c225848100c20284132842d021600ec22393c71c4214fc305819b039d02869ff848100c2025421780a1014e1144128802f0a7a14fc24c846701e209ac818860b0e72209c28585d106d211bc0cd865881871a6c76582fd0c9e079c1318da901fe0284061810a85fb186c59d42e59dce4b820ddc61f001906be2b2812b140d006e65a8b7d05fa006c57a81af17ea075c17241af835e) (q (ReplayFast.packedGroup 6 0x19ca048c107097e0aec02d8dad0d9a03e416083a70122137c092864b016d024625f82bb00b636b408380f90d9a1bec0488125016f266c16580d10ce600349f382f68123016c36682bb0aca153c25f8dad05820e9c680810712ca16cc07c81c303a630d400692eb0122042c6da92810126031c7b884b905fe13e40d682a5016e22bc19788a8835b0ad42bf865d0565042e366813d0d02508417f409181223fec4a7928925063b6a083c05b057617ec4b2405b81f212fc37a8107290a04ec02d81b30596137a02dc0f9097e1bd4a42813b00b60b2c173943309bd016e07c84bf0dea041c15d82c1021600a4a42813b00561a6c37986cd0c1e19a414482cb04c2226c26f844d00b60e9473b410b897e1bd482f869b035a06cc9b594130216149400c808083671a6c36680cf044204ec10f82e705da49920d6c6f5097e384426f810b019e4f049b3410b8d9a4daca0989191db639dca4283a4820f002437a80f905ae12fc27183a907820f0c947936b035a384426f84d912324d7427c8e1d290a4d5421a862f0276174421482e708e2041c78384810216094c0fb8499273a4d5a0d6c4bf01f21bd482f86f305820e9c0d684410cee19ca0d6c4bf01f21bd482f82c1074e4a3c34d82bb0ef2077c9c48f07059602b441640f981f2346c07c81ad27ae149c41b82bb097e06cc26c8d11071a21840e68965036a106c2e38792839b1b34379804d0712440c114802f274e0ba484841b5906e0b0415d86cd097e259432584f6836703e40d688370d9a12fc37d86f5039906b6293883705820aec36684bf246213448ca8eab24f61bec37a839d098a21646da84f681f30aec169864b0576118415d80f912ca06b442c82c1007e28742e38622835b0aec07c8965058200fc2e2862281f30e7c07c81ad1c220b5c25f84e30dea112c24f843509b2010c02f81cf00560d8c15488d31c3a10a442981070eae1c640d981b509024ffc24741cf8de212fc0ff826b24f200bc48c81cf02161042135c4350d9a12fc2868a330ba24a3c0cf802f2786042c24c41ff886a04ec36682d709c6179c143850d251e00bc173935d0902042c21481b3093209ac0ff42878d361b342789279005e0b9c4bf860e835b216416082bb0d9a12fc26a850928aa0dbc2449361074e106c378829526d6097c1438919035a128220dc4bf024a20aa202c3a506e245420e6c1cd00990e9609d9309005d0e7e15d8461027a2164160803f057603e4311816f1b690b0615d8d5f05760b044b2864f03ce21646a842c18dea278434d8ec90835020609d8e0d010100fe15d84bf0a52139401f839f07260e6c16086f10d361b4c3099103005e006417487aa858300fc32784e50a520aec25f896520ea177442c83a4807f0b0415d91eb0a5212fc68886cd00c20c0c41c803f08090b06272852905761b3425f86fb0dea158c2b284d712ca0dcc27b82c10c32014439544f78b921f2c0e6c0150399139629491130df24b2a052c2ab05ba210c05240f98e9603e404044d1871a4652263c43d07c611fa262c13d098e049434086cd289e424225bcb4114c225245bb42c3898e0b0c3ee813b0c19108e0d1813a838f071c13f825e87ef044c20e91350f5a108a089c4bf25da142408983f688470ffc7af43f7898e00a400983f71869107625f8c350a1241c428343ff8026005c7bb814087ef383c2ec872a872f09543f78264808b120402287c485fb32541978cda84fb35b43dd8d80847f02fc60c421587ee006a0f0d0bf1fd619046a5418983c2143c368823f0312085490490510d221dac3b3863f181108fe11f81898312085629180b9042908fe31d850f047e44cc13e92d310ce20d421c427d847e18ec0f08ec10ed60c8c45f423f8846143c05c8a6d042a0e1413e42158a360f520f4c50f14d9078628d81e10a4602e41ea41e183c244cc0f4850f0a3635642a983ff047d07a63688551228507860f08513042a145ca688ee321ba19540f441e18b16078486e82150d5e145c36a8e5310da21943ae922f072e07a630b8a8283c312dc28786d105fa27742628e6f000607840f4841d00e1131617e8d790dd2143c2db8ebb03a625ca17ec4b70b16153c28782fd015a1944032851b1ac63dfc3d38d66896f366c2c584b7098a049c3e0851b1ab2359c29d93bf26f630f455a8cd8898b162c2a7850f05b6085428b8e53072a19242d684ab0c2e1c4225bd26317b90d663c88d2084f309e41ac44b194563e3a254c1e70599129e25f8a6888ff10f47a183e1227911be18186210a52002a235c813129a30d203ec51100f906be71b81ae88cf1b14163837328fe41f2231c2bb060200349eb86cb290e1b5c9b4445f83be0992061c0c3229d114631f8150887f1a5c25f875f0dcd10e6938918312ce04ac162878683970b340e585bf11bd101625f81c30999054e2988152874719341d1401d87a20072201c5650e850f9e011846a877706946d843b1a4da286c30b92ea874b0e6c1f343978d6e13921c8c4030aed065e2628196871f0aec85d42438d3a4b120fec527164d07e619081fc82bb003459a815d065e2c920aec15d001a07e41219207046a0d761a18202846b1c3437f94c10016299a101c0dd27450576121815d03f200348ee948502761084181834282bb003459a81f9048620e4101815d23ba0d0c979894d084105761ae82b51686) (ReplayFast.packedGroup 6 0x4382051c6430146075c1948ec102ea0b82051c175017e0ca432182330b9611b405185590576029400693dd0602505475d854f017e411c34286d510ce20d42eb83831cba1b7454140a3817e0ca4321846d27ae028a052c3290c8611b4051d2d310e21e1417093e52155027e02081d3013e190405280a306521cfa051c0a50082074c04f80a314b22aac192829725a6093443340a38082074c32085570145029604f8641014a29c43578557151e2dea052c6410082074c2ad80a3951e11b204fc09f17ce2ebc28e82b501464d7c5ce40a38faa21a481a861717dd027e322842f20c21fc204dc2db29ba027c04d8cf715e22de45f9829727ca485406b409b85b60d5c35587230eee026c5f28bed1b3a143c61a876681371aac04d865f096d026e16d83570d561c743aa8f7904b2006c04d8617198d026e1ab809a813f53741ab8b5d1aa633545e8809b8d5645da037c17d102e3dba025c33d0f6d00e632492fe801f001c7088525000a169c851800e800b00fc1848004801f00fc1a092a6800b001406580d1006e00fc71f800f20fe384401c82b5142a012c05f864108a500e601b907f1c22025c7f4803f046600e423d84b901f6029432582dd08be0ddc50e403989c600e4895400f81963fa400280d1006e00fc27182332252003c8958437009600e601c912707ae0cec7494039a25603ac0448039224a0aac03783dd0e7a44b49e084f909e2102c9609087225e4464891805f02cd00e61b7907c801f44a40658fe91c8200140688037007e00e4893800f100a03f496080fb0c9609948918f3900a60fac892843b03de02fc4018d0b09a60f848964039a252032c7f4800501a200dc01f9449075200e426b912505ba10ec025c2b5017e342a01cce4110050016271803f006e034444d809f061240f40658fe9000a449c025912901360da401c823301e6449407a912b01d610dc051874126ee0ecc5eb8e5e81eb0c248c283fd01e903ce7f4843b003a44ac8c28843069205b489182f303de02fc567409b8612009c010801300522d6a025c03f013e0c240658005224e3fa401b84e3009600a489a8fc5224a0074895404b807e00dc44d809f0612032c00291271fd212fc271804b09be449400e912b089203ec16e814880971eb447892590096397c0a44005913600dc01f84e3046613e42788425000a201407d8e42800b44a4843912f033e40f4080805f1fd200e4002912b01d6026c21b826701461d049ac8139067223fc891409f9136032c0688037007e12fc61a913501e6027c0b681230a0a03e407b4123806e30d489a84bf007e032c44d80f3013e050207cc41f06de11f41d38057000230746fd828515d5027e06f9185142603dc04f8309000b0bcc81e912b225e3fa48628005225103de28281770a0d03ce01f80f303560c2481e912d029a421a079c037113612fc2c1848901e652bc31140f3807e00dc61a913510ad032e06880f3006e00fc07b94892916032c07c83b902160aac0a4410b89aa3f3207cc03f061103de01f83091136034401b803f01e603e40a482ab05ba03dc40240f981e644d420c80cb01eb050472140d3806e0032068c12b01a215940c640d1825600dc006803f006e15948f58309013e064c3a58e4280b7016c21e83dd08fd031e82580371cf24b1a02dc4c71e7900de01b839d0a4e00fc25f805b0042031c068926d0282090409a80d1004205041848fcc80b7185c02d40b59b163b4c577405b81a6077c01b838d143a48c437c86fb0f0612fc8b081d301ea346c1cd838300b620dc01f87cb0d8a0c24157867b0ca6286c2e1821b06be0cac05a8809028e2dfc3fa8b78816b202400d8749016a24ec82e8d96816b3c9405a8c6081a700dc1ce838d007e034c455803f01a600dc1c680f91439034e06380d304ba216412085a481f3346c2938837007e12fc01180f90216522406583b902460c2409ac6c50a6e463a091c03f0f9a286c07a8ec28217008c07c803f121a00dc29384bf07de4bb43628855061103d61fd80378a4e00fc1198e111cba4654a5c81fd0df61be407a82c9024619cc09a810b06121afc4258779077a04fc1a18037047e307209fc7ef090613d209ace5d0246465407a86f92851048e157803f232a397437c80f502160c24084805303be19dc41b919529723e84293840d084a0ef44f88b5b01b627ba085c2cb12a503d6310803f1cba1bec8ca80f510b20c2407cc527025a0e3c16640f5855e397437d94b9106e465437c803f03fa09943f0826501ea522202dc527007e20dc37a8e5d220600bc5748693097e1a7c34d8e0f054e2174253403f897e1b3415d82c101f2016c41b8527020e0e3401f869b1c1e10ac01781230d9a4ba473380570d9a042a091c0570d9a105c085c13d080a0ba442d403f81f20aec160805b020e1b3425f81c30a4e269c20b813d128a031c02b838d250240342b4813f12ca00fc2c1889b0aba0b2c3f786cd0bfa17ec17b832b1ee216bc12b8ec50269041e29386cd097e384472e91950dea014c0e181070f960ef41aa8197251216343f7840c820f149c25f8417201a36b409e813f0335024638a94c080b70b0402d803f0c45016e07c81e5020e042c02d87dd059603e202dc2bb00b6259436680910216041c09e82ff02460084a10889e8247048c6d1410b80b602443288563057636d405bc4410cf2))) (q (ReplayFast.packedGroup 6 0x20e407d410181f61b1c04383270112023418182bb0c36185422281010c8616d48d785ce8203022404688fb052e09143d2819d0f1a1f5c10993ef069d021e043889901ea22b4063889d01f6022430d8615118a11142da9294818f048407d80f50116023c08080c7134a28342aa81390ee21db43cb92ab110a15242a58e9713ee15a4343868f0d8a14a401f850712a204bc5f041398242031c0808a0d0aaa03d43bd89a4818f03ec38781010116023c046813910a2213c3c087730282001c09f8555110a15242b480c7064e3a6c74c863d2032278a063c0fb0e1e021c07b80f5018e267209fc0f5011602340a3413981f61c3c09f81390283022c0478a190aaa22142a48bbb140504e6047808d027104fe07d808f011a1dcc003813f027318dc09c413f810e03dc07a89b5143228dc19385550d561c8c320923d13d5040604381211182040407d870f010e22f407b808b011e221445c80c78aba031a090c0870116023c09088bd1106040641087810201048607a812106460c9c4b441218ab203d4045808f0112048409ac99f12de220a090c0f510f205043b641198c3626aa088c6ab0c59041e3f5898a8203021c07a808b011a229c3f588ac81f703d44dd8087119e03ec51888790eda4aac09f8a1e81f7287c38980f51376021c4678327011602242aa896f010e233c2aa808b011e15242a58569097a28fc5044087810e023c04581010f424aac50f81071b8e03ea080c087020224c407d80f5137602240038a3b11c6241a080c087132204043e38773143e03ec04380f50116023c0078107910a2822080c0f51376022c04687ea81f7021c50f8087146203ec498808b0626034450440fb810e28c407a89bb0116023c50f8907052e220c6dc91d6810f03d408380fb060603ec043808b011e0224808811921d103ee04381350116023c0448341068603ec0808127121e24dc192833121da406c75b8187011e02343868d8323ba25f45f8896d131616dc2ab8bd2820304d404380fb0686023c197913081f7022c047891312d2269449e83210ff61f1c3b980f99106267a043c135011603e42b4808701f6244c4b4893d06421fec9ef92ba81f7021c07c8569026a022c047808d020203ec3f593270f8e1a1c35d87730a9a252a080c08b011a04044874087822203e471686c71c3a021c045808922d6048418182bb10723f641be8897257d044607c8e2d02d903e604680f9222e044409c4119830a45aa088c1770222061408c817322d6059a08cc1770222061407c808d22d60d0c888411182ee03e408886c50bce0224046814d20020d0c0d281191ffe17bc2838c4d0a5e195a0a6c173029a059a0b9c3312839059e49e832f126d0536044808d06063ffa088c11102ce022c046856f0d6e25c475a899c822303e40888705011a4442088c0f902ee179c1878111030a45ac1a141118112023480185ed1ff204440b9900082230224046814d09d204447e540f981f205de09a816d045a08bc0708ee482db022c04690c082cf022c04689a5024e3ad435b81398c2a111209ac1350272023c0448ff08273059c09a817702da4d44044808d1bca1f6c80091dd011a02249a888d51f9640246f284250272400c274814c82db04d49a88089011a37940b693e906860eec47686c70f3905b609a816702d905de9e38ee710fe03e40b38135011602247ef81771fc1059e09a808b0112059c0d38fce82cf04d43819277011e02246f88fdd25c236c475080270d4e160c044808f011a4014070848d091252ac0b3844482ef1c147ed416d8112023480590090e0a40020b3c2d9040a3ff20a6c99d065e25c209ac1351c3a1c34a604141811602349d08141028f267c3f5897482834aac09fc08b011e220a09cc8d5084a1b14273850d084e037c08c4135830e04d2083c561020e04d66d08123811e02240468e1d0246379407c8df0824738749b780ad27f24dc4118802f01c22cba083c70f011e022404681071c3a2c2c6f28e8926261214497410793fa1884324812b0ac2163c296875f05aa0b3c15f84548203242c35d932681f725a449b8e1911c103d613180f481f33c3417240f79d5a387207ac0f501ee291407c88cf196621443c0810101f624c2080ccb310a21dfc31d890701fb02240468329049503ee4c880f9119e03d438b808b01120234191831906360cac15c8963060221849ee810f06b64e2c1278fd481f322c407a40f7800e28ea07ac0f504c6287c2a8808b011e0224006888310421dd407b8a09006e346c49888cf065205fa07bc0f504c6287c04791e681eb098c51840f38522188c05c857d1db244ba054c02100521de4a4340a3875611ca00fc01f01662ad4054801f01664b4c43388350146190c11985cb0d5200040e990470bae0e0c00693dd06020aeca0a80f3020e1b72079ca751596288c57340a9803e02cc16b86af0146190c11985cb01524f5c00693dd0602504415d81d3282a07b41e78837208e492436e910703621dac56a8ae70d1616e43be856f04f20eba054c01f014b2ad4059401f8c8608cc36880a501e64b4c433883501ea15942e5812b2606074c0c985d701520e0c4b3801f13b503d605285650466172c368812b138a4c0a079c0a504662fe2052c6430d5e08cc5478b7b21564b4c432922f0146029452c8a4d0197527c2c58e84814b4b4c438878513a6) (q (ReplayFast.packedGroup 6 0x15c3659389057604ec1b985f70152429c011802c817b00fc29c40278026011c01340b7a43a0b4a013c2a30c460c0c148401780260aec9c480170606009c31185d9000e05bc023838110c5011e9c4816f09aa3aa40b14027804e005c18182bb001a1b2c05b9303017a489410086110c96216406a8047089a00ba06ac373143902f6181800d26061b2c9c4800d1ee202f40b786c0817b171c1ba8a1c816f009c00b8013016e4e2400680bd00aa1b2c15d8125099e035417f8f71102a20aa06ac6cb0576080433585fb11e24fc435340bd80aa1b2c15d800d270e4e343348125099e1ff4415860f267650ca05bc02703b9020e7678204804f005c18180270d96038a013c0170606038c2f1801700ae0b2c181801327123a0c15d8023010608cc01f81df0232009c482844d06e244d408d872b085e111c93c8539016e489491e843326d61084216853f27fe119424380bd287a03ac77440b78ca200349b893e904c1020e02b82cb0576003405d81ed1d0e494c17f85c70ac6183c334812901064dbc3fb8134804f005c2f1802305964e2415d800d03be009c89a89450dea00bc783931d0fee06347fd402785760464009800d0d6a009c17380b70d361f6c30740b7860600fc09f8810804f0c0c01f88110a7200bc91e402380ae003401180971ee2508c0f6802f0ac6194405b40178576003400b86cb208a0be47b882cd04021b2c9c4813b0576518415d8dc50151005e15d801705f21b1c0719446802f4e2415d801701c6042c168401785761b1c17d92e91071004e06a8027002e4e241b78283057600340b7801301c23dc44a28da50059038600b836f001a0aec141802701aa038407f814681c3004c1b7938902de0a0c15d800d190a015c07e401386de0a0c15d800d0026517c070844f24b60bfa009c36f05060aec006801301ff038422783c32895004e1b7938902de004c01082bb078e00fc09c890c81ab005c1b782830576003406a80ff027a0454a2f862b0d4e113c01740ffa7120dbc141814309fe255c27c840481ab005c06a85f92579035600b8027027a50c434d836f05060aec00680d501fe4a02013c01706de0aec00a8023004e05042e3887b038a0f2432b83c710e61eb442280cf007e158c32494de8283009c9c4836f05060aec0a0814309fe13e420286a68287517c06f814282830dbc14182bb001a0504013836f0992135494786a707ce00bc783931d0fee062c24e414186de0a0c15d93f724fe218a09fd23d0a7103fe4a280fd80aa20e4981401781fa00a41bd801705760094015837701fe00bc4d4837910560f2c06f8143019e021418586c70c46001c0ed853900e2165a07fc0fd06f60de400b8029004a00ac15d800d25d603fc04089a91056113c1e540ff85760bac0b7830a81fb00340a680fd0fee021207ec0fd001a053422782bb02de03fc1e240fd81fa0c0c0a6800d027e4c0ca428140827f253409f805a829b0a0c15d814d0c560f141e4802f01be181c2fc89c8829b0a0c15d816709f213bc17f816d07864dac0a6416d8cae0f1c01780e10391059e09f816700b5051e1e3936b028d059ea428085129a033c9798147078d053615d84f927221824912414785764a0c27f8607244905061748862827f0aec4058873269e05bc25f928282730bc42df81ec826b0f9c0c680ae81fb04d407e887310164d3c09d82bb0c12248207ec28310e6202c9a7813b01fa00347b882c30576411427f813913360b3209cc00d29c904d614181350e96021406783c7078a04e407e948528ed03f615d8c4b01fa0bda09cc0cf1c1a060209ac283057604ec09a81390576188c1e483c701aa072a09cc28305761c3430a92cb079213e42778922826b4a0c2fc8607253a31bc82281a909fe050a097cb6d038d048e5788d8d0b9a32c2090c70f0a6610fc4ae411988c21fa2083c3070c2a0c5a080c37706fe183a07ec4ff0c1903ee003874881f308f400d40f78a56169a07ac32504b1034e15780a11d85031e30b801a811f0034046c61704b2006a045c0d3000902261c181ae810f023c04380f5010e366c044808b011a1f04083408f810e022404792d310ce1dbc51b8007145a21e403988ca811f021c7458087018e1114045808f011a03dc30889e325a618f4433863510321a2c91c8a1081ef021c063844501ee1a1434686d510ce1f043088089011a461c4be40f7810e031c222808f011a18d431f86111252366c07b86490116023c40c8a11110622d451240c7811e023431b408981124b4c0434089818e213443387c1010e0224059895501f225f2044c08b0112023418093dd03823ffc46990de81f3022c04685a881ef048c07b40c7818e001c4d58087136a03d696987991965031e4d280870116023c9698867103203e2043c08b011e022407a80c7010e0404489832901f626942ac813481f703ec08080f511ce031c4898087000e046430a89ab088a03f48d28dea8233040407a80c7122603ec3218118820304040638087064e022c044812112163fd43e9876f02fe155448f4121818e040407d8303024213ec4924121818e0404043808b011e21e43b692ab1106247a080c121010e0c9c0458089020205fc2aa88f282031d8c3ec81210202236c7fa80868243021c193808b0112023414b812104921ba40bf87630fb24f92090c19d0fae4f92080c10103a6) (ReplayFast.packedGroup 6 0x44e402a4057801a004406d405580221f8c02a401784da03c400b405580ae01545e240598e26194c01c40579a420034008815d198e30b40a48e19000e15b46944055800600440a44053935a33d201ec5550e4100c640394fa8007079c30e861b109a193c00188590746004418484a880071874008861b109a0c2432780070c22187401880530722000a018cde71b92082413f940d26fd000e30e861b0062187400380030c361844029910705160154883801b03ea00f46168c39092a12c202ac003000e186c308828b109a2c845a087cf20d615b41e940538c3621345274015a0c60a2400a80b108bd00ce02a80531ad6193c4ff81e70d22006c35f8a05006613cc3af877880a7014c31d8d6e80a7014c66e86ab00b2004415880570036325c4328869063e0cbc917871b0eb2153c06585692a1a359202cc6ab00a6337462086bb0662036c00d80591aca357470f831f192d01660298cdd18820cc402c83430c421d7c7534059a54e015202bd2d30562006a02ac05517b2014c66e82b116ca31049a687d3106a2f6402b8d6b287e35ba02ac01b17b24f5402a405797b2186c00d800700aa53146b2405596ca014c66e89d3192d014e1318053109a35aa029c01b04b6172c18080f2808f004412d40418c2e0042019c39307e5009e30e8010804b075c0e986ab170a003460680270d3e0adc9a48bfb063e192c6d0854f004a086c18a878108f21bba012c6b704be0a4c0124027801a30340eb8b8503a6179c9a48bfb063e192c0e381d305a6253448a800d181a1adc012ce170caa30aa011ce4b0686448a010c08702d5005e043806c8027021c3a84011801a0aec00980110606005c1ea8021245a219c4328835245e008c34882b50c461b2c0128713004e074c7198500804f021c138864b0d220ad41ea922d10de1d840c4815d05a6094408e86fd001215d4225815509aa07540ec805f0266045c24f8001008221d480c8e132535009600883030042008c348862300260ad400b800d0312009431d80271c92130c32e40278046004418180210d22192c009800d056a005c0c483d50d66009491981d310b20aec16982710a7215d431186cb02ba153c37e84cd0cea08048774025998a32049878d268047004c00b83d500220034010922d10e21e140c4830302ba008c29c8047056a000c9c080bd27ca44546ff8c628047005c006802100260f5400382b5068a008c5d28fe71725008e00b800d00420624009815d2416075c02b8cc48043005c0098011060634d40068cc707aa320c01086e51a5100861ea800d198e320c0108293063e03b435c80071a420d6415a84bd0e161aac444924d032a342a010cc83001a331c1ea83591c29005e00980110606008c01082cb002e34d4640930f1136349a00bc0230042074c0098017056a38cc41e87850b6e18ec00883031d764d7c64140238026005c15a8011060605740068cc7198a1abc7e9803f17490086009815d00460a5c010803f17250086010935e8047004c15d80210e6a4f8c4228a908043003400883030026005c15a815d0faa21a4969803f004d005e308801300220c0c0068623042a000c00883030c460aeca4285db02de2592008c2bb059a004402992cc802300cc0df807f002601541ea829f02ba003400886231bc208146f380230062079c066833f015e4b4c4388785017a005c11c4011802600cc0df8011034604ec15d86cb0bf61fa43534011801a02540088021004a025c7b8896b132e020c197860113a9015601f92cd0066004c15d805500b2218402981bf25d2020409c40598026015496680330576312c09e894d02760b340298e91017501560ae800d012602547b8896b132e245c9c6829700b100ce15d82cf001a0aec01986cd05ee3dc43ee829f129a04eca1d86ed025a21ec3114033806602a4966403385760a7c04d8023208a1b2c17b81a90066004c0ae800d1b76113c3fb8347010a0a3c09d8e09048636ac389803900a902f65d2935f172502a614f82bb0dba52d204dc01307aa0a7ca7180678a7244b2019c29f05760034167882f10c2014c31181df0d96411417b810d1ee202040d4802d0ffa484c0194059a1ca469c18891b480af004c0ae92d31d7621c42db878527ca2f0a02ac013056a1aac1a2800d0e5e074c0ae805508da20ea02ac0130825011e06c801f177a2e945c9832f1cc9009e02c8cc71a6a2f142288c82802f4f949d64013808e015c00985a300aa200a009c01700260f7c0138303001a12ea02bc0270606003425d801700263b8402a80470cda22d202ac23b02dd011e00b80470d3a1bd426f894d02dd011e0138303002e011c02a82cb00ae30d40384057802e004c0b8913f228e4d3c1e8915280ab011c0138303002e004c5d6894d1dc20154038817080ab1b3425f85090b1a140a023c0270606005c00982bb0a7200fc4b2804705a62534269880307bd011e29c850f290a0b2c36183df230a019c16d879f03a600342ed809b26461aa404f86d907424ab44064027802e004c16e948510c1008e0038622802f009c30880270d964e2400b80130576003401180470276261c02a810d099e1a9c112882a808f004c00b802700460c0c00680472605008e36580a905d20bb4011869b043e50ca011c0a906060b2c02b86cb05760dcc12381d10046158c91e8665214e07b405e8dae8153)))) (q (q (ReplayFast.packedGroup 6 0x11ac0268c3500b60b1c52084a6809b1b7c008800b08de021c90e881102261074169942306de0ffc45b403b8c2a1c34014800d0022008c04d86d317ae01340908533092612bc25686770f5a494c1a18207007638247a8404d804615f48978f3900f22d7c5b44029801a004401180291ee237b410788f5134224e403c814f158d00a63258011013601340ef8029143a037402884d322950146008809b009a077c0148a1d01ba0b2c164948500a21be436d84cc80a3004436994011f9900a604d804d00a207940ef87e9290a00a426d84dd0df21bd406a86df048d0356a5382ce80530044237852916b600a40a28e4280a307940ef87e900a24944408846f059d01460088a1d0baa037406a404d80a20b54166812d0d3e0af45ad804d00ca0356370904a809b0b3415e804d05a90146486800d002211bc00586df0dc610fc9768025209603540288bac81ab04b41638979103a0c2c6f74051921a1eb41b780510059026e00180470c362f945b8861d004600440068c4f19d64d3414b87d50f1a18441e98079042d011e04d80110c3a026c96988710f0a004402380e101aa03ac07680d9003d03b65cc935f175503ae5b58c9f17be274c67240d581360044023830127ae1c542ca85ac813702fc04d80e31892327c04b8df501a9038e30e8056813702fc07086a916522c1458c8b6b0572001c17088d716dd011e04d800103a6038c16d80071f5a411c023861701d5038e04d80cb1d81026e02b80e10c3a026a070c0e3002202e407040eb9e262b7a071c0e10d22032c05f8c49193e025c00680eb0f8650b40718ec102623eb2075c8dd1891038e3138d7e81c31a4407080bf1892327c6ba8097066e003444580371ab5038696988710f0a21bc3bb80e1007e038c9af81270a8a3242071ca97261e2b6a070d2d310de1ddc01f82ad1552338c2a28cd681b307ac19640d5847a35f2065d47101c20c8c5948c690196329418281070c2a240c60040cb81c20c8c06c8c9f28e231a406a80bf27ae032c65140e1a8e203645548add01c22b8c05f92d327ae219c0e988351c662b82070ca57060a041c30a8a8503ea2b7a06cd47101b21a440708323155206ec57140e198d206ec65240d981aa0c3453740d586420ca454b40cba5a6219c41a81d31c66327c3488b98818302f402b80c117be032c62482ad19ca4c3c05c8d748197237430b8f0a81832dac35786d510e21e1443387c113a64efc6728ab5189102f635786d510e21e14433883504b618ec71980bd0182074c9eb80cb01aa2aa498793e3215a2b6c149805881ab1abc36a8867106a38cc0e9927100ad032e35786d510ce20d4061ce3303a6030c02b40c18d5e1b5443388351c66074c31d80570182030e93880008183096c35786d510ce20d471981d327ae16dc98580c1020a2e648c8903f1651030654b80bd84b61abc36a8867106a38cc0e993d710e21e1402b86a902ea000405e854f1d824f6c1938c68817b192425588351c66074c9eb86310caa185c673935f194102c63318ac88153027c97b409b8bc220043218bc6812f0b5c06d409584fa2bc2049c7130c9624d49ad853c810f119c3af4013a812004a042cc1d06863ca2040c6510ac2124403f801102b230741a184210b3d01fe056836d080d017e18f906480ab26f402a8725156602e4679907900be33542b18395106e33842d6809900fe2ed4503811d112a151203fc05f19aa20dc6708055017233cc559861d19ee1aac321932900db20a42a2405f80aa2acc30e8cf70d562d0402f8bb503ae408c10e8cfc80bf187467b80b919e6015439287df10522acc01b854519c101564de812b00aa14c40a9832d0935015668d8ce102561594679818d02b60c4c6754045804600445eb8079183a0d0c7c3403ba3a20f6c7c383e307c2473c2c091c88047008c02a870f00be00ec5eb813b136100ee006801100aa1d7c02f80230d8a14b44e880258d3a040c1a04023802201b40128081056a008c31d8d30804700946148d2501020ad40068cc300760cc4355805512922afc068875f004500ee19886ab0d7600945e083250c86387c68e4025801a0114008803b1082057403f845d004a29fc1938c0c80ff00ec3e98011008a30ac5608ff51989009602a861b056a00ec444815d1082004403f86551f7211746e9832b004900ee022865d00aa186c15a86ab002200ec03f85e700be1c842bf863b185633140ae812f1a3e07d4138848120d6230c2b68d26808b004402a8085184601142b4856d0ae2309490183d4808b015402f803b010a308c02286550c360ad42da80870dd61adc42485ff082a03048ee8c1e808b01542f3803b02ba017c097870d185607d402294c0810f021461586550b7a00ec03f80550c360ad461189f3082a0bd460f408580be179c01d812f02ba07d4883803b00aa03443af403b80aa186c0ae807f056a021407a8011170a00ec5e14085801a020415a8ba500fe057406c82588103186c02a407f8a9e015403f8081001a00445c28e4b06861c3444380838d3e108423087c481030b5c2a7805f00aa1c3400686fd1c960d0c11d842080ff01fc0ae80550c360ad404080c300224d22040c0110f3501fe0ae8055071637ac4dc88330f6a1b240068c6280db185402a405f80aa017c00682b11c960d0c02a86fb0de6470c37b92c70ebe448a02fc6fb0de6) (q (ReplayFast.packedGroup 6 0x32c40208cf71ada2c4c0268c5b27ba01bc55a8af080df0474012855506460584037404d99620ae419b8d6d0e5a0092020c04d011a2bc4043834d17e601340208d8c809b0234578834d009900ae01583e6811b023c04680250aaa05d41a694f91c56316c008803529ba001404a408d804a1554193834d011e53e4a2b808c811f00942aa834d1962515c13e8fb10d310136a2b804d1961021e0688086811b0d442f591810fa1021e7688d8d1ada15bc9728891111e1e143bb8515256902063e987d1103248bc964407b8aa215b470f871f0d0e4aac91b40758256259c4b9927b093601d48b089e680830104658404d804a158467b831f0102056c043804d1aa603ec49d807b0fa60d3c149809304aa063a03dc5531b2e33dc18f930b0e4219f433f807b044d021e5bc8bf308ae483c14b81e30132063a040cd9719ee2de40408bf326f64b0c8a740819b2e33dc18f8081009a01ec6a980fb1276154c74d40818ac21aec35c8c5b1ada45e4008407b88ae01ec2a990d30aaa354c0408af080f733dc197807b29f2289c385407b88ae01ec0468457043633dc197831f0c96021c6b68b13012a3e1470a859f052609843a583f8811b365c67b86272515021e007845680f701ec30b8fba80f7192c259871319ee0cbc0078d6d162638543858293111219ec40c86170be653a44df82811d7e48f2020ccf7065e2de48a787d1245e00949de94d90082316a026c04d010901ce056812b13f501966308337196d0176770840d0045013e027805d009e019430a803280cb2cdc0fa85e705ae013c0dc831680bb0ac4608404f99c201740278cda80bb01cc02e404f80ba015c93881d325a6219c41a804e80bb015c5538035000233249698867106a21a40e986a9041a2ea43488cdb009f38cc66f40358c4218742d68255106e01942be802100ba096c03d8563006a013c08f405d80ca00842b188370afa4cb402185ad00ba0cd2032c0650dee07ca032c563072a4ed44f286a50d3a14c4032807b00420fd413a80d880f7401c1db812b004220dc2be804f04560d0c03d404f809e4cb203dc3090416474a02ec2550ba1013e12d8e6e80870c248974035812e15aa018cb6704b62d8a010c4ab006a19442c28255072a20dc2b1804308b60234298853501320f3c502857d0ac619449da8a070a1e0f342078497046610bc01085d10dfa04a433a8f472292456c8aa9121225e11dc13782a1059608448804021804a158c32893b5140e04749968ed91cde00c496986af0aaa219c41a876f009e008451a404f8dd6060a010d2d310de1d84433930b03a64f5c010816f2095008633a940d0436379c3a290ef00ba2cfc0108b74808700d43288585015609542b18395276a0f345038043251e1032021c1250576132c0b7882a806b158c01a85ad037a504c30e80cf01be010c027927121cd013e2b185ad037a187401a9413019e037c02183951329010ea43804f015e04ac4934035a4be16b426083630056026c0508087004a0b5c1ca8837085e0f3c0de861d251e3a1c30b886102560c042be92f921a2439c99187f702de08bc06680e5284e023c877803500860e1c3a3873b00f63cfc7958f4304f61ee47a340a1814216b430b812b1436439a050c3950ac6138426f86970d3a1a8435286491401026e12a85ac811f43c487c90fd22023cc487b90bd21e609a41b280ef0f7100d687b8f3d223600d4884408d872a158c41b83f114f9021e96c80d880ff00dc25f80c480531a9408c4025810e01fc0148025011a04ac11a875f0d3e0b3a046c0290dfe0092043c2b1005101fe310802880b71aac3f240478a3e008a014c05b008e02f4014405b9946016c18f94cf0051016e674802500520294023c04700e60092023cc9f005200940608d7e805f0e1405c8022805300bc0128029008e435c0958a671b8e126c2988050808f00a45f28ca50642011c6c08b7100b60a5c0478cea80b700a45f28ca50642011c6c08b7103ae00bc6a286410d5649146c340518022002a014c05b16e20144006802880a30144063405b80a20106020801a80a332945b8802f1a8a011c6c086411442009402881d303be28d4419922f0f6a1b2462782bb0022034455a811924ea358467594971af501465b8802500a220cc3da86c9189e0aec4224051808e36042da802f1a8a009449692710045011e84b8024805f009401790971b0100be65280250ace00bc627804719d601445f280ad0f7e056c0c84051994a011c675802f189e01449df8d8680a31f043e9934d16e1011e652802f189e0cdc0128d87008e2f940fc80f8808f1c5432485670dfa02b442a80d3055e4cbc25580a10c521082017c5cb0c9200942b380470e2a1bf4495805117ca02b406982af265e12ac25180a129de00bc9b581010c4501460128567008e361c38a86490dfa329410e81c106023a02023cceb008e01445f28643194a2dc46c381d702a10146012804d80fe0042023cd7b19d6329401280111a361b946b04025808e18840124047808e0134866809b1b022dc401280cb00a202345f24051808e026c6c08051008e01348668d7b013636043558ae3004a032c3908829006e15146b040518c76361a026c0b9004900ee76182af07621262012c047002200340128b71005319bc022402580520034008802301361c3430a803b08de002c36f843f004a) (ReplayFast.packedGroup 6 0x411b405580020152083c0012679041600084b6820700040bc410180020a2a07fc00106cd03f600083b48037000400d40fb8002197a07cc00112bd03de000829881e700043a440f180022342077c0010f5d03b6000872481d700041ab40e58002483a071c00107d10386000816481bb0004a6e40db8002307206cc0011dad035e00090ce81ab000486640d3800226f2068c0011935033e0008d68819b000463940cb800233ca063c0011871030e0008bd08183000469d40bf8002355a05ec00119a902ee0008d4c816b000453040b380022b3a058c00115d502be0008a78815b000457b40ab800233f2053c00118c102960008d928147000452340a1800235ca04fc00116ed025e0008bec812b00045da409380022fda048c00118ad023e0008cb6811b0004647408980022e8a043c001156501be0008aa080d70004599406580022d7202bc00117b5014e0008b6680770004587403980022d02018c00115b100860008a8c802b00040108715002a2bdc02694c0802b0004010864b055e003465b802502ea05840188d932a26185c2f98a1b2646005470d82768063000465b8025004217341568c6080432134000802115ee2dfc0068cb717ee0d3402081d7047a006c6f58833107a1c543da877f0d9231849eb94110602070405d8595248e441c01a8d57013a035c7ff81691df10086006861d0066003200fc00118c2019409b84ec802f2dfc000c0e3000100262aa80248003015c004800100a6007c01a8bf11f5a3b02004c00100a6007c539400180a6000404b801f1b1600942b680b48003192c03592d310ca48bc3578053003e00942b98001055e015c1e784b32a26185c32986031dc6202488e8015072e15a40d0842f247a157c1cc8bff007614fc29589f9002d000603580530012015c01a80008013014c00f9219004a00c40e98057096600247d68ec100420232004c71325a62194917886d0f1e007c91e800904320a4c01c86531dc6202488e856901ee0bf2035c01f00a601ac57292d310ce1aa4093832324de351c0438057003e0ab467690ad0caa01ba043c01f0fc6036c62884ab02ad01ae0358591004901ae969886d0eba014c018801f00d61f8c544845d0cb501ae029801f1536007c156930f1559014e043806a8043007c0108052810f0284051406f8c2e3622035c06b003e01bc1568089024e33b418f80a703c2021c85b8e48811b23346574089804a4b4c43787771b3a021e28792b9031101be04880da80d7015c019c56524e204ac01a89c48063038c0198589003e1b445968057006a2d5c0358031167a027c197800500dd00c600f8a5b0066015c01a8b570aae1abc36885212936520c43782e30eee0ab401b8545006101ae02b801f165a00cc68d8b63261e518c59e8ab5163900ce02b801f006601ac0038057003e2cf42598b2d00431c4c18f80210c72021a019c0890aba001c00f88b114b6015c259871525a621a40198b090c960abc76188870c2e00945968a1b02c20e5ca0d408980ae007c035c61d16e500ce00f86a9041a00d45ab401f80664b4c43388350142007c00081d31c6621a4012808f0d524b540354033811a096a00fc01f03a600ca00fc08f25a6007c43388350c8202242eb403391d2096c04786410142007c2e592d3007e219c41a80570576025400081d30b9e28d42d98033259a03cc36580930db900ce00f808f0c824b4c433883500ae0254050800103a6175c1c189e50b9e16e42dd85b3146a0f3c15d8865255248bc01f82d70596492c26e8e390dea009428786a70d960bbc0198ed9221e447413c84ea812b1594938924b27f9024e21186a6811f023c050801f012603442618091199233449698865245e334c01285710e0d02460268090812702fc050800103a64b4c43388351c66007c04782ad19a5023e1a692d310ca48bc43388350142172c368801f000a024c0478d391a96525c64640938142007c04a8c8d0c961c4c0498020812b4b4c43388350142030a047c9431c660e0c0e981af00010236156801e80434b4c438878527c6416c856401f811a02cc010801f0e2a015c18084b3011e15a44648ec48043023405985cb00ae02545d08ab5004229dc5f893d9179d025604680b325a6219c41a8e3303a64f5a047c7171d29023604680a1012a023c01240958b96028c00f408f8b962fc49698869011e1aa4052809481531594422812b138902962e580a380ae026e71b807e811b023c02b8035011a026c96988670d5200f4012409b8b962fc2046c057006a172c046864101610236354808f25a621a402b80350146026c046832f1525028e1d6809b1549021e1978086814300d402b409ba78a009204cc4bd09d61af4051921e812b211c9e28bc8811f172c02b8035011e02a4938812b03f5023e35780570a62015c37586d510ce20d421c8a8e811b0f940468095011d025e05c8056812b021c049c4b300ad023e1f2801f299a2e9a046c3e5299a0eb2043cec11d8a153c93e407f8a6201d2037cb7311162d8a026c04d0de60abc1b58264809b05bc08486f50de20d7c12a92ce80830134012804119ee32c40378af10aaa0c8c0b0808700fe316c19b94190f8e1d8c0f8407f80fe0032043ccb1004a01bc5788161009a010467b800d0246316c03fc6cd27ba0c049eb941100fe043c712406f808233dc0068d1b009b))) (q (ReplayFast.packedGroup 6 0x37400680eb0012018c00086ab00320274024802f0e3a1bbc38f875b0f0a1dd49558053088611a40bf8199004a3e7c03b883106660d4c14d801280a70004355800d01d6002400b80dd009200bc39088290dde1dd404e843102fe00942c98161024d012600680eb001200048d980048043005c01080dd0091012e004805b0001008606e800d00021aac04a80c30e4e02ba00bc021001a005c075800900021aac00c80e50096025402b80af24ae1ae44a482931c02016404b404b802e00840728049800a00042db800d01d60024355831d020a00fc01c4031801a012a00bc021002d008e00c8053131202d200bc00d006a158c00c8011068600c495388030092009400b85710afa3e7401191fe809300d413840318022020a010c00d006a012a00fc01900cd006e00c80c10176031c34a808c802f0064039400d8032003401a861d000200849eb830127fa074c00b846301ba006c2da80e1003d008600b800d0172003400c823d00c201d4070861d006a037494680010d560084024803080eb187401a92710806460c16280a880c3003430e80171045012600480190e461ddc2a281090049008600c8021016100c600d8097024e0244080809f066e0ae416f828d1bd500860108031296e01ba01fc0070002002450b87d3007e4f9407d403f801217aa00ec1d7003900de377877f0e421f4c4e9807511c5000e3208002805b000431d8004803f0024159401d81ce001200cc01d003e006400680db06860c24891401d8c3a185c00f80370a4e4ae4070801f0a4e4ae40048001003616d43558035006e037400c803f02061bbc38d87230eea1e8c3bb8e0b003e149c95c80090d6e00dc01a84e30706384461a8025023a00b40eb81f5012e02bc2fa8593003a060a016c009005a02d201fc01f0a4e4ae40048001003616d401a803701ba0aca016c0f90305007e31086150a5200643628049094e12fc00f836f007e1fca00fc52904c6006430a86c50092129c32b8341129a049409686ff097e444c3de86fb0df21b4c16582c706161ec4074802d270e007a024c0610c2a0122030d1eb0dea14a461a861b0d8a006425f803707de487413940498a523a7461a861b0d8a00641fb403f81be0ee49d8402d90b220740164019804e1b3401f84bf057601ec096806100924f5c000803f0022346c25f86cd00f604b403080eb097e00fc36682bb00f6004409681250092149c030803501ba03fc03c83bf201a1ff48ba801910c101e600d86ab1a36002438d879500f239741c18e9e8093031416580490275018603080c5107101ee366803f097e0aec0089231232a1bd405b40798aca006c03c802500f6157403c80250dea1be437d883f017602f4059856d26be0cbc0b0808080f703b4355864100fa03ec05a81610aba01ec04f407d8aba1904076854f0bbe011c02a82590c8210bc35585cb0d6e0cbc70f9393012e022c06b40798036158c035854f019a03d4044806f01da1aac2e5808d0c821c8c3bb808b0aba03442a2812680ef032c910804e80eb022404e808c80e7042406740698aa2154c05d402387b2008a032c07900450126349804880bb414403a404d8c3a026a024c04910b5012e00880da80174f94032400981e200240258035016a0034008800b0089012e06a80f10a4a29b2023c3850045010624a80228007000c000401f8cf6122c02e4017801a001442680010e2a0abc00b864b0c2e006c255867b0ca64704420815f111a007c24693cf004a0d8480c832b00360c0435b854129b2040200fc617002e12ac15787150c9619ec9b193ce802f0abc325801f1d8612d402590630c2e006ca8984a50082102438a802522e2005c9e78919008e266414e86fc8097007c30b801b0c960abca898ec3094a12d40208715009a009437e8017008f006c42680010c760abc3258047106628d40e98855253e1f84015404780361d3c32a87e70192031a020c8c7009639b200fc617055e1c549e7828f06c217cc3e44017813e213400082af0c9615b42ff401580fa008a007c50f1235001600b8003000a02fc00b800f00e602b2007c025002a02ac047832f002e1554a7a80a1001e00fc04c80a6800b005400b842f000a028400086410d56007c056802519de023a00fc017002a028c095801f014a054c01ec0110109007e00a80ab0dca023a00bc093003e02b401e850f008200d400a80ab0022005c0538e1902f60262020c03d003e02b404980bf00d2029403b8046807b007c0568093007a02fc2ad8069014a01040118077802a02ac30e801700020a5c03b40698ab600540558325000e0004088877f0f66005a01ec03d14da00d400f80d9015900f600f80ad007a03bc034803501b3044c04cc015015603647154069802a02ac0528093064a02fc02080230a4e03dc08788808083005405583251b6e1254355806900020cc4085403d803e02b400a80ab0126001c29885250002028401e80bf15f2010201ec00700021aac01180e5003e02b400a80ab01260c9421780250d72155401e85710e3e3e14407915d25560ccc04c401f8126425c00080e50d560094047810d0aa2154c05280bf006a07a45368525014215c425e8011003d044e00880a6821f0a5c00b410d802a02ac19287210fa6274c00b410b804e029a020c7d3002e274c047400180020102022c0010089021600080848213) (q (ReplayFast.packedGroup 5 0x4003861d004e003400c830900e2007a000c00d000a0024071802d004a004400b800300021aac00c804d025601a406b849b0e3e143c00792a909d6033a004c005005a005400b80010d56003400480eb00260cbc07d80fd006e01ba009c005001a03ac004802d004a005400086ab00323e140258056800b00b4012801100021aac00680190036002407680051f0a00840684005803600043558015001a03b401680090e3e4aac0128029002615c471d80048037004400b804d1c6e006401280d70afa15940088017000604ac0d7805d07da100483b89cd1f5e052c8594013802a005c197808c80230074008800d01da00240098015002e000400c801b0c82030405980bb297e031a00dc013002e0004355871d00361d540238943000900760098017003238dc29c805c80271c4c2ae80170006003400c801100620d0c1018887002601448e58459004a3e1c032802300d5005600680010d5600640278017017a19040178009003a03b4015801501961574325871300220d7437e402f805e005c026800d003201440228038805f003400b80bd0032013c065855700561ea40208031069500ae006805501990076000800d002e02f43208019009e1aac06680e3003a032c2ab80550029007600e800d002e034c03f8012803b003404a8001002e02f4320800901d600ac01c802f003900ae00680eb010e00243208019009e1aac065872100d900a600c832f01a1005e00c8017004a035c2be8035001a00440214017802e1c4c01a8563003209c493380510275005e00b80350ac60004355800d003203ac00880510c92056401883431f0e019401d80390c8600fa00bc035003238dc095925100a20b3a00ac0410029000e00180190052005c53340298066000c000800d035e0e0c014803524e2013402a81d3063e009400280f300d2039a014c003025638dc015802924f6006429c8003001a00f2019c03300060004006808900920044042812b1c6e00ac014927b003214e2024c1af070604ac2b28019006a49c4026808d03a6041c0c6815b004a370c0024033800608cc5338019002f00cc028401394ce002e00c80508007002400086ab001a006400b800b01da004c068808d00061c7c955802523e60012009c017001a006400980bd018202cc19789890049004e00980010d56002c0018021801a0154004805e8027002c00680010d56002407680030e3e48bc38e875502221e041198019008e00c4008928d1d3e4e4c3848e0b2366175c23a868d036e088c18a400b8042003407e8021001a002c043832f00dd002e00b80dd001a03ac00480010d56004c05e86ef0f0a002a009c021002e) (ReplayFast.packedGroup 1 0x30032014400082b10002001431087fe800b448c000826300020ac400180051ea2019479c400580162f5a001c6210003)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok40685 : (runProg 6 (evenMask 217) (s40685,get4 s40685 0) p40685).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1.H3 := by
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
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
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
  have Z259 := (m.upC 5 0 [7, 1, 21] (by decide))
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
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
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
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z395 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z404 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z405 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z465 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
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
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z603 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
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
  have Z660 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z674 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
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
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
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
  have Z868 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z880 := (m.upC 17 0 [19, 1, 49] (by decide))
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
  have Z917 := (m.sepC 18 (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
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
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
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
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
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
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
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
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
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
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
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
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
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
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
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
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1767 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1768 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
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
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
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
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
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
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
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
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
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
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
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
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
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
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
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
  have Z2515 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2516 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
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
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2590 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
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
  have Z2648 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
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
  have Z2933 := (m.upC 56 0 [57, 58] (by decide))
  have Z2935 := (m.upC 56 0 [57, 48] (by decide))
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
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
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
  have Z3102 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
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
  have Z3228 := (m.upC 62 0 [58, 54, 46] (by decide))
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
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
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
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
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
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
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
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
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
  have Z3939 := (m.poolC true [42] [2, 4] 1 0 (by decide))
  have Z3955 := (m.poolC true [50] [2, 4] 1 0 (by decide))
  have Z4050 := (m.poolC true [13, 19] [2] 1 0 (by decide))
  have Z4051 := (m.poolC true [13, 19] [4] 0 0 (by decide))
  have Z4052 := (m.poolC true [13, 19] [4] 0 1 (by decide))
  have Z4055 := (m.poolC true [13, 21] [4] 0 0 (by decide))
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4062 := (m.poolC true [13, 26] [2] 1 0 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4066 := (m.poolC true [13, 28] [2] 1 0 (by decide))
  have Z4067 := (m.poolC true [13, 28] [4] 0 0 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4070 := (m.poolC true [13, 31] [2] 1 0 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4072 := (m.poolC true [13, 31] [4] 0 1 (by decide))
  have Z4074 := (m.poolC true [13, 35] [2] 1 0 (by decide))
  have Z4076 := (m.poolC true [13, 35] [4] 0 1 (by decide))
  have Z4080 := (m.poolC true [13, 37] [4] 0 1 (by decide))
  have Z4086 := (m.poolC true [13, 42] [2] 1 0 (by decide))
  have Z4087 := (m.poolC true [13, 42] [4] 0 0 (by decide))
  have Z4088 := (m.poolC true [13, 42] [4] 0 1 (by decide))
  have Z4091 := (m.poolC true [13, 44] [4] 0 0 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4095 := (m.poolC true [13, 47] [4] 0 0 (by decide))
  have Z4096 := (m.poolC true [13, 47] [4] 0 1 (by decide))
  have Z4099 := (m.poolC true [13, 49] [4] 0 0 (by decide))
  have Z4100 := (m.poolC true [13, 49] [4] 0 1 (by decide))
  have Z4103 := (m.poolC true [13, 50] [4] 0 0 (by decide))
  have Z4107 := (m.poolC true [13, 52] [4] 0 0 (by decide))
  have Z4108 := (m.poolC true [13, 52] [4] 0 1 (by decide))
  have Z4115 := (m.poolC true [13, 59] [4] 0 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4121 := (m.poolC true [19, 21] [2] 0 0 (by decide))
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
  have Z4142 := (m.poolC true [19, 35] [2] 1 0 (by decide))
  have Z4146 := (m.poolC true [19, 37] [2] 1 0 (by decide))
  have Z4148 := (m.poolC true [19, 37] [4] 0 1 (by decide))
  have Z4154 := (m.poolC true [19, 42] [2] 1 0 (by decide))
  have Z4158 := (m.poolC true [19, 44] [2] 1 0 (by decide))
  have Z4159 := (m.poolC true [19, 44] [4] 0 0 (by decide))
  have Z4160 := (m.poolC true [19, 44] [4] 0 1 (by decide))
  have Z4162 := (m.poolC true [19, 47] [2] 1 0 (by decide))
  have Z4166 := (m.poolC true [19, 49] [2] 1 0 (by decide))
  have Z4167 := (m.poolC true [19, 49] [4] 0 0 (by decide))
  have Z4170 := (m.poolC true [19, 50] [2] 1 0 (by decide))
  have Z4171 := (m.poolC true [19, 50] [4] 0 0 (by decide))
  have Z4174 := (m.poolC true [19, 52] [2] 1 0 (by decide))
  have Z4176 := (m.poolC true [19, 52] [4] 0 1 (by decide))
  have Z4182 := (m.poolC true [19, 59] [2] 1 0 (by decide))
  have Z4183 := (m.poolC true [19, 59] [4] 0 0 (by decide))
  have Z4184 := (m.poolC true [19, 59] [4] 0 1 (by decide))
  have Z4195 := (m.poolC true [21, 26] [4] 0 0 (by decide))
  have Z4196 := (m.poolC true [21, 26] [4] 0 1 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4206 := (m.poolC true [21, 35] [2] 1 0 (by decide))
  have Z4208 := (m.poolC true [21, 35] [4] 0 1 (by decide))
  have Z4210 := (m.poolC true [21, 37] [2] 1 0 (by decide))
  have Z4212 := (m.poolC true [21, 37] [4] 0 1 (by decide))
  have Z4220 := (m.poolC true [21, 42] [4] 0 1 (by decide))
  have Z4223 := (m.poolC true [21, 44] [4] 0 0 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4226 := (m.poolC true [21, 47] [2] 1 0 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4228 := (m.poolC true [21, 47] [4] 0 1 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4235 := (m.poolC true [21, 50] [4] 0 0 (by decide))
  have Z4236 := (m.poolC true [21, 50] [4] 0 1 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4313 := (m.poolC true [26, 28] [2] 0 0 (by decide))
  have Z4315 := (m.poolC true [26, 28] [4] 0 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4318 := (m.poolC true [26, 31] [2] 1 0 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4324 := (m.poolC true [26, 35] [4] 0 1 (by decide))
  have Z4328 := (m.poolC true [26, 37] [4] 0 1 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4336 := (m.poolC true [26, 42] [4] 0 1 (by decide))
  have Z4338 := (m.poolC true [26, 44] [2] 1 0 (by decide))
  have Z4339 := (m.poolC true [26, 44] [4] 0 0 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4343 := (m.poolC true [26, 47] [4] 0 0 (by decide))
  have Z4344 := (m.poolC true [26, 47] [4] 0 1 (by decide))
  have Z4347 := (m.poolC true [26, 49] [4] 0 0 (by decide))
  have Z4348 := (m.poolC true [26, 49] [4] 0 1 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4351 := (m.poolC true [26, 50] [4] 0 0 (by decide))
  have Z4354 := (m.poolC true [26, 52] [2] 1 0 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4363 := (m.poolC true [26, 59] [4] 0 0 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4370 := (m.poolC true [28, 31] [2] 1 0 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4376 := (m.poolC true [28, 35] [4] 0 1 (by decide))
  have Z4379 := (m.poolC true [28, 37] [4] 0 0 (by decide))
  have Z4380 := (m.poolC true [28, 37] [4] 0 1 (by decide))
  have Z4387 := (m.poolC true [28, 42] [4] 0 0 (by decide))
  have Z4390 := (m.poolC true [28, 44] [2] 1 0 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4394 := (m.poolC true [28, 47] [2] 1 0 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4400 := (m.poolC true [28, 49] [4] 0 1 (by decide))
  have Z4402 := (m.poolC true [28, 50] [2] 1 0 (by decide))
  have Z4403 := (m.poolC true [28, 50] [4] 0 0 (by decide))
  have Z4404 := (m.poolC true [28, 50] [4] 0 1 (by decide))
  have Z4405 := (m.poolC true [28, 52] [2] 0 0 (by decide))
  have Z4406 := (m.poolC true [28, 52] [2] 1 0 (by decide))
  have Z4407 := (m.poolC true [28, 52] [4] 0 0 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4414 := (m.poolC true [28, 59] [2] 1 0 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4424 := (m.poolC true [31, 35] [4] 0 1 (by decide))
  have Z4426 := (m.poolC true [31, 37] [2] 1 0 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4435 := (m.poolC true [31, 42] [4] 0 0 (by decide))
  have Z4439 := (m.poolC true [31, 44] [4] 0 0 (by decide))
  have Z4440 := (m.poolC true [31, 44] [4] 0 1 (by decide))
  have Z4442 := (m.poolC true [31, 47] [2] 1 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4445 := (m.poolC true [31, 49] [2] 0 0 (by decide))
  have Z4446 := (m.poolC true [31, 49] [2] 1 0 (by decide))
  have Z4447 := (m.poolC true [31, 49] [4] 0 0 (by decide))
  have Z4448 := (m.poolC true [31, 49] [4] 0 1 (by decide))
  have Z4450 := (m.poolC true [31, 50] [2] 1 0 (by decide))
  have Z4451 := (m.poolC true [31, 50] [4] 0 0 (by decide))
  have Z4453 := (m.poolC true [31, 52] [2] 0 0 (by decide))
  have Z4455 := (m.poolC true [31, 52] [4] 0 0 (by decide))
  have Z4456 := (m.poolC true [31, 52] [4] 0 1 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4463 := (m.poolC true [31, 59] [4] 0 0 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4470 := (m.poolC true [35, 37] [2] 1 0 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4480 := (m.poolC true [35, 42] [4] 0 1 (by decide))
  have Z4482 := (m.poolC true [35, 44] [2] 1 0 (by decide))
  have Z4484 := (m.poolC true [35, 44] [4] 0 1 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4488 := (m.poolC true [35, 47] [4] 0 1 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4495 := (m.poolC true [35, 50] [4] 0 0 (by decide))
  have Z4498 := (m.poolC true [35, 52] [2] 1 0 (by decide))
  have Z4500 := (m.poolC true [35, 52] [4] 0 1 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4508 := (m.poolC true [35, 59] [4] 0 1 (by decide))
  have Z4518 := (m.poolC true [37, 42] [2] 1 0 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4526 := (m.poolC true [37, 47] [2] 1 0 (by decide))
  have Z4528 := (m.poolC true [37, 47] [4] 0 1 (by decide))
  have Z4531 := (m.poolC true [37, 49] [4] 0 0 (by decide))
  have Z4532 := (m.poolC true [37, 49] [4] 0 1 (by decide))
  have Z4534 := (m.poolC true [37, 50] [2] 1 0 (by decide))
  have Z4535 := (m.poolC true [37, 50] [4] 0 0 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4540 := (m.poolC true [37, 52] [4] 0 1 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4592 := (m.poolC true [42, 44] [4] 0 1 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4595 := (m.poolC true [42, 47] [4] 0 0 (by decide))
  have Z4597 := (m.poolC true [42, 49] [2] 0 0 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4603 := (m.poolC true [42, 50] [4] 0 0 (by decide))
  have Z4604 := (m.poolC true [42, 50] [4] 0 1 (by decide))
  have Z4606 := (m.poolC true [42, 52] [2] 1 0 (by decide))
  have Z4607 := (m.poolC true [42, 52] [4] 0 0 (by decide))
  have Z4608 := (m.poolC true [42, 52] [4] 0 1 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4615 := (m.poolC true [42, 59] [4] 0 0 (by decide))
  have Z4616 := (m.poolC true [42, 59] [4] 0 1 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4628 := (m.poolC true [44, 49] [4] 0 1 (by decide))
  have Z4630 := (m.poolC true [44, 50] [2] 1 0 (by decide))
  have Z4631 := (m.poolC true [44, 50] [4] 0 0 (by decide))
  have Z4635 := (m.poolC true [44, 52] [4] 0 0 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4642 := (m.poolC true [44, 59] [2] 1 0 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4651 := (m.poolC true [47, 49] [4] 0 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4655 := (m.poolC true [47, 50] [4] 0 0 (by decide))
  have Z4658 := (m.poolC true [47, 52] [2] 1 0 (by decide))
  have Z4659 := (m.poolC true [47, 52] [4] 0 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4675 := (m.poolC true [49, 50] [4] 0 0 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4680 := (m.poolC true [49, 52] [4] 0 1 (by decide))
  have Z4687 := (m.poolC true [49, 59] [4] 0 0 (by decide))
  have Z4695 := (m.poolC true [50, 52] [4] 0 0 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4703 := (m.poolC true [50, 59] [4] 0 0 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4715 := (m.poolC true [52, 59] [4] 0 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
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
  have Z4928 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [13, 35, 52] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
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
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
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
  have Z5094 := (m.poolC true [19, 26, 44] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [19, 26, 52] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [19, 28, 42] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [19, 28, 49] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [19, 28, 50] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [19, 28, 52] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [19, 31, 52] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [19, 35, 52] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [19, 37, 50] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [19, 37, 52] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [19, 42, 49] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [19, 42, 50] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [19, 44, 49] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [19, 44, 50] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [19, 44, 52] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [19, 47, 52] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [19, 50, 52] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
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
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 52] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 35, 52] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [28, 42, 50] [] 0 0 (by decide))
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
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 52] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [35, 42, 50] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [35, 44, 50] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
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
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 52] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 52] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5874 := (m.poolC false [3] [57, 60] 0 1 (by decide))
  have Z5878 := (m.poolC false [5] [57, 60] 0 1 (by decide))
  have Z5886 := (m.poolC false [10] [57, 60] 0 1 (by decide))
  have Z5894 := (m.poolC false [15] [57, 60] 0 1 (by decide))
  have Z5898 := (m.poolC false [17] [57, 60] 0 1 (by decide))
  have Z5906 := (m.poolC false [20] [57, 60] 0 1 (by decide))
  have Z5910 := (m.poolC false [23] [57, 60] 0 1 (by decide))
  have Z5918 := (m.poolC false [30] [57, 60] 0 1 (by decide))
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
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6061 := (m.poolC false [5, 27] [57] 0 0 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6072 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6140 := (m.poolC false [9, 33] [60] 0 1 (by decide))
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
  have Z6245 := (m.poolC false [12, 20] [57] 0 0 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [12, 27] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6264 := (m.poolC false [12, 33] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [12, 34] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [12, 39] [60] 0 1 (by decide))
  have Z6281 := (m.poolC false [12, 46] [57] 0 0 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6308 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6309 := (m.poolC false [15, 27] [57] 0 0 (by decide))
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
  have Z6504 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6520 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6533 := (m.poolC false [27, 30] [57] 0 0 (by decide))
  have Z6536 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6544 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6548 := (m.poolC false [27, 36] [60] 0 1 (by decide))
  have Z6552 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6556 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6577 := (m.poolC false [30, 36] [57] 0 0 (by decide))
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
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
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
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 12, 46] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 36] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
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
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 30, 46] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 30, 54] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 36, 46] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 46, 54] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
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
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 54] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 36] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 33, 54] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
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
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 23, 36] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 36, 46] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 36] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 27] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 20, 46] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 23, 27] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 23, 36] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 36] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 36] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 46] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 20] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 36] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 46] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 20, 30] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 20, 36] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 20, 43] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 20, 46] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 23, 36] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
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
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 36] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 36] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 36, 39] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 36, 43] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 36, 46] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 36, 54] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 46, 54] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 30, 36] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 43, 54] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [20, 27, 30] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [20, 27, 46] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [20, 27, 54] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 30, 36] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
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
  have Z7756 := (m.poolC false [27, 36, 46] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 46, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [36, 43, 46] [] 0 0 (by decide))
  intro h12 h16 h28 h63 h64 h76 h80 h84 h90 h93 h94 h106 h109 h116 h117 h120 h127
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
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
  have u42 := (R u106 Z2136 106)
  have u52 := (R u116 Z2666 116)
  have u56 := (R u120 Z2878 120)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u122 := (R u126 (R u121 (R u106 Z2997 106) 121) 126)
  have u61 := (R u63 (R u62 (R u57 Z3125 57) 62) 63)
  have good : Claims4 f s40685 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z3671,Z6973,(R u1 Z5 1)⟩,⟨Z958,(R Z4606 u117 117),Z7791,Z958⟩,⟨Z1859,(R (R Z5423 u93 93) u109 109),Z1859,Z1859⟩,⟨(R u116 Z2646 116),Z6172,(R u116 Z2646 116),(R u116 Z2646 116)⟩⟩,⟨⟨(R Z190 u84 84),Z3878,(R Z7178 u28 28),(R Z190 u84 84)⟩,⟨(R u71 Z1163 71),Z4955,(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R u71 Z2013 71),(R (R Z5528 u93 93) u117 117),(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨(R u57 Z2936 57),(R Z6456 u28 28),(R u57 Z2936 57),(R u57 Z2936 57)⟩⟩,⟨⟨(R u1 Z389 1),(R (R Z4174 u84 84) u117 117),(R (R Z7408 u16 16) u80 80),(R u1 Z389 1)⟩,⟨(R u90 Z1421 90),(R Z5062 u84 84),(R u90 Z1421 90),(R u90 Z1421 90)⟩,⟨Z2233,(R Z5655 u109 109),Z2233,Z2233⟩,⟨(R u63 Z3229 63),Z6726,(R u63 Z3229 63),(R u63 Z3229 63)⟩⟩,⟨⟨Z677,(R Z4402 u93 93),Z7561,Z677⟩,⟨Z1706,(R Z5208 u93 93),Z1706,Z1706⟩,⟨(R (R Z2450 u109 109) u127 127),(R Z5826 u109 109),(R (R Z2450 u109 109) u127 127),(R (R Z2450 u109 109) u127 127)⟩,⟨Z3498,Z6834,Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3741,Z7017,(R u65 Z28 65)⟩,⟨Z1044,(R Z4644 u109 109),Z1044,Z1044⟩,⟨Z1897,Z5445,Z1897,Z1897⟩,⟨(R u120 (R u116 Z2709 116) 120),Z6248,(R u120 (R u116 Z2709 116) 120),(R u120 (R u116 Z2709 116) 120)⟩⟩,⟨⟨Z269,Z4062,Z7223,Z269⟩,⟨(R Z1205 u56 56),(R Z4977 u93 93),(R Z1205 u56 56),(R Z1205 u56 56)⟩,⟨Z2058,(R (R Z5561 u93 93) u109 109),Z2058,Z2058⟩,⟨(R u121 Z2961 121),Z6524,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R u90 Z472 90),(R Z4224 u109 109),(R (R Z7441 u16 16) u80 80),(R u90 Z472 90)⟩,⟨(R u62 Z1509 62),(R Z5100 u84 84),(R u62 Z1509 62),(R u62 Z1509 62)⟩,⟨(R u12 Z2261 12),(R Z5685 u109 109),(R u12 Z2261 12),(R u12 Z2261 12)⟩,⟨Z3321,Z6756,Z3321,Z3321⟩⟩,⟨⟨(R u7 Z725 7),(R Z4440 u109 109),Z7614,(R u7 Z725 7)⟩,⟨(R u106 Z1756 106),(R (R Z5231 u93 93) u117 117),(R u106 Z1756 106),(R u106 Z1756 106)⟩,⟨Z2488,(R (R Z5894 u16 16) u80 80),Z2488,Z2488⟩,⟨Z3527,Z6856,Z3527,Z3527⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3786,(R (R Z7074 u16 16) u80 80),(R u1 Z44 1)⟩,⟨Z1086,Z4703,Z1086,Z1086⟩,⟨Z1942,Z5476,Z1942,Z1942⟩,⟨(R u62 Z2789 62),(R (R (R Z6312 u16 16) u28 28) u80 80),(R u62 Z2789 62),(R u62 Z2789 62)⟩⟩,⟨⟨(R u7 Z315 7),Z4095,(R (R Z7295 u16 16) u80 80),(R u7 Z315 7)⟩,⟨(R u121 Z1276 121),(R Z4998 u117 117),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R u121 (R u106 Z2117 106) 121),Z5592,(R u121 (R u106 Z2117 106) 121),(R u121 (R u106 Z2117 106) 121)⟩,⟨(R u57 Z3034 57),Z6600,(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨(R Z540 u76 76),Z4324,(R (R Z7465 u16 16) u80 80),(R Z540 u76 76)⟩,⟨(R Z1600 u93 93),(R Z5125 u84 84),(R Z1600 u93 93),(R Z1600 u93 93)⟩,⟨Z2310,(R Z5727 u109 109),Z2310,Z2310⟩,⟨Z3375,(R (R Z6787 u16 16) u80 80),Z3375,Z3375⟩⟩,⟨⟨(R u65 Z843 65),Z4478,Z7714,(R u65 Z843 65)⟩,⟨Z1805,Z5253,Z1805,Z1805⟩,⟨(R u121 Z2541 121),Z5980,(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3591,(R (R Z6886 u16 16) u80 80),Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3837,Z7123,(R u7 (R u1 Z100 1) 7)⟩,⟨(R Z1126 u94 94),(R Z4919 u84 84),(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨Z1975,(R Z5504 u117 117),Z1975,Z1975⟩,⟨(R (R Z2877 u117 117) u127 127),Z6380,(R (R Z2877 u117 117) u127 127),(R (R Z2877 u117 117) u127 127)⟩⟩,⟨⟨(R u71 Z332 71),(R (R Z4135 u84 84) u93 93),Z7337,(R u71 Z332 71)⟩,⟨(R Z1364 u28 28),(R (R Z5032 u109 109) u117 117),(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨(R (R u106 Z2188 106) u122 122),Z5623,(R (R u106 Z2188 106) u122 122),(R (R u106 Z2188 106) u122 122)⟩,⟨(R u116 Z3114 116),Z6680,(R u116 Z3114 116),(R u116 Z3114 116)⟩⟩,⟨⟨Z609,Z4362,Z7494,Z609⟩,⟨(R (R Z1658 u80 80) u94 94),(R Z5158 u84 84),(R (R Z1658 u80 80) u94 94),(R (R Z1658 u80 80) u94 94)⟩,⟨(R u126 Z2390 126),(R Z5794 u109 109),(R u126 Z2390 126),(R u126 Z2390 126)⟩,⟨Z3437,Z6809,Z3437,Z3437⟩⟩,⟨⟨Z897,Z4528,(R Z7747 u28 28),Z897⟩,⟨Z1833,(R Z5287 u109 109),Z1833,Z1833⟩,⟨(R u116 Z2599 116),Z6048,(R u116 Z2599 116),(R u116 Z2599 116)⟩,⟨Z3633,Z6931,Z3633,Z3633⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3690,Z6979,(R u1 Z16 1)⟩,⟨(R Z968 u84 84),Z4615,Z7808,(R Z968 u84 84)⟩,⟨(R u116 Z1863 116),(R (R Z5427 u93 93) u117 117),(R u116 Z1863 116),(R u116 Z1863 116)⟩,⟨Z2655,Z6188,Z2655,Z2655⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),Z3882,(R (R Z7193 u16 16) u80 80),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u71 Z1171 71),Z4960,(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R u71 Z2021 71),(R Z5536 u93 93),(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R u57 Z2941 57),Z6472,(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨(R u1 Z404 1),(R Z4184 u84 84),(R (R Z7415 u16 16) u80 80),(R u1 Z404 1)⟩,⟨(R (R Z1445 u76 76) u84 84),(R Z5067 u84 84),(R (R Z1445 u76 76) u84 84),(R (R Z1445 u76 76) u84 84)⟩,⟨Z2239,(R Z5659 u117 117),Z2239,Z2239⟩,⟨(R (R u63 (R Z3233 u61 61) 63) u64 64),Z6735,(R (R u63 (R Z3233 u61 61) 63) u64 64),(R (R u63 (R Z3233 u61 61) 63) u64 64)⟩⟩,⟨⟨Z696,(R (R Z4406 u93 93) u117 117),Z7581,Z696⟩,⟨Z1735,Z5215,Z1735,Z1735⟩,⟨Z2454,Z5838,Z2454,Z2454⟩,⟨Z3505,(R Z6840 u28 28),Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3759,Z7042,(R u65 Z32 65)⟩,⟨Z1050,Z4655,Z1050,Z1050⟩,⟨(R (R Z1921 u109 109) u117 117),Z5449,(R (R Z1921 u109 109) u117 117),(R (R Z1921 u109 109) u117 117)⟩,⟨Z2729,Z6264,Z2729,Z2729⟩⟩,⟨⟨Z291,(R Z4068 u93 93),Z7244,Z291⟩,⟨(R u120 Z1212 120),(R Z4983 u109 109),(R u120 Z1212 120),(R u120 Z1212 120)⟩,⟨Z2067,(R Z5567 u93 93),Z2067,Z2067⟩,⟨(R u62 (R u57 Z2966 57) 62),(R Z6544 u28 28),(R u62 (R u57 Z2966 57) 62),(R u62 (R u57 Z2966 57) 62)⟩⟩,⟨⟨(R u106 Z484 106),Z4231,(R (R (R Z7447 u16 16) u28 28) u80 80),(R u106 Z484 106)⟩,⟨(R u62 Z1520 62),(R (R (R Z5107 u84 84) u93 93) u109 109),(R u62 Z1520 62),(R u62 Z1520 62)⟩,⟨(R u106 Z2271 106),Z5691,(R u106 Z2271 106),(R u106 Z2271 106)⟩,⟨Z3326,Z6761,Z3326,Z3326⟩⟩,⟨⟨(R u71 Z748 71),Z4446,Z7634,(R u71 Z748 71)⟩,⟨Z1765,Z5238,Z1765,Z1765⟩,⟨(R Z2502 u80 80),Z5918,(R Z2502 u80 80),(R Z2502 u80 80)⟩,⟨Z3534,Z6860,Z3534,Z3534⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3803,(R (R Z7078 u16 16) u80 80),(R u65 Z64 65)⟩,⟨Z1100,(R Z4904 u84 84),Z1100,Z1100⟩,⟨Z1952,(R Z5482 u109 109),Z1952,Z1952⟩,⟨(R u126 (R u120 Z2812 120) 126),(R (R Z6328 u16 16) u80 80),(R u126 (R u120 Z2812 120) 126),(R u126 (R u120 Z2812 120) 126)⟩⟩,⟨⟨(R u71 Z319 71),Z4103,(R (R Z7299 u16 16) u80 80),(R u71 Z319 71)⟩,⟨(R u90 Z1322 90),Z5006,(R u90 Z1322 90),(R u90 Z1322 90)⟩,⟨(R u106 Z2164 106),Z5599,(R u106 Z2164 106),(R u106 Z2164 106)⟩,⟨(R u121 Z3058 121),Z6620,(R u121 Z3058 121),(R u121 Z3058 121)⟩⟩,⟨⟨Z545,(R Z4338 u109 109),(R (R Z7471 u16 16) u80 80),Z545⟩,⟨(R Z1604 u127 127),(R Z5131 u84 84),(R Z1604 u127 127),(R Z1604 u127 127)⟩,⟨(R Z2319 u61 61),Z5733,(R Z2319 u61 61),(R Z2319 u61 61)⟩,⟨Z3384,(R (R Z6792 u16 16) u80 80),Z3384,Z3384⟩⟩,⟨⟨(R u65 Z851 65),Z4486,(R Z7733 u28 28),(R u65 Z851 65)⟩,⟨Z1815,Z5261,Z1815,Z1815⟩,⟨(R Z2556 u117 117),Z5996,(R Z2556 u117 117),(R Z2556 u117 117)⟩,⟨Z3596,Z6903,Z3596,Z3596⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3860,(R Z7130 u28 28),(R u71 (R u65 Z126 65) 71)⟩,⟨(R u7 Z1132 7),Z4925,(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u7 Z1984 7),(R (R Z5513 u93 93) u109 109),(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R u120 (R u116 Z2911 116) 120),Z6404,(R u120 (R u116 Z2911 116) 120),(R u120 (R u116 Z2911 116) 120)⟩⟩,⟨⟨(R u7 Z337 7),(R Z4142 u84 84),(R Z7356 u28 28),(R u7 Z337 7)⟩,⟨Z1373,(R Z5038 u117 117),Z1373,Z1373⟩,⟨Z2207,(R (R Z5628 u109 109) u117 117),Z2207,Z2207⟩,⟨(R u62 Z3191 62),Z6708,(R u62 Z3191 62),(R u62 Z3191 62)⟩⟩,⟨⟨Z623,(R Z4371 u93 93),(R Z7512 u28 28),Z623⟩,⟨(R u1 Z1672 1),(R (R Z5165 u84 84) u109 109),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2401,Z5800,Z2401,Z2401⟩,⟨Z3447,Z6813,Z3447,Z3447⟩⟩,⟨⟨Z909,Z4535,(R Z7754 u28 28),Z909⟩,⟨(R Z1844 u52 52),Z5293,(R Z1844 u52 52),(R Z1844 u52 52)⟩,⟨Z2629,(R Z6061 u28 28),Z2629,Z2629⟩,⟨Z3644,(R (R (R Z6936 u16 16) u28 28) u80 80),Z3644,Z3644⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3719,(R Z6995 u28 28),(R u65 Z20 65)⟩,⟨Z982,(R Z4627 u109 109),Z7826,Z982⟩,⟨Z1873,Z5434,Z1873,Z1873⟩,⟨(R u120 (R u116 Z2693 116) 120),Z6208,(R u120 (R u116 Z2693 116) 120),(R u120 (R u116 Z2693 116) 120)⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),Z3886,(R (R Z7197 u16 16) u80 80),(R u71 (R u65 Z221 65) 71)⟩,⟨Z1177,(R Z4967 u93 93),Z1177,Z1177⟩,⟨Z2030,(R (R Z5551 u93 93) u109 109),Z2030,Z2030⟩,⟨(R (R u57 Z2948 57) u61 61),Z6492,(R (R u57 Z2948 57) u61 61),(R (R u57 Z2948 57) u61 61)⟩⟩,⟨⟨(R u65 Z424 65),(R Z4200 u93 93),(R (R Z7425 u16 16) u80 80),(R u65 Z424 65)⟩,⟨Z1461,(R (R Z5088 u84 84) u93 93),Z1461,Z1461⟩,⟨Z2247,Z5674,Z2247,Z2247⟩,⟨(R u126 Z3303 126),Z6741,(R u126 Z3303 126),(R u126 Z3303 126)⟩⟩,⟨⟨(R Z703 u94 94),(R Z4415 u93 93),(R Z7591 u28 28),(R Z703 u94 94)⟩,⟨Z1744,(R Z5222 u93 93),Z1744,Z1744⟩,⟨(R (R Z2477 u16 16) u64 64),Z5845,(R (R Z2477 u16 16) u64 64),(R (R Z2477 u16 16) u64 64)⟩,⟨Z3514,(R Z6844 u28 28),Z3514,Z3514⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3763,Z7050,(R u1 Z36 1)⟩,⟨(R (R Z1075 u93 93) u117 117),Z4667,(R (R Z1075 u93 93) u117 117),(R (R Z1075 u93 93) u117 117)⟩,⟨Z1925,Z5457,Z1925,Z1925⟩,⟨(R Z2740 u61 61),Z6281,(R Z2740 u61 61),(R Z2740 u61 61)⟩⟩,⟨⟨Z295,Z4074,Z7273,Z295⟩,⟨(R u120 Z1224 120),(R Z4987 u117 117),(R u120 Z1224 120),(R u120 Z1224 120)⟩,⟨(R u120 Z2072 120),(R Z5575 u93 93),(R u120 Z2072 120),(R u120 Z2072 120)⟩,⟨(R u57 Z3020 57),(R Z6560 u28 28),(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R u12 Z496 12),Z4247,(R (R Z7455 u16 16) u80 80),(R u12 Z496 12)⟩,⟨(R u63 Z1560 63),(R (R (R Z5111 u84 84) u93 93) u117 117),(R u63 Z1560 63),(R u63 Z1560 63)⟩,⟨(R u106 Z2279 106),(R Z5698 u117 117),(R u106 Z2279 106),(R u106 Z2279 106)⟩,⟨Z3339,(R (R Z6779 u16 16) u80 80),Z3339,Z3339⟩⟩,⟨⟨Z811,Z4451,(R Z7651 u28 28),Z811⟩,⟨Z1773,Z5242,Z1773,Z1773⟩,⟨(R Z2506 u80 80),Z5934,(R Z2506 u80 80),(R Z2506 u80 80)⟩,⟨Z3550,Z6869,Z3550,Z3550⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3809,Z7099,(R u65 Z68 65)⟩,⟨Z1105,(R Z4909 u84 84),Z1105,Z1105⟩,⟨Z1963,Z5488,Z1963,Z1963⟩,⟨(R u126 Z2818 126),(R (R Z6345 u16 16) u80 80),(R u126 Z2818 126),(R u126 Z2818 126)⟩⟩,⟨⟨(R u71 Z324 71),Z4116,Z7308,(R u71 Z324 71)⟩,⟨(R (R u90 Z1338 90) u122 122),(R Z5021 u109 109),(R (R u90 Z1338 90) u122 122),(R (R u90 Z1338 90) u122 122)⟩,⟨(R u106 Z2173 106),Z5603,(R u106 Z2173 106),(R u106 Z2173 106)⟩,⟨Z3071,Z6640,Z3071,Z3071⟩⟩,⟨⟨(R u12 Z561 12),Z4343,(R (R Z7478 u16 16) u80 80),(R u12 Z561 12)⟩,⟨(R (R (R Z1629 u16 16) u28 28) u64 64),(R Z5136 u84 84),(R (R (R Z1629 u16 16) u28 28) u64 64),(R (R (R Z1629 u16 16) u28 28) u64 64)⟩,⟨(R u62 Z2351 62),(R Z5739 u117 117),(R u62 Z2351 62),(R u62 Z2351 62)⟩,⟨Z3390,(R Z6796 u28 28),Z3390,Z3390⟩⟩,⟨⟨Z859,Z4495,(R Z7737 u28 28),Z859⟩,⟨Z1819,Z5266,Z1819,Z1819⟩,⟨(R Z2583 u52 52),Z6012,(R Z2583 u52 52),(R Z2583 u52 52)⟩,⟨Z3614,Z6918,Z3614,Z3614⟩⟩⟩,⟨⟨⟨(R u12 Z155 12),Z3864,Z7151,(R u12 Z155 12)⟩,⟨(R u7 Z1141 7),Z4930,(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u7 Z1992 7),(R (R Z5517 u93 93) u117 117),(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u120 Z2920 120),Z6420,(R u120 Z2920 120),(R u120 Z2920 120)⟩⟩,⟨⟨(R u7 Z344 7),(R (R Z4158 u84 84) u109 109),(R (R Z7399 u16 16) u80 80),(R u7 Z344 7)⟩,⟨Z1377,Z5045,Z1377,Z1377⟩,⟨Z2220,(R Z5634 u117 117),Z2220,Z2220⟩,⟨(R u126 Z3195 126),Z6717,(R u126 Z3195 126),(R u126 Z3195 126)⟩⟩,⟨⟨(R (R Z650 u93 93) u109 109),(R Z4387 u93 93),(R Z7522 u28 28),(R (R Z650 u93 93) u109 109)⟩,⟨(R u65 Z1692 65),(R (R Z5170 u84 84) u109 109),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u63 Z2413 63),Z5809,(R u63 Z2413 63),(R u63 Z2413 63)⟩,⟨Z3454,Z6818,Z3454,Z3454⟩⟩,⟨⟨Z919,(R Z4590 u109 109),(R Z7763 u28 28),Z919⟩,⟨Z1849,(R Z5299 u117 117),Z1849,Z1849⟩,⟨(R Z2634 u52 52),Z6080,(R Z2634 u52 52),(R Z2634 u52 52)⟩,⟨Z3653,(R (R Z6940 u16 16) u80 80),Z3653,Z3653⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3735,(R Z7000 u28 28),(R u65 Z24 65)⟩,⟨(R (R Z996 u28 28) u52 52),(R (R Z4635 u109 109) u117 117),(R (R Z996 u28 28) u52 52),(R (R Z996 u28 28) u52 52)⟩,⟨Z1888,Z5438,Z1888,Z1888⟩,⟨(R u116 Z2700 116),Z6232,(R u116 Z2700 116),(R u116 Z2700 116)⟩⟩,⟨⟨Z247,(R Z4051 u84 84),Z7204,Z247⟩,⟨Z1194,(R Z4972 u93 93),Z1194,Z1194⟩,⟨Z2052,(R (R Z5555 u93 93) u117 117),Z2052,Z2052⟩,⟨(R u121 Z2957 121),Z6508,(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R u65 Z431 65),Z4210,(R (R (R Z7434 u16 16) u28 28) u80 80),(R u65 Z431 65)⟩,⟨(R Z1471 u61 61),(R (R Z5094 u84 84) u109 109),(R Z1471 u61 61),(R Z1471 u61 61)⟩,⟨(R u12 Z2251 12),(R Z5680 u109 109),(R u12 Z2251 12),(R u12 Z2251 12)⟩,⟨Z3317,Z6747,Z3317,Z3317⟩⟩,⟨⟨(R u7 Z719 7),Z4426,Z7605,(R u7 Z719 7)⟩,⟨Z1751,(R (R Z5227 u93 93) u109 109),Z1751,Z1751⟩,⟨Z2481,(R Z5864 u117 117),Z2481,Z2481⟩,⟨Z3521,Z6851,Z3521,Z3521⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3780,(R (R Z7070 u16 16) u80 80),(R u1 Z40 1)⟩,⟨Z1079,(R Z4680 u117 117),Z1079,Z1079⟩,⟨Z1929,Z5462,Z1929,Z1929⟩,⟨Z2772,(R (R Z6300 u16 16) u80 80),Z2772,Z2772⟩⟩,⟨⟨(R u7 Z305 7),Z4087,Z7283,(R u7 Z305 7)⟩,⟨(R u57 Z1248 57),(R Z4994 u109 109),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2078,Z5587,Z2078,Z2078⟩,⟨(R u63 (R u57 Z3030 57) 63),Z6580,(R u63 (R u57 Z3030 57) 63),(R u63 (R u57 Z3030 57) 63)⟩⟩,⟨⟨Z519,(R Z4316 u93 93),(R (R Z7461 u16 16) u80 80),Z519⟩,⟨(R u63 Z1571 63),(R (R Z5119 u84 84) u109 109),(R u63 Z1571 63),(R u63 Z1571 63)⟩,⟨(R Z2293 u76 76),(R Z5721 u117 117),(R Z2293 u76 76),(R Z2293 u76 76)⟩,⟨Z3353,(R (R (R Z6783 u16 16) u28 28) u80 80),Z3353,Z3353⟩⟩,⟨⟨(R u1 Z823 1),Z4462,(R Z7696 u28 28),(R u1 Z823 1)⟩,⟨Z1790,Z5249,Z1790,Z1790⟩,⟨(R u57 Z2515 57),Z5964,(R u57 Z2515 57),(R u57 Z2515 57)⟩,⟨Z3575,Z6875,Z3575,Z3575⟩⟩⟩,⟨⟨⟨Z87,Z3825,Z7110,Z87⟩,⟨Z1118,(R Z4914 u84 84),Z1118,Z1118⟩,⟨Z1969,(R Z5495 u117 117),Z1969,Z1969⟩,⟨(R u63 Z2840 63),Z6360,(R u63 Z2840 63),(R u63 Z2840 63)⟩⟩,⟨⟨(R u71 Z328 71),(R Z4130 u84 84),(R Z7322 u28 28),(R u71 Z328 71)⟩,⟨Z1352,Z5027,Z1352,Z1352⟩,⟨(R (R u106 Z2183 106) u122 122),Z5618,(R (R u106 Z2183 106) u122 122),(R (R u106 Z2183 106) u122 122)⟩,⟨(R (R (R Z3097 u28 28) u52 52) u64 64),Z6660,(R (R (R Z3097 u28 28) u52 52) u64 64),(R (R (R Z3097 u28 28) u52 52) u64 64)⟩⟩,⟨⟨(R (R (R u12 Z572 12) u16 16) u28 28),Z4350,(R (R Z7485 u16 16) u80 80),(R (R (R u12 Z572 12) u16 16) u28 28)⟩,⟨(R (R Z1653 u80 80) u94 94),(R Z5143 u84 84),(R (R Z1653 u80 80) u94 94),(R (R Z1653 u80 80) u94 94)⟩,⟨(R u62 Z2364 62),(R Z5789 u109 109),(R u62 Z2364 62),(R u62 Z2364 62)⟩,⟨Z3425,Z6802,Z3425,Z3425⟩⟩,⟨⟨Z880,Z4508,(R Z7742 u28 28),Z880⟩,⟨Z1825,Z5280,Z1825,Z1825⟩,⟨(R u116 Z2589 116),Z6036,(R u116 Z2589 116),(R u116 Z2589 116)⟩,⟨Z3618,(R Z6922 u28 28),Z3618,Z3618⟩⟩⟩,⟨⟨⟨(R u12 Z161 12),Z3874,Z7158,(R u12 Z161 12)⟩,⟨(R u7 Z1148 7),Z4935,(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u7 Z1997 7),(R (R Z5524 u93 93) u109 109),(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u120 Z2924 120),Z6436,(R u120 Z2924 120),(R u120 Z2924 120)⟩⟩,⟨⟨(R u71 Z366 71),(R Z4166 u84 84),(R (R Z7404 u16 16) u80 80),(R u71 Z366 71)⟩,⟨Z1390,(R Z5058 u84 84),Z1390,Z1390⟩,⟨Z2224,(R Z5643 u117 117),Z2224,Z2224⟩,⟨(R u126 Z3202 126),(R Z6721 u28 28),(R u126 Z3202 126),(R u126 Z3202 126)⟩⟩,⟨⟨Z660,(R Z4394 u93 93),Z7542,Z660⟩,⟨(R u65 Z1700 65),(R Z5181 u84 84),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2432,(R (R Z5819 u109 109) u117 117),Z2432,Z2432⟩,⟨Z3489,Z6830,Z3489,Z3489⟩⟩,⟨⟨Z938,Z4597,Z7772,Z938⟩,⟨(R u116 Z1854 116),(R Z5418 u93 93),(R u116 Z1854 116),(R u116 Z1854 116)⟩,⟨(R u116 Z2642 116),(R (R Z6112 u16 16) u80 80),(R u116 Z2642 116),(R u116 Z2642 116)⟩,⟨Z3665,Z6959,Z3665,Z3665⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3672,Z6975,(R u1 Z6 1)⟩,⟨(R Z964 u84 84),(R Z4607 u117 117),Z7798,(R Z964 u84 84)⟩,⟨(R u116 Z1860 116),(R Z5424 u93 93),(R u116 Z1860 116),(R u116 Z1860 116)⟩,⟨(R u116 Z2647 116),(R (R Z6176 u16 16) u80 80),(R u116 Z2647 116),(R u116 Z2647 116)⟩⟩,⟨⟨(R (R Z191 u76 76) u84 84),Z3879,(R (R Z7189 u16 16) u80 80),(R (R Z191 u76 76) u84 84)⟩,⟨(R u71 Z1165 71),Z4957,(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R u71 Z2016 71),(R Z5530 u93 93),(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R u57 Z2937 57),Z6460,(R u57 Z2937 57),(R u57 Z2937 57)⟩⟩,⟨⟨(R u1 Z392 1),(R (R Z4176 u84 84) u117 117),(R (R Z7411 u16 16) u80 80),(R u1 Z392 1)⟩,⟨(R u90 Z1424 90),(R Z5064 u84 84),(R u90 Z1424 90),(R u90 Z1424 90)⟩,⟨Z2236,Z5656,Z2236,Z2236⟩,⟨(R u63 Z3230 63),Z6727,(R u63 Z3230 63),(R u63 Z3230 63)⟩⟩,⟨⟨(R Z678 u16 16),(R Z4403 u93 93),(R Z7568 u28 28),(R Z678 u16 16)⟩,⟨Z1712,Z5209,Z1712,Z1712⟩,⟨(R (R Z2451 u109 109) u127 127),(R (R Z5828 u109 109) u117 117),(R (R Z2451 u109 109) u127 127),(R (R Z2451 u109 109) u127 127)⟩,⟨Z3500,Z6835,Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3752,Z7026,(R u65 Z29 65)⟩,⟨Z1046,Z4650,Z1046,Z1046⟩,⟨Z1898,(R Z5446 u109 109),Z1898,Z1898⟩,⟨(R u116 (R Z2716 u84 84) 116),Z6252,(R u116 (R Z2716 u84 84) 116),(R u116 (R Z2716 u84 84) 116)⟩⟩,⟨⟨Z270,Z4064,Z7227,Z270⟩,⟨(R Z1206 u56 56),Z4979,(R Z1206 u56 56),(R Z1206 u56 56)⟩,⟨(R u120 Z2059 120),(R (R (R Z5562 u93 93) u109 109) u117 117),(R u120 Z2059 120),(R u120 Z2059 120)⟩,⟨(R u121 Z2962 121),Z6532,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R u106 Z473 106),Z4226,(R (R (R Z7444 u16 16) u28 28) u80 80),(R u106 Z473 106)⟩,⟨(R u62 Z1510 62),(R (R Z5102 u84 84) u93 93),(R u62 Z1510 62),(R u62 Z1510 62)⟩,⟨(R u12 Z2262 12),Z5687,(R u12 Z2262 12),(R u12 Z2262 12)⟩,⟨Z3322,Z6757,Z3322,Z3322⟩⟩,⟨⟨(R u71 Z742 71),Z4442,Z7623,(R u71 Z742 71)⟩,⟨Z1757,(R Z5233 u93 93),Z1757,Z1757⟩,⟨Z2491,Z5898,Z2491,Z2491⟩,⟨Z3528,Z6857,Z3528,Z3528⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3787,(R (R Z7075 u16 16) u80 80),(R u1 Z45 1)⟩,⟨Z1088,Z4704,Z1088,Z1088⟩,⟨Z1948,(R Z5477 u117 117),Z1948,Z1948⟩,⟨(R u62 Z2790 62),(R (R Z6316 u16 16) u80 80),(R u62 Z2790 62),(R u62 Z2790 62)⟩⟩,⟨⟨(R u7 Z316 7),Z4096,(R (R Z7296 u16 16) u80 80),(R u7 Z316 7)⟩,⟨(R u121 Z1277 121),Z5000,(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R u121 (R u106 Z2119 106) 121),Z5593,(R u121 (R u106 Z2119 106) 121),(R u121 (R u106 Z2119 106) 121)⟩,⟨(R u121 Z3046 121),Z6604,(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨(R Z541 u76 76),Z4328,(R (R Z7468 u16 16) u80 80),(R Z541 u76 76)⟩,⟨(R (R Z1601 u93 93) u127 127),(R Z5127 u84 84),(R (R Z1601 u93 93) u127 127),(R (R Z1601 u93 93) u127 127)⟩,⟨Z2313,(R (R Z5728 u109 109) u117 117),Z2313,Z2313⟩,⟨Z3376,(R (R Z6788 u16 16) u80 80),Z3376,Z3376⟩⟩,⟨⟨(R u65 Z845 65),Z4480,Z7723,(R u65 Z845 65)⟩,⟨Z1808,(R Z5254 u117 117),Z1808,Z1808⟩,⟨(R u121 Z2542 121),Z5984,(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3593,Z6895,Z3593,Z3593⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3854,Z7124,(R u7 (R u1 Z101 1) 7)⟩,⟨(R Z1127 u94 94),Z4922,(R Z1127 u94 94),(R Z1127 u94 94)⟩,⟨Z1976,(R Z5509 u93 93),Z1976,Z1976⟩,⟨(R u120 (R u116 Z2905 116) 120),Z6384,(R u120 (R u116 Z2905 116) 120),(R u120 (R u116 Z2905 116) 120)⟩⟩,⟨⟨(R u71 Z333 71),(R (R Z4136 u84 84) u93 93),Z7340,(R u71 Z333 71)⟩,⟨(R Z1365 u28 28),(R Z5034 u109 109),(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨Z2189,(R Z5625 u109 109),Z2189,Z2189⟩,⟨(R u116 Z3115 116),Z6688,(R u116 Z3115 116),(R u116 Z3115 116)⟩⟩,⟨⟨Z615,Z4363,Z7497,Z615⟩,⟨Z1659,(R Z5159 u84 84),Z1659,Z1659⟩,⟨(R u126 (R u106 Z2391 106) 126),Z5796,(R u126 (R u106 Z2391 106) 126),(R u126 (R u106 Z2391 106) 126)⟩,⟨Z3443,Z6810,Z3443,Z3443⟩⟩,⟨⟨(R u90 Z899 90),Z4531,(R Z7749 u28 28),(R u90 Z899 90)⟩,⟨Z1836,(R (R Z5288 u109 109) u117 117),Z1836,Z1836⟩,⟨(R u116 Z2602 116),Z6052,(R u116 Z2602 116),(R u116 Z2602 116)⟩,⟨Z3635,(R (R Z6933 u16 16) u80 80),Z3635,Z3635⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3696,Z6981,(R u1 Z17 1)⟩,⟨Z971,Z4616,Z7812,Z971⟩,⟨(R u116 Z1864 116),(R Z5429 u93 93),(R u116 Z1864 116),(R u116 Z1864 116)⟩,⟨Z2658,Z6192,Z2658,Z2658⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),Z3883,(R (R Z7194 u16 16) u80 80),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u71 Z1172 71),Z4961,(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R u71 Z2022 71),(R Z5537 u93 93),(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R u57 Z2945 57),Z6476,(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨(R u1 Z405 1),Z4195,(R (R Z7417 u16 16) u80 80),(R u1 Z405 1)⟩,⟨Z1450,(R Z5068 u84 84),Z1450,Z1450⟩,⟨Z2240,Z5661,Z2240,Z2240⟩,⟨(R (R u63 (R Z3234 u61 61) 63) u64 64),Z6737,(R (R u63 (R Z3234 u61 61) 63) u64 64),(R (R u63 (R Z3234 u61 61) 63) u64 64)⟩⟩,⟨⟨(R (R Z699 u80 80) u94 94),(R (R Z4407 u93 93) u117 117),Z7584,(R (R Z699 u80 80) u94 94)⟩,⟨Z1739,Z5216,Z1739,Z1739⟩,⟨Z2455,(R Z5839 u117 117),Z2455,Z2455⟩,⟨Z3506,(R Z6841 u28 28),Z3506,Z3506⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3760,Z7044,(R u65 Z33 65)⟩,⟨(R Z1072 u117 117),(R Z4658 u117 117),(R Z1072 u117 117),(R Z1072 u117 117)⟩,⟨(R (R Z1922 u109 109) u117 117),(R Z5450 u117 117),(R (R Z1922 u109 109) u117 117),(R (R Z1922 u109 109) u117 117)⟩,⟨Z2731,Z6268,Z2731,Z2731⟩⟩,⟨⟨Z292,Z4070,(R Z7250 u28 28),Z292⟩,⟨(R u120 Z1217 120),Z4984,(R u120 Z1217 120),(R u120 Z1217 120)⟩,⟨(R u120 Z2068 120),(R (R Z5568 u93 93) u117 117),(R u120 Z2068 120),(R u120 Z2068 120)⟩,⟨(R u62 (R u57 Z2970 57) 62),(R Z6548 u28 28),(R u62 (R u57 Z2970 57) 62),(R u62 (R u57 Z2970 57) 62)⟩⟩,⟨⟨(R u106 (R u90 Z485 90) 106),Z4235,(R (R (R Z7448 u16 16) u28 28) u80 80),(R u106 (R u90 Z485 90) 106)⟩,⟨Z1553,(R (R Z5108 u84 84) u93 93),Z1553,Z1553⟩,⟨Z2273,Z5693,Z2273,Z2273⟩,⟨Z3331,(R (R Z6764 u16 16) u80 80),Z3331,Z3331⟩⟩,⟨⟨(R u71 Z749 71),Z4447,Z7639,(R u71 Z749 71)⟩,⟨Z1767,(R Z5239 u109 109),Z1767,Z1767⟩,⟨(R Z2503 u80 80),Z5922,(R Z2503 u80 80),(R Z2503 u80 80)⟩,⟨Z3545,Z6864,Z3545,Z3545⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3805,(R (R Z7079 u16 16) u80 80),(R u65 Z65 65)⟩,⟨Z1101,(R Z4906 u84 84),Z1101,Z1101⟩,⟨Z1954,(R Z5483 u109 109),Z1954,Z1954⟩,⟨(R u126 (R u120 Z2813 120) 126),(R (R Z6332 u16 16) u80 80),(R u126 (R u120 Z2813 120) 126),(R u126 (R u120 Z2813 120) 126)⟩⟩,⟨⟨(R u71 Z320 71),(R Z4107 u117 117),(R (R Z7300 u16 16) u80 80),(R u71 Z320 71)⟩,⟨(R u90 Z1328 90),Z5007,(R u90 Z1328 90),(R u90 Z1328 90)⟩,⟨(R u106 Z2166 106),(R Z5600 u109 109),(R u106 Z2166 106),(R u106 Z2166 106)⟩,⟨(R u121 Z3059 121),Z6628,(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨(R u12 Z548 12),(R Z4339 u109 109),(R (R Z7474 u16 16) u80 80),(R u12 Z548 12)⟩,⟨(R (R Z1605 u93 93) u127 127),(R Z5132 u84 84),(R (R Z1605 u93 93) u127 127),(R (R Z1605 u93 93) u127 127)⟩,⟨(R Z2320 u61 61),(R Z5734 u117 117),(R Z2320 u61 61),(R Z2320 u61 61)⟩,⟨Z3385,Z6793,Z3385,Z3385⟩⟩,⟨⟨(R u65 Z853 65),Z4488,(R Z7734 u28 28),(R u65 Z853 65)⟩,⟨Z1816,Z5262,Z1816,Z1816⟩,⟨Z2560,Z6000,Z2560,Z2560⟩,⟨Z3609,Z6905,Z3609,Z3609⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3861,(R Z7132 u28 28),(R u71 (R u65 Z127 65) 71)⟩,⟨(R u7 Z1135 7),Z4926,(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u7 Z1986 7),(R Z5514 u93 93),(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R u120 Z2914 120),Z6408,(R u120 Z2914 120),(R u120 Z2914 120)⟩⟩,⟨⟨(R u7 Z338 7),(R Z4146 u84 84),(R Z7359 u28 28),(R u7 Z338 7)⟩,⟨Z1374,Z5040,Z1374,Z1374⟩,⟨Z2210,(R Z5630 u109 109),Z2210,Z2210⟩,⟨(R u62 Z3192 62),Z6713,(R u62 Z3192 62),(R u62 Z3192 62)⟩⟩,⟨⟨Z625,(R Z4376 u93 93),Z7515,Z625⟩,⟨(R u1 Z1677 1),(R (R Z5166 u84 84) u109 109),(R u1 Z1677 1),(R u1 Z1677 1)⟩,⟨Z2402,Z5802,Z2402,Z2402⟩,⟨Z3449,Z6814,Z3449,Z3449⟩⟩,⟨⟨(R u90 Z910 90),(R Z4539 u117 117),(R Z7756 u28 28),(R u90 Z910 90)⟩,⟨Z1845,(R Z5294 u117 117),Z1845,Z1845⟩,⟨Z2630,Z6068,Z2630,Z2630⟩,⟨Z3645,(R (R Z6937 u16 16) u80 80),Z3645,Z3645⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3722,(R Z6996 u28 28),(R u65 Z21 65)⟩,⟨(R (R Z992 u28 28) u52 52),(R Z4628 u109 109),Z7827,(R (R Z992 u28 28) u52 52)⟩,⟨Z1876,(R Z5435 u109 109),Z1876,Z1876⟩,⟨(R u116 Z2694 116),Z6212,(R u116 Z2694 116),(R u116 Z2694 116)⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),Z3939,(R (R Z7198 u16 16) u80 80),(R u71 (R u65 Z231 65) 71)⟩,⟨Z1182,(R Z4968 u93 93),Z1182,Z1182⟩,⟨Z2035,(R Z5552 u93 93),Z2035,Z2035⟩,⟨(R u121 Z2954 121),(R Z6496 u28 28),(R u121 Z2954 121),(R u121 Z2954 121)⟩⟩,⟨⟨(R u65 Z427 65),Z4203,(R (R Z7428 u16 16) u80 80),(R u65 Z427 65)⟩,⟨Z1464,(R Z5089 u84 84),Z1464,Z1464⟩,⟨Z2248,Z5675,Z2248,Z2248⟩,⟨(R u126 (R u120 Z3304 120) 126),Z6742,(R u126 (R u120 Z3304 120) 126),(R u126 (R u120 Z3304 120) 126)⟩⟩,⟨⟨(R (R Z704 u80 80) u94 94),(R Z4416 u93 93),(R Z7592 u28 28),(R (R Z704 u80 80) u94 94)⟩,⟨(R u106 Z1746 106),(R Z5223 u93 93),(R u106 Z1746 106),(R u106 Z1746 106)⟩,⟨(R (R Z2478 u16 16) u64 64),(R Z5848 u117 117),(R (R Z2478 u16 16) u64 64),(R (R Z2478 u16 16) u64 64)⟩,⟨Z3515,(R Z6847 u28 28),Z3515,Z3515⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3775,(R (R Z7053 u16 16) u80 80),(R u1 Z37 1)⟩,⟨Z1076,Z4668,Z1076,Z1076⟩,⟨Z1926,Z5458,Z1926,Z1926⟩,⟨(R Z2741 u61 61),Z6284,(R Z2741 u61 61),(R Z2741 u61 61)⟩⟩,⟨⟨Z296,Z4076,Z7275,Z296⟩,⟨(R u120 Z1228 120),Z4989,(R u120 Z1228 120),(R u120 Z1228 120)⟩,⟨(R u120 Z2073 120),(R (R Z5577 u93 93) u117 117),(R u120 Z2073 120),(R u120 Z2073 120)⟩,⟨(R u57 Z3021 57),Z6572,(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨(R u12 Z497 12),Z4248,(R (R Z7456 u16 16) u80 80),(R u12 Z497 12)⟩,⟨(R u63 Z1562 63),(R (R Z5113 u84 84) u93 93),(R u63 Z1562 63),(R u63 Z1562 63)⟩,⟨(R u106 Z2280 106),Z5700,(R u106 Z2280 106),(R u106 Z2280 106)⟩,⟨Z3341,(R (R Z6780 u16 16) u80 80),Z3341,Z3341⟩⟩,⟨⟨(R u1 Z814 1),(R Z4453 u117 117),Z7654,(R u1 Z814 1)⟩,⟨Z1787,(R Z5243 u117 117),Z1787,Z1787⟩,⟨Z2507,Z5950,Z2507,Z2507⟩,⟨Z3551,Z6870,Z3551,Z3551⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3820,Z7100,(R u65 Z69 65)⟩,⟨Z1108,(R Z4910 u84 84),Z1108,Z1108⟩,⟨Z1965,Z5489,Z1965,Z1965⟩,⟨Z2825,(R (R Z6348 u16 16) u80 80),Z2825,Z2825⟩⟩,⟨⟨(R u71 Z325 71),(R Z4121 u84 84),Z7309,(R u71 Z325 71)⟩,⟨(R (R (R u90 Z1339 90) u94 94) u122 122),Z5022,(R (R (R u90 Z1339 90) u94 94) u122 122),(R (R (R u90 Z1339 90) u94 94) u122 122)⟩,⟨(R u106 Z2175 106),(R Z5604 u117 117),(R u106 Z2175 106),(R u106 Z2175 106)⟩,⟨(R (R Z3092 u52 52) u64 64),Z6644,(R (R Z3092 u52 52) u64 64),(R (R Z3092 u52 52) u64 64)⟩⟩,⟨⟨(R (R (R u12 Z569 12) u16 16) u28 28),Z4344,(R (R Z7479 u16 16) u80 80),(R (R (R u12 Z569 12) u16 16) u28 28)⟩,⟨(R (R (R Z1632 u16 16) u28 28) u64 64),(R (R Z5140 u84 84) u109 109),(R (R (R Z1632 u16 16) u28 28) u64 64),(R (R (R Z1632 u16 16) u28 28) u64 64)⟩,⟨(R u62 Z2356 62),Z5741,(R u62 Z2356 62),(R u62 Z2356 62)⟩,⟨Z3413,Z6798,Z3413,Z3413⟩⟩,⟨⟨Z864,(R Z4498 u117 117),(R Z7738 u28 28),Z864⟩,⟨Z1820,(R Z5277 u109 109),Z1820,Z1820⟩,⟨(R Z2584 u52 52),Z6016,(R Z2584 u52 52),(R Z2584 u52 52)⟩,⟨Z3615,Z6919,Z3615,Z3615⟩⟩⟩,⟨⟨⟨(R u12 Z156 12),Z3866,Z7153,(R u12 Z156 12)⟩,⟨(R u7 Z1143 7),Z4931,(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R u7 Z1993 7),(R Z5519 u93 93),(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u120 (R u116 Z2921 116) 120),Z6424,(R u120 (R u116 Z2921 116) 120),(R u120 (R u116 Z2921 116) 120)⟩⟩,⟨⟨(R u71 Z361 71),(R (R Z4159 u84 84) u109 109),(R (R Z7400 u16 16) u80 80),(R u71 Z361 71)⟩,⟨Z1384,(R Z5047 u117 117),Z1384,Z1384⟩,⟨Z2221,Z5636,Z2221,Z2221⟩,⟨(R u126 Z3197 126),Z6718,(R u126 Z3197 126),(R u126 Z3197 126)⟩⟩,⟨⟨(R (R Z651 u93 93) u109 109),(R (R Z4390 u93 93) u109 109),(R Z7525 u28 28),(R (R Z651 u93 93) u109 109)⟩,⟨(R u65 Z1694 65),(R Z5172 u84 84),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u63 Z2415 63),(R Z5812 u117 117),(R u63 Z2415 63),(R u63 Z2415 63)⟩,⟨Z3456,(R Z6819 u28 28),Z3456,Z3456⟩⟩,⟨⟨Z922,(R Z4592 u109 109),(R Z7767 u28 28),Z922⟩,⟨(R u116 Z1850 116),Z5301,(R u116 Z1850 116),(R u116 Z1850 116)⟩,⟨(R Z2635 u52 52),Z6084,(R Z2635 u52 52),(R Z2635 u52 52)⟩,⟨Z3656,(R (R Z6942 u16 16) u80 80),Z3656,Z3656⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3737,Z7003,(R u65 Z25 65)⟩,⟨Z1023,(R (R Z4636 u109 109) u117 117),Z1023,Z1023⟩,⟨Z1893,(R Z5439 u117 117),Z1893,Z1893⟩,⟨(R u120 (R u116 Z2703 116) 120),(R (R Z6236 u16 16) u80 80),(R u120 (R u116 Z2703 116) 120),(R u120 (R u116 Z2703 116) 120)⟩⟩,⟨⟨Z259,(R Z4052 u84 84),(R Z7205 u28 28),Z259⟩,⟨Z1196,(R Z4973 u93 93),Z1196,Z1196⟩,⟨(R Z2053 u56 56),(R Z5557 u93 93),(R Z2053 u56 56),(R Z2053 u56 56)⟩,⟨(R u121 Z2958 121),Z6512,(R u121 Z2958 121),(R u121 Z2958 121)⟩⟩,⟨⟨Z436,Z4212,(R (R Z7436 u16 16) u80 80),Z436⟩,⟨(R Z1472 u61 61),(R Z5095 u84 84),(R Z1472 u61 61),(R Z1472 u61 61)⟩,⟨(R u12 Z2252 12),(R Z5681 u109 109),(R u12 Z2252 12),(R u12 Z2252 12)⟩,⟨Z3318,(R (R Z6749 u16 16) u80 80),Z3318,Z3318⟩⟩,⟨⟨(R u7 Z720 7),Z4434,Z7607,(R u7 Z720 7)⟩,⟨(R u106 Z1752 106),(R Z5228 u93 93),(R u106 Z1752 106),(R u106 Z1752 106)⟩,⟨Z2482,Z5874,Z2482,Z2482⟩,⟨Z3522,Z6852,Z3522,Z3522⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3782,(R (R Z7071 u16 16) u80 80),(R u1 Z41 1)⟩,⟨Z1080,Z4687,Z1080,Z1080⟩,⟨Z1931,(R Z5473 u109 109),Z1931,Z1931⟩,⟨(R u62 Z2777 62),(R (R Z6304 u16 16) u80 80),(R u62 Z2777 62),(R u62 Z2777 62)⟩⟩,⟨⟨(R u7 Z306 7),Z4088,Z7287,(R u7 Z306 7)⟩,⟨(R u121 (R u90 Z1265 90) 121),Z4995,(R u121 (R u90 Z1265 90) 121),(R u121 (R u90 Z1265 90) 121)⟩,⟨Z2083,Z5589,Z2083,Z2083⟩,⟨(R u63 (R u57 Z3031 57) 63),Z6584,(R u63 (R u57 Z3031 57) 63),(R u63 (R u57 Z3031 57) 63)⟩⟩,⟨⟨Z531,Z4318,(R (R Z7462 u16 16) u80 80),Z531⟩,⟨Z1574,(R Z5120 u84 84),Z1574,Z1574⟩,⟨Z2299,Z5723,Z2299,Z2299⟩,⟨Z3359,(R (R Z6784 u16 16) u80 80),Z3359,Z3359⟩⟩,⟨⟨(R u1 Z828 1),Z4463,Z7707,(R u1 Z828 1)⟩,⟨Z1791,(R Z5250 u109 109),Z1791,Z1791⟩,⟨(R u57 Z2516 57),Z5968,(R u57 Z2516 57),(R u57 Z2516 57)⟩,⟨Z3578,Z6878,Z3578,Z3578⟩⟩⟩,⟨⟨⟨Z88,Z3830,Z7120,Z88⟩,⟨Z1121,(R Z4915 u84 84),Z1121,Z1121⟩,⟨Z1971,Z5497,Z1971,Z1971⟩,⟨(R u63 Z2842 63),(R Z6364 u28 28),(R u63 Z2842 63),(R u63 Z2842 63)⟩⟩,⟨⟨(R u71 Z329 71),(R Z4131 u84 84),Z7326,(R u71 Z329 71)⟩,⟨Z1358,(R Z5029 u109 109),Z1358,Z1358⟩,⟨(R (R u106 Z2185 106) u122 122),Z5619,(R (R u106 Z2185 106) u122 122),(R (R u106 Z2185 106) u122 122)⟩,⟨(R u116 Z3102 116),Z6664,(R u116 Z3102 116),(R u116 Z3102 116)⟩⟩,⟨⟨Z599,Z4351,(R (R Z7487 u16 16) u80 80),Z599⟩,⟨(R Z1654 u94 94),(R (R Z5144 u84 84) u117 117),(R Z1654 u94 94),(R Z1654 u94 94)⟩,⟨(R u62 Z2368 62),(R Z5790 u109 109),(R u62 Z2368 62),(R u62 Z2368 62)⟩,⟨Z3427,Z6805,Z3427,Z3427⟩⟩,⟨⟨(R Z885 u26 26),Z4518,(R Z7743 u28 28),(R Z885 u26 26)⟩,⟨Z1827,Z5283,Z1827,Z1827⟩,⟨(R u116 Z2590 116),Z6040,(R u116 Z2590 116),(R u116 Z2590 116)⟩,⟨Z3619,Z6923,Z3619,Z3619⟩⟩⟩,⟨⟨⟨Z164,Z3875,Z7163,Z164⟩,⟨(R u7 Z1149 7),(R Z4952 u93 93),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R u71 Z2007 71),(R Z5525 u93 93),(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨(R u120 Z2928 120),Z6440,(R u120 Z2928 120),(R u120 Z2928 120)⟩⟩,⟨⟨(R u71 Z367 71),(R Z4167 u84 84),(R (R Z7405 u16 16) u80 80),(R u71 Z367 71)⟩,⟨Z1391,(R (R Z5059 u84 84) u93 93),Z1391,Z1391⟩,⟨Z2225,Z5645,Z2225,Z2225⟩,⟨(R u126 Z3207 126),Z6723,(R u126 Z3207 126),(R u126 Z3207 126)⟩⟩,⟨⟨(R Z674 u16 16),(R Z4396 u93 93),Z7547,(R Z674 u16 16)⟩,⟨(R u65 Z1701 65),(R (R Z5183 u84 84) u117 117),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨Z2434,(R Z5821 u109 109),Z2434,Z2434⟩,⟨Z3491,Z6831,Z3491,Z3491⟩⟩,⟨⟨Z940,Z4602,Z7777,Z940⟩,⟨(R u116 Z1856 116),(R Z5419 u93 93),(R u116 Z1856 116),(R u116 Z1856 116)⟩,⟨(R u116 Z2643 116),Z6140,(R u116 Z2643 116),(R u116 Z2643 116)⟩,⟨Z3666,(R Z6961 u28 28),Z3666,Z3666⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3675,Z6976,(R u1 Z7 1)⟩,⟨(R Z966 u84 84),(R Z4608 u117 117),Z7799,(R Z966 u84 84)⟩,⟨(R u116 Z1861 116),(R Z5425 u93 93),(R u116 Z1861 116),(R u116 Z1861 116)⟩,⟨(R u116 Z2648 116),Z6180,(R u116 Z2648 116),(R u116 Z2648 116)⟩⟩,⟨⟨(R (R Z192 u76 76) u84 84),Z3880,(R (R Z7191 u16 16) u80 80),(R (R Z192 u76 76) u84 84)⟩,⟨(R u71 Z1167 71),(R Z4958 u109 109),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R u71 Z2018 71),(R (R Z5534 u93 93) u109 109),(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R u57 Z2939 57),Z6464,(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨(R u1 Z395 1),(R Z4182 u84 84),(R (R Z7412 u16 16) u80 80),(R u1 Z395 1)⟩,⟨Z1427,(R (R Z5065 u84 84) u109 109),Z1427,Z1427⟩,⟨Z2237,Z5657,Z2237,Z2237⟩,⟨(R u63 Z3231 63),Z6731,(R u63 Z3231 63),(R u63 Z3231 63)⟩⟩,⟨⟨Z683,(R Z4404 u93 93),Z7572,Z683⟩,⟨Z1724,Z5210,Z1724,Z1724⟩,⟨(R Z2452 u127 127),(R Z5830 u109 109),(R Z2452 u127 127),(R Z2452 u127 127)⟩,⟨Z3501,Z6838,Z3501,Z3501⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3754,Z7031,(R u65 Z30 65)⟩,⟨Z1047,Z4651,Z1047,Z1047⟩,⟨(R Z1919 u109 109),Z5447,(R Z1919 u109 109),(R Z1919 u109 109)⟩,⟨Z2722,(R Z6256 u28 28),Z2722,Z2722⟩⟩,⟨⟨Z288,(R Z4066 u93 93),Z7232,Z288⟩,⟨(R Z1207 u56 56),Z4980,(R Z1207 u56 56),(R Z1207 u56 56)⟩,⟨(R u120 Z2062 120),(R (R Z5564 u93 93) u109 109),(R u120 Z2062 120),(R u120 Z2062 120)⟩,⟨(R u121 Z2963 121),(R Z6533 u28 28),(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R u106 (R u90 Z476 90) 106),Z4227,(R (R (R Z7445 u16 16) u28 28) u80 80),(R u106 (R u90 Z476 90) 106)⟩,⟨(R u62 Z1515 62),(R (R Z5103 u84 84) u93 93),(R u62 Z1515 62),(R u62 Z1515 62)⟩,⟨(R u106 Z2269 106),Z5688,(R u106 Z2269 106),(R u106 Z2269 106)⟩,⟨Z3323,Z6759,Z3323,Z3323⟩⟩,⟨⟨(R u71 Z745 71),Z4443,Z7629,(R u71 Z745 71)⟩,⟨(R u106 Z1758 106),Z5235,(R u106 Z1758 106),(R u106 Z1758 106)⟩,⟨Z2497,Z5906,Z2497,Z2497⟩,⟨Z3530,Z6858,Z3530,Z3530⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3789,(R (R Z7076 u16 16) u80 80),(R u65 Z62 65)⟩,⟨Z1097,(R Z4715 u117 117),Z1097,Z1097⟩,⟨Z1949,Z5479,Z1949,Z1949⟩,⟨(R u62 Z2792 62),(R (R Z6320 u16 16) u80 80),(R u62 Z2792 62),(R u62 Z2792 62)⟩⟩,⟨⟨(R u7 Z317 7),Z4099,(R (R (R Z7297 u16 16) u28 28) u80 80),(R u7 Z317 7)⟩,⟨(R u90 Z1316 90),(R Z5004 u109 109),(R u90 Z1316 90),(R u90 Z1316 90)⟩,⟨(R u121 Z2123 121),(R Z5594 u117 117),(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u121 Z3047 121),Z6612,(R u121 Z3047 121),(R u121 Z3047 121)⟩⟩,⟨⟨(R Z543 u76 76),Z4334,(R (R Z7469 u16 16) u80 80),(R Z543 u76 76)⟩,⟨(R (R Z1602 u93 93) u127 127),(R Z5129 u84 84),(R (R Z1602 u93 93) u127 127),(R (R Z1602 u93 93) u127 127)⟩,⟨(R Z2316 u61 61),(R Z5730 u109 109),(R Z2316 u61 61),(R Z2316 u61 61)⟩,⟨Z3378,(R (R Z6789 u16 16) u80 80),Z3378,Z3378⟩⟩,⟨⟨(R u65 Z847 65),(R Z4482 u109 109),Z7727,(R u65 Z847 65)⟩,⟨Z1813,Z5256,Z1813,Z1813⟩,⟨(R u121 Z2547 121),Z5988,(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3594,Z6896,Z3594,Z3594⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3858,(R Z7128 u28 28),(R u71 (R u65 Z115 65) 71)⟩,⟨(R Z1128 u94 94),(R Z4923 u93 93),(R Z1128 u94 94),(R Z1128 u94 94)⟩,⟨Z1977,(R Z5510 u93 93),Z1977,Z1977⟩,⟨(R u120 (R u116 Z2909 116) 120),Z6392,(R u120 (R u116 Z2909 116) 120),(R u120 (R u116 Z2909 116) 120)⟩⟩,⟨⟨Z334,(R Z4138 u84 84),(R Z7343 u28 28),Z334⟩,⟨Z1370,Z5036,Z1370,Z1370⟩,⟨Z2194,(R Z5626 u109 109),Z2194,Z2194⟩,⟨(R u116 Z3117 116),Z6692,(R u116 Z3117 116),(R u116 Z3117 116)⟩⟩,⟨⟨Z620,Z4364,Z7501,Z620⟩,⟨(R u1 Z1663 1),(R Z5160 u84 84),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u126 (R u106 Z2393 106) 126),Z5797,(R u126 (R u106 Z2393 106) 126),(R u126 (R u106 Z2393 106) 126)⟩,⟨Z3445,Z6811,Z3445,Z3445⟩⟩,⟨⟨(R u90 Z907 90),Z4532,(R Z7750 u28 28),(R u90 Z907 90)⟩,⟨(R Z1839 u52 52),(R Z5290 u109 109),(R Z1839 u52 52),(R Z1839 u52 52)⟩,⟨(R Z2611 u122 122),Z6056,(R Z2611 u122 122),(R Z2611 u122 122)⟩,⟨Z3641,(R (R Z6934 u16 16) u80 80),Z3641,Z3641⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3716,Z6988,(R u1 Z18 1)⟩,⟨Z973,(R Z4623 u109 109),Z7823,Z973⟩,⟨Z1866,Z5431,Z1866,Z1866⟩,⟨Z2659,(R Z6196 u28 28),Z2659,Z2659⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),Z3884,(R (R Z7195 u16 16) u80 80),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u71 Z1174 71),Z4964,(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R u71 Z2023 71),(R (R Z5538 u93 93) u117 117),(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R u57 Z2946 57),Z6480,(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨(R u65 Z415 65),Z4196,(R (R Z7419 u16 16) u80 80),(R u65 Z415 65)⟩,⟨Z1455,(R (R Z5069 u84 84) u117 117),Z1455,Z1455⟩,⟨Z2241,(R Z5672 u109 109),Z2241,Z2241⟩,⟨(R u126 (R u120 Z3301 120) 126),(R Z6738 u28 28),(R u126 (R u120 Z3301 120) 126),(R u126 (R u120 Z3301 120) 126)⟩⟩,⟨⟨(R (R Z701 u80 80) u94 94),(R (R Z4408 u93 93) u117 117),(R Z7588 u28 28),(R (R Z701 u80 80) u94 94)⟩,⟨(R u106 Z1740 106),(R Z5218 u117 117),(R u106 Z1740 106),(R u106 Z1740 106)⟩,⟨Z2459,Z5841,Z2459,Z2459⟩,⟨Z3510,(R Z6842 u28 28),Z3510,Z3510⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3761,Z7045,(R u65 Z34 65)⟩,⟨(R (R Z1073 u93 93) u117 117),(R Z4659 u117 117),(R (R Z1073 u93 93) u117 117),(R (R Z1073 u93 93) u117 117)⟩,⟨(R (R Z1923 u109 109) u117 117),Z5452,(R (R Z1923 u109 109) u117 117),(R (R Z1923 u109 109) u117 117)⟩,⟨Z2735,Z6272,Z2735,Z2735⟩⟩,⟨⟨Z293,Z4071,Z7265,Z293⟩,⟨Z1222,Z4985,Z1222,Z1222⟩,⟨(R u120 Z2070 120),(R Z5570 u93 93),(R u120 Z2070 120),(R u120 Z2070 120)⟩,⟨Z3018,(R Z6552 u28 28),Z3018,Z3018⟩⟩,⟨⟨(R u106 (R u90 Z486 90) 106),Z4236,(R (R (R Z7449 u16 16) u28 28) u80 80),(R u106 (R u90 Z486 90) 106)⟩,⟨Z1554,(R (R Z5109 u84 84) u93 93),Z1554,Z1554⟩,⟨Z2274,(R Z5694 u117 117),Z2274,Z2274⟩,⟨Z3333,Z6775,Z3333,Z3333⟩⟩,⟨⟨(R u71 Z751 71),Z4448,(R Z7643 u28 28),(R u71 Z751 71)⟩,⟨Z1768,Z5240,Z1768,Z1768⟩,⟨(R Z2504 u80 80),Z5926,(R Z2504 u80 80),(R Z2504 u80 80)⟩,⟨Z3546,Z6865,Z3546,Z3546⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3806,Z7089,(R u65 Z66 65)⟩,⟨Z1102,(R (R Z4907 u84 84) u93 93),Z1102,Z1102⟩,⟨Z1957,(R (R Z5484 u109 109) u117 117),Z1957,Z1957⟩,⟨(R u126 Z2815 126),(R (R Z6336 u16 16) u80 80),(R u126 Z2815 126),(R u126 Z2815 126)⟩⟩,⟨⟨(R u71 Z321 71),(R Z4108 u117 117),(R (R Z7301 u16 16) u80 80),(R u71 Z321 71)⟩,⟨(R (R (R u90 Z1336 90) u94 94) u122 122),(R Z5008 u117 117),(R (R (R u90 Z1336 90) u94 94) u122 122),(R (R (R u90 Z1336 90) u94 94) u122 122)⟩,⟨(R u106 Z2169 106),Z5601,(R u106 Z2169 106),(R u106 Z2169 106)⟩,⟨(R u121 Z3060 121),Z6632,(R u121 Z3060 121),(R u121 Z3060 121)⟩⟩,⟨⟨(R u12 Z550 12),(R Z4340 u109 109),(R (R Z7475 u16 16) u80 80),(R u12 Z550 12)⟩,⟨Z1606,(R Z5133 u84 84),Z1606,Z1606⟩,⟨(R Z2321 u61 61),Z5736,(R Z2321 u61 61),(R Z2321 u61 61)⟩,⟨Z3386,Z6794,Z3386,Z3386⟩⟩,⟨⟨(R u65 Z854 65),Z4490,(R Z7735 u28 28),(R u65 Z854 65)⟩,⟨Z1817,Z5263,Z1817,Z1817⟩,⟨(R Z2581 u52 52),Z6004,(R Z2581 u52 52),(R Z2581 u52 52)⟩,⟨Z3610,Z6906,Z3610,Z3610⟩⟩⟩,⟨⟨⟨Z141,Z3862,Z7146,Z141⟩,⟨(R u7 Z1137 7),Z4928,(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u7 Z1987 7),(R Z5515 u93 93),(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R u120 (R u116 Z2916 116) 120),(R Z6412 u28 28),(R u120 (R u116 Z2916 116) 120),(R u120 (R u116 Z2916 116) 120)⟩⟩,⟨⟨(R u7 Z340 7),(R Z4148 u84 84),Z7364,(R u7 Z340 7)⟩,⟨Z1375,Z5042,Z1375,Z1375⟩,⟨Z2212,Z5632,Z2212,Z2212⟩,⟨(R u62 Z3193 62),Z6715,(R u62 Z3193 62),(R u62 Z3193 62)⟩⟩,⟨⟨(R Z646 u93 93),(R Z4379 u93 93),Z7516,(R Z646 u93 93)⟩,⟨(R u1 Z1678 1),(R (R Z5167 u84 84) u109 109),(R u1 Z1678 1),(R u1 Z1678 1)⟩,⟨(R u63 Z2404 63),Z5805,(R u63 Z2404 63),(R u63 Z2404 63)⟩,⟨Z3451,Z6815,Z3451,Z3451⟩⟩,⟨⟨(R Z913 u84 84),(R Z4540 u117 117),(R Z7759 u28 28),(R Z913 u84 84)⟩,⟨Z1846,Z5296,Z1846,Z1846⟩,⟨Z2632,Z6072,Z2632,Z2632⟩,⟨Z3649,(R (R Z6938 u16 16) u80 80),Z3649,Z3649⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3724,(R Z6997 u28 28),(R u65 Z22 65)⟩,⟨(R (R Z994 u28 28) u52 52),(R Z4630 u109 109),Z7837,(R (R Z994 u28 28) u52 52)⟩,⟨Z1879,Z5436,Z1879,Z1879⟩,⟨(R u120 (R u116 Z2697 116) 120),Z6216,(R u120 (R u116 Z2697 116) 120),(R u120 (R u116 Z2697 116) 120)⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),Z3955,(R (R Z7199 u16 16) u80 80),(R u71 (R u65 Z232 65) 71)⟩,⟨Z1187,(R Z4970 u93 93),Z1187,Z1187⟩,⟨Z2041,(R Z5553 u93 93),Z2041,Z2041⟩,⟨(R u121 Z2955 121),Z6500,(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R u65 Z428 65),Z4206,(R (R Z7430 u16 16) u80 80),(R u65 Z428 65)⟩,⟨(R Z1469 u61 61),(R Z5090 u84 84),(R Z1469 u61 61),(R Z1469 u61 61)⟩,⟨(R u12 Z2249 12),(R Z5676 u117 117),(R u12 Z2249 12),(R u12 Z2249 12)⟩,⟨(R u126 (R u120 Z3305 120) 126),Z6743,(R u126 (R u120 Z3305 120) 126),(R u126 (R u120 Z3305 120) 126)⟩⟩,⟨⟨Z705,Z4422,(R Z7593 u28 28),Z705⟩,⟨(R u106 Z1749 106),(R Z5224 u93 93),(R u106 Z1749 106),(R u106 Z1749 106)⟩,⟨(R (R Z2479 u16 16) u64 64),Z5855,(R (R Z2479 u16 16) u64 64),(R (R Z2479 u16 16) u64 64)⟩,⟨Z3517,Z6848,Z3517,Z3517⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3776,Z7060,(R u1 Z38 1)⟩,⟨Z1077,Z4675,Z1077,Z1077⟩,⟨Z1927,Z5459,Z1927,Z1927⟩,⟨(R Z2744 u61 61),Z6292,(R Z2744 u61 61),(R Z2744 u61 61)⟩⟩,⟨⟨Z297,Z4080,Z7278,Z297⟩,⟨(R Z1229 u84 84),Z4991,(R Z1229 u84 84),(R Z1229 u84 84)⟩,⟨(R u120 Z2075 120),(R Z5579 u93 93),(R u120 Z2075 120),(R u120 Z2075 120)⟩,⟨(R u57 Z3022 57),Z6576,(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨(R u12 Z499 12),(R Z4313 u93 93),(R (R Z7457 u16 16) u80 80),(R u12 Z499 12)⟩,⟨Z1564,(R Z5115 u84 84),Z1564,Z1564⟩,⟨(R u106 Z2282 106),(R Z5703 u117 117),(R u106 Z2282 106),(R u106 Z2282 106)⟩,⟨Z3351,(R (R Z6781 u16 16) u80 80),Z3351,Z3351⟩⟩,⟨⟨(R u1 Z817 1),(R Z4455 u117 117),(R Z7688 u28 28),(R u1 Z817 1)⟩,⟨Z1788,Z5245,Z1788,Z1788⟩,⟨(R u57 Z2509 57),Z5956,(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3572,Z6871,Z3572,Z3572⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3823,Z7102,(R u65 Z70 65)⟩,⟨Z1114,(R Z4912 u84 84),Z1114,Z1114⟩,⟨Z1966,(R Z5490 u117 117),Z1966,Z1966⟩,⟨(R u63 Z2836 63),Z6352,(R u63 Z2836 63),(R u63 Z2836 63)⟩⟩,⟨⟨(R u71 Z326 71),(R Z4123 u84 84),(R Z7310 u28 28),(R u71 Z326 71)⟩,⟨(R (R (R u90 Z1340 90) u94 94) u122 122),Z5024,(R (R (R u90 Z1340 90) u94 94) u122 122),(R (R (R u90 Z1340 90) u94 94) u122 122)⟩,⟨(R u106 Z2177 106),Z5606,(R u106 Z2177 106),(R u106 Z2177 106)⟩,⟨(R (R (R Z3093 u28 28) u52 52) u64 64),Z6652,(R (R (R Z3093 u28 28) u52 52) u64 64),(R (R (R Z3093 u28 28) u52 52) u64 64)⟩⟩,⟨⟨(R (R u12 Z570 12) u28 28),Z4347,(R (R Z7480 u16 16) u80 80),(R (R u12 Z570 12) u28 28)⟩,⟨Z1637,(R Z5141 u84 84),Z1637,Z1637⟩,⟨(R u62 Z2358 62),Z5745,(R u62 Z2358 62),(R u62 Z2358 62)⟩,⟨Z3417,Z6799,Z3417,Z3417⟩⟩,⟨⟨Z868,(R Z4500 u117 117),(R Z7740 u28 28),Z868⟩,⟨Z1822,Z5278,Z1822,Z1822⟩,⟨Z2585,Z6020,Z2585,Z2585⟩,⟨Z3616,Z6920,Z3616,Z3616⟩⟩⟩,⟨⟨⟨(R u12 Z158 12),Z3868,Z7154,(R u12 Z158 12)⟩,⟨(R u7 Z1145 7),Z4932,(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R u7 Z1995 7),(R Z5521 u93 93),(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u120 (R u116 Z2922 116) 120),Z6428,(R u120 (R u116 Z2922 116) 120),(R u120 (R u116 Z2922 116) 120)⟩⟩,⟨⟨(R u71 Z363 71),(R (R Z4160 u84 84) u109 109),(R (R (R Z7401 u16 16) u28 28) u80 80),(R u71 Z363 71)⟩,⟨Z1388,Z5049,Z1388,Z1388⟩,⟨Z2222,(R Z5639 u117 117),Z2222,Z2222⟩,⟨(R u126 Z3198 126),Z6719,(R u126 Z3198 126),(R u126 Z3198 126)⟩⟩,⟨⟨Z652,(R (R Z4391 u93 93) u109 109),(R Z7526 u28 28),Z652⟩,⟨(R u65 Z1695 65),(R (R Z5174 u84 84) u117 117),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R u63 Z2417 63),(R Z5817 u109 109),(R u63 Z2417 63),(R u63 Z2417 63)⟩,⟨Z3458,Z6825,Z3458,Z3458⟩⟩,⟨⟨Z926,Z4594,Z7769,Z926⟩,⟨Z1851,Z5305,Z1851,Z1851⟩,⟨(R Z2637 u52 52),Z6092,(R Z2637 u52 52),(R Z2637 u52 52)⟩,⟨Z3658,Z6953,Z3658,Z3658⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3738,Z7012,(R u65 Z26 65)⟩,⟨Z1032,(R Z4642 u109 109),Z1032,Z1032⟩,⟨Z1894,Z5441,Z1894,Z1894⟩,⟨(R u120 (R u116 Z2704 116) 120),Z6244,(R u120 (R u116 Z2704 116) 120),(R u120 (R u116 Z2704 116) 120)⟩⟩,⟨⟨Z267,Z4055,Z7216,Z267⟩,⟨Z1199,(R Z4974 u93 93),Z1199,Z1199⟩,⟨(R Z2054 u56 56),(R (R Z5559 u93 93) u109 109),(R Z2054 u56 56),(R Z2054 u56 56)⟩,⟨(R u121 Z2959 121),Z6516,(R u121 Z2959 121),(R u121 Z2959 121)⟩⟩,⟨⟨Z440,Z4220,(R (R Z7438 u16 16) u80 80),Z440⟩,⟨(R Z1473 u61 61),(R Z5096 u84 84),(R Z1473 u61 61),(R Z1473 u61 61)⟩,⟨Z2259,(R Z5682 u109 109),Z2259,Z2259⟩,⟨Z3319,(R Z6754 u28 28),Z3319,Z3319⟩⟩,⟨⟨(R u7 Z722 7),Z4435,Z7608,(R u7 Z722 7)⟩,⟨(R u106 Z1753 106),(R Z5229 u93 93),(R u106 Z1753 106),(R u106 Z1753 106)⟩,⟨Z2485,Z5878,Z2485,Z2485⟩,⟨Z3524,Z6853,Z3524,Z3524⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3783,(R (R (R Z7072 u16 16) u28 28) u80 80),(R u1 Z42 1)⟩,⟨Z1081,(R Z4695 u117 117),Z1081,Z1081⟩,⟨Z1934,Z5474,Z1934,Z1934⟩,⟨(R u62 Z2780 62),(R (R Z6308 u16 16) u80 80),(R u62 Z2780 62),(R u62 Z2780 62)⟩⟩,⟨⟨(R u7 Z308 7),(R Z4091 u109 109),(R (R Z7293 u16 16) u80 80),(R u7 Z308 7)⟩,⟨(R u121 (R u90 Z1270 90) 121),Z4996,(R u121 (R u90 Z1270 90) 121),(R u121 (R u90 Z1270 90) 121)⟩,⟨(R u57 Z2095 57),(R Z5590 u109 109),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u57 Z3032 57),Z6588,(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨Z535,Z4319,(R (R Z7463 u16 16) u80 80),Z535⟩,⟨Z1584,(R Z5121 u84 84),Z1584,Z1584⟩,⟨Z2304,(R Z5725 u109 109),Z2304,Z2304⟩,⟨Z3372,(R (R Z6785 u16 16) u80 80),Z3372,Z3372⟩⟩,⟨⟨(R u1 Z830 1),Z4464,Z7708,(R u1 Z830 1)⟩,⟨Z1793,Z5251,Z1793,Z1793⟩,⟨(R u57 Z2518 57),(R (R Z5972 u16 16) u80 80),(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3579,Z6880,Z3579,Z3579⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3833,Z7121,(R u7 (R u1 Z89 1) 7)⟩,⟨(R Z1123 u94 94),(R Z4916 u84 84),(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨Z1973,(R Z5499 u117 117),Z1973,Z1973⟩,⟨(R Z2848 u56 56),Z6368,(R Z2848 u56 56),(R Z2848 u56 56)⟩⟩,⟨⟨(R u71 Z330 71),(R Z4132 u84 84),Z7332,(R u71 Z330 71)⟩,⟨Z1359,(R Z5030 u109 109),Z1359,Z1359⟩,⟨(R (R u106 Z2186 106) u122 122),Z5620,(R (R u106 Z2186 106) u122 122),(R (R u106 Z2186 106) u122 122)⟩,⟨(R u116 Z3105 116),Z6672,(R u116 Z3105 116),(R u116 Z3105 116)⟩⟩,⟨⟨Z603,(R Z4354 u117 117),Z7489,Z603⟩,⟨(R (R Z1655 u80 80) u94 94),(R Z5146 u84 84),(R (R Z1655 u80 80) u94 94),(R (R Z1655 u80 80) u94 94)⟩,⟨(R u126 (R u106 Z2386 106) 126),(R Z5791 u109 109),(R u126 (R u106 Z2386 106) 126),(R u126 (R u106 Z2386 106) 126)⟩,⟨Z3428,Z6806,Z3428,Z3428⟩⟩,⟨⟨Z887,(R Z4524 u109 109),(R Z7744 u28 28),Z887⟩,⟨Z1829,(R Z5285 u109 109),Z1829,Z1829⟩,⟨Z2596,(R (R Z6041 u16 16) u80 80),Z2596,Z2596⟩,⟨Z3620,Z6926,Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R (R Z188 u76 76) u84 84),Z3876,Z7166,(R (R Z188 u76 76) u84 84)⟩,⟨(R u71 Z1158 71),Z4953,(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R u71 Z2010 71),(R Z5526 u93 93),(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨(R u57 Z2933 57),Z6448,(R u57 Z2933 57),(R u57 Z2933 57)⟩⟩,⟨⟨(R u71 Z370 71),(R Z4170 u84 84),(R (R Z7406 u16 16) u80 80),(R u71 Z370 71)⟩,⟨Z1392,(R Z5060 u84 84),Z1392,Z1392⟩,⟨Z2228,(R Z5648 u117 117),Z2228,Z2228⟩,⟨(R u126 (R (R Z3210 u94 94) u122 122) 126),Z6724,(R u126 (R (R Z3210 u94 94) u122 122) 126),(R u126 (R (R Z3210 u94 94) u122 122) 126)⟩⟩,⟨⟨(R Z675 u16 16),(R Z4399 u93 93),Z7548,(R Z675 u16 16)⟩,⟨(R u65 Z1703 65),(R Z5185 u84 84),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R (R Z2448 u109 109) u127 127),(R Z5823 u109 109),(R (R Z2448 u109 109) u127 127),(R (R Z2448 u109 109) u127 127)⟩,⟨Z3493,Z6832,Z3493,Z3493⟩⟩,⟨⟨Z942,Z4603,Z7778,Z942⟩,⟨Z1857,(R Z5420 u93 93),Z1857,Z1857⟩,⟨(R u116 Z2644 116),Z6152,(R u116 Z2644 116),(R u116 Z2644 116)⟩,⟨Z3668,Z6965,Z3668,Z3668⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z3689,Z6978,(R u1 Z15 1)⟩,⟨(R Z967 u84 84),Z4614,Z7800,(R Z967 u84 84)⟩,⟨Z1862,(R Z5426 u93 93),Z1862,Z1862⟩,⟨(R u116 Z2649 116),Z6184,(R u116 Z2649 116),(R u116 Z2649 116)⟩⟩,⟨⟨Z194,Z3881,(R (R (R Z7192 u16 16) u28 28) u80 80),Z194⟩,⟨(R u71 Z1169 71),Z4959,(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R u71 Z2019 71),(R Z5535 u93 93),(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u57 Z2940 57),Z6468,(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨(R u1 Z398 1),(R Z4183 u84 84),(R (R (R Z7413 u16 16) u28 28) u80 80),(R u1 Z398 1)⟩,⟨(R u90 Z1433 90),(R Z5066 u84 84),(R u90 Z1433 90),(R u90 Z1433 90)⟩,⟨Z2238,Z5658,Z2238,Z2238⟩,⟨(R (R u63 (R Z3232 u61 61) 63) u64 64),(R (R Z6733 u16 16) u80 80),(R (R u63 (R Z3232 u61 61) 63) u64 64),(R (R u63 (R Z3232 u61 61) 63) u64 64)⟩⟩,⟨⟨Z687,(R (R Z4405 u93 93) u117 117),(R Z7578 u28 28),Z687⟩,⟨(R Z1734 u42 42),Z5211,(R Z1734 u42 42),(R Z1734 u42 42)⟩,⟨(R (R Z2453 u109 109) u127 127),(R (R Z5833 u109 109) u117 117),(R (R Z2453 u109 109) u127 127),(R (R Z2453 u109 109) u127 127)⟩,⟨Z3503,(R Z6839 u28 28),Z3503,Z3503⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3756,(R (R Z7038 u16 16) u80 80),(R u65 Z31 65)⟩,⟨Z1049,Z4654,Z1049,Z1049⟩,⟨(R Z1920 u117 117),Z5448,(R Z1920 u117 117),(R Z1920 u117 117)⟩,⟨Z2723,Z6260,Z2723,Z2723⟩⟩,⟨⟨Z289,(R Z4067 u93 93),Z7242,Z289⟩,⟨(R Z1208 u56 56),Z4982,(R Z1208 u56 56),(R Z1208 u56 56)⟩,⟨(R u120 Z2064 120),(R Z5566 u93 93),(R u120 Z2064 120),(R u120 Z2064 120)⟩,⟨(R (R u121 Z2964 121) u122 122),(R Z6536 u28 28),(R (R u121 Z2964 121) u122 122),(R (R u121 Z2964 121) u122 122)⟩⟩,⟨⟨(R u90 Z483 90),Z4228,(R (R (R Z7446 u16 16) u28 28) u80 80),(R u90 Z483 90)⟩,⟨(R u62 Z1516 62),(R (R Z5106 u84 84) u93 93),(R u62 Z1516 62),(R u62 Z1516 62)⟩,⟨(R u106 Z2270 106),(R Z5689 u117 117),(R u106 Z2270 106),(R u106 Z2270 106)⟩,⟨Z3325,Z6760,Z3325,Z3325⟩⟩,⟨⟨(R u71 Z746 71),Z4445,(R Z7633 u28 28),(R u71 Z746 71)⟩,⟨Z1761,Z5236,Z1761,Z1761⟩,⟨Z2501,Z5910,Z2501,Z2501⟩,⟨Z3531,Z6859,Z3531,Z3531⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3801,(R (R Z7077 u16 16) u80 80),(R u65 Z63 65)⟩,⟨Z1098,(R Z4716 u117 117),Z1098,Z1098⟩,⟨Z1951,(R Z5481 u109 109),Z1951,Z1951⟩,⟨(R u126 (R u120 Z2809 120) 126),(R (R Z6324 u16 16) u80 80),(R u126 (R u120 Z2809 120) 126),(R u126 (R u120 Z2809 120) 126)⟩⟩,⟨⟨(R u71 Z318 71),Z4100,(R (R Z7298 u16 16) u80 80),(R u71 Z318 71)⟩,⟨(R u90 Z1317 90),Z5005,(R u90 Z1317 90),(R u90 Z1317 90)⟩,⟨(R u121 Z2125 121),Z5596,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u121 Z3048 121),Z6616,(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨(R Z544 u76 76),Z4336,(R (R Z7470 u16 16) u80 80),(R Z544 u76 76)⟩,⟨(R (R Z1603 u93 93) u127 127),(R (R Z5130 u84 84) u109 109),(R (R Z1603 u93 93) u127 127),(R (R Z1603 u93 93) u127 127)⟩,⟨(R Z2318 u61 61),Z5732,(R Z2318 u61 61),(R Z2318 u61 61)⟩,⟨Z3382,(R (R Z6790 u16 16) u80 80),Z3382,Z3382⟩⟩,⟨⟨(R u65 Z849 65),(R Z4484 u109 109),Z7729,(R u65 Z849 65)⟩,⟨Z1814,(R Z5260 u109 109),Z1814,Z1814⟩,⟨(R u121 Z2548 121),(R Z5992 u28 28),(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3595,Z6901,Z3595,Z3595⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3859,(R Z7129 u28 28),(R u71 (R u65 Z125 65) 71)⟩,⟨Z1129,Z4924,Z1129,Z1129⟩,⟨(R u7 Z1981 7),(R Z5512 u93 93),(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R u120 (R u116 Z2910 116) 120),Z6400,(R u120 (R u116 Z2910 116) 120),(R u120 (R u116 Z2910 116) 120)⟩⟩,⟨⟨(R u7 Z335 7),(R Z4139 u84 84),Z7347,(R u7 Z335 7)⟩,⟨Z1372,Z5037,Z1372,Z1372⟩,⟨Z2196,(R Z5627 u109 109),Z2196,Z2196⟩,⟨(R Z3120 u122 122),Z6700,(R Z3120 u122 122),(R Z3120 u122 122)⟩⟩,⟨⟨Z621,(R Z4370 u93 93),Z7508,Z621⟩,⟨(R u1 Z1666 1),(R Z5163 u84 84),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R u126 Z2394 126),(R Z5798 u117 117),(R u126 Z2394 126),(R u126 Z2394 126)⟩,⟨Z3446,Z6812,Z3446,Z3446⟩⟩,⟨⟨(R u90 Z908 90),Z4534,(R Z7753 u28 28),(R u90 Z908 90)⟩,⟨(R Z1842 u52 52),Z5292,(R Z1842 u52 52),(R Z1842 u52 52)⟩,⟨Z2613,Z6060,Z2613,Z2613⟩,⟨Z3642,(R (R Z6935 u16 16) u80 80),Z3642,Z3642⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3718,(R Z6993 u28 28),(R u65 Z19 65)⟩,⟨Z976,(R Z4624 u109 109),Z7824,Z976⟩,⟨Z1871,Z5432,Z1871,Z1871⟩,⟨Z2665,Z6200,Z2665,Z2665⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),Z3885,(R (R Z7196 u16 16) u80 80),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u71 Z1175 71),(R Z4966 u93 93),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨Z2024,(R Z5540 u93 93),Z2024,Z2024⟩,⟨(R u57 Z2947 57),Z6484,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u65 Z418 65),(R Z4199 u93 93),(R (R Z7420 u16 16) u80 80),(R u65 Z418 65)⟩,⟨Z1459,(R Z5071 u84 84),Z1459,Z1459⟩,⟨Z2242,Z5673,Z2242,Z2242⟩,⟨(R u126 Z3302 126),Z6739,(R u126 Z3302 126),(R u126 Z3302 126)⟩⟩,⟨⟨(R (R Z702 u80 80) u94 94),(R Z4414 u93 93),(R Z7589 u28 28),(R (R Z702 u80 80) u94 94)⟩,⟨(R u106 Z1743 106),Z5220,(R u106 Z1743 106),(R u106 Z1743 106)⟩,⟨(R Z2475 u64 64),(R Z5843 u117 117),(R Z2475 u64 64),(R Z2475 u64 64)⟩,⟨Z3512,(R Z6843 u28 28),Z3512,Z3512⟩⟩⟩,⟨⟨⟨Z35,Z3762,Z7048,Z35⟩,⟨(R (R Z1074 u93 93) u117 117),Z4666,(R (R Z1074 u93 93) u117 117),(R (R Z1074 u93 93) u117 117)⟩,⟨Z1924,(R Z5456 u109 109),Z1924,Z1924⟩,⟨Z2738,Z6276,Z2738,Z2738⟩⟩,⟨⟨Z294,Z4072,Z7267,Z294⟩,⟨(R u120 Z1223 120),Z4986,(R u120 Z1223 120),(R u120 Z1223 120)⟩,⟨Z2071,(R (R Z5573 u93 93) u117 117),Z2071,Z2071⟩,⟨(R u63 (R u57 Z3019 57) 63),(R Z6556 u28 28),(R u63 (R u57 Z3019 57) 63),(R u63 (R u57 Z3019 57) 63)⟩⟩,⟨⟨Z493,(R Z4240 u117 117),(R (R (R Z7450 u16 16) u28 28) u80 80),Z493⟩,⟨(R u63 Z1557 63),(R (R Z5110 u84 84) u93 93),(R u63 Z1557 63),(R u63 Z1557 63)⟩,⟨Z2276,Z5696,Z2276,Z2276⟩,⟨Z3337,Z6776,Z3337,Z3337⟩⟩,⟨⟨(R Z754 u80 80),Z4450,(R Z7649 u28 28),(R Z754 u80 80)⟩,⟨Z1771,Z5241,Z1771,Z1771⟩,⟨(R Z2505 u80 80),Z5930,(R Z2505 u80 80),(R Z2505 u80 80)⟩,⟨Z3547,Z6866,Z3547,Z3547⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3808,Z7090,(R u65 Z67 65)⟩,⟨Z1103,(R Z4908 u84 84),Z1103,Z1103⟩,⟨Z1961,(R Z5486 u109 109),Z1961,Z1961⟩,⟨(R u126 Z2816 126),(R (R Z6340 u16 16) u80 80),(R u126 Z2816 126),(R u126 Z2816 126)⟩⟩,⟨⟨(R u71 Z322 71),Z4115,(R (R Z7303 u16 16) u80 80),(R u71 Z322 71)⟩,⟨(R (R (R u90 Z1337 90) u94 94) u122 122),Z5010,(R (R (R u90 Z1337 90) u94 94) u122 122),(R (R (R u90 Z1337 90) u94 94) u122 122)⟩,⟨(R u106 Z2171 106),Z5602,(R u106 Z2171 106),(R u106 Z2171 106)⟩,⟨(R Z3069 u127 127),Z6636,(R Z3069 u127 127),(R Z3069 u127 127)⟩⟩,⟨⟨(R u12 Z555 12),Z4342,(R (R Z7476 u16 16) u80 80),(R u12 Z555 12)⟩,⟨(R (R Z1628 u28 28) u64 64),(R (R Z5134 u84 84) u117 117),(R (R Z1628 u28 28) u64 64),(R (R Z1628 u28 28) u64 64)⟩,⟨Z2348,Z5738,Z2348,Z2348⟩,⟨Z3388,Z6795,Z3388,Z3388⟩⟩,⟨⟨(R u65 Z856 65),Z4494,(R Z7736 u28 28),(R u65 Z856 65)⟩,⟨Z1818,(R Z5264 u117 117),Z1818,Z1818⟩,⟨(R Z2582 u52 52),Z6008,(R Z2582 u52 52),(R Z2582 u52 52)⟩,⟨Z3613,(R (R Z6917 u16 16) u80 80),Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u12 Z152 12),Z3863,Z7147,(R u12 Z152 12)⟩,⟨(R u7 Z1139 7),(R Z4929 u109 109),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u7 Z1990 7),(R Z5516 u93 93),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u120 (R u116 Z2917 116) 120),Z6416,(R u120 (R u116 Z2917 116) 120),(R u120 (R u116 Z2917 116) 120)⟩⟩,⟨⟨(R u7 Z341 7),(R Z4154 u84 84),(R (R Z7398 u16 16) u80 80),(R u7 Z341 7)⟩,⟨Z1376,(R Z5043 u117 117),Z1376,Z1376⟩,⟨Z2217,Z5633,Z2217,Z2217⟩,⟨(R (R u62 (R Z3194 u61 61) 62) u64 64),(R (R Z6716 u16 16) u80 80),(R (R u62 (R Z3194 u61 61) 62) u64 64),(R (R u62 (R Z3194 u61 61) 62) u64 64)⟩⟩,⟨⟨(R (R Z649 u93 93) u109 109),(R Z4380 u93 93),Z7518,(R (R Z649 u93 93) u109 109)⟩,⟨(R u65 Z1689 65),(R (R (R Z5168 u84 84) u109 109) u117 117),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u63 Z2407 63),(R Z5807 u117 117),(R u63 Z2407 63),(R u63 Z2407 63)⟩,⟨Z3452,Z6817,Z3452,Z3452⟩⟩,⟨⟨Z917,Z4548,(R Z7760 u28 28),Z917⟩,⟨(R u116 Z1847 116),Z5298,(R u116 Z1847 116),(R u116 Z1847 116)⟩,⟨Z2633,Z6076,Z2633,Z2633⟩,⟨Z3651,(R (R Z6939 u16 16) u80 80),Z3651,Z3651⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3733,(R Z6998 u28 28),(R u65 Z23 65)⟩,⟨(R (R Z995 u28 28) u52 52),(R Z4631 u109 109),(R (R Z995 u28 28) u52 52),(R (R Z995 u28 28) u52 52)⟩,⟨Z1885,Z5437,Z1885,Z1885⟩,⟨(R u120 (R u116 Z2698 116) 120),Z6224,(R u120 (R u116 Z2698 116) 120),(R u120 (R u116 Z2698 116) 120)⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),(R Z4050 u84 84),Z7203,(R u71 (R u65 Z233 65) 71)⟩,⟨Z1193,(R (R Z4971 u93 93) u109 109),Z1193,Z1193⟩,⟨Z2048,(R Z5554 u93 93),Z2048,Z2048⟩,⟨(R u121 Z2956 121),Z6504,(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R u65 Z430 65),Z4208,(R (R Z7431 u16 16) u80 80),(R u65 Z430 65)⟩,⟨(R Z1470 u61 61),(R Z5091 u84 84),(R Z1470 u61 61),(R Z1470 u61 61)⟩,⟨Z2250,Z5678,Z2250,Z2250⟩,⟨(R u126 Z3306 126),Z6744,(R u126 Z3306 126),(R u126 Z3306 126)⟩⟩,⟨⟨(R u7 Z716 7),Z4424,(R Z7596 u28 28),(R u7 Z716 7)⟩,⟨Z1750,(R Z5226 u93 93),Z1750,Z1750⟩,⟨(R (R Z2480 u16 16) u64 64),(R Z5858 u117 117),(R (R Z2480 u16 16) u64 64),(R (R Z2480 u16 16) u64 64)⟩,⟨Z3519,Z6849,Z3519,Z3519⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3778,(R (R Z7069 u16 16) u80 80),(R u1 Z39 1)⟩,⟨Z1078,(R Z4679 u117 117),Z1078,Z1078⟩,⟨Z1928,(R Z5460 u117 117),Z1928,Z1928⟩,⟨(R Z2745 u61 61),(R (R Z6296 u16 16) u80 80),(R Z2745 u61 61),(R Z2745 u61 61)⟩⟩,⟨⟨Z298,Z4086,Z7280,Z298⟩,⟨Z1235,Z4993,Z1235,Z1235⟩,⟨(R u120 Z2076 120),(R (R Z5582 u93 93) u117 117),(R u120 Z2076 120),(R u120 Z2076 120)⟩,⟨(R u63 (R u57 Z3029 57) 63),Z6577,(R u63 (R u57 Z3029 57) 63),(R u63 (R u57 Z3029 57) 63)⟩⟩,⟨⟨(R u12 Z503 12),(R Z4315 u93 93),(R (R Z7458 u16 16) u80 80),(R u12 Z503 12)⟩,⟨(R u63 Z1566 63),(R Z5118 u84 84),(R u63 Z1566 63),(R u63 Z1566 63)⟩,⟨Z2285,Z5718,Z2285,Z2285⟩,⟨Z3352,(R (R Z6782 u16 16) u80 80),Z3352,Z3352⟩⟩,⟨⟨(R u1 Z821 1),(R Z4456 u117 117),(R Z7691 u28 28),(R u1 Z821 1)⟩,⟨Z1789,Z5247,Z1789,Z1789⟩,⟨(R u57 Z2512 57),Z5960,(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3574,Z6874,Z3574,Z3574⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3824,Z7103,(R u65 Z71 65)⟩,⟨Z1115,(R (R Z4913 u84 84) u109 109),Z1115,Z1115⟩,⟨Z1968,Z5492,Z1968,Z1968⟩,⟨(R u63 Z2839 63),Z6356,(R u63 Z2839 63),(R u63 Z2839 63)⟩⟩,⟨⟨(R u71 Z327 71),(R Z4124 u84 84),Z7314,(R u71 Z327 71)⟩,⟨Z1341,(R Z5025 u117 117),Z1341,Z1341⟩,⟨(R u106 Z2180 106),(R Z5617 u109 109),(R u106 Z2180 106),(R u106 Z2180 106)⟩,⟨(R (R Z3094 u28 28) u64 64),Z6656,(R (R Z3094 u28 28) u64 64),(R (R Z3094 u28 28) u64 64)⟩⟩,⟨⟨(R (R (R u12 Z571 12) u16 16) u28 28),Z4348,(R (R Z7483 u16 16) u80 80),(R (R (R u12 Z571 12) u16 16) u28 28)⟩,⟨Z1650,(R Z5142 u84 84),Z1650,Z1650⟩,⟨(R u62 Z2362 62),(R Z5748 u117 117),(R u62 Z2362 62),(R u62 Z2362 62)⟩,⟨Z3424,Z6801,Z3424,Z3424⟩⟩,⟨⟨Z877,Z4506,(R Z7741 u28 28),Z877⟩,⟨Z1823,Z5279,Z1823,Z1823⟩,⟨(R Z2586 u52 52),Z6028,(R Z2586 u52 52),(R Z2586 u52 52)⟩,⟨Z3617,Z6921,Z3617,Z3617⟩⟩⟩,⟨⟨⟨(R u12 Z159 12),Z3873,Z7155,(R u12 Z159 12)⟩,⟨(R u7 Z1146 7),(R Z4933 u117 117),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u7 Z1996 7),(R Z5523 u93 93),(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u120 (R u116 Z2923 116) 120),Z6432,(R u120 (R u116 Z2923 116) 120),(R u120 (R u116 Z2923 116) 120)⟩⟩,⟨⟨(R u71 Z364 71),(R Z4162 u84 84),(R (R Z7403 u16 16) u80 80),(R u71 Z364 71)⟩,⟨Z1389,(R Z5052 u117 117),Z1389,Z1389⟩,⟨Z2223,Z5641,Z2223,Z2223⟩,⟨(R u126 Z3201 126),Z6720,(R u126 Z3201 126),(R u126 Z3201 126)⟩⟩,⟨⟨Z657,(R (R Z4392 u93 93) u109 109),Z7533,Z657⟩,⟨(R u65 Z1698 65),(R Z5176 u84 84),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2423,(R Z5818 u109 109),Z2423,Z2423⟩,⟨Z3488,(R Z6829 u28 28),Z3488,Z3488⟩⟩,⟨⟨Z932,Z4595,Z7771,Z932⟩,⟨(R u116 Z1852 116),(R Z5308 u117 117),(R u116 Z1852 116),(R u116 Z1852 116)⟩,⟨(R u116 Z2640 116),Z6100,(R u116 Z2640 116),(R u116 Z2640 116)⟩,⟨Z3663,Z6955,Z3663,Z3663⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3739,Z7016,(R u65 Z27 65)⟩,⟨Z1038,(R Z4643 u109 109),Z1038,Z1038⟩,⟨Z1895,Z5443,Z1895,Z1895⟩,⟨(R u116 Z2706 116),Z6245,(R u116 Z2706 116),(R u116 Z2706 116)⟩⟩,⟨⟨Z268,Z4056,(R Z7217 u28 28),Z268⟩,⟨Z1203,(R (R Z4975 u93 93) u117 117),Z1203,Z1203⟩,⟨(R Z2055 u56 56),(R (R Z5560 u93 93) u109 109),(R Z2055 u56 56),(R Z2055 u56 56)⟩,⟨(R u121 Z2960 121),Z6520,(R u121 Z2960 121),(R u121 Z2960 121)⟩⟩,⟨⟨(R (R Z465 u26 26) u42 42),(R Z4223 u109 109),(R (R Z7440 u16 16) u80 80),(R (R Z465 u26 26) u42 42)⟩,⟨(R u62 Z1504 62),(R (R Z5098 u84 84) u117 117),(R u62 Z1504 62),(R u62 Z1504 62)⟩,⟨(R u12 Z2260 12),(R (R Z5683 u109 109) u117 117),(R u12 Z2260 12),(R u12 Z2260 12)⟩,⟨Z3320,Z6755,Z3320,Z3320⟩⟩,⟨⟨(R u7 Z723 7),(R Z4439 u109 109),Z7613,(R u7 Z723 7)⟩,⟨(R u106 Z1755 106),(R Z5230 u93 93),(R u106 Z1755 106),(R u106 Z1755 106)⟩,⟨Z2486,Z5886,Z2486,Z2486⟩,⟨Z3525,Z6855,Z3525,Z3525⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3784,(R (R Z7073 u16 16) u80 80),(R u1 Z43 1)⟩,⟨Z1082,Z4702,Z1082,Z1082⟩,⟨Z1937,Z5475,Z1937,Z1937⟩,⟨(R u62 Z2781 62),(R (R (R Z6309 u16 16) u28 28) u80 80),(R u62 Z2781 62),(R u62 Z2781 62)⟩⟩,⟨⟨(R u7 Z314 7),(R Z4092 u109 109),(R (R Z7294 u16 16) u80 80),(R u7 Z314 7)⟩,⟨(R u121 (R u90 Z1271 90) 121),Z4997,(R u121 (R u90 Z1271 90) 121),(R u121 (R u90 Z1271 90) 121)⟩,⟨(R u121 (R u106 Z2112 106) 121),Z5591,(R u121 (R u106 Z2112 106) 121),(R u121 (R u106 Z2112 106) 121)⟩,⟨(R u57 Z3033 57),Z6592,(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨Z538,Z4322,(R (R Z7464 u16 16) u80 80),Z538⟩,⟨Z1585,(R (R Z5123 u84 84) u117 117),Z1585,Z1585⟩,⟨Z2308,(R Z5726 u109 109),Z2308,Z2308⟩,⟨Z3373,(R (R Z6786 u16 16) u80 80),Z3373,Z3373⟩⟩,⟨⟨(R u65 Z840 65),Z4470,Z7713,(R u65 Z840 65)⟩,⟨Z1799,Z5252,Z1799,Z1799⟩,⟨(R u121 Z2535 121),Z5976,(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3589,Z6882,Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3835,Z7122,(R u7 (R u1 Z99 1) 7)⟩,⟨(R Z1124 u94 94),(R (R Z4917 u84 84) u117 117),(R Z1124 u94 94),(R Z1124 u94 94)⟩,⟨Z1974,Z5501,Z1974,Z1974⟩,⟨(R u120 Z2857 120),Z6376,(R u120 Z2857 120),(R u120 Z2857 120)⟩⟩,⟨⟨(R u71 Z331 71),(R (R Z4134 u84 84) u93 93),(R Z7333 u28 28),(R u71 Z331 71)⟩,⟨(R Z1363 u28 28),(R Z5031 u109 109),(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨(R (R u106 Z2187 106) u122 122),(R Z5621 u117 117),(R (R u106 Z2187 106) u122 122),(R (R u106 Z2187 106) u122 122)⟩,⟨(R u116 Z3106 116),Z6676,(R u116 Z3106 116),(R u116 Z3106 116)⟩⟩,⟨⟨Z606,(R Z4356 u117 117),(R Z7491 u28 28),Z606⟩,⟨(R (R Z1656 u80 80) u94 94),(R (R Z5157 u84 84) u109 109),(R (R Z1656 u80 80) u94 94),(R (R Z1656 u80 80) u94 94)⟩,⟨(R u126 Z2388 126),(R (R Z5792 u109 109) u117 117),(R u126 Z2388 126),(R u126 Z2388 126)⟩,⟨Z3430,(R Z6808 u28 28),Z3430,Z3430⟩⟩,⟨⟨(R u90 Z895 90),Z4526,(R Z7745 u28 28),(R u90 Z895 90)⟩,⟨Z1831,(R Z5286 u109 109),Z1831,Z1831⟩,⟨(R u116 Z2598 116),(R (R Z6044 u16 16) u80 80),(R u116 Z2598 116),(R u116 Z2598 116)⟩,⟨Z3632,Z6929,Z3632,Z3632⟩⟩⟩,⟨⟨⟨(R Z189 u76 76),Z3877,(R (R Z7173 u16 16) u80 80),(R Z189 u76 76)⟩,⟨(R u71 Z1161 71),Z4954,(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R u71 Z2012 71),(R Z5527 u93 93),(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨(R u57 Z2935 57),Z6452,(R u57 Z2935 57),(R u57 Z2935 57)⟩⟩,⟨⟨Z387,(R Z4171 u84 84),(R (R Z7407 u16 16) u80 80),Z387⟩,⟨Z1393,(R Z5061 u84 84),Z1393,Z1393⟩,⟨Z2230,Z5654,Z2230,Z2230⟩,⟨(R u63 Z3228 63),Z6725,(R u63 Z3228 63),(R u63 Z3228 63)⟩⟩,⟨⟨(R Z676 u16 16),(R Z4400 u93 93),Z7557,(R Z676 u16 16)⟩,⟨(R u65 Z1704 65),(R (R Z5188 u84 84) u117 117),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R Z2449 u109 109),(R (R Z5824 u109 109) u117 117),(R Z2449 u109 109),(R Z2449 u109 109)⟩,⟨Z3495,Z6833,Z3495,Z3495⟩⟩,⟨⟨Z943,Z4604,Z7788,Z943⟩,⟨(R u116 Z1858 116),(R Z5422 u93 93),(R u116 Z1858 116),(R u116 Z1858 116)⟩,⟨(R u116 Z2645 116),Z6168,(R u116 Z2645 116),(R u116 Z2645 116)⟩,⟨Z3670,(R Z6972 u28 28),Z3670,Z3670⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p40685 ok40685)
