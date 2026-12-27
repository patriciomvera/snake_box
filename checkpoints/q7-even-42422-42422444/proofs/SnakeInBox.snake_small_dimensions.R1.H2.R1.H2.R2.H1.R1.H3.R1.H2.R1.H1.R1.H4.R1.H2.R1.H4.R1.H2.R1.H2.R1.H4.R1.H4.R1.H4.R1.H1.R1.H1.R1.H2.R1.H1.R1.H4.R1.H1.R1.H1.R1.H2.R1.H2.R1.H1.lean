import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H4_R1_H1_R1_H1_R1_H2_R1_H2_R1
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
private def s32433 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3441009) (lf 7969786164642314584102) (lf 57349)) (node (lf 56628003282983) (lf 963856087936139292) (lf 56628003282983) (lf 56628003282983)) (node (lf 1080987069898670224) (lf 963886874261880890) (lf 1080987069898670224) (lf 1080987069898670224)) (node (lf 7449960551) (lf 138001058709546) (lf 7449960551) (lf 7449960551))) (node (node (lf 1155211) (lf 123151745089547) (lf 127556503666756) (lf 1155211)) (node (lf 16040583343) (lf 524328) (lf 16040583343) (lf 16040583343)) (node (lf 136903762043093) (lf 1117015860944044096) (lf 136903762043093) (lf 136903762043093)) (node (lf 1859763) (lf 666607516339306504) (lf 1859763) (lf 1859763))) (node (node (lf 14161207443) (lf 125351036977163) (lf 14161207443) (lf 14161207443)) (node (lf 1414162721943142426) (lf 900814488306450476) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 123710025195727) (lf 131956025983066) (lf 123710025195727) (lf 123710025195727)) (node (lf 3293443) (lf 5682263784414951669772) (lf 3293443) (lf 3293443))) (node (node (lf 120407060603027) (lf 1053962166686400523) (lf 120407060603027) (lf 120407060603027)) (node (lf 48933703852101) (lf 1080963973643763766) (lf 48933703852101) (lf 48933703852101)) (node (lf 61029808136231) (lf 9150612004428334268512) (lf 61029808136231) (lf 61029808136231)) (node (lf 3522875) (lf 828753600833699860) (lf 3522875) (lf 3522875)))) (node (node (node (lf 1204359) (lf 3375485) (lf 127554489466918) (lf 1204359)) (node (lf 162730942472200) (lf 119857237147676) (lf 162730942472200) (lf 162730942472200)) (node (lf 8043744303020015894674) (lf 1053967664244621370) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 1080995317913600174) (lf 972874284387729456) (lf 1080995317913600174) (lf 1080995317913600174))) (node (node (lf 253969) (lf 954857688062918700) (lf 1071978769453793374) (lf 253969)) (node (lf 97318457409680) (lf 15704342568) (lf 97318457409680) (lf 97318457409680)) (node (lf 16711885001) (lf 136352864600136) (lf 16711885001) (lf 16711885001)) (node (lf 7986667575) (lf 1044917586049024008) (lf 7986667575) (lf 7986667575))) (node (node (lf 1220741) (lf 1117002667811340360) (lf 1220741) (lf 1220741)) (node (lf 175926223011888) (lf 8855337969871575646252) (lf 175926223011888) (lf 175926223011888)) (node (lf 1585320401457348696) (lf 136355548954736) (lf 1585320401457348696) (lf 1585320401457348696)) (node (lf 3326221) (lf 7674521151578461880332) (lf 3326221) (lf 3326221))) (node (node (lf 14832345243) (lf 1117019160485757030) (lf 14832345243) (lf 14832345243)) (node (lf 1044953874766045320) (lf 8043735279319965663286) (lf 1044953874766045320) (lf 1044953874766045320)) (node (lf 132506789404873) (lf 138001461084168) (lf 132506789404873) (lf 132506789404873)) (node (lf 3293511) (lf 936830091722801172) (lf 3293511) (lf 3293511)))) (node (node (node (lf 4630683653) (lf 85764591550475) (lf 882806693846089776) (lf 4630683653)) (node (lf 59926672416811) (lf 8412697168098940895260) (lf 59926672416811) (lf 59926672416811)) (node (lf 990910679573102740) (lf 14227767360) (lf 990910679573102740) (lf 990910679573102740)) (node (lf 141303419363505) (lf 138003206357080) (lf 141303419363505) (lf 141303419363505))) (node (node (lf 1433759) (lf 1080963975187660854) (lf 999906875724578884) (lf 1433759)) (node (lf 1515669) (lf 1080983764853276712) (lf 1515669) (lf 1515669)) (node (lf 122610245001371) (lf 9150566955237920948296) (lf 122610245001371) (lf 122610245001371)) (node (lf 1153058410315186360) (lf 882806691161735176) (lf 1153058410315186360) (lf 1153058410315186360))) (node (node (lf 12282224791) (lf 15704612970) (lf 12282224791) (lf 12282224791)) (node (lf 55531042021443) (lf 8855392013067104190508) (lf 55531042021443) (lf 55531042021443)) (node (lf 17248821457) (lf 8634103163766457532500) (lf 17248821457) (lf 17248821457)) (node (lf 3195163) (lf 828755799320117260) (lf 3195163) (lf 3195163))) (node (node (lf 14966579355) (lf 6715389547731715719196) (lf 14966579355) (lf 14966579355)) (node (lf 5436465227) (lf 9150611981338590085174) (lf 5436465227) (lf 5436465227)) (node (lf 13355929156955920744490) (lf 138001461182484) (lf 13355929156955920744490) (lf 13355929156955920744490)) (node (lf 3359067) (lf 8781415873493153955862) (lf 3359067) (lf 3359067)))) (node (node (node (lf 1122439) (lf 1026906486276390940) (lf 127555160555568) (lf 1122439)) (node (lf 1433647) (lf 1053936877918584872) (lf 1433647) (lf 1433647)) (node (lf 1777753) (lf 1117009263874179136) (lf 1777753) (lf 1777753)) (node (lf 958515) (lf 1130534362313244752) (lf 958515) (lf 958515))) (node (node (lf 11879456905) (lf 136347495383051) (lf 1044953874765119568) (lf 11879456905)) (node (lf 105015642742935) (lf 8043600165833586163756) (lf 105015642742935) (lf 105015642742935)) (node (lf 14832853149) (lf 125358553464916) (lf 14832853149) (lf 14832853149)) (node (lf 2105565) (lf 8191237149027105013768) (lf 2105565) (lf 2105565))) (node (node (lf 1515669) (lf 1117009265149542484) (lf 1515669) (lf 1515669)) (node (lf 8412670170696942895236) (lf 9150620983040286703660) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 1876069) (lf 8855464093750886432854) (lf 1876069) (lf 1876069)) (node (lf 3195179) (lf 909831587729326092) (lf 3195179) (lf 3195179))) (node (node (lf 1466531) (lf 7822239228152575868956) (lf 1466531) (lf 1466531)) (node (lf 1071978771065200842) (lf 954873077803057210) (lf 1071978771065200842) (lf 1071978771065200842)) (node (lf 7315742765) (lf 1130525562596212762) (lf 7315742765) (lf 7315742765)) (node (lf 3457381) (lf 1044953870872805398) (lf 3457381) (lf 3457381))))) (node (node (node (node (lf 548869) (lf 3391859) (lf 909828290939273254) (lf 548869)) (node (lf 88859811120685952352403462) (lf 1035913683047809052) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 5839167571) (lf 1035944469373550650) (lf 5839167571) (lf 5839167571)) (node (lf 7449927727) (lf 1130517867088445482) (lf 7449927727) (lf 7449927727))) (node (node (lf 1155085) (lf 131950455947304) (lf 122058139484230) (lf 1155085)) (node (lf 62125695688745) (lf 125351036977192) (lf 62125695688745) (lf 62125695688745)) (node (lf 136903762043081) (lf 1117019159478976576) (lf 136903762043081) (lf 136903762043081)) (node (lf 958565) (lf 1044916486537379848) (lf 958565) (lf 958565))) (node (node (lf 1220629) (lf 136347495432203) (lf 1220629) (lf 1220629)) (node (lf 4362575917) (lf 981879282807078956) (lf 4362575917) (lf 4362575917)) (node (lf 122610245099679) (lf 128657893703776) (lf 122610245099679) (lf 122610245099679)) (node (lf 3514795) (lf 828743704692031500) (lf 3514795) (lf 3514795))) (node (node (lf 981871590655615114) (lf 1026943869403299936) (lf 981871590655615114) (lf 981871590655615114)) (node (lf 119311039013061) (lf 8265042165009354391606) (lf 119311039013061) (lf 119311039013061)) (node (lf 131407277777063) (lf 9150639026026098540640) (lf 131407277777063) (lf 131407277777063)) (node (lf 3440961) (lf 828759098391920660) (lf 3440961) (lf 3440961)))) (node (node (node (lf 1335435) (lf 3473789) (lf 828759099868315690) (lf 1335435)) (node (lf 90068884532267570048622602) (lf 128653330300956) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 102762974726248130400632900) (lf 1117019159478976570) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 62129856946257) (lf 12752191605) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 81605370723245044590002182) (lf 1116987274916986924) (lf 972885284402954308) (lf 81605370723245044590002182)) (node (lf 131953275027600) (lf 1026937269984591912) (lf 131953275027600) (lf 131953275027600)) (node (lf 52232909840411) (lf 8412670170690432434248) (lf 52232909840411) (lf 52232909840411)) (node (lf 16577781975) (lf 828753600028393480) (lf 16577781975) (lf 16577781975))) (node (node (lf 117108525670533) (lf 14362402902) (lf 117108525670533) (lf 117108525670533)) (node (lf 4765294659) (lf 119858310889516) (lf 4765294659) (lf 4765294659)) (node (lf 123710025212113) (lf 8634040113371674230868) (lf 123710025212113) (lf 123710025212113)) (node (lf 3260687) (lf 828747003226963980) (lf 3260687) (lf 3260687))) (node (node (lf 121506572181645) (lf 1117024657037197323) (lf 121506572181645) (lf 121506572181645)) (node (lf 12175328519692063694858) (lf 9150539923744552026166) (lf 12175328519692063694858) (lf 12175328519692063694858)) (node (lf 136904835899593) (lf 1130525561388253192) (lf 136904835899593) (lf 136904835899593)) (node (lf 3244363) (lf 7969930269934786052116) (lf 3244363) (lf 3244363)))) (node (node (node (lf 13221568645) (lf 85765799510027) (lf 999900284157935664) (lf 13221568645)) (node (lf 11068532865974057410602) (lf 8634103132980131954716) (lf 11068532865974057410602) (lf 11068532865974057410602)) (node (lf 48934106488855) (lf 15301640256) (lf 48934106488855) (lf 48934106488855)) (node (lf 132507057660081) (lf 138004682752110) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 1187857) (lf 109960223064122) (lf 8191327254005001420868) (lf 1187857)) (node (lf 65424633159703) (lf 1035953265466703912) (lf 65424633159703) (lf 65424633159703)) (node (lf 9224371956933029609626) (lf 8486529204579442917448) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 2056427) (lf 999900281473581064) (lf 2056427) (lf 2056427))) (node (node (lf 7896026205551422750854) (lf 16643981323) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 11953940559313576148996) (lf 8855401020266358947884) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 7181475939) (lf 8855473099850629562452) (lf 7181475939) (lf 7181475939)) (node (lf 3490077) (lf 7453250294686092181516) (lf 3490077) (lf 3490077))) (node (node (lf 1302685) (lf 94568469331996) (lf 1302685) (lf 1302685)) (node (lf 5302214727) (lf 109955995140154) (lf 5302214727) (lf 5302214727)) (node (lf 131407411962059) (lf 1130525562327777302) (lf 131407411962059) (lf 131407411962059)) (node (lf 3539291) (lf 882806692101259286) (lf 3539291) (lf 3539291)))) (node (node (node (lf 40134926016521) (lf 1080949679992307723) (lf 1044953872617635888) (lf 40134926016521)) (node (lf 3154468903) (lf 981884780365135912) (lf 3154468903) (lf 3154468903)) (node (lf 53332287348809) (lf 1035945568885194816) (lf 53332287348809) (lf 53332287348809)) (node (lf 811091) (lf 5460866824533992112136) (lf 811091) (lf 811091))) (node (node (lf 14027202705) (lf 109955995140107) (lf 14027202705) (lf 14027202705)) (node (lf 9076653869361651925142) (lf 9150404810258172526636) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 1008927827197329564) (lf 136353669906516) (lf 1008927827197329564) (lf 1008927827197329564)) (node (lf 25636552814) (lf 972852292208869384) (lf 25636552814) (lf 25636552814))) (node (node (lf 14564139157) (lf 1008923970718318603) (lf 14564139157) (lf 14564139157)) (node (lf 98530627489893313900199942) (lf 100059853570102) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 1603345246266892356) (lf 9150639020528540401750) (lf 1603345246266892356) (lf 1603345246266892356)) (node (lf 3457325) (lf 909804095509413900) (lf 3457325) (lf 3457325))) (node (node (lf 15235080355) (lf 10469457948) (lf 15235080355) (lf 15235080355)) (node (lf 53331750363153) (lf 1035937872303685690) (lf 53331750363153) (lf 53331750363153)) (node (lf 13429734148749317144620) (lf 1130500274633703462) (lf 13429734148749317144620) (lf 13429734148749317144620)) (node (lf 3424615) (lf 7674611231267590848538) (lf 3424615) (lf 3424615))))) (node (node (node (node (lf 548883) (lf 3408249) (lf 127555698212902) (lf 548883)) (node (lf 819750800901554310) (lf 109961632350236) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 14698586323) (lf 1117010363385823290) (lf 14698586323) (lf 14698586323)) (node (lf 132507192090799) (lf 101166881873968) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 95118293082253) (lf 819749693805658119) (lf 127556906319946) (lf 95118293082253)) (node (lf 62126769446957) (lf 13422362664) (lf 62126769446957) (lf 62126769446957)) (node (lf 136904298930389) (lf 116561655005256) (lf 136904298930389) (lf 136904298930389)) (node (lf 8121147495) (lf 828744803935240200) (lf 8121147495) (lf 8121147495))) (node (node (lf 1220755) (lf 963880280480464968) (lf 1220755) (lf 1220755)) (node (lf 12819284142) (lf 1053936877918748716) (lf 12819284142) (lf 12819284142)) (node (lf 1008928926708908190) (lf 128658162139236) (lf 1008928926708908190) (lf 1008928926708908190)) (node (lf 3227913) (lf 7453151215494289850380) (lf 3227913) (lf 3227913))) (node (node (lf 15944730714125) (lf 1080987063388209163) (lf 15944730714125) (lf 15944730714125)) (node (lf 128106595131529) (lf 116560447045686) (lf 128106595131529) (lf 128106595131529)) (node (lf 1071984270166999206) (lf 8855491124144743727206) (lf 1071984270166999206) (lf 1071984270166999206)) (node (lf 3547567) (lf 101165002440724) (lf 3547567) (lf 3547567)))) (node (node (node (lf 1597603) (lf 3383707) (lf 972878685991010346) (lf 1597603)) (node (lf 129204361715875) (lf 8043735265026314502172) (lf 129204361715875) (lf 129204361715875)) (node (lf 121510599237829) (lf 954873077803057216) (lf 121510599237829) (lf 121510599237829)) (node (lf 1657386792662171696) (lf 138003608961118) (lf 1657386792662171696) (lf 1657386792662171696))) (node (node (lf 1433745) (lf 12214919222) (lf 15570812998) (lf 1433745)) (node (lf 3691405331) (lf 981902372551442472) (lf 3691405331) (lf 3691405331)) (node (lf 12765561280206010400794) (lf 8043744296414825070664) (lf 12765561280206010400794) (lf 12765561280206010400794)) (node (lf 2039929) (lf 855777396815904776) (lf 2039929) (lf 2039929))) (node (node (lf 10256632915856606773254) (lf 15033491552) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 6644392003) (lf 128654404042796) (lf 6644392003) (lf 6644392003)) (node (lf 141302345490641) (lf 8486484175180238897236) (lf 141302345490641) (lf 141302345490641)) (node (lf 3195157) (lf 8191048000041778364428) (lf 3195157) (lf 3195157))) (node (node (lf 6375596059) (lf 10469310492) (lf 6375596059) (lf 6375596059)) (node (lf 129207314768067) (lf 9150548930943806783542) (lf 129207314768067) (lf 129207314768067)) (node (lf 1117020816129425608) (lf 1130496974353940492) (lf 1117020816129425608) (lf 1117020816129425608)) (node (lf 3342673) (lf 1044953870738587668) (lf 3342673) (lf 3342673)))) (node (node (node (lf 1220741) (lf 10470121500) (lf 999903582692818992) (lf 1220741)) (node (lf 97318390292621) (lf 94561892663336) (lf 97318390292621) (lf 97318390292621)) (node (lf 135804653084887) (lf 16643981376) (lf 135804653084887) (lf 135804653084887)) (node (lf 141303419117745) (lf 138004682096710) (lf 141303419117745) (lf 141303419117745))) (node (node (lf 3288473609) (lf 117656804573242) (lf 972891874627551302) (lf 3288473609)) (node (lf 1396180759362191382) (lf 1080992560946429992) (lf 1396180759362191382) (lf 1396180759362191382)) (node (lf 6510321755) (lf 8634112164368642523208) (lf 6510321755) (lf 6510321755)) (node (lf 893021) (lf 104462732017672) (lf 893021) (lf 893021))) (node (node (lf 14563860629) (lf 1008922873824018516) (lf 14563860629) (lf 14563860629)) (node (lf 125908377182403) (lf 8855419034664868462636) (lf 125908377182403) (lf 125908377182403)) (node (lf 15369789635) (lf 9150666041026793046100) (lf 15369789635) (lf 15369789635)) (node (lf 3227943) (lf 1044931879968833548) (lf 3227943) (lf 3227943))) (node (node (lf 1843357) (lf 8412490002516081475612) (lf 1843357) (lf 1843357)) (node (lf 7449731143) (lf 119852807749690) (lf 7449731143) (lf 7449731143)) (node (lf 9224444023324234498250) (lf 1130500273828397082) (lf 9224444023324234498250) (lf 9224444023324234498250)) (node (lf 3342687) (lf 127555698081814) (lf 3342687) (lf 3342687)))) (node (node (node (lf 9740205152083120300038) (lf 9328656424) (lf 114361961480272) (lf 9740205152083120300038)) (node (lf 11879702695) (lf 4295442472) (lf 11879702695) (lf 11879702695)) (node (lf 66526963769429) (lf 1008926169741606976) (lf 66526963769429) (lf 66526963769429)) (node (lf 2056439) (lf 630578719320277000) (lf 2056439) (lf 2056439))) (node (node (lf 1812127763) (lf 524299) (lf 1812127763) (lf 1812127763)) (node (lf 1515703) (lf 954857684640153644) (lf 1515703) (lf 1515703)) (node (lf 6510338135) (lf 126458199326806) (lf 6510338135) (lf 6510338135)) (node (lf 17249018081) (lf 7969930263337716285448) (lf 17249018081) (lf 17249018081))) (node (node (lf 14564139145) (lf 1080981567373705302) (lf 14564139145) (lf 14564139145)) (node (lf 98531217821735768159698950) (lf 1116992771199549494) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 130307766132933) (lf 9150593986731289870426) (lf 130307766132933) (lf 130307766132933)) (node (lf 3408183) (lf 1044953870201716748) (lf 3408183) (lf 3408183))) (node (node (lf 15369347235) (lf 1008892084880883740) (lf 15369347235) (lf 15369347235)) (node (lf 132505178595529) (lf 14362001466) (lf 132505178595529) (lf 132505178595529)) (node (lf 16175177957) (lf 1130511269750145062) (lf 16175177957) (lf 16175177957)) (node (lf 3506539) (lf 936849887898239002) (lf 3506539) (lf 3506539))))) (node (node (node (node (lf 1138821) (lf 3506553) (lf 7969876236634862157862) (lf 1138821)) (node (lf 8486322024707295297670) (lf 8486403079600620503068) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 14430134467) (lf 1080983764853276730) (lf 14430134467) (lf 14430134467)) (node (lf 131407411994799) (lf 1130511270421233712) (lf 131407411994799) (lf 131407411994799))) (node (node (lf 774698310208405636) (lf 900814492534374444) (lf 999917876880851032) (lf 774698310208405636)) (node (lf 91882494582086001678942224) (lf 14362001448) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (node (lf 16711885013) (lf 125357748158536) (lf 16711885013) (lf 16711885013)) (node (lf 974935) (lf 7453160220494521352200) (lf 974935) (lf 974935))) (node (node (lf 14295408787) (lf 1035937874518523976) (lf 14295408787) (lf 14295408787)) (node (lf 105015575691422) (lf 7822320301741961707564) (lf 105015575691422) (lf 105015575691422)) (node (lf 53332690051161) (lf 131956831289446) (lf 53332690051161) (lf 53332690051161)) (node (lf 3178765) (lf 1044916486805815308) (lf 3178765) (lf 3178765))) (node (node (lf 10478164998020038606860) (lf 1117018059967332363) (lf 10478164998020038606860) (lf 10478164998020038606860)) (node (lf 1044953874766045380) (lf 125356540198966) (lf 1044953874766045380) (lf 1044953874766045380)) (node (lf 132506789404901) (lf 1130494775062216712) (lf 132506789404901) (lf 132506789404901)) (node (lf 3162439) (lf 882786895523250196) (lf 3162439) (lf 3162439)))) (node (node (node (lf 1409359877) (lf 3506559) (lf 972881984525893674) (lf 1409359877)) (node (lf 1053936882281627786) (lf 8043744272225569259548) (lf 1053936882281627786) (lf 1053936882281627786)) (node (lf 990910679573217476) (lf 1026930672914726976) (lf 990910679573217476) (lf 990910679573217476)) (node (lf 141303419363561) (lf 16845881414) (lf 141303419363561) (lf 141303419363561))) (node (node (lf 1695883) (lf 981884780365135883) (lf 127557845893208) (lf 1695883)) (node (lf 12282388643) (lf 1008926169741606952) (lf 12282388643) (lf 12282388643)) (node (lf 121510733439179) (lf 8265123239698251857992) (lf 121510733439179) (lf 121510733439179)) (node (lf 206716307144792) (lf 792708305905909768) (lf 206716307144792) (lf 206716307144792))) (node (node (lf 84023517546408279781031942) (lf 15301640203) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 14161633475) (lf 8043735273822407524396) (lf 14161633475) (lf 14161633475)) (node (lf 15101305049) (lf 8634085149367948017748) (lf 15101305049) (lf 15101305049)) (node (lf 3227927) (lf 828753600296828940) (lf 3227927) (lf 3227927))) (node (node (lf 1564831) (lf 1008892084880736284) (lf 1564831) (lf 1564831)) (node (lf 1053962173398212746) (lf 8855419040162426601526) (lf 1053962173398212746) (lf 1053962173398212746)) (node (lf 61030211084331) (lf 1130517865075179532) (lf 61030211084331) (lf 61030211084331)) (node (lf 3490133) (lf 8781343815899115896854) (lf 3490133) (lf 3490133)))) (node (node (node (lf 73735) (lf 981870486713761803) (lf 7969876242132420296752) (lf 73735)) (node (lf 11879686285) (lf 963864884028997672) (lf 11879686285) (lf 11879686285)) (node (lf 9076798002144061571222) (lf 1026937269984591936) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 9445818464107209818288) (lf 138004280197194) (lf 9445818464107209818288) (lf 9445818464107209818288))) (node (node (lf 1187981) (lf 126452897726522) (lf 127557845057606) (lf 1187981)) (node (lf 135802505339063) (lf 819749694476828716) (lf 135802505339063) (lf 135802505339063)) (node (lf 6510321693) (lf 9150639012831959007304) (lf 6510321693) (lf 6510321693)) (node (lf 2105595) (lf 127556100620296) (lf 2105595) (lf 2105595))) (node (node (lf 12416376969) (lf 1053958868151468043) (lf 12416376969) (lf 12416376969)) (node (lf 125908377182341) (lf 9150593961442522431532) (lf 125908377182341) (lf 125908377182341)) (node (lf 15504007331) (lf 8412724221582542372950) (lf 15504007331) (lf 15504007331)) (node (lf 3424553) (lf 972878683977744396) (lf 3424553) (lf 3424553))) (node (node (lf 1335331) (lf 9150359765465805717532) (lf 1335331) (lf 1335331)) (node (lf 16040730831) (lf 128649974513722) (lf 16040730831) (lf 16040730831)) (node (lf 9224444022773874507946) (lf 137999044624410) (lf 9224444022773874507946) (lf 9224444022773874507946)) (node (lf 3514795) (lf 127556100734998) (lf 3514795) (lf 3514795)))) (node (node (node (lf 106507) (lf 116553870016523) (lf 130854635896942) (lf 106507)) (node (lf 12819226795) (lf 125351036928040) (lf 12819226795) (lf 12819226795)) (node (lf 12691900403601495457864) (lf 1080983764853276736) (lf 12691900403601495457864) (lf 12691900403601495457864)) (node (lf 2056419) (lf 6124985639985762959368) (lf 2056419) (lf 2056419))) (node (node (lf 12013707411) (lf 117656804573248) (lf 12013707411) (lf 12013707411)) (node (lf 1414163272303001642) (lf 1035922479140782124) (lf 1414163272303001642) (lf 1414163272303001642)) (node (lf 6376087639) (lf 123159932829786) (lf 6376087639) (lf 6376087639)) (node (lf 3195139) (lf 1044953869933281288) (lf 3195139) (lf 3195139))) (node (node (lf 50031738740763) (lf 1008926169741606923) (lf 50031738740763) (lf 50031738740763)) (node (lf 40136939708425) (lf 981884780365217846) (lf 40136939708425) (lf 40136939708425)) (node (lf 1062977070778040516) (lf 8855473103149164445786) (lf 1062977070778040516) (lf 1062977070778040516)) (node (lf 3391803) (lf 855766402504769556) (lf 3391803) (lf 3391803))) (node (node (lf 15369347205) (lf 1116978477548388380) (lf 15369347205) (lf 15369347205)) (node (lf 132506252353681) (lf 15435874362) (lf 132506252353681) (lf 132506252353681)) (node (lf 62129856929895) (lf 1130522264866586662) (lf 62129856929895) (lf 62129856929895)) (node (lf 3285391) (lf 8781650062872800903194) (lf 3285391) (lf 3285391)))))) (node (node (node (node (node (lf 90117) (lf 3457393) (lf 104465954029606) (lf 90117)) (node (lf 56628540153895) (lf 981870486714056732) (lf 56628540153895) (lf 56628540153895)) (node (lf 8855446076609906933904) (lf 981901273039798330) (lf 8855446076609906933904) (lf 8855446076609906933904)) (node (lf 61030076833839) (lf 138001461362730) (lf 61030076833839) (lf 61030076833839))) (node (node (lf 1269899) (lf 125353654517800) (lf 1071964475802632260) (lf 1269899)) (node (lf 8781505959783715651750) (lf 116553870213160) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 14564384981) (lf 1117018059967332416) (lf 14564384981) (lf 14564384981)) (node (lf 1728691) (lf 7674512142180183867400) (lf 1728691) (lf 1728691))) (node (node (lf 12013756563) (lf 126452897726528) (lf 12013756563) (lf 12013756563)) (node (lf 4362575931) (lf 11543248940) (lf 4362575931) (lf 4362575931)) (node (lf 123710025195679) (lf 136354072559706) (lf 123710025195679) (lf 123710025195679)) (node (lf 3318163) (lf 6124985642184786214924) (lf 3318163) (lf 3318163))) (node (node (lf 120407194820755) (lf 1053962168901124186) (lf 120407194820755) (lf 120407194820755)) (node (lf 44535120437257) (lf 1116992771199598646) (lf 44535120437257) (lf 44535120437257)) (node (lf 13208400242012121219110) (lf 8634112177562782056544) (lf 13208400242012121219110) (lf 13208400242012121219110)) (node (lf 3350935) (lf 7231871355800711905300) (lf 3350935) (lf 3350935)))) (node (node (node (lf 1335431) (lf 3391869) (lf 7969930279830390702118) (lf 1335431)) (node (lf 1400875) (lf 123155772080156) (lf 1400875) (lf 1400875)) (node (lf 1744981) (lf 1117018059967332410) (lf 1744981) (lf 1744981)) (node (lf 1080995317645164718) (lf 1130525564072607792) (lf 1080995317645164718) (lf 1080995317645164718))) (node (node (lf 647185) (lf 1008900880973791243) (lf 130857454469230) (lf 647185)) (node (lf 131953275027628) (lf 16107044904) (lf 131953275027628) (lf 131953275027628)) (node (lf 9150593986187843240136) (lf 7896161336625625464904) (lf 9150593986187843240136) (lf 9150593986187843240136)) (node (lf 16712130791) (lf 693629114103578632) (lf 16712130791) (lf 16712130791))) (node (node (lf 14295408773) (lf 14228185172) (lf 14295408773) (lf 14295408773)) (node (lf 21475369008) (lf 9150485875051465343020) (lf 21475369008) (lf 21475369008)) (node (lf 1585320401457348688) (lf 8043744303011894837332) (lf 1585320401457348688) (lf 1585320401457348688)) (node (lf 3162383) (lf 8781325796003048243212) (lf 3162383) (lf 3162383))) (node (node (lf 86322065875085) (lf 1080992560946429963) (lf 86322065875085) (lf 86322065875085)) (node (lf 1663051) (lf 8412670160794827784246) (lf 1663051) (lf 1663051)) (node (lf 136904835915977) (lf 137997836664840) (lf 136904835915977) (lf 136904835915977)) (node (lf 3342663) (lf 972858889278636052) (lf 3342663) (lf 3342663)))) (node (node (node (lf 9463472261) (lf 774704900767711243) (lf 101166881488944) (lf 9463472261)) (node (lf 33538393350157) (lf 8486484144393913319452) (lf 33538393350157) (lf 33538393350157)) (node (lf 1761367) (lf 14362001472) (lf 1761367) (lf 1761367)) (node (lf 132507191877809) (lf 138003609010270) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 1695903) (lf 1080963973643681803) (lf 127556502732868) (lf 1695903)) (node (lf 12349489300) (lf 1026943867054456872) (lf 12349489300) (lf 12349489300)) (node (lf 120410684874907) (lf 8412724213885960978504) (lf 120410684874907) (lf 120410684874907)) (node (lf 1153058410315055288) (lf 101164197134344) (lf 1153058410315055288) (lf 1153058410315055288))) (node (node (lf 14429708439) (lf 16107233392) (lf 14429708439) (lf 14429708439)) (node (lf 55531042054213) (lf 9150539918246993887276) (lf 55531042054213) (lf 55531042054213)) (node (lf 9445746397716005191888) (lf 8855464092651374805076) (lf 9445746397716005191888) (lf 9445746397716005191888)) (node (lf 3244315) (lf 855777397084340236) (lf 3244315) (lf 3244315))) (node (node (lf 12819095703) (lf 774704901707366428) (lf 12819095703) (lf 12819095703)) (node (lf 5436465223) (lf 8855473083357955145782) (lf 5436465223) (lf 5436465223)) (node (lf 13355938164155175485482) (lf 1130494776001740822) (lf 13355938164155175485482) (lf 13355938164155175485482)) (node (lf 3391835) (lf 828759098526138390) (lf 3391835) (lf 3391835)))) (node (node (node (lf 1237127) (lf 1035913685262712860) (lf 7969930285327948841008) (lf 1237127)) (node (lf 3288719403) (lf 1116987273641295912) (lf 3288719403) (lf 3288719403)) (node (lf 53332287348821) (lf 981902372551442496) (lf 53332287348821) (lf 53332287348821)) (node (lf 974947) (lf 1130534362850115672) (lf 974947) (lf 974947))) (node (node (lf 14026940553) (lf 136348770959418) (lf 1044957173836922968) (lf 14026940553)) (node (lf 135802505322663) (lf 8264961094718503436332) (lf 135802505322663) (lf 135802505322663)) (node (lf 15101305045) (lf 126458065109076) (lf 15101305045) (lf 15101305045)) (node (lf 1941725) (lf 1044942874816839688) (lf 1941725) (lf 1941725))) (node (node (lf 1777813) (lf 981902375571374166) (lf 1777813) (lf 1777813)) (node (lf 1026937276495052932) (lf 8855491092258906521644) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 13134604257418382426180) (lf 9150611998930776129622) (lf 13134604257418382426180) (lf 13134604257418382426180)) (node (lf 3244331) (lf 936853185493598220) (lf 3244331) (lf 3244331))) (node (node (lf 1859747) (lf 8043600157037493141532) (lf 1859747) (lf 1859747)) (node (lf 1712209) (lf 963880277192015930) (lf 1712209) (lf 1712209)) (node (lf 7584194661) (lf 138004279803930) (lf 7584194661) (lf 7584194661)) (node (lf 3506533) (lf 828753601236353050) (lf 3506533) (lf 3506533))))) (node (node (node (node (lf 155659) (lf 3424627) (lf 936849888703545382) (lf 155659)) (node (lf 100617059360931) (lf 1053928081825726492) (lf 100617059360931) (lf 100617059360931)) (node (lf 6107603027) (lf 1080980466318344250) (lf 6107603027) (lf 6107603027)) (node (lf 110620845065368920025317422) (lf 1130525563669954602) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 80999653353768227677749252) (lf 136348502523944) (lf 15570763846) (lf 80999653353768227677749252)) (node (lf 62126769446959) (lf 126450682822696) (lf 62126769446959) (lf 62126769446959)) (node (lf 14564384969) (lf 1080992560946430016) (lf 14564384969) (lf 14564384969)) (node (lf 958549) (lf 8781316786604770230280) (lf 958549) (lf 958549))) (node (node (lf 1243008891726479364) (lf 136348770959424) (lf 1243008891726479364) (lf 1243008891726479364)) (node (lf 4362575901) (lf 1008900880973955116) (lf 4362575901) (lf 4362575901)) (node (lf 1008928926708973774) (lf 131956428636256) (lf 1008928926708973774) (lf 1008928926708973774)) (node (lf 3547567) (lf 855765302456254476) (lf 3547567) (lf 3547567))) (node (node (lf 981870491076804746) (lf 1026943867054456843) (lf 981870491076804746) (lf 981870491076804746)) (node (lf 128107132035269) (lf 8486403093894271664182) (lf 128107132035269) (lf 128107132035269)) (node (lf 135805324288167) (lf 9150666047623862812768) (lf 135805324288167) (lf 135805324288167)) (node (lf 3473729) (lf 7231916391796985692180) (lf 3473729) (lf 3473729)))) (node (node (node (lf 1597579) (lf 3506557) (lf 855780697632538666) (lf 1597579)) (node (lf 90068884532267569981440010) (lf 131951865233436) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 102762974726248130400632852) (lf 1080992560946430010) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 62129856716849) (lf 16845881528) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 1187979) (lf 100059450884107) (lf 999906882167226436) (lf 1187979)) (node (lf 131953275011216) (lf 1035944469373550632) (lf 131953275011216) (lf 131953275011216)) (node (lf 12765570287955625001034) (lf 8486457146985404858440) (lf 12765570287955625001034) (lf 12765570287955625001034)) (node (lf 16577781943) (lf 747672309632122888) (lf 16577781943) (lf 16577781943))) (node (node (lf 14295474325) (lf 14362001419) (lf 14295474325) (lf 14295474325)) (node (lf 5033730115) (lf 123156845821996) (lf 5033730115) (lf 5033730115)) (node (lf 15101321437) (lf 8855401042256591503444) (lf 15101321437) (lf 15101321437)) (node (lf 3293455) (lf 855768600991186956) (lf 3293455) (lf 3293455))) (node (node (lf 990878240020267148) (lf 774704900767809564) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 99740291233317385788735498) (lf 8043744286519220420662) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 136905372803273) (lf 1130484879725854732) (lf 136905372803273) (lf 136905372803273)) (node (lf 3178833) (lf 8191291198819703324692) (lf 3178833) (lf 3178833)))) (node (node (node (lf 10000375941) (lf 85766202163211) (lf 127555698294832) (lf 10000375941)) (node (lf 90673421238059478307651596) (lf 8855464061865049227292) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 52232641372183) (lf 15435874368) (lf 52232641372183) (lf 52232641372183)) (node (lf 141303419314385) (lf 138002265882694) (lf 141303419314385) (lf 141303419314385))) (node (node (lf 1140957193) (lf 475147) (lf 1044953873959813188) (lf 1140957193)) (node (lf 1396146124410372118) (lf 1117018059967332392) (lf 1396146124410372118) (lf 1396146124410372118)) (node (lf 9224362949183415074970) (lf 8634103157169387765832) (lf 9224362949183415074970) (lf 9224362949183415074970)) (node (lf 2056411) (lf 127555697967112) (lf 2056411) (lf 2056411))) (node (node (lf 1237141) (lf 16644137080) (lf 1237141) (lf 1237141)) (node (lf 97926681115941660810297348) (lf 8265123224305089069100) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 7181492323) (lf 9150621005030519259220) (lf 7181492323) (lf 7181492323)) (node (lf 3522845) (lf 7969759128750899150860) (lf 3522845) (lf 3522845))) (node (node (lf 15100797085) (lf 7822194192156302082076) (lf 15100797085) (lf 15100797085)) (node (lf 6375989323) (lf 524346) (lf 6375989323) (lf 6375989323)) (node (lf 131407411962027) (lf 138004279771158) (lf 131407411962027) (lf 131407411962027)) (node (lf 3211615) (lf 101165136658454) (lf 3211615) (lf 3211615)))) (node (node (node (lf 9740061023700435124228) (lf 1116978478555529244) (lf 107764891713604) (lf 9740061023700435124228)) (node (lf 7449468971) (lf 1026920777309929512) (lf 7449468971) (lf 7449468971)) (node (lf 66526963769431) (lf 1053959967663112256) (lf 66526963769431) (lf 66526963769431)) (node (lf 811059) (lf 6272523563778688778248) (lf 811059) (lf 811059))) (node (node (lf 1204243) (lf 109960491499584) (lf 1204243) (lf 1204243)) (node (lf 9076626847213796245654) (lf 94562295431212) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 1826911) (lf 119861129461846) (lf 1826911) (lf 1826911)) (node (lf 25636552798) (lf 999873890375745544) (lf 25636552798) (lf 25636552798))) (node (node (lf 1515657) (lf 1026938372113596502) (lf 1515657) (lf 1515657)) (node (lf 98531217785703672605851654) (lf 900819985864540214) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 128108474425541) (lf 9150666042126304673878) (lf 128108474425541) (lf 128108474425541)) (node (lf 3178801) (lf 1044946173620207628) (lf 3178801) (lf 3178801))) (node (node (lf 12013887651) (lf 954848888547131420) (lf 12013887651) (lf 12013887651)) (node (lf 12396644407632502259728) (lf 1053952271081603130) (lf 12396644407632502259728) (lf 12396644407632502259728)) (node (lf 16175177963) (lf 101166210785318) (lf 16175177963) (lf 16175177963)) (node (lf 3457383) (lf 8191147086930162090010) (lf 3457383) (lf 3457383))))) (node (node (node (node (lf 548899) (lf 3424633) (lf 1071957877524906022) (lf 548899)) (node (lf 1035923583015338118) (lf 7822320292945868685340) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 14295916739) (lf 1026940568519524410) (lf 14295916739) (lf 14295916739)) (node (lf 132507192058063) (lf 138001058758704) (lf 132507192058063) (lf 132507192058063))) (node (node (lf 95118293049477) (lf 819749693805658123) (lf 972891881070067792) (lf 95118293049477)) (node (lf 35737416572945) (lf 1035937872303685672) (lf 35737416572945) (lf 35737416572945)) (node (lf 15101272277) (lf 117661166649416) (lf 15101272277) (lf 15101272277)) (node (lf 8121147479) (lf 855766401699463176) (lf 8121147479) (lf 8121147479))) (node (node (lf 14295408787) (lf 981894678989979720) (lf 14295408787) (lf 14295408787)) (node (lf 12819284126) (lf 1080958476085624876) (lf 12819284126) (lf 12819284126)) (node (lf 1008928926440472734) (lf 131956697071716) (lf 1008928926440472734) (lf 1008928926440472734)) (node (lf 3260681) (lf 7674512144379207122956) (lf 3260681) (lf 3260681))) (node (node (lf 33537050976269) (lf 1117015861950873696) (lf 33537050976269) (lf 33537050976269)) (node (lf 128107668971721) (lf 117659958689846) (lf 128107668971721) (lf 128107668971721)) (node (lf 1108013067185963174) (lf 16845881461) (lf 1108013067185963174) (lf 1108013067185963174)) (node (lf 3195205) (lf 936849887495585812) (lf 3195205) (lf 3195205)))) (node (node (node (lf 7158066364012550996100) (lf 3408255) (lf 999900283755282474) (lf 7158066364012550996100)) (node (lf 783720904639398026) (lf 8265096193911231774748) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 121510599237781) (lf 963880277192015936) (lf 121510599237781) (lf 121510599237781)) (node (lf 1657386792527724592) (lf 16846225592) (lf 1657386792527724592) (lf 1657386792527724592))) (node (node (lf 1695889) (lf 12214951990) (lf 972891881472720976) (lf 1695889)) (node (lf 1499315) (lf 1008923970718318632) (lf 1499315) (lf 1499315)) (node (lf 12765570287405265141786) (lf 8265105225299742343240) (lf 12765570287405265141786) (lf 12765570287405265141786)) (node (lf 1693419988264583256) (lf 828759097586614280) (lf 1693419988264583256) (lf 1693419988264583256))) (node (node (lf 10256777031044682629126) (lf 15033171979) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 13624713411) (lf 131952938975276) (lf 13624713411) (lf 13624713411)) (node (lf 15101321425) (lf 8855419056655101018196) (lf 15101321425) (lf 15101321425)) (node (lf 3227925) (lf 1044919785340747788) (lf 3227925) (lf 3227925))) (node (node (lf 6375596055) (lf 954848888546983964) (lf 6375596055) (lf 6375596055)) (node (lf 1053962173398212802) (lf 8412697182392592056374) (lf 1053962173398212802) (lf 1053962173398212802)) (node (lf 1117024664621465800) (lf 1130500272888872972) (lf 1117024664621465800) (lf 1117024664621465800)) (node (lf 3375445) (lf 1044957169273520148) (lf 3375445) (lf 3375445)))) (node (node (node (lf 13221666949) (lf 954848888546885643) (lf 127556100948016) (lf 13221666949)) (node (lf 11611234445) (lf 94562295316520) (lf 11611234445) (lf 11611234445)) (node (lf 135804653068439) (lf 963886874261880896) (lf 135804653068439) (lf 135804653068439)) (node (lf 9445818464107210014928) (lf 1130517869235929162) (lf 9445818464107210014928) (lf 9445818464107210014928))) (node (node (lf 5435957257) (lf 119852807700491) (lf 999913472794427462) (lf 5435957257)) (node (lf 105015777091763) (lf 1117021358502264872) (lf 105015777091763) (lf 105015777091763)) (node (lf 6241869909) (lf 8855473093253559795784) (lf 6241869909) (lf 6241869909)) (node (lf 892989) (lf 936853185225162760) (lf 892989) (lf 892989))) (node (node (lf 1237129) (lf 1026937272333533268) (lf 1237129) (lf 1237129)) (node (lf 125908377215173) (lf 9150566939844758159404) (lf 125908377215173) (lf 125908377215173)) (node (lf 15369789603) (lf 8412697199984778100822) (lf 15369789603) (lf 15369789603)) (node (lf 3260711) (lf 104465953816588) (lf 3260711) (lf 3260711))) (node (node (lf 15100780689) (lf 8486276978811053899804) (lf 15100780689) (lf 15100780689)) (node (lf 7449862223) (lf 123151745286202) (lf 7449862223) (lf 7449862223)) (node (lf 9224444023324234498218) (lf 138001058578458) (lf 9224444023324234498218) (lf 9224444023324234498218)) (node (lf 3408225) (lf 1071957876451164182) (lf 3408225) (lf 3408225)))) (node (node (node (lf 13490069641) (lf 109960223064104) (lf 118760007991384) (lf 13490069641)) (node (lf 12819243183) (lf 109955995090984) (lf 12819243183) (lf 12819243183)) (node (lf 66526426865737) (lf 1026940568519524416) (lf 66526426865737) (lf 66526426865737)) (node (lf 2023651) (lf 7674476113383164837896) (lf 2023651) (lf 2023651))) (node (node (lf 5570224147) (lf 1138752) (lf 5570224147) (lf 5570224147)) (node (lf 16711622839) (lf 963864884029112364) (lf 16711622839) (lf 16711622839)) (node (lf 53332690001951) (lf 128657222615126) (lf 53332690001951) (lf 53332690001951)) (node (lf 17248952545) (lf 8191291192222633558024) (lf 17248952545) (lf 17248952545))) (node (node (lf 972878684649324680) (lf 1080981565829988363) (lf 972878684649324680) (lf 972878684649324680)) (node (lf 1646665) (lf 900819985864589366) (lf 1646665) (lf 1646665)) (node (lf 15906709733) (lf 8486529214475047567450) (lf 15906709733) (lf 15906709733)) (node (lf 3424567) (lf 8781623033578455236620) (lf 3424567) (lf 3424567))) (node (node (lf 1876131) (lf 1026906483658801180) (lf 1876131) (lf 1876131)) (node (lf 132506252353743) (lf 14630469690) (lf 132506252353743) (lf 132506252353743)) (node (lf 16175177901) (lf 137999849930790) (lf 16175177901) (lf 16175177901)) (node (lf 3539307) (lf 127555698114586) (lf 3539307) (lf 3539307))))) (node (node (node (node (lf 1204357) (lf 3539321) (lf 936839987327451174) (lf 1204357)) (node (lf 26940786663433) (lf 9150485866255372320796) (lf 26940786663433) (lf 26940786663433)) (node (lf 14430134419) (lf 1117012562409111610) (lf 14430134419) (lf 14430134419)) (node (lf 1080995317913796814) (lf 138000521019440) (lf 1080995317913796814) (lf 1080995317913796814))) (node (node (lf 774704907479523466) (lf 900814492802809900) (lf 127557845844056) (lf 774704907479523466)) (node (lf 91882494649641645491191824) (lf 14630469672) (lf 91882494649641645491191824) (lf 91882494649641645491191824)) (node (lf 136904298930377) (lf 126457259802696) (lf 136904298930377) (lf 136904298930377)) (node (lf 974903) (lf 7674521149379438624776) (lf 974903) (lf 974903))) (node (node (lf 10537312389) (lf 1053952273028038728) (lf 10537312389) (lf 10537312389)) (node (lf 175926223011888) (lf 8265042159511796252716) (lf 175926223011888) (lf 175926223011888)) (node (lf 53332690051153) (lf 136354877866086) (lf 53332690051153) (lf 53332690051153)) (node (lf 3195149) (lf 8781316788803793485836) (lf 3195149) (lf 3195149))) (node (node (lf 85837127663780156267462668) (lf 1117018061242564708) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 972891882211803272) (lf 128655075131446) (lf 972891882211803272) (lf 972891882211803272)) (node (lf 136904835916005) (lf 1130496974085505032) (lf 136904835916005) (lf 136904835916005)) (node (lf 3211591) (lf 7674728321559367811092) (lf 3211591) (lf 3211591)))) (node (node (node (lf 4630585349) (lf 3539327) (lf 999903582290165802) (lf 4630585349)) (node (lf 1053937981793255562) (lf 8265105201110486532124) (lf 1053937981793255562) (lf 1053937981793255562)) (node (lf 990910679573217428) (lf 1035937872303685696) (lf 990910679573217428) (lf 990910679573217428)) (node (lf 132507192074449) (lf 138002266832970) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 1302663) (lf 1008906381149601846) (lf 127558248546398) (lf 1302663)) (node (lf 12282388627) (lf 1026940568519524392) (lf 12282388627) (lf 12282388627)) (node (lf 121510733373595) (lf 8412697192288196706376) (lf 121510733373595) (lf 121510733373595)) (node (lf 141303956185305) (lf 7674638242969750470664) (lf 141303956185305) (lf 141303956185305))) (node (node (lf 10671546515) (lf 15301959780) (lf 10671546515) (lf 10671546515)) (node (lf 15235375299) (lf 8265096202707324796972) (lf 15235375299) (lf 15235375299)) (node (lf 15101305041) (lf 8855446078252865290324) (lf 15101305041) (lf 15101305041)) (node (lf 3277079) (lf 7231871351402665394188) (lf 3277079) (lf 3277079))) (node (node (lf 1826975) (lf 1026906483658653724) (lf 1826975) (lf 1826975)) (node (lf 1053962173196812426) (lf 9150566945342316298294) (lf 1053962173196812426) (lf 1053962173196812426)) (node (lf 59930565173291) (lf 1130525561656688652) (lf 59930565173291) (lf 59930565173291)) (node (lf 3359063) (lf 6494001593950499291158) (lf 3359063) (lf 3359063)))) (node (node (node (lf 188423) (lf 1008892087498440732) (lf 936845484885590064) (lf 188423)) (node (lf 15906250925) (lf 981879282806915112) (lf 15906250925) (lf 15906250925)) (node (lf 1108004270019068054) (lf 1035944469373550656) (lf 1108004270019068054) (lf 1108004270019068054)) (node (lf 9445818464106941382832) (lf 1130534361910591562) (lf 9445818464106941382832) (lf 9445818464106941382832))) (node (node (lf 11879456909) (lf 128649974464523) (lf 127558247759942) (lf 11879456909)) (node (lf 101717107859607) (lf 7379517379178834346028) (lf 101717107859607) (lf 101717107859607)) (node (lf 6241820701) (lf 117661971955796) (lf 6241820701) (lf 6241820701)) (node (lf 2056429) (lf 882780298453483528) (lf 2056429) (lf 2056429))) (node (node (lf 14563860617) (lf 1080980467862077524) (lf 14563860617) (lf 14563860617)) (node (lf 1026937276696404162) (lf 8634103141776224976940) (lf 1026937276696404162) (lf 1026937276696404162)) (node (lf 15772442819) (lf 8634085150467459645526) (lf 15772442819) (lf 15772442819)) (node (lf 3457321) (lf 127555697999884) (lf 3457321) (lf 3457321))) (node (node (lf 2886000675) (lf 819740897981153308) (lf 2886000675) (lf 2886000675)) (node (lf 14966972619) (lf 131948912050234) (lf 14966972619) (lf 14966972619)) (node (lf 1941613) (lf 1130514567479771162) (lf 1941613) (lf 1941613)) (node (lf 3375461) (lf 7969876227838769135638) (lf 3375461) (lf 3375461)))) (node (node (node (lf 221195) (lf 117656804573224) (lf 107764488126532) (lf 221195)) (node (lf 16040452267) (lf 126450682773544) (lf 16040452267) (lf 16040452267)) (node (lf 12691900407449987498056) (lf 1026943867054456896) (lf 12691900407449987498056) (lf 12691900407449987498056)) (node (lf 2056403) (lf 6493920521460625080328) (lf 2056403) (lf 2056403))) (node (node (lf 14161191059) (lf 117653516058635) (lf 14161191059) (lf 14161191059)) (node (lf 1414163272303001626) (lf 1053936877918699564) (lf 1414163272303001626) (lf 1414163272303001626)) (node (lf 6376087583) (lf 125358956118106) (lf 6376087583) (lf 6376087583)) (node (lf 3252619) (lf 8781623031379431981064) (lf 3252619) (lf 3252619))) (node (node (lf 85231410240267290920763402) (lf 1026940571136852058) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 48933703852103) (lf 1008906378532094006) (lf 48933703852103) (lf 48933703852103)) (node (lf 1892455) (lf 9150621008329054142554) (lf 1892455) (lf 1892455)) (node (lf 3440955) (lf 7231799298206673846292) (lf 3440955) (lf 3440955))) (node (node (lf 1876101) (lf 900805692213428252) (lf 1876101) (lf 1876101)) (node (lf 1080987069898670280) (lf 15704342586) (lf 1080987069898670280) (lf 1080987069898670280)) (node (lf 7584211051) (lf 1130525563401519142) (lf 7584211051) (lf 7584211051)) (node (lf 3309935) (lf 828755801064947750) (lf 3309935) (lf 3309935)))))) (node (node (node (node (node (lf 155653) (lf 3482023) (lf 882806693175001126) (lf 155653)) (node (lf 88858040197222780681601030) (lf 1008892084880932892) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 1080987069898621072) (lf 1008922871206674490) (lf 1080987069898621072) (lf 1080987069898621072)) (node (lf 7449960527) (lf 138000118366250) (lf 7449960527) (lf 7449960527))) (node (node (lf 1400971) (lf 126450682626059) (lf 114361557975110) (lf 1400971)) (node (lf 1450033) (lf 119852807749672) (lf 1450033) (lf 1450033)) (node (lf 136904298930391) (lf 1053968763756265536) (lf 136904298930391) (lf 136904298930391)) (node (lf 1126035161941164210) (lf 7969660047360073564168) (lf 1126035161941164210) (lf 1126035161941164210))) (node (node (lf 14161240211) (lf 128649974513675) (lf 14161240211) (lf 14161240211)) (node (lf 4094124077) (lf 954857684640202796) (lf 4094124077) (lf 4094124077)) (node (lf 123710025162959) (lf 125359358771296) (lf 123710025162959) (lf 123710025162959)) (node (lf 3449251) (lf 6272559594774731063308) (lf 3449251) (lf 3449251))) (node (node (lf 711654513434574986) (lf 1080983764853276683) (lf 711654513434574986) (lf 711654513434574986)) (node (lf 48933166948361) (lf 109963377180726) (lf 48933166948361) (lf 48933166948361)) (node (lf 13208400238163494748198) (lf 8855473106447699329120) (lf 13208400238163494748198) (lf 13208400238163494748198)) (node (lf 3375425) (lf 747678906701889556) (lf 3375425) (lf 3375425)))) (node (node (node (lf 1597575) (lf 3416479) (lf 8191327237512327004198) (lf 1597575)) (node (lf 58827831877675) (lf 125354795368476) (lf 58827831877675) (lf 58827831877675)) (node (lf 51133264076869) (lf 1053968763756265530) (lf 51133264076869) (lf 51133264076869)) (node (lf 1076488969238724782) (lf 138004279984176) (lf 1076488969238724782) (lf 1076488969238724782))) (node (node (lf 385055) (lf 1035922481355735084) (lf 107764890779716) (lf 385055)) (node (lf 1080961229026328720) (lf 16643981352) (lf 1080961229026328720) (lf 1080961229026328720)) (node (lf 1794139) (lf 8043735289215570313288) (lf 1794139) (lf 1794139)) (node (lf 16712130775) (lf 7674539163777948139528) (lf 16712130775) (lf 16712130775))) (node (node (lf 1745045) (lf 14227767307) (lf 1745045) (lf 1745045)) (node (lf 175926223011888) (lf 116559775957036) (lf 175926223011888) (lf 175926223011888)) (node (lf 1585320401457315920) (lf 8265105231896812109908) (lf 1585320401457315920) (lf 1585320401457315920)) (node (lf 3211535) (lf 6125012663782550487052) (lf 3211535) (lf 3211535))) (node (node (lf 10537312397) (lf 1117021359777448042) (lf 10537312397) (lf 10537312397)) (node (lf 12175256455500754599946) (lf 8486457137089800208438) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 136905372803301) (lf 1130517864806744072) (lf 136905372803301) (lf 136905372803301)) (node (lf 3162443) (lf 999880487445512212) (lf 3162443) (lf 3162443)))) (node (node (node (lf 10000343173) (lf 819740903416971292) (lf 936849889374634032) (lf 10000343173)) (node (lf 59926672416781) (lf 8855419025868775440412) (lf 59926672416781) (lf 59926672416781)) (node (lf 52232775721031) (lf 14630469696) (lf 52232775721031) (lf 52232775721031)) (node (lf 132507057856721) (lf 15570813045) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 1695919) (lf 1116992772206690358) (lf 7969930296323065118788) (lf 1695919)) (node (lf 1499191) (lf 1035951066443415592) (lf 1499191) (lf 1499191)) (node (lf 9224371956933029675210) (lf 8634085142770878251080) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 1121531562716496056) (lf 936849886690279432) (lf 1121531562716496056) (lf 1121531562716496056))) (node (node (lf 14429905047) (lf 16107044875) (lf 14429905047) (lf 14429905047)) (node (lf 55531042021381) (lf 8043744281021662281772) (lf 55531042021381) (lf 55531042021381)) (node (lf 1859683) (lf 9150611997831264501844) (lf 1859683) (lf 1859683)) (node (lf 3293467) (lf 7231889365801174908940) (lf 3293467) (lf 3293467))) (node (node (lf 14966579351) (lf 774704902110019612) (lf 14966579351) (lf 14966579351)) (node (lf 6376005711) (lf 9150620988537844842550) (lf 6376005711) (lf 6376005711)) (node (lf 131407546245347) (lf 1130496975025029142) (lf 131407546245347) (lf 131407546245347)) (node (lf 3440987) (lf 855780696290361366) (lf 3440987) (lf 3440987)))) (node (node (node (lf 1368199) (lf 1053928081825431563) (lf 1044949474571059248) (lf 1368199)) (node (lf 3288719399) (lf 100059853537320) (lf 3288719399) (lf 3288719399)) (node (lf 48934106603593) (lf 1008923970718318656) (lf 48934106603593) (lf 48934106603593)) (node (lf 974931) (lf 138004280361054) (lf 974931) (lf 974931))) (node (node (lf 1450129) (lf 109955995140103) (lf 1071984269562069086) (lf 1450129)) (node (lf 7010591510958326464662) (lf 8486322023603420708908) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 15101304989) (lf 128657088397396) (lf 15101304989) (lf 15101304989)) (node (lf 140754267504860) (lf 909801896486158344) (lf 140754267504860) (lf 140754267504860))) (node (node (lf 12416360585) (lf 981902372551442443) (lf 12416360585) (lf 12416360585)) (node (lf 1026937276696404100) (lf 9150638997438796218412) (lf 1026937276696404100) (lf 1026937276696404100)) (node (lf 1603345246266892386) (lf 9150621006130030886998) (lf 1603345246266892386) (lf 1603345246266892386)) (node (lf 3326251) (lf 972881982512627724) (lf 3326251) (lf 3326251))) (node (node (lf 11476983971) (lf 85766202408988) (lf 11476983971) (lf 11476983971)) (node (lf 53331750412361) (lf 1008916274136809530) (lf 53331750412361) (lf 53331750412361)) (node (lf 7584194605) (lf 1130534358689366042) (lf 7584194605) (lf 7584194605)) (node (lf 3539301) (lf 828755800259641370) (lf 3539301) (lf 3539301))))) (node (node (node (node (lf 286731) (lf 3252619) (lf 972878685722574886) (lf 286731)) (node (lf 127005875298467) (lf 1080949679992602652) (lf 127005875298467) (lf 127005875298467)) (node (lf 6107619411) (lf 1117009263874179130) (lf 6107619411) (lf 6107619411)) (node (lf 132507192090855) (lf 138004279935018) (lf 132507192090855) (lf 132507192090855))) (node (node (lf 9887580933094851559428) (lf 136347495235595) (lf 130854232637510) (lf 9887580933094851559428)) (node (lf 35737416605737) (lf 128649974513704) (lf 35737416605737) (lf 35737416605737)) (node (lf 16711885015) (lf 1117021358502264896) (lf 16711885015) (lf 16711885015)) (node (lf 2023543) (lf 5682272789415183171592) (lf 2023543) (lf 2023543))) (node (node (lf 10182981046450943836164) (lf 13422362635) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 4094009373) (lf 1026915279751872556) (lf 4094009373) (lf 4094009373)) (node (lf 8265145767599913156766) (lf 136354475212896) (lf 8265145767599913156766) (lf 8265145767599913156766)) (node (lf 3178761) (lf 7231790286609372577804) (lf 3178761) (lf 3178761))) (node (node (lf 981871590588432522) (lf 1035951068658057312) (lf 981871590588432522) (lf 981871590588432522)) (node (lf 114912455598217) (lf 8633977046484216512566) (lf 114912455598217) (lf 114912455598217)) (node (lf 1108016365787996386) (lf 9150621013826612281444) (lf 1108016365787996386) (lf 1108016365787996386)) (node (lf 3506497) (lf 792714902975676436) (lf 3506497) (lf 3506497)))) (node (node (node (lf 1335443) (lf 3539325) (lf 104465954062378) (lf 1335443)) (node (lf 129204361732267) (lf 136349911810076) (lf 129204361732267) (lf 129204361732267)) (node (lf 102762974726248130400518164) (lf 1117021358502264890) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 62129722499121) (lf 138002266783818) (lf 62129722499121) (lf 62129722499121))) (node (node (lf 1187975) (lf 100059853537291) (lf 114361960628294) (lf 1187975)) (node (lf 1466419) (lf 1053958868151468072) (lf 1466419) (lf 1466419)) (node (lf 12765570287955625000986) (lf 8634031099575349706824) (lf 12765570287955625000986) (lf 12765570287955625000986)) (node (lf 16577650871) (lf 7674593206973476683784) (lf 16577650871) (lf 16577650871))) (node (node (lf 14295408773) (lf 14630469643) (lf 14295408773) (lf 14295408773)) (node (lf 5033746499) (lf 125355869110316) (lf 5033746499) (lf 5033746499)) (node (lf 123710025179345) (lf 9150548947436481200212) (lf 123710025179345) (lf 123710025179345)) (node (lf 3326223) (lf 693631313126834188) (lf 3326223) (lf 3326223))) (node (node (lf 1302559) (lf 85765799608348) (lf 1302559) (lf 1302559)) (node (lf 120410416439491) (lf 8265105215404137693238) (lf 120410416439491) (lf 120410416439491)) (node (lf 1117024664621465828) (lf 1130488178260787212) (lf 1117024664621465828) (lf 1117024664621465828)) (node (lf 3211601) (lf 1044949472692011028) (lf 3211601) (lf 3211601)))) (node (node (node (lf 1155205) (lf 900805696441352220) (lf 1071957878195994672) (lf 1155205)) (node (lf 11068532865974057410572) (lf 9150666010240467468316) (lf 11068532865974057410572) (lf 11068532865974057410572)) (node (lf 103367511432038939215151174) (lf 15704342592) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 141303419314353) (lf 138002668585030) (lf 141303419314353) (lf 141303419314353))) (node (node (lf 3288473613) (lf 1138746) (lf 1044957172494745668) (lf 3288473613)) (node (lf 1396180759362289702) (lf 1080990361923141672) (lf 1396180759362289702) (lf 1396180759362289702)) (node (lf 9224371956382669815962) (lf 8855464086054305038408) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 958573) (lf 1071957875511640072) (lf 958573) (lf 958573))) (node (node (lf 10134659209) (lf 963886877550231636) (lf 10134659209) (lf 10134659209)) (node (lf 117111478853827) (lf 8412697176895033917484) (lf 117111478853827) (lf 117111478853827)) (node (lf 15504023779) (lf 8855491114249139077204) (lf 15504023779) (lf 15504023779)) (node (lf 3162407) (lf 8781415867995595816972) (lf 3162407) (lf 3162407))) (node (node (lf 1843359) (lf 7895981168451274506268) (lf 1843359) (lf 1843359)) (node (lf 7449731147) (lf 116553870213178) (lf 7449731147) (lf 7449731147)) (node (lf 131407411765419) (lf 1130494776270176282) (lf 131407411765419) (lf 131407411765419)) (node (lf 3277151) (lf 936849887629803542) (lf 3277151) (lf 3277151)))) (node (node (node (lf 9740205138888510980100) (lf 1116978477548142603) (lf 12752191558) (lf 9740205138888510980100)) (node (lf 7449468967) (lf 1035927976698888232) (lf 7449468967) (lf 7449468967)) (node (lf 66526426882121) (lf 1080981565829988416) (lf 66526426882121) (lf 66526426882121)) (node (lf 679987) (lf 828739306377019400) (lf 679987) (lf 679987))) (node (node (lf 1543675923) (lf 524295) (lf 1543675923) (lf 1543675923)) (node (lf 9076653869361651826838) (lf 900814488306401324) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 53332690034775) (lf 123159664394326) (lf 53332690034775) (lf 53332690034775)) (node (lf 25636487262) (lf 127552476200968) (lf 25636487262) (lf 25636487262))) (node (node (lf 1777801) (lf 1035945571099918422) (lf 1777801) (lf 1777801)) (node (lf 98531217821732469624815622) (lf 12214288438) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 15638241507) (lf 8412724223781565628506) (lf 15638241507) (lf 15638241507)) (node (lf 3309873) (lf 8781559983183671934988) (lf 3309873) (lf 3309873))) (node (node (lf 15235113123) (lf 963856087936090140) (lf 15235113123) (lf 15235113123)) (node (lf 12396716465226540187664) (lf 1117002666804314170) (lf 12396716465226540187664) (lf 12396716465226540187664)) (node (lf 15906726117) (lf 138001058676774) (lf 15906726117) (lf 15906726117)) (node (lf 3539303) (lf 104465953931290) (lf 3539303) (lf 3539303))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3449251) (lf 999903582021730342) (lf 77978150488493595035746308)) (node (lf 1035927981061849222) (lf 8043681221830785957916) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 14295916691) (lf 1035947767908483130) (lf 14295916691) (lf 14295916691)) (node (lf 132507192058031) (lf 104465416757296) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 6346382602072256233604) (lf 94561892663307) (lf 999913478834339920) (lf 6346382602072256233604)) (node (lf 62126769446953) (lf 1117002666804314152) (lf 62126769446953) (lf 62126769446953)) (node (lf 136903762026697) (lf 119860189937736) (lf 136903762026697) (lf 136903762026697)) (node (lf 8121147447) (lf 7231799291609604079624) (lf 8121147447) (lf 8121147447))) (node (node (lf 10537312403) (lf 1008916276754251848) (lf 10537312403) (lf 10537312403)) (node (lf 12819218590) (lf 1116987273641459756) (lf 12819218590) (lf 12819218590)) (node (lf 1004422578034032798) (lf 136354743648356) (lf 1004422578034032798) (lf 1004422578034032798)) (node (lf 3293449) (lf 7969660049559096819724) (lf 3293449) (lf 3293449))) (node (node (lf 10478020865789331144716) (lf 1117015860944044043) (lf 10478020865789331144716) (lf 10478020865789331144716)) (node (lf 128107132035209) (lf 119858981978166) (lf 128107132035209) (lf 128107132035209)) (node (lf 1108016365787996326) (lf 1130480481410842632) (lf 1108016365787996326) (lf 1108016365787996326)) (node (lf 3227973) (lf 972878684514615316) (lf 3227973) (lf 3227973)))) (node (node (node (lf 1089541) (lf 3441023) (lf 127555698245674) (lf 1089541)) (node (lf 8633859947400709554314) (lf 8412670146501176623132) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 119311307415701) (lf 981894675969933376) (lf 119311307415701) (lf 119311307415701)) (node (lf 132507192107241) (lf 138004682702958) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 1302667) (lf 954863185621057590) (lf 999913479236993104) (lf 1302667)) (node (lf 1466531) (lf 1035945568885194792) (lf 1466531) (lf 1466531)) (node (lf 122610379350219) (lf 8634040106774604464200) (lf 122610379350219) (lf 122610379350219)) (node (lf 206716307161204) (lf 855780695350837256) (lf 206716307161204) (lf 206716307161204))) (node (node (lf 10256777044238822162438) (lf 15033524320) (lf 10256777044238822162438) (lf 10256777044238822162438)) (node (lf 14161584323) (lf 136350985551916) (lf 14161584323) (lf 14161584323)) (node (lf 17248821471) (lf 9150566961834990714964) (lf 17248821471) (lf 17248821471)) (node (lf 3162391) (lf 8781343810401557757964) (lf 3162391) (lf 3162391))) (node (node (lf 1302683) (lf 963856087935942684) (lf 1302683) (lf 1302683)) (node (lf 981897982089117834) (lf 8486484158687564480566) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 1117024664621449416) (lf 138001461116940) (lf 1117024664621449416) (lf 1117024664621449416)) (node (lf 3391829) (lf 828747003898052630) (lf 3391829) (lf 3391829)))) (node (node (node (lf 1613957) (lf 963856091224653852) (lf 882802288686039088) (lf 1613957)) (node (lf 15906218155) (lf 11543085096) (lf 15906218155) (lf 15906218155)) (node (lf 1108007568621101266) (lf 981901273039798336) (lf 1108007568621101266) (lf 1108007568621101266)) (node (lf 9445818464107210014896) (lf 1130522267282505802) (lf 9445818464107210014896) (lf 9445818464107210014896))) (node (node (lf 5436219409) (lf 119856096297018) (lf 127557308121158) (lf 5436219409)) (node (lf 105015777091751) (lf 1117024657037197352) (lf 105015777091751) (lf 105015777091751)) (node (lf 6241869853) (lf 9150620998433449492552) (lf 6241869853) (lf 6241869853)) (node (lf 761917) (lf 972881982244192264) (lf 761917) (lf 761917))) (node (node (lf 1515671) (lf 1026937272601968724) (lf 1515671) (lf 1515671)) (node (lf 117111478853765) (lf 8486511174787770613804) (lf 117111478853765) (lf 117111478853765)) (node (lf 15772475619) (lf 8634058128869695373398) (lf 15772475619) (lf 15772475619)) (node (lf 3309863) (lf 909828289194442764) (lf 3309863) (lf 3309863))) (node (node (lf 1843345) (lf 8633850931400998748188) (lf 1843345) (lf 1843345)) (node (lf 14027448523) (lf 125351036977210) (lf 14027448523) (lf 14027448523)) (node (lf 9224444023324234301610) (lf 138001461231642) (lf 9224444023324234301610) (lf 9224444023324234301610)) (node (lf 3440993) (lf 936853186164686870) (lf 3440993) (lf 3440993)))) (node (node (node (lf 900799099506311300) (lf 1105960) (lf 122058542874718) (lf 900799099506311300)) (node (lf 16040468655) (lf 475176) (lf 16040468655) (lf 16040468655)) (node (lf 66526963769417) (lf 1035947767908483136) (lf 66526963769417) (lf 66526963769417)) (node (lf 2023635) (lf 7969624018563054534664) (lf 2023635) (lf 2023635))) (node (node (lf 10134659219) (lf 116557292929088) (lf 10134659219) (lf 10134659219)) (node (lf 16711622839) (lf 1008900880973905964) (lf 16711622839) (lf 16711622839)) (node (lf 6510338127) (lf 131955757547606) (lf 6510338127) (lf 6510338127)) (node (lf 141303889133792) (lf 1044949471886704648) (lf 141303889133792) (lf 141303889133792))) (node (node (lf 1269787) (lf 1117010364392734806) (lf 1269787) (lf 1269787)) (node (lf 44535120453701) (lf 12214337590) (lf 44535120453701) (lf 44535120453701)) (node (lf 15638241477) (lf 8634103167064992415834) (lf 15638241477) (lf 15638241477)) (node (lf 3522871) (lf 1071984264059142156) (lf 3522871) (lf 3522871))) (node (node (lf 1417349) (lf 1053928081825677340) (lf 1417349) (lf 1417349)) (node (lf 132506252353737) (lf 15033172026) (lf 132506252353737) (lf 132506252353737)) (node (lf 15906676909) (lf 1130514568285077542) (lf 15906676909) (lf 15906676909)) (node (lf 3342701) (lf 909831588668850202) (lf 3342701) (lf 3342701))))) (node (node (node (node (lf 1335429) (lf 3187075) (lf 972868784883286054) (lf 1335429)) (node (lf 162730942472230) (lf 116558702215196) (lf 162730942472230) (lf 162730942472230)) (node (lf 14698569923) (lf 1026943867054456890) (lf 14698569923) (lf 14698569923)) (node (lf 1080995317913796782) (lf 1130514568956166192) (lf 1080995317913796782) (lf 1080995317913796782))) (node (node (lf 774704907278172292) (lf 11543085067) (lf 1071975470918910040) (lf 774704907278172292)) (node (lf 91882494649641645491159056) (lf 15033172008) (lf 91882494649641645491159056) (lf 91882494649641645491159056)) (node (lf 15101272265) (lf 128656283091016) (lf 15101272265) (lf 15101272265)) (node (lf 7986798679) (lf 7969669054559328321544) (lf 7986798679) (lf 7986798679))) (node (node (lf 1286293) (lf 1053952273296474184) (lf 1286293) (lf 1286293)) (node (lf 175926223011888) (lf 8412616112101741101100) (lf 175926223011888) (lf 175926223011888)) (node (lf 53332690018385) (lf 131957099724906) (lf 53332690018385) (lf 53332690018385)) (node (lf 3244301) (lf 828744804203675660) (lf 3244301) (lf 3244301))) (node (node (lf 10537361557) (lf 1053968765702455398) (lf 10537361557) (lf 10537361557)) (node (lf 1044949476249731208) (lf 131953610063926) (lf 1044949476249731208) (lf 1044949476249731208)) (node (lf 128108608659657) (lf 1130500272620437512) (lf 128108608659657) (lf 128108608659657)) (node (lf 3227975) (lf 8191237155624174780436) (lf 3227975) (lf 3227975)))) (node (node (node (lf 1409392645) (lf 9060024331) (lf 1044953872214982698) (lf 1409392645)) (node (lf 1417261) (lf 8634040082585348653084) (lf 1417261) (lf 1417261)) (node (lf 972894631594852500) (lf 1053952271081603136) (lf 972894631594852500) (lf 972894631594852500)) (node (lf 132507192074417) (lf 138002669486160) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 1433735) (lf 1008906378532012043) (lf 936856480001867844) (lf 1433735)) (node (lf 1515699) (lf 1035947767908483112) (lf 1515699) (lf 1515699)) (node (lf 122610245066955) (lf 8486484168583169130568) (lf 122610245066955) (lf 122610245066955)) (node (lf 141303956185273) (lf 7969786148149640167432) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 12282159251) (lf 15435874315) (lf 12282159251) (lf 12282159251)) (node (lf 1017928978064244931) (lf 8486457131592242069548) (lf 1017928978064244931) (lf 1017928978064244931)) (node (lf 141302345441489) (lf 9150593983432754987092) (lf 141302345441489) (lf 141302345441489)) (node (lf 3326231) (lf 7453232280287582666764) (lf 3326231) (lf 3326231))) (node (node (lf 10671579287) (lf 1080949679992406044) (lf 10671579287) (lf 10671579287)) (node (lf 8634058124478159274122) (lf 8486511180285328752694) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 61030076604459) (lf 1130534357749841932) (lf 61030076604459) (lf 61030076604459)) (node (lf 3178841) (lf 828753600967917590) (lf 3178841) (lf 3178841)))) (node (node (node (lf 319495) (lf 1008892084880637963) (lf 972874282441424944) (lf 319495)) (node (lf 15906218125) (lf 1008900880973791272) (lf 15906218125) (lf 15906218125)) (node (lf 1108007568621101206) (lf 1053958868151468096) (lf 1108007568621101206) (lf 1108007568621101206)) (node (lf 9445818463007429755056) (lf 1130525566220091472) (lf 9445818463007429755056) (lf 9445818463007429755056))) (node (node (lf 14026940557) (lf 131948912001035) (lf 1044953874362466378) (lf 14026940557)) (node (lf 135802102669463) (lf 100067101294636) (lf 135802102669463) (lf 135802102669463)) (node (lf 15101305051) (lf 119860995244116) (lf 15101305051) (lf 15101305051)) (node (lf 2056413) (lf 7674728314962298044424) (lf 2056413) (lf 2056413))) (node (node (lf 14564139159) (lf 1117009264881107028) (lf 14564139159) (lf 14564139159)) (node (lf 954873085387358340) (lf 9150611975841031946284) (lf 954873085387358340) (lf 954873085387358340)) (node (lf 15772442787) (lf 8855446079352376918102) (lf 15772442787) (lf 15772442787)) (node (lf 3522857) (lf 1071957875780075532) (lf 3522857) (lf 3522857))) (node (node (lf 1368227) (lf 819740898383806492) (lf 1368227) (lf 1368227)) (node (lf 16040714443) (lf 136347495432250) (lf 16040714443) (lf 16040714443)) (node (lf 7584194667) (lf 1130517866014703642) (lf 7584194667) (lf 7584194667)) (node (lf 3391845) (lf 127553415725078) (lf 3391845) (lf 3391845)))) (node (node (node (lf 352267) (lf 119852807553035) (lf 936856486981271620) (lf 352267)) (node (lf 12819226791) (lf 128649974464552) (lf 12819226791) (lf 12819226791)) (node (lf 123709622509781) (lf 1035951066443415616) (lf 123709622509781) (lf 123709622509781)) (node (lf 2056371) (lf 828743704423596040) (lf 2056371) (lf 2056371))) (node (node (lf 10403111059) (lf 119852807749643) (lf 10403111059) (lf 10403111059)) (node (lf 1414163272302936090) (lf 1080958476085575724) (lf 1414163272302936090) (lf 1414163272302936090)) (node (lf 105784551419033653416149022) (lf 126458467762266) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (node (lf 3260675) (lf 1044957168468213768) (lf 3260675) (lf 3260675))) (node (node (lf 85232590831888008332066826) (lf 1035947770123173978) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 44535120453641) (lf 1035927976698970166) (lf 44535120453641) (lf 44535120453641)) (node (lf 61029808365607) (lf 8855491117547673960538) (lf 61029808365607) (lf 61029808365607)) (node (lf 3473723) (lf 7674521155976508391444) (lf 3473723) (lf 3473723))) (node (node (lf 125355869618308) (lf 10469507100) (lf 125355869618308) (lf 125355869618308)) (node (lf 1008921229322158224) (lf 16107044922) (lf 1008921229322158224) (lf 1008921229322158224)) (node (lf 7584211047) (lf 1130534359494672422) (lf 7584211047) (lf 7584211047)) (node (lf 3342703) (lf 828759099599880230) (lf 3342703) (lf 3342703)))))) (node (node (node (node (node (lf 286725) (lf 3359091) (lf 101166210400294) (lf 286725)) (node (lf 88859811084653856798556166) (lf 1026906483658850332) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 1728595) (lf 1026937269984591930) (lf 1728595) (lf 1728595)) (node (lf 7449927759) (lf 1130514568553513002) (lf 7449927759) (lf 7449927759))) (node (node (lf 1663115) (lf 128652189450280) (lf 118759604551750) (lf 1663115)) (node (lf 35737416622121) (lf 123151745286184) (lf 35737416622121) (lf 35737416622121)) (node (lf 15101272279) (lf 1080990361923141696) (lf 15101272279) (lf 15101272279)) (node (lf 991349) (lf 8191020976244990836744) (lf 991349) (lf 991349))) (node (node (lf 7748434236364146507923) (lf 131948912050187) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 4094124061) (lf 963864884029161516) (lf 4094124061) (lf 4094124061)) (node (lf 122610245099727) (lf 126458870415456) (lf 122610245099727) (lf 122610245099727)) (node (lf 3482023) (lf 6493920523659648335884) (lf 3482023) (lf 3482023))) (node (node (lf 8043492070650799079562) (lf 1117012562409111563) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 48933703852041) (lf 7896107283534492270646) (lf 48933703852041) (lf 48933703852041)) (node (lf 128108608643239) (lf 9150621011627589025888) (lf 128108608643239) (lf 128108608643239)) (node (lf 3408193) (lf 1044926382947483668) (lf 3408193) (lf 3408193)))) (node (node (node (lf 1204363) (lf 3441021) (lf 1044953871946547238) (lf 1204363)) (node (lf 90068884478223274941366282) (lf 126454307012636) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 48933972254741) (lf 1080990361923141690) (lf 48933972254741) (lf 48933972254741)) (node (lf 1974385) (lf 1130534360165761072) (lf 1974385) (lf 1974385))) (node (node (lf 647199) (lf 1116987273641295883) (lf 936856487383924804) (lf 647199)) (node (lf 1080961229026328720) (lf 981901273039798312) (lf 1080961229026328720) (lf 1080961229026328720)) (node (lf 52232909905947) (lf 8265096218100487585864) (lf 52232909905947) (lf 52232909905947)) (node (lf 16712130743) (lf 7969687068957837836296) (lf 16712130743) (lf 16712130743))) (node (node (lf 10537312389) (lf 14228217940) (lf 10537312389) (lf 10537312389)) (node (lf 1597507) (lf 117659287601196) (lf 1597507) (lf 1597507)) (node (lf 1585320401323098192) (lf 8412679184486756958292) (lf 1585320401323098192) (lf 1585320401323098192)) (node (lf 3244303) (lf 6272586616372495335436) (lf 3244303) (lf 3244303))) (node (node (lf 14832345229) (lf 1117024658043895920) (lf 14832345229) (lf 14832345229)) (node (lf 12175328513094792527882) (lf 8855392018564662329398) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 132506789388489) (lf 1130522262853320712) (lf 132506789388489) (lf 132506789388489)) (node (lf 3195211) (lf 127553281507348) (lf 3195211) (lf 3195211)))) (node (node (node (lf 1122437) (lf 85770967138332) (lf 972878686393663536) (lf 1122437)) (node (lf 11068316686594672508940) (lf 8486529180390187106332) (lf 11068316686594672508940) (lf 11068316686594672508940)) (node (lf 52232775720983) (lf 15033172032) (lf 52232775720983) (lf 52232775720983)) (node (lf 132507057856689) (lf 16846225598) (lf 132507057856689) (lf 132507057856689))) (node (node (lf 7600842271574581133446) (lf 4295442443) (lf 1044949475913236548) (lf 7600842271574581133446)) (node (lf 30239992635415) (lf 1117015860944044072) (lf 30239992635415) (lf 30239992635415)) (node (lf 9224371956933029675162) (lf 9150593976835685220424) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 1153058409375531192) (lf 972878683709308936) (lf 1153058409375531192) (lf 1153058409375531192))) (node (node (lf 118209782145171) (lf 16644104312) (lf 118209782145171) (lf 118209782145171)) (node (lf 11953868501719538221060) (lf 8265105209906579554348) (lf 11953868501719538221060) (lf 11953868501719538221060)) (node (lf 6913040483) (lf 8634112170965712289876) (lf 6913040483) (lf 6913040483)) (node (lf 3375389) (lf 765688907164893196) (lf 3375389) (lf 3375389))) (node (node (lf 14966841503) (lf 7379472334386467536924) (lf 14966841503) (lf 14966841503)) (node (lf 7449747535) (lf 9150639002936354357302) (lf 7449747535) (lf 7449747535)) (node (lf 130307900137643) (lf 138001461198870) (lf 130307900137643) (lf 130307900137643)) (node (lf 3490139) (lf 104465953898518) (lf 3490139) (lf 3490139)))) (node (node (node (lf 1122313) (lf 1080949681536499740) (lf 8191327243009885143088) (lf 1122313)) (node (lf 7449485359) (lf 12214255656) (lf 7449485359) (lf 7449485359)) (node (lf 66526426882133) (lf 1026938369496236096) (lf 66526426882133) (lf 66526426882133)) (node (lf 974899) (lf 1130534363252768862) (lf 974899) (lf 974899))) (node (node (lf 1712273) (lf 109960223064128) (lf 1712273) (lf 1712273)) (node (lf 9076653869361651925158) (lf 8855256905078282829868) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 14832803997) (lf 131955623329876) (lf 14832803997) (lf 14832803997)) (node (lf 210014640652382) (lf 936823494653034504) (lf 210014640652382) (lf 210014640652382))) (node (node (lf 14563844233) (lf 1008923973335646294) (lf 14563844233) (lf 14563844233)) (node (lf 56630687899719) (lf 9150666019036560490540) (lf 56630687899719) (lf 56630687899719)) (node (lf 1603345245797105732) (lf 8855491115348650704982) (lf 1603345245797105732) (lf 1603345245797105732)) (node (lf 3391789) (lf 999903580276899852) (lf 3391789) (lf 3391789))) (node (node (lf 12013854883) (lf 900805692213379100) (lf 12013854883) (lf 12013854883)) (node (lf 62128917192777) (lf 1026930672914726970) (lf 62128917192777) (lf 62128917192777)) (node (lf 7315693613) (lf 1130496976098770982) (lf 7315693613) (lf 7315693613)) (node (lf 3359079) (lf 855777398023864346) (lf 3359079) (lf 3359079))))) (node (node (node (node (lf 548875) (lf 3375481) (lf 999900283486847014) (lf 548875)) (node (lf 127005875364007) (lf 1116978477548437532) (lf 127005875364007) (lf 127005875364007)) (node (lf 14430150867) (lf 1053959967663112250) (lf 14430150867) (lf 14430150867)) (node (lf 132507192090831) (lf 1130534359763107882) (lf 132507192090831) (lf 132507192090831))) (node (node (lf 9887652990688889487364) (lf 136348770959400) (lf 999910180299456586) (lf 9887652990688889487364)) (node (lf 62125695672361) (lf 136347495432232) (lf 62125695672361) (lf 62125695672361)) (node (lf 123709622493385) (lf 1117024657037197376) (lf 123709622493385) (lf 123709622493385)) (node (lf 991351) (lf 6124994647185017716744) (lf 991351) (lf 991351))) (node (node (lf 1243039678052057092) (lf 954873081225707592) (lf 1243039678052057092) (lf 1243039678052057092)) (node (lf 105015575691422) (lf 1035922479140831276) (lf 105015575691422) (lf 105015575691422)) (node (lf 1008928926708973726) (lf 126459138850916) (lf 1008928926708973726) (lf 1008928926708973726)) (node (lf 3211529) (lf 666609715362562060) (lf 3211529) (lf 3211529))) (node (node (lf 1286173) (lf 1053965465221333003) (lf 1286173) (lf 1286173)) (node (lf 128107668906181) (lf 9150485880549023481910) (lf 128107668906181) (lf 128107668906181)) (node (lf 9076870068535266394278) (lf 9150666049822886068324) (lf 9076870068535266394278) (lf 9076870068535266394278)) (node (lf 3522881) (lf 104465953882132) (lf 3522881) (lf 3522881)))) (node (node (node (lf 1597587) (lf 3359103) (lf 882806693443436586) (lf 1597587)) (node (lf 129204227498147) (lf 7896161312436369653788) (lf 129204227498147) (lf 129204227498147)) (node (lf 119311307530437) (lf 13422362688) (lf 119311307530437) (lf 119311307530437)) (node (lf 1657386792662171728) (lf 138002669437008) (lf 1657386792662171728) (lf 1657386792662171728))) (node (node (lf 1302673) (lf 900819990092513334) (lf 118760007204934) (lf 1302673)) (node (lf 3959873587) (lf 1117009263874179112) (lf 3959873587) (lf 3959873587)) (node (lf 12765570287955624935450) (lf 9150539933640156676168) (lf 12765570287955624935450) (lf 12765570287955624935450)) (node (lf 1117028512710705334) (lf 7969741112153366380552) (lf 1117028512710705334) (lf 1117028512710705334))) (node (node (lf 1237015) (lf 14630871130) (lf 1237015) (lf 1237015)) (node (lf 5570650179) (lf 126455380754476) (lf 5570650179) (lf 5570650179)) (node (lf 15101321433) (lf 8412697198885266473044) (lf 15101321433) (lf 15101321433)) (node (lf 3178773) (lf 7453178237092054122508) (lf 3178773) (lf 3178773))) (node (node (lf 2080595991) (lf 85766202261532) (lf 2080595991) (lf 2080595991)) (node (lf 129207314800843) (lf 8634040096878999814198) (lf 129207314800843) (lf 129207314800843)) (node (lf 1080992019110461640) (lf 1130494775330652172) (lf 1080992019110461640) (lf 1080992019110461640)) (node (lf 3244369) (lf 8191327227616722354196) (lf 3244369) (lf 3244369)))) (node (node (node (lf 13221601413) (lf 10470088732) (lf 972881984928546864) (lf 13221601413)) (node (lf 11879686315) (lf 819749693805658152) (lf 11879686315) (lf 11879686315)) (node (lf 103367511405016791359471638) (lf 16107044928) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (node (lf 132506789224625) (lf 138003608223814) (lf 132506789224625) (lf 132506789224625))) (node (node (lf 5435957261) (lf 116557292929082) (lf 127556905418822) (lf 5435957261)) (node (lf 1396180759362289686) (lf 1117019159478976552) (lf 1396180759362289686) (lf 1396180759362289686)) (node (lf 1810525) (lf 9150611991234194735176) (lf 1810525) (lf 1810525)) (node (lf 958525) (lf 882809989696618504) (lf 958525) (lf 958525))) (node (node (lf 12416376981) (lf 981901276059746388) (lf 12416376981) (lf 12416376981)) (node (lf 125907571876035) (lf 8486484153190006341676) (lf 125907571876035) (lf 125907571876035)) (node (lf 15772459235) (lf 9150639019429028773972) (lf 15772459235) (lf 15772459235)) (node (lf 3211559) (lf 828759097855049740) (lf 3211559) (lf 3211559))) (node (node (lf 1286289) (lf 8043555121041219354652) (lf 1286289) (lf 1286289)) (node (lf 6375989319) (lf 117653516058682) (lf 6375989319) (lf 6375989319)) (node (lf 129207851638955) (lf 1130496975293464602) (lf 129207851638955) (lf 129207851638955)) (node (lf 3318163) (lf 972878684648833046) (lf 3318163) (lf 3318163)))) (node (node (node (lf 79791760605864921497911300) (lf 3892641803) (lf 111063426596938) (lf 79791760605864921497911300)) (node (lf 11879702699) (lf 1116992771199516712) (lf 11879702699) (lf 11879702699)) (node (lf 53332287332425) (lf 1117010363385823296) (lf 53332287332425) (lf 53332287332425)) (node (lf 13651122103079349665842) (lf 855760904141242376) (lf 13651122103079349665842) (lf 13651122103079349665842))) (node (node (lf 1812111379) (lf 1105984) (lf 1812111379) (lf 1812111379)) (node (lf 9076653868811560468630) (lf 11543199788) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 6510338139) (lf 125358687682646) (lf 6510338139) (lf 6510338139)) (node (lf 17249018097) (lf 7969903241739952013320) (lf 17249018097) (lf 17249018097))) (node (node (lf 1777849) (lf 1053959967663112203) (lf 1777849) (lf 1777849)) (node (lf 98531217821735768226848774) (lf 1026920777309962294) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 15369789637) (lf 8855446081551400173658) (lf 15369789637) (lf 15369789637)) (node (lf 3359031) (lf 8781587004781436207116) (lf 3359031) (lf 3359031))) (node (node (lf 1417379) (lf 981870486714007580) (lf 1417379) (lf 1417379)) (node (lf 101553901350691461298454544) (lf 14227767354) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (node (lf 15906726061) (lf 138001461329958) (lf 15906726061) (lf 15906726061)) (node (lf 3457387) (lf 909828290133966874) (lf 3457387) (lf 3457387))))) (node (node (node (node (lf 1106053) (lf 3473785) (lf 127556100866086) (lf 1106053)) (node (lf 1035927981531652230) (lf 8265042150715703230492) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 14698602707) (lf 1053962166686400570) (lf 14698602707) (lf 14698602707)) (node (lf 131407411994831) (lf 138001461411888) (lf 131407411994831) (lf 131407411994831))) (node (node (lf 702640716170477700) (lf 94562295316491) (lf 127557308973136) (lf 702640716170477700)) (node (lf 62126769446929) (lf 14227767336) (lf 62126769446929) (lf 62126769446929)) (node (lf 14564368585) (lf 123158724870216) (lf 14564368585) (lf 14564368585)) (node (lf 974951) (lf 675614715594063880) (lf 974951) (lf 974951))) (node (node (lf 117108525670547) (lf 1026930675263766600) (lf 117108525670547) (lf 117108525670547)) (node (lf 105015575691422) (lf 109962706092076) (lf 105015575691422) (lf 105015575691422)) (node (lf 1843297) (lf 128658296356966) (lf 1843297) (lf 1843297)) (node (lf 3326217) (lf 8191020978444014092300) (lf 3326217) (lf 3326217))) (node (node (lf 10478164998020038606868) (lf 1080989262411497483) (lf 10478164998020038606868) (lf 10478164998020038606868)) (node (lf 128107668906121) (lf 123157516910646) (lf 128107668906121) (lf 128107668906121)) (node (lf 1108016365720846502) (lf 1130485978969063432) (lf 1108016365720846502) (lf 1108016365720846502)) (node (lf 3342661) (lf 127555698065428) (lf 3342661) (lf 3342661)))) (node (node (node (lf 872488965) (lf 3473791) (lf 1071957877793341482) (lf 872488965)) (node (lf 1053937981860438154) (lf 8855392004271011168284) (lf 1053937981860438154) (lf 1053937981860438154)) (node (lf 121510330671253) (lf 1008916274136809536) (lf 121510330671253) (lf 121510330671253)) (node (lf 132507192107185) (lf 138001864179780) (lf 132507192107185) (lf 132507192107185))) (node (node (lf 1433739) (lf 963870384875814966) (lf 999917877283504216) (lf 1433739)) (node (lf 1466515) (lf 1117010363385823272) (lf 1466515) (lf 1466515)) (node (lf 122610379350171) (lf 9150548940839411433544) (lf 122610379350171) (lf 122610379350171)) (node (lf 1693419988264583256) (lf 7231916385199915925512) (lf 1693419988264583256) (lf 1693419988264583256))) (node (node (lf 10256777044239291965446) (lf 15301927012) (lf 10256777044239291965446) (lf 10256777044239291965446)) (node (lf 15235326147) (lf 7896161321232462676012) (lf 15235326147) (lf 15235326147)) (node (lf 123709890961617) (lf 8412724220483030745172) (lf 123709890961617) (lf 123709890961617)) (node (lf 3211543) (lf 6272640659568023879692) (lf 3211543) (lf 3211543))) (node (node (lf 1302679) (lf 981870486713860124) (lf 1302679) (lf 1302679)) (node (lf 1053955576127045770) (lf 8634058111277509328950) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 1925227) (lf 1130514566540247052) (lf 1925227) (lf 1925227)) (node (lf 3424597) (lf 7674539171474529533974) (lf 3424597) (lf 3424597)))) (node (node (node (lf 1105927) (lf 963856087935844363) (lf 7674728336952530599984) (lf 1105927)) (node (lf 130303739125901) (lf 954857684640038952) (lf 130303739125901) (lf 130303739125901)) (node (lf 999917878962176150) (lf 1008922871206674496) (lf 999917878962176150) (lf 999917878962176150)) (node (lf 8892402629997261095088) (lf 1130525565817438282) (lf 8892402629997261095088) (lf 8892402629997261095088))) (node (node (lf 9731940489) (lf 123154362794042) (lf 999917870841004102) (lf 9731940489)) (node (lf 105015777091735) (lf 819749694074175532) (lf 105015777091735) (lf 105015777091735)) (node (lf 6510321749) (lf 8855491107652069310536) (lf 6510321749) (lf 6510321749)) (node (lf 1711431637323710524) (lf 999903580008464392) (lf 1711431637323710524) (lf 1711431637323710524))) (node (node (lf 1777815) (lf 1035944471588290644) (lf 1777815) (lf 1777815)) (node (lf 125907571875973) (lf 8855446056262632734764) (lf 125907571875973) (lf 125907571875973)) (node (lf 15504007363) (lf 9150566962934502342742) (lf 15504007363) (lf 15504007363)) (node (lf 3326247) (lf 936849886958714892) (lf 3326247) (lf 3326247))) (node (node (lf 123155906789520) (lf 8855211860285916020764) (lf 123155906789520) (lf 123155906789520)) (node (lf 14966989007) (lf 126450682822714) (lf 14966989007) (lf 14966989007)) (node (lf 9224435015574619766954) (lf 1130511268944838682) (lf 9224435015574619766954) (lf 9224435015574619766954)) (node (lf 3490145) (lf 972881983183716374) (lf 3490145) (lf 3490145)))) (node (node (node (lf 1138699) (lf 116557292929064) (lf 15570813112) (lf 1138699)) (node (lf 11745452199) (lf 119852807700520) (lf 11745452199) (lf 11745452199)) (node (lf 12691792317210438565960) (lf 1053962166686400576) (lf 12691792317210438565960) (lf 12691792317210438565960)) (node (lf 2023603) (lf 5534689829625983565832) (lf 2023603) (lf 2023603))) (node (node (lf 10403094675) (lf 116553870213131) (lf 10403094675) (lf 10403094675)) (node (lf 2039993) (lf 1026915279751823404) (lf 2039993) (lf 2039993)) (node (lf 6510338079) (lf 136353804124246) (lf 6510338079) (lf 6510338079)) (node (lf 3187075) (lf 8191327221019652587528) (lf 3187075) (lf 3187075))) (node (node (lf 50031738724379) (lf 1117010363385823243) (lf 50031738724379) (lf 50031738724379)) (node (lf 48933166964805) (lf 963870381587300406) (lf 48933166964805) (lf 48933166964805)) (node (lf 15906676933) (lf 8634112174264247173210) (lf 15906676933) (lf 15906676933)) (node (lf 3359035) (lf 828744804740546580) (lf 3359035) (lf 3359035))) (node (node (lf 1876141) (lf 1080949679992553500) (lf 1876141) (lf 1876141)) (node (lf 132505178546321) (lf 15301640250) (lf 132505178546321) (lf 132505178546321)) (node (lf 1957999) (lf 1130517866820010022) (lf 1957999) (lf 1957999)) (node (lf 3162479) (lf 8191291202118238208026) (lf 3162479) (lf 3162479))))) (node (node (node (node (lf 1597573) (lf 3219847) (lf 999890383050162214) (lf 1597573)) (node (lf 162730472685576) (lf 117658213859356) (lf 162730472685576) (lf 162730472685576)) (node (lf 14698569875) (lf 1053965465221333050) (lf 14698569875) (lf 14698569875)) (node (lf 8855513644349823500462) (lf 1130517867491098672) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 139275) (lf 11543863340) (lf 127558248497246) (lf 139275)) (node (lf 132503030849709) (lf 15301640232) (lf 132503030849709) (lf 132503030849709)) (node (lf 16711950553) (lf 131954818023496) (lf 16711950553) (lf 16711950553)) (node (lf 7986798647) (lf 8191029983444245594120) (lf 7986798647) (lf 7986798647))) (node (node (lf 14295474325) (lf 1080973870792310856) (lf 14295474325) (lf 14295474325)) (node (lf 21475369020) (lf 8633977040986658373676) (lf 21475369020) (lf 21475369020)) (node (lf 12986944728738600517712) (lf 136355146301546) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 3260685) (lf 855766401967898636) (lf 3260685) (lf 3260685))) (node (node (lf 10537361549) (lf 1080990363466727526) (lf 10537361549) (lf 10537361549)) (node (lf 1044953874296242312) (lf 136351656640566) (lf 1044953874296242312) (lf 1044953874296242312)) (node (lf 136905372803303) (lf 138001058430984) (lf 136905372803303) (lf 136905372803303)) (node (lf 3260743) (lf 1044942875622146068) (lf 3260743) (lf 3260743)))) (node (node (node (lf 4630618117) (lf 85770966990876) (lf 104465954111536) (lf 4630618117)) (node (lf 26941055131661) (lf 8265123215508996046876) (lf 26941055131661) (lf 26941055131661)) (node (lf 990909030104334484) (lf 1117002666804314176) (lf 990909030104334484) (lf 990909030104334484)) (node (lf 141303419363537) (lf 118760007442520) (lf 141303419363537) (lf 141303419363537))) (node (node (lf 1695879) (lf 1035927978913873974) (lf 972885277557702724) (lf 1695879)) (node (lf 1466517) (lf 1053962166686400552) (lf 1466517) (lf 1466517)) (node (lf 122610245066907) (lf 8634058121173113978952) (lf 122610245066907) (lf 122610245066907)) (node (lf 1153058410315186392) (lf 104465953783816) (lf 1153058410315186392) (lf 1153058410315186392))) (node (node (lf 14429642899) (lf 15704342539) (lf 14429642899) (lf 14429642899)) (node (lf 1613893) (lf 8634031084182186917932) (lf 1613893) (lf 1613893)) (node (lf 15101272273) (lf 8486529211176512684116) (lf 15101272273) (lf 15101272273)) (node (lf 3162395) (lf 1044926382410612748) (lf 3162395) (lf 3162395))) (node (node (lf 12819095707) (lf 1116978477548240924) (lf 12819095707) (lf 12819095707)) (node (lf 1695823) (lf 9150593966940080570422) (lf 1695823) (lf 1695823)) (node (lf 13355938164705535279146) (lf 1130496974890811412) (lf 13355938164705535279146) (lf 13355938164705535279146)) (node (lf 3277145) (lf 7674611229068567592982) (lf 3277145) (lf 3277145)))) (node (node (node (lf 581639) (lf 1026906483658555403) (lf 999895880608301104) (lf 581639)) (node (lf 1062946280693907596) (lf 1035922479140667432) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 1108007568553951382) (lf 1080980466318344256) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 958547) (lf 138004280246352) (lf 958547) (lf 958547))) (node (node (lf 1187977) (lf 136348502523962) (lf 8191327260602071187536) (lf 1187977)) (node (lf 105015642841255) (lf 7822239236948668891180) (lf 105015642841255) (lf 105015642841255)) (node (lf 14832853205) (lf 123159530176596) (lf 14832853205) (lf 14832853205)) (node (lf 2105581) (lf 7969876220142187741192) (lf 2105581) (lf 2105581))) (node (node (lf 1220745) (lf 1117009263874179083) (lf 1220745) (lf 1220745)) (node (lf 1026930679425286276) (lf 8855473077860397006892) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 8634112179769926238370) (lf 9150593984532266614870) (lf 8634112179769926238370) (lf 8634112179769926238370)) (node (lf 3162411) (lf 104463000453132) (lf 3162411) (lf 3162411))) (node (node (lf 1400995) (lf 100066027552796) (lf 1400995) (lf 1400995)) (node (lf 16040845519) (lf 13422362682) (lf 16040845519) (lf 16040845519)) (node (lf 7315742821) (lf 999883787524096026) (lf 7315742821) (lf 7315742821)) (node (lf 3424613) (lf 7969930271034297679894) (lf 3424613) (lf 3424613)))) (node (node (node (lf 614411) (lf 123154362794024) (lf 972885284000301124) (lf 614411)) (node (lf 16040452263) (lf 109955995140136) (lf 16040452263) (lf 16040452263)) (node (lf 119311441764553) (lf 1053965465221333056) (lf 119311441764553) (lf 119311441764553)) (node (lf 1859795) (lf 7231790284410349322248) (lf 1859795) (lf 1859795))) (node (node (lf 12013723795) (lf 123151745286155) (lf 12013723795) (lf 12013723795)) (node (lf 11584825526706189451290) (lf 1116987273641410604) (lf 11584825526706189451290) (lf 11584825526706189451290)) (node (lf 123710025195735) (lf 128657491050586) (lf 123710025195735) (lf 123710025195735)) (node (lf 3285391) (lf 5534689831825006821388) (lf 3285391) (lf 3285391))) (node (node (lf 120407194837147) (lf 1035947770391609434) (lf 120407194837147) (lf 120407194837147)) (node (lf 48933166964745) (lf 1053942375476887606) (lf 48933166964745) (lf 48933166964745)) (node (lf 65428391780423) (lf 9150639022727563657306) (lf 65428391780423) (lf 65428391780423)) (node (lf 3506491) (lf 8781325800401094754324) (lf 3506491) (lf 3506491))) (node (node (lf 1368103) (lf 954848888547180572) (lf 1368103) (lf 1368103)) (node (lf 1080978823360086160) (lf 16643981370) (lf 1080978823360086160) (lf 1080978823360086160)) (node (lf 7584211023) (lf 1130500274902138922) (lf 7584211023) (lf 7584211023)) (node (lf 3375473) (lf 792724798580326438) (lf 3375473) (lf 3375473)))))))
set_option maxRecDepth 524288 in
private def p32433 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1d448dc82c50621370e04282790d9208ec0ec91e89b5f076c2c082088e2320343884d9980ba086c91a4b63a37e47f49078d991c6a1b6c36c86cb0d92370c91d81ad035e06cc6e68dfb2396020c88291e52232031413c802f23be36bc32c8df71bce0ef411f862b1bea16f45b1520f8d9201dc03d807d1b9a379c0df920ea47747f46e1923b00b638d4920826701521c9c37d873906220b14098524187a237ca91fc05b015247e409c4d9981a205ac6cc523b81d603c491d523d90621dda91dd1c91b9948e636586c9246f021c1dc4c8b8d9232142fe8c8aa46b00e403552339bea16047255231903e1c6a8dad1b5053148be16291b8a45b37342c08dd88ebf1c8c3af80a902f208aa915c6eb22231b5c888882ea45344043ed48078aca19bc40387daa44f013404a474f80fa01740ed9215044e1d3c912c81f0ec1488e02e9214a4431c8c40e8718a4271b242fd8c24a3eb0f549094703879a0f4472546f78e9a1d5437b87030e1a1e848fa521f8df6487639380a89b4b369413386cb23e6373c7028e091b360f443158d79184e05e490dc0a90e461c9c37b86fb0e1a1e748fad1f500dd4866406879ca42f094c11b4d9180fa099c36586c9242e0f1c3158d911af2309c11282990ed61bdc391874d015248540bc8dcca42f1b2c6fb8e4d242a0f443aa87030f420dac1b7832d0886394c1ed85149c6346fc718521583b6081a909c0810d961b241dc5211865a112c1b8520fa20a09e4906c02d0475482e13c823aa41316f419684a9075546de04191b6a40f1b245af860116c5481607580f12392373a901c04722650a6e14d80a8a403021c8ffc3d5018d47f60dc91f68dff1bfc05451fb901a1ce2645c6c91916180464351f98e72203439346ff8dfe1ca28fbc27d06290a6e395829b0edb1c0c3b64dc9835e06c46e451f580120daa8f9c07b00fa373a6d2c0d501a2369239ac81d0e6947c605491b3a3661c328f7c44b027147b6112860114f529863648a610c02297a8f5c57b06e11cee16a83108dff1bfc39d8130a3d3099402e80a90e4e1bec1888751058a08128f3c1af026147960cf91d0a3c7057c16151e1903a1d323a0c81f0e81477e36d86c904be4776042827923b7077c11d51d9903a1e628ebc81f0e4947560dc91d384e60c528e8c6cb239f020c0c451cd815e0a828e5c1b9062947260df91048ea71cec3fc8752a38f1cd440e870ca38b207c3984e3586220bc471a48079062201a8abc6c922ad470e3818754a3831d5405487030e5546de36591b6a37f0b5c18851bd8e3a1bec399810aa377020c8db51b983b608128dbc0fd031946d6054876b2367207439151b1879e39428d7c0bb017a0c628d6c48708b146ae05780b1063146a6032827d234f077410851a585e61b028d1c06504fa07741094803906e18c4383c7071005440e34786e9220643a288dc04922354416365877581060632189c68f22090c4618980c106211c2e385877483d3120436141e783ce07a434251a18b461afa384c7091031467e3c2831ea33b0514175419782ee065a8cdc68f0dd545c68b887768e0b204c38287890639466632c82850639465e07381d6a32b0acc1615193838e460418a51918d4e0bcc361518f8f1a0c7a8b7c6ef22dd46360a2845aa3170784019518983be01340fe51878d361baa8bcc40f22f1461618f82cf23071e143b7c8310edd46060628512a2ff071c18b517d85ee0b0a8bdc40f090645e6273811f087545de38287889017202c33747b7902a1eda8bac05103f945ce3e387d90efd1f0641887c0a2e320c4407516f8b3e1afa8b6c0e5054145ae2d586be8f7720c43dd51698c6a1b928b3c02d005e157a8b2c279046518be373862f105e20c43ff5163a1d2458628f8405902620543ea43fb87f602cc202515f8af21b8c21c515d8d360b328adc68b08ca10242145159803600bc1ae5157810a077c13c8234a2ab1bc436351538de21bcc2da51518e9a20743b5514f815e02cc288514d86f63bb2000c009000a00041e1837b08920da4099914b8f3e45263fc873aa28f06ec2885145817202fc01951438d1215a4413c6d70fbe205441341e183c2078c34251418d4a142a89fc6530cba09d489ec3df018d44ee1eb91398376143289bc6a30d8944d605680bb03ad44ce030839500e944c624d86c6a25f0f5c201512d8182075a070c06101c201d2895c061072201d2894c0e50551449e1f591258f3220743d55123822207bc019512184ea188a88bc67108b2445a22ec45d0cea115a88fc5410a761b9288ec5310a521b9288bc6c9181d143e0438333222d142e28780c30a15446e03080e3071a01d288cc1bb0a660f5c288511787aa0ed288ac6d7063a208c4128786a22707ec0f98032a22320c4410510f84f608da886c1e50465442e34386b50aca442640887dd904a1f72883c4d10959441635a86e92207203c880c831105d43fe37882f521fb127c3614d3ba1fa34ec2338d5ca1fb11ac2388d2a97b71a1c34a86b693ef2f6c181830b13ed2f6e506830717b543ee185830d162543e6506830913ad43de2098415006543d615790f386060be2878c1e504ee0862877c40d09552e265c4846b08da30da5c4cc3308ea31925c3cb89170e11d45d64b8988d611b45c44c6f98de32042348c3ea1db0a442f28248a1d7080c10e50e98d0e1aca873c3e71a19) (ReplayFast.packedGroup 6 0x16409781c3053a380c724826b01521c9440f87a7237e482471d51bf836a00d493291f31ba606b402c82c91c92380c13580a90186030405d80b50d961b241de91bf066638da90dcdd3059200d40da80c3018202ec05a86cb0d92481c1de91bf0666375a903c03524ca06d48f5c189240e37928e0c5bd075546fe393880d0f3a0c9c018805906f249f41b54e4b858a08426e9c2c907a2372e71a8e4885930b2406180c1016a1b2c36486210c86372c1e483c30772394a6e5c035036a372c6ea873b1ba5372e16480c30d92030431086430c4a15ec01a927b035a391c72f81c3038e0df46e58e4b1cc946ce0dd81b91c85392e0788e4aa2a31c443d74e4b80b2112c099914b06dd364e91c8e4a9917016490d42c985921c0601a927b0372391a164c1b5006a49948f981ad00b247f43a281bb1baa39247018e43036e322c6e380a901e21c94380881f0b7a12a41644c8b87a60f440dd8e4e8e0306b438080a90e4e20343ce91eb058a38e4225923e8e071c0c72883c91cb50a7614e8e4294cf499470148098e4602a23b5d1f51c751d169418e028e5747cc6e781db05dd1c061e78e38875339241368dee8663160493f4035836e00d2177d1c1040d00d601a80c12396371a164c7a707510a760e28dc6806b4a240da80c103764a349488dd500f600d410d82c8806b4a449449249018206ec946803500b20a7472483311c2e0344177433181861b2406086210c4a19e4338832f8c7a164a14ec1b51baa01ec92481ad0182016436586c904da0f4c14e8e17065e081c3aa87cf0e561e840548701019638ec6da84a924d631dc2de8e02853b09b402c80d101521c8c393881d101a1dac3a8829d040e189c2fc857b19150bbe13280c301821b2431286210af6189c1039151053900d60da80c1037600d48e58dd4806b01ec94480c1251a00d410d91cb059306b405780c100b2492470b8e4705420aa493091b30c7a49e411e8e031b6a392413480cb07a646fa01ac0c1025e4a3494480c3016a1b2c33e86710d924a44177803504d2380c11d8031077a4a3c71d403594ce0b24163924901e2016419882070eaa1f3c3d087011c760f2c25480348e03030c05a86cb0d920ef471c832708960f3c1b8433181860304364857b0c4a3924197c5811c710c6e095843e806b364c03d81ad00b21cac3808745015205f4068818f061600d418d80150f0e0cbc198866f904a202433752918182472a947c4a915354a368e58e42a517193c15452898182472c6f751f1a3e201c201ac0af016a00d401b80971b69492606080b50d9207640ed9248a50f110c28b850aa50b15ec312528384c6385a940c2f105d147ae06180c1017602d436586c91c760ef471c8031064e112c8f58218a4ff0de41b5527d8af6084a93dc0c301821b242c48624a3630f4c8d85279a4c2380c06180af018202d436586c9055218f472485bd24ef0ee471d5275847a0a823a1d1fb0e8549ce3648dff24e302148ed526f84ea1892930c1df24c11e564068794a4db18f489447a38f061e8a935c0810d92094411b5221a44202a2934c2750ca5499e398810aa4cb0214635526381b60a82930c6c9010a093c11c525f8e221c7292ec4d1081a13b4256477780ca1dda92dc1bf23a549665e39255843a1d6c40b4bc78d0e2f1a8d6c6130cf219c42c6517786121ade1468324831346b404186b70d9619f40da8189033a0bc41614759a2ee1d62929c303063931ae3648c6aa49720cc3bcc8250ef1489e3d887830e4146ce06d8259054146b635b82f11ba5469e04080db04b2489a88bd1d51ba135a6928878898d7079413b823a983f09c41084c178d6a303e36b8811104a208a3adc8050eb52ebe05491b300d92dfe32186208e131c243dc477784e2469a202c4050a411ade3bb86cb0d921adc60b867b237246dc6c9812f05ee30b45e3880f106220bc8cd84eb09f213bc6079117090e307a35bc6c90d6e2ebc5bf4bc78d1e1ad25d7c6b7062238ac8db812f1b261a6c36482f7191a2ebc275919b24aa20ba5d7c6cb0d9231dc338867b1c8613e42778c6b235a31fa5b1cb631bd1204e41987c3904a1f0a3bbc67d249638aa35bc303062246dc6c9812f1c561adc15782fb0eee1e044188791101e20ec40982f7175d2ede14a831c975f461c36486cb1afe19c433d84eb09f213bc6b491ad1b11204e34a86b48d6f1b243658bb7062246dc0978d93060619c433d9253178e1a3c18f87890f1e20543c8881310761adc8cd846109d613e422c8baea4af47ec3b152559062203c35a525386220bdc715519fa4761ddc418919ea4a32054409524f8e5602a28dbcdd5236e371a3dac8250f69493608e82c2a4970b0c8e48dd2a49308ec70152478d3213c4375524381061b249215245837e0c62921c239046e00b40609104a36f06f48db524181061b2c01b80391b6a370407b81a3031548ee15782faa46b1b2414083d90c761882717c831105e466a398c731103e1c3a530c6790ce247bc71a91fd1c5e165c53052079b9e16f46ed4e2fa3de47f471a91b91bda086c6cf8e3301be0a1433c86710db21b6c90186591c5e18ac2cb9206a41f0a0418a520582f213ec6f051ef8502472a8f4c3d9018d381602d8e0b1c0a48140d991eea3af070c16b8318a39303dc8e451bf844e02a48eb8760a3730bc418846fb80ba099c05487270df6)) (q (ReplayFast.packedGroup 6 0x2cc06280bf09d601ec02c86d90db61b2419685bd17d608a4612857f0bfa30ac32985a70b5630841098c2d0d1207648cd822b0ebe20bc3b1881d106220343d5880f0f3a0fbc359846b06d108a6364837d17d619e4338857b0b1a49c42d0879b054a207c11e8761045136f614e83db25220efc03d829d07be372c6e2826b00b205e40548727101a1e74391881d0f560df4365832d1b79372614e8dc507b6031401a8dc9251a0a741ef86710cf2165c6e580c5006a1b242de8c250b02487a6e4c29d07be372c6e2826b07b60efc062807b006a01640bc80a90e4e20343ce875124fa076c2c092710412475c71d4dc59b8a0a741ef83d70db21b6c6e4865906fa372c1ed83bf018a02e40ba86790ce21b242cb8da5046e08f453e8179184e39862c08e0b1bd1309e9098c2694fb397c03d805914fa38746fa821b0c5646d272fc26704da37a26d2c05900ce37fc6f3821b0b0236926e4cdc5053a0f7c6e586790ce2165c6e486c917f618045fc4dc9853a0efc062807b006a05dc72f8dc91cc237ec18a8e029cc349846d84e5f853a0f6c9308e069b9300dc196808d0e3a1c6c406881f0f3a1eb46e44e5780ca09c40634e558d96446470f432f8cf219c4364832e9c0309fc70086209c9f0e0c1f546438d921884321863d1cbd38de1bf837d1caa14b47294dd380b2374a718c51707dd380631285890cb937e641986e6865f09d4310832f0c49372602c86cb06fa0da494383ea9b7b49c41b484430a16145c2fe83ee94fb01ec02c80a90e4e20343ce80350d960cb453e9207018a1454288844306d20dfc1be8dbb9bf214b46fb4a7d865a021402c80a90e4e20343ce80350d961b242c0927106e2110c28a80c507ae08ec70f81d924911dae07280c68df70f5c28a4331806a1b2c196833106fe0df47318e6107ae14b42884331810a00d402c86cb0d920da40378443006e14546de80c5242d0a7614e83310df6393c3b58dbb1c8629f47188dc894fb399c53e826b07a201ec02c81db1916160470082ee9b77032c0698dba9c171b6436d86c907c618ac32c860118551dae1988e0b0ed6390a700c21b1c451bee19886fb01a2388c8ea8e429bf709bc93546fb853a0cc47338e57079a390c3b58e0b0b7a1bec53ed1fd1bf51bee14e83311cce1dac705807b02ea1b246458e2304361bec9028a7c991700d48e9476b8d924772198c3311916032c06991fd0ed5322e645829d24360cc46e5826b010e46c40d8807b00b21b2c36480a90e4e20343ce91fd1c7238041dc8e3c9be302cc1544331a43646fc19880d10196034c3b58273251d0cc614e921b191646fc6e580870d961b2406283bd06660c9c13091b1036201ec02c80a90e4e20343ce833104e64a5c6f8858116c50cc614e8dcb00b238e46f783311c6d46fe90d91bf01a2032c069876b23aa4a3a8dfcc8b053a372c135921b236206c403d805901521c9c4069293237e4a5a5b1cb631bd946fe3a8879d010e1b2c3648e01237e0ee61ea83b8a52f372c71c8df324fe386a949c29d236201ec0d88c8b1b9609ac02c80a90e4e20343a8879d243600d47049293006a380494ac3151c714a4e8df8e4ca4fb00d490fc3151bdd475e16283189c13021c36586c91c1146fe135803500b237dc71e81db0b020c6416282089c130f540748e05a37e0ef2700c05906fa021c36586c909f20da419383ba9917322c6e2d26523fa380a645c29d1b96486c04391b1036201ec36586c91b8a3804062826104f209bc1de8e391bde385c199858101a2086c6458e369c03371490d86cb0d92021c93e4dc5a4360a748d881b100f601647078de71c0609b47008e09243e3712700d21b010e1b2c36492929b8b1ce401a8319058a38146e291d71c014a4e06283b8a51f36cc8fa8e1e9c13021c01a86c90192034406580d31c1208ec01180c707aa387c9358db8a51300dc047527d847600c41dd521b89520a748d881b100f6396c947927d1c0e38ec13e827324364a2293ed28f095249f290dc0d124354a468ea8e3aa51f12a401a928d862a38ea944cdf51c3a49fe10d86faa4fb09e471d527b8e221d8a938c3c100b20cb4938527980b249c61be836a9c3302a4391881d24e137c602c83cf243e37c26d9c0d1019636ca6f8c0590f3a1d441b583791be238640ed821b040d49c63d583ec99170de4645524984360bba90dd1d51c39481e3649270853b0a7494682811c8546fe01280c6853b1b2c364829d095247bc71d51b3a46e38ea6d6c0850d9209ec11d80310d960f741de4c6b87b219e433886c9010a31ac13d86210c4a18ec2c9429d810e0f741dc40358d92030406181b5053a034406580d3006a37446d68ddd23ea2dfc9034035837200d471c4e5d8d92188470d86431c991c0629f83fc806b06ec0dc81b7053a034c065803524ca1c0472e8e031c9319ec338845f0d961b247218dc71c9238f46da844b23ea46cc6aa4e5d837606e414e80d301961daa6ddcdbb23ea39723b5ce431c7a36d4254876a9c13382c6d88e09095247d47034dd3801201b2164c72d01510a7614e81b91c710a760da803524ca47cc0d680590592374c14e8de51b9e486c13580a8a36716f471d429d853a0b2401a92650d9619c4364867b037206ec8d98e031c9246fc6e3845f089638ec2de84a91aa94826701826b1c910a766e982c9036a00d493291f3035a) (ReplayFast.packedGroup 6 0xcc614f870307c2031403d803500b202a41988727101a1d4453e83191c6a0b146d78b6294fb0a7c38183e106fa385c6f7807b043636ec2c08dca87c30ea472f8e3486630a7c36480c5017205d41f1837d0e06307c11b823b047a00c403d805901521c8c393881d101a1c343ce9273184a0f8453e8dfd1cb6086c1984c258d961b241dd4c1f8ce219e42cb86d90db619646d28e0e8e07031401a83df0e060c544bf4703818a00d418a870296ff03149394703818a02e4364870323b6380a381c3dd018a0df414f807b00b21b2494180a90e461cec40e857b0f561874321c62707d90a7e11480350d961b24142829f00ca09c432183bf12fa1c0c72e8dcb079a2dfc07480c70c0a260a381c97d077e09c41e48b7f1c121e643814b7fa472394a4bec3bf07860f046c9464392fa190c8ea8c2512fd190e8ea8e3923aa25f414f827124ca08a403d803500b22dfc3218c1e96ff25f414f827124ca08a403d803500b22dfc60fd20901521c9440f87a71c0638f46e58e0915a238ea5bfc3d91c7925f64be829f04e2019411480350d96039449780c692fb47544be4ad1865a47024bece39053e08a403d803500b20df44be81af12fe371c1ed8e3b065a0e943d4880d0f3a2b424bec29f24ca25f4904822900f601640548b7f0e4a207c3d38e4307b638ec19683a496ff0df44be829f045201ec01a805901521c9c406879d1b962dfc568cad11c552dfe27586cb0ce21b2433d845f1b8e112c6aa860106dd2b46138806505b6307c10b802d0af60524221836e92ff06c4721497d81660a7c1388ad105511cee393880d0f3a49c471d432f8d0e0c4a14fd1d5065e38f40748229006a1cec3cc8e391b9637bc36586790ce21b242c0859712fa25fc6bb8c15018e17ec1378d791c060a7c1128b4e8f331b2413a8b7e8e770cbc71e8def04521b2c33c86710d920f6471c85971b9616046bb85fb1af2193c72343b38d960efc36492370e050cbe19783bf07860f1c1d98e50865f37bc1978229006a1b2c39d85150a220ecc22185171b9638e436586790ce21b241be8c2b0b02165c3cc8d77103a17ec3d583ee8e7708a403d83df07b638e46e58e3b0b020cb439d92709b931e6c6e2c81f0f4d36f6042826f018d30ae02c837d185536ee02c80a90e462074386806f000e0bba197c32f1c71309e02a835e865f08a403d80590d9619e433886c907860df4613832f0752165c7218def1b9606c42c080a91aee1c8c39385fb103a20343d5879d07de13c4615c36906de0c9c1968c212466396a613c37d078608a403d80590d9619e433886c91c8637bc0d88c271b960ea42cb8581015235dc39187270bf6207440687ab0f3a0fbc278836e984f03141e1822900f61b241ee8e3b065a1cec938857b0c3a2b4631e8e468e771e6c40f87a707490a766da8dfb1c05002602c800884530a7411480d101a61cb48ea8e5484531cec11486cb053a44647264acd8d96446239dc73b23fa2b3239dc2290e76372c56691d50ebf0f8c36c86db0cb219e433886c91be6386c2cb821b0c561d7a566c2291c7129ce05491f902651cee1148e390aff00d490743b38d9209d4310863d23aa391a114c29d076608a48fe872c801301b4004836884530ecc6dd8229053a01ec02c86cb0afe372c1e88ad11cbe1e744068727015205e488c86710cf2165c36c86db1bee19642c08c268e5b1b2c396457f845236ec1d98a730afe0f2436586c90e7602dc14092768e7700d433c86710d92188431285930c761cea539c6790ce21b2413086210c4a164c31d8df704ca387a2bfc3b3053a1b2c01a82290a2215fc1bf920f1c7a14b4720457f876636ec14e86cb006a08a428a844300f601642bf80a90e461c9c40e880d0e1a1e741b4832700120cb4610806f1c3a086c6fa457f853a1b2c0bc8e550afe0a04396d1191c7915fe33c86710d92188431285930b4218ec539821b1bed0ece6dd86cb053a00d411485110a2e1454221807b00b20f0c1be83b324ca15fc6e591fd1c06385c135862b07de1ebc3d8880d0f061e74396836f015205e4705457f84fe30aa1d9c37d078636ec365829d006a08a428885170a2a110c03d80590eaa372c72f8acd02f202a42bf83b2959b19c433c85971cc22b323aac37d078601646158261050209ec7018def1c2e076c10d875506d20c9c1968c211c751d5636487990f4220743e787ab0eaa0fbc10386270af6186a6ddc29d184a08a491c929100b208a414e86cb006a145422185110a2e0df41e1832d224e0da26c8c7ab07d530ae1e186c90c421894313882f8af620ba612c6cb2232475471e4ad187a21b2c01a85150886144402c8ad1064e0cb461092331c6e0dba610c6cb0d922fae04383bc95a30f4436580350a2a110c288805906d20dc41bf85811b752b361e89213105f0dbc3b0d12507dd0ece1e886cb0d921c9c406879d06d20dbc19383b324651d7e566860115a108a601a80c5252a00d4062829d07ae08a439dc3151c7908a614e83df1b960f6c1eb83bf00f6016436c86db0d920df46e2826b045219646e491fd1c76385c2de862b185605e470c46b3806a016470e8df52466086c6c8457f8e4e20343ce8723103a1eac1be80590d960cb493883690b02110c6f4850b0c5638c2114c29d07b637241148e3b0e7638b2114cdbd1b920a741ef8dcb1b8a09ac1be83d7077e))) (q (q (ReplayFast.packedGroup 6 0x214887431382d6368214ec061008e01d2114c5a100e902a639480a8831b03a40c4c3d7018d01a6910808e806b00d48fe8228806b08a401a86cb0d920a740438069031a00bc1de80a5818a472a034c22900d200d405283b31b9d02961f080691ba2373410d829d1bb20cc405380a1014a08a40c480590cf219c438d8e350b2e48b48f68a5f242a477c37b91f506fa377214ec229006a1b2c364831301060634016920b062600d41f0822900d2062438d8e35075247948ef8a61053a16f411f8db6853b1b2c0418035031a03ac8e8818f045247241f08331014236fc14e803924cd0c4e114803506260ece13c8314862708a401a920f06250cc6114833123fa0eca198c33104510ece2bf8087006a1b2c36483b3031a00bc1de80c50e050ece2bf83e1045201a402c86790ce237346ec8dd1043609941d98e350b2e0f442c0872b110a370a2bfc2290afe00d48fb457f845215fc198c60524b60cc2302c0d1045201a488b457f8afe08a401a8261062915fe2bf822900d2062438d86051c691c6e8f782288aff08a438182790afe01f403f8e068aff01a40c483e1045215fc381827905020ea471a805901521c8c40e870d053a16f493f8df48e07472c114457f87c201a46e88ddb1b9a15fc1e583c11bc22b346ee457f843601a46ed807f045200d402c80a91b861c9c1898dcf101a0a043a8922f06310f86645822980d200d436586c91baa020c0c6802f04520eec71d422980d246dc6ea86cb010600d40c680eb004200b41148331031201fc1f08def24ca380c3a285bd1b9609fc381857f0366390c1ef911916fd15fe02c857f01511c0e1e48e388aff0164393880d0e72392c09843e180fe01a46ea86cb010600d40c680f71b8247440c782290662490470b8d990e1e207c38d91e5011a36d21d9c6c900d200d402c83dd1b5a30840178333220a375c6e88dd91b9a47cc6e7803b06f2034410d806f0e1a2074391874d015248541e1857b1bba186c31d8de2875338746ff85bd1c4d0cc601a91e51b650a763658083006a063407b8dff1b7e36646f3422980d2062401a80590d961b2414e8dd5236e372c041818d248200bc114807d04d616f471d83bd1c720efc1ea83db066238f4721837d03662eba114c22904de380a189c06923d50a7603480350d9609d414e83311baa38f4041818d00421dac03491b71baa490402c83bf07ba0f7c71d8e431c720cb4189433180d200d406580d31b7247946ee431386fa112c0368369053f4764386429d87b21e62114c069006a1b2c3648dd51c06020c906818c80d308a414f80d101a601a414e8e1f23de0f8470d429da3aa01a614f80d11c2e0a7401a8229053e034c1898e3d0d961b2419882711c12372c71d85bd157e01ec114829f01460a741898dcb01a600d419882711c72032c71e8e091c762b443d4880d0f3a1cb4724832d1c860164034836902ae11147204331853a08a414f80cb01a60c4c71e8db51b9647d471d85bd1bde372c36586790ce21b242cb8e390b0235da14ec29f01a2385c14f80cb05390c4e14f80d106260f643cc8e1686270a7c0698e3c853f0c4c2bf8e39053e0efc36586c9079246ca189c3b3053f0a7c114870306260ea471a91fd06621b2c33c86710d922afc300859715790ea62bf83139c7220bc39d83130eaa01ec02c829f075249943a280a90e4a207c3d382290d961b2471e8dcb15a238ec1dcc087077120be53383a88e770c4c1d486c904fe38f41ec86250b12391a1d4ce3906261d5403d80590e760ea40548727101a1d44381882f1bde372c10d8581242920be338873b0cf2165c1d483130eaa1c0c114807b00b21b2c3648def1c06372c10d80850b0235dc17781d90bf608e411e91b48ebf0e2c1ff473b86261cec3aac72d12fd1cee3aa873b053e4a0c381807b00b202a46f78727101a1d441ec80590d92086c90a857b0c3618ec72347558e7631ac701473b862638f2381c29f0e0646e470943e1a3fa37a471386cb0cf219c436d86c90b02165c6bb8c1507c2088c2de82251c3a2d3c8fa825e87c337fc13c9272862725f4189433184362d8a189c313053e0f8419891fd0ebe38d21f0c57f066338e4189c3e3053e08a436586790ce21b6436d86c90626196419891fd1c6a165c39d83e11bd216042fd8d7686630f8c14f86d90db60c4c32c833106fa08a401a80590d96385c3aa897f1b961454288862b0e76110c28b882e8eab0c4c3aa926524120a7c53e8e168eab0f8c14f86d90db60c4c32c82290cf219c42cb8dcb1c2e1cee31583e086270cc41be83e3053e08a436586d90db61b242fb873b05021884312865d0b4216642cf8cbb19821a24189473b853e0f8c1988b7f006a1b2c39d897f0a2a144422185170ea92dfe36c86db0d92380239dc37d053e01ec02c873b250602a4391881d0e1a1c0c6f7821b00e11cee381873b04ca37ba39dc33100f6016436480a91c0636b413d92850e751c0e14f8e1686630f8c14f82290d961b6436d86c90662499438191fd0cb2385c5bf897f1b96380c1ed862b1c7616f46be4b7f853e0cc4932870323fa385c9048a7d86fa01ec02c80a90e4620743d58dcb0d6718ac1f6433186fa0f8c14f822902ea1b2c33c86710db21b6c36487030cb2165c19881b11b960f843158de91c462dfc2c083db1aee16f435943e18d961b246be86011af1) (ReplayFast.packedGroup 6 0x1344290518389be104421d516f90222f1a728c5df1ca145ae3da87dd0ac619a4214516589f212ca2dfc5dd0b7d457e208843ea2a3169c2bc514d828a1ab422f514b8d5a0ba289ec3532277103c21e513386a611022e0c6fd0fd6170219ac67f0af2015419a835ca257103c21d51278d5a0514174512589d6131a891d2510d6916fe2fd85bea22f1bcc372510f8a9e1742886c7b509e21f4c28f510586a6457a72ac4ef095d1f5672a87d4a1f71a3c3dc881921d143e634790e921e3203c88086eaa1db1f4c3ea87b524a210ac33290e8a0b30a543194f6d8aa615440194e5b89b2396a727c4d31c9d35a66b4831e83a7074c0e580c69ed30a441254e678e721df2731c5db0dc939863a586d69cbf303c8744e5d892a25fa728c07f00fa394272dc07b00f20c2c0cc4e55a4a243a2729c3d707f2031a728c5490b81393e20584b09c9b09e49224e4b80ba1e8490c91c3243a00341034e49810203640634e47809e025a721c1b31f8939061b5829f00dd06260dd80e70311205602d844b102a452c09c4e3d8aaa174271dc0cd007e01a271cc03b06f20dac14f806c9c6f38d482e838520a938d61bc837f20b138c67b685811ed138b61398e009c57141c20b84c49c4f06f407e81849c47040c0c2482d81a2086c13481db1059387e07b81b5033a061270ec1fd056a0b0a6dac5ed1b690e5e023839700e9386e0e385128e7f157439f4e17810206aa707c4e70dc9382e0d3809698d7012c6354e09818a1002703c27322d9380e20584aa84b3036c12c4e0181d24a2a6ffc0630386031a6fec037070637726fdc7170f620fba6fbc64d0dc937d632686bb0b6937ce8c1831c9bdf06440464de98a9e15e26f3c27505410ef603183bc9bc3010c04b4ddd9b4a01b2328c64f07fd192632886490dc9375e1508dd5818a0ff26e8c0e507fa0ffc324911e84b3013412c4dcb8096025a12cc259013136e60e38db89b8f188c3108dc38aaa175a6e0c32906d136fe30780c69b770cdc1b04cbb87be32ea6dcc281227936d62a785d69b6747140864daf8bd6175a6d4d15107d5369e2bf817c9b4b1c3c918808c9b4703bc0854da181c644ca3a9c1330ea6082200ac133229200526cfcd9d01b20ffa6cec64b0c8a1b926cdc0b1015e0c520d4c0dd0352025a6ccc03106bd365e0f081fc9b2b04cc39a872e9b27112c09c4d77884e043265dc2810c45322e0dc830e98df076c8f091d7040920b611f8037105931ae0d280d9012d20a60688387105130ae194836a984b1e3c36b4c1f87ea197260ac5e30fdd2ebe0218b7f81b202625b1c57506c12d3e8de808a95a31c44038483181ba0262416c22724f601aa415c6d70f1e0c7a19bc337066a1a1212ec04d04ba0262414c62b078e0fb2412c281062d208637786c685db039c1fe42e585ca19dc176406980f201a2177c05d05dd1bde02f86f6903f0484891481d81a6393a40ac3cb242120365c48c6e84530184114480b878649e2404c07925111d3e134874e900b0e1c8a6406f80b201ba035c05900d501b602c806c80e3016403845678d12159a0bdc07b02f5081602e8204811f01e4047422780fa089a0bec07b02f90db602f836c86d7017c1b5408b80f2022a1d3c07f074d0da602f836886e3017c1b8436f80be0dba104c05d0411081e02e82068273016c09c413380b604ca09ac05b026904de02d81368263016c09843a580fe0e92046c079011910b6345842c88571a2c215422b80fa08aa1d5c07f07551ad634386b48d731a1c35c44298d1610a23fed0fb21f11fee18490ec8ad31a242b445638d12158a2b2c6890ac91fde40a880a8fd320543f44773902a1dca3efc8150fbd1fbe41288208ecf20943b34733901a1cca3ecc81d10111e9640e87f68f2320743d2478f8f221e3a3c0c7910f011d763c8875c8e971e443a547d78fb21f5a3e3c7d90f8d1ee63ec87b88e931f643a447eb900a1fba3f3c8050fd51f8640287e08f0720c43f345e98f0617a23fcc7830ff91f463c187d08f631e0c3d847978f061e5a3e7c7cf0ff51f363fc87cc8f7f1fe43df46f9903e1be23c9c81f0f251b5e41686d6904720ac36b482190461b5a3fac8210dad1bf641486d68bd31fd42f440158dfa005237cc6f900292b360788a7d80b6479a0f4c6a503d1299e042916492ff1bbc8b5497d80aa44aa1dac08707690276040809c8133020404c421180ca08421dbc087076d0eee04383ba8ba71b242e9421980ca086210ac0650429084e0328212842f019410b423b810a08ea119c085046508d60428234846f021411b4885810a443211cc0850471131e36584c68baf1b242eb44c98d961322265c6cb0995131636584c48293018c0a440978102025a04ac0810129026e040809a8bab1b242ea45d98d9217622e8c6c90ba101d60308074830f020c0c34185810606120c5c0830315133636584cc905f1a8c8b740e1808e03823d3c0e324051e7603290f08f3300d46d4476b806a369a3b4c0351b451d5601a8d9c8ea300d46cd474d806a365a3a2c0351b291cfe2ad80328e7703449338d988e7320143b4472d81a23662395c53322751ca62ba835e8e4f14fc20147258a22144c20b84ca8e4717bc12f471ba3aa0c4a381c4f1168918160a682c28aff207439f43139c5600d4189418d810607040c643e1806a367a1dec1b7018d0ea60ee81fc8663)) (q (ReplayFast.packedGroup 6 0x1b929adc0bf0176018436585110f314d5e1b993570ae3009400b857106bd4d662f583b6a6af10c43725355a69e3b0a9a9c0611d954d2626b85209c83004c0038e40a6674ccc9a453518be215e299ed33d06fa0e0c7cc533d80c23a041ba8e7e92e3134491546f992e2167c99e4345868a1be245ac8b510ed4d3e1be838320f54b7e2f192dea69b018477b837d21ad4d2e2048428a693018c03082f702e6047489a53238d4e0bcc9914e39865238e29a3c8f9052a25c2755c06500c20dec1c38eaaa68b018477d85811dd14cee05f80bb00c6144c99d8510a687018c9a0c40f08b522d64ab82031169419e8718e0120cd4cfe3c98346a67b25b445b820310f54cee20b845aa67302fc05683fca66f018476b50e5a1b616048725335a1121604850533385ee4cc405d80bf091a144c05e831720e94cc605e80bb00ca018c18a82e4a65f461c996c31d26571e3c41d532989ce0d72993c24f05414c9627086e4a647019403182b305d54c86032931f8a9a164a98ec0611d86086c82152e3817e02b497140098e261e7c1be80088def17342e7858c840f1bdc103531b86520ddc1b4531984da081a98bc0b30162189298ac333076912fe25f8774a627079c1084139835e03c409c465b86761a1232bc6570dbe196a988c4a5031e05dc8e78ea4a61f0b1418c8ed28b930f742e4833b076d4c360ba82faa61701941098029018d4c263568684a60f0d0c982c5490ac54c0e1789194a60306e490d47b789ae1eda975c54d25d546e62bc805523714bfe2a7822d0ba54bf63568454a5f7134427784aaa5f30d3c1ab8032a5ef124c8c152f5809e02726e1c087010a370a846c5fd20f1420e8418ecd06f24232979c4a10b5d4bc6300858290033fec80485bd20251f7e3ef8800a5df0d4c1cf52ed8d0e11d426c8e5ea5d716742bc41ed89ae1a2c0f652e989124aa2973c0870106138426452e58d461b02971c63b08054b8634182c2a5bf208c2904485890a4aa296ec69308ce397a96dc8110d694b663dc8428a5af17c437252d58bae17642f5862283db0abc0f652d38bee1ba2968c60d0ca94b3e3f792cd90221ae2959d2b30dad43b68768520a597123c21c52c98102020c273812b03554b1e34a86b4a58b1aa422d52c389c611f489552ab817202d404380832556144c2644c178d0e305a960c5490ac94ade04380850bc2179c95b52bf881610aa95ec0870106137c20884caa5770b040d548b3825e0b3a422c8451166009c05a814902aa252c05a80ab091a4aa437881d6a57317cc12f52a18dfa1f842b148cd84be02dc05582a8908b22cc466812f2542211434a82af059e4abc35a4dc79b8e17520f6c30503d94a8605a80b706324a8295bc9411b6a24ea950c14b02aa020404192a0a5631a5495852b58ef21dc2959c78124754ac616790e9255f1c2c40d52ad89de12b2955c0870106497e20b84caa30b00dc036925f101122ce466812f255622cc47983030d2a0abc8c252ab804e02d40ab81490102020c0a5815503561b84954894a8e131c2421552a98d4a1b0a156c2cf055a0b0a953c7f710694a9638386fca36f46dc21452a38d0e397a950cfed1ea606447c7529f84ee0794109529d85660b0c0a582e8a53709c494a5299809e026294bc5e10c021fbc419928483db178411287f5247a0be20f5c1eb03da1a1294ac1dd04254a4e1e4832d06e237241d552918a5e144a947c3cd065a16041b8528d8b020dba945c0f10e854a2603f83cb0fb14a1e2db8234a50b1a5c374528381ca49fe0dc80c6a4fb039493dc1bb018d49e6137824f24ef077c11952738bc64842717ce2f101d49ae2a4910aa4cf15a4930d1090d694926184831ea48b018c22e4c0f8d0e2f6c1848c0ea4830c241489114a47318c4919c707102d48be40984ac85a3039c06c8f1285970b2c33382d08ff300dc04647658ff21d9238fc71f011948b613982a0a44309cc18b48238fae208a90fc53307f935de0208d76a437021413c80c68e630e14213806d0e620432539c1030ee91d0e02d8a7282f703b40c881af02f61d0c099521780aa00ca90ac55724271aac3425207816602c431042ab837a03f40a442a3855602c415150f1a1e22f6a367c6770d9e45f2538c46320e5276e88086e6900f127c8aa46cfa40e042435386a50d461a3433b9205024a201c1818307060a27fc4ee8a01138a0abc20481f70d9e281a403c31105ee201c53889e513b60c244e181ef135a0854906c203200529c617b86d306160c345b48bcf17a62bac24f915503ee29c45ea82030a8e48443ed87830b0a160c1b385fd179216ac4fb480793d61b5428b880706162f3c36a920d0f664404278830b230e2da24f5c9eb06162f32908c5470ac948362048463085527c6880924693db1e0c3ed480793da27ac4f887b788121eda367c6d30d9e151c40352078d4619dc9038303060e4814504520b8a4248263eb88388f6f118c923842b0f6e20d2903c6a317f1481617b924ca407138c37251f989c610e28fac6a70b4a1bbc36051f3882e131a8f7c0f7030947b62fd86e8a3d719dc8be51e7887219fc2bc51e5882210e28eec4912305476e18182fca3a317ac37251c987be188a8e0c3d501ba10028dfc6ef0dc90d962f8865c86b70d6c00f8364a37b1bf43838632a3730ccc1ae51b78f72208a8dac6f10dc946ce17b86c2a363) (q (ReplayFast.packedGroup 6 0x3bb637980bd06fa0dfc7768531131a418a776d06721bd3aae3798373017e02b4755837d06fe14d41ff90de9d570194776901f0a623aaa776c21b0de23bb23ccc42d085e1e640b089889ddb222c717ce2f178d26260308ec31d8e0dec762479987ca10bc21687991dfa02b41b980bf07fe3bb44c48373015a02fc1ff857122393bb67ce80611dc73bb41bb8ee29f3b14a44c48d9c9dfb02b41b980bf07fe262429480611b3a3be2779c01710623b862f986e4931302fc05d80630cf619c4365845b0a291e661b980611dee3bac1bb8ee10f3210de0128017086e0d723ccc0611dd63bdc77e837b1de61e641b980bf015a10ca216c3e5085e018421689890a5a05a4764498d817a02b41544989885e0f94216898906e601844c6837502d2124c9ab8ec0931b10b4030937d085d26262168fab085d15ae26992be885b0f94217856b085921fe05f80ad10b719141ff456b86f20e0c19f8fad0a5a15aa216c3e5085e0dcc216852d02d2124c9ab934f20f910b6216856b82d24222216c37306fa10b429b8493006a02fc0569357219a10ce6ce83fe885b05a484a43e5885e0f9499989931f4a3e742308433131a0d9c348896721d220443da856b06f211842418951085a136c08e885a8ad73e74217816907ca4ccc4c98433131a3e74230869121d2203c8808fa500ca018475485810dcd10ce7ce84611f4a0f949998993085e0dcc0328025002e3ecc219843509460d84354856b0b2e17dc881443387ca10bc7d28f9d1f6621fc9ad8373017e02b403093451d820dd476284030b3226241a1843312a14d1621781691f393ece43f806102d23b2a43fd33306e602fc0568025002e0df443f816926ee425c21a840309464d8c1b0487f86e621fc21a8b6290ff0de41be8373017e02b443f84031f5b05a49ba487f80ca21fc0b49375200a193c9b74f9d9f3a3eb24edd0e913b6203a7d6cfa507ca4ccc4c98373017e02b4032806112a211cc7d68eaf20363b7c1ba83431de23be44c48fb30805406e1b993569f674b8c2cc934513193eb61f29333132625442398fa506e6009400b835d06f20df41b980bf015a019486590c52032100c327937f1c693e961f29333132610bc1b980bf015a01940308fa51f3a25442398fad1dd2407485f838321a24364201864f26fe41727d6c37300c205a4761934f26c93eae03081691d853e961f2842f1f3a4ccc4c9895108e63e141b9816916c6422a7cec125085d3e3616090849f0b0b048434eab80ca4074755901a8b2b43541c390d8885f0dcc0128017085e16547d0933d0e523e9a2cac42f1f4a14cc1f2842f1f4e018474080651f0a0dcc05f80ad0806193c9bf8f8c885f0dcc05f80ad0b2a0df41bf842f1f623eb47d9852d07f910be2ca837d06e63e7499c842f1f554dfe10d887e885f0dcc1bc837f06fa3e6c7d480bf017610bc5b14f9d86e616541bc837f06fa3e74299852f1f513ebe8c185149f3b3ebc7ce8025002e3a1e249835c8b2b018474483e500c23a1c2ca937f1cfa0dcc9c18e8306f605bc742537f80c24dfa9c1c06100ca39e403192e31d1616040b7898d0d52165c33f845aa703009400b92c306b94dfe2978533118b3a141bd8e828b2b018474380631cee39f41f2816f1d0a0dec2248e830a66259a1f2c373017e02b4030851707ca165446283fd1d05231628b88c4a68715242ef8564a61f19fc339845a886710cc6ce48c58b2a4dc41f29333017a02ec030937f1de211d4237846912ba25d49a186ad261e23129bfc06107ca4df60b48ec4854b02f405686470b6a17d4152537b817e02b46ce84028b2b1654160937a8b2b0f941b980bf015a4df41fe8fac8b2316543398590a6fb0f941b980bf015a4df41fe8fa0a6fb0f941b98025002e0de499c87291f354dee1f28373017e02b49bd83fd1f254dee0b183e506e602fc056937b07fa424a9bdc3e506e602fc056837f07fa42129bcd09b06fe422a9bbd08106f2422a9bad08526e70de483e537186e64ce29b7c21b20812d8e012801716c54d9699c908487cb4d941f280611d864d3c9b6c37321164d9e01280170e514d969b2933b02de0e1c05f80bb0a264d329b2d33b07060e1c1f28373004a005c0b0936d26ca0d849b3536d817e120c9a69183228d4d969b28383070e4d9e0b790bea6cb0e1c2ba816f21b14d8e2cc86a926414d8634786e6a6774ccc99d8475128d4cee1f28061266f05bc7744eef898214421f2c3e707ca250a217c4830a250f961be806107ca10bc7654571804a005c2f8835e885f0df4030837b02de3be21f2c37d06f602fc05d806107ca144c9b143e587ca0dec1be85710c720dcc9b2842f266e3bbc99d533780ca0184757816f1d513bbe20b8443094a018499b84c126ce3bec9b08eeea66f02f405d806308be1ab418b9336a6d7120c1ae5361865a4a3c6e483a4a6770dd41be806126c110be1b9837b06fa0dd42b886e126ca4ccc05f80bb00c210bc289933b26ce4d8299dc0bb017e144c05e806126761ab49b4c3171da94d9e2419356885f3bdc77084c723e610bc2515365817e02ec030851126c73bdc0b78ec88ae30dd41be80610ae24d869b08ec08637139c18d536180c20dd41be837b02de3b7a9afc32d07494a2e0d7928aa6af009400b835c8ae3009400b837306ba0dcc2b8837b26b64d5c9a6935b017e02ec288935d89be) (ReplayFast.packedGroup 6 0x6cc944499d96c6108c087499386e6018c9b38fdc90ff02fc05680171c16367a3b4c1a90ed205bc298476983521da40b7887e90b70a4418483248ed30dcc05f80ad10b60dcc05f80ad07fa01843b4911e92a301843b48373017e25440b78dd10b29254605e8e0102de0dcc01280170e5221fe43f8387070a42f243fd0bf0706434212ec423021906a603080051d8606a4030933700c20dcc012801704ba108c213835d1db509760308109017600841f2887f1ce20974751819f030d0976030810907ca21fc73880ad002e025c03080631d2e03b40d781330e6e47143a0887f1ce202fc0c7810d02fa010476d93151dca12a477580ad04ba01843b480bf0176069c37285350a2121fe03080631d2e03b443f8ea3035e365445f487f817600843ba43e588c2018c8c1894d08ba13ac27f933312a211d44ae41a9800a01840318e9706e6110c0d48ee707ca3ba422383811dd621fc76d48bf807a0644086487f821202fc05d8faf26ad10d6012801709c60d721f2c06102de3b0a0d4c1a900c2018c74b85330a7e3bac2238ee88353018476180631d2e4cdc223816188d211b49998992800b05840b780bf133a02b41b9887f0806001421a83e500ca018c0308057002e0f8473e8ec31d523a4476083cf1d9606cc225832925c6193c8418eb30b020dc43d18e791cda06a46ce487f800a10d4030887f1d863b041ba8ec490ff10d400288bf10fd26760b0816f133939fe32391289cf301e413280cd05912676002843502c201847618ec106ea14fc762487f80c24cf4741400582c221fc002899d0a7a14dc776499d817e0014056837307f900164ce8383000a058484281691f4121fe4ce8383000a0dcc73c88bf1f4221fc7d34e79933a0e0c21a8373017e02b49ba885b26ed2676002843502c241ec0b48f98800b0dcc1f28161086a0de41be899d000a05a473c400580c63dec22580049cf339e44ce837d06f210d41f28373017e02b4032806326ea3f2480283ff1cf6193c8204e79933a0df41bc843502c20f941b980bf015a110c0028169090e0ff49ba4005879e00d405f80ad00ca018c02b8f9b1ef63e0c99c83ff0c9606cc29b864f1de63e2c7868079000926761bc843502c24ddc0b48f9e92db1c1c3c7863112071b4c18e42a5854a23666fb898c886b10d40b78160917f05a40b048a5914a240c46c899d117e253e11290f49253018c33f867308bd1ee62fe9284886b0dcc012801706ba1ee4030837302c20f9405f80ad00ca018c21a8e7d1f223ddc7c08f970a7e100c32784831cf63e223dcc16100c2406c21a8e7d1f220df47c94437804a005c218835c88671a0c33b845e82c30dcc05f80ad004a005c21981610f7210dc494835d09c60ff2494c061118b2314761838520f523161bf83771d8110de3dc843306e601847ca8ec7210e10dc1bc907e8f7310cc1f284eb248a231426e84e312521ee427c894e8f730f9427592450866133c46284e312da0bdc494840908561ee440c89471cef1a4c874496d85ee3e744a6847312e923169b88160886710cc0b0c98902c22312219c373017e02b4031896d006a39dc1bf8e7908663f8273cc37307ca3aac4b680351cee0dfc73c84eb248a39fc73d90689cff3e944b64e79817e02b40328433204d39de4b6803506e602fc05680651cee10cc8104e7792da00d41b980bf015a018c73b84331fb939de755896d006a0dcc05f80ad1cee38dc2b886e520c2192c1ff4e7792da086c1f28e7909d6491473b81611f450016068821b04ca1f643a1870d000a01aa73cc96d1d560f94275924500ca018c73c90871f9e40348238e7b8896086c43d4e7987ca13ac922806500c60dfc7e59007263a39de223887a92db0dcc030896d07c23b0c76383771d963b042b8911f06e64dea4b6c1611d560f94275924506e6018c0308e7b1d0239dc742844b06ee3a2473f896d268e21ea4b6c06100ca39e47408025002e18ec1af8e8b0b3225b27d4c373017e02b420189670c4e11d44ba82f50df13aae05e80611d5623147d48e011d113ea675588c5017a3ea41bf8e011f613ea646280bd1c023e9a462c8c51f523e8c1c38fa09f530dfc1be8fa8918b01844628e8092db16044b64eab8e360dcc05f80ad00c205844c4901f1d863b1c1bb86491d823aac201501f93121c6c1b980bf015a4de43278403203e421c1c28eab20f5407e4c4837306f20dfc83f8eab8ae2447a4c4c9891d560dfc7d5c37d21253aae8438799870e4212217c061085a10bc1bd8ef48a63430c1c290d88a530de41bf90ca885b0dfc216442f80c23be2216c37d21c10f961b9842f07ca10b43cc8eab06fa0de41bf85290a613e3605f80ad0ca2432a294c437219214a486245318f323aac21783e5085a14c27c2c1db05dd14c62988f8506fe0de401a8373017e02b437285710866432a7c2c37f06fa05848494eab885e10b43cc8eab1f0a0e1c7c64eab885a3aac7d590d89f6709a49114eab8f320e141f2842f085a3aac2948531006a0dcc7d590c31f5b1b942b8c0bf015a15c41ff4fab8f320f94217842d1d5614a47d2cfa5006a36727d2c373017e02b41ff48f591ea0a444ad4f9d88da11944ae4efd844643d2776c0350dc93aae01a8373017e02b486b8385070e430486d90d3086e10ca298c0bd0de63aac7768efd0a62417c70090da9dfb263482d838720b9))))) (q (q (q (ReplayFast.packedGroup 6 0x367e36591cf037e0c4a6cac0bd23960c4a68bc5ed221d12fe0e084be821b161c08644858de212124f5c11d2605221613b888484af171c12b89eb0132007400f8235018a0eda5b1c581040d27ae05880b3046a276e01883b6933b16042cb893c932707741084989891611724b3c5e724212546138821691f3077410a48d98c6648cc35c48bf8d060baa1b6c32906d9187e1ee827b0b9a187a103ce41040d22ee4f58303060e27fa43dc4d310f521fe43f88bb0bc6344245dcd1d10ff17742ef8d12889f119c204844e90f7136c510482389c610ea402c5e324e615942a48d168fd317f42fd8cd08b2b1aac2a6858c885b10b477a88051df110b621685948fbf1f7c31844bf820a12fa06bc0d71bc11f460ef81fc8edb1044263419789aa065a3b5c685066e1d362ac80328e771a3c4ed472d86560e92380c5cd076d187608284c30ee9186e1ed8eee8ae31bbc17b86c0886b13941f2c6f31dc106a60e1831682f7186c062861c82c317f437488350ee61fa4166866b0b05043633986790cfe079c1388212800b160498c4003817e02b40318373000a06a4086800302f605841bf837d1fbe0ff40bd800303520014086837302c20dfc031837d1fbe0de47ed857100c21d3488f416180c601843a6810906e6019474e8e8f06f60ddc74d8e951d42382c2b88e9902c210d438092451d3e11141f291b512e90f9603180611d3a02ec010847307ca258c25481d1030e3a32380c06300c21d3488e41618e023ea422281608e5304cc39b91c5021d1be6269840b0851194638286b88a83208c2934525894a1432218c60d0b2110be2608186854b117c2514003800605ee0b7810c80af1ed4214403588421a12001c00501da06a41b9806500060dfc01c837906fa015c0bd842f2046431421a803520c61cb438791c5133900d601a843082f705ec02b8533248a000c0d4837906fe0dcc032901921923e3473d8e3482f7015c29d854106e6000c01a8fac80af06a4086817b054a13ac225924500ad0a960d4837300060dfc1bc800506fa00e401a80ed017602b4032933326e210bc81190c503ae14940c782a50e76418a292c0bb015a009400b932903ad05ee1b980bf015a0ff4002800303520df41bc837f02120dcc21790c502f62d8c1f4c06308ba02fc05d86f882f706a4001837d06fe0de4862842f000a04241b980bf017605ec22590df0a1a460c5b1417b800a000c0d4837d00720dfc07689670d7220643eb85250a4e1c5426b84d91b661cda001c1a9000a0424030800306f60ddc22483e91dba05ec380896708ea1942380c373017e02ec0318025002e11741ae86f9a3061442328c057021905ee0d4800306ee0dec03083e91dba0194756842f000a1124086810906e602f40bd86510e020bd447c86f910f6189c14a91291d751c069618b628ca304249c0897482f706a4001837b07d20014224810900c611cc1f2817b08ba10de2758e2e82f702ec05680610042005c4b181d110aa061c9888ea502f6025c73943e9800606a4224810d26e214cc0e8924511f2215418582f712ea0a6618f825d8f1204c69288bc680af0bdc4ba4003835200141b98061086e10bc778837507863b7c38083e9086a1944394829901da018402b81310dfe1cdc03c8003238a097473a472980c21dac05e80d51d7a39fc46c429986e601840d484371de20dd476f83e9086a001408480bf017606cc14c934c8ca3018405e80bb058a4da21f4c0bb00c23b5405e91d7021a06a421b842f00c23bc400280ed07860fa405d80ad03ae194438080570dfe06cc99d82f111751c0603280611d5e02f4132826d1d7a49b477d43e987d224c2328c07900f639d40cf8ea6886f0dcc05f80ad000a06a41fe80ed017602b40308021002e145c29992451dee06cc1e7844b0e2a1cf40e887d110aa13f425281871d4e064404b8e7485334d5c8c1912b0a290436030810d06e61db476281a906ea3b049b39352821b06a41b980bf015a0df414c810d01a2032c0d4837d00c20f841b98437208a21fc7a7443786e602fc056865103520df403083e106e626249ba8437086326343238df6821b06a41be800500c20f841b98065002e008c086870113124dd480590970e5a41145b18575086207f412d8df50dc91c06002810d03520de405e80650e024ddc802872d1c024102380c373004a005c3948373017e02b4012801726f23a1c1fe410d83520df41b980bf015a043414cd3790e02425a086c70f05321db400281a906fa018c7e680ed06e6471401c80bb004a008400b835d04ba108c7ab810d117e063c0c28ff08edb0dcc05f80ad0e021db23d2d0a1211e16f4819476d80c20014084876980c605ca29ec53d0a6e1b9238ac1b3089604ca14cc1a906fa0de41bf907f20fa14fc0d4837900ca40141be907d0e2a1db438687a523c20dcc05f80bd015a0184011840325c6189c327908320820f442c0826704360a64911860b047a4a1c81741a986e602fc05681a90ed225446ca934f132536563b4936c93271c048424951800a018c3b48061021205ca3b4c1a906e6009400b89510ed2264c3949060932705bc3b48005132606a212ec0ad004a005c04b835d031e09724c9c99301a204241b980bf015a019402b8d9f0b2a382c81090cf04ca1cb4386921f1b2a436a705c025002e3746287918306b9367e1b993669b2b) (ReplayFast.packedGroup 6 0xd0c64b47e58fca1d7487547cd8bf6437a054c0a90f9a13f289bc2f30b4644da9e1c5df052a1f7c96053c18d32103427c922f0dd538160438e04a19f1bbc35382f3219d4efe1848c25249125fe352848912fd4ef602883a8a7770a5431853b989121b12381c4ef0e054ede08f849908754d5e2779356904f209c98253a9a7520c729dac54b0d3e17e49d9c2030b054ec60188420a0f70cdc1af4d11a0f6344202bc40900ad3f7e3448fdea75f0424230842aa75b09fc98953ab8166144a9d4c7070f154e9e06183fca74b1064889450d87be14329d1c0c308014e8614a8b009d5717942fe8eaaa73f0a441478a84a73b0a3c318539b88321a1246cc28f11b14e668e2879aa72f0bcc8ca53958f8212b2886c46f221a456a9c9c4f11dd54e4614a8a5aa71f013c0d5538da5f215e29c5c5fb1f114e2617a86c4a70f461c5c85385852218c29c0c29127014e0e146932ea7030a3c5434df98fde37e29bfc3db076d4df640b87e70b0545462f89150a6ef408413f8210a2df45bc9bb537b99ca1784592537996fe06aa9bbccdf09a23372909c54d24254dd667f85e116514ab620592aca6e334242f08b2a9d570a3c9a64d5f851e092269ec3df0b2d2efe5df846f171d34b60a584569a4b315c23a8c30996f0f6c2894cb3996632dc7558d2c996734946598d5e9a4b349469e846d194d32ce23384731965357e66384651abd34b66968469195d4db60e79299035524a605d85111251385e0418e1696ef43a434a869316ed4da62688b94846b09bc11a53678d261a545d6536586660eda99dd33b0bc2177459953639a3e178459a535b89ce047c24b8440a6af13c463153538be246fa996d32d0dd14d3691c8bc6a69313c4235873aa68f128489b5345867615e299dd33b1a394cf626c8a28a6771794598404b8096025299cc4d119fd4cde2fb8654a66711ac23a8cb49f4313bc7d053298d561564342531d89f213bc6af52ff8cfe19d497f5319988e1344622531189a226da983ca0309a2281297fc20d0b2d356627c8d58a5c70cfc90f52d9a21243a2966c5f10a9a16642bc52cb8d521a128c7c749231d4afe51684d91a194a4624b843aa51b3a1c944c519250f0c7c9959186a507341426c8a24a4df311c26c89fca4db137c208805500a210fa934c28d222942862f890a0a4cb177c67052618e0a1ad2911c5f7050a19628b0d1610d713e4e7c98454a43f177c9309304a3c3179c3f747e38686382c96c87e2a37b11bc1a18428a36f180434b86e6a2df134c26b8cf88d8f1bbc2d586c6a2cb0f7432951318b561284363511d89e21b9a887c5470d22442a864c5f7219143c6934865ca1bf4cb47c450dba4de197286bc6ab05d5434e34591b6a19f167c36050cd8d221ad204ec04d013943261428656a18317dc7c4465b8672196a850c6ef0b4a194a84ac5990b22195c2ca8776a11f119c2388d58a0f7177c83d508981d20a82841c3f50ca541f614283e30cb9344668885e7166141ee2f08b2ca0cf000c4575063a0c6287426c8cdea0c7135c26d8a22a0c3013404b505f8bbe312282ec5df1a0941462ef8d14a08b442435c50338bbe2892817d16b2599408e1ea83dd0cb136061ea83b69ac736042318d62a0431aa42c6501fa16642bc1ba90a8a037119c51d4ff188ce356a7efc5490bbe3f7641385649fb70a0432c4fc98d46165a7d7c6a90b2d3eb604390f7087210ec199811700653ea634c84f924553e9e904851e9f4b030c18b4fa38cca1baa3eac7d50a413e862788d529f3f11d42368d5a9f3b000c49048e78006239a7cdc003123539063498e4097d700b4017823b018a2faa77dc0c101863bea7ccc2791f2f06fc18a405780ae1e1a7cac02d0ee93e4e33f858c9f2310640194f8d8e0a43a27c5c14513113e2634d86e89f0707240634f7b8d5211527bbc54b0d2219bc96d4f57a2e6393a7a7c33b066615e277dc23b00622faa77bceeb1deb04c441a4ef3883600ca777c67f0ce61152776c0e708053af62cd854d1d793bae34b85fd0dcd351e6a38d4c9dcb03a41544ebd8d4616326a3c5fd1a8d334e2fd860119a53abe2fd86011b093ab62fd86011a913aae235847519453a9e20592fa9d4b106c3424ea3827e117a750c4ef1c5d36266c484ef1afd3a7e88091869c33035470c4e9d8bbe31ea74dc5df24d5170e2a586010b853a6627885209d2f13c4231924724124d2274ac34322b51fa63f48cd69d1f02f40194e8d8b46163a745c5fb22053a26237846319693a1e6b48bda9d0b06d40634e838fde45ba740c5491cf139fe2378471199d39f63478c169cf70a548de4e798d1e442a426c003109939d6001890e8b831a242e04e7388d234a2738c1e504ee08ea736c20324b132de237847108c632da0b0c6970406058272fc5fb065d395692586e88b83177c2a485c09c8709ec3104e4188d6397a71ac69b21e11c061ee87008013034c004481583662052298c0e503ad113e349844e832f0c1c0cb45298a5214c2705c5df260d37f61e8928c9bef033c0464df584e64a0a6f2c1bb2521378620691649bb7134472a4dd99c86414260fc6f3183d373e0678dfc9b9b138c965472d87821cb230dc1c10c3510be0e0842e87d34b0c1f44db38bde4bfa412c1c71049202606588089b5b1bc4898499d80f601fc6ed8dd900fa373c9328dcd1b5a379433c86711339)) (q (ReplayFast.packedGroup 6 0x41a47b8823f28d640f2616d2e7082e47cc616817f062223e414180c69af7497c2648b7b87ae144a494c4d7188119260f68b7f0be22dec7038d4b1af60c4c37286490c9a24a432090949253379c5a98ea71afe0cd47108d4b0d72206c3c78929005e1dd421b94029d4f04740d5492983f607cc889835d289615e428889289aff02ac05b82a0925307cc94d80e103f60a1449484a3085a0c8c8128c369af717c46bd8d7e9c4302b405e82a09b1304540c081aa9aff0edc2a891b89af717c432686e50d9648da6a7c18127e5352e0629156985b395497e4b7b83da2dea614c26f04ea174a5ebd2790ba52dee2a786c90be21b9432686412372345a376c26f046507b627384e503da349465984e1099e1b743708b7b17ae509ca15942d26c60c2418f93bf0dda1e1c345866118521de46a7822505f12f5e69285f126ea4b4417686590bee0cbc376942c96f7349465984610be20a146eb8b5322da031487885110b3235eca34941b285650b49b18d89277e1bb4300868b1a9507b65bd84e509c21b840f68bd726c631445528b35051a51bc710816f1c212f5e2f8937525a2314459a82ed0cb217dc376c6ed265649220f6cb7b09ca139c270828528d227ac0f68c2c96f717c437084e516f6510c2678d7e96f7139427384e10dc217c41428dd722da43c42cc86b913d6206c717878f06461ae440b875b10221f0c7538bd716f65114254821d040631d2a21c4e509ce1b842f8854f28d24dd40f9943b28d9509e2f885990a9a1aa419a94270d0a02c4a21546f899e4f6c628546d8cb2174c1fe80b104653a9e6238c451d4e3102a15cbc710361e3ca15832ea74f02bc9d35317a62e509a968c5f10b324b428e6c32f1f392d4e06091cc83db34345a984ef03d92f5e6288b7b288a1ae492c820310222f5c5878779289d375e0748dd69bcf4c5c6f3515781660a823a8d15714c208fc3a84df7807e37daa35c1df04714dd62f8860f2046345a967c68709de4dd45f98b29060a4b3aa34d2790be2153ca1b85d30c7a46e2a33c1bf0ee9519619980329aff1ae440c87d71afe50ee2fb832e9aff19641f1852717774dc45dd8bf49a6b0ccc81183b49837306c5f284731809306e238943a97771a1c9678305165507b660d8d7f1a6a07b45dd546381da04caa30c2790475517e2de8226a8bb0ce41da4d578dd6491c98e8d56a74b4c24a1c93a4a8474fa4a11917711cd516e7639047043640329f1c0af27c551662fb85d2894f1de433784a705f5359634c8d648843108407d82c2a29705148a6914b28af09f41094cb7996e132aa2ac2810c491ade419883b0fde1e3c2f086b715a54a2e225928a96ff01340fb8b7e9d47118422e8cb2925319cc33f8ea3125150aea2992492855514e181831ea86f153c2f894371a2d5146181923aa6130acc984544f860a48ea82dc3b11a2d415e063828313d623e25bdcb7909de2dea75dcebb20ae0de482d4929a28a24a4019544b89c2107c0c0944b289b4dfc265544b89c2500c26383b703024512a24c31111f21abc14180c70a12511e0bf84c6a84f1974a138654a88b2a1c2778a84a88719dc15993130b254d5e889943126ad50fe35594250d094d5e08a82c2a1cb50fc6305025a6ae30ec8729024a8831a2c94b543f970632045ee81ed191950f62f88239286a345aa1dc47517c150e63568ea4a86f175c0ef94358bae18441195433822a00ca58ccb1b08e22c62a18c2b5056e00caa17c687259d509615c9424a85b2c8c5ac846f168550ae57c860115f53dde3438f76a853105ca014b5396b213bc5a9542787b20ff2a12c2bb0065414e1eb83fca02f414c76c821b202d508e0018872a84309fc109541f8a161384265817f0a260f7c1eb8656a83b13c46ab4c2d985a506e7178b9f17fe0c0c997541986061bac92582fc985b38bc6284bc5a30e2f143754c29985a1804614541786063a1aa0ac4f11c5d504e765904b2823086c808519d89ce43dc01981170875361e2729116839306ac0e487749af7051422e46ed8dda4a146bd84ef1b0d4536356919c9cab45342514bbf8606395417e4ba9977e2ea2692cd25187e31842378c809a4b34942398471186d2f1634b8bc4a81f41d42548feca81b069c372540b8ee620d28dac4e5236903e607c80fb0d092ec63478bb0a813166c3518592a80f139c0b7843aa80b06ec2894f83839e3e0aa01c4e10989500617a82e691af235c27888d0a7ff46fc27083b4a7fb0abc101915ca7f70a5499753f989de340a9fbc0ff08b54fd614a8872a7e7107c26353f184ea0aa277acef526c14fbe00b802500c20d8c1cd4e838d12487c2128e82a5c74b8c22053ed861248aa9f5cc3108da314a9f4c00311314f9e0af839a9acb1a5c6b24e0587ba38129e1c5fb27854e569ca87f497631a6434d8bb0a7cb4cac37451a18d461bc424d91a0a45f1a6427c840d245e1b9a9f1c0b30a294f8688887b8a7bf0d0c65053dd89ce10ea9edc30924d14f662358d269c831a1c72053d789de1a6c8c3883324561f0c32f9106a7ab1aa4342874d8aae1d329e9d32900654f4634a8e9aa79f00c40fe5045a08a159259bc46b08e22cda9c1c309270544262ef9108a79b11fc89553cb8ece1e1a9e4c4190aae4b2a409c4d709de4ab44099186a78f489c1f552c185224982384c7090d714426874910925814f163ee92c0a1bf) (q (ReplayFast.packedGroup 6 0x4fb6185831e8f9704ac8c144fd89fa05f43a087caa7d715542c75023a046183c2e853b78fce20da9cdc3b109894dd602a92fca2970bc48a5515788ce455c35c51ff836a020c07391fea6af06d40c246b381aa1aca9a6c3cf26354c860428277018d4c761e4832d06d137761c28ddca61b03f4217473180721cc26c9c1b31b254c161948377084e0d1a721c5cd1c854b9e2a785d28edb137c3b64209a386082296fd32b28a54b3e157930ca57741e42c0906ca5230e8c2e8525d82ee497292fc4e7023e4a42079c0f301da10aa919c497230547a6204844c92c724c427884ef12c547961a99150a3c3135c23887d4a39b48cc35a51b7892e438a8d6c06500c61a0433982eaa33b3aa42c08ec2a2b30abc166515790221ed49a5429b81a20a6a888c54d00ca5022886c7b910661f7493950ff851e17949a650e58d221ad440791010f71438e1a99046a1bb0a5492950db8be241a61a992ea80130f0c00446618bd6198282dc4e7276d415e2ef93049a9f13846a7504789be479281ec6a721fd40c634492de8dff016c37f4c6f84d231ba01dc383007601b2812c04723153e6e34491e09f2b50c49024f718a3e48243754f598d121fba77cc29522293a9e0928e3e9d4b014c1ae4e8f81ce47a271fc493104535a66b486b49c7709d493e4e2b89b214826f3d0db0ca5375e68f85dd1a41362627791869ae3174c44285969acb14a477c4d5789ae4432646d4252871322609e82ea98c3184c8104c2d8cea19dc0834c1b8aa20d442bc4b6589c22d925e2cc3b0c0230f25ddc0b71d1d2ea62f8854f25cd2dfe0e3831496cb500c2658e2b0382031a5b0cc9109ae325a5acc6ab0b2503860fb80e0922b06e41d948e7836a1dd2452d31d283a35c23b5c41906790d661018c4a866b1ab49cd41ed83f64d5a0aac1dd229903860f680e108c20554966859900aa0cd40f9812b0876385c33a932121ed0cd60aa80e108c20d6419a8cb286b34b342f880550b32361c1ae8d95235a0c4c01581d306220a042ca43358d5217c40f992cd00aa15342cc835d066a1154810859308b6184c30a81c50a22084436582ad856648520aac0e108c207b42f88155025644ac21d867b1b0e0d647ce8003122a11ac488415581c21dac0e88d25285a04744f58ba90d3649243c487850ee644045e284eb1d4604bc0aa82ac8ed707440708d25178e206c3c7945318351d563088c290cb11d4611282488e8b4fac2338473186503862f880e116fe361c1898d9b1c0e0a7435bc7550ea21d12070c0e10d6e0d660f6812b1c2e1dac39d835903e64d5c0b7919c8ed71cec21f841522251cee1a88413087d1ade47393e91f3a000c1848e8713d622ba333c5e117f5198630685d28cbf199c37542bf86261b920e7c5e1189903860e781ed16fe17c439d80e1259a166415f44ad8d523a9215fc1fb0a9a3e749b1850722b20cd48dc835d00562cd48ab86cb280613ac5b282bf05660af41889072857f484c3b5831121ca1a3471f93ec81c3038439d81cf1f3a07b45bf85f1057e15e419a86810ce615442a981fb26ea12b46c484cb010600ca256cea7114a31448ab83091a1a045455281ab051a03f4192845b0f0a35948808d56857f2dfc0e7873b114a141c9b181ed0be251ac35b84ad0d961b9432682bf18a20b0418481ab02ea2ffca2993bf0f0e19843bc82fa895b141c9b18c5122ae0c246868115154a06ac1468175064a1e1c3e187ef27f2340c32f84ac8d6f3a9c4f58b6081c32dfc0e7873b114a3e740f685f126c6141c8ac8b590aea0cd42b791570d96500c26584eb03822d945dd830901c2507c98483111c7e1adc5e240e189d60a146a58dd701c24cbc289842d26122e3a5ddcc8d18c232245ee91b70d160c148884b6589463a9c9848b61857a0c448728e29277d2d668ac80870666444a452caff16862d6458a8b6516c21a2c26b83030d2e1804374883326c61fba39dc1cf1f3a07b45bf85f10d92153c372873b0af218e40f994370ba6021c82d82328e7707ec1ae8333286d192611194588a0f33a426b8d0c85b33e5411942bfa062411c11f8f58839f2dfc0f6864924be073c0f981fb0d72206c3c7942305b21cec34182b7057e385c28381aa8e7704742f881cf066a2dfc0f68ea70c92497c0fd81f30d72206c3c7942305b251ac70b81ab0a0e456407e8579261e507c8348f7121b2379c81e90e31fc24374865826300be0f240d98e3a8a0f06d43ba88a509d6507c39d85070bee0bb432b42d98be246e42a89374839f04745bf81ed039e166492f8e17035606d44f581f303f61ae440887791c5e13ac16c88a5005e512c8b792cf177522963ba9113083a500a16ccf9b239a180445241cf8b32497c32481ed16fe17c40fd81f328d64dd4012802f05b219f415f82b3057a1b940d583110c72186c0da90730eea128c1d681cf18590b665bf81ed24be07ec0f99375067200bc01280870b3219242f88ea7204a1b2c1d686e50c7210dc08e84c702fe15b4365868528d60b0c95d80b120ae0b64a2452bb898e05fc95d5025a46e0314061831520494dd61dd83b71b12451297ec08728c9497e2a785f124be4b9e8dc9436a577073c063525f8a9e17c40f686c90dca18e42e980851a2e2dfc0f98233017a416e062905b076a00bc8abc11d0391416e6c4905b22254096839877525753a9e0b7924c9bcf) (ReplayFast.packedGroup 6 0x3bfc0d98f0f0896542407582752a161d0c016807d00fe540c7824013800a3bfc0d98f0f0896542407594ff00263c6c3a1802d0631004ea7f80051dfe06cc787844b2a121604a718012863301f403f8f051e2209eca8040139c96004c1b8406f863201bc78d80051dfe06bc03d8f0f2a1203ac010802729fa09d4a85880b018e03a478983c325161bfc78b82c5104a3c2a405c06f1e36001477f81af00f63c3c02d9509077e0f741ef83d905923c4478b8f130f460cb422594db06d10c6640a8f0b058a0c64405481586323c3c010802729fa20541df83c305a2031a40acf0729fe01bc78d80051dfe06bc03d8f0f2a1203ac91f84430896112478b8f1507be379218cc2db00df081478180051dfe06bc78795090b020f4440a8f851e0e0c64734806f1e153e163b088159e16202c78783d1040a3c0c2c080051dfe06bc03d950901d60b1437f82d79e1e001477f80eb0042009ca7e80c929be031c78983d707aa3c5c40a8f10840b00b4785827d29ce0842037c27304f23c1c78294ff04363e12003c06f000e0812002c2d7000a0b6e78d821585023c2a002c2d7000a1d847834005800a3c0c01680ff020236ac78c8f0905b608542c59444800b0014a718f0e86335384a728f12800b00141e88f0e800b0174a7f831905ae03f4780807b2a12493c8e18f0b04f23c140ed80051e1d0c6616b80c5016203f478095090042009c05081b11e2e3c2c6dc94dd1bea09f478d8e691e0e3c0c10d8f0f16c643141b9852d20a63c4a16bcf0b29fa0c6416b8f089c5b38b478c550b8042009ca7e80c929be031c1ec8f12aa133c2c13091caaa0f16f478252ff85724bfc9944dd387a216041b5480ba9fa0c3a3b0c2731e1509ae1be83d104d606cc7858eff04e6202c2bd8760901709cc1be83d110161d8607294df0552055c3138f15088a14743b0836e9017160478182e112a109ae1e8826b00fa374c405858125363c0a405c07d04d60f4402f94df05921e8c3ec870d06fa202a6e9c05f29be0b243d187d90e1a0df42bd880b9ba6202aa2fc26b28bd537e06994de9b830dd46e051c7a38e01c2a82c5550b9a163aa81cf112a03173411d54ff81a2537aa7ec1b91e1553ee39e87a306dd0b5678482d51e1553e61b68f0c8e4f0e4c39354f7858a0842a7ac44902de3c523a9c3c106560e9a006c00b001a1d4aa79c27d29c23c0a70cc62b1c3153b6221844b29d914b61be837f1e2614b478a54f1831e061290bc337242d53be0ab8f14a9db052477f54eb81a601baa6dc37d06f6536c734476584d6089c3b2860aa9d309bc99354e785aa3c227c2c07d1f0953963d38f18a9c7086c78c8e6929c21e9c78954e1a18a537e73494dd82d63c22a6dcf1502e23c22862c0d504da086c1be8b629de3160419483d106e13b7e7788edf06fa4312778c37506f23bc2a6ccc7b08e23162a6bcb05161611c458a54d5878a1d0aa23c4e1288d534e02a8362a30b032c8c2454186161502a68c6a327d718349f554cf80220da2a66c95103ca1982a65c5551f91532634b93e4a98f144495580c6a98b17ac61486110ca9530e185830313cd469635391a4938f0c2418589c6a8b346e41ad44b5896a5162a60c4db19c54b2e20792ca910f133c443811d1c2d52fe04380851b5d52f62048467085545c65ed917121e9249e3799202910f214426d89269107221ca4e8882a977138c2479132925f24d4268892ea973123c41154b78102021439154b585ee4ee2a59c6cb2963137437254af8bde370aa56d173096152ae33b86810b1949062f29240a573020404292b891c708944714983816e02d418a48d591aa08944c1454189b21502a54c0b7016a0c3a96ac0b9016e021c04292d4a94f00ac00c835ea94b02e405b8621105e1892a51c5fb21fd52862f991bea93f315c26c89fea5b34b6482b5307a60e136426a8c70a6734ce4684549d810a021c6da53e5a7ca514a933c5e30c6144e62609138826b03b409a47ed8bc6499a385c70b0fd9526e14f931ca933151c950403b81a600ea413c5df104d525e34a8d68a92b38ec329530580824c12914d1ed24524d0aa49c5ef292315542e953b38d3e4ecaa47cf4f076d47d617991f4a247448c3bd548d860644523a8c3050ea1522e03382209b3300746cc548983ee0a8a646cc8d006538ee1ef8e3aa55f1a54a4392af178d521e1019158a90b2c3c3dc8b12a31b1ab48c6535d8d964d72a41c4ef26c15206705847325b151fe96184e308fa51f60298438a8f70abc17c46618aaa1982359c3c70d6551e607b80fb098d51de273843ea8eb183471e4e8f810a09ec7474b6387a22d8aa39c0cb00dd51c613d823aa39b1a2c26d87ee8c674734319546f8b7a2472a36c037011551a60788132a8cb03c40be41eb83d608caa2cc3db262951262528186a88b161c3424477889211daa21c32d07920daaa1cc03700d950ae2f285e31639509e1ea936485df006c177479780fa01ec79342ef805e0d7a13bc7970e4107960f282770421004e007801305dd25b62fe87b9052a20dc4b6883aa84709d46f89120a5cf17b4973541f84fe085a8d8c4ed236150761e083eca7731a949dc541ba86200cc08882c28e131024233870882ab0bc415981552295502609284970879500e34886010dcd0cee33f84c709960cec9bf52a7a54e1baa9fcc6cb09c246fa9f9c3db0769)))) (q (q (ReplayFast.packedGroup 6 0x3c1e81b8f5d047e4132782c2f128363c0e09091949e03152c9784b6596ca0ebc0638eff8a12511a3e7c28f0f9d3bc6344868b195108ee2aa855904753ba62eb85d104f6188a74fd4950cb939a629f82ec83cf0ba4175827d03cd398635d86e49caf103c895814f08b5392e15993a49c5b0c4481f466f855e19ba6fec66b05990d1e1e183ec84ef00fc1a38277011937ee2a2866325a6174a10ac2150d7136fe24692a89b7b11ac73b4daf8e7e36ba6d5c2b30d09270e1c983fa8c6f190431b86e483831624a0f418b8316271418189c283170c2418289e4830b06140c581c10989364e09381150e9932ee0298dba81471e6c3878369014601b2637c0ef0e6130ae028804d035503ee07d8f908e17521c38593b297a70acc15693d295a30c1c7308196942b03dc0c549ef883e1074889498d8de61d8a4a8d43106261a1241ec48b08b520962eb881587ba4c52405c47125451f7e016801b03f91f3e2f285fd0fbe259a37bc5eb28ea1bdc33047638d9247423b0c6b5052a49523abc4a10d4e1b12393c6111b7d193615982f1224d190e0a284870c6a0834321841908b5190e178864d0c851bfe2ab858c8c9b014402381728c8700cc08893028c6b0acc178914c8c174ea431845d986160c0c4f7452d89b6285225bc08707b649ea1dfc6750d060ba21d5d4210ba50c6676f83831dd10b8e241912a85b70d4c21e867f22a10b562fb92e685a33a7c407427189f238d2135c30517a508ae27c919a842b206c3c79452840f0894157830505f10816a278175224a43e20c4c33f0ad1061e1848f9a82f3006c08a937880e31a0433982e680df0a0493f400f82f6188c1ee85d6800b3c2c00280b129fa0c52006c52f05ad001e235847118a50016787806f29ba39a400680711e06086c13280051e26001ca7f820706fe003c78a410d87ae3792003c581000d01be1e78f17000a3c4c1eb94dd1cd201bc1b9852d07f901be0028f13001a01c4781826529ba39a410d94ff16c6001e0378f1a800b00340388f0304ca5374734821b29fe53f4862800706fa0f0c78d82070af63c640bc8f05010a09ec06380631dfe001441e810c800b0014785417980e23c0ca6e8e69001a086c13283c329fe0df41038f190af6431478d800703b63c2c1408205000a3bfc6ff8083010e3c04788832d28aa06242db87630f5208ac0bc83aa800b0014a7e8dab035e06cc7808f17197618e431a86e5034212dc0c3420580e23c0c03e83c329ba39a41be800d04ca086ca7f810d80b247c2038d1fd1e150036783800d05a23c3c10294dd1cd23c4ca6f837d078609ac788927124321ebc0388f050c860b52038c22304d63c4478794dd1cd23c4c1be82d11e3253f410a8f03021a09c498580711cae176415485a128de3c6a10ac20529ba39a4938879b244a3c640ed82151e363c2ca2f827324e909ae135876105510b56a7e898d1b7909ae7878f190c7a3c6c78986470c9a36ac37294dd1cd253a4782826b1e2e0f0ca6f8205096a38e478642d19e1e081478c94dd1cd2031410a8e0105523c6c789862705a23c441ed8f1704d653a478242d1a9ba39a41be94df24e248643d7941c840b08147818f19042a3c6c2c08f0e853f0e1c28e8dfb29d5085631e93f0840b15ec10a41e783ce084a009c3c306ea30aa003cf0f1e06099402f94df077e02cc00294fd29c23c6c1ee83df1e223c5c03f832d29b6004c92787d9243a470c38692191e320da4a768445058a3c5400383971cd1004e0d98eff29ba004c73482052639085616a89508313086ca7f8ad080df00347838f191e120f64a7e94dd01ce39a4037821b1e0601c613f8589261501be0c68f1529fe01bc0388f050e1a0624781802184fe00820c6c0e70c760f643934071a9ba39a4038837f1e1d0626a7e8f0b050231ba037d4dd1cd2039c31d83d929fa021413d8e8f077a000c77f8f0f02de3c542248071053e4c74788861f0b9a15eca1394f88043162494a4013888a53ba007c16f1e1100367168f0a800b00bc787806f1e0200141df83cf0792004c78b40058042009ca7e800d1e2e08540c48f1b07be031c168818d042a003478b800f1e1e5374a6d8e69000a08163d1871700e1001678794db03123c6c0068f17000a0f7c0378f01005e4c74009c0131e2106360c48f1b040a3c0c0068f170042009ca6e8e3b1cd2086c7834189842a003478b802100de3c040c48f07031a3c4c00282051e0654247878581004e49f407294db07b6352c1548dfd1e22189c3d087cf049e541c30541899e1e0814781800d1e2e0854010802729ba062473490c51e25085600282051e063c3c16d82151e361604785827304f23c1c78294e329e63ecc78987570f464a3c7788f110a1e3c3216dc2db00de3c040068f1709823c442528005040a3c0c787858125263c2c2de82791e09001678780051dfe53d478442d787b644e213ac3db002713041da400f8042009ca7e80c929be031c1eb8f12801b00b40068f031e1609f4a7b800d1e063c2c13e80051dfe06cc787844b00de3c0408281032a1203ac0168dab1b261cf43d18013247e01f403f800f1e0a3c441b8857b1ce208642e782e30d09004e01682d70af6084a006c00d06323c2a006c0131e0e3c3c13a8f1b0b021d840028eff0366112ca8480eb05ae003491f431980263c1c3b094fd23ad09d60098f07000a) (ReplayFast.packedGroup 6 0x18481f907920da3afc801829505160a5c5b14fcf817a02ec18b90769f9b1bcc1fa86589f9743342a3937c9f83138c2a14fbf8bbe4f127dcc46726953ede09292f69eff01948718fae9efb014c9c748b78d261a5445b45938d0219dc33e86830b264eb4a55476980c21da270ec0551c391afe5ef83e717f912562d48353092a1afc36f86e123cd3cbe2738440968f19cc33a849522092cde24b82da947f2cdc5a38467167501160228074947728fc27c8a3a9d0b020c7424e2381be01d2658ccb109de325a695d0cb21b20dd487040d781ae4622646c07900fe3cba25ec4bd07b651725b3c1772781035e0af80d71efd1bfe146829516cd0e5e344868b1a89023e1e083eb244e023a1c8c48f04ff138c2204229a1ee10fa07fc3351919035e0b5804701fe0b0c3418589072a035c097839100e60e5c11493030eee46a441e94091f1e41cc835927f20da11242138d2a81ff077416182b3042209fca5540d783ba011c03080d71efa05340ac8e23058603fc1598211108a506c060827f0dfe05227bfd30311f13df606b91fd1fb13c8e3558f2185664a02711c8f91a77053498140d781ae23e469d93028697109c020834a9a77077406b9457029a05947e340d7a7ae035a5a7c4451f95162e1858fde86d7021c1568f0481af057c06b433d8d963f3206bc061008e07741c88211016e035c87b940881af0184023859d075216240f294930b0e0e4406b816b03ba084406280b70586506c34192370679035e7e7851703ba084406080b72352011c0f2877702a616242c3858b0af60e541b980610d9634ec19c868512a20af4711832701ae3f14791836b1e423edc7df8b4f1ef93c8e7bf8f231f722d3c7e0436b81aa0f1c1f787af24320dac7e54fcf83ba084406080731a76075a7e6c6850673107c19c4ef3907a10647794d3b808e1ddc0a985890b4601cc1148397072a05aca0381d10d0620f47e68fc31fa634ec7e74339883a00ca156c33905590e461c893e6a49f28745168a1f10f6493aa03c16b23c54ffe185882a826f0f44a7d813695ab2b545318291151d37be01e8deea7e30f7c28a4d3b8c5634ea1f7c3c70c560fba9f3d3d7235205ac83b53d782be4c0a9aacee5018a4d52985c54f26163ba26a8c3f527cd34ee69d8d8b1ad6118c6a8422783b609a411353d38bde157411785d2a38f471c09953b39456136468553a9888e42129d2c0cb16c54e5605780c308052c6e2398471163514260c1850923e54e3620b8458a70b33a426d8a2c8a030ebc2804e19878e3862280c4dd0a0213225a7c03d019a08fc0778191169d4d7e03e826324394d5607484029e8f01f403c8f469b9344646e4931ca5e317d42d392f103e24be295acd150bce2cd26f9cdf327f9463e91d92b527f9209e344882685f71de43e182fb0cda441a8b9d1731bb515ae2b58810832f463c0cb518981be0a7287dd0fb23114d361f38540a68f0f741da51d78f921f1c3c0883923ad4cae0019287115d3f6e18a82731fb54bc69788578a653177c73e41078d0219fc0a38106a643088c330530b8c3238f2978c1f91ed94b760f8938ca47f0efc13e88be879701ec25483cb01510f361e6923ea5a7103c8fc456b8f6a15aa956c4d91055475e32f91d6a5272fd426c89e8a51f4404942528b8d02079a93fd071207e18ac83c4a05a93e136c26b8a04a4f72fbc2388bf4a46b33942ee8ce69d3b1a0415d938c9c4f2a7c2f18aa298ff3a7463f479d8b9e1a1222bc41723e6389c22b42198f3a086413f92e688b719dc22d42d385a60c420c2c1850995113620684f90899486e27790f8a3ab0f9c67c51bd8226048c01951bb8bca4e12780c6971e0120f6354883c8ebf0f543af518989ae46f288ec69922391d462f08750a04717ac811513d805a486a88cc3c926bd12462718490a1a3125c868475785ea1d5a6e0c3c31b811bfe35486fe9e27094c8c44e8f8b3e534235bd1df0d6d399606594389cb300dca394e4387ba390a712c4452699383603293209c0b11fc89e4a15833a28526f4c5ed1bd1378e2f594748f2f01e43cb4a61881e51fa0dec1bd2375235636481b901ce1b2c1408e05246a36547898e590106378c88c8e650952475471280810db63a3c12f8a6111aa383293ac0dd1c8d49c638d8654a04b0184812525589a24f5a927c68b25b948e62f59434a44b4d649ff521b8036512a8f8c11f280d23662f288d89f5b139c7d651d786060bea3aac5eb0ea9462e26992ac99730ae49944cb1996213c465c51338a3a41c285fc0d91c8d42f6028918aa10b06bca344ee7847e51b276fc33306bd3b760df921a9db709ec2e68236917f19d445f431986323b7c1bf837b06ee3b7218cc3191db60e141c08ee69db742f41c38eda86330c6485f4e57a6aa4212171c12505c5120624b913283d3120472b81e89ee313c47b84e0f8be6383a8e8c4f11e1d470e35083670a8e080c2c2514d89e248aa202c4051ced44e63518ebd263e264e13f8992a24f04bc22f51258822497a871c5f71de943460918355087940de34c925326561baa248c49108753ece1a684389f2713540bb93949f2348e435a4f85891e438a7aec6a91f253c6e3548f19881e115278bc33f25d53c567868f889e270f640374f1186163be2787d1871e1b4cac9f6431986324342785c5a3268d3c26365841124da365a6afc5e51abd)) (q (ReplayFast.packedGroup 6 0x27ec1868b0090ab179c2f18b20909f0c0c18389fa909b136c508483f9cfe330a3f6c5e70bbe2c7a3b4c5551ae114b6269852c8ec346449d79396854f00b49d840db9852036c153473f995e4f7c667470580060ce49cd80328c63000c39f445b84460b521f4c12523050c962f58658824f000c093943286471bcc841431784da4e92168d087201a160484e42a58d06116a05fc393202102f62f785d281770a5493340ad89ba2632032c4df22bd018e3c7917680c31bcc96b402582ea5142011c4a50769005e2f786e48007009417880250006005c01182f71241008e00b80611c42000c01188af0d2a1ad440888170fba1d6c0fb8917050a000c43980ad29d243ac9a189190cc2246a030c003002e22bc030800310e623bc9f4828d06121a5493040618006005c4398023115e1a5435880610d6a20443ee8779000623bc0fb89170b624d0c48d86611dfa2322030c0bd017601940308317202d008e00b8003123e23bc0018017115e21cc963829510361e3c92988c8802f00944588063002e008c34a82c103ee02fc15283530e090a96477806510ee256c45082a50ec217947c888b50bee0a2e2ce8590817f2cdc4914023802e018c01180bf0b4e18c44ae402380c6009419280171162009424b86310b3a16a44d0832305820fa200bc02505ee251c00b802303fa0094160806311620a2c49185f31b2a125c8c183e9124e258c168440588d61012168c69505a21ad2145c8b1004a0b04145870512860cfc34a87ed126d1c169ad839122690a2e458869511de005c01181fd047a018c032806112a621dc4ad85e3258e0a543f6828b1f22442c407881b0c660cfc2fb854522021e3c1f18faf073612748c3925311ad18c6030849725dd10ae34a8c168647009417b832311150c9617b895c854b23d44504063864a0744458863100c6009434a893108e243a440c87d709ae108c0b7852707c60a92031c063128623bc14a88748647009447782f7109a269a031c32500c6074474b893080c702fc4588325064623bc0318975131213ac215932e864723bc34a81d1126211c4874881b0f1e0c8a215c30311bd0c96458806308561da441f83250e0a219c42a848b13124c3c2758f7f1dee218a382c6950d6a23bc1858704864b20fc47787691162119c5ed881b0f1e213c1858324907f1da4477842b107e211e1858298907f20fc14a88668ed310ac45880250ed20bdc423486b814201b2423c02511de21ac185888902de211c445c975017a02b4032806311160aa41018fbb1ffe11248004889934e23bc426c2951115211e4778063131213ac9434769804a1da417b89a08ed344d48d08946885722c4318842b0ed223bc2308e868ed31da41fa91348ed3108c1524631817e251a21bc81b0f1e4fb2152c0610742169c9f7429789b63ee205fc2f7004b0a5c47780bf054a10dc0128931129a36f440d878f28a6233a012c2a5004a02ec056848b0ed204740eb4437804a02ec05684970ed2047c0eb42a5854a02fe14b8025017e257424b81250ed10a5e05f8947052e24c4152c025093a1da4152811d085723bc1858303108d0a9614c88ee852f0a5c28b89eb22690a5e23888ef004a0a5c15288b721d2206c3c7945311a10a9623884d700c6122c4c4876909d6042487642978812135c2388e7710221ed4215934b008220643eb84430a2e02ec0568063054a149c14b803b0e1e47140eb818f1b9e042c07680ef1e3a067c7da42a5916e478214bc06300c23a442258ec28517255c450910f03ee254a02bc12b25c251da012d331004a02fc7ce800311de22bc02b81d1109a0c2c74384610515015e05f8f9d0d2a009473a80bb015a018c49881d723c213ac08e924d0ed21a0c33b82a4804b009419f80bf1f3a000c14b88af024a1da4230849309062f6c498891100ae206420887d72362244a14bc025067e019403188bf00ae124c8fc4057817602b414b4025817602b40328063004a22fc31880bf004a018c7ce80611cea015c21b817280af39d4477800308c227ac42691350616136c243831f00ae2442318c1251c7e27ac0eb4437a35a018c03288bf0006365408e9309109a244426d9156804b000c0128917086e018c0308173023a000c457806300c205cc09280bf1f3a1a54477884d061618c47c6828b85164914275932a8c63000c439828d03ee226221bc003017e3e74457869508c243a44079101086e124c2418931248e244221bc0bf1f3a000c457869508c243a440887b51cea10dc251891103a24d2c26d884c886f02fc7ce8003115e1a54477846121d2206c3c788190fae02f405d806500c2121c498831709ae440c293906d1d7e400c8628322804b000c45780bf1f3a23bc01284610006505c46440258ac2009473a8437235e000c488806320da3f1c2249072886f02fc7ce8483086e4912012c0bd0176009400b842306c20c5c83542978636075a145c28b08e611b44a6428b9222119c48740bfa64602f405d8fcf11120c5c46080bf0b3e000c0328919241a21ca05fc0bf118222244778003123e245c2f1828b1f1220dc38393f50c610a2e03285f70bfa17ec48c94cb123502fe05e80bb062e3f3c47780bf015a169488882a9052e188c001828a9183419c444c8ef1f9e168c2d580bd01760c5c14b80bf0c4602b4154837305150a5e03288c1133e4834444428b80ca) (q (ReplayFast.packedGroup 6 0x31ea926cc53239a2802922ce5f235133366268ccd166148ce51484d519fd489e99e8d08a42f0d541a6897510e652e2906d047099e24bc900c4390882104c4ba4a37946e0c2c62f51ff98920c2c5124c3789ce30da779cef3152d4366095947703f643628fcc6012205479e4d18e51132d3e4e20684f91f253c6e23f8f1aa3c34fdc34251bd99ae2892896c4172259465e43d919709aa33728d7d1af136146c62688a22a35f135454d51ada982289a8d4ca2909b633928cbc6d5249d427684e8ce69c770c1c71d512d89163dea80dc54d26ee43b27d9c4e7025632bc1aa81ef1f4321cc24b843b092e3ecc4ba4d599f423562694c47108d634a27c1d01b1f05423e8968ce09cff423c73f42b78d020ad415b9083916a454261bc12b27992ef661b8d04961b27445868a069357420c4d783091355274e5de89d3061228225dec30b061a2c3a5d2cbbd08e22e928b5d13d10e92da65cb84d71721050e0a1883c824f049c46482c2838f071c0e1845c95af2da4184830315ad2da65b4830515b1459e4ef84d9172d457e62084db13f944fe36a928ca26b2a7426c89b0a25b136c5124c5d98ba2c12864cbdb10361e3c88190c9063931765e6820718b9444e5e58207189944460929232a20b2e4426d89dea1ef2a5c26d89b0a1db1aa498f49378b2604fc49b4c85990a178458750e381b2097a870c4e305c543660f98872a197139c095873b0876105443a50c59dee460a85ecb170bc23272079c6b101e52c763f68b1d0bc2332a84aca2b09aa34026cac4d5172916462c890951b2a0842309c0c50c2608442c84b0d861a2c3266bc4d519f52c8685e8cd70bc22c8285ec5dd0bca2c7a84ec4db1455420e186830b14a5419e32a87770b21406e181830915ed400611291709fff21cc21c4fd98bca2cba7bfcf7f1a0d3f4e67384d71a1531964398c649f9f00bc4a84fbb83e607ec439940892bb17d44ae4e0981623822310c20f0c413ee61ec859498cb25d471f4c5788e2119c67643aba53e0eaa307c35326b505a6307931482cb05a40b2839e980b05041724c01980211ac6024007800e31942338c569f6b4dc4238937a9467406c5194fad9a0e1b449768a269f3b4e9c8cb4d57a0c2097a55acd5715693e6e0f989508aa7154c4ba4f958166030c0eb4f91a2ce03e24e8c309061627427c1cb0d060a2f527bfc4d719c5328e24b91831946411a634cc7d08d631a20c5c18b1ca62bae183830d15d53df6018801f03f935666ac8d6c9edb1db41ed8ef69e3b052c1724eff882e3bfa782d33319893bde20884df030a03dc2654ef389ae2a7276ec0af27553a7e2f5860d0ca53a7636584110d091ade38d86b69d2321cc48b4e8587e20fdc0634e7fa7b234da73bc30915e939d69de82c29ca70c2c0c54e4ba8fa10ea530c6e30dc2195223eca6108fa0d7c9694e49838e031a71ac109260534b61469252994b13545b34ca3869a25d2644c4db09a6290215dc2bb191108361068b58822f045c0014c3789ae33825f2c3391241207e40f930297c73e24911831c97c30c2c8e64419883224da4f7cc95142121364268c9085f70c1c6c484ef02ee0bec41948e981e63282473c4eb11cb103c961847d1a5903ce079884f053230ba41fd25721090d161828f9a86830ec42e840f381e607441a08299186e50548bd8c32868307441a080f3060630dc095941511ce120c619434181e607445f2941522f62f8a079cb850d2a2f7c0e8883f01e60d046928c371c6a43a4a0a84eb09de20446198c350ef2138496791f286830d046539415194638bc27584ef233e32940ba84e123e50d067438471192d03ce15786950da61b545f0830311d223946928c371c6a43a4958941509d613bc27b8811101e30cc61a87790f6a1dbc27091f301e60b340ba830103b604cc39b916b06820d1241fcca913de30e441f8e8692e313bc4b84e3b82ee13549594e2183ca16426fac4dd09fe115a098c1310ef514b62968df514253336148831c97c32f841818c3090ab2154a158ccc9beb136c26a8ca49b73185c30c80c69b5f1a249504d9581620ff26c9c4d9182d35c61788d70992b135464a4d71824a4652661ca1109b2325a657c43f17cf105420981f517a707bc019484fa986213c5e44b65816244b25b1c01d0465239e27391830876110420a841311ce3df41af49ef97ce0c0c61c47e58cfe165a114c967051a1f92001c0030451269e0018e84867b000c19e433980060ce207fc00301fd0dae001836a9343000c779499f800642f24bac0032379258e00192f092bb000c96e495b80063a724abc00316c9254e0018edc92a3000c782494d80063a7a4a3c0031b5d190e00186429287000c4f744b7800612da07dc00301f51d36001874c926f000c9ea49318006364a491c00312a124860018bd28e4f000c393491f8006480248dc003242d2466001937480df000c0374917800650fa489c0031ed9244600194c6921f000c8ff48f580063e52477c0032835237e0018e3a91af000c7c148d180064bf20f6c00303d9233e0018e4a9193000ca1848c18006509245bc0031f5922d600192f89163000c98048af800649f2450c0031be922660018e4883a7000c0e9488b8006394a444c0031b7121de001913e903f000c40f48758006444a063c003018d00ce001803290e7000c87b48678bbe178c66b4863938e) (ReplayFast.packedGroup 6 0x102616386951d360592163c1170c2a24ec16384090902136c34a86b510361e3c4118e8b22ee26f2411ce8b13ad120649d840909023a2c5d34409858e208c30a840909021bcc26786d10d6227468cb86cb25ad0b1e49d8615022e0b1c99d89d0858f208c49d86150812120408b8a090d2a1ad440787bb102e1f9c40887b5110e27442f090bd164e456c163833f259a2cba4e8c6951ca6305a443d37b1b2a305a30ac1d1081110de21b86b48813120408b86951046185483181f70316102460b46159046120434a81170d6a206c3c7893b13a210242ddc42b24ce3bcc64686150d2a1ad440887790d62221c07085a7062207ec864891321720e248a844098d2a1ad440886870bc24dec5938aef081245c42dd866e93a324ec08b86d30daa2bcc18483030d2a1ad44079101248e2bd249dc1f71045048e78081229047045c33dcf01282e2fda30acbb71fa5120608b84810d2a0494271849308820cfc90f8e3f082a104c1c884e3088221d42ba94a921710e460928e3f0d0619ec33a84e3092611047db81d1237a24ec30a839120f5185668889d1182d120608b86950c2a208c63481f70902305c497c5e10b23505c57744818d2a1ad430a882318d204940fb881b0f1e133c2408591199a4eca309d2bd125d16467d68599220607cc2fb86130b21208e02b816f1bb9185630a92810d2a1ad440791011e024a0c60b905d248e33ba30ac695022e442409181170d2a4424677941709ce4b2409286950d6a203c8808caf067e487c9238c1c889f4914215436799be11ac66d4211842211d42368cec8423324c2358c96840b034c03641659a0a11ac677412397ee400459641178d2a045c0918165040a084435a881103ee2c4c1b3844f15d64732227cc5f160a528c5414367941a2d244d7429789a6280a108c49309c60494411873b082a23cc43a42058d2a2e24091816514121d1487488110ef217c4379811706ce4b342cc9067067e07cc0fb861504224c7c33a8c5d040a27c458342058f6a1be43bc934b052e133c4e289e5040a280a1b3c6950e8a43a440b87e7102228140fb8367160e178422743678d2a43a440787bb102e1f9c1b384db179e4a8c43182c713a52f3e2f08c85058e2c02504c1f714112e260b285f10246124c5c3c125104619ec4934a098be21bcc1fa85a7183e43c48b64a05935e152c50447e39176305a091c123022e1a5450287e286cf30c462d8367150528169378a0518d22e1a502c1f724491f8e34a812317122f3c87488110fba1f8c6198c671c16314a3f1c117179e281434a8123171243a440787bb10221ed43f18b870bbe31fc61c8c5922b613c48f4837522c52f3e34a8123022e04947df9281179d3efe9838065067e487c9274bcfa0be2e1a091c165022e048c5e74c6983ee062a5e7ca050d2a07dc9128bce8247059408b8695222207dc091930716262f3e0c58c1682cb1a540b2440589e21012438cfbf1021059635a88110fba4d0c62441238b4e125c1a98b3721b647940918165022623e484d8913202231a4101887093e3081c5e7411783a2045a1c8c39103de485a3f1c7450fc63122135c26b1615045e08b8c468fc731043f18c2e822f045c003869521d2203c4f88c4298f752f462141178d2a045c5c4905725b5045e63d92d3023e139c39d86950d62045c9519319257a45aa08bd22523f223cc08b52c7882251343b65057a6b60cfc3ee905725c131ee96e8ddd0d2a047c96e8f2f067e4b6497092c718f54b863078c48a5bb125c62392c78d624b4c07092c6a5a73c0462452c78d2a43a440c87d70daa30bc62783e70a4d3c0634a910887cb1b2c26e83e4967f45dc59f4e1d80ae38725a4d4a3138907b61468b4880af015c964835103d9152e1018f0086cf152c10183670b094a862d380e0822f139c070896306a607c40fc8116980f4994603830308554a3610d903e9c3b04ac70e8056962717842ee8b12a49b0f9c59552258bc22c0a8fcc5dd189d46c6181830915dd452e581913d860a2f2a7d6c695198647e47d64f7786f23b2a163c4090d2a0b1a607c5e115b92bce607942f06062bca6cac30b0612272a227ca0124990b1e2a58f7706ce1614163844e93bf36544ef4afb86160c244e046678cce2bea876d1b114412cee0658b3aa1b30c0c8c74def819e37ba1f7c0d507dd113634c844c9dcf032c77350cba592436270cc59d21d9377696490ca99474af46514b478b522d1a646c02f2279308603d8c8c872f1a1c1cb4825904a174a321c6a90c851c2e34f870a83d31a940f4480b89ae202a14fc0d3053d2f361338e18967700fc6ee44fd836213f24abc41712ad2c6e159914a946728cca164b1998424892519cb19163611d459d4a2f946611c42358a2e8fc71b54a4086650fc52bc65788b05060a2f32578c30906062bc24eec9dd061a2b62500cb07061a28025ecd28716220c145ec528786120c0c57d4a0b960a0c344ff49d593aa2c441868a0a93ab0c2418589d4a50349f45e5830713f949fe33a87e4a4fb0c2c18189e8a3df17cc4934f6d8d521a042cb4ef79dee0edc06191ef1ed9499e8b7942ea0f707d483d5245a48a42725c3d2a308562e1a92bd2171b99444e1a18b90a19343248898b029817062402b4ba798be2e9c6a68b412002302a666ce8b199927864f084db09a6278a4f0cba109aa2782927ca0709b2)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x356a4a7ce731a7124ee0b182c2925f3b1c1bc90868dfb359c3db8d4c8ac71a2c37e87e10686158c33490d28b7b40b483790770b7a162483c48cd89c6354422048bb93921354594488797e613544f4483f988a13544fe480b936e134c4d9466793fe135462a4493991234bc26a8a34889f4af443084d512f510ae20892c70666132a14bc4d5144506264dc84d51571045e90a874d122d01960328117173501960328297022e0744882806503a2045c0c48227092506260fb8188853f0f1414f42978312019408b81d1089e07dc7db8c0f13be39f20c4c11700ca062414b910503a2019214bcfb703a2277a120c30316dd019608b80650856133c5b491670482184c08f8296885710ac032811703ee124e6078e7c885710ac032444f83ee089a215c11703ee2b5a032c11703122da48b3917b023e2e4c349824123060194230833f25b22e62120d369172d089e57d89dc8313089c08b81891cf9089e08b8b7506062db20c4c5df1731045e1208189022e07448d48fb72465062608b8189244e089c08b818913aa1a546b48189022e089c58881cf1175062608b8189023a09042678e17104e4ce414bc73b22d50906113811717b20a5c34a86b510361e3c40887790856199c87a831d04822cc214bc227022e2f6434a8b11039e305a0c4c227022e202c44389d50312292414b84db09aa35047db8d74852f34442154189844e045c443880b0d2a0a5c35a88110fba344446684cf031220fc26d844e8313049424981890881233608b8227110e22ee4ea842a910f0744405c297044e045c40589d5292d202e34a82970d6a206c3c78227022e202c9248b5a9017089c08b880b052d20fe34a86b510361e3c59f8aac90174a1c34a8d111016305c413cce509ae3422405cd11250e1a5435a88110fba302c21593390b7710448f8444f8d2a045c35a881b0f1e514c4fa4437810a02044664227852e045c1138a290d2a10da113c1d1089e45ec2218117052e1a5435a8811101e1dbc3bc823d1a1233942388bfb055e514487a9159256220fc113444f8d2a1ad44079101022e0b6e684924719e50a5e08b8c4c82cb11c4743412389b60a5a08bc11702460b6c0b281d1089e4cec34a85bb182d12062ce901a85b7048c08b90e102ca121c34a81d11bea0b6c35a881b0f1e12040c5880b10f62a5c8bb8b24901717c434a86b510361e3c40791010de610ac2f08f89063a17dc3008285165e166432a44818d2a1ad440887dd1a22394c215934323790b6e08b812302ca07442dd90e122be12020b2c1f70d2a1ad44079101022e048c0b2887f05b6113c215938b13ed113e870924482cb1a540b286b510361e3c09183e503a2202c43d927d089d202e08b812303a21bcc2f990e124ca22ec21584cf0dca19ee188831282cb07dc2dd81650cf60b6c8af467ba0be10aa2ddd28105b7074409141658246438408b4123822e048c0b282db031616ec7da9063085516ee2dd847526e210ac26782e28b77049417184cf0856344470290bc8903489421542db82ca048c08b869522f60b6c35a88110ef216ec2408b2a8b771a5435a88110ef211c45928481929e49ea16dc123022e45ec240426b95e211c4108c26b060639da0b2c123022e059410882db0b76418c21585df0cf607dc682467b88e207dc93245bb8d2a1ad440d878f03ee0b8c267844f901610aa16dc21102ca045c091869524de1204230812503ee44ec19f82db18fe305a16dc82705b508460b28123022e1a54108830b089e288c23888ba8423084434a88bb089f1184092913b067e07dc90f91fe85b7118423a8c1723f231244798c2f12c6044c16d4165822e048c8bd85bb0cf607dc34a86b510221f74227888702ca3412443d3431a6d113e238844e8cf707dc2dd830317ea048c23885bb0daa1a5408b917b1d36301a2ddc123022e45ec0fb93d129b11206620821188e2311a091c1170d2a08445ed881b0f1e1204091818b0b76418c95185e127da27222ddcbdb10321f5c34a8483024a0b8c89d86e30dc2133c33d92a326e24cec7c685270aea41f2091c48104222f6c40d878f022e45ec09191b10b760844240892e90174fb4819467b97b6206c3c78f0127da2892240c1f70cf60842227d26519be44fc215440986062fda108c69508124894108926f03164a8a108c409244a045c34a917b089e0844620444fa29610260fb92d2858f310437c8c448423202c62341658bbe3a0a08bc2c7022e10240b2821103a2120422785e126f6119c593444f822e0b1c204821103a2059424088230d62113c21586f3099e2742411c30b0612365423389cc8903118409291832976208c24085e1217a11b4593482386160c244e3846d1399120621589ef08da0e4650f84d519d5084620482c70d2a045c35a88110ef2084451f894f18ae3002108c16508120b1c2308695024a3774634821103e60d4c59b920d2676305a0b2c409058e118434a81170d6a2044688816507220744240888727a2423a240cbe113c90e46092839109c64b8a0b2cd110d2a49ac0b2440983ee0b1c34a8117090221fc20488231276113c18589bd13cb119c50f49bd8d2a1ad44079101271628da49dd26b0721208e0e8840889030b1c23081170d6217cc20483e503a22e1c24087e38da2465a240c6950d6a20442408467143e2f8430ac5df19dd120634a92650fc5) (ReplayFast.packedGroup 6 0x203c40d91010f1e1ba469b831c997331042398c2e8ad715ac35c4ca3882232e465150018d9227f44f489b1178e206c3c792531a5a0a544e485ef222e28aa612c68718493ffe5e38e7d1036457c87b84d509b61e3c66e8bef24a634b414a8f9f07ca42727f8d45316d93f760928e889f7f4fb44d84f9f964a136c4e44e178ac233e20c2c411030910ae26f842a9a2717b47cf4b478b42344a14bc4d1052d12565a38494975318ec5d44197860e065a46bce1711ad3ed692181ea879706c41e54fad8daa4a22382c4c90e093e7e062930a9ee311c487d4af18d323dc24adc0f726ad0ae615c895a8cc7198c60b45938b262bc2762c3f51d891326041808709911f9636592bd0822245a0f3d2070fc9051e0a381e68bbb17742339234811f033c0474f058bca2c0a77bc5f725211c0e7cf8f04839f073c58141698a9e17b42eb816925cd177638185dd19e51f5633f867925151c0e91a846719e907268629183208e0ccc77b412989ce006c09481c88a271c0c3ea420b8a262dec1ef8658801f082c0074fab8bca2caa7d2c1cd03aa1c9a7c9c13f0d5d3c060b981b70291221e44389de9dfb36e41a04ee98dca074437a4ead8de652ca72fc6350c9a3ab48e549afa39a26ba4eac9d51cbe1ff2771c4730df13b56a4e80649da3179c56e4ecf8bce29523b4c5eb0ed13b1e2f5860d0b420c8a695c223053234aa762c5a11d3d3aee9578adc9d732cc473e4eb7a5ce345c11980c5262938867108aee9d670a348154c89815e4e8a56ace77039201346444825845e209237fc6ff15a92a3652985e1151914a6294863b06313ab605b820b02410cee370833a9d1702ac05b82a9296d307e2f885a7183d3a26241913a9beb0c2c95646ff8dfe323c37f8df484930c241248e83a79645da090c111024200ca73bcc2b26f139ce270818102f1395e0f781f5057a0cf2729c4d7164938862f28bfc9c170c0c8cf4ba5a85e2e9460b4df5851e2c526b1ca2d09aa340a6a2cd631a89365611191709b1f178c5ce4d698bc62ff24e3c1f503de271a69ccff11a71359e0f98d669017202c26a84db154d2bce5798aa281d303a41fe4d679226420a6b2cd0d19d2118c67b4d5b86a650226a8c8731c7d2f661cc839f07aa2f626a6cd4d16692bce2f28a54809f0724027936c93f327e4507830717b92b46058840293bb3aec39fcaf313b9199e26a8ad0887f199c39f435f8cfe156c1af843e93f30c2c18189f88bab174c2ea855b076935362f28d209a8f03e4019435186a225d2443c88721ea20fa01ac337006932d639385d2980b4f8c28a88891809251e01983b1128d0d0650280850c620d040194a0b8bce2722500c119025a00cc19b8cb490471ac4505882308ce2802331c6631735160e2a385829a830f7c77449cb9396136c26a8b389a4f12ac877840b1a4d2e9634886951749013e0278c889397272c26989ce9a6f0a1499b4d2b96ea51ec5e54d138c1a15548104d098bce2caa67cd0511a3d301e2f38b0293b3301c4ec8b1499b733643008cd499a71a24a4c4ccda8a64f943c385f70ef23bf49734c85a35a17f484e4c67990a319a62dc03118b532de0c184c68b8b15742e24cb5825a3ffa5c3ccb7196a2e1a65bd0a51d9e0dfc8544cb5870a0ddc7684ca7a03e329c853837b2149329e1bb83812159171631885c5010a2812646c339098d32260e48099015e1dd2642c30506122f7263fc0c51f49319e57f8303162931767568d4698671b2c9924bd981c610025a4cbd91866363a2e2c17b0c62172c2e280b71691316e2ad8b8898b346c48a54c538b9a08e2411c82313b30c2418589d8987334ac61c90c706f6430a61cc38106ee4352619c5e31a41199e6198c391a89048e0918666913f4adc44f4c3986863452619c34319d1238e47188a8983b439c6504c0f893210ec37086c2941736545054c0b898e13343718d8122ca0eda603c30d0612283a600c5e327c12f662f18d14979f21cc92b4ba789b233e25cdc6891fb92e262f592390ba1061601784df076206125c3ced506f242ba5b7cd0b08e2339a5add2d501fd2d262ad8a05228a188a59fccb7098d2cc659885e50bc62cb2598cd130bce2cca589c1ef03ea049a588d0df194d2bee1a18cde8d6f1adc1894a498aea16c239dc87518361b8c39d45298a5235921c1cafb14920de41c190ac95f7429c767837d21492bd6364855508311d960ed8764895b17ac32e4419895a1064019472981da1ca2579c38306fa4152578c6c90aaa4b2a141c283018d2bae3068e210cc12b5e18991df235641823b4c60d0ed12a0e1868e7c94933b441ba8ed28f331e6454141c183ca07049734a3594923aa23f4ccd30fd1271e46489c6925f142c51a48c5918a24ba55ad093210e0dd483f4aad8cc24b9c2d84a83a10e3eac7634a49a00e0df4805400f801e174a51bd113173128d66589098941309ec1194a058ba61754043863093ff2b1455a8aaa86c315d41b049f7a08641041bc8eb286c34f3c1b049f5860e3e4a4f8ce37043640641bc901c93cb00e401b800493bb3adc1ba8eb88a5314a477149639cae258c9b98ec48f331e64762837b1d851e661bf879893a30fec18c49cd9d96425c1be908a938f25d4161492f925e41fa4dec7830f6525ee34d922892c74d3c1ba8ec08d431a848a6494f929e32d465684631989253e4a78e8908ca)) (q (ReplayFast.packedGroup 6 0xcc46f480870a9e17c42e981df06a10c5e192854f010e17c41fa83f71d0a1c9c65a8db3062e075a192cde9096a1b2419283318c7e4b5a192c0c10a9e17c42e9830183ee49da135c26b05ff27ac032404f89ce460c9ee8f2f082a013a13dc63922d109ae1358d2b04f6155435586c91b5509ee3558555297e183420887690aaa1b249e980931d2109ae57585610aaa378c306866103ca168413594bf02de04ac2738e1d03ea0d7a135c4e70b2e19d472584391b3222da098c5a10dee1aac5754129864a088c19887d1062e16842d581d1025213849368c2b02ea27ac1358f8315ee04c4689426b86021a3c13d826b07e22bdc89182fe87e31a3c3358af722160abc768427b860209ec57b866b055e3b4482243019a262ffa13dc6b910222bdc3bc830082530744a3585eb06620c9418b85ab0fa20134028801f0036077c119927914ce2b5409480c1018a09ec37084cf076a144432c8b890726151477789eb07e235642898e7f216d0fc61f892b518ce2e6a289c8a519062d74565938317810fc68b7868f2216317c2f383670a250e7e1f88e52862f0cc43e8804d008e0c941b981df046649e44428a6704f60e7c0b79413062d0e7e19887d1008e01541cf832495ef2bdc684413182620bf2689c3970a0e4ad463386d70f020bf257cc30305312bde5e58af915ee2ef48878f7e95f31b4c80e8bf695ef344c57b910f15f1344e1cb93be9a130e5c5ee8507256a4efc57f433186620c9404281df0b4e51ac6f488b5286e39cc2874331864a169c0ef92790662195a192c1df14ce0c9407081d1064a077c3e88055008e08cc1de89eb070623a218bd0031d7e41b47a9831720f1317e6848d04864b344c62f86ef03be53a4119946b0c220c92689cc5f03a2077c6ea823298bf02c493b4b418c621742582cdb51a2649da569c4d709e2118c905911c8537204440787c322020a6a567c0cd26bd003e94f800f07550d1e1ba8346955f1cd48ec844b079e533c38a42a7854e0782154c0c1055126964d28295051e2c124d2cb41051a317a154c0af0551096e12d82a293371364818496b93ae0a544e24249851a09224aac0c51be1242e32d83b491c71a243458aa8877f30a489443bd816237520f6c29503d906e606383bd03720efa454d24d1665223e1ec862290c30494a5d47099afe0214447890b11522184759444f92d625544cd844f0e11218647189a4889f218426d844f12a9051e8ca805103e6051c4674a638766474c12f48c18b361b023eacaaf159e298ca208ad28d5b363c8ca46798ce61f522a8c3db0a2109ce1398ee4828f19fc33c8551028d0d062778340828f1ab446081470065355e8718d5698a739049a4846b0c524582541d23f15052cde7828c4e8aa717c42d391e5166e306c2a943318662172c629943c9fff1d9c1264ef7a4ee4b9a771c5e50bfa3b8a775c5a90ead3b8e952939c9dbf13c428f92091dd518be2fe862e9d9f07741d54ec58af2015407f448783ba121a738c5ef0762221c3044e538bd61c9c32942c789de0b1c0bb91d69bf31aac330888527d524c649881ef0679363e35386ef219e1b0c0a88d29856634a47904d418bc64d3262bc65b0775307634485e31839158e2f18562983b1a742fe84f11bf12f967298b2a974f3074690436798ae0d9a14bd0ed052e2e9a41ec6cb17c920962f7935b224a497c1aa867f104a21ca00bc6c9002d024e04981288a0b1b242f782ad1c79121ea10929b0cb1071e2438145107a0efc91f8f8b038e141469cc1d5018d34ae36482ad1bc534a68d182ea9973518473882e699471b2c6514c65a926175c30b945c82831aac86b82e70b2e05049074be3868631021afc5f306be1d8c31c93d30ba23b7c0014a83862a0efa51cd10d1efd28de34180fe91db15546dc9020910f35042e847059a5234e2304c4e11a9e1c1217cc5e717350b1e0bb918a8537520c77b92fa843b0cfc2b3418983121364988406380c601942f78561058e1a3c5e38811101e1de4880821d221619ac6fd822325020be49498662843b2f1c408877900ca018c19785f70da608746959492843b178c3698bc7102e1d6c031832f1c5e0f4c11e888709ee0a6454088ed11e22dd462582030c12087414d821e910f15841638b97292e311a031c561058e221c0c5901f0cc6459c9378bc7227e206c0318b2a945749e432a4887936244d452a8ecf15050d062788a38858f019481585ef058e1a3c5e383411022203c40d877922021e3c5158a37221637ec11188869457178c51593ed189d0d0681581ef03ea01941638e8b067213742f78bc710220cbc71787790bee13ac1a084c7005e05d4940900118ca3ffc6c7923b1ad10b1e81580650d921bcc77084cf058e28de9408e7c858f1b4c03286c90bde249c1f286f3178e2044407881b0f6a44043c7832f0bee28dc16383f51d8a2f8c32c8c4b15020a1473642c790361e3c407910110221ed434786d300ca1b242f789270de61ac41ad82c71a6e2f8c29e83110f4e2e1c47442c7985e32e46208343058d28de36986f316ea2e5451b8b8507ea466251bcb91146e3b8a815d02b1662062c331868f20663edc41f88bb25824252819d15f1f3e4b0484e502b80ca407c0c58e7d099e263280fc18b180e4076a4b8ed0919b123c46647dba4224a3c3ed501b9892211c51250199b2a198269bc5db0da6) (q (ReplayFast.packedGroup 6 0x19ae07380df1469056e0ad8fbc8caf49dc7fd4641a30a18e611e823f1db63fea308ce651d51146e34485e30fe9141e151824d85ee40fa0d5c6ef25c9022628386391de60a3404488270c821d4439c878b24a5022628386391de60a3411e9063099e1b4436a89eb16d20c74124878704461d9c3bc824d011219046f994511efe05d433081ab05460c44160903e8a0f184431c851b0a0e1b54a4b8b688a37146c5f2461193d6418a28dd16f0c22146a31fc6a72801146e28d81f71779146e7e9851b099e4aac831863f147119065fa84d717dd18fe353939705660144498451b9de63f4c36a8b690a3613ac9fd86399252311a28dcfd3062244347bf85610a3642ec2d18b6107f60d6c85a90ab07ce2bea28dcfd316d2418c7798311221a3dfc351869b099e4aac91488270bde005c2aa851b106e1ba42fb94930ba207941d895050d7a2c4a28dc6a30da21f8438385690a362bec58885a31cae41da28dc6d109ae146c82c8c408c232f9483184cf2942172633e92048ae31a9c17986c125e646422a1c4e7025632ba0b4c5a702d237a2289c69b12e110b66e18db886c341d4836844520e50ad62ba835a832f17dc379854306c20ad40cb882f2322139442784dd085a30d453f89fb18762f245b98177231d10b6272842d143253244f3442d86160c7c3c291011f124a145c54197856a0d84a1d86f30a8613942fb8c3f1436065c78a8b8e832f1bcca1d82b506c230fc2a184e51436137466082f1232a04240cb8bec856b172430882b528761bcc2a184e50dc617dc32e8c1f0b561684178842d1782320c6c68c230d3e4f92216ca2d1a361a5c2a38b9f085a3c34374442d951e1c2c5ee42b5a8761bcc2a184e5099e1b8c31c82b50de619742d58c1f0a264ae40f7842c8a2727e4161805103fa00a47d28512856b172415a805507350ad637985430dc618e433b8683183e139436e8d97056a15c231cc5c90c2318f41d045c98de6150c27286dd0dc6057c8c4804702d6465416186830cee0ad418890770c7a169c6cb8571a57210b62e48d5686c31bcc7e0837306c246242b8436186e61bcc7e0918903ee07ec21683610a5117267d294708ae30dcc1ad85288a0b111428245139a2a3f7c68f450989e23e9c88e450586ee38943cf87bf08f512e61eb8e48896b1a447e54457910e1312229c1250276303a228c6f121f910c62f2939c88570544a2d43f783ca4b9a1f8c4f919250eee35185ae876f1a8c4604365a5be491a1afc35f0bee0d941978cd486cb0d7c2fb8365065e333a1b2c35f02f617dc64986990a8e0d9477a9349221613e43f685df197e0f946624365867633621afc5b106be0bc4851435f99261a6466d86b510221f741af8cc9268633421afcc930d32336c35a88110fba1fa43008ccb12ce2c7ca0a8e2f198a13e41f28cbe867718042ef87da86631ab42d743258d460c5e2cf857085431bbc32a429f85e6155436486ab232a4f4c28280511a8d098e14a82198bf6200c9c541f989ca263209dc68322f901ce5a8828d1581016e2f8813b1e9e016c1dd83b51bd2031405983dd02d24c9c32b405b8be23d3c09d82a10cae0f742e483b70c1a3b3c2f8813b0542195c2e4935100aa3d3c1ee83b70c1a0d94377808700b607e403984110eda07cc491887512ea1abc2298c2c80e707e402d85f11e9e04ec15086570b920f741db86110c1a0864043935100aa0d741b286ef0dc2250c4918875098e1abc2848451122201cc1d041f98be2021c7a78f9a80b717c47a7805b010e3e6a02dc21902760a841b286e10dde016c07086570be23d3c1ee83b70c1a1b2c2e493510986040c35791b90c36120c22b405b82760a8432b85f11e9e0f741db860d06ca1bbc36585c926a2130c08186af0886086430d87010b6e1b84043862706e621d40758d4f28f2060c07e8727019207dc04e80730916405c0fc829f00b63b5c80a8f67105a40ea02dc05b04c50a7e7e28eb51bb2471a131ce6f1e3e06cc8e3405b80b63de47498fd5007a0a7a02dc05b036604cc8e391fb1da63ac41e28ace83f33d948278fd7216640e485b807904c606cca6a41f183f207c401942ed93ca01b2150c5f11e9e49e436582a1097618dc97383b703ee352a16ec4f1206d0a8615085f11e9e19fc2a7937f0676302a150c13b054219042f88f4f07ba0edc74f935d23721b2c31b84b926a2015404382ed005a248c15b82dd024230b216ec0f505860b7417b8f9285db021c43a42a18be23d3c9a892790276021c32982ed25ce1b8406280b307b610ac26391b9083e257415042ed876e153c5eb4219827617c4379865307ba17249a88ead2629077e2f88eac8277021c2f883d5062e153c6f481df262a0ccc09d83f50de60fe4a2c94c50eda247c0c18874827717c418b8de90666021c7cd808707aa17c418b854f1bd24c5419980550276250c491413b85da0fdc2f883170a9e37a41ea931503be19d410c81f3086219d41c483d5262a021c48c8325098e1b84a628e850276117461686af05822082192c18301fa3a1422e94c50dde1aba10cc77703ba086448c92d10cc21b8465b8e0c85db0f5417641038d0a07840818918862f3604a13934483bf37a402a80870666153c192831716f612f40ef845112450c5e37994c51115077e1ea8de9262a17c42a7831728b2460c6f485f10a9e0c5ca2c86c9096a) (ReplayFast.packedGroup 6 0x4034000871d2432389480283330a1e509c8c192e729a501d6806807907aa021c03a80cd1ffa22848014075888a0f3c02f921d015248642528e250a1e4012034c0011f02145c0c880690a7e4032034c0011f0203bc1e7844509fa1294287900500a738949cc8d76807f36a403640018d22014c80280e5201a004c0008373070a0a22000c03f0002004c07b900f0a66402c0af8ea900d201d207bce1f1fc6039480693a922921c4c1a4803f0265014e072900d007e00048038163201649d479c80532012057c75480c9088a14cc807405382c6402c80380e5201a446c754837f01ca058c805911b1d520ccc043803f24ea3ce48038053201a399438687130e6a1efc0ce842306c621d407a80f71f7a3f8c2249084833b039480680010a2e11dc3484163a00e0394806803f00260dec0b187af0e22372c79c8e650691058e80380e5201a0dec1e1815f1d52000428b80d307d504ce732824280d3039480683871cca1c5c3d880cb0002145c1f583c70782404c80480870c8201a47fe40e582ce3aa48038133201628d41e180e5200a034c01f80010a2e004c7238f391b523992099c53f00010396000851706dd00fe01f83ee81bf3fec7738ffc807f057c01f9005031e00040ce81cb1fc61a440d780df0a6614fc807900d27521cdc3a09465094a12a4287900881bf3aa4065805900f2402c072816301bd039675480cb0e321fe206fc1af0e6a1f645668261058a0c3c801403f807e032c1a4403f800200fc8068167031e3aa46e7853f201500fe3488133007e063c38f9149210a0392022ce6501963692000c11d0026372c000804501be3aa41ca901081bf3ce403c800101be0f541c79005008a0dcc00980591cca032c386871123b240441c9900d200e389480784010c8a193c325863b1ffa404c13383d1243a4c6c0d684430415037e23d80df02a2403206fc47b029a3aa41c7900520120cac000804506e6401c1e480df1e723994047870d088611143c8900f074a0f5c0e2852481bf069406f447ba0120004022837300263ef48088393072a40348038ea9089211ec047807488f70e3c802818f16760fbe0d28f38871f0114000820587164042000d00b02963ef400081638786401a000c163201a0004099c449200d00068038001035e387c7f1400182c64034805804506e60004099870d02be08147544133a3b21cd41b4801102650dbe01d87170f6220721a4c15f1d51090e79c80df8026372a06cc38f202101d66e58f38808b058c022404b8b6a4042022d00d008a01d480282431d520e1402588e9024a011480686351965012e06c812500ea01141219005201a3aa41c28cb30112004c6f5811d03ee18d40258d2514663ce48019241245a327c7fe92cd051a09145d28a9481b301d4802900d04863aa41c2811d03ee218a022c075200a004c06c834901be402c022850b094a3aa401d870d0f221cb480483db28090d2606c8075200a004c22192a90dde44bc80582431d5200ec3868347a3b2370480340e5833a3f8a06cc6b10026403c06c92a90d4a1bbc0728289808a3aa2072d00f201a039428e83fb20150396806844300ea40141c2847b02961ef47de938d0e6a039206cd00d00ea40140af814b1d523ef41c28447192501d60098053200e01d40b1900d0512403c22280d88513058c03a900d200e037c805837b1926112434840df87ae501203ac1630886403403a8ea9200e049475283332012032406f407580a6004c03a40d999260dfc06c424380260112072d085142a3f8a06fcc6b1e71036603a8ea881930dfc047d49b1cc902360ab8fbc80d30f1c1e2901311be403a01bd3c71bed004e32b8037200a02ac0598069016222bc7fe80df1d52004c806866b01ce402c73291850e1a1c5c11e823f0f221ec47fd8829046e404c2db85cd0ea6402201bc0ab016601a405888af1ffa037c754866b230a08f411f8ffb00aa1b02009c0df01b23ce480380690cd602cc0578ea90a5e40440099005011e40246f28511088612946e44013815602cc05888af1ffa039c80583c3006e1184275866b01920ca40468e5901ca1c7439092190f2a1ec46e0801306921acc1f6869d0b0627b493940e5815602cc05888af1ffa039c80580c910120a3c1a387af243237942218dc0811b00dc387871724621e4c3d88809011a0d241f683eb0486266a047c33301c901a6047900700d2403a072c575071e309a034c3ef201202bc05880b301ce402c44c8f3900f2037c754805901ca3ff43358069047a08fc7fd8edb202613dc5e64069815e02c405980e72016226479c80df1d5200dc02c80e51ffa147480683c50cd60324404871d0e42486438887b10d3e39641f68627051201a42798dc106de40142bd8575071e16ba1f7c0e7201603947fe80af016202cc44c8f3901be3aa41e2866b065a0fbc404871d0e3248643c8931d09da0e921f7c0e7201619ac06480b1047a08fc7fd82370b6e0e9c3d487910e221eac72c828f07d9023e80780d91e72037c07283ef011e40221f7c0df1d5203947fe83ef01ce402c1e2866b01920fac3d692310c722022348c14b1f790fbe80983ef0d211846252931487df039c805866b07de1ebc38880df0c211b063e8857520211a7ea088e588caf036479c408f9d5200dc7fe80e7201619ac058808f047a08fc32b469181ca3ff233ec16d1d51)))) (q (q (ReplayFast.packedGroup 6 0x4ed463c40018026054c00990071d5200041bf80cc800300047c080390036063c00a80092012401c196808f01463ce48e2819f0089006e00a8013200e002480480011f02006c80581531d5228d401c80d301b1006e00a801300124024803832d00023e040a98ea902ae00e480680c906fe3ce405192750f264c148024015802606dc803844300364034222900f0092010c803801b201a004c0a98ea906fe00047c08039036e110c00490090792034c01f806d08c61c3c8e28015029203ac0874015a00e006c8068013002a01240a98ea906fe00047c0803901a601b4386870f24621e44222900f088600ec802813d007a004c0db9007001240240008f811bde3f8ca2491188093401c00d900d088a403c009800920120f2428b853320160dec03a803f80023e0401c80d3007d00f685f8f388037055c00940158026055c00a84430002012400d803d1e0101262218013036e00f40a4802d004e00bc093403d8002465200ac1530027401c7de8015002611240b6900c803f06d48e74013801240248038fbd003e4c741b9801500260a7200fc0011f0203b40049009065a0f24009879b0f3e37148a483a7026a1c5484282c5201e3f8c80180831112393440040159f7a401c004900900023e047548039007a005400f931c802b00f40008f811d5200e47de80ed00124024803832d0792017c03f8373146a0dfc8069011031a404c024900f03661c5400a87370e7a07646e287a3074e0dc42db88010c061d0c06880cb1ffa3ce412882348093004c008403d9d523ef4803844308961124807900d037614bc01e8b7b146900f629781bb00023e0401c80092012401c19683c9021a402c069806d0e1a1c5c8ec87910f62510c88c83a7007a0fb2021cb7b201500ee0dd800920120f2401d80d30e1a1c5c71c87910f621d4c396941d007b17e4252850d2025007e3cf87a322921c5c4359462802314cc829400d8b3e06aa004c01f017e402c803801f011a0f0c00f800d007a002480280111d5200ec38687350e22034c02c80130e2a403c29782d7096e3f8c130807b035e487201ec0011f0203b4046401182da007a006c009200a007c006870d007619f2006c44300120d1c8024009803e00047c080491e720024803803d2016004406781911fc605b47548a3505da1c340ab8fbd155e0034807403d803e0f541c48e68803f00f479c804b0086004c04b801f201e403480380011f0201a47f180ef007a3ce40c7805300924012025c01f201e00f479c83a31d52012c06882591ff9007e1ed80011f0201a47f180ef007a3ce4806801300d64014026809b01322ebc0c7801f1d5235dc63783b50e5e02842528da6809b00f479c804d00d640141ed80011f0201a47f180ef007a3ce48068013012e063c6bb872f0afe069c0379237094a05f405081af0e623ef403ac1531d5101be2f784bd07b6021c0008013002e12dc0dd8535045a400c44485d3140a175459f8107062101ae01e80491e7101a6009803d1e72418401e819f1e7100f6806808700023e0401e8ea90196401c1bf8e6500d23f8c0c88c6f0152004403a900480d300f4754900d200e0dfc73287130f7e1c3c3c9870d23b20e8c034900f00023e04260806b0a1e1cac8028443084e0ca498d836d08f20d2c1e884b480d70e8c01e8069201e1304754900d200e0dfc1ed80cb201600440c7930d228e01bc7de403da01a0004803803d200a022c805837b00d500f6803900d02a63ef41bb9007065200047c08427007a112406f931b014e1ca206fc427007a4cfc3cd406ba00e40340008f8120160044067818f03223f8c0a98fbd00de186c807851d00d501be28b806b201e1304217802f27e501ae1e18aaf1b2101a675480cb00974024806804b201614747548387078a00047c08039007d012e0008f811d5200e400983d500960ff41b9806d0e1a4764102806f2019012e80680011f023aa401c806900d61c348ec804b00df0394802404b87aa0004199850f284e460c03783f500964d64a2c854f06b501be009875f202101a61ea8ea90002004c07b850f2306037c3af941304b2401c79c806f00d23f8a07bd00d00023e0401c9005070a01b438691d901cb389480340df86660fd4025935928b215bc1ad40d9a93601b2025c38b002637b42ba804b07e61bcc32280d90dc9012e2ba805500020e2c1ad94a71b3221cc248804a81b30ff4271835a808b368c7f14011808a0044009897d202103360ab900c8023402c0008f81007a40146e78df71d521c74399801107020332008d00b200a37dc38e87331b9e3aa40008f81007a0044066d00d021600047c080ed02b500466fb871d0e66033c2138d77002209da022c0011f0200f47548a35008901260098e47010e0ccc589929880130364004900b07aa39a2004c0091d52120c066400988860ccc8038049019e00047c0803d00da0f0c38691d906d2004404680092292421438a8fe304ea403a066c3330199012619983e3200e0dcc1bd8a35201a01249b540cd80920d72054c0011f020644077870d0e1e15fc91880a902f902fe1ea80bf1cd102a60008f810322004c0d8900f20060f6c45888a101bd022e1998049071a374203ac4a50a1d01be1ea8517010e00047c08013007a14fc0da89a704c201d405081b320063ef413c806f114203f47fd8ffd047e02a4a78808a8153) (ReplayFast.packedGroup 6 0x836181882a84171d6487541d9a70229720a7c2f71e1503667f0909b029e3ec2054c0d906ca02a206cc4f10d32036437540fd8b461d5a06cc30709b220cc41d81d90f1e514c62440a9815213640c7820b01b230bc1f3846901fa1422105c0a9044a12541058e9719c5082e054823f092a491c41d878f28a63102054c307046a082c10682251a3608fc0548ce8847f0c1c26c84f10d32118c11f87d31066147c3738629002508fe3da91cd2696176c78b420d860e08d426c86270a2e32845d3820c84170c1c11a84d909e2189c28b8d1516921a2460e81d90d4227d468d87d3173e340c0098ce9194632845d3820a846b13642788c528153089418384d9236e08d40bb925d245e1f142fd92511b7a346c0548d1e846b13c46298d02844b0c1c26c85fd2726307441988350f86494492e8dbd15a608946818d15236e33a2112c5fd09b20c1c60e9393106620e43eb8ad30f86497441d878f09e208946208ce10b523bac2918321062218b472287ee844b12548888cfa81b31a6406c8c9b0bfa4f9461740d981b213641f3820d88d22bc206cca2701b22842105c4690a3d036623480d884134b242a142059d5e360a0f3c807077611420efd0cf0219023637785a5011907663448c148397138c90b9200838b345c188805a81931784064405985e601620dfc031163103661f3869909e203620c8c69321d220643eb8e98828f051c2a688ce82431834090403b8d3600ea073c309032100460738010836f134c70141b58ab208320d9c1bf14e506c63098088835f0f7c60241ab8d922d6a0cec69b199906462f28f68831b07ec6b3417d8aaa171202bc2f700ad05ae2358c9282c7166c89c415b998e2fb41b28c3e82af0bcc3564149862209320a0c177295a476a09ec59915d504c66f185550be6166409891b88243155437785eb0b3e3a7c090865482731ad440888170ece1c1c09ac7fb08b646ea099c0e501c104b61a792ea824f323c6c5854114990486614908882331a2c88a410d8dde167c2f5860d1d1e533432a410785ee114a07ec5f71d7903de35286ef091a46ca078d1b91609033e03083fe806f033c01b40ef823204b46b340e58a9e4792054c3530151037e5048eb681b33b7c368862e819b0a54a4640cb8b5252d2054c59d1bd1028e2d292a0813718042a593b71f11026604c80b90a2902669f186fb10ed018604d85f10b321bcc030853b0a7214ac0cb86590132139405480cb050a07dc178818b00ca028c68d40cb813617c42cc86f300c214ec29c852b032e196494d809909ca138c26780a903ee381c0c580cb00ca3c748ca40cb8faa4d8c6288b351a3e2ffc064c225049102fe2f08e7c80c307dc04d80a9254202742d391890d6e018204dc5f10de6026c29f8539017d026e2f886f3013614cc29580bf8cba194c38d8636813717c405f85f10de6447c04d88d524e102fe37981970ca502a62d280a90a7e0bdc8aa40a98be2169404c86f32142197438d80a9294a25340cb40a98a724d4a051cd1f18a2180434b932c813717c4379853b057d02660fd8099183e388c04c8c1f0146169404d80a783ee2a446508bc710361e3c58b9177185d026e04d85391319026e379876301321bcc2f884dd01364b9c68b8d35170e09e4180409b89c6137404c8c1f0a52205404d40a3813217c4379854f0af2307c4c684dd09c634d404dc09b06b9028676c837f2161026e0fb8c5a8133026431e927925cd026604c854f0be215e404d832303be205204dc0990be2153c2bc86c90de6480ca2c40998a9e17c493c85d6812f352c811408fa51a3afa046c5eb14564b9a045c9ff1525004e34c84f10025020e205829a80eb52744c1870880df1a9c9c4406b9ba6160410487a080bf1bbc95440598d4e0164785805f1a5101a6766821b2099017e0a5919480b3465402f86ad0d4e07dc03486c30d8a1b7c2d7843700b101a615986a7232a05441748d2900be260c02c405f8db20f840b3919080b307d48ca81110e9a1ab415986a703ee32ec490805900be01a414f8021028101a603488c5053a035c0f340699952327c61893c31959017e8ca82b3240a1a9c0fb8cbb0d5a02240b3815121ae162414f805f1386258a02fcca91de2219c64f8c311e22284a02cc6a70d8a2d640b38151041e0ba418a939512c63242029d19d1d9901362f18f5900971e1c5db40498bee4cb2022c8f90001010e0449114807f022473e403d8a8e0be201dc309051a4cb200dc03b1c32006c1f0814700760004162801b0886020c04280770102021c7ad8ecb206a42447f980cb04d2051401e8fd1214606bc07883cc807b527405c80b700763864312403b88860dcc0ee803b0af61204162803d0106021c848908b1fe6510c3cf914902723f441709076807b00ec2a681dd0902006c1f088ce8077006c47c9295016e0f840a3401b81ae386401e801b016e02e4a4e8624803700ec00d80471acd00f601d801b008e359c01d848b0be20c8c01e86532236454433f930f231a211201ec48b017202d404380830db21b84392845d1f16211201dc0d7296a00eca4e803c807700ec1a7801b10e900eea5a803b1bd2035c01ec1f70c6a0c4476a8708807737a4245801b008e244c01d88750ed62f641dc84ff02a6117201dc48b0731006e0b58047005e009c01688ee802b048416140138d1648aa004cb7918ee)) (q (ReplayFast.packedGroup 6 0x52840be85ef02fe046c18d825f017a174411683af11ad097e2f7807900fa155449e832104be3d1c7a6929b0b023cda190c4e1002e01fc03c85cf1ed61af47aa431b8bde01fc03c807d085a0c6c7a485cb08ad0c6e2f783af1c86448412f417d83022f4c2f7818102fa05fc0188efd1ce10c3e208905a812302442f993f9033e26743778e0f0112094c17c87b3125a1bbc03d807f1bb613bc3e38839061e23dc8c3840b0ec222b2187c07b00fe376c3e4878105fb01f415f425380f601fc03e88ff12f22fd466f8f5723b5024617e819f09c224cc1878945012201ec03e88f10636094c7f4431b80ee01ec03f807d07ce243446591db0efa1e043f5883b0b7e491c3dc893f125624f477f85a311d90c3e8e08c891af50bf603d807f00fa24cc47888cb05fa24b2180c07b00fe01f448388dd130a0bf68b991da85f301ec03e923d05f223f48ed88d285f31f0403d807f1bb50bbe0de86a50866117c48580c30c390b8e03d807f00fa23c44a2893f0b7e1fcc16bc781057f476c465409f9df62fac3ba400b813e002c03c807d1cd63d2c3988f44853724f403d807900fa3c9c61088850c3e0a267928f350b023cb213fc8930d365062117c8c711564e0c437421581ce4f2c42d41d79b3e2672049c30705f900fe0a89194804b3f6c24382e6800f06240038025162e2b7459584750b222c0a012c0070ac21ac44748063004a00fc9368092807f018c3588007004a158405080652592075c18d803f08ea366417785ef11a218c42e885d70bee088c9a48c4317e245c45c941d7882a10442098113012600ca01fc0250ac21ac405093670d6a205c3f38ced172e00fc8e18a9c807f018c03280250d62139c00b8d0704d61bd2012c089004a075c003856101e600fc1a18471004a022481786d31d0e0a6a01fc025000e06246488b91007e2fbc9578a96807f11d45c88bdb10361e3c407876f10221de434a80650b6e338c01f8ce703e22fba01fc6611b2a2fba012c0070d6234946238c4116ea30bc34a8f7117c643a433488110fba159a003c025007e0854003822f16ee203c8809247007e311a10ac065042a018a117c025188600fe031803f00ca085610a822f00c50856964882483e30c0c87a9159176e1d3a01fc0250d1e1ad44079101007e0d9c10a403f97ea491c5f84025831200946238b0316ea007c62084710d72203c8808bcb230e36242758c45225a312c9578a80804b018c61b81f1031200fc031827f0512338c5c890cd102238bc3bc84eb09de337427091f3004a2fba144c47105120a6e35c881b0f1e3fc2144c4710d72203c880806300ca440c8c38d890bee13ac9e9816506062fcc0fa860884ff2b745928bc708e2204487c877909d613bc59484e123e631649678aee807f02240328561168e00fc5988c591cf900fe0328b470aaa07c42f7803f0bc62dbc67386b9010643e468084eb225900fe01f806503e217bc2aa8bc7101e440413f84ef01064e1a13fc30316da461c275912d17e507c60c48b2b003e02240ebc1d70da60a620ebce7d06062fd20c4c1f10312075c11e827f263216ec70e427f83e2179c5e583051cf908be0958497009d07c618482988313179c347823d0316305c0c489fd178e203c880818903e226e44d682150a32466a0f8cbc710361e3c696929283af075c184913c83c3179c73e41d78d1e02242f38c168313063c11e8561061a179c0318663221e3df45e384d90112179c408881b0fba1e3c2b28545031245dc98381d718f906260448189158a075e93687e48393021404380b70172371a0acd49d03e1028609284830392117400f840f1ae207240eb81591ef60c4447485b1014242e20ebc01f1ae245ec9618f9d02a61e6447441c983764b0c8c1914f22f6075a00fc40f003e5022089c0310225007e20790d122f635c41a6801f05c6138c26f8113039226247ca9146839304fc4228032822717bc2ae822f04ed007e6b8827f05120a6c1a68353081e434423f801f03c200cc09f92c50abe248a00fd17b08fe072415f813f0226007c61642bf9ae20a6c1a6840f21a22f4a14dc47f108a4d0403286a512950a266b8831084ff35c48bd871b15ad09e671183e084ef174c9a385d684eb2a3c4df8df5158d011e02a8047073509b620d91e084d318ec44742678b6a16c43068aac82d705ac130c26108ce047c670825904c2119c6724261823e33bc08f8cf30c2a3a0208fc261017e01842ee811f03ee208c73e426183a202fe0b580bf0e0a01944f58bc7145e204418687dd147e4d0c0fb8e7e817f047c05f81f702d61c149948e7e817f05ac08f8705017e28fa0b5c1252606019208fc2ff02d6047c35887e2823f099c0b5811f08c209843499233243e0cfc092827e84c305ac13082670a921b4473c426782d60e440b5811f08ce11b413384d519ba32544308cd684cf28744f788612379098651e84d51aa905ae08f8fb7023e05ac8478061248909664388bc682d71b4474091a8823f047c14b808908c20fa208fc08908c21f2c08f808902d60224307935b26721a3c19f921f1a0905ae268847508d6324c8928cea823f0a5c04484cf08c21c0c08f844104b211d40b542598d1e0cfc90f808908c23774682425187e23302126ca4b052a281a121ce11222908fe05c874d1a7908d65488c9f051e4e82035c26d00d5089614a828d16ad) (q (ReplayFast.packedGroup 6 0xc404b84d51c9e3784046830b0b8224e2046c00b0de223dc04688fa812f00b4496403180c200b402580930fe21f1c04f87f30f0200c404b409f80f601fc4c084d51c9e3784257895911ce25ba049c00b00fe01f40fb893f0b7e170c8f383251279012e002807710ba012c00586f1005a001442c807b00fe393c6f0885310ae023627181e880ef00b4002807b00fe01dc42c8ddb00971f243c0804a80ef01dc183830b118d01de26c802d001601ec03f807900ee23f46ed87c90e96066c0849397115a0bec4634077805a396c17c8746805b23c4016807b00fa01dc72d8747247a0afa03bc02d00160014424804b06061e043bc883b0f0e491c42b8841176e03dc434402d80ee17bc005800503ae00b404888fe805b01dc2f7800b000a075c016809117e900b603b807b00fa476c016807b00fa476c3bc8787060601dc2f7800b000a075c04680918de252c2046cbb7110100b63bf8749060617bc005800503ae01ec03c802d011a0f9442e8ee11102133c0cd8109272e22f408690d912790236a58899080ef01ec03e8077011a024446d89051346476c3bf87491cb60f944c74091811a01ec03e8091013e024c463409f80f60bf204bc07b00fa23748ed8906812301dc046877d0efe1fac3a48e5103ee24044cb8e5b07ca262a046c00510ca012c3be87eb1ca207dc42f4077806224fa025c00500f601f442491db109500c6478807f00fa16fc3f9878100f60afa016c6ef0de22642005c02d13522424002886d06162384005877900962232016c00510da242401689951cb61d1c91e8030805b2424016898700c2266403e83e5111a229c2f38248805b00b43e487810063002c470402d800a21b426a807b00fe393c25784b112be13ac20688e512ed002e484807b00fa476a002c94903a2002c179800b000a01ec03f80791eaa00b47f7400b800a0c4403d807f00f23fd40cf8f60800b001403d800b09d601dc0188897118e22b4182923b2496461a018c077062200c4005861b09d6001403d807f00f201f4046822f23b650643be877f0cca1a6c79587390f8e12cc12b80e711724fe4461408d80f601f413f889480ef00c4005861b0d4e267403b807b00f24e5c08a82f305663ca432d88751e2500c6005861b00f601f401883111fcd00c603d807d05ea3f92016c1a3272d002e01680310346002c9cb82f7062201f48164031801601e403e8f4302fa0c42005c00b000a51aa005c02d033e002c0168f9900f23d9a005c5cf000a3b6c442802d001600c4048808d000a027c0bf93950602025c2fe893c812f1a8c746408d87aa173c76d88852486187404686a30b1e168c56881ea811b24f430e809f1c123ed435285fd011902462e380051db61bbc04886550b56025c1de93f905b1025e2d593a681230f540df86ec8063173c00280910dde1d541198031012e2c62048c0910016171c002802d0546001404f8f99248601e406d80dd023618ac7a881a11cc1046e04f848d0119037603c80db0a3a3d9206dc0791ec502460cf802c801700b400285c70016067c04892430342243c8df8e0881233b6c92180791ede14747b981a10dca1aec7ba408d89e225ca016c005005a3b6c002802d011a08dc11c80c513b50236016800500f601e403e85c70b9e046c7988ddf1ff2023406e8ff70122036c7f5862b0602241c46e84e123e6506434c897281bb173c8e080dd10621bbca628b62823700b42e38005110a046c090826f2111048609081a5054247020d2c07b00f23cca06ec3d5238203742d583fc82432674002807b00f206943778121281a0a2449e41a587aa470477685a30535024637786590eaa498a046c005013e1bbc0468090823700b42e785c7000a069c08d809f011a262c34480908237046c0d286590eaa45b20d2c30109e213840d241a78dc21bbc04f811b060213c40d2d1f312e5046e44e88f100f201f410a409f80f601e403e88ff17ea228c4c891db1cce039a048c07b00f201f447f821117ea228c4c591db0bce1df43c087390dae039c2678763132100b63cb8005034e069473b400b80f601e403e88ff17ea228c5df91db0d2e1df449e87390242039c4c84005801602440028c2100f201fc03e8f491ec2366c4a9400b8122001403c807f018a30847cb8f60800b002c0028091005a0314061831502360b4c0de809f0d92097a016c02d023702443cb807900fa36c4002811b24b60c440d987230d4e315a08dc091023500b60058005012200b435286a706220b4c0de823a805b001401683b305a629cc30e809f0d921e72169c09100f601e4795402d800a3bec364800b000a02441da890b005e00b40de946704bf0bbc11dc0791ece3d7c78f844b12d213bc4b2402d812201ec03c8f2b05a63ca2005c1bb000a02442a8914100fe01e46db8c210eea29cc25f802d0d0a144403c807f00fa3d2406283df0476002c49e417d80f201f417a8f40823701e403e8f42801738c41098f3c800b024403d807900fa001479389151e550016048807f00f201f40bf80051e920ecc7b040058d961384a50861b05c605f420b86a5030205fc18786cb09c25284048818f00ee01e4a1483b10236255c18d822d1b6640944cf94d3000a1234005417d82fa3b7408dc0b30162138446b811b03de18220bec09102fe17bc531817d098601e403f8f6082fb01dc04886cb09c2) (ReplayFast.packedGroup 6 0x2c32d802500de34ac68b85b4804b009400a820f16fe1aac15980d707c2196c02a806f0042077400c85870d0a21cc19e806b0016518401382c303ee042464c809904a21e9466c409999261a4c1309109195a15ac65f402783fe2a441d480fb0b3208d492c40258d564a7200cc0850032009c01580871306009409094930b7a2472035c015001601bc159806b03ee16c40f781f501ae161c1f080ff13061932035d195002a015415980250c9a01440ee91a304f20452012ca91130623ac44d8d7f051a40fa00ac63513d60acc037800b004a05f486b86ab05ce070c00a8d9b07660c5414e828107c249fc909826701310096012919480532c04a298aec804b0154649800b024a32cc0448ca10322325a00ac00b00de015454882b3058607dc0288c990b6216d40f786ab21ae0b9c07a898304f2070c019883d022e1d3469593c9011a165c0a6815113d618f431d93f10a5a516c0cb80bf0159002e15986a7004a0b0c00582e7130607bc17581c303ee01bc6c785af002a483c7e4400b804a035c1f0806f004207bc15982c300a207dc353805500521b7c37091530dde1aec21b8a010b5e161c14f80ff067a002c65c892f0a1632c43d2894e8053035c1f082b30d4e01bc01480b5018202bc06192950b0e06e434240298d4e0acc01491f705d100a6353803f0d850096353802905461bbc867806f0546191c3278b5305660092014c055023e015408d86a700de0acc162802905d63f0c8d1827d004215ec18a8b7f209a410c0d69049089604da014c0d900aa1f7c08d8d9b053a0f8405280290d4e0acc17081c31bfe00041d982812052076c097904d058a410c97f806b12360ca4820412f866201ba08fc6ad0469046e06c86a7056639d417340298052038e00c81fc81b301548fa82a3046a03644c1903e81b301548fa82350546384c0a391f50546015411a806f0d4e015415981fb03e615b419e903d0a1632c482440ad987e286c2c58cd88133015464c8b1d10c602643318ca081333df402a8cc3109a27bc784847d0d560d7a037c2f105660b0c08880511ae2036402a8099193e038c03789eb152238cc8c4909b1d9602b411e81ef0236412c14a88eb187e1d3407f87448237469c8c28f5a81b30264071806f05e2015454882b302aa462405681f503ee0b0c1af81111d1618c42f78ecf077e504a056c2a3046a412a04cc05501b2055464980e300de0bc46b8909b1966018437981cd06be17ac056908b0132111484f40d99ae20bc415982c30d56038c0378e33213603640f781f706d632ec6f1908102364f2472f411b82d610fa06cc0e305e2426c8c48e3305660b0c08880511ae201bc355805515220acc06c8df9075203ec2f8854d023e15e49e4814081f730fc66c8b2301922fb2071c2f1056624ea06cd4131c0e0b9a067d177178902ae3558b590c42163202ac2f10156015407188c512c60f8498180cf02a204440928051056602dc05880c5247e100c08b8d8f02aa128a067c151024a014406789831b3612e418a93951b1e395425188bf03ba03ea067c2e51e464a52055d30300aa038c46289630a6e0f840558d9d01b102ae81e80510222015407188c502a202ac1f089630a7a046c09785731f72033a097c5b501b102ae07183e100aa258c05580af07f2046c54189208237038c02a85b301b1038e02a82b3053a038c06b812f023646540a6816721ae30e40bec5b100c216ca097c2b31b3618fa08dc29d01ae18d476e82b301c60154161814d02ce04947518ab481b342047bb908a80ab05f4178811b025e0acc02a8d3b07c24c0c084812502a236ec35386ab0b6203620bec11b05e20acc302811b05e204bc15983e1032a05f419b86a7058604240a88a4901b3422c765837f01b1065615986ab066e05f20a0c575028221d20bec2f11f3615d40a0c98320ed04865dd821282370bc408d86a70d5604846cd80a5053a35c452489cd06b6033e06783fc8243046c35586a714920bc483b411b9e420bc415991fd05d5045620c854d03f9038e071829c802b1a042ab8014821b07d40f788ee820f31fc70d40f7a38626f474a40e78d121a2c5d140dd820e04948f540db89de13e45d6409f8dde44c2039c07318f1025e6b991a11ad9024e9cf9391161102360fa887280ff080c03dc2f700890166553807b0112315460180591a4625fc0658d331a5e01f634485e3019901ee378849b2321016662a8cdf00b22ce414682dc80f333e40308dd680ef252c1a98fba80970c3401e403189ea181c77a402d89b213dc2904005805a2044002402d80f61de417e88f0800b2f1c002400b8d5603e41568032800b23c4002802d001601ec03e80310096224c81e88a31cb61d1c91e91db1129012e018802d00f6382c44a403180620014185800b00f601e40258e5b0332065444084d509b6042443e91dd10f1012e3a4878d27da0012018c005061601ec03c807d051a3a0c12586d103321d243c69176800b0014425802d10862104146830900f201f48bb87870ece091a016c077006200b4025808d19be25e426a88ff001601ec03f807d09322fd48ed814127821dec20386650cda25a43b994190d4a35c42758459116622f2046c42304a500c604b803111e201ec03e808d05ae1f22046c07b00fe393c00586f1002e138c4924031809600b403d807f00fa024c3f887c7013e))))) (q (q (q (ReplayFast.packedGroup 6 0x2a63448aa318022af2049c05900be16ac04982f71b59024e02c809301ba13a2049c5f302ae024a03fc05900be1a8c8d0807f02ae39742f984e9012719ec8df407f80b2017c8d0829701f22a6c622804d1a01017e0828d03005200d407c80dd05ee024c230807f08ca11bc054805f1aa612146b640a99562121455c405f85ee002c054800d00be33c403d8203175502a6014834305ee079c0448d6f0bc6450a03fc2f701ba002c014803501f22a9c6978c410d1201fc351800d08a234cc0448cdf0bc60f9c73d409385ee03740058029006a024c6978c41146201fc34486a3001a11446998d4119bd01fe5538ba100fe34c2049ca9b144200a404982f701f2136c08c8121022e36fc63180f718ea1a8c0068bd108a231e40548c708243136c1a193ed0f0e1f743da84290cd2159a08cc00b1729045e377856318f1024e06e803501f229042498c7300162ecc55d868b27fe4fb43c387890f0a1de43b991011f12304ca3d93fd022e35ca039c09300e501660828d02806b07dc0828d030242340401a8495026e03e402c8b09150a31043458ee3029e31d202cc093006a125409b80f9165228842f284950196046455380591a462e848e8896d19be4684698413790f6337201ac121020a340401a8d02825f0c4470a4035988a024c09082a3153600d44b68cfc806b00a42cd803507f647548324121820a0254681411f9576304c5a68d2d18e5046e9a19232822f088c2ed85f70b7252446ba4105988a03e414c4101978e203c3b788170fce1a3c1bc8dfd0b0903ee1798f0b001503e62ec80f9060e2f4207cc5d9140503ce5058a2481cf33ec2f38b2881b30364162806300ca1a5435a881110361e3c073877927da26ec1268a470cc2088c87a89f281b30b1406c40e7a3fe0c7206cc0630d2a1ad4407881b0ede1e3c9f689bb27fa27ca06bc077001502ce89b800a814f0794a4840919cfe351202bc0c301660e7a024c2b50d6200a400580cf03ee07cc0fd8ed5057a0c441898057012204542d9804902e20e0c31d83bd1ded024601484a30091015e2b98029009205c429e838280932e1c6d08ca6808741b401482b520d60dd41bc90710f4e3afa014c0a701ae03e401486f1093e0bdc36186710d46010c0488cbc808703e405380290de20bdc24f86c30d46037465580431432136c6df8c9316ce2fa2021c02901ae029c2e491b48053002c61780490052285c18580430d3603ec06b8a9100ae327c14a8bb70f9a4cb43c38cc50bee1de4a48822328f62fd202bc325014d00a607d80a701e6012402b802901b22a440668bf481b303640444057814e1a243458c9900ae337a024ca9101f6029c17b800d193e0a540248e2d01f6029c17b800d06064d5415492210d7e41c2024c02901f6029c06e82f7152202240068c9f052a090c88a94891de1010e0248c9f005204040828a91052a029c0fb80dd01ce010a082c30316d504060248c9f15b60a441848029014e0a8c06e82f70112090a024c0a7064a03ea014c0fb014e00a40248c9f012a077c64c85df171901262f185e5193207dc56d40298da603ec05386a30d36040408288551642166c11a804900510416053809503be2c72080c0fb03ee029c3518c990bc60c5c64f40ff8d12179c9ed40fb993603e600580a7152215ec03f800b170903ce1928c9e81af2a4406b85f51932029c36d86e32942327c2f7800b01e60a5461e897b16e503ce00580d7014e1b6c37194a1193e03cc2f785db01f217ec64e40f9a776182c3ff830322023e245b540f3814e1b6c37194a1193e17bc2ed8c3d04322dca06bc0d7185e2c5c2f58c9d152203245ef40d981ba029a06bc2a3046a002c0a480a6819f002c03240a7814e328400580f2817f10c422d8d5e804b11cc01240b589ca005a057c3671ac902b62c08000815713543f74031825205a2016c28d041645da00cd0e910361e3c40c87d700ca16dc055822715c62b944e0802d0062080400c40ab8406274c14c406f80de019419785f70389006623a84d925da149c8bb8f8d0bd203544488018812b055c04a81f70b4a2d4c91082f720ed02961a08a3a81330c4402d9436812b07dc2d286ef0be219548d281630cba018406e82f7013e2ea498b408189923232035cd71000d0156179800b0b46412a01ac6f105ee0eda014c54d07ee163a013c4a313a1005600582f10029009623a8cde804346bca519232800b00143a14019800a0b2200ac0190b3a15345ac908b002a0dcc2bd80d71d9600941ec802726ca4244a2187a30e2e00840408e651eb500862ce908b06e615ec00a802507b2006401393652122510c3cf914906ae0d3c2a681b51c6622d40108916804f15349a880aa804b15342ce8b5901ae0064845801507420e742ce83890aee425c012909107ba523a012c3c30b3a006c1b9857b28860cb43cd879f1b8a452401282df20ed00961a9859d1c6615343559213004200d425283a480430b140758101020a3f4453e8ff2803316742a681b51c661aac2f6949d1bd20ae445a80f9058500562ce859480170bc4781801503ba01bc010805500d6324c0058a91003216cc2d8929b04264a7c0be80e103ee15cc2b680b10ba6056c04a8bc710361e3c01480cf1e0d006602a806f002a00840ee801901ae0f8403582b30d56161c342833d10e6108403780150042035c1f082b30d56) (ReplayFast.packedGroup 6 0x6401380350d1e04e201ac02900aa001400c80270aea432c0fb80351356525c527403583ee0a8c76a8295004a1d7440d8bc6804f3b540fb82a30aea432c3478aa30d6a205c40d875b0f1e313c012828d27da275a012c57503e607ec11080671c6e27dc4ee82c11aa2270a00cc055019e07dc037868f0d6a2044407881b0ef244043c78019004a313c8bb8ae71f1217dc973822321ea2bf2012c02900aa033c002806f1bd23b5400c81f703f607cc34786b505460d440128139052a35441fd88a920c9009640b870710221d9c0248b02803307dc3478aa300322a04551868f0d6a206c3c7880f0ede440440887790b6e04e43dc81f114a100665328139149d001600c8055019e07dc00285ed0a9e03c2002c0050622010a00cc035000a033c02a81f70ac21ac4014862701c204f403088f90d1e2f1c012800110361e3c0139177003100d6347802900aa310423990e9102e1c1c4088767000a033c01a813d11f22dd40008359150100d606781f700bd001602a80cf03ee2f1c40888170ece1c1c002803500bf2a045818c4f0093316405f4035805201540fb8005178e205c3ad80cf0d62038409e806f013a457c47c8a4916ea2a04581818b189639f41019259006a087a002c055000a0124037402da2ee2b72002c05f000a00245e3881b0f1e203c88088170e0e20443b3805503ee033c0fd81f30d1e0204016890317c201cc56e8135173901ce8c3917709d618244e4405f978e206c3c7805503ee033c3478027154604e452a402780aa1ac40708fbe800b2f1c02a81f71daa033c0fd81f3057a1a3c2f6854f0d6200a403d800500be2a8c0708061004a01cc54e400580f601540fb80cf0d1e009c002802d99ce04e4592400580f62f1c40d878f00aa07dc067868f0d6217b42a785610052189c070813d00c245dc002402780f62f1c40787bb102e1d6c40887b500aa07dc76a80cf03f607cc15e868f0d6217b42a78561005211cc37c8083067e15e40e080270c4e038409e80611a0e2e5c0168004804f0cfc3648029054616cc08a80810442019c03f802681030a3414a8b3280ff0cfc033837913e2113429e81ed13b901ee5e388110f6a015415e80cf0bda153c0148c4108e61be4041833f188e2a040308055019e17b42a78579178e205c3ad81f303f61b2476a81f70d6200a415185b3022a01fc040807b051e522a040cb0704e22b6203fcb8104e231b203dc28f0e7e2362039c8190fae020c2778e2b1365017e5e3880f22021b2409c8a4f230e1ee427c8a5f022a2962002c025178e203c3b79101003249641498287000a2b7c0418ae2800b461c7c4915d07a613e427d82cb0562001202ac05500b3001c0e8806280ab31242049497178e206c3c78241063d00ee01d86490491012e2818183010100c62f68993014d0026622800919f600c417b804b06220254a4481f700e640fa004c00913d62e5416280310622015402c80730a0d016602c80551a01016654d80590bc61a240668bf280b300c406e80310012022437880b50bc62a6c1318cfe80ab2a6c16280550af6080c03d803080ab33f419280319a06017c025806500fe08f40048055006201645e3407f812601fc02f81f71825024e681804b00ca1b24004805500fe10d402f809303ee2ecc6b694151aa62aec8bd92af1a5e35cc23890188127017c681804b00ca01540048c7316f204cc5428131255e31d203fc05f1a06012c0328055001200c45a6405f80aa340c02580650bd61b240048d87000d016640d878f023d015668180550096019202ac04b0b6e340c02a8c7915462ee434a86b51022203c40d877922021dbc3c78f89230e45dc1e98c19255e43d43b2915880ab01549cf8d0300961a3c35a8811101e206c3bc91010ede1e3c62285b7052a29a43dc81f114ed01566228d030d1e1ad440d878f24a62fca026c27701be08c493b403180620382025c9eb001100d612281011e75002602c80dd006a017c02c80550126012c03f8689234200240268a8514b62ae42f38df4809b03e400480550126016402f804b234200d403f8c45011203fc59c8b4b1d2e01345a2897f16a101fe03f8bb28097002401a80f9012e012c55d8b4d18e6124c697828d0d16039c88a404b812e0154004809b18ea048c0258b088137025c04980550012026c5708bb513c2012a04dc09b012e015400480a509b6272c1148d30814b026c00480ff1651026e344809700aa002402c805f01f22a144058abd14b602a42f386ef0b564a5c6fa9115157e2ae414283f50959025e06e80588127002402c805f006a055c17982a300e6384c07e80dd0d4e4e5c0288155054e07f202ac00900b200d44db8a411406273c146809313c6055c1518a450f9e01545214093936e00244e7828d006a29042f3868900b2017c07c9383045244542758a432342029478d8088801300d40048cfa80ff15ec2d1809718e64fb48e88f0f0f0a354c2759101091243047ae400981f201fc0498009052e34043448a9b009a300463a4009812601fc02c805f09361bc48c880f709c6005c08b80091af22ee404d8d7c8013045c01a887f00b2017c24d86f1232203e4082883f0011045e07c91af0151041601a887f00b2017c24d86f1232203e414a800913be1f3491940f7812601fc34480f9026e340405485e31df23112004c6890a361e0c77c800918e9)) (q (ReplayFast.packedGroup 6 0x26ac18381f714f101be53a8037000e2a5c238806f0d72206c3c79453151101be01b806f15462a5c23886b910361e3ca29803708e21ae440791010d1e145c044942f000a07dc2d381f3151a016ea1b805b14ce0b54374406f806e001c313806f155207dc3478af31b2501be01b84710c4e145c044942f000e2a7c0fb8af280d701940518098806f001c01b806b15122b0c53581d101b101ae01b806b000a0184551886100ca17b40fb807b14a64394039803125d607447cf833f00dd01ee347800500c22a8c430806503ee17945e38139102231040e889ab135d01ae01b806503e607ec0fb80070b6e220c0028687150e297401292411546018e2d38098806f00dc02cc007153d00de4f5800503ee26ac54e886100c22bcc87b8e7c800702240778353000500962678fa10111001e03585e3000e00dc0319281178e204433187dd0aca4d0c2a28025100a046c4a086ab012d009603585e3178e20443ee85650a8a009400385ef00b2104c2088277022602140464059800e17bc364806b0bc600dc5e388110fba15a419f92810cc6133c313802508721b9435880590de900de0128bc7006e203c88088110fba009427380070ac21ac4050806b0c4e1bd400b808280d701ac012800700f645ec04085f304d6310c6258bc7101e44040498927282a311a049c6c90d96313400484f9280502060358c4e80f70204031406b804a001c5e3881b0f1e01ec049832f0bee4f4c0359253050a001424794b70395024e03d86c9004a001c5fe91ef004a1584358800701422fc45fe8bc710321f5c40887dd17ea13c42358e2b13d209ac5fc8547043a082203dcbc7101e440440887dd004a15843588007014201ec041d34305b501ee00382591a3a2fec2f986f3010601ea040cd71004901662478004804b0094040805916e902065e3881b0f1e009402c8ff0804b0254040802501260acc00385ef03922ff48728bf90aaa35a45e3881117962f844f486c9102e1c1c3e1809b0012044c26981f514ea106405d8bf10bee13e494890ee81372ff48728bf90aaa001c5e58d690bde07245e388170e0e1ac461986f5013a140404d85f7017a08b40e9409d8aaa1b243558685179605fc30e8e3d0bee026e9dd8a74812b02042b0887f178e20443ee80250aca15245fd40258102025400385ef0392009204bc2b303de07d419e4025978e206c3c794530d922f1c4079101000e313c8728c4b0d56155415981f50d0a07bc0128339188608ac0044095810202545e3868f101e440457c91ed189d02565e3881b0f1e34746268303176e2a82049c08119ce2fbc5e3881b0f1e2a5c86e8c40810302046208bc710361e3ca298bee810327ac002800703de07d45e3880f22020204049884710a201fc9238a1e8127020426b800703de07d44798005178e20443da80928103001c5e3881113d607bc0fa80050f6a0204479915f01274c0c03f810918f502065e388110fba001c00293430be6024c5148a231d8e263437983f5099e0202049cbc710221f7400381ef03ea00149a185f3012a1bcc1fa809300f62fea04ac4db000a2f1c40887b5126a4c0c03f8109297a33b2049c4db000e00142f986f307ea3b1c040c07b178e20443da930302aa0424a5e8bf080ff2c6c0a289a080f72f1c40d878f24a6488c197401d898a0022003c0070312145c03f4007800e31645e3881b0f1e01ec00e85170101007600e807f161500760038c59178e206c3c7831d00fe2d5c11281d8800f001c00e851703122bbc003801d0a2e2f1c40d878f28a60202003c9eb00ca07e4003408183122c0a03fc1d1003901ee03f8a54806f0014964807a803b024c62c8561000a0254040848f003a1f440f18037012e2f1c40887dd0d0e15a419f90470156002204bc5610bb63444a1d85d2806f15840798bc710221f742b480371361025604b809b138a457c04a409b812e27245e3881b0f1e45dc5e38811135a43dc1a24097978e206c3c78811012e026c8bb90f7030d026e7cf8097000a2f1c4088c590ac21a1c3f78aef0bb62f1c40d878f065e494c2fb82851f9a2cc204bcc4109b62c0c04acc5903c1024e0c48b2a8103001424780e3039500de19f856118b200dc0498b310102025412e807e812b001462088f31b9a39f403d8411107d024e01b8c59067e020414c8c41119a0012041c3f50009020662c818905322c0a01bcc59006e0a646038b0303121a3c73e86f31d36133c3b18c4c806f15845988081160600dc28b81888103020403f8651084a309201bc56116620d0c6278b03065e0a3c5e3868f1cfa17fc319881109b600dc7ff407f81020c7202cc2c500b101ee247804880df1a1c92080731c3201bc0fb915714ad01ce0fb8a5e80df1a1c92081f714b1019e0e8808880bf015402f82f1001619340aa8983038d017e02a805f16ca472c326405f93d60152027cc47153a2edc685404d8f0e1e143e191011f46441a024c12b27ba2f9c0274043880a342a01ac319073600a2013c60f000b002c00240258cfe28da00cc5ed0a9e0132002c05503e6033c2a786c91daa07dc3588005003215d4012813d00c2009c31d92e7077a08ca013c1fb03e621cc0148125087a3a243578685057a05b44b1402580aa001400c8029004e00d401281f71605009634786b5102e1d6c0fb82a31daa2a041478024806b00a402a80cf000a) (q (ReplayFast.packedGroup 6 0x2a02bc0b900ad039e9648fb280eb07dc03a4077892a01da072cfad1055004e26b8012816b055c2b8409780ca00843c3917700bd023605a80971f6e0232071c05f009e37d40254015802a1a8400c40df83020022001c0031a29035e00180d680f3000c03c4077800601da06cc00304e90346001812680eb000c03a40cf8006346a063c0030a0902fe00187088177000c67c40b58006358a055c00313f102a600189d8814f000c5d340a58006385a051c0031a9902760018b488137000c633409980061bfa04bc0032709025600192b48127000c6eb409180064d8a046c003257d0216001894a8107000c4b04081800635aa03dc003182101ce0018bdc80e3000c640406f800633a2035c003173d01960018b3480c7000c67b405f8006314202ac0031a41013e0018d0c8097000c516404380062e0a01dc003158d00de0018b428067000c58a403180062ffa017c00315fd00b60018b708057000c606402780062ba2012c003141d00860018aa48033000c55b4015800629ba003c0031a3d00162088008800701bc0018019000e2e640018015000e343c0028003004e001c86692af10361e3c8bb8bd4800b00545978aef00323aec0134003800a00842728003003201ac2f686c90d623ba2010c6b1003200140358003178e206c3c786f50bda30cc0048ea10422013a00cc9eb000b006401581f703162f1c40d878f004a000c00c949d03f607cc0028021179e07dc0158015004e01ec73e4025966e514c7104021804200640f981fb000652745e38811000a1a1c01680250fdd00b66348018804300ac0018019293a1b24010854f119e07dc5e3880f2202205c38388110ece1b44016804319e900b636980150006009c7ec80bf1f564e4c593402b80420bc4018802b002a00141fa80030bd61bcc24381ef00420acc0fa802d25aa06ac8ca83e507ea17ac24e8111005e3f341278a04805f06bc0cb402b806200840fa81f7000617ac5e388110f86005436480070d624a0c015800905e235c40aa9303022213a46ac850b0212349c84f844f074609ec5a0402b80420bc401880030056061495e89c6805700c4010919503de0acc0fa81f7000617ac00a86c9004e001c3588033005600bc2ad8335083a0ec44a383ab012208b4127803705ca464c7cb84cc806f053421540338042465408481ef03ea07dc00a80070d6200dc33c80f50066055422740378042005400192d5103d00c65e3881b0f1e009c0038031165a45dc624403180420014001949d03e62544017818d1ef900b6038867903863f6a010c01903ee0054347802113a600b40189261161d00c60188019002a008434780371896000c2a785ed002a009c01d85e51a3100de00a800316fa04e45e14031803207dc0018063000900b6010801903ee000c0028015004e00b403080e5006e00c45724037851a312a018c9d3161e2d540b28b3c805b00b45af8295161d00b6146828f190d008600c8015000623e40f981fb03ee153ca4e8005004e4334408881710361d6c3c7802d0042080c10f80730062269401b8eab22ee1ff45068b37239900de00c81f7005a000ca4e801511f2009c01082030a9e4334408881b0f1e205c3ad821f006225ac866881b0f1e203c880801527da5212018c00503f607cc03980d100020b040fb83730d6201848a8818d0b4e4bd40758f3f1f0e2794176870f238a043c0858193239a05bc122902727da535a010c027219a206c3c7801903ee0082016c01903ee009c73690cd10361e3c010c02d16e90066003901a802b005402a82b3002a008400380191662000c2aa86ab178e204434389eb161a00c474e908f0fdd00c60038b0d237a3ae2010c019000637e42d080048033000c2aa86ab0d921a142f7803718ca008471e8617045a52bc00c82f103aa06e2010c0030d9207bc1b54019800617bc00c85550d561b243428407178e00540188089004200de2aa86ab0d921a1420f94af03de07d441e4021901e440440887c3000e00246ac84ab0746008471e4031a95e155435586c917ce1a12010c5f726c1006602f8015800617b400281f7025a4bac00c81fb000652742f68005025a07cc01988c903ee167457a8015006228246da86190c2e155419e9069004200dc0258367006623bc18882c1185a057485c404ba93a17b4096803309ba012c69c403780061b240c184bb018e1b940ea86b10de900c60028003002a00c414540218006166430680150389000e01080370006176c04081f303f6001473e81b10049000e01b81f7000a000c37084cf0106169c04280651cf902165e381cf0d1e34da041c037099e07dc99d8e7d010300dc032c1f718b1000e17f803703e607ec0fb800500420204001818b000a07cc0fb80651cfa227c7e7818c800706c400140818d621bd499d86e50d96062c14b8e7c804300dc030868f05fe01bc041933b010222ec0109094810701bc17f8037004e00147c280650d1e018400a807b267602064ea8c1680f73e7c64290ff213901be0fb803680b3190c0aa4037800e2fdc0038af91891009e02c806f03ee009c4d5803680e721cc6ad4037800a00dc28b8027226a07dc73e889f0aa62bca037c05914ea01bc4d881f700e60c1452a407383ee001401b8517011201cc73e889f152e06342388e7324360022039c1f7006e145c0448af31cf901be003818f00de) (ReplayFast.packedGroup 6 0x4406b8bb10dd620ec41c878f0fae000c0028061003202a4046800700ee004418f8071101a1482002c0150146026400240158006001c151809901ae04ba002c0190152023488a805e8007006c00f801500061a240038011000a02340558fa900c5001600380e70009007e00a8005000e004405d8095010a018c0188ca5104a012a00ac005000e125c092811a800b0014018805f000e004400a8062800b0014379800709c6002c18883131dc2006e00c801a800b07440024019800e3874964816f009100561b2804e800b017c055809d011a00140018689000e00447d4808100f6033400c40058062001c00280ab013a000c344808d024a35c4753811b002a118424b80cd014e034200dc01b00be023404a80030d124f6c05480070022006404680030d124f6c0038fa9000a049471f80d880370254054808d00061a244158032802b001c00880150075004e0609180800f017c0188013011a001a009c03100be019c003c007003e0152003c031003627ac00381f7072e007c04680ab0fde1e1c00994530049004e00381f7072e004c00d801f1c6a199a00dc00703ee004c00d8397003e01ac0468e3b041a009200dc007002607dc1cb801f003600840388043009a144a010c089003e083200dc311062610d2009c00703ee0e5c0098089003e0134415805e802703ac37980f11dc1001e02f801f004602a40468007072e008403287ef0f0e34b4018400780de008c010801f004e018404680a90d161b5c3c087ef0ee2001c021800b0b4e010c005807100260bc400d8c42804f0234054868b0fde1e1c0139453005d009e04692688047007c02c809b004e00ac030807501c202240c6817900b605d4011868b10264acc5fa402b872e007c013809b0042015c3f786d70ee21e1c3c0800722ee0192003c09b00e600cc9fe820728f6033c9908006804f009c010868b072e020c01b802b188200f401640278136009c02bc01f00b20084044898d00ca017c018802d8192001a013c02713d600b2013c01f0fde1e1c01380211a5a048201ec0e10126063402b805a803f00f4051809500c2013c03280910a9e227c010801f09de01e48a8834f00be4e0c7cd806a8127153c0708129286e454497383dd0c21016e06f8178803f008401e80910d9202542a780a300c2227c2ed80790b4e0adc8a88357031a07cc19f80f70d0a1a3404b87b5014a045400f803100b6033c035940b27f901e6005806b00be0674018403d81720214018805f00f200f4075806f03de07d4057804f1d2e018c07780bd0aaa19843068093083207947b640bd8da60c7c3c4877300de013c74b80630042033c9fe815500d502be078898c81271554984403d806201bc205803d015e0274049819d00bd02be05780b983ee02ea057c69b055e1b342ed86d3015e461c37484f90bee02e4111947b0ef61dcc3fb82cd0a8a07fc2be80cf1f5e018a05cc69b0dd217dc8c384f909d60abc05e8dfb0cfe19cc2538771059e449c03140af8d3620cc3bc866f28f6088c33080cf0a8e02ba01ec0b9007a01e60fb809c807b01ac027800b00c21bcc03c8003002e3b1c01e40b980be01ac16389eb009502be0fb8002814b01bc04480af2696018a050c4f919e1008e92a8cde803f153ca4e8ec48023037400880030d1245ec87080e3002203740508094802307dc092802301ba007c9618011014e0fec04c82a320c9004600880238aea3f72008c1251d12120c09292c3225603cc2b780110d52318408f8f188023049489586e1003e4b0c2f880dd01c2008c22e8011037614c432e4023803e049496185f1183644ac079813f014a008c05c8159286d02e63708de7077a03a43128a60814b02e439d401f80ee0494207847f003e4b146b88845014a1684091401f81ba11fc8bc801f0152037423f9179011a000c0678547003e02546d7840f067e5022052c125017e11fc06e840f27ba023489d833f1c0a007c0518d710152049c2c980a50245049e0018cd3019d048e23f912b0dba44ec1aa8d71081e24dc96240bf88fe44ac07986dd01ba103c89d83551c0a4b0c6b885ad1ef64b143548143027e02fc082411f8376041205fc0c5262608fa052c983017d015e02c8057013a07dc05140578062017c273806f00b2029407a86e100ae000c05d803d1bc619841d18223036e1f243e387811072197c879405783ee03842d380911bd2015c308943680b3016427280f509ce133c091811f00de0084032868b27b5048e62080710d16144c090c9eb00850156037805500421a2c066411f81ea13942738059009e07dc1cb8513023d029627280f509de013a02cc031009b0c0c02f403d819e048401e8031019e0084026808500be012c0bb8ca521b2018c02c806a809b00c401e804f00be012c277945302ee013201ec0310156017c07880cf0d12133c010804f007a1a5c1b293e5041a514c03280630bee02943c493d30ee64ff458d806a8243151c34480f509ca139c037804f0062102c2778697254e0abc08f402793d6009a08fc9eb00d5046e00280f3087501b61b9806c82330dcc1b4402986f200a208bc37d0051044e1bf8028821f0e1c0144105894a1442080c4a5246d03fe25287748013131c00440fd8996002207cc3ad001103de20f800881eb138400440f389be0022078c4dd001103be20b800881d71b2c004407f80fe)))) (q (q (ReplayFast.packedGroup 5 0xc44003857b042e000495d91891d7e15ec8369077022e09a483840098006001c2bd8217000200244bf801d22fe472495d401d862215ec004801d000e085c95d8000803b000c97486d912fe12243528443000e085c000805d2846188c44780c318fe0f74838907320de41d481f8eef08aa147406a826504da03bc1e580ff1fd90026001857b000e002401186c7003a188c63f83df06c100760118009000e15ec10b800100224aec0d4810700390026001857b003e1284001800700221b1c3118009111e31fc1ef9075226641ca011c4a10005007e003857b042e000464592ba800f0c44003401d80020b4499a8447169d006600882050f6e3172003c011000e2d92004ccf1175a35740b08ab2800f000c0089205000e41d4009848d0012054c1524009800600440098dbf0dde12348398009088604747c780b71d7e00e483680191c1241c200cc00307c60f0c069804700da23d4386832723b20462004c0c5016200448c484031d7e043c83840078006481434086770d06001c07a80eb09d60074004810320d604747c7804109d6063c00c82ab1f8e03b408591c520da1cdc38a40198006481433b8683091a1152003c003018a030400881050032008c1889075004a001c352801e804b0114011c003018a02c40088f0b001a4624201831100433afc838811720d9001e00382030141006600180190d4a03040628011020a007e246801f023a04ec22a401f80222d9200cc0c1018a004408280db062241d200bc0031dd6002a008c0030022127c00b91890622006200bc003002e114433b91e2802f000c00f88070b52027c00884510d4623e43398021002e008c000808f12aa096ca1192790ba60402011c003013e201c2d4801f0042005c2288677240a037424288e30056389c0124017800611442428675093e037400880f1002e3df43ef8f0100a2387c004853306c600d200bc0030de203c40ea81cd010e004422886a311f219c408680170dca03e40bd825b04aa0a0a010c003100e16a42288677240a19c433a849f01ba004424286f10042009c731802d004603f4155895b02e5008e0158022805b1b3c001402b89a613544d9402391c6008a013c0030042027c40385a908a21214713800301e2133c06e88e3004b1b3c011cfa915310086001801f013e004422886a311f219dc33886f1000241bc047825b0dca0b0c70f852b281e03c200fc0110621006e000945b00364dbc760401b8036086c76480c71d85006e82180c72091006675f9073022641b200ac0c720e9004681e8002800f13e42778ab2800b0374001c00303ee000c0028061009e001c008801509e2018a00ac003000e) (ReplayFast.packedGroup 4 0x960018007001615ec0048023272e0144775815702f60acc35382a307520bac000814d0bfa01a2011c003000e0084002800b1dd6000c0ab93970212008c19d86fc8047358474b8d428043000c003800b2772168c0aa400d988225b469f807d18110026001800705664814001800700163c2c001801f000e07bc00281f711c646540288109001a055c55180b50dbe10dc03f8a9f0bc600246fa89b30f6e26d200fc003000e002c7758003000e0acc353939722ea07740a582ea803b000c07d8006801b000c0038157154600440068ac3001644347858ac4801b000c0088007150e055c551800b03ee12541518a5d03b20224708924080132a2c8868a88800f0c44001800d013e000c00e8009004233c400f800d000e008c06e84a120e644a4231903f18820a546a44023803a002400f80070022361463e8295225240fa010c01f000e007410b8001001a000c4bf84892252023c0a9815f054a45f200fc003003a38a40068009002229b4562801f019612244bf8a8b159241cc55185e301ca0c0c53d401f8006004400e8009158a003467880dd094229c4555401d80063c2c006c01d0622000c006801107f64624010401d862241b40018007042e000418891891d7e002400881130052045c839907120ee3804047848d0006037404540098012)) (q (ReplayFast.packedGroup 3 0x84008800501120024003800b02ae000400e8cf1004a468c250907308c600346a440018006001c15986a705d6000401f80b28003000c00382b30d4e0b9c17581c3002e00040108009000a055c67880b5241e474c15d86df272e0424028814d004e0064034400f8006001c0ab82b30d4e15ec01280b50dbe008c9cb81c900a20444318800f05d60b9c0e1920f004f0ecc5024025802e001a011c0030af6001c0ab817b0012002c15986a70046128477591910dbe1b649cb8f91004a07bc21b891b00520bac1738001029a00d4029821b04e6009a014c0030af6001c0ab817b28ae4232013c57b207e413482191a30159) (q (ReplayFast.packedGroup 2 0x1c0058f0b0006000401080070016055c15986a70022009405a86df0db212849cb8111003e07bc21b891b000a468c94a907320da41ac0098014800b000c00386a70566007c0f78025016a1b64010939702221b7c0ab84371236002c25080010012004417582e70386053401a8b7b04e6006a000c003001e) (ReplayFast.packedGroup 0 0x182f70006)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok32433 : (runProg 6 (evenMask 217) (s32433,get4 s32433 0) p32433).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H4_R1_H1_R1_H1_R1_H2_R1_H2_R1.H1 := by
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
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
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
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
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
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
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
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z520 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z578 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z582 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z584 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z585 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z591 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z669 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z673 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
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
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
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
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1092 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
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
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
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
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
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
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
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
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1908 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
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
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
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
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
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
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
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
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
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
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2367 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2455 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2456 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2484 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2488 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2490 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2500 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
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
  have Z2613 := (m.sepC 50 (by decide))
  have Z2626 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2630 := (m.upC 50 0 [54, 58, 34] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2648 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2698 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2704 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2709 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2723 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2726 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2745 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2746 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2755 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2757 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2758 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2764 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2771 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2772 := (m.sepC 53 (by decide))
  have Z2774 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2777 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2781 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2783 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2787 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2790 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2795 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2800 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2803 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2807 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2809 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2813 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2833 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2838 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2843 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2854 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2857 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2864 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2881 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2894 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2908 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2909 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2910 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2912 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2913 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2916 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2917 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2920 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2921 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2922 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2923 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2924 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2925 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2927 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2929 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2930 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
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
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3155 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3188 := (m.upC 61 0 [57, 53] (by decide))
  have Z3190 := (m.upC 61 0 [57, 29] (by decide))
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
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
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
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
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
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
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
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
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
  have Z3903 := (m.poolC true [19] [2, 4] 1 0 (by decide))
  have Z4050 := (m.poolC true [13, 19] [2] 1 0 (by decide))
  have Z4051 := (m.poolC true [13, 19] [4] 0 0 (by decide))
  have Z4055 := (m.poolC true [13, 21] [4] 0 0 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4066 := (m.poolC true [13, 28] [2] 1 0 (by decide))
  have Z4067 := (m.poolC true [13, 28] [4] 0 0 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4074 := (m.poolC true [13, 35] [2] 1 0 (by decide))
  have Z4078 := (m.poolC true [13, 37] [2] 1 0 (by decide))
  have Z4080 := (m.poolC true [13, 37] [4] 0 1 (by decide))
  have Z4083 := (m.poolC true [13, 41] [4] 0 0 (by decide))
  have Z4086 := (m.poolC true [13, 42] [2] 1 0 (by decide))
  have Z4087 := (m.poolC true [13, 42] [4] 0 0 (by decide))
  have Z4091 := (m.poolC true [13, 44] [4] 0 0 (by decide))
  have Z4094 := (m.poolC true [13, 47] [2] 1 0 (by decide))
  have Z4095 := (m.poolC true [13, 47] [4] 0 0 (by decide))
  have Z4099 := (m.poolC true [13, 49] [4] 0 0 (by decide))
  have Z4100 := (m.poolC true [13, 49] [4] 0 1 (by decide))
  have Z4102 := (m.poolC true [13, 50] [2] 1 0 (by decide))
  have Z4107 := (m.poolC true [13, 52] [4] 0 0 (by decide))
  have Z4110 := (m.poolC true [13, 55] [2] 1 0 (by decide))
  have Z4111 := (m.poolC true [13, 55] [4] 0 0 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4115 := (m.poolC true [13, 59] [4] 0 0 (by decide))
  have Z4135 := (m.poolC true [19, 28] [4] 0 0 (by decide))
  have Z4140 := (m.poolC true [19, 31] [4] 0 1 (by decide))
  have Z4142 := (m.poolC true [19, 35] [2] 1 0 (by decide))
  have Z4146 := (m.poolC true [19, 37] [2] 1 0 (by decide))
  have Z4150 := (m.poolC true [19, 41] [2] 1 0 (by decide))
  have Z4151 := (m.poolC true [19, 41] [4] 0 0 (by decide))
  have Z4154 := (m.poolC true [19, 42] [2] 1 0 (by decide))
  have Z4159 := (m.poolC true [19, 44] [4] 0 0 (by decide))
  have Z4162 := (m.poolC true [19, 47] [2] 1 0 (by decide))
  have Z4163 := (m.poolC true [19, 47] [4] 0 0 (by decide))
  have Z4168 := (m.poolC true [19, 49] [4] 0 1 (by decide))
  have Z4171 := (m.poolC true [19, 50] [4] 0 0 (by decide))
  have Z4176 := (m.poolC true [19, 52] [4] 0 1 (by decide))
  have Z4178 := (m.poolC true [19, 55] [2] 1 0 (by decide))
  have Z4182 := (m.poolC true [19, 59] [2] 1 0 (by decide))
  have Z4183 := (m.poolC true [19, 59] [4] 0 0 (by decide))
  have Z4184 := (m.poolC true [19, 59] [4] 0 1 (by decide))
  have Z4193 := (m.poolC true [21, 26] [2] 0 0 (by decide))
  have Z4195 := (m.poolC true [21, 26] [4] 0 0 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4206 := (m.poolC true [21, 35] [2] 1 0 (by decide))
  have Z4208 := (m.poolC true [21, 35] [4] 0 1 (by decide))
  have Z4211 := (m.poolC true [21, 37] [4] 0 0 (by decide))
  have Z4212 := (m.poolC true [21, 37] [4] 0 1 (by decide))
  have Z4214 := (m.poolC true [21, 41] [2] 1 0 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4234 := (m.poolC true [21, 50] [2] 1 0 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4315 := (m.poolC true [26, 28] [4] 0 0 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4326 := (m.poolC true [26, 37] [2] 1 0 (by decide))
  have Z4328 := (m.poolC true [26, 37] [4] 0 1 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4339 := (m.poolC true [26, 44] [4] 0 0 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4343 := (m.poolC true [26, 47] [4] 0 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4358 := (m.poolC true [26, 55] [2] 1 0 (by decide))
  have Z4359 := (m.poolC true [26, 55] [4] 0 0 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4374 := (m.poolC true [28, 35] [2] 1 0 (by decide))
  have Z4379 := (m.poolC true [28, 37] [4] 0 0 (by decide))
  have Z4380 := (m.poolC true [28, 37] [4] 0 1 (by decide))
  have Z4382 := (m.poolC true [28, 41] [2] 1 0 (by decide))
  have Z4386 := (m.poolC true [28, 42] [2] 1 0 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4394 := (m.poolC true [28, 47] [2] 1 0 (by decide))
  have Z4402 := (m.poolC true [28, 50] [2] 1 0 (by decide))
  have Z4407 := (m.poolC true [28, 52] [4] 0 0 (by decide))
  have Z4411 := (m.poolC true [28, 55] [4] 0 0 (by decide))
  have Z4414 := (m.poolC true [28, 59] [2] 1 0 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4421 := (m.poolC true [31, 35] [2] 0 0 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4423 := (m.poolC true [31, 35] [4] 0 0 (by decide))
  have Z4424 := (m.poolC true [31, 35] [4] 0 1 (by decide))
  have Z4425 := (m.poolC true [31, 37] [2] 0 0 (by decide))
  have Z4426 := (m.poolC true [31, 37] [2] 1 0 (by decide))
  have Z4427 := (m.poolC true [31, 37] [4] 0 0 (by decide))
  have Z4428 := (m.poolC true [31, 37] [4] 0 1 (by decide))
  have Z4430 := (m.poolC true [31, 41] [2] 1 0 (by decide))
  have Z4431 := (m.poolC true [31, 41] [4] 0 0 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4435 := (m.poolC true [31, 42] [4] 0 0 (by decide))
  have Z4439 := (m.poolC true [31, 44] [4] 0 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4447 := (m.poolC true [31, 49] [4] 0 0 (by decide))
  have Z4450 := (m.poolC true [31, 50] [2] 1 0 (by decide))
  have Z4455 := (m.poolC true [31, 52] [4] 0 0 (by decide))
  have Z4459 := (m.poolC true [31, 55] [4] 0 0 (by decide))
  have Z4463 := (m.poolC true [31, 59] [4] 0 0 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4471 := (m.poolC true [35, 37] [4] 0 0 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4482 := (m.poolC true [35, 44] [2] 1 0 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4498 := (m.poolC true [35, 52] [2] 1 0 (by decide))
  have Z4500 := (m.poolC true [35, 52] [4] 0 1 (by decide))
  have Z4502 := (m.poolC true [35, 55] [2] 1 0 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4514 := (m.poolC true [37, 41] [2] 1 0 (by decide))
  have Z4515 := (m.poolC true [37, 41] [4] 0 0 (by decide))
  have Z4516 := (m.poolC true [37, 41] [4] 0 1 (by decide))
  have Z4518 := (m.poolC true [37, 42] [2] 1 0 (by decide))
  have Z4519 := (m.poolC true [37, 42] [4] 0 0 (by decide))
  have Z4523 := (m.poolC true [37, 44] [4] 0 0 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4526 := (m.poolC true [37, 47] [2] 1 0 (by decide))
  have Z4527 := (m.poolC true [37, 47] [4] 0 0 (by decide))
  have Z4528 := (m.poolC true [37, 47] [4] 0 1 (by decide))
  have Z4530 := (m.poolC true [37, 49] [2] 1 0 (by decide))
  have Z4531 := (m.poolC true [37, 49] [4] 0 0 (by decide))
  have Z4532 := (m.poolC true [37, 49] [4] 0 1 (by decide))
  have Z4535 := (m.poolC true [37, 50] [4] 0 0 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4540 := (m.poolC true [37, 52] [4] 0 1 (by decide))
  have Z4542 := (m.poolC true [37, 55] [2] 1 0 (by decide))
  have Z4543 := (m.poolC true [37, 55] [4] 0 0 (by decide))
  have Z4546 := (m.poolC true [37, 59] [2] 1 0 (by decide))
  have Z4547 := (m.poolC true [37, 59] [4] 0 0 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4558 := (m.poolC true [41, 44] [2] 1 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4566 := (m.poolC true [41, 49] [2] 1 0 (by decide))
  have Z4568 := (m.poolC true [41, 49] [4] 0 1 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4575 := (m.poolC true [41, 52] [4] 0 0 (by decide))
  have Z4578 := (m.poolC true [41, 55] [2] 1 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4583 := (m.poolC true [41, 59] [4] 0 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4591 := (m.poolC true [42, 44] [4] 0 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4595 := (m.poolC true [42, 47] [4] 0 0 (by decide))
  have Z4600 := (m.poolC true [42, 49] [4] 0 1 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4607 := (m.poolC true [42, 52] [4] 0 0 (by decide))
  have Z4610 := (m.poolC true [42, 55] [2] 1 0 (by decide))
  have Z4611 := (m.poolC true [42, 55] [4] 0 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4615 := (m.poolC true [42, 59] [4] 0 0 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4628 := (m.poolC true [44, 49] [4] 0 1 (by decide))
  have Z4630 := (m.poolC true [44, 50] [2] 1 0 (by decide))
  have Z4632 := (m.poolC true [44, 50] [4] 0 1 (by decide))
  have Z4635 := (m.poolC true [44, 52] [4] 0 0 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4639 := (m.poolC true [44, 55] [4] 0 0 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4651 := (m.poolC true [47, 49] [4] 0 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4659 := (m.poolC true [47, 52] [4] 0 0 (by decide))
  have Z4663 := (m.poolC true [47, 55] [4] 0 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4687 := (m.poolC true [49, 59] [4] 0 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4694 := (m.poolC true [50, 52] [2] 1 0 (by decide))
  have Z4698 := (m.poolC true [50, 55] [2] 1 0 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4711 := (m.poolC true [52, 55] [4] 0 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4722 := (m.poolC true [55, 59] [2] 1 0 (by decide))
  have Z4723 := (m.poolC true [55, 59] [4] 0 0 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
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
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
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
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [13, 42, 52] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [19, 21, 52] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [19, 26, 44] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [19, 26, 50] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [19, 28, 49] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [19, 28, 50] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [19, 28, 52] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [19, 31, 50] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [19, 31, 52] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [19, 37, 52] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [19, 41, 50] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [19, 41, 52] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [19, 42, 50] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [19, 44, 49] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [19, 44, 50] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [19, 44, 52] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [19, 52, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [21, 26, 50] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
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
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 52] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 35, 52] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 52] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 52, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 52] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 52, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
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
  have Z5682 := (m.poolC true [35, 44, 50] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [35, 52, 55] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [37, 42, 52] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [37, 50, 52] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [37, 52, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 52, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 52] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 52, 55] [] 0 0 (by decide))
  have Z5918 := (m.poolC false [30] [57, 60] 0 1 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z6004 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6228 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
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
  have Z6288 := (m.poolC false [12, 51] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6409 := (m.poolC false [18, 27] [57] 0 0 (by decide))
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
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [20, 39] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6488 := (m.poolC false [20, 51] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6493 := (m.poolC false [23, 27] [57] 0 0 (by decide))
  have Z6496 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6497 := (m.poolC false [23, 30] [57] 0 0 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6504 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6517 := (m.poolC false [23, 43] [57] 0 0 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6533 := (m.poolC false [27, 30] [57] 0 0 (by decide))
  have Z6536 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6548 := (m.poolC false [27, 36] [60] 0 1 (by decide))
  have Z6552 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6564 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6568 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6585 := (m.poolC false [30, 43] [57] 0 0 (by decide))
  have Z6588 := (m.poolC false [30, 43] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6593 := (m.poolC false [30, 51] [57] 0 0 (by decide))
  have Z6596 := (m.poolC false [30, 51] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6636 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [36, 39] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [36, 43] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [36, 51] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6684 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6700 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [46, 51] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 30] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 20, 30] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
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
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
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
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 10, 30] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 10, 54] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 54] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 30, 34] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 30, 46] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 43, 54] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 10, 54] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [10, 12, 39] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [10, 12, 54] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [10, 20, 39] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 20, 54] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [10, 23, 30] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 20, 30] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 20, 39] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 36] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 46, 54] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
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
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [20, 27, 30] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [20, 27, 46] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [20, 27, 54] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [20, 30, 43] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [20, 30, 46] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [23, 30, 46] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [27, 36, 46] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 46, 54] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [30, 33, 46] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [30, 46, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  intro h28 h31 h38 h52 h63 h64 h76 h80 h82 h84 h90 h93 h94 h96 h99 h102 h127
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u82 := posOk (f:=f) (i:=82) ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mpr h82)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u99 := negOk (f:=f) (i:=99) (fun eq => h99 ((cell (p:=z) (x:=34) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u12 := (R u76 Z546 76)
  have u16 := (R u80 Z758 80)
  have u18 := (R u82 Z864 82)
  have u26 := (R u90 Z1288 90)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u122 := (R u126 (R u121 (R u90 Z2998 90) 121) 126)
  have u61 := (R u63 (R u62 (R u57 Z3125 57) 62) 63)
  have good : Claims4 f s32433 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3828,Z7584,(R u1 Z3 1)⟩,⟨Z924,(R Z4982 u96 96),Z924,Z924⟩,⟨(R Z2080 u102 102),(R Z5542 u93 93),(R Z2080 u102 102),(R Z2080 u102 102)⟩,⟨(R u63 Z2836 63),(R Z6456 u28 28),(R u63 Z2836 63),(R u63 Z2836 63)⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),(R Z4163 u84 84),(R (R Z7746 u28 28) u52 52),(R u71 (R u65 Z221 65) 71)⟩,⟨(R u71 Z1175 71),(R (R (R (R Z5116 u38 38) u84 84) u96 96) u102 102),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨Z2271,(R Z5636 u96 96),Z2271,Z2271⟩,⟨(R u121 Z2962 121),(R Z6741 u99 99),(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R u65 Z428 65),(R Z4447 u96 96),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R (R Z1473 u31 31) u61 61),(R Z5235 u96 96),(R (R Z1473 u31 31) u61 61),(R (R Z1473 u31 31) u61 61)⟩,⟨Z2429,(R (R Z5729 u38 38) u102 102),Z2429,Z2429⟩,⟨Z3325,Z6885,Z3325,Z3325⟩⟩,⟨⟨Z632,Z4635,Z632,Z632⟩,⟨Z1829,(R Z5440 u96 96),Z1829,Z1829⟩,⟨Z2632,Z5841,Z2632,Z2632⟩,⟨Z3596,(R Z7097 u28 28),Z3596,Z3596⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3873,(R (R Z7616 u52 52) u99 99),(R u65 Z25 65)⟩,⟨(R (R (R Z996 u18 18) u28 28) u52 52),(R (R Z5004 u38 38) u102 102),(R (R (R Z996 u18 18) u28 28) u52 52),(R (R (R Z996 u18 18) u28 28) u52 52)⟩,⟨Z2131,(R Z5573 u93 93),Z2131,Z2131⟩,⟨(R Z2875 u127 127),Z6517,(R Z2875 u127 127),(R Z2875 u127 127)⟩⟩,⟨⟨(R u7 Z304 7),Z4214,(R Z7767 u28 28),(R u7 Z304 7)⟩,⟨(R (R Z1229 u84 84) u96 96),(R (R (R Z5144 u38 38) u84 84) u102 102),(R (R Z1229 u84 84) u96 96),(R (R Z1229 u84 84) u96 96)⟩,⟨(R u76 Z2288 76),(R (R Z5661 u38 38) u102 102),(R u76 Z2288 76),(R u76 Z2288 76)⟩,⟨(R u57 Z3034 57),(R Z6762 u52 52),(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨(R u90 (R u76 Z480 76) 90),Z4506,(R u90 (R u76 Z480 76) 90),(R u90 (R u76 Z480 76) 90)⟩,⟨(R (R (R Z1630 u16 16) u31 31) u64 64),Z5255,(R (R (R Z1630 u16 16) u31 31) u64 64),(R (R (R Z1630 u16 16) u31 31) u64 64)⟩,⟨(R (R Z2477 u16 16) u64 64),(R (R Z5750 u38 38) u102 102),(R (R Z2477 u16 16) u64 64),(R (R Z2477 u16 16) u64 64)⟩,⟨Z3380,Z6912,Z3380,Z3380⟩⟩,⟨⟨(R u80 Z682 80),Z4702,(R u80 Z682 80),(R u80 Z682 80)⟩,⟨(R Z1869 u99 99),Z5465,(R Z1869 u99 99),(R Z1869 u99 99)⟩,⟨Z2698,(R Z5996 u31 31),Z2698,Z2698⟩,⟨Z3649,(R Z7153 u99 99),Z3649,Z3649⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z4051 u84 84),(R Z7689 u28 28),(R u1 Z44 1)⟩,⟨Z1080,Z5030,Z1080,Z1080⟩,⟨(R Z2188 u122 122),(R (R (R Z5598 u38 38) u96 96) u102 102),(R Z2188 u122 122),(R Z2188 u122 122)⟩,⟨Z2913,(R Z6588 u31 31),Z2913,Z2913⟩⟩,⟨⟨(R u71 Z330 71),Z4358,(R Z7800 u99 99),(R u71 Z330 71)⟩,⟨(R u90 (R u82 Z1328 82) 90),(R Z5169 u84 84),(R u90 (R u82 Z1328 82) 90),(R u90 (R u82 Z1328 82) 90)⟩,⟨Z2336,Z5685,Z2336,Z2336⟩,⟨(R Z3119 u122 122),(R Z6840 u28 28),(R Z3119 u122 122),(R Z3119 u122 122)⟩⟩,⟨⟨(R u76 Z525 76),(R (R Z4540 u38 38) u102 102),(R u76 Z525 76),(R u76 Z525 76)⟩,⟨Z1720,Z5274,Z1720,Z1720⟩,⟨(R u80 Z2500 80),Z5775,(R u80 Z2500 80),(R u80 Z2500 80)⟩,⟨Z3443,(R Z6972 u28 28),Z3443,Z3443⟩⟩,⟨⟨(R u71 Z746 71),Z4922,(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R u7 Z1981 7),Z5497,(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R Z2744 u61 61),(R Z6136 u31 31),(R Z2744 u61 61),(R Z2744 u61 61)⟩,⟨Z3733,Z7237,Z3733,Z3733⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z4100,(R (R Z7716 u52 52) u99 99),(R u71 (R u65 Z115 65) 71)⟩,⟨Z1129,(R Z5069 u84 84),Z1129,Z1129⟩,⟨Z2242,(R Z5615 u96 96),Z2242,Z2242⟩,⟨(R u57 Z2937 57),Z6688,(R u57 Z2937 57),(R u57 Z2937 57)⟩⟩,⟨⟨(R u71 Z366 71),(R Z4415 u93 93),(R Z7844 u52 52),(R u71 Z366 71)⟩,⟨Z1384,Z5214,Z1384,Z1384⟩,⟨(R u126 Z2384 126),(R (R Z5711 u38 38) u102 102),(R u126 Z2384 126),(R u126 Z2384 126)⟩,⟨(R u126 Z3202 126),Z6860,(R u126 Z3202 126),(R u126 Z3202 126)⟩⟩,⟨⟨(R u80 (R u76 Z584 76) 80),Z4584,(R u80 (R u76 Z584 76) 80),(R u80 (R u76 Z584 76) 80)⟩,⟨Z1762,Z5305,Z1762,Z1762⟩,⟨Z2560,Z5804,Z2560,Z2560⟩,⟨Z3519,(R Z7003 u31 31),Z3519,Z3519⟩⟩,⟨⟨(R u82 (R u65 Z845 65) 82),Z4956,(R u82 (R u65 Z845 65) 82),(R u82 (R u65 Z845 65) 82)⟩,⟨(R Z2024 u99 99),(R Z5522 u93 93),(R Z2024 u99 99),(R Z2024 u99 99)⟩,⟨(R u62 Z2781 62),Z6284,(R u62 Z2781 62),(R u62 Z2781 62)⟩,⟨Z3780,(R Z7288 u52 52),Z3780,Z3780⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z3835,(R Z7591 u28 28),(R u1 Z7 1)⟩,⟨Z943,(R Z4986 u96 96),Z943,Z943⟩,⟨(R u57 Z2086 57),(R Z5546 u93 93),(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u63 Z2843 63),Z6476,(R u63 Z2843 63),(R u63 Z2843 63)⟩⟩,⟨⟨Z247,(R Z4178 u84 84),(R (R Z7751 u28 28) u99 99),Z247⟩,⟨Z1189,(R (R Z5121 u84 84) u96 96),Z1189,Z1189⟩,⟨Z2276,(R Z5645 u96 96),Z2276,Z2276⟩,⟨(R u62 (R u57 Z2970 57) 62),(R Z6746 u52 52),(R u62 (R u57 Z2970 57) 62),(R u62 (R u57 Z2970 57) 62)⟩⟩,⟨⟨Z440,(R Z4463 u96 96),Z440,Z440⟩,⟨(R u62 Z1515 62),(R Z5239 u96 96),(R u62 Z1515 62),(R u62 Z1515 62)⟩,⟨Z2440,(R (R Z5734 u38 38) u102 102),Z2440,Z2440⟩,⟨Z3337,(R Z6891 u28 28),Z3337,Z3337⟩⟩,⟨⟨(R Z649 u93 93),Z4650,(R Z649 u93 93),(R Z649 u93 93)⟩,⟨Z1855,Z5447,Z1855,Z1855⟩,⟨Z2646,Z5848,Z2646,Z2646⟩,⟨Z3616,(R Z7118 u28 28),Z3616,Z3616⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3877,(R Z7633 u28 28),(R u65 Z29 65)⟩,⟨Z1047,(R (R Z5008 u38 38) u102 102),Z1047,Z1047⟩,⟨Z2157,(R Z5579 u93 93),Z2157,Z2157⟩,⟨Z2881,(R (R Z6533 u28 28) u31 31),Z2881,Z2881⟩⟩,⟨⟨(R u7 Z317 7),Z4248,(R Z7772 u31 31),(R u7 Z317 7)⟩,⟨(R (R Z1233 u84 84) u96 96),(R Z5151 u84 84),(R (R Z1233 u84 84) u96 96),(R (R Z1233 u84 84) u96 96)⟩,⟨Z2310,Z5666,Z2310,Z2310⟩,⟨(R u121 Z3058 121),(R Z6808 u28 28),(R u121 Z3058 121),(R u121 Z3058 121)⟩⟩,⟨⟨Z484,(R (R Z4518 u38 38) u102 102),Z484,Z484⟩,⟨(R u1 Z1663 1),(R (R Z5260 u38 38) u102 102),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2482,Z5757,Z2482,Z2482⟩,⟨Z3386,(R Z6922 u28 28),Z3386,Z3386⟩⟩,⟨⟨Z696,Z4723,Z696,Z696⟩,⟨(R Z1895 u38 38),Z5471,(R Z1895 u38 38),(R Z1895 u38 38)⟩,⟨Z2706,Z6020,Z2706,Z2706⟩,⟨Z3665,Z7163,Z3665,Z3665⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z4067 u93 93),(R Z7694 u28 28),(R u65 Z65 65)⟩,⟨(R Z1098 u18 18),Z5043,(R Z1098 u18 18),(R Z1098 u18 18)⟩,⟨Z2198,(R (R (R Z5602 u38 38) u96 96) u102 102),Z2198,Z2198⟩,⟨Z2920,(R Z6600 u31 31),Z2920,Z2920⟩⟩,⟨⟨Z334,(R Z4374 u93 93),Z7812,Z334⟩,⟨Z1361,(R Z5178 u84 84),Z1361,Z1361⟩,⟨Z2345,Z5693,Z2345,Z2345⟩,⟨(R u126 (R u121 Z3155 121) 126),(R Z6845 u28 28),(R u126 (R u121 Z3155 121) 126),(R u126 (R u121 Z3155 121) 126)⟩⟩,⟨⟨Z545,(R (R Z4547 u38 38) u102 102),Z545,Z545⟩,⟨(R Z1735 u38 38),Z5282,(R Z1735 u38 38),(R Z1735 u38 38)⟩,⟨(R u57 Z2512 57),Z5780,(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3456,Z6976,Z3456,Z3456⟩⟩,⟨⟨(R u80 (R u76 Z785 76) 80),(R (R Z4926 u38 38) u102 102),(R u80 (R u76 Z785 76) 80),(R u80 (R u76 Z785 76) 80)⟩,⟨(R u7 Z1990 7),(R (R Z5509 u93 93) u96 96),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨Z2757,Z6224,Z2757,Z2757⟩,⟨Z3741,(R Z7249 u28 28),Z3741,Z3741⟩⟩⟩,⟨⟨⟨Z160,Z4111,(R Z7728 u52 52),Z160⟩,⟨(R u7 Z1141 7),(R Z5094 u84 84),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z2247,(R Z5620 u96 96),Z2247,Z2247⟩,⟨(R u57 Z2945 57),Z6713,(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨(R u71 Z370 71),(R Z4423 u96 96),(R u71 Z370 71),(R u71 Z370 71)⟩,⟨Z1390,Z5220,Z1390,Z1390⟩,⟨(R Z2396 u102 102),(R (R Z5715 u38 38) u102 102),(R Z2396 u102 102),(R Z2396 u102 102)⟩,⟨(R (R u63 (R (R Z3233 u31 31) u61 61) 63) u64 64),(R Z6865 u99 99),(R (R u63 (R (R Z3233 u31 31) u61 61) 63) u64 64),(R (R u63 (R (R Z3233 u31 31) u61 61) 63) u64 64)⟩⟩,⟨⟨(R u76 Z588 76),Z4595,(R u76 Z588 76),(R u76 Z588 76)⟩,⟨Z1787,(R (R Z5418 u93 93) u96 96),Z1787,Z1787⟩,⟨(R (R Z2586 u18 18) u52 52),Z5812,(R (R Z2586 u18 18) u52 52),(R (R Z2586 u18 18) u52 52)⟩,⟨Z3531,(R Z7016 u99 99),Z3531,Z3531⟩⟩,⟨⟨(R u65 Z853 65),(R (R (R Z4968 u38 38) u93 93) u102 102),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z2048,(R Z5527 u93 93),Z2048,Z2048⟩,⟨(R Z2795 u38 38),Z6408,(R Z2795 u38 38),(R Z2795 u38 38)⟩,⟨Z3787,Z7338,Z3787,Z3787⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3859,(R (R Z7595 u28 28) u52 52),(R u1 Z16 1)⟩,⟨(R Z964 u84 84),(R (R Z4991 u38 38) u102 102),(R Z964 u84 84),(R Z964 u84 84)⟩,⟨(R u121 Z2115 121),(R Z5557 u93 93),(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨Z2855,(R Z6493 u28 28),Z2855,Z2855⟩⟩,⟨⟨Z287,Z4193,(R (R Z7757 u28 28) u52 52),Z287⟩,⟨Z1197,(R (R (R Z5127 u38 38) u84 84) u102 102),Z1197,Z1197⟩,⟨Z2280,(R (R Z5653 u38 38) u102 102),Z2280,Z2280⟩,⟨(R u57 Z3020 57),(R Z6754 u28 28),(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R u90 (R u76 Z469 76) 90),Z4478,(R u90 (R u76 Z469 76) 90),(R u90 (R u76 Z469 76) 90)⟩,⟨(R (R (R Z1601 u93 93) u96 96) u127 127),(R Z5243 u96 96),(R (R (R Z1601 u93 93) u96 96) u127 127),(R (R (R Z1601 u93 93) u96 96) u127 127)⟩,⟨(R Z2451 u127 127),(R (R Z5739 u38 38) u102 102),(R Z2451 u127 127),(R Z2451 u127 127)⟩,⟨Z3353,Z6895,Z3353,Z3353⟩⟩,⟨⟨Z657,Z4663,Z657,Z657⟩,⟨Z1860,(R (R Z5454 u38 38) u102 102),Z1860,Z1860⟩,⟨(R Z2662 u99 99),Z5863,(R Z2662 u99 99),(R Z2662 u99 99)⟩,⟨Z3620,(R (R Z7130 u28 28) u99 99),Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3881,(R Z7648 u28 28),(R u65 Z33 65)⟩,⟨Z1062,Z5013,Z1062,Z1062⟩,⟨Z2173,(R Z5588 u96 96),Z2173,Z2173⟩,⟨(R (R Z2900 u52 52) u64 64),(R Z6560 u28 28),(R (R Z2900 u52 52) u64 64),(R (R Z2900 u52 52) u64 64)⟩⟩,⟨⟨(R u71 Z321 71),(R (R Z4326 u38 38) u102 102),(R (R (R Z7780 u31 31) u52 52) u99 99),(R u71 Z321 71)⟩,⟨(R u57 Z1251 57),(R Z5157 u84 84),(R u57 Z1251 57),(R u57 Z1251 57)⟩,⟨(R Z2320 u61 61),Z5672,(R Z2320 u61 61),(R Z2320 u61 61)⟩,⟨Z3071,(R Z6820 u31 31),Z3071,Z3071⟩⟩,⟨⟨(R Z514 u12 12),(R (R Z4526 u38 38) u102 102),(R Z514 u12 12),(R Z514 u12 12)⟩,⟨(R u1 Z1678 1),(R (R Z5264 u38 38) u102 102),(R u1 Z1678 1),(R u1 Z1678 1)⟩,⟨Z2488,Z5763,Z2488,Z2488⟩,⟨Z3413,Z6929,Z3413,Z3413⟩⟩,⟨⟨(R u7 Z720 7),(R (R (R Z4910 u38 38) u84 84) u102 102),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1914,Z5479,Z1914,Z1914⟩,⟨(R Z2716 u84 84),Z6056,(R Z2716 u84 84),(R Z2716 u84 84)⟩,⟨Z3696,(R Z7168 u52 52),Z3696,Z3696⟩⟩⟩,⟨⟨⟨(R u82 (R u65 Z69 65) 82),(R (R Z4080 u38 38) u102 102),(R Z7702 u31 31),(R u82 (R u65 Z69 65) 82)⟩,⟨Z1105,(R (R Z5059 u84 84) u93 93),Z1105,Z1105⟩,⟨Z2221,(R (R (R Z5606 u38 38) u96 96) u102 102),Z2221,Z2221⟩,⟨Z2924,(R Z6652 u99 99),Z2924,Z2924⟩⟩,⟨⟨(R u7 Z340 7),(R Z4386 u93 93),(R Z7823 u99 99),(R u7 Z340 7)⟩,⟨(R (R Z1366 u28 28) u31 31),(R Z5187 u84 84),(R (R Z1366 u28 28) u31 31),(R (R Z1366 u28 28) u31 31)⟩,⟨(R u62 Z2351 62),Z5698,(R u62 Z2351 62),(R u62 Z2351 62)⟩,⟨(R u62 Z3191 62),(R (R Z6849 u31 31) u99 99),(R u62 Z3191 62),(R u62 Z3191 62)⟩⟩,⟨⟨(R u76 Z576 76),Z4562,(R u76 Z576 76),(R u76 Z576 76)⟩,⟨Z1746,Z5289,Z1746,Z1746⟩,⟨(R u121 Z2541 121),Z5786,(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3501,(R Z6990 u52 52),Z3501,Z3501⟩⟩,⟨⟨(R u80 (R u76 Z797 76) 80),Z4931,(R u80 (R u76 Z797 76) 80),(R u80 (R u76 Z797 76) 80)⟩,⟨(R u7 Z1996 7),(R (R Z5513 u93 93) u96 96),(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨Z2766,Z6252,Z2766,Z2766⟩,⟨Z3757,(R (R Z7255 u28 28) u52 52),Z3757,Z3757⟩⟩⟩,⟨⟨⟨(R Z166 u12 12),(R (R Z4140 u84 84) u96 96),(R (R Z7736 u28 28) u31 31),(R Z166 u12 12)⟩,⟨(R u71 Z1161 71),(R (R (R Z5102 u84 84) u93 93) u96 96),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨Z2254,(R Z5625 u96 96),Z2254,Z2254⟩,⟨(R u121 Z2954 121),(R Z6724 u99 99),(R u121 Z2954 121),(R u121 Z2954 121)⟩⟩,⟨⟨(R u1 Z398 1),(R (R (R Z4427 u38 38) u96 96) u102 102),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u90 (R u76 Z1423 76) 90),(R Z5225 u93 93),(R u90 (R u76 Z1423 76) 90),(R u90 (R u76 Z1423 76) 90)⟩,⟨(R u63 Z2407 63),(R (R Z5720 u38 38) u102 102),(R u63 Z2407 63),(R u63 Z2407 63)⟩,⟨(R u126 Z3302 126),Z6874,(R u126 Z3302 126),(R u126 Z3302 126)⟩⟩,⟨⟨(R u76 Z592 76),Z4610,(R u76 Z592 76),(R u76 Z592 76)⟩,⟨Z1791,(R Z5429 u93 93),Z1791,Z1791⟩,⟨Z2598,Z5821,Z2598,Z2598⟩,⟨Z3574,(R Z7032 u52 52),Z3574,Z3574⟩⟩,⟨⟨(R u82 Z897 82),(R Z4972 u93 93),(R u82 Z897 82),(R u82 Z897 82)⟩,⟨Z2062,(R (R (R Z5533 u38 38) u93 93) u102 102),Z2062,Z2062⟩,⟨(R u126 Z2809 126),Z6420,(R u126 Z2809 126),(R u126 Z2809 126)⟩,⟨Z3808,(R Z7357 u28 28),Z3808,Z3808⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3863,Z7608,(R u65 Z20 65)⟩,⟨Z969,Z4997,Z969,Z969⟩,⟨(R u121 Z2123 121),(R Z5563 u93 93),(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨Z2864,Z6504,Z2864,Z2864⟩⟩,⟨⟨(R Z296 u102 102),Z4206,(R Z7763 u28 28),(R Z296 u102 102)⟩,⟨Z1205,(R (R (R Z5139 u38 38) u84 84) u102 102),Z1205,Z1205⟩,⟨(R u76 Z2284 76),(R (R Z5657 u38 38) u102 102),(R u76 Z2284 76),(R u76 Z2284 76)⟩,⟨(R u63 (R u57 Z3030 57) 63),Z6758,(R u63 (R u57 Z3030 57) 63),(R u63 (R u57 Z3030 57) 63)⟩⟩,⟨⟨(R u90 Z476 90),Z4494,(R u90 Z476 90),(R u90 Z476 90)⟩,⟨(R (R Z1605 u93 93) u127 127),Z5248,(R (R Z1605 u93 93) u127 127),(R (R Z1605 u93 93) u127 127)⟩,⟨Z2455,(R (R Z5744 u38 38) u102 102),Z2455,Z2455⟩,⟨Z3372,(R Z6899 u52 52),Z3372,Z3372⟩⟩,⟨⟨(R Z676 u16 16),Z4687,(R Z676 u16 16),(R Z676 u16 16)⟩,⟨(R Z1865 u99 99),(R (R Z5458 u38 38) u102 102),(R Z1865 u99 99),(R Z1865 u99 99)⟩,⟨Z2693,Z5980,Z2693,Z2693⟩,⟨Z3642,(R Z7145 u99 99),Z3642,Z3642⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3885,(R Z7656 u31 31),(R u1 Z37 1)⟩,⟨(R Z1074 u93 93),Z5021,(R Z1074 u93 93),(R Z1074 u93 93)⟩,⟨(R Z2183 u122 122),(R Z5592 u96 96),(R Z2183 u122 122),(R Z2183 u122 122)⟩,⟨Z2909,(R (R Z6576 u31 31) u99 99),Z2909,Z2909⟩⟩,⟨⟨(R u71 Z326 71),Z4339,(R (R Z7792 u31 31) u52 52),(R u71 Z326 71)⟩,⟨(R u121 Z1276 121),(R Z5165 u84 84),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2326,Z5680,Z2326,Z2326⟩,⟨(R (R (R Z3097 u28 28) u52 52) u64 64),(R Z6832 u99 99),(R (R (R Z3097 u28 28) u52 52) u64 64),(R (R (R Z3097 u28 28) u52 52) u64 64)⟩⟩,⟨⟨Z519,(R (R Z4531 u38 38) u102 102),Z519,Z519⟩,⟨(R u65 Z1703 65),Z5269,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R u80 Z2493 80),Z5770,(R u80 Z2493 80),(R u80 Z2493 80)⟩,⟨Z3425,(R Z6961 u28 28),Z3425,Z3425⟩⟩,⟨⟨(R u80 (R u71 Z739 71) 80),(R Z4914 u84 84),(R u80 (R u71 Z739 71) 80),(R u80 (R u71 Z739 71) 80)⟩,⟨(R Z1921 u102 102),Z5485,(R Z1921 u102 102),(R Z1921 u102 102)⟩,⟨Z2723,Z6084,Z2723,Z2723⟩,⟨Z3713,Z7187,Z3713,Z3713⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z4091,Z7708,(R u7 (R u1 Z89 1) 7)⟩,⟨(R u82 Z1114 82),(R Z5064 u84 84),(R u82 Z1114 82),(R u82 Z1114 82)⟩,⟨Z2238,(R Z5611 u96 96),Z2238,Z2238⟩,⟨Z2928,(R Z6668 u52 52),Z2928,Z2928⟩⟩,⟨⟨(R u80 (R u71 Z362 71) 80),(R Z4402 u93 93),(R (R Z7828 u52 52) u99 99),(R u80 (R u71 Z362 71) 80)⟩,⟨Z1374,(R Z5209 u96 96),Z1374,Z1374⟩,⟨(R u62 Z2364 62),Z5703,(R u62 Z2364 62),(R u62 Z2364 62)⟩,⟨(R u126 Z3195 126),(R (R Z6854 u31 31) u52 52),(R u126 Z3195 126),(R u126 Z3195 126)⟩⟩,⟨⟨(R u76 Z580 76),Z4575,(R u76 Z580 76),(R u76 Z580 76)⟩,⟨Z1758,Z5296,Z1758,Z1758⟩,⟨(R u121 Z2548 121),Z5796,(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3510,(R Z6997 u28 28),Z3510,Z3510⟩⟩,⟨⟨Z811,Z4935,Z811,Z811⟩,⟨(R u71 Z2013 71),(R (R Z5517 u93 93) u96 96),(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨Z2771,(R Z6268 u99 99),Z2771,Z2771⟩,⟨Z3763,(R (R Z7263 u31 31) u52 52),Z3763,Z3763⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R Z4151 u84 84),(R (R Z7740 u28 28) u31 31),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u71 Z1169 71),(R (R Z5109 u84 84) u93 93),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R Z2266 u12 12),(R Z5629 u96 96),(R Z2266 u12 12),(R Z2266 u12 12)⟩,⟨(R u121 Z2958 121),Z6735,(R u121 Z2958 121),(R u121 Z2958 121)⟩⟩,⟨⟨(R u65 Z421 65),(R Z4434 u96 96),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R (R Z1469 u31 31) u61 61),(R Z5230 u93 93),(R (R Z1469 u31 31) u61 61),(R (R Z1469 u31 31) u61 61)⟩,⟨(R u63 Z2413 63),(R (R Z5725 u38 38) u102 102),(R u63 Z2413 63),(R u63 Z2413 63)⟩,⟨Z3319,(R Z6879 u52 52),Z3319,Z3319⟩⟩,⟨⟨Z615,Z4623,Z615,Z615⟩,⟨Z1822,(R Z5435 u96 96),Z1822,Z1822⟩,⟨(R Z2607 u122 122),Z5829,(R Z2607 u122 122),(R Z2607 u122 122)⟩,⟨Z3591,(R Z7044 u31 31),Z3591,Z3591⟩⟩,⟨⟨(R u82 Z909 82),(R Z4977 u93 93),(R u82 Z909 82),(R u82 Z909 82)⟩,⟨Z2076,(R (R (R Z5537 u38 38) u93 93) u102 102),Z2076,Z2076⟩,⟨Z2826,Z6436,Z2826,Z2826⟩,⟨Z3823,Z7396,Z3823,Z3823⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3829,(R (R Z7588 u28 28) u31 31),(R u1 Z4 1)⟩,⟨Z926,(R Z4983 u96 96),Z926,Z926⟩,⟨Z2081,(R Z5543 u93 93),Z2081,Z2081⟩,⟨Z2838,(R Z6460 u31 31),Z2838,Z2838⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),(R Z4168 u84 84),(R Z7747 u28 28),(R u71 (R u65 Z231 65) 71)⟩,⟨Z1177,(R (R Z5117 u84 84) u96 96),Z1177,Z1177⟩,⟨(R u76 Z2272 76),(R Z5641 u96 96),(R u76 Z2272 76),(R u76 Z2272 76)⟩,⟨(R u121 Z2963 121),Z6743,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R u65 Z430 65),(R Z4450 u96 96),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u62 Z1504 62),(R (R (R Z5236 u38 38) u96 96) u102 102),(R u62 Z1504 62),(R u62 Z1504 62)⟩,⟨Z2431,(R (R Z5730 u38 38) u102 102),Z2431,Z2431⟩,⟨Z3326,Z6888,Z3326,Z3326⟩⟩,⟨⟨Z638,Z4636,Z638,Z638⟩,⟨Z1831,(R Z5441 u96 96),Z1831,Z1831⟩,⟨(R Z2635 u52 52),Z5843,(R Z2635 u52 52),(R Z2635 u52 52)⟩,⟨Z3613,Z7099,Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3874,Z7623,(R u65 Z26 65)⟩,⟨Z1023,(R (R Z5005 u38 38) u102 102),Z1023,Z1023⟩,⟨Z2136,(R Z5575 u93 93),Z2136,Z2136⟩,⟨(R Z2876 u127 127),Z6524,(R Z2876 u127 127),(R Z2876 u127 127)⟩⟩,⟨⟨(R u7 Z306 7),Z4227,(R (R Z7768 u28 28) u52 52),(R u7 Z306 7)⟩,⟨(R (R Z1230 u84 84) u96 96),(R (R (R Z5145 u38 38) u84 84) u102 102),(R (R Z1230 u84 84) u96 96),(R (R Z1230 u84 84) u96 96)⟩,⟨Z2289,Z5663,Z2289,Z2289⟩,⟨(R u121 Z3046 121),(R Z6772 u99 99),(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨(R u76 Z481 76),(R (R Z4514 u38 38) u102 102),(R u76 Z481 76),(R u76 Z481 76)⟩,⟨(R (R (R (R Z1631 u16 16) u28 28) u31 31) u64 64),Z5256,(R (R (R (R Z1631 u16 16) u28 28) u31 31) u64 64),(R (R (R (R Z1631 u16 16) u28 28) u31 31) u64 64)⟩,⟨(R (R Z2478 u16 16) u64 64),Z5753,(R (R Z2478 u16 16) u64 64),(R (R Z2478 u16 16) u64 64)⟩,⟨Z3382,Z6916,Z3382,Z3382⟩⟩,⟨⟨Z683,Z4711,Z683,Z683⟩,⟨Z1871,Z5467,Z1871,Z1871⟩,⟨Z2700,(R Z6004 u99 99),Z2700,Z2700⟩,⟨Z3651,(R Z7154 u99 99),Z3651,Z3651⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4055,(R (R Z7690 u28 28) u99 99),(R u65 Z62 65)⟩,⟨Z1090,Z5031,Z1090,Z1090⟩,⟨Z2189,(R (R (R Z5599 u38 38) u96 96) u102 102),Z2189,Z2189⟩,⟨Z2914,(R Z6592 u31 31),Z2914,Z2914⟩⟩,⟨⟨(R u71 Z331 71),Z4359,(R (R Z7801 u52 52) u99 99),(R u71 Z331 71)⟩,⟨(R (R (R u90 Z1337 90) u94 94) u122 122),(R Z5172 u84 84),(R (R (R u90 Z1337 90) u94 94) u122 122),(R (R (R u90 Z1337 90) u94 94) u122 122)⟩,⟨Z2339,Z5687,Z2339,Z2339⟩,⟨(R Z3120 u122 122),(R (R Z6841 u28 28) u99 99),(R Z3120 u122 122),(R Z3120 u122 122)⟩⟩,⟨⟨(R u76 Z526 76),(R (R Z4542 u38 38) u102 102),(R u76 Z526 76),(R u76 Z526 76)⟩,⟨Z1726,Z5275,Z1726,Z1726⟩,⟨Z2501,Z5776,Z2501,Z2501⟩,⟨Z3445,(R Z6973 u31 31),Z3445,Z3445⟩⟩,⟨⟨(R u71 Z748 71),(R Z4923 u93 93),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨(R u7 Z1984 7),Z5500,(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R Z2745 u61 61),Z6184,(R Z2745 u61 61),(R Z2745 u61 61)⟩,⟨Z3735,(R Z7238 u28 28),Z3735,Z3735⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z4102,Z7723,(R u71 (R u65 Z125 65) 71)⟩,⟨(R u7 Z1132 7),(R Z5071 u84 84),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z2243,(R Z5617 u96 96),Z2243,Z2243⟩,⟨(R u57 Z2939 57),Z6700,(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨(R u71 Z367 71),(R Z4416 u93 93),(R Z7849 u52 52),(R u71 Z367 71)⟩,⟨Z1385,Z5215,Z1385,Z1385⟩,⟨(R u126 Z2386 126),(R (R Z5712 u38 38) u102 102),(R u126 Z2386 126),(R u126 Z2386 126)⟩,⟨(R u126 Z3207 126),(R Z6861 u52 52),(R u126 Z3207 126),(R u126 Z3207 126)⟩⟩,⟨⟨(R u80 (R u76 Z585 76) 80),Z4590,(R u80 (R u76 Z585 76) 80),(R u80 (R u76 Z585 76) 80)⟩,⟨(R Z1763 u102 102),Z5307,(R Z1763 u102 102),(R Z1763 u102 102)⟩,⟨(R Z2581 u52 52),Z5805,(R Z2581 u52 52),(R Z2581 u52 52)⟩,⟨Z3521,(R Z7004 u31 31),Z3521,Z3521⟩⟩,⟨⟨(R u82 (R u65 Z847 65) 82),Z4958,(R u82 (R u65 Z847 65) 82),(R u82 (R u65 Z847 65) 82)⟩,⟨Z2030,(R Z5523 u93 93),Z2030,Z2030⟩,⟨(R u62 Z2783 62),(R Z6288 u52 52),(R u62 Z2783 62),(R u62 Z2783 62)⟩,⟨Z3782,(R Z7322 u28 28),Z3782,Z3782⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3837,(R Z7592 u28 28),(R u1 Z12 1)⟩,⟨Z954,(R Z4987 u96 96),Z954,Z954⟩,⟨(R u57 Z2089 57),(R Z5548 u93 93),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨Z2848,Z6484,Z2848,Z2848⟩⟩,⟨⟨Z268,(R Z4182 u84 84),(R (R (R Z7752 u28 28) u52 52) u99 99),Z268⟩,⟨Z1191,(R (R Z5122 u84 84) u96 96),Z1191,Z1191⟩,⟨(R u76 Z2277 76),(R Z5647 u96 96),(R u76 Z2277 76),(R u76 Z2277 76)⟩,⟨(R u62 (R u57 Z2971 57) 62),Z6747,(R u62 (R u57 Z2971 57) 62),(R u62 (R u57 Z2971 57) 62)⟩⟩,⟨⟨(R (R Z461 u12 12) u26 26),(R Z4464 u96 96),(R (R Z461 u12 12) u26 26),(R (R Z461 u12 12) u26 26)⟩,⟨(R u62 Z1516 62),(R Z5240 u96 96),(R u62 Z1516 62),(R u62 Z1516 62)⟩,⟨(R Z2448 u127 127),(R (R Z5735 u38 38) u102 102),(R Z2448 u127 127),(R Z2448 u127 127)⟩,⟨Z3339,(R Z6892 u31 31),Z3339,Z3339⟩⟩,⟨⟨(R Z650 u93 93),Z4651,(R Z650 u93 93),(R Z650 u93 93)⟩,⟨Z1856,Z5449,Z1856,Z1856⟩,⟨Z2648,Z5850,Z2648,Z2648⟩,⟨Z3617,Z7120,Z3617,Z3617⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3878,(R Z7634 u31 31),(R u65 Z30 65)⟩,⟨Z1049,(R (R Z5009 u38 38) u102 102),Z1049,Z1049⟩,⟨Z2159,(R Z5581 u93 93),Z2159,Z2159⟩,⟨Z2888,(R (R Z6536 u28 28) u31 31),Z2888,Z2888⟩⟩,⟨⟨(R u71 Z318 71),(R Z4315 u93 93),(R Z7773 u31 31),(R u71 Z318 71)⟩,⟨(R (R Z1234 u84 84) u96 96),(R Z5152 u84 84),(R (R Z1234 u84 84) u96 96),(R (R Z1234 u84 84) u96 96)⟩,⟨(R Z2316 u61 61),Z5667,(R Z2316 u61 61),(R Z2316 u61 61)⟩,⟨(R u121 Z3059 121),(R Z6811 u99 99),(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨(R u90 Z485 90),(R (R Z4519 u38 38) u102 102),(R u90 Z485 90),(R u90 Z485 90)⟩,⟨(R u1 Z1666 1),(R (R Z5261 u38 38) u102 102),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R u80 Z2484 80),Z5758,(R u80 Z2484 80),(R u80 Z2484 80)⟩,⟨Z3388,(R Z6923 u31 31),Z3388,Z3388⟩⟩,⟨⟨(R Z703 u94 94),(R Z4904 u84 84),(R Z703 u94 94),(R Z703 u94 94)⟩,⟨Z1897,Z5473,Z1897,Z1897⟩,⟨Z2709,Z6032,Z2709,Z2709⟩,⟨Z3689,Z7164,Z3689,Z3689⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z4071 u96 96),(R (R Z7695 u28 28) u52 52),(R u65 Z66 65)⟩,⟨Z1100,Z5044,Z1100,Z1100⟩,⟨Z2207,(R (R (R Z5603 u38 38) u96 96) u102 102),Z2207,Z2207⟩,⟨Z2921,(R Z6632 u99 99),Z2921,Z2921⟩⟩,⟨⟨(R u7 Z335 7),(R (R (R Z4379 u38 38) u93 93) u102 102),(R Z7813 u52 52),(R u7 Z335 7)⟩,⟨(R (R Z1362 u28 28) u31 31),(R Z5181 u84 84),(R (R Z1362 u28 28) u31 31),(R (R Z1362 u28 28) u31 31)⟩,⟨Z2346,Z5694,Z2346,Z2346⟩,⟨(R u126 (R u121 Z3156 121) 126),(R (R Z6846 u28 28) u52 52),(R u126 (R u121 Z3156 121) 126),(R u126 (R u121 Z3156 121) 126)⟩⟩,⟨⟨(R u80 (R u76 Z573 76) 80),(R (R Z4548 u38 38) u102 102),(R u80 (R u76 Z573 76) 80),(R u80 (R u76 Z573 76) 80)⟩,⟨Z1736,Z5285,Z1736,Z1736⟩,⟨(R u57 Z2518 57),Z5781,(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3458,Z6978,Z3458,Z3458⟩⟩,⟨⟨(R u80 Z788 80),Z4927,(R u80 Z788 80),(R u80 Z788 80)⟩,⟨(R u7 Z1992 7),(R (R (R (R Z5510 u38 38) u93 93) u96 96) u102 102),(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨Z2758,(R Z6228 u52 52),Z2758,Z2758⟩,⟨Z3752,(R (R Z7250 u28 28) u99 99),Z3752,Z3752⟩⟩⟩,⟨⟨⟨(R Z162 u12 12),Z4114,(R (R Z7733 u28 28) u31 31),(R Z162 u12 12)⟩,⟨(R u7 Z1145 7),(R Z5096 u84 84),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨Z2248,(R Z5621 u96 96),Z2248,Z2248⟩,⟨(R u57 Z2946 57),Z6719,(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨Z387,(R Z4424 u96 96),Z387,Z387⟩,⟨Z1391,(R (R Z5222 u93 93) u96 96),Z1391,Z1391⟩,⟨Z2401,(R (R Z5717 u38 38) u102 102),Z2401,Z2401⟩,⟨(R (R u63 (R (R Z3234 u31 31) u61 61) 63) u64 64),(R Z6866 u99 99),(R (R u63 (R (R Z3234 u31 31) u61 61) 63) u64 64),(R (R u63 (R (R Z3234 u31 31) u61 61) 63) u64 64)⟩⟩,⟨⟨(R u80 (R u76 Z589 76) 80),Z4600,(R u80 (R u76 Z589 76) 80),(R u80 (R u76 Z589 76) 80)⟩,⟨Z1788,(R Z5419 u93 93),Z1788,Z1788⟩,⟨Z2589,Z5814,Z2589,Z2589⟩,⟨Z3545,(R Z7025 u52 52),Z3545,Z3545⟩⟩,⟨⟨(R u65 Z854 65),(R Z4969 u93 93),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R Z2052 u38 38),(R Z5528 u93 93),(R Z2052 u38 38),(R Z2052 u38 38)⟩,⟨(R u126 Z2800 126),(R Z6409 u28 28),(R u126 Z2800 126),(R u126 Z2800 126)⟩,⟨Z3789,Z7350,Z3789,Z3789⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3860,(R Z7596 u28 28),(R u1 Z17 1)⟩,⟨(R Z966 u84 84),Z4992,(R Z966 u84 84),(R Z966 u84 84)⟩,⟨(R u121 Z2117 121),(R Z5560 u93 93),(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨Z2857,(R Z6496 u28 28),Z2857,Z2857⟩⟩,⟨⟨Z290,Z4195,(R Z7759 u28 28),Z290⟩,⟨Z1199,(R Z5133 u84 84),Z1199,Z1199⟩,⟨(R u76 Z2281 76),(R (R Z5654 u38 38) u102 102),(R u76 Z2281 76),(R u76 Z2281 76)⟩,⟨(R u57 Z3021 57),(R Z6755 u31 31),(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨(R u76 Z470 76),Z4482,(R u76 Z470 76),(R u76 Z470 76)⟩,⟨(R (R (R Z1602 u93 93) u96 96) u127 127),(R Z5244 u96 96),(R (R (R Z1602 u93 93) u96 96) u127 127),(R (R (R Z1602 u93 93) u96 96) u127 127)⟩,⟨(R Z2452 u127 127),(R (R Z5740 u38 38) u102 102),(R Z2452 u127 127),(R Z2452 u127 127)⟩,⟨Z3355,Z6896,Z3355,Z3355⟩⟩,⟨⟨Z669,Z4666,Z669,Z669⟩,⟨Z1861,(R (R Z5455 u38 38) u102 102),Z1861,Z1861⟩,⟨(R Z2663 u99 99),(R Z5918 u31 31),(R Z2663 u99 99),(R Z2663 u99 99)⟩,⟨Z3633,(R Z7132 u28 28),Z3633,Z3633⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3882,(R Z7649 u28 28),(R u65 Z34 65)⟩,⟨(R Z1070 u93 93),Z5014,(R Z1070 u93 93),(R Z1070 u93 93)⟩,⟨Z2175,(R Z5589 u96 96),Z2175,Z2175⟩,⟨(R (R Z2904 u52 52) u64 64),(R (R Z6564 u28 28) u52 52),(R (R Z2904 u52 52) u64 64),(R (R Z2904 u52 52) u64 64)⟩⟩,⟨⟨(R u71 Z322 71),(R (R Z4328 u38 38) u102 102),(R Z7787 u31 31),(R u71 Z322 71)⟩,⟨(R u121 (R u90 Z1265 90) 121),(R Z5158 u84 84),(R u121 (R u90 Z1265 90) 121),(R u121 (R u90 Z1265 90) 121)⟩,⟨(R Z2321 u61 61),Z5673,(R Z2321 u61 61),(R Z2321 u61 61)⟩,⟨(R (R Z3092 u52 52) u64 64),(R Z6829 u28 28),(R (R Z3092 u52 52) u64 64),(R (R Z3092 u52 52) u64 64)⟩⟩,⟨⟨(R Z515 u12 12),(R (R Z4527 u38 38) u102 102),(R Z515 u12 12),(R Z515 u12 12)⟩,⟨(R u65 Z1692 65),(R (R Z5265 u38 38) u102 102),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u80 Z2489 80),Z5765,(R u80 Z2489 80),(R u80 Z2489 80)⟩,⟨Z3415,(R Z6930 u52 52),Z3415,Z3415⟩⟩,⟨⟨(R u7 Z723 7),(R Z4911 u84 84),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R Z1918 u102 102),Z5482,(R Z1918 u102 102),(R Z1918 u102 102)⟩,⟨(R Z2717 u84 84),Z6060,(R Z2717 u84 84),(R Z2717 u84 84)⟩,⟨Z3707,(R Z7170 u52 52),Z3707,Z3707⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4083,(R (R Z7703 u31 31) u52 52),(R u65 Z70 65)⟩,⟨(R u82 Z1108 82),(R (R Z5060 u84 84) u96 96),(R u82 Z1108 82),(R u82 Z1108 82)⟩,⟨Z2234,(R Z5608 u96 96),Z2234,Z2234⟩,⟨Z2925,Z6656,Z2925,Z2925⟩⟩,⟨⟨(R u7 Z341 7),(R Z4391 u93 93),(R Z7824 u99 99),(R u7 Z341 7)⟩,⟨Z1368,(R Z5188 u84 84),Z1368,Z1368⟩,⟨(R u62 Z2354 62),Z5699,(R u62 Z2354 62),(R u62 Z2354 62)⟩,⟨(R u62 Z3192 62),(R Z6851 u31 31),(R u62 Z3192 62),(R u62 Z3192 62)⟩⟩,⟨⟨(R u80 (R u76 Z577 76) 80),Z4566,(R u80 (R u76 Z577 76) 80),(R u80 (R u76 Z577 76) 80)⟩,⟨Z1752,Z5290,Z1752,Z1752⟩,⟨(R u121 Z2542 121),Z5790,(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3503,(R (R Z6992 u28 28) u31 31),Z3503,Z3503⟩⟩,⟨⟨(R u80 Z799 80),Z4932,(R u80 Z799 80),(R u80 Z799 80)⟩,⟨(R u7 Z1997 7),(R (R Z5514 u93 93) u96 96),(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨Z2767,(R Z6256 u28 28),Z2767,Z2767⟩,⟨Z3759,(R Z7256 u28 28),Z3759,Z3759⟩⟩⟩,⟨⟨⟨(R u76 Z185 76),(R Z4142 u84 84),(R (R Z7737 u28 28) u31 31),(R u76 Z185 76)⟩,⟨(R u71 Z1163 71),(R (R Z5103 u84 84) u93 93),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨Z2256,(R Z5626 u96 96),Z2256,Z2256⟩,⟨(R u121 Z2955 121),Z6726,(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R u1 Z402 1),(R (R (R Z4428 u38 38) u96 96) u102 102),(R u1 Z402 1),(R u1 Z402 1)⟩,⟨(R u90 Z1424 90),(R Z5226 u93 93),(R u90 Z1424 90),(R u90 Z1424 90)⟩,⟨Z2408,(R (R Z5721 u38 38) u102 102),Z2408,Z2408⟩,⟨(R u126 Z3304 126),Z6875,(R u126 Z3304 126),(R u126 Z3304 126)⟩⟩,⟨⟨(R u76 Z596 76),Z4611,(R u76 Z596 76),(R u76 Z596 76)⟩,⟨Z1818,(R Z5431 u96 96),Z1818,Z1818⟩,⟨(R u82 Z2599 82),Z5823,(R u82 Z2599 82),(R u82 Z2599 82)⟩,⟨Z3575,Z7033,Z3575,Z3575⟩⟩,⟨⟨(R u90 (R u82 Z899 82) 90),(R Z4973 u93 93),(R u90 (R u82 Z899 82) 90),(R u90 (R u82 Z899 82) 90)⟩,⟨Z2064,(R (R (R Z5534 u38 38) u93 93) u102 102),Z2064,Z2064⟩,⟨(R u126 Z2813 126),(R Z6424 u99 99),(R u126 Z2813 126),(R u126 Z2813 126)⟩,⟨Z3809,(R (R Z7360 u28 28) u52 52),Z3809,Z3809⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3864,(R Z7613 u99 99),(R u65 Z21 65)⟩,⟨Z976,Z5000,Z976,Z976⟩,⟨(R u121 Z2125 121),(R Z5564 u93 93),(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R Z2872 u127 127),(R Z6508 u99 99),(R Z2872 u127 127),(R Z2872 u127 127)⟩⟩,⟨⟨(R Z297 u102 102),Z4208,(R (R Z7764 u28 28) u52 52),(R Z297 u102 102)⟩,⟨Z1206,(R (R (R Z5140 u38 38) u84 84) u102 102),Z1206,Z1206⟩,⟨Z2285,(R (R Z5658 u38 38) u102 102),Z2285,Z2285⟩,⟨(R u63 (R u57 Z3031 57) 63),Z6759,(R u63 (R u57 Z3031 57) 63),(R u63 (R u57 Z3031 57) 63)⟩⟩,⟨⟨(R u76 Z477 76),Z4498,(R u76 Z477 76),(R u76 Z477 76)⟩,⟨(R (R (R Z1627 u16 16) u28 28) u31 31),Z5251,(R (R (R Z1627 u16 16) u28 28) u31 31),(R (R (R Z1627 u16 16) u28 28) u31 31)⟩,⟨Z2456,(R (R Z5745 u38 38) u102 102),Z2456,Z2456⟩,⟨Z3373,Z6900,Z3373,Z3373⟩⟩,⟨⟨Z677,Z4688,Z677,Z677⟩,⟨(R Z1866 u99 99),(R (R Z5460 u38 38) u102 102),(R Z1866 u99 99),(R Z1866 u99 99)⟩,⟨Z2694,Z5984,Z2694,Z2694⟩,⟨Z3644,Z7147,Z3644,Z3644⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3886,(R Z7657 u31 31),(R u1 Z39 1)⟩,⟨(R Z1075 u93 93),Z5022,(R Z1075 u93 93),(R Z1075 u93 93)⟩,⟨(R Z2185 u122 122),(R Z5593 u96 96),(R Z2185 u122 122),(R Z2185 u122 122)⟩,⟨Z2910,(R Z6580 u31 31),Z2910,Z2910⟩⟩,⟨⟨(R u71 Z327 71),Z4342,(R (R Z7794 u31 31) u52 52),(R u71 Z327 71)⟩,⟨(R u121 Z1277 121),(R Z5166 u84 84),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2330,Z5681,Z2330,Z2330⟩,⟨Z3114,Z6834,Z3114,Z3114⟩⟩,⟨⟨(R u76 Z520 76),(R (R Z4532 u38 38) u102 102),(R u76 Z520 76),(R u76 Z520 76)⟩,⟨(R u65 Z1704 65),Z5270,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R u80 Z2495 80),Z5771,(R u80 Z2495 80),(R u80 Z2495 80)⟩,⟨Z3427,Z6963,Z3427,Z3427⟩⟩,⟨⟨(R u80 (R u71 Z740 71) 80),(R Z4915 u84 84),(R u80 (R u71 Z740 71) 80),(R u80 (R u71 Z740 71) 80)⟩,⟨(R Z1922 u102 102),Z5486,(R Z1922 u102 102),(R Z1922 u102 102)⟩,⟨Z2726,Z6092,Z2726,Z2726⟩,⟨Z3716,Z7216,Z3716,Z3716⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4094,(R Z7713 u99 99),(R u7 (R u1 Z99 1) 7)⟩,⟨(R u82 Z1115 82),(R Z5065 u84 84),(R u82 Z1115 82),(R u82 Z1115 82)⟩,⟨(R Z2239 u99 99),(R Z5612 u96 96),(R Z2239 u99 99),(R Z2239 u99 99)⟩,⟨Z2929,Z6672,Z2929,Z2929⟩⟩,⟨⟨(R u71 Z363 71),(R Z4407 u93 93),(R (R Z7830 u52 52) u99 99),(R u71 Z363 71)⟩,⟨Z1375,Z5210,Z1375,Z1375⟩,⟨(R u62 Z2367 62),(R (R Z5708 u38 38) u102 102),(R u62 Z2367 62),(R u62 Z2367 62)⟩,⟨(R u126 Z3197 126),(R Z6856 u99 99),(R u126 Z3197 126),(R u126 Z3197 126)⟩⟩,⟨⟨(R u76 Z581 76),Z4578,(R u76 Z581 76),(R u76 Z581 76)⟩,⟨(R Z1759 u102 102),Z5299,(R Z1759 u102 102),(R Z1759 u102 102)⟩,⟨(R u121 Z2550 121),Z5798,(R u121 Z2550 121),(R u121 Z2550 121)⟩,⟨Z3512,(R (R Z6999 u28 28) u52 52),Z3512,Z3512⟩⟩,⟨⟨(R u1 Z823 1),(R Z4952 u93 93),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R u71 Z2018 71),(R (R Z5518 u93 93) u96 96),(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨Z2772,Z6272,Z2772,Z2772⟩,⟨Z3775,Z7268,Z3775,Z3775⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R Z4154 u84 84),(R (R Z7741 u28 28) u99 99),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u71 Z1171 71),(R (R Z5110 u84 84) u93 93),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R Z2267 u12 12),(R Z5632 u96 96),(R Z2267 u12 12),(R Z2267 u12 12)⟩,⟨(R u121 Z2959 121),Z6737,(R u121 Z2959 121),(R u121 Z2959 121)⟩⟩,⟨⟨(R u65 Z422 65),(R Z4435 u96 96),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R (R Z1470 u31 31) u61 61),(R Z5231 u93 93),(R (R Z1470 u31 31) u61 61),(R (R Z1470 u31 31) u61 61)⟩,⟨(R u63 Z2417 63),(R (R Z5726 u38 38) u102 102),(R u63 Z2417 63),(R u63 Z2417 63)⟩,⟨Z3322,Z6880,Z3322,Z3322⟩⟩,⟨⟨Z620,Z4628,Z620,Z620⟩,⟨Z1823,(R Z5436 u96 96),Z1823,Z1823⟩,⟨Z2613,Z5830,Z2613,Z2613⟩,⟨Z3593,Z7045,Z3593,Z3593⟩⟩,⟨⟨(R u90 (R u82 Z910 82) 90),(R Z4979 u96 96),(R u90 (R u82 Z910 82) 90),(R u90 (R u82 Z910 82) 90)⟩,⟨(R Z2077 u102 102),(R (R (R Z5538 u38 38) u93 93) u102 102),(R Z2077 u102 102),(R Z2077 u102 102)⟩,⟨(R u63 Z2827 63),Z6440,(R u63 Z2827 63),(R u63 Z2827 63)⟩,⟨Z3824,(R Z7568 u28 28),Z3824,Z3824⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3830,(R Z7589 u28 28),(R u1 Z5 1)⟩,⟨Z938,(R Z4984 u96 96),Z938,Z938⟩,⟨(R Z2082 u102 102),(R Z5544 u93 93),(R Z2082 u102 102),(R Z2082 u102 102)⟩,⟨(R u63 Z2839 63),(R Z6468 u99 99),(R u63 Z2839 63),(R u63 Z2839 63)⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),(R Z4171 u84 84),(R (R Z7749 u28 28) u99 99),(R u71 (R u65 Z232 65) 71)⟩,⟨Z1182,(R (R Z5119 u84 84) u96 96),Z1182,Z1182⟩,⟨Z2274,(R Z5643 u96 96),Z2274,Z2274⟩,⟨(R (R u121 Z2964 121) u122 122),Z6744,(R (R u121 Z2964 121) u122 122),(R (R u121 Z2964 121) u122 122)⟩⟩,⟨⟨(R u65 Z431 65),(R Z4455 u96 96),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u62 Z1509 62),(R Z5237 u96 96),(R u62 Z1509 62),(R u62 Z1509 62)⟩,⟨Z2432,(R (R Z5732 u38 38) u102 102),Z2432,Z2432⟩,⟨Z3333,Z6889,Z3333,Z3333⟩⟩,⟨⟨(R Z646 u93 93),Z4639,(R Z646 u93 93),(R Z646 u93 93)⟩,⟨Z1833,(R (R Z5443 u38 38) u102 102),Z1833,Z1833⟩,⟨(R Z2637 u52 52),Z5844,(R Z2637 u52 52),(R Z2637 u52 52)⟩,⟨Z3614,(R Z7100 u99 99),Z3614,Z3614⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3875,Z7627,(R u65 Z27 65)⟩,⟨Z1032,(R (R Z5006 u38 38) u102 102),Z1032,Z1032⟩,⟨Z2147,(R Z5577 u93 93),Z2147,Z2147⟩,⟨(R Z2877 u127 127),(R Z6528 u52 52),(R Z2877 u127 127),(R Z2877 u127 127)⟩⟩,⟨⟨(R u7 Z314 7),Z4234,(R (R Z7769 u31 31) u99 99),(R u7 Z314 7)⟩,⟨(R Z1231 u84 84),(R (R (R Z5146 u38 38) u84 84) u102 102),(R Z1231 u84 84),(R Z1231 u84 84)⟩,⟨Z2295,Z5664,Z2295,Z2295⟩,⟨(R u121 Z3047 121),Z6774,(R u121 Z3047 121),(R u121 Z3047 121)⟩⟩,⟨⟨(R u90 (R u76 Z482 76) 90),(R (R Z4515 u38 38) u102 102),(R u90 (R u76 Z482 76) 90),(R u90 (R u76 Z482 76) 90)⟩,⟨(R (R (R Z1632 u16 16) u28 28) u64 64),(R (R Z5258 u38 38) u102 102),(R (R (R Z1632 u16 16) u28 28) u64 64),(R (R (R Z1632 u16 16) u28 28) u64 64)⟩,⟨(R (R Z2479 u16 16) u64 64),Z5754,(R (R Z2479 u16 16) u64 64),(R (R Z2479 u16 16) u64 64)⟩,⟨Z3384,Z6919,Z3384,Z3384⟩⟩,⟨⟨(R u80 Z689 80),Z4716,(R u80 Z689 80),(R u80 Z689 80)⟩,⟨(R Z1893 u38 38),Z5468,(R Z1893 u38 38),(R Z1893 u38 38)⟩,⟨Z2703,Z6012,Z2703,Z2703⟩,⟨Z3661,(R Z7155 u99 99),Z3661,Z3661⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4064,(R Z7692 u28 28),(R u65 Z63 65)⟩,⟨Z1092,Z5033,Z1092,Z1092⟩,⟨Z2194,(R (R (R Z5600 u38 38) u96 96) u102 102),Z2194,Z2194⟩,⟨Z2916,(R (R Z6593 u31 31) u52 52),Z2916,Z2916⟩⟩,⟨⟨(R u71 Z332 71),Z4362,Z7808,(R u71 Z332 71)⟩,⟨Z1341,(R Z5173 u84 84),Z1341,Z1341⟩,⟨Z2342,Z5689,Z2342,Z2342⟩,⟨(R Z3121 u122 122),(R Z6843 u28 28),(R Z3121 u122 122),(R Z3121 u122 122)⟩⟩,⟨⟨(R u76 Z529 76),(R (R Z4543 u38 38) u102 102),(R u76 Z529 76),(R u76 Z529 76)⟩,⟨Z1732,Z5277,Z1732,Z1732⟩,⟨Z2507,Z5777,Z2507,Z2507⟩,⟨Z3447,Z6974,Z3447,Z3447⟩⟩,⟨⟨(R u71 Z749 71),(R Z4924 u96 96),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨(R u7 Z1986 7),Z5501,(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨Z2746,Z6188,Z2746,Z2746⟩,⟨Z3737,(R Z7239 u31 31),Z3737,Z3737⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z4107,(R Z7725 u52 52),(R u71 (R u65 Z126 65) 71)⟩,⟨(R u7 Z1135 7),(R (R Z5089 u84 84) u96 96),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z2244,(R Z5618 u96 96),Z2244,Z2244⟩,⟨(R u57 Z2940 57),(R Z6704 u52 52),(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨(R u80 (R u71 Z368 71) 80),(R Z4421 u96 96),(R Z7852 u52 52),(R u80 (R u71 Z368 71) 80)⟩,⟨Z1388,Z5217,Z1388,Z1388⟩,⟨(R u126 Z2390 126),(R (R Z5713 u38 38) u102 102),(R u126 Z2390 126),(R u126 Z2390 126)⟩,⟨(R u126 (R (R Z3210 u94 94) u122 122) 126),(R Z6863 u99 99),(R u126 (R (R Z3210 u94 94) u122 122) 126),(R u126 (R (R Z3210 u94 94) u122 122) 126)⟩⟩,⟨⟨(R u76 Z586 76),Z4591,(R u76 Z586 76),(R u76 Z586 76)⟩,⟨(R Z1764 u102 102),Z5308,(R Z1764 u102 102),(R Z1764 u102 102)⟩,⟨(R (R Z2582 u18 18) u52 52),Z5809,(R (R Z2582 u18 18) u52 52),(R (R Z2582 u18 18) u52 52)⟩,⟨Z3525,(R Z7005 u31 31),Z3525,Z3525⟩⟩,⟨⟨(R u65 Z849 65),(R (R Z4966 u93 93) u96 96),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z2035,(R Z5525 u93 93),Z2035,Z2035⟩,⟨(R u62 Z2787 62),Z6292,(R u62 Z2787 62),(R u62 Z2787 62)⟩,⟨Z3783,(R Z7333 u28 28),Z3783,Z3783⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3854,(R Z7593 u28 28),(R u1 Z13 1)⟩,⟨Z958,(R Z4988 u96 96),Z958,Z958⟩,⟨(R u57 Z2095 57),(R Z5549 u93 93),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨Z2852,(R Z6488 u52 52),Z2852,Z2852⟩⟩,⟨⟨(R Z269 u38 38),(R Z4183 u84 84),(R (R Z7753 u28 28) u99 99),(R Z269 u38 38)⟩,⟨Z1193,(R (R Z5123 u84 84) u96 96),Z1193,Z1193⟩,⟨(R u76 Z2278 76),(R Z5648 u96 96),(R u76 Z2278 76),(R u76 Z2278 76)⟩,⟨Z3018,Z6748,Z3018,Z3018⟩⟩,⟨⟨(R Z462 u12 12),(R (R Z4471 u38 38) u102 102),(R Z462 u12 12),(R Z462 u12 12)⟩,⟨(R u62 Z1520 62),(R Z5241 u96 96),(R u62 Z1520 62),(R u62 Z1520 62)⟩,⟨Z2449,(R (R Z5736 u38 38) u102 102),Z2449,Z2449⟩,⟨Z3351,Z6893,Z3351,Z3351⟩⟩,⟨⟨(R Z651 u93 93),Z4654,(R Z651 u93 93),(R Z651 u93 93)⟩,⟨Z1857,Z5450,Z1857,Z1857⟩,⟨(R Z2660 u99 99),Z5855,(R Z2660 u99 99),(R Z2660 u99 99)⟩,⟨Z3618,(R Z7121 u99 99),Z3618,Z3618⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3879,(R (R Z7643 u28 28) u31 31),(R u65 Z31 65)⟩,⟨Z1053,(R (R Z5010 u38 38) u102 102),Z1053,Z1053⟩,⟨Z2162,(R Z5582 u93 93),Z2162,Z2162⟩,⟨Z2894,(R Z6548 u28 28),Z2894,Z2894⟩⟩,⟨⟨(R u71 Z319 71),(R Z4319 u96 96),(R (R Z7777 u31 31) u99 99),(R u71 Z319 71)⟩,⟨Z1235,(R Z5153 u84 84),Z1235,Z1235⟩,⟨(R Z2318 u61 61),Z5668,(R Z2318 u61 61),(R Z2318 u61 61)⟩,⟨(R u121 Z3060 121),Z6813,(R u121 Z3060 121),(R u121 Z3060 121)⟩⟩,⟨⟨(R u90 Z486 90),(R (R Z4523 u38 38) u102 102),(R u90 Z486 90),(R u90 Z486 90)⟩,⟨(R u1 Z1672 1),(R (R Z5262 u38 38) u102 102),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2485,Z5759,Z2485,Z2485⟩,⟨Z3390,(R Z6925 u99 99),Z3390,Z3390⟩⟩,⟨⟨Z705,(R (R Z4907 u84 84) u93 93),Z705,Z705⟩,⟨Z1908,Z5474,Z1908,Z1908⟩,⟨(R Z2714 u84 84),Z6040,(R Z2714 u84 84),(R Z2714 u84 84)⟩,⟨Z3690,(R Z7165 u52 52),Z3690,Z3690⟩⟩⟩,⟨⟨⟨(R u82 (R u65 Z67 65) 82),Z4074,(R Z7696 u28 28),(R u82 (R u65 Z67 65) 82)⟩,⟨(R Z1102 u18 18),Z5054,(R Z1102 u18 18),(R Z1102 u18 18)⟩,⟨Z2210,(R (R (R Z5604 u38 38) u96 96) u102 102),Z2210,Z2210⟩,⟨Z2922,(R Z6636 u99 99),Z2922,Z2922⟩⟩,⟨⟨(R u7 Z337 7),(R (R (R Z4380 u38 38) u93 93) u102 102),(R Z7815 u52 52),(R u7 Z337 7)⟩,⟨(R (R Z1363 u28 28) u31 31),(R Z5184 u84 84),(R (R Z1363 u28 28) u31 31),(R (R Z1363 u28 28) u31 31)⟩,⟨Z2347,Z5695,Z2347,Z2347⟩,⟨(R u62 Z3188 62),(R Z6847 u28 28),(R u62 Z3188 62),(R u62 Z3188 62)⟩⟩,⟨⟨(R u76 Z574 76),Z4554,(R u76 Z574 76),(R u76 Z574 76)⟩,⟨Z1740,Z5286,Z1740,Z1740⟩,⟨(R u121 Z2535 121),Z5783,(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3498,Z6981,Z3498,Z3498⟩⟩,⟨⟨(R u80 (R u76 Z791 76) 80),Z4928,(R u80 (R u76 Z791 76) 80),(R u80 (R u76 Z791 76) 80)⟩,⟨(R u7 Z1993 7),(R (R Z5511 u93 93) u96 96),(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨Z2761,Z6244,Z2761,Z2761⟩,⟨Z3754,(R Z7252 u28 28),Z3754,Z3754⟩⟩⟩,⟨⟨⟨(R Z163 u12 12),Z4115,(R (R (R Z7734 u28 28) u31 31) u99 99),(R Z163 u12 12)⟩,⟨(R u7 Z1148 7),(R Z5097 u84 84),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z2250,(R Z5622 u96 96),Z2250,Z2250⟩,⟨(R u57 Z2947 57),(R Z6721 u28 28),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u1 Z389 1),(R (R (R Z4425 u38 38) u96 96) u102 102),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1392,(R Z5223 u93 93),Z1392,Z1392⟩,⟨Z2402,(R (R Z5718 u38 38) u102 102),Z2402,Z2402⟩,⟨(R (R u63 (R (R Z3235 u31 31) u61 61) 63) u64 64),(R (R Z6867 u52 52) u99 99),(R (R u63 (R (R Z3235 u31 31) u61 61) 63) u64 64),(R (R u63 (R (R Z3235 u31 31) u61 61) 63) u64 64)⟩⟩,⟨⟨(R u80 (R u76 Z590 76) 80),Z4602,(R u80 (R u76 Z590 76) 80),(R u80 (R u76 Z590 76) 80)⟩,⟨Z1789,(R (R (R Z5420 u38 38) u93 93) u102 102),Z1789,Z1789⟩,⟨(R u82 Z2590 82),Z5817,(R u82 Z2590 82),(R u82 Z2590 82)⟩,⟨Z3550,Z7026,Z3550,Z3550⟩⟩,⟨⟨(R u65 Z856 65),(R Z4970 u93 93),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R Z2053 u38 38),(R Z5530 u93 93),(R Z2053 u38 38),(R Z2053 u38 38)⟩,⟨(R u126 Z2803 126),(R Z6412 u28 28),(R u126 Z2803 126),(R u126 Z2803 126)⟩,⟨Z3792,(R (R Z7353 u28 28) u31 31),Z3792,Z3792⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3861,(R Z7602 u31 31),(R u1 Z18 1)⟩,⟨(R Z967 u84 84),Z4994,(R Z967 u84 84),(R Z967 u84 84)⟩,⟨(R u121 Z2119 121),(R Z5561 u93 93),(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨Z2858,(R Z6497 u31 31),Z2858,Z2858⟩⟩,⟨⟨Z294,(R Z4199 u93 93),(R Z7760 u28 28),Z294⟩,⟨Z1200,(R Z5136 u84 84),Z1200,Z1200⟩,⟨Z2282,(R (R Z5655 u38 38) u102 102),Z2282,Z2282⟩,⟨(R u57 Z3022 57),Z6756,(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨(R u90 Z472 90),Z4486,(R u90 Z472 90),(R u90 Z472 90)⟩,⟨(R (R (R Z1603 u93 93) u96 96) u127 127),(R Z5245 u96 96),(R (R (R Z1603 u93 93) u96 96) u127 127),(R (R (R Z1603 u93 93) u96 96) u127 127)⟩,⟨(R Z2453 u127 127),(R (R Z5741 u38 38) u102 102),(R Z2453 u127 127),(R Z2453 u127 127)⟩,⟨Z3357,Z6897,Z3357,Z3357⟩⟩,⟨⟨(R Z673 u16 16),Z4667,(R Z673 u16 16),(R Z673 u16 16)⟩,⟨Z1863,(R (R Z5456 u38 38) u102 102),Z1863,Z1863⟩,⟨(R Z2664 u99 99),Z5956,(R Z2664 u99 99),(R Z2664 u99 99)⟩,⟨Z3635,(R Z7133 u28 28),Z3635,Z3635⟩⟩⟩,⟨⟨⟨Z35,Z3883,(R (R Z7650 u28 28) u52 52),Z35⟩,⟨Z1072,Z5015,Z1072,Z1072⟩,⟨Z2177,(R Z5590 u96 96),Z2177,Z2177⟩,⟨Z2905,(R Z6568 u28 28),Z2905,Z2905⟩⟩,⟨⟨(R u71 Z324 71),Z4330,(R Z7788 u31 31),(R u71 Z324 71)⟩,⟨(R u121 (R u90 Z1270 90) 121),(R Z5160 u84 84),(R u121 (R u90 Z1270 90) 121),(R u121 (R u90 Z1270 90) 121)⟩,⟨Z2323,Z5676,Z2323,Z2323⟩,⟨(R (R (R Z3093 u28 28) u52 52) u64 64),(R Z6830 u31 31),(R (R (R Z3093 u28 28) u52 52) u64 64),(R (R (R Z3093 u28 28) u52 52) u64 64)⟩⟩,⟨⟨(R Z517 u12 12),(R (R Z4528 u38 38) u102 102),(R Z517 u12 12),(R Z517 u12 12)⟩,⟨(R u65 Z1694 65),(R (R Z5266 u38 38) u102 102),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u80 Z2490 80),Z5766,(R u80 Z2490 80),(R u80 Z2490 80)⟩,⟨Z3422,Z6931,Z3422,Z3422⟩⟩,⟨⟨(R u80 (R u71 Z733 71) 80),(R Z4912 u84 84),(R u80 (R u71 Z733 71) 80),(R u80 (R u71 Z733 71) 80)⟩,⟨(R Z1919 u102 102),Z5483,(R Z1919 u102 102),(R Z1919 u102 102)⟩,⟨(R Z2718 u84 84),(R Z6068 u31 31),(R Z2718 u84 84),(R Z2718 u84 84)⟩,⟨Z3708,(R Z7178 u28 28),Z3708,Z3708⟩⟩⟩,⟨⟨⟨(R u82 (R u65 Z71 65) 82),Z4086,(R Z7705 u99 99),(R u82 (R u65 Z71 65) 82)⟩,⟨(R u82 Z1109 82),(R (R (R Z5062 u38 38) u84 84) u102 102),(R u82 Z1109 82),(R u82 Z1109 82)⟩,⟨(R Z2236 u99 99),(R Z5609 u96 96),(R Z2236 u99 99),(R Z2236 u99 99)⟩,⟨Z2926,Z6660,Z2926,Z2926⟩⟩,⟨⟨(R u7 Z344 7),(R Z4392 u93 93),(R (R Z7825 u52 52) u99 99),(R u7 Z344 7)⟩,⟨Z1372,(R Z5190 u84 84),Z1372,Z1372⟩,⟨(R u62 Z2358 62),Z5700,(R u62 Z2358 62),(R u62 Z2358 62)⟩,⟨(R u62 Z3193 62),(R Z6852 u31 31),(R u62 Z3193 62),(R u62 Z3193 62)⟩⟩,⟨⟨(R u80 (R u76 Z578 76) 80),Z4568,(R u80 (R u76 Z578 76) 80),(R u80 (R u76 Z578 76) 80)⟩,⟨Z1753,Z5293,Z1753,Z1753⟩,⟨(R u121 Z2544 121),Z5792,(R u121 Z2544 121),(R u121 Z2544 121)⟩,⟨Z3505,(R Z6995 u28 28),Z3505,Z3505⟩⟩,⟨⟨(R u80 (R u76 Z802 76) 80),Z4933,(R u80 (R u76 Z802 76) 80),(R u80 (R u76 Z802 76) 80)⟩,⟨(R u71 Z2007 71),(R (R Z5515 u93 93) u96 96),(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨Z2769,(R Z6260 u31 31),Z2769,Z2769⟩,⟨Z3760,(R Z7260 u31 31),Z3760,Z3760⟩⟩⟩,⟨⟨⟨(R Z190 u84 84),(R (R (R Z4146 u38 38) u84 84) u102 102),(R (R Z7738 u28 28) u31 31),(R Z190 u84 84)⟩,⟨(R u71 Z1165 71),(R (R (R (R Z5104 u38 38) u84 84) u93 93) u102 102),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨Z2259,(R Z5627 u96 96),Z2259,Z2259⟩,⟨(R u121 Z2956 121),Z6727,(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R u65 Z415 65),(R Z4430 u96 96),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u76 Z1430 76),(R Z5228 u93 93),(R u76 Z1430 76),(R u76 Z1430 76)⟩,⟨(R u63 Z2409 63),(R (R Z5722 u38 38) u102 102),(R u63 Z2409 63),(R u63 Z2409 63)⟩,⟨(R (R Z3315 u96 96) u127 127),(R Z6876 u52 52),(R (R Z3315 u96 96) u127 127),(R (R Z3315 u96 96) u127 127)⟩⟩,⟨⟨Z599,Z4614,Z599,Z599⟩,⟨Z1819,(R (R (R Z5432 u38 38) u96 96) u102 102),Z1819,Z1819⟩,⟨(R u82 Z2602 82),Z5824,(R u82 Z2602 82),(R u82 Z2602 82)⟩,⟨Z3579,(R Z7036 u52 52),Z3579,Z3579⟩⟩,⟨⟨(R u90 (R u82 Z907 82) 90),(R Z4975 u93 93),(R u90 (R u82 Z907 82) 90),(R u90 (R u82 Z907 82) 90)⟩,⟨Z2073,(R (R (R Z5535 u38 38) u93 93) u102 102),Z2073,Z2073⟩,⟨(R u126 Z2816 126),Z6428,(R u126 Z2816 126),(R u126 Z2816 126)⟩,⟨Z3817,(R Z7364 u31 31),Z3817,Z3817⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3866,(R Z7614 u99 99),(R u65 Z22 65)⟩,⟨(R (R (R Z992 u18 18) u28 28) u52 52),(R (R Z5002 u38 38) u102 102),(R (R (R Z992 u18 18) u28 28) u52 52),(R (R (R Z992 u18 18) u28 28) u52 52)⟩,⟨(R u121 Z2126 121),(R Z5566 u93 93),(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R Z2873 u127 127),Z6512,(R Z2873 u127 127),(R Z2873 u127 127)⟩⟩,⟨⟨(R Z298 u102 102),(R (R Z4211 u38 38) u102 102),(R Z7765 u28 28),(R Z298 u102 102)⟩,⟨Z1207,(R (R (R Z5141 u38 38) u84 84) u102 102),Z1207,Z1207⟩,⟨(R u76 Z2286 76),(R (R Z5659 u38 38) u102 102),(R u76 Z2286 76),(R u76 Z2286 76)⟩,⟨(R u57 Z3032 57),Z6760,(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨(R u90 (R u76 Z478 76) 90),Z4500,(R u90 (R u76 Z478 76) 90),(R u90 (R u76 Z478 76) 90)⟩,⟨(R (R (R Z1628 u28 28) u31 31) u64 64),Z5252,(R (R (R Z1628 u28 28) u31 31) u64 64),(R (R (R Z1628 u28 28) u31 31) u64 64)⟩,⟨Z2459,(R (R Z5747 u38 38) u102 102),Z2459,Z2459⟩,⟨Z3375,(R Z6907 u28 28),Z3375,Z3375⟩⟩,⟨⟨(R u80 Z679 80),Z4694,(R u80 Z679 80),(R u80 Z679 80)⟩,⟨(R Z1867 u99 99),(R (R Z5461 u38 38) u102 102),(R Z1867 u99 99),(R Z1867 u99 99)⟩,⟨Z2695,Z5988,Z2695,Z2695⟩,⟨Z3645,Z7149,Z3645,Z3645⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z3903 u84 84),(R Z7683 u52 52),(R u1 Z40 1)⟩,⟨Z1076,Z5025,Z1076,Z1076⟩,⟨(R Z2186 u122 122),(R Z5594 u96 96),(R Z2186 u122 122),(R Z2186 u122 122)⟩,⟨Z2911,(R Z6584 u31 31),Z2911,Z2911⟩⟩,⟨⟨(R u71 Z328 71),Z4343,(R Z7798 u99 99),(R u71 Z328 71)⟩,⟨(R u90 (R u82 Z1316 82) 90),(R Z5167 u84 84),(R u90 (R u82 Z1316 82) 90),(R u90 (R u82 Z1316 82) 90)⟩,⟨Z2332,Z5682,Z2332,Z2332⟩,⟨Z3115,Z6835,Z3115,Z3115⟩⟩,⟨⟨(R u76 Z522 76),(R (R Z4535 u38 38) u102 102),(R u76 Z522 76),(R u76 Z522 76)⟩,⟨(R Z1706 u99 99),Z5272,(R Z1706 u99 99),(R Z1706 u99 99)⟩,⟨Z2497,Z5772,Z2497,Z2497⟩,⟨Z3430,Z6965,Z3430,Z3430⟩⟩,⟨⟨(R u71 Z742 71),(R Z4918 u84 84),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1923,Z5489,Z1923,Z1923⟩,⟨Z2735,Z6100,Z2735,Z2735⟩,⟨Z3725,(R Z7217 u28 28),Z3725,Z3725⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4095,(R Z7714 u99 99),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u82 Z1121 82),(R Z5066 u84 84),(R u82 Z1121 82),(R u82 Z1121 82)⟩,⟨(R Z2240 u99 99),(R Z5613 u96 96),(R Z2240 u99 99),(R Z2240 u99 99)⟩,⟨Z2930,Z6680,Z2930,Z2930⟩⟩,⟨⟨(R u71 Z364 71),(R Z4411 u93 93),(R Z7838 u52 52),(R u71 Z364 71)⟩,⟨Z1377,(R (R Z5211 u38 38) u102 102),Z1377,Z1377⟩,⟨(R u126 Z2377 126),(R (R Z5709 u38 38) u102 102),(R u126 Z2377 126),(R u126 Z2377 126)⟩,⟨(R u126 Z3198 126),Z6858,(R u126 Z3198 126),(R u126 Z3198 126)⟩⟩,⟨⟨(R u76 Z582 76),Z4582,(R u76 Z582 76),(R u76 Z582 76)⟩,⟨(R Z1760 u102 102),Z5301,(R Z1760 u102 102),(R Z1760 u102 102)⟩,⟨(R u121 Z2551 121),Z5799,(R u121 Z2551 121),(R u121 Z2551 121)⟩,⟨Z3515,(R Z7000 u28 28),Z3515,Z3515⟩⟩,⟨⟨(R u82 (R u65 Z840 65) 82),(R Z4953 u96 96),(R u82 (R u65 Z840 65) 82),(R u82 (R u65 Z840 65) 82)⟩,⟨(R u71 Z2019 71),(R (R Z5519 u93 93) u96 96),(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u62 Z2774 62),Z6276,(R u62 Z2774 62),(R u62 Z2774 62)⟩,⟨Z3776,(R (R Z7276 u52 52) u99 99),Z3776,Z3776⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),(R Z4159 u84 84),(R Z7743 u28 28),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u71 Z1172 71),(R (R Z5111 u84 84) u93 93),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨Z2269,(R Z5633 u96 96),Z2269,Z2269⟩,⟨(R u121 Z2960 121),(R Z6738 u28 28),(R u121 Z2960 121),(R u121 Z2960 121)⟩⟩,⟨⟨(R u65 Z424 65),(R Z4439 u96 96),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R (R Z1471 u31 31) u61 61),(R Z5232 u93 93),(R (R Z1471 u31 31) u61 61),(R (R Z1471 u31 31) u61 61)⟩,⟨Z2423,(R (R Z5727 u38 38) u102 102),Z2423,Z2423⟩,⟨Z3323,(R Z6881 u52 52),Z3323,Z3323⟩⟩,⟨⟨Z621,Z4630,Z621,Z621⟩,⟨Z1825,(R Z5438 u96 96),Z1825,Z1825⟩,⟨Z2626,Z5832,Z2626,Z2626⟩,⟨Z3594,Z7048,Z3594,Z3594⟩⟩,⟨⟨(R (R u82 Z913 82) u84 84),(R (R (R Z4980 u38 38) u96 96) u102 102),(R (R u82 Z913 82) u84 84),(R (R u82 Z913 82) u84 84)⟩,⟨(R Z2078 u102 102),(R (R (R Z5539 u38 38) u93 93) u102 102),(R Z2078 u102 102),(R Z2078 u102 102)⟩,⟨(R u63 Z2830 63),Z6448,(R u63 Z2830 63),(R u63 Z2830 63)⟩,⟨Z3825,(R Z7578 u28 28),Z3825,Z3825⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3833,(R (R Z7590 u28 28) u99 99),(R u1 Z6 1)⟩,⟨Z940,(R Z4985 u96 96),Z940,Z940⟩,⟨Z2083,(R Z5545 u93 93),Z2083,Z2083⟩,⟨(R u63 Z2842 63),Z6472,(R u63 Z2842 63),(R u63 Z2842 63)⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),(R Z4176 u84 84),(R (R Z7750 u28 28) u99 99),(R u71 (R u65 Z233 65) 71)⟩,⟨Z1187,(R (R Z5120 u84 84) u96 96),Z1187,Z1187⟩,⟨(R u76 Z2275 76),(R Z5644 u96 96),(R u76 Z2275 76),(R u76 Z2275 76)⟩,⟨(R u62 (R u57 Z2966 57) 62),Z6745,(R u62 (R u57 Z2966 57) 62),(R u62 (R u57 Z2966 57) 62)⟩⟩,⟨⟨Z436,(R Z4459 u96 96),Z436,Z436⟩,⟨(R u62 Z1510 62),(R Z5238 u96 96),(R u62 Z1510 62),(R u62 Z1510 62)⟩,⟨Z2438,(R (R Z5733 u38 38) u102 102),Z2438,Z2438⟩,⟨Z3335,Z6890,Z3335,Z3335⟩⟩,⟨⟨Z647,Z4643,Z647,Z647⟩,⟨Z1836,Z5445,Z1836,Z1836⟩,⟨Z2643,Z5845,Z2643,Z2643⟩,⟨Z3615,(R Z7105 u52 52),Z3615,Z3615⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3876,(R Z7628 u52 52),(R u65 Z28 65)⟩,⟨Z1046,(R (R Z5007 u38 38) u102 102),Z1046,Z1046⟩,⟨Z2151,(R Z5578 u93 93),Z2151,Z2151⟩,⟨Z2878,Z6532,Z2878,Z2878⟩⟩,⟨⟨(R u7 Z315 7),Z4247,(R Z7771 u31 31),(R u7 Z315 7)⟩,⟨(R Z1232 u96 96),(R Z5149 u84 84),(R Z1232 u96 96),(R Z1232 u96 96)⟩,⟨Z2308,Z5665,Z2308,Z2308⟩,⟨(R u121 Z3048 121),Z6775,(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨(R u90 Z483 90),(R (R Z4516 u38 38) u102 102),(R u90 Z483 90),(R u90 Z483 90)⟩,⟨Z1659,(R (R Z5259 u38 38) u102 102),Z1659,Z1659⟩,⟨(R (R Z2480 u16 16) u64 64),Z5755,(R (R Z2480 u16 16) u64 64),(R (R Z2480 u16 16) u64 64)⟩,⟨Z3385,Z6920,Z3385,Z3385⟩⟩,⟨⟨(R u80 Z693 80),Z4722,(R u80 Z693 80),(R u80 Z693 80)⟩,⟨(R Z1894 u38 38),Z5470,(R Z1894 u38 38),(R Z1894 u38 38)⟩,⟨Z2704,Z6016,Z2704,Z2704⟩,⟨Z3663,(R (R Z7156 u52 52) u99 99),Z3663,Z3663⟩⟩⟩,⟨⟨⟨(R u82 (R u65 Z64 65) 82),(R Z4066 u93 93),(R Z7693 u28 28),(R u82 (R u65 Z64 65) 82)⟩,⟨(R Z1097 u18 18),Z5042,(R Z1097 u18 18),(R Z1097 u18 18)⟩,⟨Z2196,(R (R (R Z5601 u38 38) u96 96) u102 102),Z2196,Z2196⟩,⟨Z2917,(R (R Z6596 u31 31) u52 52),Z2917,Z2917⟩⟩,⟨⟨(R u71 Z333 71),(R (R Z4371 u93 93) u96 96),(R Z7810 u52 52),(R u71 Z333 71)⟩,⟨Z1355,(R Z5176 u84 84),Z1355,Z1355⟩,⟨Z2344,Z5691,Z2344,Z2344⟩,⟨(R Z3123 u122 122),(R Z6844 u28 28),(R Z3123 u122 122),(R Z3123 u122 122)⟩⟩,⟨⟨Z535,(R (R Z4546 u38 38) u102 102),Z535,Z535⟩,⟨(R Z1734 u38 38),Z5278,(R Z1734 u38 38),(R Z1734 u38 38)⟩,⟨(R u57 Z2509 57),Z5779,(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3451,(R Z6975 u99 99),Z3451,Z3451⟩⟩,⟨⟨(R u71 Z751 71),Z4925,(R u71 Z751 71),(R u71 Z751 71)⟩,⟨(R u7 Z1987 7),Z5504,(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨Z2755,(R Z6200 u31 31),Z2755,Z2755⟩,⟨Z3739,(R (R Z7248 u28 28) u31 31),Z3739,Z3739⟩⟩⟩,⟨⟨⟨Z141,Z4110,Z7727,Z141⟩,⟨(R u7 Z1139 7),(R (R (R Z5091 u38 38) u84 84) u102 102),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨Z2245,(R Z5619 u96 96),Z2245,Z2245⟩,⟨(R u57 Z2941 57),Z6708,(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨(R u80 (R u71 Z369 71) 80),(R Z4422 u96 96),(R u80 (R u71 Z369 71) 80),(R u80 (R u71 Z369 71) 80)⟩,⟨Z1389,Z5219,Z1389,Z1389⟩,⟨(R u126 Z2393 126),(R (R Z5714 u38 38) u102 102),(R u126 Z2393 126),(R u126 Z2393 126)⟩,⟨(R (R u63 (R Z3232 u61 61) 63) u64 64),(R Z6864 u99 99),(R (R u63 (R Z3232 u61 61) 63) u64 64),(R (R u63 (R Z3232 u61 61) 63) u64 64)⟩⟩,⟨⟨(R u76 Z587 76),Z4594,(R u76 Z587 76),(R u76 Z587 76)⟩,⟨Z1773,Z5310,Z1773,Z1773⟩,⟨(R (R Z2584 u18 18) u52 52),Z5811,(R (R Z2584 u18 18) u52 52),(R (R Z2584 u18 18) u52 52)⟩,⟨Z3528,(R Z7006 u31 31),Z3528,Z3528⟩⟩,⟨⟨(R u65 Z851 65),(R Z4967 u93 93),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z2047,(R Z5526 u93 93),Z2047,Z2047⟩,⟨(R u62 Z2790 62),Z6404,(R u62 Z2790 62),(R u62 Z2790 62)⟩,⟨Z3784,(R Z7334 u31 31),Z3784,Z3784⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3858,(R Z7594 u28 28),(R u1 Z14 1)⟩,⟨Z961,(R Z4989 u96 96),Z961,Z961⟩,⟨(R u121 Z2112 121),(R Z5555 u93 93),(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨Z2854,Z6492,Z2854,Z2854⟩⟩,⟨⟨(R Z270 u38 38),(R Z4184 u84 84),(R Z7756 u28 28),(R Z270 u38 38)⟩,⟨Z1195,(R (R Z5125 u84 84) u96 96),Z1195,Z1195⟩,⟨Z2279,(R Z5650 u96 96),Z2279,Z2279⟩,⟨(R u63 (R u57 Z3019 57) 63),Z6751,(R u63 (R u57 Z3019 57) 63),(R u63 (R u57 Z3019 57) 63)⟩⟩,⟨⟨(R (R Z464 u12 12) u26 26),Z4474,(R (R Z464 u12 12) u26 26),(R (R Z464 u12 12) u26 26)⟩,⟨(R (R Z1600 u93 93) u96 96),(R Z5242 u96 96),(R (R Z1600 u93 93) u96 96),(R (R Z1600 u93 93) u96 96)⟩,⟨(R Z2450 u127 127),(R (R Z5738 u38 38) u102 102),(R Z2450 u127 127),(R Z2450 u127 127)⟩,⟨Z3352,(R Z6894 u99 99),Z3352,Z3352⟩⟩,⟨⟨Z652,Z4659,Z652,Z652⟩,⟨Z1858,Z5452,Z1858,Z1858⟩,⟨Z2661,Z5860,Z2661,Z2661⟩,⟨Z3619,(R (R Z7128 u28 28) u31 31),Z3619,Z3619⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3880,(R Z7644 u28 28),(R u65 Z32 65)⟩,⟨Z1056,Z5012,Z1056,Z1056⟩,⟨Z2164,(R (R (R Z5587 u38 38) u96 96) u102 102),Z2164,Z2164⟩,⟨(R (R Z2899 u52 52) u64 64),(R Z6552 u28 28),(R (R Z2899 u52 52) u64 64),(R (R Z2899 u52 52) u64 64)⟩⟩,⟨⟨(R u71 Z320 71),Z4322,(R (R Z7778 u31 31) u99 99),(R u71 Z320 71)⟩,⟨(R u57 Z1248 57),(R Z5155 u84 84),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R Z2319 u61 61),Z5670,(R Z2319 u61 61),(R Z2319 u61 61)⟩,⟨(R Z3069 u127 127),Z6814,(R Z3069 u127 127),(R Z3069 u127 127)⟩⟩,⟨⟨Z493,(R (R Z4524 u38 38) u102 102),Z493,Z493⟩,⟨(R u1 Z1677 1),(R (R Z5263 u38 38) u102 102),(R u1 Z1677 1),(R u1 Z1677 1)⟩,⟨(R u80 Z2487 80),Z5762,(R u80 Z2487 80),(R u80 Z2487 80)⟩,⟨Z3412,Z6926,Z3412,Z3412⟩⟩,⟨⟨(R u7 Z716 7),(R (R Z4908 u84 84) u96 96),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1911,Z5477,Z1911,Z1911⟩,⟨(R Z2715 u84 84),Z6052,(R Z2715 u84 84),(R Z2715 u84 84)⟩,⟨Z3691,Z7167,Z3691,Z3691⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R Z4078 u38 38) u102 102),(R Z7701 u31 31),(R u65 Z68 65)⟩,⟨(R u82 Z1103 82),(R Z5058 u84 84),(R u82 Z1103 82),(R u82 Z1103 82)⟩,⟨Z2213,(R (R (R Z5605 u38 38) u96 96) u102 102),Z2213,Z2213⟩,⟨Z2923,(R Z6644 u99 99),Z2923,Z2923⟩⟩,⟨⟨(R u7 Z338 7),(R Z4382 u93 93),(R (R Z7821 u52 52) u99 99),(R u7 Z338 7)⟩,⟨(R (R Z1364 u28 28) u31 31),(R Z5185 u84 84),(R (R Z1364 u28 28) u31 31),(R (R Z1364 u28 28) u31 31)⟩,⟨Z2348,Z5696,Z2348,Z2348⟩,⟨(R u62 Z3190 62),(R Z6848 u31 31),(R u62 Z3190 62),(R u62 Z3190 62)⟩⟩,⟨⟨(R u76 Z575 76),Z4558,(R u76 Z575 76),(R u76 Z575 76)⟩,⟨Z1741,Z5287,Z1741,Z1741⟩,⟨(R u121 Z2538 121),Z5784,(R u121 Z2538 121),(R u121 Z2538 121)⟩,⟨Z3500,(R Z6982 u28 28),Z3500,Z3500⟩⟩,⟨⟨(R u80 (R u76 Z795 76) 80),Z4929,(R u80 (R u76 Z795 76) 80),(R u80 (R u76 Z795 76) 80)⟩,⟨(R u7 Z1995 7),(R (R Z5512 u93 93) u96 96),(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨Z2764,Z6248,Z2764,Z2764⟩,⟨Z3756,(R Z7253 u28 28),Z3756,Z3756⟩⟩⟩,⟨⟨⟨Z164,(R (R Z4135 u84 84) u93 93),(R (R Z7735 u28 28) u31 31),Z164⟩,⟨(R u71 Z1158 71),(R Z5100 u84 84),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨Z2253,(R Z5623 u96 96),Z2253,Z2253⟩,⟨(R (R u57 Z2948 57) u61 61),(R Z6722 u31 31),(R (R u57 Z2948 57) u61 61),(R (R u57 Z2948 57) u61 61)⟩⟩,⟨⟨(R u1 Z392 1),(R (R (R Z4426 u38 38) u96 96) u102 102),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1393,(R (R (R Z5224 u38 38) u93 93) u102 102),Z1393,Z1393⟩,⟨(R u63 Z2404 63),(R (R Z5719 u38 38) u102 102),(R u63 Z2404 63),(R u63 Z2404 63)⟩,⟨(R u126 Z3301 126),Z6870,(R u126 Z3301 126),(R u126 Z3301 126)⟩⟩,⟨⟨(R u80 (R u76 Z591 76) 80),Z4607,(R u80 (R u76 Z591 76) 80),(R u80 (R u76 Z591 76) 80)⟩,⟨Z1790,(R Z5425 u93 93),Z1790,Z1790⟩,⟨(R u82 Z2596 82),Z5820,(R u82 Z2596 82),(R u82 Z2596 82)⟩,⟨Z3572,Z7030,Z3572,Z3572⟩⟩,⟨⟨(R u90 (R u82 Z895 82) 90),(R Z4971 u93 93),(R u90 (R u82 Z895 82) 90),(R u90 (R u82 Z895 82) 90)⟩,⟨Z2055,(R (R (R Z5532 u38 38) u93 93) u102 102),Z2055,Z2055⟩,⟨(R u126 Z2807 126),(R Z6416 u31 31),(R u126 Z2807 126),(R u126 Z2807 126)⟩,⟨Z3806,(R Z7356 u28 28),Z3806,Z3806⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3862,(R (R Z7603 u31 31) u52 52),(R u65 Z19 65)⟩,⟨(R Z968 u84 84),Z4995,(R Z968 u84 84),(R Z968 u84 84)⟩,⟨(R u121 Z2121 121),(R Z5562 u93 93),(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨Z2863,(R Z6500 u31 31),Z2863,Z2863⟩⟩,⟨⟨(R Z295 u102 102),(R Z4203 u96 96),(R (R Z7761 u28 28) u52 52),(R Z295 u102 102)⟩,⟨Z1202,(R (R (R Z5138 u38 38) u84 84) u102 102),Z1202,Z1202⟩,⟨(R u76 Z2283 76),(R (R Z5656 u38 38) u102 102),(R u76 Z2283 76),(R u76 Z2283 76)⟩,⟨(R u63 (R u57 Z3029 57) 63),(R Z6757 u99 99),(R u63 (R u57 Z3029 57) 63),(R u63 (R u57 Z3029 57) 63)⟩⟩,⟨⟨Z473,Z4490,Z473,Z473⟩,⟨(R (R Z1604 u96 96) u127 127),(R (R Z5247 u38 38) u102 102),(R (R Z1604 u96 96) u127 127),(R (R Z1604 u96 96) u127 127)⟩,⟨Z2454,(R (R Z5743 u38 38) u102 102),Z2454,Z2454⟩,⟨Z3359,Z6898,Z3359,Z3359⟩⟩,⟨⟨(R Z675 u16 16),Z4683,(R Z675 u16 16),(R Z675 u16 16)⟩,⟨Z1864,(R (R Z5457 u38 38) u102 102),Z1864,Z1864⟩,⟨(R Z2665 u99 99),Z5964,(R Z2665 u99 99),(R Z2665 u99 99)⟩,⟨Z3641,(R (R Z7135 u28 28) u52 52),Z3641,Z3641⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3884,(R Z7651 u28 28),(R u1 Z36 1)⟩,⟨(R Z1073 u93 93),Z5018,(R Z1073 u93 93),(R Z1073 u93 93)⟩,⟨Z2180,(R Z5591 u96 96),Z2180,Z2180⟩,⟨Z2908,(R Z6572 u31 31),Z2908,Z2908⟩⟩,⟨⟨(R u71 Z325 71),Z4334,(R Z7791 u31 31),(R u71 Z325 71)⟩,⟨(R u121 (R u90 Z1271 90) 121),(R Z5163 u84 84),(R u121 (R u90 Z1271 90) 121),(R u121 (R u90 Z1271 90) 121)⟩,⟨Z2325,Z5678,Z2325,Z2325⟩,⟨(R (R Z3094 u28 28) u64 64),Z6831,(R (R Z3094 u28 28) u64 64),(R (R Z3094 u28 28) u64 64)⟩⟩,⟨⟨(R Z518 u12 12),(R (R Z4530 u38 38) u102 102),(R Z518 u12 12),(R Z518 u12 12)⟩,⟨(R u65 Z1695 65),Z5268,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨Z2491,Z5768,Z2491,Z2491⟩,⟨Z3424,Z6959,Z3424,Z3424⟩⟩,⟨⟨(R u80 (R u71 Z736 71) 80),(R Z4913 u84 84),(R u80 (R u71 Z736 71) 80),(R u80 (R u71 Z736 71) 80)⟩,⟨(R Z1920 u102 102),Z5484,(R Z1920 u102 102),(R Z1920 u102 102)⟩,⟨Z2719,Z6080,Z2719,Z2719⟩,⟨Z3710,Z7183,Z3710,Z3710⟩⟩⟩,⟨⟨⟨Z88,Z4087,Z7707,Z88⟩,⟨Z1112,(R Z5063 u84 84),Z1112,Z1112⟩,⟨(R Z2237 u99 99),(R Z5610 u96 96),(R Z2237 u99 99),(R Z2237 u99 99)⟩,⟨Z2927,Z6664,Z2927,Z2927⟩⟩,⟨⟨(R u71 Z361 71),(R Z4394 u93 93),(R Z7827 u99 99),(R u71 Z361 71)⟩,⟨Z1373,(R Z5208 u93 93),Z1373,Z1373⟩,⟨(R u62 Z2360 62),Z5702,(R u62 Z2360 62),(R u62 Z2360 62)⟩,⟨(R (R u62 (R Z3194 u61 61) 62) u64 64),(R Z6853 u31 31),(R (R u62 (R Z3194 u61 61) 62) u64 64),(R (R u62 (R Z3194 u61 61) 62) u64 64)⟩⟩,⟨⟨(R u80 (R u76 Z579 76) 80),Z4570,(R u80 (R u76 Z579 76) 80),(R u80 (R u76 Z579 76) 80)⟩,⟨Z1754,Z5295,Z1754,Z1754⟩,⟨(R u121 Z2547 121),Z5794,(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3506,(R Z6996 u28 28),Z3506,Z3506⟩⟩,⟨⟨(R (R u80 Z808 80) u96 96),Z4934,(R (R u80 Z808 80) u96 96),(R (R u80 Z808 80) u96 96)⟩,⟨(R u71 Z2012 71),(R (R Z5516 u93 93) u96 96),(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨Z2770,Z6264,Z2770,Z2770⟩,⟨Z3762,(R Z7261 u31 31),Z3762,Z3762⟩⟩⟩,⟨⟨⟨Z194,(R Z4150 u84 84),(R (R (R Z7739 u28 28) u31 31) u52 52),Z194⟩,⟨(R u71 Z1167 71),(R (R Z5107 u84 84) u93 93),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R Z2264 u12 12),(R Z5628 u96 96),(R Z2264 u12 12),(R Z2264 u12 12)⟩,⟨(R u121 Z2957 121),Z6731,(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R u65 Z418 65),(R Z4431 u96 96),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u90 (R u76 Z1436 76) 90),(R Z5229 u93 93),(R u90 (R u76 Z1436 76) 90),(R u90 (R u76 Z1436 76) 90)⟩,⟨(R u63 Z2411 63),(R (R Z5723 u38 38) u102 102),(R u63 Z2411 63),(R u63 Z2411 63)⟩,⟨Z3318,Z6878,Z3318,Z3318⟩⟩,⟨⟨Z609,Z4615,Z609,Z609⟩,⟨Z1820,(R Z5434 u96 96),Z1820,Z1820⟩,⟨(R u82 Z2605 82),Z5828,(R u82 Z2605 82),(R u82 Z2605 82)⟩,⟨Z3589,(R Z7043 u28 28),Z3589,Z3589⟩⟩,⟨⟨(R u90 (R u82 Z908 82) 90),(R Z4976 u93 93),(R u90 (R u82 Z908 82) 90),(R u90 (R u82 Z908 82) 90)⟩,⟨Z2075,(R (R (R Z5536 u38 38) u93 93) u102 102),Z2075,Z2075⟩,⟨Z2825,Z6432,Z2825,Z2825⟩,⟨Z3818,Z7389,Z3818,Z3818⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3868,(R Z7615 u99 99),(R u65 Z23 65)⟩,⟨(R (R (R Z994 u18 18) u28 28) u52 52),(R (R Z5003 u38 38) u102 102),(R (R (R Z994 u18 18) u28 28) u52 52),(R (R (R Z994 u18 18) u28 28) u52 52)⟩,⟨(R u121 Z2128 121),(R Z5568 u93 93),(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨Z2874,Z6516,Z2874,Z2874⟩⟩,⟨⟨(R u7 Z302 7),(R (R Z4212 u38 38) u102 102),(R (R Z7766 u28 28) u52 52),(R u7 Z302 7)⟩,⟨Z1212,(R (R (R Z5142 u38 38) u84 84) u102 102),Z1212,Z1212⟩,⟨(R u76 Z2287 76),(R (R Z5660 u38 38) u102 102),(R u76 Z2287 76),(R u76 Z2287 76)⟩,⟨(R u57 Z3033 57),Z6761,(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨(R u76 Z479 76),Z4502,(R u76 Z479 76),(R u76 Z479 76)⟩,⟨(R (R (R (R Z1629 u16 16) u28 28) u31 31) u64 64),Z5254,(R (R (R (R Z1629 u16 16) u28 28) u31 31) u64 64),(R (R (R (R Z1629 u16 16) u28 28) u31 31) u64 64)⟩,⟨(R Z2475 u64 64),(R (R Z5748 u38 38) u102 102),(R Z2475 u64 64),(R Z2475 u64 64)⟩,⟨Z3376,(R Z6908 u31 31),Z3376,Z3376⟩⟩,⟨⟨(R u80 Z680 80),Z4698,(R u80 Z680 80),(R u80 Z680 80)⟩,⟨(R Z1868 u99 99),(R (R Z5462 u38 38) u102 102),(R Z1868 u99 99),(R Z1868 u99 99)⟩,⟨Z2697,(R Z5992 u28 28),Z2697,Z2697⟩,⟨Z3647,(R Z7150 u52 52),Z3647,Z3647⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z4050 u84 84),(R (R Z7688 u28 28) u31 31),(R u1 Z42 1)⟩,⟨Z1079,Z5029,Z1079,Z1079⟩,⟨(R Z2187 u122 122),(R Z5596 u96 96),(R Z2187 u122 122),(R Z2187 u122 122)⟩,⟨Z2912,(R Z6585 u31 31),Z2912,Z2912⟩⟩,⟨⟨(R u71 Z329 71),Z4350,(R Z7799 u99 99),(R u71 Z329 71)⟩,⟨(R u90 (R u82 Z1322 82) 90),(R Z5168 u84 84),(R u90 (R u82 Z1322 82) 90),(R u90 (R u82 Z1322 82) 90)⟩,⟨Z2334,Z5683,Z2334,Z2334⟩,⟨(R Z3118 u122 122),(R (R Z6839 u28 28) u31 31),(R Z3118 u122 122),(R Z3118 u122 122)⟩⟩,⟨⟨(R u76 Z523 76),(R (R Z4539 u38 38) u102 102),(R u76 Z523 76),(R u76 Z523 76)⟩,⟨Z1712,Z5273,Z1712,Z1712⟩,⟨(R u80 Z2498 80),Z5774,(R u80 Z2498 80),(R u80 Z2498 80)⟩,⟨Z3441,(R Z6969 u52 52),Z3441,Z3441⟩⟩,⟨⟨(R u71 Z745 71),(R Z4919 u84 84),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1977,Z5492,Z1977,Z1977⟩,⟨(R Z2743 u61 61),Z6124,(R Z2743 u61 61),(R Z2743 u61 61)⟩,⟨Z3729,Z7233,Z3729,Z3729⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4099,(R Z7715 u99 99),(R u7 (R u1 Z101 1) 7)⟩,⟨(R Z1126 u94 94),(R Z5068 u84 84),(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨(R Z2241 u99 99),(R Z5614 u96 96),(R Z2241 u99 99),(R Z2241 u99 99)⟩,⟨(R u57 Z2936 57),(R Z6684 u52 52),(R u57 Z2936 57),(R u57 Z2936 57)⟩⟩,⟨⟨(R u80 (R u71 Z365 71) 80),(R Z4414 u93 93),Z7843,(R u80 (R u71 Z365 71) 80)⟩,⟨Z1378,Z5212,Z1378,Z1378⟩,⟨(R u126 Z2380 126),(R (R Z5710 u38 38) u102 102),(R u126 Z2380 126),(R u126 Z2380 126)⟩,⟨(R u126 Z3201 126),Z6859,(R u126 Z3201 126),(R u126 Z3201 126)⟩⟩,⟨⟨(R u80 (R u76 Z583 76) 80),Z4583,(R u80 (R u76 Z583 76) 80),(R u80 (R u76 Z583 76) 80)⟩,⟨(R Z1761 u102 102),Z5304,(R Z1761 u102 102),(R Z1761 u102 102)⟩,⟨Z2556,Z5800,Z2556,Z2556⟩,⟨Z3517,(R (R Z7002 u31 31) u99 99),Z3517,Z3517⟩⟩,⟨⟨(R u82 (R u65 Z843 65) 82),(R (R Z4955 u38 38) u102 102),(R u82 (R u65 Z843 65) 82),(R u82 (R u65 Z843 65) 82)⟩,⟨(R u71 Z2023 71),(R (R (R Z5521 u38 38) u93 93) u102 102),(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R u62 Z2777 62),Z6281,(R u62 Z2777 62),(R u62 Z2777 62)⟩,⟨Z3778,Z7283,Z3778,Z3778⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),(R Z4162 u84 84),(R Z7744 u28 28),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u71 Z1174 71),(R (R Z5115 u84 84) u96 96),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨Z2270,(R Z5634 u96 96),Z2270,Z2270⟩,⟨(R u121 Z2961 121),Z6740,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R u65 Z427 65),(R Z4443 u96 96),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R Z1472 u61 61),(R Z5233 u93 93),(R Z1472 u61 61),(R Z1472 u61 61)⟩,⟨Z2428,(R (R Z5728 u38 38) u102 102),Z2428,Z2428⟩,⟨Z3324,Z6884,Z3324,Z3324⟩⟩,⟨⟨Z629,Z4632,Z629,Z629⟩,⟨Z1827,(R Z5439 u96 96),Z1827,Z1827⟩,⟨Z2630,Z5833,Z2630,Z2630⟩,⟨Z3595,Z7052,Z3595,Z3595⟩⟩,⟨⟨Z917,(R Z4981 u96 96),Z917,Z917⟩,⟨(R Z2079 u102 102),(R (R (R Z5540 u38 38) u93 93) u102 102),(R Z2079 u102 102),(R Z2079 u102 102)⟩,⟨(R u63 Z2833 63),Z6452,(R u63 Z2833 63),(R u63 Z2833 63)⟩,⟨Z3826,(R Z7581 u99 99),Z3826,Z3826⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p32433 ok32433)
