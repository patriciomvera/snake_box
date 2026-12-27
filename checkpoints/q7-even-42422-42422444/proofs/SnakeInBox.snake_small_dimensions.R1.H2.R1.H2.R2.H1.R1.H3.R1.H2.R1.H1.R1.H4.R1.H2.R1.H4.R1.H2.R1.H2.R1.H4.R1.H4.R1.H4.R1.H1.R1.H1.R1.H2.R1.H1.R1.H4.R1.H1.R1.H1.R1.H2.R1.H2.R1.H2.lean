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
private def s19130 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 1080973869248479272) (lf 57349) (lf 57349)) (node (lf 1414163272302936090) (lf 1080989262411497568) (lf 1414163272302936090) (lf 1414163272302936090)) (node (lf 136904835916005) (lf 1900614) (lf 136904835916005) (lf 136904835916005)) (lf 3424615)) (node (node (lf 94567463469188) (lf 8855392013067104190508) (lf 94567463469188) (lf 94567463469188)) (node (lf 1044953874766045380) (lf 16846028880) (lf 1044953874766045380) (lf 1044953874766045380)) (lf 62129856946257) (lf 136348770959400)) (node (node (lf 32437539397651) (lf 1026937269984591930) (lf 32437539397651) (lf 32437539397651)) (node (lf 102762974726248130400632900) (lf 7969930263337716285448) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (lf 1693419988264583256) (lf 1080980467862077524)) (node (node (lf 33538393350187) (lf 119861129461846) (lf 33538393350187) (lf 33538393350187)) (node (lf 6510321749) (lf 118757591285786) (lf 6510321749) (lf 6510321749)) (lf 3391773) (lf 125351036928028))) (node (node (node (lf 1335443) (lf 1117010363385823272) (lf 1335443) (lf 1335443)) (node (lf 13624713411) (lf 1130525561388253192) (lf 13624713411) (lf 13624713411)) (node (lf 61030076604459) (lf 936856480001867844) (lf 61030076604459) (lf 61030076604459)) (lf 3424627)) (node (node (lf 5435957261) (lf 9150666019036560490540) (lf 5435957261) (lf 5435957261)) (node (lf 1695823) (lf 138004682096710) (lf 1695823) (lf 1695823)) (lf 132506789224625) (lf 1053942377691824182)) (node (node (lf 1400995) (lf 1080989262411497530) (lf 1400995) (lf 1400995)) (node (lf 103367511432038939215151126) (lf 118756651761676) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (lf 761917) (lf 1053962168901124186)) (node (node (lf 3154468903) (lf 131956697071716) (lf 3154468903) (lf 3154468903)) (node (lf 122610177982670) (lf 111061815083046) (lf 122610177982670) (lf 122610177982670)) (lf 3178801) (lf 15435874332))) (node (node (node (lf 13221601413) (lf 8855256905078282829868) (lf 13221601413) (lf 13221601413)) (node (lf 125907571875973) (lf 1130514567479771162) (lf 125907571875973) (lf 125907571875973)) (lf 7315693613) (lf 3506557)) (node (node (lf 14161240211) (lf 128655075131446) (lf 14161240211) (lf 14161240211)) (node (lf 16040845519) (lf 91268592222216) (lf 16040845519) (lf 16040845519)) (lf 2023651) (lf 109960223260744)) (node (node (lf 56628540153895) (lf 8634031099575349706824) (lf 56628540153895) (lf 56628540153895)) (node (lf 66526963769429) (lf 7674728321559367811092) (lf 66526963769429) (lf 66526963769429)) (lf 3187075) (lf 1117019160485757030)) (node (node (lf 11215841098488869093392) (lf 1053958868151566420) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 15504007363) (lf 122057199960106) (lf 15504007363) (lf 15504007363)) (lf 3227975) (lf 1117010363385823260))) (node (node (node (lf 79791760605864921497911300) (lf 8855337969871575646252) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 40136939708425) (lf 1130517867088445482) (lf 40136939708425) (lf 40136939708425)) (lf 7449927727) (lf 128652189450268)) (node (node (lf 84023517546408279781031942) (lf 13422362682) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 1728595) (lf 9127378952) (lf 1728595) (lf 1728595)) (lf 8121147479) (lf 15704342539)) (node (node (lf 162730472685576) (lf 1080973869248675912) (lf 162730472685576) (lf 162730472685576)) (node (lf 12765570287955624935450) (lf 15570485270) (lf 12765570287955624935450) (lf 12765570287955624935450)) (lf 3244301) (lf 94564442800156)) (node (node (lf 1458324) (lf 1080981565830070358) (lf 1458324) (lf 1458324)) (node (lf 1892455) (lf 13960200272) (lf 1892455) (lf 1892455)) (lf 3490135) (lf 963864884028997672)))) (node (node (node (node (lf 155659) (lf 15301640232) (lf 155659) (lf 155659)) (node (lf 4094124061) (lf 1117019159478976608) (lf 4094124061) (lf 4094124061)) (node (lf 136904835915977) (lf 122059347443786) (lf 136904835915977) (lf 136904835915977)) (lf 3391851)) (node (node (lf 647185) (lf 8486466138791496826924) (lf 647185) (lf 647185)) (node (lf 1044953874766045320) (lf 15972868206) (lf 1044953874766045320) (lf 1044953874766045320)) (lf 1657386792527724592) (lf 1026915279751708683)) (node (node (lf 10403070090) (lf 981902372551442490) (lf 10403070090) (lf 10403070090)) (node (lf 121510599237781) (lf 8781623031379431981064) (lf 121510599237781) (lf 121510599237781)) (lf 136905775456473) (lf 981902375839809622)) (node (node (lf 11068532865973856059404) (lf 136353804124246) (lf 11068532865973856059404) (lf 11068532865973856059404)) (node (lf 14832845012) (lf 93469628776486) (lf 14832845012) (lf 14832845012)) (lf 3309863) (lf 13422362652))) (node (node (node (lf 1089541) (lf 126450683084840) (lf 1089541) (lf 1089541)) (node (lf 15235375299) (lf 138001461116940) (lf 15235375299) (lf 15235375299)) (node (lf 129207851638955) (lf 1044949475913236548) (lf 129207851638955) (lf 129207851638955)) (lf 3424633)) (node (node (lf 1204243) (lf 1053942375476838454) (lf 1204243) (lf 1204243)) (node (lf 7449747535) (lf 6124949611188743929864) (lf 7449747535) (lf 7449747535)) (lf 8892402629997261095088) (lf 109960223064122)) (node (node (lf 12013854883) (lf 1117021358502264890) (lf 12013854883) (lf 12013854883)) (node (lf 9076798002144061571222) (lf 91269397528596) (lf 9076798002144061571222) (lf 9076798002144061571222)) (lf 2105581) (lf 126452897726560)) (node (node (lf 11879702695) (lf 136354877866086) (lf 11879702695) (lf 11879702695)) (node (lf 1585320401457348688) (lf 15570616358) (lf 1585320401457348688) (lf 1585320401457348688)) (lf 3408183) (lf 963886874261880860))) (node (node (node (lf 1105927) (lf 963864884029112364) (lf 1105927) (lf 1105927)) (node (lf 8412670170696942895236) (lf 16845684774) (lf 8412670170696942895236) (lf 8412670170696942895236)) (lf 16175177957) (lf 3408255)) (node (node (lf 1243008891726479364) (lf 8486457137089800208438) (lf 1243008891726479364) (lf 1243008891726479364)) (node (lf 62128917192777) (lf 7674593206973476683784) (lf 62128917192777) (lf 62128917192777)) (lf 2056403) (lf 1080973870792310856)) (node (node (lf 88859811120682653817520134) (lf 963880277863219272) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 136903762043081) (lf 8191291198819703324692) (lf 136903762043081) (lf 136903762043081)) (lf 3318163) (lf 109955994943516)) (node (node (lf 11879702701) (lf 8634103163766457532500) (lf 11879702701) (lf 11879702701)) (node (lf 1876069) (lf 107763951239216) (lf 1876069) (lf 1876069)) (lf 3162443) (lf 1117012562409111580))) (node (node (node (lf 1138699) (lf 11543511084) (lf 1138699) (lf 1138699)) (node (lf 48933703852101) (lf 11812118576) (lf 48933703852101) (lf 48933703852101)) (lf 132507192090799) (lf 109960223064104)) (node (node (lf 963870385950048390) (lf 1080973869248479290) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 14430150867) (lf 122054918258696) (lf 14430150867) (lf 14430150867)) (lf 974903) (lf 16107266160)) (node (node (lf 58827831894059) (lf 8634112164368642523208) (lf 58827831894059) (lf 58827831894059)) (node (lf 121510733373595) (lf 8191327228716233981974) (lf 121510733373595) (lf 121510733373595)) (lf 3244303) (lf 1080958476085461020)) (node (node (lf 1396180759362289686) (lf 9150611998930776129622) (lf 1396180759362289686) (lf 1396180759362289686)) (node (lf 13208400242012121219110) (lf 15973466222) (lf 13208400242012121219110) (lf 13208400242012121219110)) (lf 3318163) (lf 1026920777309929512)))) (node (node (node (node (lf 1204357) (lf 963886874261880872) (lf 1204357) (lf 1204357)) (node (lf 1564849) (lf 8855491124144743727206) (lf 1564849) (lf 1564849)) (node (lf 136905372803273) (lf 15570960464) (lf 136905372803273) (lf 136905372803273)) (lf 3342703)) (node (node (lf 1433739) (lf 8486484153190006341676) (lf 1433739) (lf 1433739)) (node (lf 99740291233317385788735498) (lf 138002266832970) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (lf 141303419363537) (lf 900819990092513334)) (node (node (lf 33537051025429) (lf 119853210615866) (lf 33537051025429) (lf 33537051025429)) (node (lf 972894631594852500) (lf 6494001588452941152268) (lf 972894631594852500) (lf 972894631594852500)) (lf 140754200477912) (lf 1035945571099918422)) (node (node (lf 11879686285) (lf 136354072559706) (lf 11879686285) (lf 11879686285)) (node (lf 6510338135) (lf 792724798580326438) (lf 6510338135) (lf 6510338135)) (lf 3522857) (lf 1026930672914726940))) (node (node (node (lf 1409392645) (lf 1117018059967332392) (lf 1409392645) (lf 1409392645)) (node (lf 55531042054213) (lf 138001461198870) (lf 55531042054213) (lf 55531042054213)) (node (lf 9224435015574619766954) (lf 999917870841004102) (lf 9224435015574619766954) (lf 9224435015574619766954)) (lf 3539321)) (node (node (lf 10134659219) (lf 900819987475267638) (lf 10134659219) (lf 10134659219)) (node (lf 6375989319) (lf 666607516339306504) (lf 6375989319) (lf 6375989319)) (lf 974965) (lf 119852807700491)) (node (node (lf 1417379) (lf 13422559304) (lf 1417379) (lf 1417379)) (node (lf 1777753) (lf 792714902975676436) (lf 1777753) (lf 1777753)) (lf 210014640652382) (lf 136348770959456)) (node (node (lf 12819226795) (lf 963886874932985940) (lf 12819226795) (lf 12819226795)) (node (lf 7181475939) (lf 127556100866086) (lf 7181475939) (lf 7181475939)) (lf 3391803) (lf 1035944469373550620))) (node (node (node (lf 581639) (lf 1080958476085575724) (lf 581639) (lf 581639)) (node (lf 56630687883331) (lf 1130514568285077542) (lf 56630687883331) (lf 56630687883331)) (lf 62129856929895) (lf 100064886702108)) (node (node (lf 14295408787) (lf 8412679167994082541622) (lf 14295408787) (lf 14295408787)) (node (lf 12396716473473078771728) (lf 93467615510536) (lf 12396716473473078771728) (lf 12396716473473078771728)) (lf 1728691) (lf 14362402902)) (node (node (lf 127005875364007) (lf 8855401035659521736776) (lf 127005875364007) (lf 127005875364007)) (node (lf 14564368585) (lf 855775198732140566) (lf 14564368585) (lf 14564368585)) (lf 3547567) (lf 6442778652)) (node (node (lf 131953275027628) (lf 8855491114249139077204) (lf 131953275027628) (lf 131953275027628)) (node (lf 1603345246266892356) (lf 118759067680816) (lf 1603345246266892356) (lf 1603345246266892356)) (lf 3244369) (lf 131948912312348))) (node (node (node (lf 614411) (lf 131952938975276) (lf 614411) (lf 614411)) (node (lf 119311039013061) (lf 138000521019440) (lf 119311039013061) (lf 119311039013061)) (lf 131407411994799) (lf 117657073008680)) (node (node (lf 1237129) (lf 786490) (lf 1237129) (lf 1237129)) (node (lf 14698602707) (lf 7453367386077380771848) (lf 14698602707) (lf 14698602707)) (lf 16712130791) (lf 963886877550231636)) (node (node (lf 129204361732267) (lf 117661971955796) (lf 129204361732267) (lf 129204361732267)) (node (lf 9224371956933029675162) (lf 747682205236772890) (lf 9224371956933029675162) (lf 9224371956933029675162)) (lf 3195157) (lf 12214255644)) (node (node (lf 855784546461073558) (lf 1026940568519573594) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 131407277777063) (lf 118760409858116) (lf 131407277777063) (lf 131407277777063)) (lf 3514795) (lf 125351036928040)))) (node (node (node (node (lf 1597575) (lf 1117009263874179112) (lf 1597575) (lf 1597575)) (node (lf 1597507) (lf 137997836664840) (lf 1597507) (lf 1597507)) (node (lf 1117024664621465800) (lf 130856380121176) (lf 1117024664621465800) (lf 1117024664621465800)) (lf 3457393)) (node (node (lf 1695919) (lf 1116987273641721900) (lf 1695919) (lf 1695919)) (node (lf 1053955576127045770) (lf 16846225598) (lf 1053955576127045770) (lf 1053955576127045770)) (lf 132507057856689) (lf 963870384875814966)) (node (node (lf 6375596055) (lf 1117012562409111610) (lf 6375596055) (lf 6375596055)) (node (lf 48934106488855) (lf 7674638245168773726220) (lf 48934106488855) (lf 48934106488855)) (lf 2056411) (lf 1117010364392734806)) (node (node (lf 1433647) (lf 16107044960) (lf 1433647) (lf 1433647)) (node (lf 122610177982670) (lf 8781442903887011250214) (lf 122610177982670) (lf 122610177982670)) (lf 3326251) (lf 14362001436))) (node (node (node (lf 1122437) (lf 100067101294636) (lf 1122437) (lf 1122437)) (node (lf 125907571876035) (lf 1130494776270176282) (lf 125907571876035) (lf 125907571876035)) (node (lf 7315742821) (lf 1044957173300052048) (lf 7315742821) (lf 7315742821)) (lf 3391869)) (node (node (lf 10403111059) (lf 9150485880549023481910) (lf 10403111059) (lf 10403111059)) (node (lf 14966989007) (lf 6125012661583527231496) (lf 14966989007) (lf 14966989007)) (lf 811059) (lf 954873081225707592)) (node (node (lf 1876101) (lf 136352864600136) (lf 1876101) (lf 1876101)) (node (lf 53332287348809) (lf 114359142055956) (lf 53332287348809) (lf 53332287348809)) (lf 17249018097) (lf 1053967666459263076)) (node (node (lf 16040583343) (lf 8855401042256591503444) (lf 16040583343) (lf 16040583343)) (node (lf 15772459235) (lf 107763548586026) (lf 15772459235) (lf 15772459235)) (lf 3195205) (lf 981902372551442460))) (node (node (node (lf 1122313) (lf 7896107278036934131756) (lf 1122313) (lf 1122313)) (node (lf 98531217821735768159698950) (lf 16845717546) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (lf 7584210991) (lf 119856096296988)) (node (node (lf 1237015) (lf 8412697182392592056374) (lf 1237015) (lf 1237015)) (node (lf 131955422773448) (lf 792708305905909768) (lf 131955422773448) (lf 131955422773448)) (lf 958549) (lf 1138784)) (node (node (lf 1035927981531652230) (lf 9150566955237920948296) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 1794139) (lf 111060741341206) (lf 1794139) (lf 1794139)) (lf 3260681) (lf 819749693805658140)) (node (node (lf 1466515) (lf 8634058128869695373398) (lf 1466515) (lf 1466515)) (node (lf 15906709733) (lf 7969876242132420296752) (lf 15906709733) (lf 15906709733)) (lf 3424597) (lf 94561892663336))) (node (node (node (lf 1663115) (lf 954857685445673004) (lf 1663115) (lf 1663115)) (node (lf 128106595131529) (lf 1130534360165761072) (lf 128106595131529) (lf 128106595131529)) (lf 1080995317913600174) (lf 125353654517800)) (node (node (lf 1777813) (lf 16107044922) (lf 1777813) (lf 1777813)) (node (lf 14698569875) (lf 8781532959386884407304) (lf 14698569875) (lf 14698569875)) (lf 16577781943) (lf 116557561462868)) (node (node (lf 1053937981860438154) (lf 126458065109076) (lf 1053937981860438154) (lf 1053937981860438154)) (node (lf 1810525) (lf 8781415875692177211418) (lf 1810525) (lf 1810525)) (lf 3227927) (lf 475164)) (node (node (lf 1107989974220062870) (lf 8855473103149164445786) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 1108013067185963174) (lf 13556596806) (lf 1108013067185963174) (lf 1108013067185963174)) (lf 3457381) (lf 954873077803057192))))) (node (node (node (node (node (lf 155653) (lf 1117002666804314152) (lf 155653) (lf 155653)) (node (lf 11584825526706189451290) (lf 1117018059967332448) (lf 11584825526706189451290) (lf 11584825526706189451290)) (node (lf 128108608659657) (lf 15972810822) (lf 128108608659657) (lf 128108608659657)) (lf 3457383)) (node (node (lf 9463480452) (lf 9150539918246993887276) (lf 9463480452) (lf 9463480452)) (node (lf 972891882211803272) (lf 16846143582) (lf 972891882211803272) (lf 972891882211803272)) (lf 62129856716849) (lf 819749693805658123)) (node (node (lf 50031738724379) (lf 1035944469373550650) (lf 50031738724379) (lf 50031738724379)) (node (lf 102762974726248130400632852) (lf 1044949471886704648) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (lf 206716307161204) (lf 1117009264881107028)) (node (node (lf 26941055131661) (lf 14362083414) (lf 26941055131661) (lf 26941055131661)) (node (lf 6510321693) (lf 15570518042) (lf 6510321693) (lf 6510321693)) (lf 3162407) (lf 128649974464540))) (node (node (node (lf 1597587) (lf 1035947767908483112) (lf 1597587) (lf 1597587)) (node (lf 14161584323) (lf 1130496974353940492) (lf 14161584323) (lf 14161584323)) (node (lf 13355938164705535475754) (lf 972885277557702724) (lf 13355938164705535475754) (lf 13355938164705535475754)) (lf 3252619)) (node (node (lf 3288473609) (lf 900819985864540214) (lf 3288473609) (lf 3288473609)) (node (lf 5436465227) (lf 1130517869235929162) (lf 5436465227) (lf 5436465227)) (lf 141303419117745) (lf 1080963975456096310)) (node (node (lf 1466531) (lf 1053968763756265530) (lf 1466531) (lf 1466531)) (node (lf 135804653084887) (lf 15570403340) (lf 135804653084887) (lf 135804653084887)) (lf 1711431637323710524) (lf 125353386082400)) (node (node (lf 7449468971) (lf 136354743648356) (lf 7449468971) (lf 7449468971)) (node (lf 53332690018385) (lf 114360350015526) (lf 53332690018385) (lf 53332690018385)) (lf 3244337) (lf 15704342556))) (node (node (node (lf 1220741) (lf 9150404810258172526636) (lf 1220741) (lf 1220741)) (node (lf 1026937276696404162) (lf 1130534358689366042) (lf 1026937276696404162) (lf 1026937276696404162)) (lf 16175177963) (lf 3539325)) (node (node (lf 7748434236364146507923) (lf 131953610063926) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 1071978771065200842) (lf 7231871349203642138632) (lf 1071978771065200842) (lf 1071978771065200842)) (lf 2023635) (lf 109960491696200)) (node (node (lf 56628540137507) (lf 8855392028460266979400) (lf 56628540137507) (lf 56628540137507)) (node (lf 66526426865737) (lf 936830091722801172) (lf 66526426865737) (lf 66526426865737)) (lf 3195139) (lf 1117019160754192486)) (node (node (lf 91882494582086001678942224) (lf 1080980466318442580) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (node (lf 15504007331) (lf 15570649130) (lf 15504007331) (lf 15504007331)) (lf 3260743) (lf 1026940568519524380))) (node (node (node (lf 9740205152083120300038) (lf 9150485875051465343020) (lf 9740205152083120300038) (lf 9740205152083120300038)) (node (lf 48933703852103) (lf 1130525563669954602) (lf 48933703852103) (lf 48933703852103)) (lf 110620845065368920025317422) (lf 136348770959388)) (node (node (lf 12282159251) (lf 109957605818426) (lf 12282159251) (lf 12282159251)) (node (lf 5839167571) (lf 111059801817096) (lf 5839167571) (lf 5839167571)) (lf 8121147447) (lf 15704612970)) (node (node (lf 162730942472200) (lf 1117002666804510792) (lf 162730942472200) (lf 162730942472200)) (node (lf 12765561280206010400794) (lf 130851950936086) (lf 12765561280206010400794) (lf 12765561280206010400794)) (lf 3326221) (lf 1026915279751708700)) (node (node (lf 1499191) (lf 1117010363385905238) (lf 1499191) (lf 1499191)) (node (lf 65428391780423) (lf 14497071192) (lf 65428391780423) (lf 65428391780423)) (lf 3359067) (lf 94564442800168)))) (node (node (node (node (lf 548883) (lf 15704342568) (lf 548883) (lf 548883)) (node (lf 4094009373) (lf 1080992560946430048) (lf 4094009373) (lf 4094009373)) (node (lf 136905372803301) (lf 15570911306) (lf 136905372803301) (lf 136905372803301)) (lf 3441003)) (node (node (lf 385055) (lf 8634040091381441675308) (lf 385055) (lf 385055)) (node (lf 1663051) (lf 16846274670) (lf 1663051) (lf 1663051)) (lf 132507192107185) (lf 1053936877918584843)) (node (node (lf 14631002250) (lf 1026938369496236090) (lf 14631002250) (lf 14631002250)) (node (lf 119311307415701) (lf 1044957168468213768) (lf 119311307415701) (lf 119311307415701)) (lf 141303956185305) (lf 117656804655190)) (node (node (lf 11879686315) (lf 14630518874) (lf 11879686315) (lf 11879686315)) (node (lf 1826911) (lf 8191120071929467584550) (lf 1826911) (lf 1826911)) (lf 3326247) (lf 954873077803057180))) (node (node (node (lf 872488965) (lf 128649974775848) (lf 872488965) (lf 872488965)) (node (lf 1017928978064244931) (lf 1130496975025029142) (lf 1017928978064244931) (lf 1017928978064244931)) (node (lf 9224444023324234498250) (lf 1044953873959813188) (lf 9224444023324234498250) (lf 9224444023324234498250)) (lf 3449251)) (node (node (lf 1543675923) (lf 1080963973643714614) (lf 1543675923) (lf 1543675923)) (node (lf 5302214727) (lf 76974940848136) (lf 5302214727) (lf 5302214727)) (lf 9445818464107209818288) (lf 475147)) (node (node (lf 15235080355) (lf 116561655005256) (lf 15235080355) (lf 15235080355)) (node (lf 1108004270019068054) (lf 747678906701889556) (lf 1108004270019068054) (lf 1108004270019068054)) (lf 2105565) (lf 126453166162016)) (node (node (lf 12819243183) (lf 131957099724906) (lf 12819243183) (lf 12819243183)) (node (lf 1585320401323098192) (lf 130853024677926) (lf 1585320401323098192) (lf 1585320401323098192)) (lf 3424567) (lf 981901273039798300))) (node (node (node (lf 73735) (lf 981879282807029804) (lf 73735) (lf 73735)) (node (lf 1026937276495052932) (lf 138001461329958) (lf 1026937276495052932) (lf 1026937276495052932)) (lf 16175177901) (lf 3441023)) (node (node (lf 10182981046450943836164) (lf 8634031089679745056822) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 62128917192721) (lf 7969741112153366380552) (lf 62128917192721) (lf 62128917192721)) (lf 2056371) (lf 1117002667811340360)) (node (node (lf 88859811120685952352403462) (lf 8412679177889687191624) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 14564384969) (lf 1044949472692011028) (lf 14564384969) (lf 14564384969)) (lf 3350935) (lf 327708)) (node (node (lf 132503030849709) (lf 9150611997831264501844) (lf 132503030849709) (lf 132503030849709)) (node (lf 13134604257418382426180) (lf 11811733552) (lf 13134604257418382426180) (lf 13134604257418382426180)) (lf 3195211) (lf 125351037239324))) (node (node (node (lf 106507) (lf 125355869110316) (lf 106507) (lf 106507)) (node (lf 44535120437257) (lf 16845766704) (lf 44535120437257) (lf 44535120437257)) (lf 132507192058063) (lf 1105960)) (node (node (lf 1237141) (lf 14227767354) (lf 1237141) (lf 1237141)) (node (lf 14698586323) (lf 15570370568) (lf 14698586323) (lf 14698586323)) (lf 7986798679) (lf 16644104312)) (node (node (lf 90068884478223274941366282) (lf 8855473093253559795784) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 122610245066955) (lf 8781650060673777647638) (lf 122610245066955) (lf 122610245066955)) (lf 3293455) (lf 1116987273641295900)) (node (node (lf 11437512780695877238806) (lf 8634112172065223917654) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 131407277777123) (lf 13153910852) (lf 131407277777123) (lf 131407277777123)) (lf 3408225) (lf 1053942375476805672)))) (node (node (node (node (lf 1597573) (lf 116554675683368) (lf 1597573) (lf 1597573)) (node (lf 2105535) (lf 9150666053121420951658) (lf 2105535) (lf 2105535)) (node (lf 1117024664621465828) (lf 130855843250256) (lf 1117024664621465828) (lf 1117024664621465828)) (lf 3375473)) (node (node (lf 1695883) (lf 1026915279752134700) (lf 1695883) (lf 1695883)) (node (lf 129206509461699) (lf 138002669486160) (lf 129206509461699) (lf 129206509461699)) (lf 141303419363505) (lf 12214255627)) (node (node (lf 85837127663780156267462668) (lf 1026940568519524410) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 990909030104334484) (lf 91268860657676) (lf 990909030104334484) (lf 990909030104334484)) (lf 136905708339416) (lf 1035945571368353878)) (node (node (lf 15906250925) (lf 15301640288) (lf 15906250925) (lf 15906250925)) (node (lf 6510338079) (lf 7453277330577507614758) (lf 6510338079) (lf 6510338079)) (lf 3162411) (lf 1053952271081603100))) (node (node (node (lf 4630618117) (lf 1117024657037197352) (lf 4630618117) (lf 4630618117)) (node (lf 55531042021381) (lf 1130514567211335702) (lf 55531042021381) (lf 55531042021381)) (node (lf 9224444022773874507946) (lf 127557845057606) (lf 9224444022773874507946) (lf 9224444022773874507946)) (lf 3187075)) (node (node (lf 10403094675) (lf 8412616117599299239990) (lf 10403094675) (lf 10403094675)) (node (lf 7449731143) (lf 6124994647185017716744) (lf 7449731143) (lf 7449731143)) (lf 974947) (lf 119856096297018)) (node (node (lf 1876131) (lf 125357748158536) (lf 1876131) (lf 1876131)) (node (lf 53332287348821) (lf 12751896596) (lf 53332287348821) (lf 53332287348821)) (lf 25636552814) (lf 1035953267681312868)) (node (node (lf 16040452267) (lf 8412679184486756958292) (lf 16040452267) (lf 16040452267)) (node (lf 6778806339) (lf 1071961176059789350) (lf 6778806339) (lf 6778806339)) (lf 3522875) (lf 1053958868151468060))) (node (node (node (lf 1122439) (lf 1116987273641410604) (lf 1122439) (lf 1122439)) (node (lf 98530627489893313900199942) (lf 1130517866820010022) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (lf 7584211051) (lf 109960223064092)) (node (node (lf 1220741) (lf 8634040096878999814198) (lf 1220741) (lf 1220741)) (node (lf 101553901350691461298454544) (lf 7231889363602151653384) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (lf 1126035161941164210) (lf 14362435670)) (node (node (lf 819750800901554310) (lf 9150548940839411433544) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 16711885013) (lf 96767089967126) (lf 16711885013) (lf 16711885013)) (lf 3178761) (lf 125351036780572)) (node (node (lf 3959873587) (lf 9150639019429028773972) (lf 3959873587) (lf 3959873587)) (node (lf 128108474425541) (lf 122057602613296) (lf 128108474425541) (lf 128108474425541)) (lf 3342673) (lf 136347495694364))) (node (node (node (lf 1155211) (lf 136350985551916) (lf 1155211) (lf 1155211)) (node (lf 128107132035269) (lf 1130514568956166192) (lf 128107132035269) (lf 128107132035269)) (lf 1080995317913796814) (lf 9060483112)) (node (node (lf 1777815) (lf 15301640250) (lf 1777815) (lf 1777815)) (node (lf 14430134467) (lf 7674728314962298044424) (lf 14430134467) (lf 14430134467)) (lf 16712130775) (lf 963886877818667092)) (node (node (lf 129204227498147) (lf 119860995244116) (lf 129204227498147) (lf 129204227498147)) (node (lf 9224371956933029609626) (lf 8191102050933888303130) (lf 9224371956933029609626) (lf 9224371956933029609626)) (lf 3227925) (lf 981884780365135900)) (node (node (lf 1107989974220161190) (lf 1053962166686449754) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 1108016365787996386) (lf 122058944790596) (lf 1108016365787996386) (lf 1108016365787996386)) (lf 3375461) (lf 128649974464552)))) (node (node (node (node (lf 1204363) (lf 117654187327528) (lf 1204363) (lf 1204363)) (node (lf 4765294659) (lf 1130514566271811592) (lf 4765294659) (lf 4765294659)) (node (lf 1117024664621449416) (lf 15571075166) (lf 1117024664621449416) (lf 1117024664621449416)) (lf 3482023)) (node (node (lf 113261375733894) (lf 8634112148975479734316) (lf 113261375733894) (lf 113261375733894)) (node (lf 1053962173398212746) (lf 138004682752110) (lf 1053962173398212746) (lf 1053962173398212746)) (lf 132507057660081) (lf 1026920777309929483)) (node (node (lf 1335331) (lf 136347495694394) (lf 1335331) (lf 1335331)) (node (lf 52232641470487) (lf 12751831052) (lf 52232641470487) (lf 52232641470487)) (lf 958525) (lf 1117010364661170262)) (node (node (lf 3288719403) (lf 16643981408) (lf 3288719403) (lf 3288719403)) (node (lf 14967062742) (lf 12752044070) (lf 14967062742) (lf 14967062742)) (lf 3391789) (lf 14630469660))) (node (node (node (lf 13221568645) (lf 7822239236948668891180) (lf 13221568645) (lf 13221568645)) (node (lf 125908377182403) (lf 1130496975293464602) (lf 125908377182403) (lf 125908377182403)) (lf 7315742765) (lf 3416479)) (node (node (lf 12013723795) (lf 119858981978166) (lf 12013723795) (lf 12013723795)) (node (lf 16040730831) (lf 84671522357256) (lf 16040730831) (lf 16040730831)) (lf 679987) (lf 954873081494143048)) (node (node (lf 125355869618308) (lf 7896161336625625464904) (lf 125355869618308) (lf 125355869618308)) (node (lf 66526963769431) (lf 15570468884) (lf 66526963769431) (lf 66526963769431)) (lf 2105593) (lf 1053968765970890854)) (node (node (lf 1450033) (lf 9150548947436481200212) (lf 1450033) (lf 1450033)) (node (lf 15369789635) (lf 11409080362) (lf 15369789635) (lf 15369789635)) (lf 3342661) (lf 117654187327516))) (node (node (node (lf 40134926016521) (lf 900814489917128748) (lf 40134926016521) (lf 40134926016521)) (node (lf 1646665) (lf 138001461362730) (lf 1646665) (lf 1646665)) (lf 7449960551) (lf 9060483100)) (node (node (lf 10256632915856606773254) (lf 1026920777310273590) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 16107839694) (lf 8781442887394336833544) (lf 16107839694) (lf 16107839694)) (lf 2023543) (lf 15301959780)) (node (node (lf 8486322024707295297670) (lf 1026930672914923592) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 52232909840411) (lf 114359276273686) (lf 52232909840411) (lf 52232909840411)) (lf 3293449) (lf 11543085084)) (node (node (lf 12282388643) (lf 9150566962934502342742) (lf 12282388643) (lf 12282388643)) (node (lf 15638241477) (lf 13154893892) (lf 15638241477) (lf 15638241477)) (lf 3473749) (lf 900814488306286632))) (node (node (node (lf 80999653353768227677749252) (lf 8412670155297269645356) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 128107668971721) (lf 2056382) (lf 128107668971721) (lf 128107668971721)) (lf 1080995317645164718) (lf 126453166161960)) (node (node (lf 1777801) (lf 16643981370) (lf 1777801) (lf 1777801)) (node (lf 8043744303020015894674) (lf 936823494653034504) (lf 8043744303020015894674) (lf 8043744303020015894674)) (lf 16577650871) (lf 1026937269984591883)) (node (node (lf 1053936882281627786) (lf 128657088397396) (lf 1053936882281627786) (lf 1053936882281627786)) (node (lf 6510321755) (lf 12751945754) (lf 6510321755) (lf 6510321755)) (lf 3277079) (lf 116553870163996)) (node (node (lf 33539064487979) (lf 8855491117547673960538) (lf 33539064487979) (lf 33539064487979)) (node (lf 1108016365787996326) (lf 13959299142) (lf 1108016365787996326) (lf 1108016365787996326)) (lf 3506533) (lf 963880277192015912))))) (node (node (node (node (node (lf 286725) (lf 14227767336) (lf 286725) (lf 286725)) (node (lf 1414162721943142426) (lf 1053968763756265568) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 136905372803303) (lf 114362765934666) (lf 136905372803303) (lf 136905372803303)) (lf 3539303)) (node (node (lf 11543879818) (lf 963864884700430380) (lf 11543879818) (lf 11543879818)) (node (lf 1044949476249731208) (lf 1900661) (lf 1044949476249731208) (lf 1044949476249731208)) (lf 1657386792662171728) (lf 11543085067)) (node (node (lf 50031738740763) (lf 1080980466318344250) (lf 50031738740763) (lf 50031738740763)) (node (lf 102762974726248130400518164) (lf 8191327221019652587528) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (lf 1693419988264583256) (lf 1117009265149542484)) (node (node (lf 11068532865974057410602) (lf 125358687682646) (lf 11068532865974057410602) (lf 11068532865974057410602)) (node (lf 6241820701) (lf 130852219371546) (lf 6241820701) (lf 6241820701)) (lf 3211559) (lf 131948912001052))) (node (node (node (lf 1597603) (lf 1053962166686400552) (lf 1597603) (lf 1597603)) (node (lf 15235326147) (lf 1130500272888872972) (lf 15235326147) (lf 15235326147)) (node (lf 13355938164705535279146) (lf 127556502732868) (lf 13355938164705535279146) (lf 13355938164705535279146)) (lf 3375481)) (node (node (lf 5435957257) (lf 12214288438) (lf 5435957257) (lf 5435957257)) (node (lf 5436465223) (lf 1130534361910591562) (lf 5436465223) (lf 5436465223)) (lf 9445818464107210014928) (lf 1116992772206690358)) (node (node (lf 1859747) (lf 1080990361923141690) (lf 1859747) (lf 1859747)) (node (lf 1108007568621101266) (lf 130851279847436) (lf 1108007568621101266) (lf 1108007568621101266)) (lf 2105595) (lf 125351037239307)) (node (node (lf 7449468967) (lf 128658296356966) (lf 7449468967) (lf 7449468967)) (node (lf 12986944728738600517712) (lf 118758396592166) (lf 12986944728738600517712) (lf 12986944728738600517712)) (lf 3309873) (lf 16107044892))) (node (node (node (lf 13221666949) (lf 11543199788) (lf 13221666949) (lf 13221666949)) (node (lf 954873085387358340) (lf 1130496976098770982) (lf 954873085387358340) (lf 954873085387358340)) (lf 15906726117) (lf 3359103)) (node (node (lf 1220629) (lf 136351656640566) (lf 1220629) (lf 1220629)) (node (lf 1712209) (lf 747672309632122888) (lf 1712209) (lf 1712209)) (lf 2023603) (lf 1026930675263766600)) (node (node (lf 88858040197222780681601030) (lf 9150539933640156676168) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 66526963769417) (lf 127553281507348) (lf 66526963769417) (lf 66526963769417)) (lf 3252619) (lf 94560953106460)) (node (node (lf 11216124826914795126800) (lf 1117009263874277460) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 15772442819) (lf 130853293113386) (lf 15772442819) (lf 15772442819)) (lf 3293511) (lf 1035947767908483100))) (node (node (node (lf 13490004101) (lf 116559775957036) (lf 13490004101) (lf 13490004101)) (node (lf 44535120453641) (lf 138004279935018) (lf 44535120453641) (lf 44535120453641)) (lf 132507192090855) (lf 100064886702120)) (node (node (lf 14429905047) (lf 1026930672914726970) (lf 14429905047) (lf 14429905047)) (node (lf 6107603027) (lf 114358336749576) (lf 6107603027) (lf 6107603027)) (lf 974951) (lf 16107233392)) (node (node (lf 1400875) (lf 8634103157169387765832) (lf 1400875) (lf 1400875)) (node (lf 122610379350219) (lf 127556100734998) (lf 122610379350219) (lf 122610379350219)) (lf 3162383) (lf 1035922479140667420)) (node (node (lf 30239992635415) (lf 8634103164865969160278) (lf 30239992635415) (lf 30239992635415)) (node (lf 61029808136231) (lf 14899724382) (lf 61029808136231) (lf 61029808136231)) (lf 3391835) (lf 1116987273641295912)))) (node (node (node (node (lf 77978150488493595035746308) (lf 16107044904) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 12819292335) (lf 1117024657037197408) (lf 12819292335) (lf 12819292335)) (node (lf 132506789388489) (lf 118761215164496) (lf 132506789388489) (lf 132506789388489)) (lf 3162479)) (node (node (lf 647199) (lf 8855401020266358947884) (lf 647199) (lf 647199)) (node (lf 12175256455500754599946) (lf 138001864179780) (lf 12175256455500754599946) (lf 12175256455500754599946)) (lf 132507192074449) (lf 1053936880133685292)) (node (node (lf 119857170497674) (lf 1080981565829988410) (lf 119857170497674) (lf 119857170497674)) (node (lf 990910679573217476) (lf 81373255860236) (lf 990910679573217476) (lf 990910679573217476)) (lf 1153058410315186392) (lf 117657073090646)) (node (node (lf 97318390292621) (lf 125358956118106) (lf 97318390292621) (lf 97318390292621)) (node (lf 53332690034775) (lf 1044928583178731558) (lf 53332690034775) (lf 53332690034775)) (lf 3408169) (lf 963880277192015900))) (node (node (node (lf 1409359877) (lf 131948912312360) (lf 1409359877) (lf 1409359877)) (node (lf 1613893) (lf 1130500273559961622) (lf 1613893) (lf 1613893)) (node (lf 9224444023324234498218) (lf 972891874627551302) (lf 9224444023324234498218) (lf 9224444023324234498218)) (lf 3473785)) (node (node (lf 1812111379) (lf 109963377180726) (lf 1812111379) (lf 1812111379)) (node (lf 6375989323) (lf 81372987424776) (lf 6375989323) (lf 6375989323)) (lf 9445818464106941382832) (lf 1138746)) (node (node (lf 12013887651) (lf 117661166649416) (lf 12013887651) (lf 12013887651)) (node (lf 1108007568621101206) (lf 8191102047635353419796) (lf 1108007568621101206) (lf 1108007568621101206)) (lf 1941725) (lf 131950455947360)) (node (node (lf 16040468655) (lf 136355146301546) (lf 16040468655) (lf 16040468655)) (node (lf 1859683) (lf 104464745283622) (lf 1859683) (lf 1859683)) (lf 3522871) (lf 116554675683356))) (node (node (node (lf 188423) (lf 1026915279751823404) (lf 188423) (lf 188423)) (node (lf 1026937276696404100) (lf 1130511269750145062) (lf 1026937276696404100) (lf 1026937276696404100)) (lf 15906676909) (lf 3506559)) (node (node (lf 1243039678052057092) (lf 9150539923744552026166) (lf 1243039678052057092) (lf 1243039678052057092)) (node (lf 12396644407632502259728) (lf 8191102041038283653128) (lf 12396644407632502259728) (lf 12396644407632502259728)) (lf 1859795) (lf 14228185172)) (node (node (lf 100617059360931) (lf 8486466154184659615816) (lf 100617059360931) (lf 100617059360931)) (node (lf 16711885015) (lf 6494001593950499291158) (lf 16711885015) (lf 16711885015)) (lf 3482023) (lf 117653515862044)) (node (node (lf 16174686383) (lf 8634112170965712289876) (lf 16174686383) (lf 16174686383)) (node (lf 1603345246266892386) (lf 111062486171696) (lf 1603345246266892386) (lf 1603345246266892386)) (lf 3244363) (lf 126450683084828))) (node (node (node (lf 221195) (lf 126455380754476) (lf 221195) (lf 221195)) (node (lf 48933166948361) (lf 138001461411888) (lf 48933166948361) (lf 48933166948361)) (lf 132507192058031) (lf 116557561364520)) (node (node (lf 10134659209) (lf 14362001466) (lf 10134659209) (lf 10134659209)) (node (lf 14295916739) (lf 130851011411976) (lf 14295916739) (lf 14295916739)) (lf 7986798647) (lf 16643981323)) (node (node (lf 90068884532267570048622602) (lf 8855491107652069310536) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 122610245001371) (lf 91269800181786) (lf 122610245001371) (lf 122610245001371)) (lf 3326223) (lf 100059450884124)) (node (node (lf 105015642841255) (lf 8855491115348650704982) (lf 105015642841255) (lf 105015642841255)) (node (lf 128108608643239) (lf 111063828348996) (lf 128108608643239) (lf 128108608643239)) (lf 3440993) (lf 475176)))) (node (node (node (node (lf 1204359) (lf 1026937269984591912) (lf 1204359) (lf 1204359)) (node (lf 2105521) (lf 1130496974085505032) (lf 2105521) (lf 2105521)) (node (lf 1080992019110461640) (lf 122060286967896) (lf 1080992019110461640) (lf 1080992019110461640)) (lf 3408241)) (node (node (lf 1433735) (lf 1053936877919010860) (lf 1433735) (lf 1433735)) (node (lf 129207314768067) (lf 138003206357080) (lf 129207314768067) (lf 129207314768067)) (lf 132507191877809) (lf 12214951990)) (node (node (lf 2080595991) (lf 1035947767908483130) (lf 2080595991) (lf 2080595991)) (node (lf 1761367) (lf 8191102043237306908684) (lf 1761367) (lf 1761367)) (lf 140754200363224) (lf 1053959969877868630)) (node (node (lf 15906218125) (lf 15435874400) (lf 15906218125) (lf 15906218125)) (node (lf 6376087639) (lf 7674638259462424887334) (lf 6376087639) (lf 6376087639)) (lf 3195179) (lf 1080973869248479260))) (node (node (node (lf 4630683653) (lf 819749694074175532) (lf 4630683653) (lf 4630683653)) (node (lf 11953868501719538221060) (lf 1130517865746268182) (lf 11953868501719538221060) (lf 11953868501719538221060)) (node (lf 1941613) (lf 127558247759942) (lf 1941613) (lf 1941613)) (lf 3219847)) (node (node (lf 12013707411) (lf 8633977046484216512566) (lf 12013707411) (lf 12013707411)) (node (lf 7449862223) (lf 82472499068936) (lf 7449862223) (lf 7449862223)) (lf 974931) (lf 125351036928011)) (node (node (lf 1417349) (lf 126457259802696) (lf 1417349) (lf 1417349)) (node (lf 48934106603593) (lf 9932685332) (lf 48934106603593) (lf 48934106603593)) (lf 25636552798) (lf 1035953267949748324)) (node (node (lf 12819226791) (lf 8486466160781729382484) (lf 12819226791) (lf 12819226791)) (node (lf 7181492323) (lf 7969876236634862157862) (lf 7181492323) (lf 7181492323)) (lf 3350935) (lf 1080980466318344220))) (node (node (node (lf 1237127) (lf 109962706092076) (lf 1237127) (lf 1237127)) (node (lf 98531217785703672605851654) (lf 1130525563401519142) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (lf 7584211047) (lf 1105948)) (node (node (lf 14295408773) (lf 8855401025763917086774) (lf 14295408773) (lf 14295408773)) (node (lf 132505178595529) (lf 96766150443016) (lf 132505178595529) (lf 132505178595529)) (lf 991349) (lf 14630871130)) (node (node (lf 1035923583015338118) (lf 981894676372734024) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 16711885001) (lf 8191147084731138834454) (lf 16711885001) (lf 16711885001)) (lf 3211529) (lf 128649974317084)) (node (node (lf 1499315) (lf 9150666041026793046100) (lf 1499315) (lf 1499315)) (node (lf 15638241507) (lf 15570698288) (lf 15638241507) (lf 15638241507)) (lf 3375445) (lf 1035953265466703900))) (node (node (node (lf 1269899) (lf 7896161321232462676012) (lf 1269899) (lf 1269899)) (node (lf 114912455598217) (lf 1130517867491098672) (lf 114912455598217) (lf 114912455598217)) (lf 1080995317913796782) (lf 9328918568)) (node (node (lf 14563860617) (lf 15435874362) (lf 14563860617) (lf 14563860617)) (node (lf 14430134419) (lf 7969876220142187741192) (lf 14430134419) (lf 14430134419)) (lf 16712130743) (lf 981901276328181844)) (node (node (lf 783720904639398026) (lf 14227865684) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 9224362949183415074970) (lf 93468823470106) (lf 9224362949183415074970) (lf 9224362949183415074970)) (lf 3162391) (lf 100062001020956)) (node (node (lf 1107989974220161174) (lf 1117012562409160794) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 9076870068535266394278) (lf 15570862148) (lf 9076870068535266394278) (lf 9076870068535266394278)) (lf 3391845) (lf 136347495383080)))) (node (node (node (node (lf 1335435) (lf 1026938369496236072) (lf 1335435) (lf 1335435)) (node (lf 5033730115) (lf 1130517864806744072) (lf 5033730115) (lf 5033730115)) (node (lf 1925227) (lf 130856782774366) (lf 1925227) (lf 1925227)) (lf 3359091)) (node (node (lf 1140957193) (lf 8855473077860397006892) (lf 1140957193) (lf 1140957193)) (node (lf 1053962173196812426) (lf 138002265882694) (lf 1053962173196812426) (lf 1053962173196812426)) (lf 141303419314385) (lf 1026920779927552054)) (node (node (lf 2886000675) (lf 1035953265466703930) (lf 2886000675) (lf 2886000675)) (node (lf 52232641372183) (lf 111060070252556) (lf 52232641372183) (lf 52232641372183)) (lf 893021) (lf 119856096346202)) (node (node (lf 3288719399) (lf 126459138850916) (lf 3288719399) (lf 3288719399)) (node (lf 14967062734) (lf 107763280150566) (lf 14967062734) (lf 14967062734)) (lf 3457325) (lf 786460))) (node (node (node (lf 10000375941) (lf 7896026213243641315372) (lf 10000375941) (lf 10000375941)) (node (lf 125908377215173) (lf 16845586458) (lf 125908377215173) (lf 125908377215173)) (lf 7584194661) (lf 3441021)) (node (node (lf 14161207443) (lf 125356540198966) (lf 14161207443) (lf 14161207443)) (node (lf 14966972619) (lf 6272640657369000624136) (lf 14966972619) (lf 14966972619)) (lf 13651122103079349665842) (lf 963880280480464968)) (node (node (lf 1368103) (lf 954873078608461896) (lf 1368103) (lf 1368103)) (node (lf 66526426882121) (lf 130851816718356) (lf 66526426882121) (lf 66526426882121)) (lf 2105585) (lf 1080990363466727526)) (node (node (lf 62125695688745) (lf 8412697198885266473044) (lf 62125695688745) (lf 62125695688745)) (node (lf 15369789603) (lf 111062083518506) (lf 15369789603) (lf 15369789603)) (lf 3162439) (lf 1026938369496236060))) (node (node (node (lf 9740061023700435124228) (lf 8412616112101741101100) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 44535120453701) (lf 138000118366250) (lf 44535120453701) (lf 44535120453701)) (lf 61030076833839) (lf 125351036682251)) (node (node (lf 10256777031044682629126) (lf 1035927976699232310) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 131955422773448) (lf 12751798280) (lf 131955422773448) (lf 131955422773448)) (lf 991351) (lf 15435874315)) (node (node (lf 26940786663433) (lf 1035937872303882312) (lf 26940786663433) (lf 26940786663433)) (node (lf 12765570287955625001034) (lf 118757322850326) (lf 12765570287955625001034) (lf 12765570287955625001034)) (lf 3326217) (lf 954857684640038940)) (node (node (lf 12282388627) (lf 1026938369496318038) (lf 12282388627) (lf 12282388627)) (node (lf 15906676933) (lf 1556550) (lf 15906676933) (lf 15906676933)) (lf 3490133) (lf 11543085096))) (node (node (node (lf 9887580933094851559428) (lf 8486457131592242069548) (lf 9887580933094851559428) (lf 9887580933094851559428)) (node (lf 128107132035209) (lf 2056262) (lf 128107132035209) (lf 128107132035209)) (lf 1076488969238724782) (lf 128652189450280)) (node (node (lf 118757323341960) (lf 963886874261880890) (lf 118757323341960) (lf 118757323341960)) (node (lf 1744981) (lf 972852292208869384) (lf 1744981) (lf 1744981)) (lf 1117028512710705334) (lf 1035944471588290644)) (node (node (lf 1053937981793255562) (lf 131955623329876) (lf 1053937981793255562) (lf 1053937981793255562)) (node (lf 6241869909) (lf 111061009776666) (lf 6241869909) (lf 6241869909)) (lf 3326231) (lf 117653516009500)) (node (node (lf 1414163272303001642) (lf 1035953265466703968) (lf 1414163272303001642) (lf 1414163272303001642)) (node (lf 1108016365720846502) (lf 14496235590) (lf 1108016365720846502) (lf 1108016365720846502)) (lf 3539301) (lf 109957605818408))))) (node (node (node (node (node (lf 548869) (lf 786472) (lf 548869) (lf 548869)) (node (lf 4094124077) (lf 1080990361923141728) (lf 4094124077) (lf 4094124077)) (node (lf 132506789404873) (lf 118760812511306) (lf 132506789404873) (lf 132506789404873)) (lf 3359083)) (node (node (lf 253969) (lf 8412679162496524402732) (lf 253969) (lf 253969)) (node (lf 1044953874296242312) (lf 2056424) (lf 1044953874296242312) (lf 1044953874296242312)) (lf 1657386792662171696) (lf 11543863340)) (node (node (lf 85232590831888008332066826) (lf 1117009263874179130) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 121510599237829) (lf 1044953869933281288) (lf 121510599237829) (lf 121510599237829)) (lf 206716307144792) (lf 981902375571374166)) (node (node (lf 11068532859376786292748) (lf 126458199326806) (lf 11068532859376786292748) (lf 11068532859376786292748)) (node (lf 14832853205) (lf 6494019617145101828134) (lf 14832853205) (lf 14832853205)) (lf 3227943) (lf 136347495383068))) (node (node (node (lf 7158066364012550996100) (lf 125351037239336) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 14161633475) (lf 16845471756) (lf 14161633475) (lf 14161633475)) (node (lf 13355938164155175485482) (lf 7969930296323065118788) (lf 13355938164155175485482) (lf 13355938164155175485482)) (lf 3408249)) (node (node (lf 5436219409) (lf 981884780365168694) (lf 5436219409) (lf 5436219409)) (node (lf 6376005711) (lf 1130525566220091472) (lf 6376005711) (lf 6376005711)) (lf 9445818464107210014896) (lf 1116992772475125814)) (node (node (lf 11476983971) (lf 1080992560946430010) (lf 11476983971) (lf 11476983971)) (node (lf 999917878962176150) (lf 82473304375316) (lf 999917878962176150) (lf 999917878962176150)) (lf 2056429) (lf 125353654517856)) (node (node (lf 11879702699) (lf 131956831289446) (lf 11879702699) (lf 11879702699)) (node (lf 1585320401457348696) (lf 122056931524646) (lf 1585320401457348696) (lf 1585320401457348696)) (lf 3359031) (lf 16643981340))) (node (node (node (lf 1613957) (lf 954857684640153644) (lf 1613957) (lf 1613957)) (node (lf 1026930679425286276) (lf 1130500274633703462) (lf 1026930679425286276) (lf 1026930679425286276)) (lf 15906726061) (lf 3383707)) (node (node (lf 46731190509587) (lf 8412670160794827784246) (lf 46731190509587) (lf 46731190509587)) (node (lf 62128917192783) (lf 7453232278088559411208) (lf 62128917192783) (lf 62128917192783)) (lf 2056419) (lf 1035937874518523976)) (node (node (lf 88859811084653856798556166) (lf 8043744296414825070664) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 14564384981) (lf 7969930269934786052116) (lf 14564384981) (lf 14564384981)) (lf 3260675) (lf 3892641820)) (node (node (lf 11216124826914795094032) (lf 8486529211176512684116) (lf 11216124826914795094032) (lf 11216124826914795094032)) (node (lf 15772442787) (lf 12752126000) (lf 15772442787) (lf 15772442787)) (lf 3342663) (lf 1053962166686400540))) (node (node (node (lf 109960357789828) (lf 119858310889516) (lf 109960357789828) (lf 109960357789828)) (node (lf 48933166964745) (lf 1130534359763107882) (lf 48933166964745) (lf 48933166964745)) (lf 132507192090831) (lf 3892641803)) (node (node (lf 118209782145171) (lf 1053952271081603130) (lf 118209782145171) (lf 118209782145171)) (node (lf 6107619411) (lf 118756383326216) (lf 6107619411) (lf 6107619411)) (lf 974935) (lf 16107044875)) (node (node (lf 58827831877675) (lf 9150611991234194735176) (lf 58827831877675) (lf 58827831877675)) (node (lf 121510733439179) (lf 8191291199919214952470) (lf 121510733439179) (lf 121510733439179)) (lf 3211535) (lf 1053936877918584860)) (node (node (lf 1396180759362289702) (lf 8855464093750886432854) (lf 1396180759362289702) (lf 1396180759362289702)) (node (lf 13208400242012121219142) (lf 1900734) (lf 13208400242012121219142) (lf 13208400242012121219142)) (lf 3440987) (lf 900819985864507432)))) (node (node (node (node (lf 1106053) (lf 16643981352) (lf 1106053) (lf 1106053)) (node (lf 12819284142) (lf 9150666049822886068324) (lf 12819284142) (lf 12819284142)) (node (lf 136904835899593) (lf 122059750096976) (lf 136904835899593) (lf 136904835899593)) (lf 3285391)) (node (node (lf 81605370723245044590002182) (lf 9150548925446248644652) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 12175328513094792527882) (lf 16845881414) (lf 12175328513094792527882) (lf 12175328513094792527882)) (lf 132507192074417) (lf 1080958477897957420)) (node (node (lf 15944730714125) (lf 1117010363385823290) (lf 15944730714125) (lf 15944730714125)) (node (lf 990910679573217428) (lf 84671790792716) (lf 990910679573217428) (lf 990910679573217428)) (lf 140754200477928) (lf 1026938369496236043)) (node (node (lf 11611234445) (lf 131956025983066) (lf 11611234445) (lf 11611234445)) (node (lf 6510338139) (lf 96768163708966) (lf 6510338139) (lf 6510338139)) (lf 3457321) (lf 109957605818396))) (node (node (node (lf 4630585349) (lf 136347495694376) (lf 4630585349) (lf 4630585349)) (node (lf 55531042021443) (lf 16845553686) (lf 55531042021443) (lf 55531042021443)) (node (lf 9224444023324234301610) (lf 127557308121158) (lf 9224444023324234301610) (lf 9224444023324234301610)) (lf 3506553)) (node (node (lf 1812127763) (lf 7896107283534492270646) (lf 1812127763) (lf 1812127763)) (node (lf 7449731147) (lf 7231790284410349322248) (lf 7449731147) (lf 7449731147)) (lf 9445818463007429755056) (lf 117656804573242)) (node (node (lf 15235113123) (lf 119860189937736) (lf 15235113123) (lf 15235113123)) (node (lf 1108007568553951382) (lf 96766955749396) (lf 1108007568553951382) (lf 1108007568553951382)) (lf 140754267504860) (lf 136348502524000)) (node (node (lf 11745452199) (lf 136355548954736) (lf 11745452199) (lf 11745452199)) (node (lf 6913040483) (lf 972881984257458214) (lf 6913040483) (lf 6913040483)) (lf 3359035) (lf 1026937269984591900))) (node (node (node (lf 319495) (lf 1053936877918699564) (lf 319495) (lf 319495)) (node (lf 56630687899719) (lf 137999849930790) (lf 56630687899719) (lf 56630687899719)) (lf 1957999) (lf 109960223064075)) (node (node (lf 1220755) (lf 963870382258569270) (lf 1220755) (lf 1220755)) (node (lf 12396716465226540187664) (lf 8781397851398063046664) (lf 12396716465226540187664) (lf 12396716465226540187664)) (lf 1859763) (lf 14228217940)) (node (node (lf 127005875298467) (lf 8634040106774604464200) (lf 127005875298467) (lf 127005875298467)) (node (lf 136903762026697) (lf 91269531746326) (lf 136903762026697) (lf 136903762026697)) (lf 3514795) (lf 119852807553052)) (node (node (lf 16174686381) (lf 8855473099850629562452) (lf 16174686381) (lf 16174686381)) (node (lf 1603345245797105732) (lf 114361021104176) (lf 1603345245797105732) (lf 1603345245797105732)) (lf 3178833) (lf 128649974775836))) (node (node (node (lf 352267) (lf 128654404042796) (lf 352267) (lf 352267)) (node (lf 48933703852041) (lf 1130511270421233712) (lf 48933703852041) (lf 48933703852041)) (lf 131407411994831) (lf 117656804573224)) (node (node (lf 14563860629) (lf 14630469690) (lf 14563860629) (lf 14563860629)) (node (lf 14295916691) (lf 882780298453483528) (lf 14295916691) (lf 14295916691)) (lf 7986667575) (lf 16644137080)) (node (node (lf 90068884532267569981440010) (lf 9150639012831959007304) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 9224371956933029675210) (lf 7231871359099246788634) (lf 9224371956933029675210) (lf 9224371956933029675210)) (lf 3178773) (lf 900819985864507420)) (node (node (lf 105015642742935) (lf 9150666042126304673878) (lf 105015642742935) (lf 105015642742935)) (node (lf 135805726957799) (lf 114362363281476) (lf 135805726957799) (lf 135805726957799)) (lf 3490145) (lf 119852807700520)))) (node (node (node (node (lf 1335431) (lf 1053958868151468072) (lf 1335431) (lf 1335431)) (node (lf 17181425840) (lf 16845438984) (lf 17181425840) (lf 17181425840)) (node (lf 1117020816129425608) (lf 15571026008) (lf 1117020816129425608) (lf 1117020816129425608)) (lf 3441009)) (node (node (lf 1695879) (lf 1080958476085887020) (lf 1695879) (lf 1695879)) (node (lf 981897982089117834) (lf 138003609010270) (lf 981897982089117834) (lf 981897982089117834)) (lf 132507057856721) (lf 954863185621057590)) (node (node (lf 6375596059) (lf 1053962166686400570) (lf 6375596059) (lf 6375596059)) (node (lf 52232775721031) (lf 96766418878476) (lf 52232775721031) (lf 52232775721031)) (lf 2056427) (lf 1080981567373705302)) (node (node (lf 1062946280693907596) (lf 15704342624) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 122610245099727) (lf 8191147093527231856678) (lf 122610245099727) (lf 122610245099727)) (lf 3244331) (lf 14227767324))) (node (node (node (lf 9463472261) (lf 7379517379178834346028) (lf 9463472261) (lf 9463472261)) (node (lf 117111478853827) (lf 1130525562327777302) (lf 117111478853827) (lf 117111478853827)) (node (lf 7584194667) (lf 1044953874765119568) (lf 7584194667) (lf 7584194667)) (lf 3375485)) (node (node (lf 14161191059) (lf 8855337975369133785142) (lf 14161191059) (lf 14161191059)) (node (lf 14027448523) (lf 675614715594063880) (lf 14027448523) (lf 14027448523)) (lf 811091) (lf 13422911560)) (node (node (lf 1876141) (lf 131954818023496) (lf 1876141) (lf 1876141)) (node (lf 66526426882133) (lf 111060607123476) (lf 66526426882133) (lf 66526426882133)) (lf 25636487262) (lf 1053967664244621323)) (node (node (lf 16040452263) (lf 8634040113371674230868) (lf 16040452263) (lf 16040452263)) (node (lf 15504023779) (lf 96768432144426) (lf 15504023779) (lf 15504023779)) (lf 3547567) (lf 1117009263874179100))) (node (node (node (lf 1368199) (lf 7822320301741961707564) (lf 1368199) (lf 1368199)) (node (lf 98531217821735768226848774) (lf 1130500274902138922) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (lf 7584211023) (lf 1138716)) (node (node (lf 1745045) (lf 9150548930943806783542) (lf 1745045) (lf 1745045)) (node (lf 14027440328) (lf 7231916385199915925512) (lf 14027440328) (lf 14027440328)) (lf 958565) (lf 1106016)) (node (node (lf 1035927981061849222) (lf 8412697192288196706376) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 1117012018962530504) (lf 12751912982) (lf 1117012018962530504) (lf 1117012018962530504)) (lf 3227913) (lf 136347495235612)) (node (node (lf 1466531) (lf 8412697199984778100822) (lf 1466531) (lf 1466531)) (node (lf 130307766132933) (lf 130853695766576) (lf 130307766132933) (lf 130307766132933)) (lf 3391829) (lf 1080989262411497500))) (node (node (node (lf 1400971) (lf 8043735273822407524396) (lf 1400971) (lf 1400971)) (node (lf 128107668906181) (lf 1130525564072607792) (lf 128107668906181) (lf 128107668906181)) (lf 8855513644349823500462) (lf 125351036780555)) (node (node (lf 1220745) (lf 15704342586) (lf 1220745) (lf 1220745)) (node (lf 14698569923) (lf 1044942874816839688) (lf 14698569923) (lf 14698569923)) (lf 16577781975) (lf 116557293027412)) (node (node (lf 8633859947400709554314) (lf 125358553464916) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 9224371956382669815962) (lf 1044928582373425178) (lf 9224371956382669815962) (lf 9224371956382669815962)) (lf 3211543) (lf 109955995090972)) (node (node (lf 1107986125593821334) (lf 8634112174264247173210) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 1071984270166999206) (lf 130855037943876) (lf 1071984270166999206) (lf 1071984270166999206)) (lf 3424613) (lf 13422362664)))) (node (node (node (node (lf 1597579) (lf 1053959967663112232) (lf 1597579) (lf 1597579)) (node (lf 5033746499) (lf 1130522262853320712) (lf 5033746499) (lf 5033746499)) (node (lf 61030211084331) (lf 15973810286) (lf 61030211084331) (lf 61030211084331)) (lf 3391859)) (node (node (lf 3288473613) (lf 9150638997438796218412) (lf 3288473613) (lf 3288473613)) (node (lf 8634058124478159274122) (lf 138002668585030) (lf 8634058124478159274122) (lf 8634058124478159274122)) (lf 141303419314353) (lf 1035927979182309430)) (node (node (lf 1368227) (lf 1053967664244621370) (lf 1368227) (lf 1368227)) (node (lf 103367511432038939215151174) (lf 114358605185036) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (lf 892989) (lf 1026940568519524363)) (node (node (lf 7449485359) (lf 128658162139236) (lf 7449485359) (lf 7449485359)) (node (lf 14967029966) (lf 11140644902) (lf 14967029966) (lf 14967029966)) (lf 3522861) (lf 15301640220))) (node (node (node (lf 1155205) (lf 8633895976193365557292) (lf 1155205) (lf 1155205)) (node (lf 117111478853765) (lf 137999044624410) (lf 117111478853765) (lf 117111478853765)) (lf 7584194605) (lf 3473789)) (node (node (lf 12013756563) (lf 126456051843126) (lf 12013756563) (lf 12013756563)) (node (lf 16040714443) (lf 6494001586253917896712) (lf 16040714443) (lf 16040714443)) (lf 2056439) (lf 963880280748900424)) (node (node (lf 30239321546787) (lf 8412670170690432434248) (lf 30239321546787) (lf 30239321546787)) (node (lf 53332287332425) (lf 882786895523250196) (lf 53332287332425) (lf 53332287332425)) (lf 3162371) (lf 1080990363735162982)) (node (node (lf 62125695672361) (lf 1026937269984690260) (lf 62125695672361) (lf 62125695672361)) (node (lf 15772475619) (lf 114360618450986) (lf 15772475619) (lf 15772475619)) (lf 3211591) (lf 1080981565829988380))) (node (node (node (lf 9740205138888510980100) (lf 8633977040986658373676) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 48933166964805) (lf 1130514568553513002) (lf 48933166964805) (lf 48933166964805)) (lf 7449927759) (lf 125353654517788)) (node (node (lf 10256777044238822162438) (lf 1116992771199860790) (lf 10256777044238822162438) (lf 10256777044238822162438)) (node (lf 16107839688) (lf 107761266884616) (lf 16107839688) (lf 16107839688)) (lf 8121147495) (lf 15704342535)) (node (node (lf 162730942472230) (lf 1053952271081799752) (lf 162730942472230) (lf 162730942472230)) (node (lf 12765570287955625000986) (lf 122055857782806) (lf 12765570287955625000986) (lf 12765570287955625000986)) (lf 3195149) (lf 981879282806915100)) (node (node (lf 1466517) (lf 1053959967663194198) (lf 1466517) (lf 1466517)) (node (lf 1062977070778040516) (lf 13557547082) (lf 1062977070778040516) (lf 1062977070778040516)) (lf 3359063) (lf 954857684640038952))) (node (node (node (lf 9887652990688889487364) (lf 8634031084182186917932) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 128107668906121) (lf 16845979722) (lf 128107668906121) (lf 128107668906121)) (lf 1974385) (lf 131950724382760)) (node (node (lf 1269787) (lf 116554675683386) (lf 1269787) (lf 1269787)) (node (lf 48933972254741) (lf 127552476200968) (lf 48933972254741) (lf 48933972254741)) (lf 2039929) (lf 1053958870366240852)) (node (node (lf 1417261) (lf 136353669906516) (lf 1417261) (lf 1417261)) (node (lf 6241869853) (lf 114359544709146) (lf 6241869853) (lf 6241869853)) (lf 3162395) (lf 119852807700508)) (node (node (lf 1414163272303001626) (lf 1053967664244621408) (lf 1414163272303001626) (lf 1414163272303001626)) (node (lf 132506789404901) (lf 14898937926) (lf 132506789404901) (lf 132506789404901)) (lf 3359079) (lf 1053952271081603112))))))
set_option maxRecDepth 524288 in
private def p19130 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x28a418e85c51a4e276268cca97152628a41ad8d188adb15b40474d2788422a42692ca5b03462a6a691c31d1465348621082909a3f155c2e84aa599c62a721d0c04b07412a8618e8ce48a97152c55082ab154934766808a5a9a3715940474d198b8a2a4268bcd0f14b5345654d81a5149534361f28d0c997732ec0a3461f8c76187c25e45a38aae168a689c315073534461f0847c9a1f066c5364d0d84c20952656c2b51959342e25081d09a13086c1528cc3801a023c66185429a0f145c52b8d0580ee331267fc12119fd171e2da85c69a0701cc28b818d02f1340603b8cc899ff145c03b818b02f533f62ab856099f70dec173838d06bd318602b8c6099f333bc0af858f0c5933be26a8cee9993145c67c45b18c7616c20c8c073032233222a4c5490ba533e609381af02f933de0d4815299eb140c679c5230c4e18ec31c458f8c36163a678c32f01e60c9224ac49508f1153e2a785dc98c306a46304c87990e0e9a677c4dd0a0531e632485e58c761792314c62b0c51178606281e08baf17842f8864c8b2718ec2eb41c18b2631e40e04ced89ce0e4429a4ceb83a607fa674c51703720aec246847899a7191c3228ca28ae315c431a8554999f066c0ce8a448b5b01345318a5d0b5a04646694c7d8a2e11d423e847f05421a322a2c1b9033a013c28b8ccf054211f423c83e108fe31f45134541809e067c04785690a8a161c2b285410b42289c22a81c699cf04741f2814a9437286c65b45578c46155a66fc04f02ba337a672c04d011e287407045af8c8e16ba671c5190a2e338603c829a99bf00b402e4cdd899612fc0fb820e99b729441f28a9c8abf18d42af4cb39966070a62bc4bd0a46315c30e4cd98aca164c047810502dd335e668853499ab13546518cd18a46315c3224ccd988e17ca65fc3cd097a32fc2f94cc9807e02022c2c5850c6a165250dca1b0b0d28660278a268b8b0adc50c454b855e0acc54e4549811e152c2b642a98b0616242a085490aa617141544c6d8a8a28562b4808e9423335c0cf851919b228ec52e8a61142a0acc24189f9124a04141d0c08f0aca15a42a085450aa61704154ccdb00c1095e037819f0a32145c12b82a9090628444fc892502ce070c2d085410aca160c0478a27020a28e212bc51914a62a7c51382b30b1215242e2825504ae087c18a8aa3057a0e82513c11d028d286603985190a2e0a6a0e2ca19199232f40e28a588b5b02a405785ad147507165358a8b143233240da820f03c607bc0e28a26945f00e4636468d99be023a0e2ca2f00ae28f408a80af009a027c0c181a300de1a3404d82a103891a3628b80790d1a108453f4a3d821628f2631c6230af128762bc8a1b8c4615a250cc1b500e6334402b8a8b041e026c0f181ef021633540bf8cd919ba28f4535819f05423334517804d015e286405181c5811e29f42b285690a8215142d08579038a0384241831d15020ae45414a19809a0a8428c8517099212fc50c8a15143a0adc15c8c6314360cbc5108421063a276250ec19f19ae2874047848319bf15ac0e285a58a92169266eca2f022a28f251bc115022e28da66dc00704a93366036806f1475335e05380a31439335626581e1195f01cc65745758c6615d2658c05d011e32c42a94cd3863a0382668c517024e05f2667c19d009e32d206dc11501b533362658c7b81ee07820a2c1c118f60512665c6330b0533262938517032e331e03b81b1198b04840be45bd8c6616f2661c6350acd042e28c8075021532ae26584bf00aa015c0fb8caa998318d42b84cbf8c8e187265ec51718fd182631d86089977162404785490ad532e62b085450ae6032265bc11d028932d60e08cb3811e1684658c6330ac932be01e8080995b0ac45504cab812a083a654c057036a318608f81528c33015c0da811f02a915362a68618989313742998c491879312e01d8c608b5b1464086c0750219154626e8c4a825715442d64129825204ac269454f8a9e18ba653c0e503ed329626f8c3c9947137429a431f89d6093c18f4ca183aa078264fc4f50a21327627a8c8e993703941954c9998e6009a64bc3a709b20b8c2f685d90605325627485348b4f191c2d34c9381ae0782648c4f3069a323e29d85108c43188425e45d98c561762646c0430275178e32385e28bbf175432385de839b073404d4c8b836205d2644c3a5190f18a431585ec990b0f7c296830c990713a40f34c8189b20cd4171830098ff01dc09081b102ed31f60e18c7b8b0631e631985a08007098c57f4001800e000c00082a504c60c6412980dd0c1f170c2bdc60f0af531de26b83d118eb148c2fb862b0c7931ce091812509a531c6160809a86531304266832898df14ec28a451389e2144a631c35918be318a636c05304fa019a635c41b082a13c4288852509a531a6029806698cf014c13c806698cb033c0988026865b06b423d4327865a130c1934c6394360d6c5104c5d80f2088462e4c6180a609d40334c5f85720e7262ec2b7052d316e17982f518b304e4099802698af191c31b4c55824e05d2629c4d50a060f34628c6270beb18ec2fa4c4f86f60d7a626c4d509ba0ff42278c4b8a0614cc624c625188f191c3224c45988a270c19b89e0988b0cec1a089b88a0b1354271850498870bb417780269883049c0d7815a987f0b9c1ae4c3d89aa140261dc2c91335) (ReplayFast.packedGroup 6 0x5e61328a4d00da012c04785690c4617042bc8a2302de2a0c1488d2282df29dc18e8a2c8117298c52f8a2b043e16b418e857d0b8e094a002c265058a293408280ff0a32131c25f85250a4e145c04584ab07fa001408b8a8b00b2120c5238a7714de0f9415e89f7084205ba02cc5190a2e27ec22d89f8800b29340458179013201b4025808f00b215a43118587000a083c54581e319ce2922002ca4d011605e41328a6d149601b40ae800507ca2a2a0bcca111515016652685170132024c07f82c504ca022c02c817d004a05e452782c282f3146428b829c80b312fc26383fd0a4a149c255805914cd022e04c8265149a012c28b82c11222022c08b892914aa29dc107815d03c605e41548a6282f30264049851702fa05e408d817f028924461608099149a01b40258a9f041e078c4888a5514ee05740ce808f14362942488ca4d148a05944888ccf0342291a488ca4501320afc5268a6b14fe0a46036804b011e15a431185c10ace18d42e58265020a087c636829104a60f8418a8c7d02ce2442522c09901260994526806d0a2e33145224a518a2e02640498265148a05e40bf82bf0096023c2b486230b8229bc63e8cb507c205746368a5094df02646834a458096145c52b8a45033a0574047800514de159254fc0990126145c54f8cc514b52a7e15f809904ca2934036804b0a2e343c0478565123e18cc1f085cf08ea11fc1674a8d85420a941518aa494bb0aec54f4a5985820aec5534a4d842229ea519c21f1a41288e129800b043e03845194a1d93e60e444ec49118a3224441c889089253045c54b491f8ad2188c2e08c6d1521191626a8550892b145c0d684948a971464150851719c2152a1d0c6350b95018603b81a701350016025808f0aca18cc2a98061000a32ea0a3ca290742296a003c04b000d04160a38105014602941f182111545165628c8c5e8a03023c50e80dc800f017c003825287c7146462f8a9284af07bc1074105820a095c0a342d38b9e0b3212bc519073905b6655809a820b29f40a382b91502051c1608a8b057a0ae4150806d00961494293851704ca288c0d1816d095629640e28a9114da10842418927020a29320b7c04b14e6294466d815d04ad05b60a382bd14fe297452c814705822a2c51181a304ca0ae41508099012e0e2c036804b0a4a149c28b821f0842239c0b6892307c6115449384a5081a104448f81551252135c08d8ca302de336432285970c66191c31185cf0c4a170416985010676094a0b6c51704ca239c26384bf07c20fcc63684070b7e074431a817f0b2a05b252ec147057a34d4150806d028e0b045458a230346012c082808f0ad2188c2e082650a32087c52e4a59828e288c15e8a5914fe051c16084bf098e0ff45458517084234344914a59828e0b045458a2303460af4150809900da012c082808f0ad2188c2e08587149204741f28c6d0296350c5484a23828e0b045118a591a02071452d4a59828e0b0415c85250a4e288c2558265151603fc26384bf07fa293c02c4a11833e069452340598096016452b8a4502ba0f945084a239446340452c4a23828e0b0454584c7097e0ff4511851711ee116c47a4a23828e0a840368103195a2a3451183a114b1288e67f8a22995b051c15e8cff14bd2a36015821f00fa158431185c115192a8e28c8c5f14e92a760db847908fa0fc42574a9b8c9214c2546c04b0a32099452ecd1304a5293e28c8d3301320e722a0c541153a29741518d27153d150615582a514be349c55143a1834e340a0a3c14715050a7e28b8cc6828f2a6c0a3829f013a029469b8d18853f0e8454d8d2d028e2a2c0d18079195a045c036804b0a32145c04785690c46170414f81c5151e34fc14d8a92853f2a6c656806d022e0e8469681471516068c025808f0ad2188c2e081a91a5e351454041479a5a293c0a380a3013a029468c81ab1a75051e54d8d2d0742293c54580790a32145c04c829f044208640cc8cad022e01b4025808f0ad2188c2e08a8d035615040a38d0d87ca2922546ca9b1516012c5478a4b1a1a2a32527cd2d1a82028c04e80a51a32084469d429b856e0a6a2a0ca8b149e15045384d41953632b4036811707422a2c0d1804b011e15a431185870b8234b46978d411a8b34fc53e4d419a822a7a6a1c1e3041d34be03c85190a2e34ba6a0c1a30096294c549811d07ca083c0f1814a9a5f0adc697829e9a7f012c13280790a32145c1ca825304320a721d0ca9b0742340452d8d37842207121d0ca9b151634b403c8cad022e01b428c851714b234dc04c81990362069c14f8a8f149629b411083e5014605741d08a8c9a6f296469685190a2e01e469b4d3d879204ea69dca250b8a29d269cc02b00fd34de0be8025053934d61088a908a8305742a04d318aae165a671c2bf19c531b6151804b043e099412a42a9996e160c1548a6f8c660f842d08d3108e9293604785650c6634d20a3c04b056231b40a34a25814602745124147809617042c3825504c22934537811d02ba051a69ac5cf059d0e8613083a09a67145c6824a9b95362a0a698c47f038d34be00c809a9537146428b8a9b1a5b0d6c53f4d2b99c22a42694c0770a2e06cc0be80250a320afc14f4d278576131c25f851700ee33240d9847908fa12341fc4a9b80f20afc14d4a31899212fc19785190a2e2a5c5188a9b1526)) (q (ReplayFast.packedGroup 6 0x16ec58e8183023a01bc0e045bb8b7603dc57145c1887a15022ddcae30b7602060bf8037010116ee5d0811d033605ac2cb8c63166e02b40788b5901f6045406e8c070b730c645fc45b787b609222b7c56f0191089665c807a844705ac698805c83f3089411184d283e307c426281f88383066c0e045b581a6319202dc05300b516ce0358d38800709bc001405d8096017202fc04b00bd0f3e26b83ce80ff01ac03f416b80de05aa083c06d020d0956028825480f701ac03d428f80e20a3a129c05104a5096602882588293013c0a4414b809e052a070c04d01c1037602680dc81bf013406f428d80e20a3203ec06b00f90c1626c830486071364181450389aa140a283c4d50a0d0c0626c830087a3135c1e843cb89ae0f2a1e6c4d7079916b631586208b5718ac30045a18c5616aa2cfc62b0bed150631d85408b3718ec2cd45818c7616022b9c6230ae516763198d1a886318cc21845958c6618322c8c6330b9116262db85b28b0f16dc2cf45838b6e16422bfc5f10bdd15e62f885dc8ad7186c30145698c3617e224ac6470929159e32386068acb191c2ff45518b6a18422a5c5b50ba5151e2da85ba886718d421945458c6a16e2291c6430a45150e32085228a8318e4291453f8c6e148a293c63f0a4512f631e8522892b187425e400d8a8e0032219c543001910c629f800c81b7013406d442f80ae33da216c077191510ae0238c66852f01e414b415380ae054a14cc07905310a7603c829c87c7145c216415b80ae056a0abc05702ad055602b815482b3015c0ac417d80ee05f20bac07702e905de03b817686ef01dc62a417b80ee05ea1b8c51906e10dd628b843086e714641b9436f8a320dd2161c51906dd03a602a80e8810301cc040408580e60212156c517085d0aa628b8432853f145c215410980ea042214dc51906ed0a4602b8c40800b00145104257800a287a0e0c1c102d505e61e2802682df186c2ce416d8146337a0b4c3db048d051e1ce839f05e20dd20a2c52b042d04165e6815d15c5023e319857e8117001450b408380e6020a033c11f0275018e029803900cd016e2038066800b001451e40598b7a154a002c105000a028c052805900b6289453a80730116018c538408b83720aec0b6405b8422016600280a314da022c0828005014a016454985190a2e023c0d48d2f15162a44210882500da041400280890116016454580a5011e06a4547809d152634bc5488a330b9a188c2e083e31462087c54b804b00b6094c07983171529023e0458105000a02740528059152628a454585c5152210845258a8b0a32131c25f851707fa2a3c1f289f6811700140518a6d000a02740a34059800a028c02c82bb092a29b202cc005014a2a4a002c16f02f20a44526800500b205e4047851705420234082806d0a3229d40458a5302ba15143f781671049023e0478169028a338c52f82ad0b2a298a0bcca8f00b20a8428c8517055634aa0b7c54b00b105a66948540811f295c0d98d3280b32934082816902de023c54581c500b2146426384bf0a2e209422d83fd1045051653081b10289023e0b78169000a29340dc820f02f2066c0478257052333a4543425783c601b452981ef011628d452e8a59015e0454550408f82d205e40cd816f0372083c0f1800500da012c28b815d196e16242c185e90c6615ac2d0808f038e045c23f8a5908f105e60b781b902d200140a28ce9053e29920a2c20f03c6012c28b8a6100ee332465e817d14a605fc08d815d033a05120b7ca8f0522095c002817900da012c526816f1a02345c04785670c6a172c08285190a2e2a4c5458a33152201e414d42919a3a05ba12bc00502de145c0db8a93057611f41f88a9882df2a3c002817900da012c0b78d15011e15a4311858702d2095c5258a8b02ba0f945134257897e05bc26383fd1a2a00140bc8169020a01b402585190a2e292c52d8a8b02ba01dc1f289f71976046c229817b02fe32ca0b7c00502de05e61f1892882df05e40b78a4d1a1e05a4036804b011e292c2b486230b0e0aec025851702ba289c1f08473091a2a620bcc16f1a4e296a0b7c005152505a65268a6a80c707145238a790a32131c25f85270a2e0f941fe89f7122a018c0b2842102ce29cc44885c5032d018e52b81b11a0d0016546800480b30574524400594fa0b1452681050a32131c25f85250a4e145c03184ab000a071454583fd02f2016452383e508a627da002c0050a3205bc03182571a023494526816914d9095e1628a4d0a4a149c03184ab020a131c25f83fd151629b40bcc48300b1018e0028265058a293408285190a4a149c28b844f00c606e423c847d095e101c1ff840512ae256426b855080c72934162800501161464031816f873a24a2045c5250a4e145c54e406384ca2934036804b02de343c04785650c66154c0458a4b02ba018a0b7c08b02de0674525416f800a01b40258517011e296c69481b31a22247a045ca4d14d900161628a4d020a146429285270a2e0014680808b038a12ac536816f12522a2c52d82bd09062a4421089fa82df29340028d01011607145368d2502d30994036804b011e159431985cf1516120c167408b800a0264160808b1252095c51b408b857e0b040028d010132099452681050096146425f851709922a7c10781e303de0cbc0458179033605bc4ec81691211) (ReplayFast.packedGroup 6 0x1a745e18c0b0a06189c2fa86a108ee1cec2108c1e8d4301e403b85d3088e0dd439a83ad087a0f3234ec091003a054c1548a8f012601e403b8a6b0d4211dc2e98743087a1a72350c091003a054c53586a1183d1d0e350807900e601dc2e984470d3a065c0dd86a7890e294430bc59f0c2d1a8603c8077089e114450b86a08d03024400e81530e861a9c3408a6b82822ea250bc44705591ce609b86788e3b13c4384c53b0a1d1bfe29d83530a210aa615486ac8deb10845cc46db8126024403c8077098213c437f46d388060f7a2a1c38109b229aa154c2a90dde150c64886d286930d245084543862a024c04885430732083c5f28391072a1c72330c48d05b9150e03c80750cc6150c1b784d10d0e1b3c53f82070db20e0433045438db21a1c29d83150dea144419885428cc3136450b86608a8729fc10383790cc61b3c26c85430af21b6c51646f5812601e403a84c3073e0a6a36dc20706f2136453f85430afe2a42330c5e11459195e52283a68b13138419b863c85530aa436c45238af20c02194c4490a5d0aa632b86950e720e0c343820709aa1b6c22085230a82162431382a90a0a0cec37983290dea040c675432980f201d41788a7105350aa632886870e72198426a8383040e1b6c220853f188e148c2c481d309c607fc0818663055233b438442a98cc6024c03c8077068e0e741948533089e0aa237fc3750552110c23d466189aa0e0c10386db0882148c2c481d30dfe198c535866103fd29ae0e9812e8dff04bc37f46db89aa01e403b86db03a60e0c097473987061a1c10384d500f201dc1a08a9314d6138c61e86270c4a150462384350876110439c82ad152f113c2994a6b86820e0c26a8a6a95270d041c1820709aa2a4c535ca6b152b15043138506952701e403b85d3040e135428286270a8210ec3714a9180f201d406281e1074e13441c5829a94eb29d42914a8f80e601dc0e78a76951b14b40cb4a8b89c6140a536c4f706551a7e27184df0d3d0dce049807900ea29b41cf83729507135467a472187620f32330c7210cc129fe03c80770876110436d4a6385ca0c0a331c07900ea0e1c175836e8ca30244328820f003603a46488a630cc50fae1f584d294ef112c0cb45278a4e15a41e546518d5a036453b865114fb138c0e981e90256140a2fbc5f7055929e66688532825f081c0974a778122083c53146db8dc6174c36d472182061c82531c0eb00e601d4531463189c618c253ac58919d529ce203850b03260742318c1e9187a04ae095863094d701e403b843b088229ac3504a7187163352537c38f06bd29b603c807505e20dba2d9c02b00be33f42d94a6b8ba61a7237ac6f506821c722a7c54f060516b62d6864a94cf15342934823904612f2532c4d50c79298e5bd8b1b021e2cca530c1af024e055252fc5af023e10bc27c821103aa078407581f48b5f06a452e412f8876059c29f85af03f904b6096812f09a5297608f815494b702bc2804a59883a05da52bc4e50a6529565f8826b1819294e0d3818b024205d2528c43d1461293e6698624949b0ec46294a4b87a229266288502948f121c2a6862c8b3331e41af45518aa21662522c57f0a85088e01a8222947b01dc0d8809a8ae309b417f805f0ae2032a280c04d0a0128de1e08a3589f2134a321c6430a0917562908a2d07221754519cc470a6128c61d783cc945b0b8c1998302945717cc6238cec945311545d54a2787d215942f94a258a42176617185d88a37147c28d83af197d288e1d3864d8afe19322ecc33319da0c0c2ec864a9443114c299430d861a13341ef4a1f85d60c32126c4430a5d090e121801304991226293854d0911286e1108244942f15e42a14a1189e614424fdc38f06f60e9a4fcc38705d60c3a4fbc5930bea0f2c25b8300884b10dc21249d985d60c4a4acc40d07bd24a607284fb065d247e27d81f4922313ec07281f4884b114c212490987720a7a448c23d19090d861c783608c7718ec2f648238bb20c0a323c4dd187a190e3128c470a69190629e852e8c7f0ef41dd802685870bac161463d99e630f2305c6290c1518ee3148c3c8c73074c10246378362083a020c041010518d62af85be8c67029404e80a3163118ae1df829e8c4700bc130825500b2017a310c26104ce2f6230ec0b90211186e05f81088c2302cc084460d8276075c0f0407f814200cc03f45d3888a174a13fc03904fe31a20bcc3c702f1181e0fc82448a17085429744a3805609ac251449f893e142c20d4603821e01f2040c08104222f7a300c3b907bd17fe0d6848f03a100de01b80828947172402f42d989420b6224dc4a3093614ba01ec03d010517e60c98375099e07822fbc47b08f217c61df83748bdf086c12945e988ce026a040cbcd01022ef22eec1b918e1174e1dc83748b9b0efc1fc45cb88860dd2040c08116f90b3668f82cc8b9315542af807c8b8b00ac02e400d81ba15ec00645b9893a125c2974195832a14ba111c2ff019504160dc847a81032e84040811d009e066c0378105181603dc0788a2f08562cdc5ac8c0517da02b408a8bf9014e00d46844081838202040518ba1023a066c58e81830056088a0e0c03f010502060e080810b7116ee10d82548b73027c58e408183822b8c07b8081174204740cd816b0b2e318c04380f101f62cdc5ac8c07015a16e406e41c19742))) (q (q (ReplayFast.packedGroup 6 0xc2c5568b35164e2ca459d82dd09420d1c1e98b2e87af196c02983d706162ab459a8265167119be26884c5065d196e12d809705ae091a310c4e118790f4e18e815d0cdd091e12383d304ce099460643d397fa09bc5fd430984ce099461b4305949e33ba123c05315c22b9c1318ae482d30df45314005848e031c39787090c420cc40028729049e137c3858c3d0c4e164c0b4826106620d1c37b8305070a196a0b4c247018e1cbc00287290c420cc426f8c3d0c4a311c384805700a62b041f28530800b18841988709048e031c397816904b6015c00c800f0d4200141858357049213dc1e983fd089e3122002c24702d21c2431086a10ce6001412d809700a62b7c12e8ae505ba0ffc391823106121bda350c31f0ce7031c12d80970032003c132867313ee304418582dd06ae1a84124467384b619cc18585b68ce70984132825b012e19cc16e873c8ce7015c339873d173a128439546218d92188238bcc3d14661892310c709048e031c397825b012e015c02986f70686188456583d715ea09741188b01160e1c8c38b82dc87af096c1eb47178ab20ffc39c87288c43091c063872f0dee0d0c384825b0032003c122826104ca096c04b80571856309c5da82dd094229c431047098e12096c0298ae10e7e1c5a384c6c904b616dc60046c981ae05a21fdcc2f04de30ca0b4c25b0032003c1fd86c916861d0c0b48b448d93091c1fd8b4500a62ac402b8b2b04b6025c16e84a114e22cc21fdc25b012e296c13283fb14b6099412d87090d922d22538c15d0ce51b2612d826104ce09945a08b47012e1b242db4a5b80a62ab250dc3b108720f322dcc4cd09820caa184c3090b71091e50d872d00a6091c57243fb85ae2d2a1fbc3fb09820fda50dc24704b6025c50d82d71671286e07c824704b6025c50d82d71819286e123825b012e099c50bc2d717f527de5fa826118011cf65fd873584c22fba396c25b0e111cae0ae8bc88b6f006400785b68e2f1c245fd4247848e014c570873f0e27096c60087018032003c0b446a187fe13dc35046fd89ba14c2372c36d0739091e16482470dc91b261a3839e848f09940298aeb0a7a091a362c3470489091e12e826500a6091c56f46a3812e00643274669843e0a32329c11514b50f5e00c800f0489091e00c800f04b6091412d824704c600141eb86a3000a025c1ce85df870e14ba002c09700a614641ce800487af096c2ef82478032003c1eb82468c9f110c14c45df860e14ba27ac73f15c10c7e0298aea84a30e041d340c78e560d4c29d80c70a1e1cd460d422f88920f7a0a1c44107a1031e06380f90e55031e3958355018e1cac19886fd0032003c0a1874304921004205834d04a20b24117870084a31c2c394824f166908be396873d0e2e0e04171831f0bbe28b20a1c0c70e560cc436086b9069a0e0464b86bc818f1c4c016872b06aa1bf40528331009200640078a170286101420082490e7e193c36086b900be194c33486c90d8a0e042aa80c7087a0e9c27a85eb0d2227dc09f822f0865050e3958713005a285c02a834d06aa1bf4052804914362ffc5af82650156193c02f86bd0d8e154c1288431028613d43484a1b812e0e7a50bc72b069a025c02b839f174d1c4e395809700a60d3438947438e8609941358b3e8e87014c558825d155d1cfe132826b17d51cee1328b0a8d47014c582826518610c06171830089eb13d435146238436188a39cc05316120f9457e4715812e01541cf871507390ba6174832a8e6b025c279839e8e67151411a46fd8dfa1cae3958055064e015c60a8bff16be2e9c18c8c8f09e213d43888699028219ba395c09700aa0e7c1ce84f30e2b0bc41954713873e2ba2384c09705ad1bf61aa834d012e015c1cf8ba70dd21bf404b839f181e15645ff83e518391bf6374809706aa0d4c1a6839f012e00640078c0f05ba101420586c70dfa1ccc124823117e51ba638486d3898a03e40f046a380ae01540ea81f68d43015c330c3b707f1156604b8660800f15642e18265000d1a7e10d825f04a51a5611082968d0304a40a9467b822a02bc07044ad8342052a254c4a90a5212b233ac4fb09a519c611883cb87620f2a336c43d07020cfc11889f68bb30e042ec4665876e1b4a30bc3df008e286a2f8c4fb0649160e1bd838f06b9146e11c8241004d13b603c80770be10d2615480930122185c34085830cf613b41a486db041e11f422a8be889db10f439c43498c2e14ec28887090b06199433d84ed0d5a074c1548a8f0e7219ec1e484d7075e10541a4834f0ce219d4336838105c6146c62b45838b061a5234ecbf715da098460145838b06185c048809319221c4c107839f0e560e445f24583855204dc2c1460595822e741308b9e8b07050415486170b0618141548a8f0126024423b86170d0200740a9865109e6083c5d8850916a22ecc5d68baf08a20c6438a4605951e14ec384851106aa10522c1c14109da01e40398077088e0dd40cb82ad075a06ec22783e90c0a160c0af4681951e1ba233fc45b07d1185e1548a8f0c2e04dc209467d97122e842108baa8c2f024400e815305522a3c30b86a30cfe29ac39f461785522a3c03c807300ee1a0434e867d0ba6111c1ba8679032e0ab41d6843d0376113c2438617079919f633d8093012219f423b8451183d1a7634f82a9151e024c048807900ee) (ReplayFast.packedGroup 6 0x139c1ca82e70b3214c24d9c33b136518f626a863c97f313dc26986a187821a825fbcb4b004d175e012813a8643175c190472186760d0443a456f88721c82218c4310add2fd61798a36965f153c2834721987a31443904a578bea1c82211c3b1084519b63368a5696572cac5974acb89ae2b2a549ca9307a12fce0db868097db0bcc62c4bdf85820e624a4c43f08aa25225ecc40f17792f060df84868bc70bcc269435f8bc60d7a5dec35518dd25461c88a54869b14ec199833f069a25425dcc51b07bd2536272894c9537150454d4a6f857a0a624acc44912b1293658481b702a528d64bd843b10c927161db8a3493630b9453746f18de210dc21d8880929306fc5d74945837e061239ec4f7073a0b041fe433d867a1cf45268944867b0cf44a48bb8867b26c44e2833d1279252619b834312912ee64b1833513c525164dd833912892ed6229869c9177138c45d4bb38132074245dc37b117505de0d3817696bf088414c48a196be10ec21b88708acb159421d843711412ec64d6843b10e52ebe5238cee94270e4419d869c8a270d54289489f84520f7a2b2ca13087e227a1ebc3af14a217cc2b48c470aca18b452a83d7062e32925afcb5f13552eb61c187a296bf10fc4374b5987060dec3e34aa5871e2a925a8c99106f6266a5a5c4f90786134a5a4c395071e278a4eec39513b92d1e22483b707fe0f7a5a2c7a70706266a5a1c99307061e7a50cc44b143129266448506879710e452483ca8ce311042a0452385c608c433885230bf52d0615f84a4967f0e442984b3b875e137c62943e7876a116c1f34b3789f207da59ac4df0a052cc619b834113b92cae21c8b2a965f267c220886e965710ec4354b27963a1e5c1c18974963b0e041c2879c9633101c1fb4b0b856e0afc2554a03856e0a624f4ca03066627a2584c4f707e5195e1c88656960f0cdc3dd4b05866e277a565c3b108722ad663a83cc956313c41fe4aaf89ee0ff2553c1030f2118ee31d83a6954b0e444eb46cb800a1b2a31ec4e10c792a8e21e8a9495430bcc0134a9f81ca1c4a54ec4e90a652a6627b8324952715e42fd4a91845208841ef40498092192a538c2f5004d298e1a0834312bd296e1a0834312c1296615f847885f70b2417d4a578c2a121252ac4e508aa14c24b5c45308b625aa527c45308b6281a526c33b068a24ea522c2f509a5290e1c783049483311c64a4a3f94aa2b9a51dc43914990f9e12783e6884f0ed422d842684a30e441998ced0c9a094251cc231190128ce1fd896c945b114c6244a27867e0ccc4a74a19839e19ca305c3b10c15259e19f834112cd285e26e8a828c17137462944258c16109235cc0050d7127de19c89b6921309ec1fb4743824e06bc0be473d867e0d0419989528b5713940a085aa8e7310dc21c87d68e5b114c322463d867618f2321c4e90c850f5e27283d6800f029400345d589ce1752219c2c50865032e02780ca8ce310e4338472b814201f20d5c1ab01350d861bd836089470284251465b8546196a345c38114590d361a68a10897f01b40388a41147e01bc51d8d01147234a452184c7097e1a2a394c09500aa015c66e8a7a8e4711144844377835e0dda345c3e507fa1b72226c44d0d121114345444d889a111c39b4717823e054a389c34b064d1c2e2208a30835306a40ac4157823e055a384c4d103ed12b608e84ac8dcb0df437247019816307c2108bc28def1bdc380843d133d1c064d586f7886e10e44d046f190fe10fc4e846e5870a1e6a219c26508650fee22a845312d10c2627c83b707e5000e1848b0300062c1a184c30907f51b26090813a8d430f0c013469d89ba1c5a339c53d0955196e10e828c8b6f0af437244758a72143a239c473013211d22d5c4550a66192c2d085ab0b4b079c25c83e8893f0ebc5288455144d0c7e18f86f706761bc218fc341066e1c2a185c0dd0aee330406642fd887a121217dca4507550b661ac8398848f11941fb41c385f6134a041c055064e025c4fc839c809318a4677400580a6001412d872d15ca0c2c12e8adf0e020c7a002c30b04b6025c13281c3000a028c04e804901062c5a024c25b012e0b641858265000a02740418b1e800b0c2c132800500a6022c12d8057001e005c024872d048e1cf45d18c1102da2f3c2db83db060e04ec0c9849f0a5d0126185826504b6025c02481c385ae3042024c55503861cb4002830b04ca01545ad80ab04b6330400c8015001e091404182fd163e01240848b7e8b2b307460484211781156e02a80fc8ab3046418e80dc83870c2c1308057173a09945f7855b0b4a154c2ca8ccb04b6025c04a8053002e0b742ac847f09421a745e482b307ca067c0ae81c31432118c0bf8a5917710c2e12d809706161c4c39f8a168adb031407e454998ba27e41224083801e020a219cc2504d630ba185c05315c1032e037811d08650126018810f0195001604b825b0cb60b742a4830b000a015c02a80530092003c5708ac1156a2b7c1588aeb02320c7410d855909421a7456a83e504b2171c2b680831555196e2a4830b00a62b8456f825d15c915b6035819d013e15b22a4c0970a92096c16b45498cb609ac2a48bfa8cb715241858bea8a930994185825b012e0b5c39e42d18a920b421ebc45507cd0f4e22a8a568617096c00c800f048a0f5c029825b0cb6001404b805700aa)) (q (ReplayFast.packedGroup 6 0x21ec21e81af14be20ec2718a8b0c4e18b431285f50a9a311c11a8aaf075a0f3211ac44f090a0e8c29841af80fa215c201887b087a220c39084f707e20fb443d8d07107632a42718c6918a632dc1d8887e80fb096c19f83450672218c6488874806700cc11a81af00f92a5e1d684b3152e0f8a6a5c33b0c4132c613d82de849b14f4126448b8926122c297415987e20562429c20b0412214a044c5bf0aaa094c044805e95430adc14b4571815a15c20cec04b02ba067465840b7816e2a825fbc1d5146e2fda6a4c0b30219351e17c82f718b129ee6208a7b09a535161a5832a8d3b0ff4227869c925f24bc4c74d438042004409d4d4184122992126c517049912be29e844b039e12ba2f4c4690bd134fe25a8385104534ee179832a9a730f041f94d27808600e407e4a5f83aa303a0f9c1d5042e297c0f94d1180f20af404d4c698a52085a618cc3107c52bf60e7821684d72bd41358afc984f08f418884cd12b12c062278cde8ca7101c665460f840e23c223dc1b901350556239847b057e0dd2094c12902a916ee152825d0b75154624682bb0aa117be15e8d2686db0af41b682968ba30ac463440e181c2183c67445cf84ba17ba2a8c27b05b90a8e151821d051d118e0538652801317442e78c6300110fbe16084788347068c0b5855108c50fae1f783ea95eb2c0457a8265184d2c0612e8261160116ce04e85b287eb11941fa4af78016094a0d3c443034e11a4253494d89ce2532386c26504ba2bda37cc61704850d961b28d108b9701e403b85ca8de71bcc19b83410e191bce379833b0df11b66171833706051b5636c837b0da934de22384ec9a6b131426783f294ef01cc03b8a76959f2af42108ace9a670bc414d4d3188a62eba697c519122d2d6603b80790ba527ce5ac87cf06fe27ca696c20b07061502695c43d090d34a654782a89a4f0db41cc4d258b46071a06fc0ab01bd292e21e8a4a80b301646744527875e149a017c0a5005d338e21e8984863f0c7c38c4035806a338a691c4e9041229e2666ca21199a286a690c4471a3f0efc1f14ccf95220a620c2c2070309315e26983fd025206d40f681529733315c013412b89c62e640958cee973305046674ab780962ada0cdc1a30342066c5cc4ab7809a014455b4c9b89f6326a2efc5190bbd34761c786fc86430b8c2738ced07220ccc19041fd83a607f250fc3bf143d346e232862a96ef01bc0368b769a3306cc0be4d1789b20e142a045cd88f2173423d4d15837211e203dc02b00f5344e05780dc825b04b40ba4d11857a1a52687c35902193436096842c9a1313fc20d4255843e0aac12a48af8056017a2b1c4e309c222ba2a3c2b716bd06be2a38562824f049c0d781529a0f019c681c1d50086078266fc44519bd07ae026804f03d505660db81589a030a8c1674cff9882009c06781e0965f0b8c19b8b2e994b0754652891e8b5b035c1a88310845313341b8836f045229ba29ac5ad0a690fd61df83f488cf2c2c233829e99fb113c50c42f585ea0caa67dc1370e1d33de104854098fb011c63e4cc9866e33242834cf585621a7a679c077035e026a674c2ab043e094a2b8c02d0ae1339e109852e99c7086c12f82ff0469337e1dc83e28cdb0b2421e866c99bb0a2c14f46bd800a1af232ac3830ca9336e0818cfa99b30d444fc4c2984c230a2383c6d707220e3c3834cd587221af2669c23d12b133461c083410c751cbe1a8872e8a9f153c61e4ccf83a6079a665c44b0a7a073c2534cc98c4e164c18043d387a6331e32485f514a12ebe0df843f175d331626f85030c4a311c1e9472f847a17e2381c315063e1c0c199872e991304b40be449f89ca127a003c2a5000d287e2218c88884710e421145f9870e287a0c5c18b0bf100be135802f00bd194e0368652993300e464c467189ae19c2326c3a50c9a14d265fc1c9013532f62fa83d0997703a40ec81e094c7298c4a08345138132e61c78c94996f0f8c1bb83fc98af30dc62b40c3898613140614cb5877608ec1ef4cb389f60caa656c4cf098207d25a4c2b705ad27d627c83f888db1194236817c93b72d244ed89f499570bcc11545e389f6178a653c3db0455329608f8c0e946f075451b46c18d7200141a086c0830b059c0c24c9784760bb41894c8b887623da644c46507c5291627b8a44990b25fc1c0899a98fb01e463e4c8385720e7a33ac2f10ce9069e0d381ad07c5320630b87228e5700cc395417b824205ea63ec221004d1676227864480130374004859c98f302ac06e4c75836205f2633c227052d2fb66338c5717d931c65738bd102ba2e9248fc0e5181e247c636c1b502a931a618e865298ab0ee42248c550e45319e0ea867498cb0f943114c398ff217643fe4c3589f230dc269473b986a1cec61c4c5789f6291262ac37502420dd4234817498a3216c1a088569883075c0ec8026952b135454a4c3783b630da431c86311320cfc4414c3783ba009a619c2b905ad30c60db815493b70e444ed4c2b87220c125eacaeb17aa05745d44c2587160122607c4fb194d30264e189e1066a25822d0c5a10c9502d605a80b709a52ffe26e8bfe980f074c0a08c82941320bc0a08a08925f0b24497404980921bf2602c00f0032014c12582829547003c00c805304960a1a523c453148e141a29fc4d715450d7e1af853e97ff139c27488d68b33) (q (ReplayFast.packedGroup 6 0x14b402384cf0276106c356818b06ea18dc0a246ad8d5a2f9a386c3d118ee15a4104862d15161dba356c6a9042201040cb46a983622bba1e7c04702761f7c1e782d708db026410743cf80820f3a1e5cc9309a20f2c47884c50dfe23ec06b8313070e0de41888347066223b4477838d10ad10ce219870d15fd0f2e64984c50dfe0f2c47d43cf839e112c2578a19032e11b420b43cb81ae0d3c64984d1099613140ec86ad008e1aa411b88e111e2035c1a78ca11926134426584c503b21ab402388890d52088409b822d068a229427188f3187a189c2fa8a4b07960f3c47c88f7075e251c47a488981ae011c3568c93098a076426584d1069e27bc44486a9804e00143544889847623ca354c02711120154354835101f927be1a780471a791db6235847a8a1b20d4105876c847f08fc67f823713dd0d3e0eb8c92861b103c11e834f0a1a14a4295830c91231304261834f112122161a88c268e431c84442833710f1029e2108bcc813f027c58f80a7162d027e04f80a1179d27561ab89c3867a305a2c3c587030921de5068a5b1385187643b838f1261178e02d806286d70dac15e8c668ba301bc0368b78881301d41f68d4880b703dc02d439989f60cac2dc84c909a206da02dc05b13a909fe26b84d9139509e66218312836f178c5cc40bb80da174202dc039036e078426883f104fa02ec06c827904fe016c6508c61195229542d68b3317c62f6c57e8bdd06320bfc4dc41b7823e07840ea8153036e34d205dc11f0072014c1cc861d01da10240f080bb03aa054c3288cff036e28a407449d59942055a30ec39916ca32a40f68c7a83eb13e40ea81f48813055c0768ca087330e640ab8ca1023e0e6463680ed16ad0e6630e80f707310fb628c89d48733014c01c82790806019c1f881271a420fb41cc838b023e054c04c8091195231840f08cff028a134430d822b06e233821ccc0530072047c13c8153012227bc0788431013232a463083f10812016c13f827d03c205141cf84d10c360dc41cc49ef988616b24eac4d305ef0be417b443194aa0bcc538439987322da45b38b5508622daa17bc2f7004d233e60c848317a122c61138a368c6b0c9c178839c84f309e431a45898f2e1e9c3cc86e50b11211e19b83411035038608a80e08c0700c43014431890610c231ac61d19522f9a30ec0f71941038618c80e08863311450689ef066627520b5c11d034205aa1a1c447078e05cc1f142258f4a0e0c4cc407f8b9e18d403f4219926a25e4118899c82db22c446e824f119d048e23d814481970d0c1a0885a817f130c26083710a5a0f8a042c20b108d013e018809f0306089201bcb39017e18745bf805519420784328812303b200dc5e7819114a6318458f8bbf174600c4087811d009e021410c8027008e2fbc10d8bfa810b02b40368430806f078405f8ca10ca218745bf805516722f840428135195231045d18219019600dc05180f115c9032e59c803103822c7a01bc17f015a089458f818f177e032c2aa816d006e2b92112c0ad021e0892042c1e1017e2f8426284d1167218745bf80ad150202146868b1f177e00c4087809f0306089205fc1c116722c7c0188b5b015602fc0bf81e103b204245bf810f18462f3c04f8224817f02fc5e78c2384222f8205fc0bf024210b45f040bf963e2ce45df8c23021e2dfc08480bf03c1308e0c1809f167200c45ad80ab044930864d1844110e52fb626b843d19ed07fe2d885e503fe12ec6274169868205a25e2c2bb05b92ee615f8296969710e450b45c5813a1712157c2af19c92cfe267812895fb2f845e3848317d12bee475834111e1077626781dd17712bd6404843d10190a461c5864682b70a440ad81b719bd2bce262832a95df131426584d119110356084836e81a3034406a8026876b13941da4a5589ee3512523c4e7167d061621d818488cf110c2334669855619a211fc351047d173e15285ce945313dc69c48af813a22ba4d8c31719e9260602b8cf285870e1c16149558a2e34ba300c4450c01251e2218d1a928b031c375488980a632622c4c4d90b111cf6178873c8ceb146433a437d86fa26c243fc1db169521f64c08391131521de4a3839112a921d608a8d1280f7060c03d470989861c22135c26b15ea099c131825f15e509ae135887504da09a457d4875984209bc577426b84d6308a27ac4f517f519361c8864c90b30e4466b4857990e188241ec4e119a108fe06a823f0621208e26c882286bf0dfc081835e907708b433247e1857611ea135c26b1859144e20485128fbf14f457e46a7887e251233fc437148d187e5e28b2503062f5a279cd0319fd0ed61da867e846b135c26c893e825307d40fb81b5025106be0ea8bec80fb01f40d7823509e60ccc30f8c9110b2103c443461f8c3e0cc429d8a108c3f10f419988590812222422a86a689e708d403e833110ae103c204887b10fa139422a8cc7167e295443a838b071e13cc43b82f1064908d6439834110c906be0d7807d046a0d0443945a583a6187a11ac331046a127e2788c8e846b0ccc1988c9110b2222420788870fc2327441e8141093d06be0dd807d10ae06bc207840910f621f46488875198e25420d7c1af110621f426f85030c4a169c316856b0e421f7c652883b028208d422785a4846b21f43ef81e30282055c51441af80fa215c44187210806) (ReplayFast.packedGroup 6 0xe1450b40c78a0e189c063892b126e10f404b8a94818f24fc3c880c71a2d17f647082090f1117b655389568bd3090c11545dd821e128a2b3c93502821fda211c38315050e662f9856708450bbe06b8ca085db0bbc17681350262009a063c0c71265001600283988813001420443ed800a0fb217bc00505ed06de00281b6886300142184123800a048a096c0050259034600280d083bb00140ee45cd800a1f82279c00509e516d60028d468b0f001468840b7800a02da2b7c0050d4115b60028bf88ab7001453d4529800a2fda28dc0050bd114160028c7c88f7001423d442f800a30d21e7c0050c7d0d3e0028cbe863f001467f41af800a06ba189c00518810c3e0028c36860f001428d4061800a0182148c005147906ae00281aa84f300142ee41cd800a073210ac0050b69084e0028c58832b001462d409b800a026a013c005004d05e60028c42818f10f449b4097870a0e043c7409592ce256a041c4410872217a03fca1b0b0e17f202bc00502f101560b28b0080a7035c4fc4017863a01fa002c005018e1b5c1c8800519221b42002c0050cd5003e2688af2800b003c3658017001e015402986d7000a0c5438183571a961ae4313838105c6164c2b68302800b003c35e8017001e015c02a80050d82020c3488709052224a2041c6d70d82141431285a70c4e164c27186b90702020c18182e109760a44271800500aa0cbc27b86c70282079a041c6b9018a33441c5830f03c1005e00780170d7a0d1c0414017862a003c36b833b000a3354323400f802e003c00cc0f91941003e00b834b0dae006400786ae8033005c1a580190dae03e40f084c5099e0254007c391001d025602b869902563134388400f802e0064198800f06f2215c36b4019802e0d2c1a786d7012e02541cf8391041e2f9200bc6eb060e005c36b83410d99005e02b805318e200561088be2801f0c1c00c831f0dae025c02b8053002a003c00b81950a7a08541cf8bd5042604ec1ed865505b60a0c07c81e1021213441b88707074e17b431485071289084e02b819500aa084c0f880190a7a0c7c09b8097073e1b5c00a865505b6301407c81e1021213441b8870704f225120cac3cf0e52015c029800f002e14bc1898bd507b204ec0bf819504b6015c2d98b1702ba2c4a189c095085e064c07c831303a109e613c863a886709ec5d443cf80320f3c04b8053002a03e40f0810909a20e7c1b8870715d110be3948095001e142c10a819303a20ca430643cf80320c7c0298ae6863f1c0c18f401980aa0064389430f80aa19ba00cc01900ae0154384830e8033025c1ce82f1012a005410780d500320f3c394850a879f0e2c36b805700a60d2c38a8c7109b60f3c28183410c4a290434b43cf879e1a9200cc0950a521a8c00c81d1042d006604b8019088e0a621ebc0c519410f3e394809500ae014c0f1820f17362b740a0815d0e822f1c5398be68797111c1f1431388920c4c24b8aa287370e1c4ec438d8676215a1a7c35506961c62043c08700bd0c4e0298289081a3012187c055069632ca183c35101ae0c3a14bc43914ad020e06b808284f3138427186988393081c104876a825b07241e78c9303b213441a780d7025a0c4c0238027192e1832096c279039208fc1a3833101ae324c26883cb098a1bfc26784cb19420d3c2968379070e0c1c1ef813b00260fe41cd812d16562ffc14b8a6513b6306a14bc20704121d643b5874502561d92096c12d052e0afc04c817507c50b0e2198b03185230ba13cc1c91926134406b82c304f20c4a161c04707b6183213cc0d7047e0d4413c8ca1192608441a781c9085a0f3c26884c50dfe0764267852d0a560e1c107809903720b5c1f184ab19c20b0c20d4279847e0d1c06b8c9309a20f2c0ec834f04f231f41898387021a0e1c1cd838717ca2dec43e8395071e040c3dd4279869e035c6508c9309a2131437f823f06a209e421783cf03b2133c161841b082e123c1fe42c387b608ac62c4279828a085c189853d07b6106a0e4cc9309a20f3c09b823f06a2131437f84cf0996156c0e4821117cd072664984d10996131426786ff047e0d441e780d7026e156c0e48ccb19420fe40ab81d9069e04d41a383310796018c5ea838d028a31a413c822d18fa0a7c161438d804e070403184cf071a111c14f83e3052628f21c6cccb09a21aa45468279045a31f4161c0d507ae1bdc16f839b071a203a0e4c1c901ae328464984d10996131426786ff047e0d441e781370ab607641a78135004e0d1c1988063041e0b0a1c6c80918ee1c34104873b0ea21e6c1c6874c87af2d444f98b43100e22ec2b742c387f2055c26884cf098a1f7c2e6847305820afc0c582c304562f54116880f0a0e0f5c313851d197a2d0a1ebc50709ba18bc2bf86ad103620b441383d710511ab631d83ab071e24ba0e4c0d7079e0d3c09a81c9037206cc4448c69032e010413c43f9899e131426584d107f22fcc69a455b8836105c3ef876d18ad0f3e11f83511926131437f84cf0996134406b8ca101220aa43408349026e2a3c188c41b07f108fe64984cf098a132c26880d719420c44187823f01221944340834901fa10ac1fc430f80a6156a11fc0d7192613441888047061e076426286ff19420d3c11f8c7d004e08ec1e786ac914b011c3064889813206b4091412d853e0dd40d9812c8d5b))))) (q (q (q (ReplayFast.packedGroup 6 0x114416f8c1282db323c26281e101ee127c637816d128625ac1a68c1882db05b43a083db082905b619f8339137102ee60c8ae717a22e9459081a5014634942e2401980320cc40b680bb0e3a100439c819103261dd43e584e91999064e0c982c908a612143098c47148e1ea433687bc83271dbc3c6878b0eee08d43c884e905c60ec42d2873a8323148c3ca40bb82da11cc05d878f0f9a1eec527824f180505b629d816d0e3a064407c821703c2186c26884cb099e318455881ad14b20fbc2ff829b03260e24285419182da03e42368d1509e2078426884cb099e315a0b6c53b08e602ec527816d01f2085c59e81910c362c940878b8482db02ec2398a4f1512300c0b6819d086e0b1c04b8d2311c50b1e07c80fb0ece2bb41328036833b281c4f0824f12c102ee239853b0f061b4c0ce80f9042e186c0f080f3098a143c20a81371962074401b819905920b2c1fd8b63170a300c05d8c1c833b1ba4236861b0f0611cc20a879f01f203cc07d876704220fec6548b3d15da0a4401b848317ae17445d58c1d005a0b1c08c819c8da71b4c29d850f082a03e407d83db026e32c43c9873f006d1e7e07c80fb0ece00dc1ed873f89ea097639f825d15bd1e4e4a188b711d2150c43047838a7603e41cf81e101260264262850f0f0610523c4c46d073d1e0e07c81e10b0e134426781d9194e084a291c7d70f7e1ed434c8522847f1e0c11f4477835a11da3c1c783135a04b46488789141627b419989d08f132ef420785130f1228141e989fe8f1304b45de840f0a2632443c489c9066627923c4c78906660f4c4f5478987a627323c1c78313591e1627788588f072ef41aa8513081e14ec28884c503c2327c648812d17c61c0c0ab8ba50f06031423987650f0a0c0c17189eb07a627923c2c5930bd6084446780f7075631c441547839196205c0a089cc847f08fc4d68781825a324419ac335129e2504199895e866b1e04513833513bd1e064fb89c086a70b7c606423f935a08c61188353047d08c6118876d8dd231ba118c231093e323c23984c51832078420a83db01ee28cc3a0cbf1147e28bc573826117f908c664887030e8208c44af8793129e25b411a8965087a139c473820910b11dae1718a2510451d9e23682dc846300643a084150e06142464880f903c2134426584cf0ece00dc4d582c913be27044ff843d04622a4c51c47678aa20b7404c868107f91d9650589ed0bb227423a0c40100321d044b688b512d216ac3ff474181f232c401b89ab0592265a241cb6316b6120c5a9469194b61a444a143e791ca242c1f3891c86ff0dfc3ce404d809a2992381c74107020e143e7441f8c8a107c0fe46d588061c0a337c3370cdd162628e85888cc7198c36a476392ea0cec4b8475995c62bb42108ad08eab029402f438d87220e3214bc2970c4d0ed60a083b48ea310ec41c474d887634b2386c70d0f35180e050860280f7027403d4661880619820d1c663034512c6207889084ff135413f419d81460672026c4b11a7d002602680088e7b133439e434583aa247a065c86318a2032c1a288788cd719ac1a0833b0f5102163a6820901091d363bd82070eb91d163a2820b040e1e0a3a3c2090eb11d1642782090ecd092e27b84cf07f901160fc804504951a4627f86908e8327041c187b28e77192451045b3830616ca394cbad132d1a96352874704161f6238cc7cb0416224a38ac7150f02082c4264715840e08243b1471190f6082c3d7435f86be1e14103876886bf0824105885085cf0b9c1ca835e8d7b1af43cf470785e21c1a2c4c6e50b120dfc4b9470d86f61e722c4c5210b11031e10480c68e0f0d2c54c44e189c2138c4684703876e29343304479857611e21c3caa5070d1bfe1a0833b136d1bae225865486372cc418d46d7887626920ebc4cf03ae0764368c30712b11b3646e83411191186e30d861103c11b2e40383830e951b1e06b8cd88cc313dc33046c190c2082c3ca40838106217421d89648d7b0dfc4c646b99082081c45546af8d5e25b421d88608d5f10dc21f885e8d5b20ac3f98755017e2092352c209040e1d12351c53d039a085a350c0b1195917b62f689948d3325f41c089988b5b04cc09c81790b590ad642382b48d2f054423c4691868a21da19bc341066e260a338ca61186119be47e833b11fd19ae58387ac8cab07040cb45fd819e084a2fcc13309e512be66584af0b9a1f7a1dec3bd01a117b61c0897886a310e44d241a386a227e40d185f88b2f0094009813a870f27744f8436f9a0e07c607581f081ab0bac1c380d501660dba294c44308ca129202dc05b05090cbe16a809a863726cc4df42b590220cec4094237872220f20ffc0e70009068e11b80d0823b053c4fa410185ee14a207fc2f30ad9025e04b811d0f1502fe1048cb9071e040c0ff8648812b24e409680950bfa24aa04ac8ad09c6025423f85070c4e18942d88c470b4e1e2447081d30c860824624863103ce0e2c67581fd01b2040405f80ff023b025c1c1893c81ff047415a811909c613546a0863f087205ac0d18597075e318c2d2831b01b902fe2d8820903fa059467580ff089e24fc4ad85ed1a2e33b420f894b12ca0bc405f832e8c8f0b1450c463f840e19c231dc295053d17f61a08930812b04b404a40c782060dfc53a4095927224ac2fe80c7012a296c21e83410f1e) (ReplayFast.packedGroup 6 0x13c4236820f18d604140d883d907c5013629d8019042e002428b804d16b204cc09b83d507b210b467383e306ea0afc091404d8032002420a83bf0a76085c07c8ca108da097414884470ca900660048a53009a006420d404d826e013200cc01901f2127c1a68415009b17fc66f40199942078463084cf003217fc66f8ab108290066223813703160f8c20a807908de0d3a00ac26b00290026031801900120134014c1e1098a11d4014404d801203e463789c2802f2a3c257400980c600241ab8017007f32841ad401780860064004801706ae0cf429e8217007e013c0098caf18e20314352807f012e1ffc3ed87490ff2200c21d804c80ff28fc638847f091a02ea027c53d042e2a3c09b844b00ba085420b846b16160f0408483fc807f047c0da8c6d02fa0ffc375813a802f002400b802999420d5c1ad40178012084407c833d17c500563fd87f9165e200a009c3db0491002600c840b00121e0438180290e8a005c00c840b005200243c080150a7a085c03f860d002600fc650814503c222942688c7f02da14f410b861b14061e2414d804f010206140ae81c681031ab43f5404f810602043c4829b058e013a041cb7116de098455c407f818a010c07c806718e2205c40f85d9105500a600c81d102dd005600487030f02006420581cf094200543a288a502da005e4a7823512be020c32b40158032073c00487030f02102c0628043049200544a7894112be020c3b54015894203e413540098032102c29e847f002a0cc464f8c8f028a13140f080c5008600a410b80eb00fe04ec12486c9195e00740128193049e066c246827908f60a8415f8017001205745688aab03062152004c09f179e2edc5e58b53179a2f4c68081a1063204640044017802e2e445a683191259066e20584050336029c50186730c9e0a840d6815d15c22bb40ce8ade835b06b43198bc9179631945eb41ad95ae2b6456d819d87ca0862053c0a702ba1d62053cbb7014e2f5a0cdcab708fe067450186730c9e29bc150819b002f06ec5618aa9159a2b245628ab3157a060c00b419b972a2afc5888b4d170e2e5c05283a300d6066c08c82d0833b06740d681bb962616cc5c44193866209ac2468a030376064c12f8ae0837709b41338bea80ff14f410b8331191e13140f0840b151e112c10a805d16160422014c331191e13140f080430a7a327c0a2840b080a06ec0e784a104220924135807f0ace2e6a00ac019081614f40148c9f191e051426281e1018a010c0b78249002a1d04638824e82df323c26281e10982130c29e840b039e2a3c22587df042a017458585e88213130426185e880bb112c0e782910ca900a600c840b0a7a11fc28481d11a860b740a280f903c218340bd84d1114a004c014803f02de085c0848789041e11b414c819903720a6c02e861d0b29013e5968b9716e62c540278b8a80bb18140c2805d038f2ab455d8ad1009e2aaa02ec0a302ba071c2d1805c830b2f2c5e4826115a905be00c84050816074407c860d007e078445284cb0a120b74694853d028a350c0dd8499091e128410886410d460a84084816f006e06145f48b1b17ba2b745ed809d18c906165ce8b13158217745b6407f906e22cc03f88a282df0de40b68235010605bc49e893b010a195a0b7c16f05c624b20b7c303129a176c2b4816f0ad6286c1f3818510b9074600c81cf0fbe03e40f086a90dd5006603180188133026423681d118d1006600c823f04620cd460b423f846208fc1a9841b0832095c19f835b997603f219fc231047e106c1ed80190e06031416f826b129e2504597896e84af006419a825703aa2714170874519420314381876506b6274c378833e86b70c0c4118579087e15943178621111508fe00c84ff047d0d4e118834d026e106c4ea434d98de127c09b8414846308c41ab42498bae0922118c331003208c2173c20905cd0cfe3a28a9485bb32840ea8d0701de07da163c35b143905166308ca9042d0066031801909fe0d344e1834d067e04dc00c84ff07b60cf416382dd05be0d4c0a28b27114213745328139026604dc13586c1176a0e2c30e8373063e16d4011810906e10d4e00c84ff067a095c09b83d907b6339c1bc826b0ac61abc5328a2d0d810b761a6801909fe0cf412b833f07b20f6c09b81bb05ba142c1bc84dd04d61abc532867f0d810b1e1a6801909fe0cf412b833f08320f641ed8ca103aa07d44e280c519ce0b7c1358389058e16d21a6c01909fe0d5a19fc01909fe34244ea42fb990a20cc40c875710061f9441784d904160bea0facca101d607d216ec41b026e342c04c82dc85971414110813304910b1e35d86c30bb21afa12ecca9055211b423d8ab0805700b40158b0c849f30e43fd41ad970e1bd45c9419d959e2b1a0c9cad315f21084578419181321c5a0b6c4f504ba1cd4572407d95d630441328c008033006419e8357135e01f44a9896308a60e4460c8c1505820e7a03ec9af06ae0cf42298c19178a30ec60640198032323c24f84c509b611cc0f080f700fa293c60c8a8915da302421b816d012e25743c783d30e76256c2a081370416216a0b6c267180501f629d8019191e13140f080c5093e11cc637816d086e064404b83fb18322a2420a813700fa064c0dd84870c2a1d342a0878d0baa1e2a0c9c217195e31fc30f419185920d4c19f8339136a)) (q (ReplayFast.packedGroup 6 0x263c05f81f6830b04b41e48157087a025c09a813109fe08ec0c289a7082629ac0f9423b8792025c09a8131030a2bd204bc09707922cac0ae829b030505763058728812f04b41e4809702ba2c9c0c1823b040e08243ad423f800611942038a1f0a7a110c52984a682bb000c0b7801502ba14f450f8465080e0d0429481271212305a04bc12d012d070e50b8b3b0525025e04b8cef0386189a04bc74b0d961f7411f8096830b111c1268a8f07120c7c011851b0309020e041839a832f073c22581310006101c66581c11a32065a161c4650ca50ad62358b18855b33bc3128c47075a1dc43cd8645192a2a5c2278395024e2abc3cc42a18f4233dc47a429b89ba0a6c629820b076221ba00bc407002d068e175887f03450a6e26e8a3b0f450a4e4ca83830f4109b643283850eb505f6203817c84d70dec1bf426589620c32130c4d108110776273864c83b7076c0ee425d8a3e07cc21e81fd11f1060e0c18a82838717d40e185ed10da18fc47a41c38e16070a094c23f1011039e073812884af113c66e424f8e521e8c67b88f6849713342638b3e84930e7c64182c1095505360a6804e8487230c21f8838847f11043ee423b908a082c3bc423599162112118ccf70f3108ae0958838845314ac114416b8b0a05aa067c0cf01a6009a113c43f030f06fc0c342198732286a10bc91b120e0ccc4874181952a060454142158a1a081c3a341cb828224520d8c44b039606c432a420f9106223c1998898838f071c46641f993d2272a0e3c1c711ad07de29f88f883e710f446141df887a23e20ecc32f1431074658289c0839304cc0dc41c78666237a0e1c839025621120cec19d101906ee15a882f10420ccc40c41b9879e1b420dac99b12fe0ccc4c441ad8fa61edc19987c08103350c04041a985020adc16d4195832a21ca0cec43f0fb9066e0ac8026832b10fc4d740d1847603420c9c1f90385062e28d83e282b30bdc0ac4185809a01dc02b863b004d020e04180d0830712cc04a418189be138c366417d88ca0efc584416f888221a20b6c4d70a4d05562f684550d31029e0538155141d05764bb844110c9056614a822a82ab10f44d740d594fe1a1a065cc3b127102ee1b8829b0a5a280c5a08298814f10f44d1409f8706262a04ac4d71569020e14a80d480ff26641a0897c80fb1bcc382873106661c6a01fc175009d00de4478899108613bc326401983022e3200ac015087e10f4435401593421104438400380c6022c001401389da0422004c1c910a61e1a002c0a70cf9000e0018009194a000c0ea800917ea340c0028ca114be047c067802709f604b430382df02da1ada001c0091922004c002812d000600fc0f081d914a606a420c8037027204dc5d980150596174c23b80190fee1c044b48a6b116900565d9841905be1804161832d002900fe0098003000a04b40218419019e00dc09b8bb3065a00fc16587230032005201fc03708320b7c300803e806f090c05d40038026001400181e107f207840048c61083604dc2ff824a8027001416f807d002610640ab8bd5006e1fda00cc4190129004e03e81e1025a001416f8009003204dc09c83f90026027c03f817d071605640b689390196190c04140cb82aa032a0acc15d0ff2200c3fe834102b1057635288a1164e0b7c1358331152a0bea04fc00900fa07842678005025a13442628019027204dc154831307f2004c65582df04960afc04f816d02ba0cc40be838b0d3a24e20aec32518e20e740658295127205563488d3114c5027e16f816d0fed006616f841b0486006203ec005000610640ab8bd505be01f43fb409585be01f2001c00505be002406780d303be027c15481370836025407c8002813f13dc2b7856d01fe065408f8310806f027c01b40058012324429e8009000a055427d821103e505560b780050a7a04b40aa800902fa0e5c0ae417d82fa078426884c519e105f607580f9064d05be00281cf05521a8c108800482bb0e241948641012a090c24c82c282ab0014004815505ae30cc15b812d0712186c6994005801204b40ae8ca11a06075452f80e509f603e4303800514ee32945a38d0682bb14f40968217041e11b40dc82d709561124121853d042e11b416b820f037212ac224816d0129001627d81f7023e00120acc7ff100228b4401415589360b7a084c517077e03fe52280ff004d0416055830a8177105c16f8018813f201c164880c801304b400440978416285a041c7e7117222dc41b8d31116901fe093815919bd018603f8ac0807f0b0c00ac015183d00a630c85af042d00564b58a328013018c00a803f0052033c06980090886005c030851b003a2d6409d4061809a01dc3648057190100fe0048015010614f42218357007e010c0678061042e025c20b8b5907aa146c1f184670521025e2218465013e251a030c443039e123c026807702421b24030831f05261c8a041c53d0886025c07c851109821b6c041409f969219ca04bc4431942078469484cf0107146c14f83e31692294c33940818d92013203fcb9f04ca2e8a027c15507c5005600a876d13a901361f182ad00f2015a00cc2c301290056026835708360f6c09c8137026600245ac841900320c7c01f833d018a077c027837718e20b7c5938014809f145c2e98cdf044e0faa026c019001214ec10b804d193a144426184c50982) (q (ReplayFast.packedGroup 6 0x15742de85910a960954334828f00560b3a018cc83174500be0038ba1055600bc05285530aba188c2c8854b0546196c680802b88a20d645ef8baa8017170c2e3857b0aba021c63c4007806206ac5d18b9f0062069c1528031001600ec0038b9d00562b0401785530aea155c052804b0ab22e9c2f7858716da06640368115142900ee0008b290156069a015c0fb0061002e0038b9d0062002c2a9802f02b5002e18a8007048e2e72003c03100022ca40208b13000e2e7c01d8ba3001602840878b6d01f62b04030802b0aa603cc5a782950bde2e9a01dc031056e09c416b403380822c4a018c03103822c4a018cba500f200045948031158202745cf8267115e00cc5b6810f0ae2016400580eb173900ce1458031006616dc5d34031974a00045cf8031173a03e45d18263007500c65cf8ba501e22d3c12f8b9f0436000459482ff00620c6401e869f011a041201ec2ff00621ccc2df403b973e2e940008b291746002c050810f16da03c45a785b7174e0e8c152829505a500ce560809d17422e940198ba307462b0413782a700022ca4016807a806700045948ac1005a0adc16b825b00be154c2de80dd174a2e744d88b9e801700ec005842b1751002e5d18001165200c45ce84a30e562b042b08573001609a4019400b97462e7439585610ae6128c5608001165200c40058033974a03240008b29015603d2005c72b0ac215cc05082ff0446002c019403b80022ca40188ac100c200f2003c24f000e2d245d14007800e2b041a3808e800f0c541108b9f007602840008b290062017c15285530b7a094c00581a7000e15ec43a855916da0db45d3408f8442023a01dc221058a2e7c12d826300c22e9401d86c4811f00ec122405980022ca408780ad0aa61554047855f00b2041a0d5c2b708660b5a02cc0011652043c08b8ba717360af414881ab00b103e6110803b04ea1522075c35918b901ee166805e80b32e2403d8b8e807b22bc04e85c8800300f4000800300b22b0413e8ba880b32c4c0008059056e03ac5ce800304b622bc2a985bd175209ec5d28b9f13622e9c16d8497094212742468bab05661a7c18a824880b303e402c80ef1749016607c80ed158203ac5ce8ba1043a0004001825b173e0aac01e8b13115e01642a98315062e16445d3828d05720b6207ccba10002000c12d8b4f175209ec13e8ba5173e2b0418c8059045103ae001800101bb09cc5d44001974603ac5a78001054a2e7a000c0f9174a000418c8b9e80032e7c00081150c222db2000c0f9174a2e8c001825b000203742a980f70eaa2b0206ec5bd0aea094c00580dc849f09dc5d442478b7a173c5cf4229807a2c4a0d6c26700b3016445741a781e62d3a0adc0fb158103d607a8b4e8243144c00140d18e8632840908c7503e1030e21f8bc0817303bc638404780f2112405c8a91008e0a7429e824e808f02e402384a908922a4415f829900f2146a015c02b00bd011e2248519008e0da432040478186011a067c66b0359030e2248a91099a0ee453782290175011e068849308922a442ef86170a32122c1b3822f008e01e40ad80210ab6075c0d380cf0185069e05881e082b701e410940d1889202e429e84a4817311241568601044201e42fc8079056e112415683b90c021a541108047017216d42ad40b99692112415683b90c020adc068815b0266091c2618271056e1a5403c850501720dc429581a7065d02e605c832f064e069c29c84fc82b7047c0ad8981143d0ab65018547113d0346300804700f208841dc8c8306d60344191855a81a30adc300869508920ee415886f913f2180422483b905621be428b8365055a180403c83b908920f8c09080d085630ee403c832f0a7a069a156c491065105be0b7899282eb04840ba8a5302f611a422184a68543112c0e7865485370e041c883331446291a041c6270c4a17946238082829b29840a68670852b15d42de831d05622bdc2ac40439942010c0998295035d016e23c805a849713041254295899a131c1dd80e789f60c3c0738026852718f4509833b09022922135c449081a334c4428cb50779097621f8a671781095e1ef8047036d070e0018d0303863292127c4430a36129211dc4f9143e0ddc1fa4225993a07de1aa800283e70e442738cd683b3135c21e84eb08aa0e4454d40cb819626ba0e8c3370ec5027e386826b013d070e0728a550862053c384418b8886062a080c5190201068e1798026832f145c22388b10c55061628b88b1128d058628d81d882bb14640d1415989a206da088c6ff03a102fe49182071135025e22080948107347412b858280ff020c03f851f09ae13746778c530c4e0ec41274083825a135c03f8cef0c4e025c28f84dd18a6020c2908b3b054234dc2fa83d1045a179425b83ad088e04d4098831f02b20ab467b88eb15f623bc2a7811106f9020e290851f0f3a33dc478407f812e04c403f818306f209ac593866302ba093426e81c3088e08946298a4b045a020c04f82ac80ff025c0bf83c90a3a10e421e807f10161bdc26e86e10dbe265c46081970a060d44316862f02820ebc2c7856b0afe0fa40af8161089e117c23080a314321a341628393075101fe001809719de189c2d8818505860efc0f981f7025a10f400182c3133234dc09a813100fe02fc14a831e83ef10d41ba816504b902fe21e87a50a3a) (ReplayFast.packedGroup 6 0x1cdc06884271786101c36e40699942031429e806900da01ac221824d0bbe0de439281c30df619740898a250e1d027e31385e50b6217d404680a1014601fc04f40a380da01bc65080d11a922dd2050c06d00e20284358836111e10286126837900da01c40378201040a147c25c84bb079a0d8c38f40918c4e02440018d03026e328409986e700d214f40dc840d016605d45bb4091826e16c43558091012e1a0a048c06d00de081c10181d30d25023e0478627011a01fc2d88091013f1a6c35a809780da01bc31c4091826e1a14313859b012d023e31385f5012210f404d808f00d201b40388d0303aa32840988a31079a1b741d684f909a602741308b7c813b13e405a88b1004d026e1e4806d00de340c65086c90c222dd2048c6270b36024409b8685012f01ac037843f012e062410386668123166c035806f0cee089c04887370a2e328406281d51a0601a4344844d0262026c67d81b7002602dc1e280e68137164c392868b025a1bea04bc06b00de061a048c08d00e201bc2128cee811f042c25f408d8dda00ce0fb803281172a3c03b4087825a01fc65080c501162c9c043844109ba33bc50b8c530c4e081c25b85930cde0c0c3bd408b82fe0f2403f808983aa341c6074087841611040c1812d164d01e6106809a80ef01dc03c8091012617da012c025088e0f1c0b983e317720dd2029c2f503460caa019c53b0a2a00cc20880028067022c043853b01120f4c28a8003081e127c64e81571422014c019881c80a7022c043853b01120f4c28a8003081e127c64e815700a604b404685d900662052046c033104d022e043853b01120f4c28a8003081e327445e4089825a022402989990bb225f2044c0870a76127c5088c9d11aa055c019880c810f14ec28884c503c2021c04480d712e90226044853b0a2a000c2088087093e022c4e787b1000e240a045c53b0a2213146494089810e14ec24f8a11025a26d2043c53b093e28444c3849f00a617644ca40538a76144426285e0807304b401c811119de19ac313820b0bea1c8450d8137063500e60298039026e04b40888b4b063500e60968053022200e43904083852e33ba029c09f164e0cc4029403d82822672003c007007a08241c183910006022c0418c950c9201ec289899c8107144c45f83551939001e001803d01160994003825112f1001e01e800704ca0f24044403d841202340418087011626a4003803d12fd001e10483830722139c199808f0bd619241d285310902001a047c5931a2e0c0421a883a810f0824046838308fe24e40658086810708240468383072211fc4d180a709ae076403d878505ce26a42f588c51322001c4bf815d1272032c041408d87060e44149403d811608241c1872f011a040c66d85990bce114c3148d4b135200f44d6408d87220a4c4c8408b84120e0c22a895103b2192432585e50c52336c6a5829b011626444d1872f12fd022e22a8383041207644a886490536179466d808904ca1b1c4c6408997b225da043c33903b9020e19c83a480f7135c2e0401b8022006a03ac5cb0315018e1e1811c80c304dc154405f8272072202cc1fd02ca0a82028ca0911bd012e36c8974808708e4332404182ae00ca01ec23d0806180201dc4d914f100e621d8a16801b04cc0068307050d001e2738391000d00d61728082806705040004031880e0a22017c157000100b61d78096805700ac330800d0116010c015800103c6003418a807500ee01a4039807916462bac5e18c0b170602740d080e5005a2d8460f8115015e0aba016cb5901260244015866108f900ae18a825b023e00ac1f086d503c600b403a8079181630045c182550b8615ec33d8b6103de2f9a016c02b076e047c36a800d011606ba015c00d02ae2974048808b008500862178680801b178c330802b001a02440498b5908f90036010800d00720722015c021001a00e40e480210696112401584a51896256426685b919361942015c34b012601e403a85250a56051c1938a9f0ca100862f186610056008411c800d042500862f186610042178c015ca5f069100861a5800d00720f3c10981a91955006e00d802103fd003601c800b8046006c010831e800f136466b4001801a002c0038ba1173e087c0008b2901e22b04079802d174a06b41338b13011201042a28035173900365cf8315001a2e9418b8ba700622e7c0068ba5001603c4560826700022ca40168315000e2e8415580a50056017c1998555198200bc07480a9019900be5cf800d174a002c0788ac104ce0004594802d014a017c2a985550abe164418b8ba7062a00bc5ce80e300662e7c0038ba100022ca43018b6d1a1e19a2015c001165200b4052807a801b03cc005cb9f169e002c006831901f62e92006c00717422e7c5a7800d19d2096c031800a801b000459480ab000e2e8410f82ab0b7e170c1d0857b051e037c2ac887503c62e9c5b68b9b00ea09e431b867c80172d3c5cf8007174200045948ac1005a00ac006800b19d10036015800116522b040168b4f0156001c5d08b9f043e0aac028807104b601841338ba5175215445d58c33174e04642ac800d0aee15f408d83a10b8e0a3c12c841d0cfa117428080a3013a2e3c589818d02ed00ae5608b4f173e0c5418e8ba70056320c030402b80022ca4016800717422e7c10f82ab19062e8c052805f0aa6)))) (q (q (ReplayFast.packedGroup 6 0x197c059802180421cb402640538412107c67b404d803633bc3eb86270706135437b8cf71241012e1c1838c804333bc3128c4709ba006c5108a008017013400581370d4a000c3658137142e0354135819c80171d2c00d800b0d4a082409b87f080171fb40108b270036012c40688050682002c2838a950c4e16c4094802700b21fa2005c04b101a20140108341164e2a5400181370015011e62a8047085a2c04299404b8042006c23f804b102a04dc26e819d0845012e010834108fe2c9c54a801b101204dc0ce40218042000c008804d026e04e40998061037220343f1843f025a2c9c3078a168043006c0968ca1018a008433c8753102a070c1c28b2f1039008665080c5025a33bc3138593000604cc010834510362c9c025404d9012006e096801b00fd011666e8c3e80370134022801b03be33bc31385f5164e0f3425b859315f60f5c181401b8036014c2238b27008a01dc0268cef0c4e164c00d84d51942070c06280270db208c2029c045009a020c65080c5003604c468181d507921bdc67786270bea0f341d6859313561b8c66289a509f20fb40278169132d0136022897d009a1cb44bd404d83aa1674022897d198a25e400d88eb09f233bc3138343077e1b3c00d84ff0f2e04d45f683ed02121622022c01b151e02ca00dc087003601fc1e48d031a861b2402284430b3a0132022c08310dd006e67786270bea286c00d843d010e01fc67786270bea078c1e484ff1a06341c09d86c914a20f44000801d023601a45e1841309f201142c585c700a6113c04d405399de18b42a682fd0b762eea022ccef0c4e17d4528862d0a9a163c0f18149029606f40568d2a8037021c03f868f194203143b4812d11020e140e18b2f1119003e03380b7001e297c108809700da019c072831503da011460b8b5d17a216e41f88675064e2ff400d8c1918be2e040cf82b308c63032022c14f03da039427d80b10006024c19382c10572014c0328283038a011407e400f81ca003c48840b78696000a04bcca500cd01b603380e509f60d1c1744067825a01fc05b806700da00ba033c07f016e1c9c001834b016a13dc05e8a6d064e34ec39e80971a4e019a05ec0d914fa23c205bc003069602d403f8b27017a02dc06080c301b229f448040c389ee0cac058832703221cf2060c815005e05044e340b789c630f4317857f074e27ec1c580b7009d02f62718cd1071602dc1c7804e816f01fc1788a99005e00f440440b580fe22f2058c3310c6a29b2020c1e3008226a2056c19f034a057a055c2830005026e6a180670ade0ff2038c1d51a06019c59b406f899a056202bc44f08aa026a027c04f00662642027c04f0dca04b44b9404f80ae013c50b405780ae01bc4c7843f10cd01be00180570156002e09c80d50266002c0dc4057826e015c03f88d9122627c40e980031856275c09689bd0682190c318838b01b21c4a02bc04f05de2c9c0138a16809f01c410487ef009e2464112806f0242072c453404f80e2082405889130d6602b402b851f09ba01fc6508d03009e04c46298b3b122e25541d68915088e02742ce829e80e302b405885210a3e19643e180b50f92137403f8cef03aa32846818627018a04c42fa8c531676286c1d687c50f8e042427c85170f72134c59780710f5502d63a7822500de04843b981410f8902c609b80ad80ae1d7c104884a80af081c105877e809f33bc31385f51436244c09b884a804f009c09b80ac804f328468184350116009c1df80570162092a013c011086a022c28b80b5041a000c013853d0c82073c197846702462862013c435016a04c40138c6d041a04dc1128ca1009e2bd42098a5301ee2f52013c435011604c46818027026e08940c281970b3a029a05ac08b1942340c3ef81f5016a05340f840b58d42015a059c0030fbe06c4322832f19f902b606882a10ded02ae4c6844110cd01ae26b84d910622064035800281530c6c0fc40558186015435340a383a206d2050c093073d01ce32a81311a3101a60b584ac802f005c001406380d2330a02dc0ab08060edc4fa8c010146096c1f085e315d6016c15d80a116be302c12a85c70aba018c03988af1645018e2018c0104b60f84051805b057602ac0508b5f181609542e1857b048208e41db8063150e0c1c054842e81430edc11780a080b70edc20189f50bc602ac60080a3051202b4142402181460edc20189f5180205440108c17015602b4117805a815b100c13883dd182202b460582bf199d02b615284030056096c1f08255043e16fc2e183a10af602b40f68be6815b08f42018a87076e13e44e280a903260d6414640a983c602a405e80c116c2036c5c140ab88060edc0318a8709f211145ac860103b60c1c05a81e08043100c1db89f50056178c0a88c0100c62a1c12d84f903c60cc401c8287051211145ac82390482076c010830707da02a405e80c115422d845c180e11815028e2018308814313e44fa869707e5027e07f83b70275026e68f89a8812f04d4098831e812326244bf85d91335023e14280fb05010046008800a811b017c09c800a80e304d40bc406f824200ba036c9fd104e050446d406b8dde08f42d6401b80360432034c06919de0232034c08d00da01ac313808f01221b9c04f806900fe026c150818f0c362c3a034c0030c1216c42c0807100de1ad404b869b00d2) (ReplayFast.packedGroup 6 0x1c2c0548071056a073401a402b99420314002802f016a018a014c0030082001465080c5005200360178083010e01f405a8084800b000c008834b000a1034006802b1a5100160208089001202cc0018b27005e001402f80a9075e0252002c53d008202240a285970552000c0f080d3191a1b24092803105aa1a8c03a81cd01ee17340078299000a0092018c00300820784004834b01ee02cc5938003005e00c4055805d0151017e20383f8809f136417184e70929011e68181d502620422016c02d015100be05080a5012e145c21a802f016e1902017c0250142025c28b809b0772029406a8435000610340eb89590482017c099822d009e134c26d802f0b2602fc04f80bb008a011c05480670b42301a050c041026e028205fc069164e028c1808062817b0ec400740bb87722d6412b40b987a602a205bc3590711013e17c804e80df17c4264806e8117111c04540b587021daa017c649005e000a039c62b01510176116816c8083000c020800f054205c454781608083010450c82d500ba1f7a020c44b039e1074039400b80160102059c00b134501ae005806a80af002c02b40b18016083a056c00b038d0246005809080a3002c02840a9801626a2053c00b042d029600581948143002c0534037801600da004c00b0011026e0058c20812f002c5d8409380162d12046c00b0ddd021e0058730810b002c38d408380161c12040c00b137501fe00588d680ef002c487406d8016278a034c00b12fd019e00588c480cb002c439406380162622030c00b135d0166005899a80ab002c3d3405380162332026c00b105d012e00588828093002c44c4045801623ea01fc00b120d00f60058842804f002c3fa40258016203a010c00b111d006e0058820802f002c3f2401580162062007c9ad0017005c00a800f0016009422283b9026e04cc0a68ca1007e08340f8401580360094677862909aa008400a8715168612f2010c0250016003c013801b19de189c26a8b430a8223cc1048021198a1f52012c0170886009404580b2806b03b405c4025802e110c00580030a2e340c3208379004a2d64014c133004613ca012c00b19de189c00780170036135438a80810a82113c652816f14260092011c02300be165a00cc36f1941002e00580170006003c26e8019026e00a459a8625188e00bc09c801102660ee45ac8307088a066c096804d009e055c00081410486060401a820b107100e60528062806b002c59a8017007200d43e889490ec100e63da89490eb900be099840d008d00a600c801716b2000c04680290032003c26e80170016269c3d085030416189c316859b0a9a0152014c019026e003c4364019816a006c007800b007a00bc007c00f0032006c0018017005205f400a8b4300a500a6096800f0036006400b84ff164e02a411f801500962a52007c019001e0c1400d80250722264a012c01b1309003e00b8025001e000c1df851709ee0bc4639801f155e113c6128706804b005c00783bf004a007c01484f7189900a600d8019001e1384027801700060b0c22383bf00521af401c83950a060124313844f0bca011201cc01b09aa279c48587bd19c6031a014c01b0032003c45e401f877e049c0a984710795003e0ea8019003e00a400a800f003604b4593871506362a52014c01f002e08ec2038002803f005c223800f077e13e428b84d305c233bc00c8029164e007c1df84f90a2e134c17c8d37026204d4080401f8c4a311c31385e50036013c1c3835d0516007c31540299a6e0efc27c851705da134a00fc44f0df9003e00780198272005c5ac84450006010c099831e802f04b400b8137003200a43a24019802e007c00c802909ba000c03080390a06189c2c98b27152a10d411a88a1146a199411680590602234a030c6d5023e1982014c72d003e2c9c0148cef142e189c2d88235083e1d42014c019003e005c01488f100c224140018133046e1b544864061802e23c467786270032007c59384d500062d1c1168085199204cc36a877d0e9a2122014c0170032007c1038029107201661ff8cef0c4a169c26e864503a6113c0f3813d07ed00a61038cef0c4a311c00c801f002e225c001813319da1b544464019803e2c9c00b800b02ae00a40018137081a05ec677862d0ad601640308019087606041da821480332c9c0328c8b115206040a0801919f1019609588c080c3018441f812b109d0186677862d0ad608ac1da883480b321b459386d70302081c47a4029964e135467786270052150409b805911e2081c44a872d112d0166677862d0ad60164030872d129221ba030c6b900c204ac4934061876a1ae202cc0bf00b224944e786b90a86227202ccd3110d900a609b88a0803f005c09b801f19de189c59384d5005222842a040298e8a1cb41af401f802e112429e80031942103402d802b150e00a401c852f182e004430880ef00be1c241c4801f014202ea026c26d02aa2ebc34c4017825a005c0268b2700a7006c38a8a16809b005c595404b80361c64388804d0416012c443404d803608dc3de4017802e006c4cf40218036268200bc01b1326008467786270b62006c26a804d0706005c02c8341025a231c029890080b333bc317857f054234141d581b30c8d005e01086451856116c02c8017130d0166521804f05e233bc3128c4719460e2c494404d8036)) (q (ReplayFast.packedGroup 4 0x2e0008069000e04dc0598ca1018a04c468184530762086450d85f30bf6311c2bc8b27008a2b2c0fd8ccd0a6e013c25a838b00c60c0c046833100dd001628b8455000a015c05484290139001e0338045000204dc059813109d216ac0548ccd001e007c00085ab015204dc05984e9199a003c1df800b005e001c26283fd089e0032003c447000204c409a801300c601540038058801b024c02a8d230089002e26c8068800b113c22a8072800301840018041001a0aa40118001026604e418f400180c200145938041005e09fc0008017009a006c0f98207004d0006030853d001a0514000827f016600640028bff164e000c02080290096008401e8049006e0c84171839100160b140f28535080e14a405e40298a7a00340a280010166001401480a900a2002c3858a2b00fd00a6002853d0006101c13f8041164e00bc0ba8009143e003c5e1816711e207cc03b40198006010400682a9004614f40028b27015a02c40dd80110016084c203827f02ea029c50f81d3025e003a006c005164e000c0208ca1018a00340118029016217f406780b31a0e00641058079056a00b2014c005194203140068b2700060104015897500920134036802905c602cc6838031060500ae0028b27008200bc015804b010200a413f81f3040e00fa018c5db0ad2) (q (ReplayFast.packedGroup 3 0x140048093005e29e2005c005000e340c09d801d038632840628090800f019c003802500d2011427480010126001400480b300f616a40e981e7027e00bc13f8a7503d202bc0f58649192a045c54e845708b212f42cf83cd0766019403d858d037e050c0b18489046600e2003c00701520014000847f00060aa420180110266084c183804301320b6c04740078002115402280010126001427280070b5600f4029820709b20972003c045012600140178017002a081c01d4005804a01a40008007194203140988d030016003c0458447163a0014006802f00b2018c05182e30baa208a006c08b026e02cc00080470171) (ReplayFast.packedGroup 1 0xcc0968003000a0004003800b00b602a422a800909b201ac5448a85009617fc0df8a688013000400380030016016c054845509ca))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok19130 : (runProg 6 (evenMask 217) (s19130,get4 s19130 0) p19130).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H4_R1_H1_R1_H1_R1_H2_R1_H2_R1.H2 := by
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
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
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
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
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
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z325 := (m.upC 6 1 [4, 22] (by decide))
  have Z326 := (m.upC 6 1 [4, 38] (by decide))
  have Z328 := (m.upC 6 1 [2, 22] (by decide))
  have Z329 := (m.upC 6 1 [2, 38] (by decide))
  have Z332 := (m.upC 6 1 [22, 38] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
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
  have Z447 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z585 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z658 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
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
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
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
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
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
  have Z1182 := (m.sepC 23 (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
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
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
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
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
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
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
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
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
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
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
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
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2515 := (m.upC 48 0 [49, 56, 32] (by decide))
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
  have Z2560 := (m.sepC 49 (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2590 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2605 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2630 := (m.upC 50 0 [54, 58, 34] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2640 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2644 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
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
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2745 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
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
  have Z2834 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2838 := (m.upC 54 0 [52, 50, 22] (by decide))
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
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2908 := (m.upC 55 1 [54, 53, 23] (by decide))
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
  have Z2933 := (m.upC 56 0 [57, 58] (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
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
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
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
  have Z3190 := (m.upC 61 0 [57, 29] (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3192 := (m.upC 61 0 [53, 29] (by decide))
  have Z3193 := (m.upC 61 0 [45, 29] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [60, 63] (by decide))
  have Z3197 := (m.upC 61 1 [60, 53] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3202 := (m.upC 61 1 [63, 45] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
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
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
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
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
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
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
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
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3927 := (m.poolC true [35] [2, 4] 1 0 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4074 := (m.poolC true [13, 35] [2] 1 0 (by decide))
  have Z4078 := (m.poolC true [13, 37] [2] 1 0 (by decide))
  have Z4080 := (m.poolC true [13, 37] [4] 0 1 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4094 := (m.poolC true [13, 47] [2] 1 0 (by decide))
  have Z4099 := (m.poolC true [13, 49] [4] 0 0 (by decide))
  have Z4100 := (m.poolC true [13, 49] [4] 0 1 (by decide))
  have Z4108 := (m.poolC true [13, 52] [4] 0 1 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4132 := (m.poolC true [19, 26] [4] 0 1 (by decide))
  have Z4135 := (m.poolC true [19, 28] [4] 0 0 (by decide))
  have Z4142 := (m.poolC true [19, 35] [2] 1 0 (by decide))
  have Z4146 := (m.poolC true [19, 37] [2] 1 0 (by decide))
  have Z4152 := (m.poolC true [19, 41] [4] 0 1 (by decide))
  have Z4154 := (m.poolC true [19, 42] [2] 1 0 (by decide))
  have Z4156 := (m.poolC true [19, 42] [4] 0 1 (by decide))
  have Z4162 := (m.poolC true [19, 47] [2] 1 0 (by decide))
  have Z4164 := (m.poolC true [19, 47] [4] 0 1 (by decide))
  have Z4167 := (m.poolC true [19, 49] [4] 0 0 (by decide))
  have Z4168 := (m.poolC true [19, 49] [4] 0 1 (by decide))
  have Z4172 := (m.poolC true [19, 50] [4] 0 1 (by decide))
  have Z4176 := (m.poolC true [19, 52] [4] 0 1 (by decide))
  have Z4180 := (m.poolC true [19, 55] [4] 0 1 (by decide))
  have Z4184 := (m.poolC true [19, 59] [4] 0 1 (by decide))
  have Z4195 := (m.poolC true [21, 26] [4] 0 0 (by decide))
  have Z4211 := (m.poolC true [21, 37] [4] 0 0 (by decide))
  have Z4212 := (m.poolC true [21, 37] [4] 0 1 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4244 := (m.poolC true [21, 55] [4] 0 1 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4327 := (m.poolC true [26, 37] [4] 0 0 (by decide))
  have Z4328 := (m.poolC true [26, 37] [4] 0 1 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4347 := (m.poolC true [26, 49] [4] 0 0 (by decide))
  have Z4348 := (m.poolC true [26, 49] [4] 0 1 (by decide))
  have Z4352 := (m.poolC true [26, 50] [4] 0 1 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4360 := (m.poolC true [26, 55] [4] 0 1 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4374 := (m.poolC true [28, 35] [2] 1 0 (by decide))
  have Z4379 := (m.poolC true [28, 37] [4] 0 0 (by decide))
  have Z4380 := (m.poolC true [28, 37] [4] 0 1 (by decide))
  have Z4386 := (m.poolC true [28, 42] [2] 1 0 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4472 := (m.poolC true [35, 37] [4] 0 1 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4476 := (m.poolC true [35, 41] [4] 0 1 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4480 := (m.poolC true [35, 42] [4] 0 1 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4488 := (m.poolC true [35, 47] [4] 0 1 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4502 := (m.poolC true [35, 55] [2] 1 0 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4514 := (m.poolC true [37, 41] [2] 1 0 (by decide))
  have Z4516 := (m.poolC true [37, 41] [4] 0 1 (by decide))
  have Z4518 := (m.poolC true [37, 42] [2] 1 0 (by decide))
  have Z4520 := (m.poolC true [37, 42] [4] 0 1 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4526 := (m.poolC true [37, 47] [2] 1 0 (by decide))
  have Z4528 := (m.poolC true [37, 47] [4] 0 1 (by decide))
  have Z4532 := (m.poolC true [37, 49] [4] 0 1 (by decide))
  have Z4535 := (m.poolC true [37, 50] [4] 0 0 (by decide))
  have Z4537 := (m.poolC true [37, 52] [2] 0 0 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4540 := (m.poolC true [37, 52] [4] 0 1 (by decide))
  have Z4542 := (m.poolC true [37, 55] [2] 1 0 (by decide))
  have Z4543 := (m.poolC true [37, 55] [4] 0 0 (by decide))
  have Z4544 := (m.poolC true [37, 55] [4] 0 1 (by decide))
  have Z4546 := (m.poolC true [37, 59] [2] 1 0 (by decide))
  have Z4547 := (m.poolC true [37, 59] [4] 0 0 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4556 := (m.poolC true [41, 42] [4] 0 1 (by decide))
  have Z4560 := (m.poolC true [41, 44] [4] 0 1 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4567 := (m.poolC true [41, 49] [4] 0 0 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4576 := (m.poolC true [41, 52] [4] 0 1 (by decide))
  have Z4578 := (m.poolC true [41, 55] [2] 1 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4592 := (m.poolC true [42, 44] [4] 0 1 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4596 := (m.poolC true [42, 47] [4] 0 1 (by decide))
  have Z4599 := (m.poolC true [42, 49] [4] 0 0 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4604 := (m.poolC true [42, 50] [4] 0 1 (by decide))
  have Z4608 := (m.poolC true [42, 52] [4] 0 1 (by decide))
  have Z4610 := (m.poolC true [42, 55] [2] 1 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4616 := (m.poolC true [42, 59] [4] 0 1 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4651 := (m.poolC true [47, 49] [4] 0 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [4] 0 1 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4656 := (m.poolC true [47, 50] [4] 0 1 (by decide))
  have Z4662 := (m.poolC true [47, 55] [2] 1 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4674 := (m.poolC true [49, 50] [2] 1 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [4] 0 1 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4680 := (m.poolC true [49, 52] [4] 0 1 (by decide))
  have Z4696 := (m.poolC true [50, 52] [4] 0 1 (by decide))
  have Z4698 := (m.poolC true [50, 55] [2] 1 0 (by decide))
  have Z4700 := (m.poolC true [50, 55] [4] 0 1 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [13, 19, 52] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [13, 35, 52] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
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
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [19, 26, 52] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [19, 28, 49] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [19, 28, 52] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [19, 35, 52] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [19, 37, 52] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [19, 41, 52] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [19, 42, 49] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [19, 42, 52] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [19, 44, 50] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [19, 44, 52] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [19, 47, 52] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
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
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [21, 42, 52] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 52] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 35, 52] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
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
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 52, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [35, 42, 50] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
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
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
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
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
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
  have Z5803 := (m.poolC true [42, 49, 52] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 52] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 52, 55] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 52] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 52, 55] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 52, 55] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z6004 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6064 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6196 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [12, 27] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [12, 34] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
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
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6504 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6536 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6544 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6548 := (m.poolC false [27, 36] [60] 0 1 (by decide))
  have Z6552 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6561 := (m.poolC false [27, 51] [57] 0 0 (by decide))
  have Z6564 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6565 := (m.poolC false [27, 54] [57] 0 0 (by decide))
  have Z6568 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [30, 43] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [30, 51] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6636 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [36, 39] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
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
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 18, 46] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 54] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 18, 46] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [10, 18, 30] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 27, 36] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [10, 46, 54] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [12, 18, 33] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [12, 18, 46] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [12, 20, 51] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 20, 54] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 27, 54] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 20, 46] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 23, 36] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 23, 46] [] 0 0 (by decide))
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
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 54] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 27, 34] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [20, 27, 46] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [20, 27, 54] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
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
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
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
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u99 := negOk (f:=f) (i:=99) (fun eq => h99 ((cell (p:=z) (x:=34) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u12 := (R u76 Z546 76)
  have u16 := (R u80 Z758 80)
  have u79 := (R u96 (R u80 (R u76 Z790 76) 80) 96)
  have u78 := (R u96 (R u80 (R u76 Z796 76) 80) 96)
  have u72 := (R u96 (R u80 (R u76 Z801 76) 80) 96)
  have u112 := (R u96 (R u80 (R u76 Z803 76) 80) 96)
  have u18 := (R u82 Z864 82)
  have u26 := (R u90 Z1288 90)
  have u92 := (R u96 (R u90 (R u76 Z1432 76) 90) 96)
  have u32 := (R u96 Z1606 96)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u122 := (R u126 (R u121 (R u90 Z2998 90) 121) 126)
  have u61 := (R u63 (R u62 (R u57 Z3125 57) 62) 63)
  have good : Claims4 f s19130 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R Z5135 u84 84),(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R (R Z1471 u31 31) u61 61),(R Z5840 u112 112),(R (R Z1471 u31 31) u61 61),(R (R Z1471 u31 31) u61 61)⟩,⟨Z2694,(R (R (R (R Z7752 u28 28) u52 52) u92 92) u99 99),Z2694,Z2694⟩,Z3787⟩,⟨⟨(R (R Z294 u72 72) u78 78),Z5274,(R (R Z294 u72 72) u78 78),(R (R Z294 u72 72) u78 78)⟩,⟨(R Z1865 u99 99),(R (R Z6552 u28 28) u92 92),(R Z1865 u99 99),(R Z1865 u99 99)⟩,Z2881,(R Z4184 u84 84)⟩,⟨⟨Z605,(R Z5545 u93 93),Z605,Z605⟩,⟨Z2157,Z6874,Z2157,Z2157⟩,(R (R Z3092 u52 52) u64 64),Z4578⟩,⟨⟨Z1078,(R (R Z5717 u38 38) u102 102),Z1078,Z1078⟩,⟨(R u62 Z2360 62),(R (R Z7358 u28 28) u92 92),(R u62 Z2360 62),(R u62 Z2360 62)⟩,Z3452,(R (R Z4973 u78 78) u93 93)⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z5163 u84 84),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u65 Z1692 65),Z6020,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2735,(R Z7798 u99 99),Z2735,Z2735⟩,Z3837⟩,⟨⟨(R u7 Z338 7),Z5310,(R u7 Z338 7),(R u7 Z338 7)⟩,⟨Z1977,(R Z6652 u99 99),Z1977,Z1977⟩,Z2923,Z4356⟩,⟨⟨(R u82 (R u65 Z843 65) 82),(R Z5574 u93 93),(R u82 (R u65 Z843 65) 82),(R u82 (R u65 Z843 65) 82)⟩,⟨Z2212,(R (R Z6997 u28 28) u92 92),Z2212,Z2212⟩,(R u62 Z3193 62),Z4636⟩,⟨⟨(R u7 Z1141 7),(R (R Z5740 u38 38) u102 102),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R (R Z2453 u79 79) u127 127),(R (R Z7591 u28 28) u92 92),(R (R Z2453 u79 79) u127 127),(R (R Z2453 u79 79) u127 127)⟩,Z3545,(R (R (R Z5007 u38 38) u78 78) u102 102)⟩⟩,⟨⟨⟨(R u65 Z68 65),Z5219,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1754,Z6272,Z1754,Z1754⟩,(R u62 Z2790 62),Z3878⟩,⟨⟨(R u65 Z431 65),(R (R Z5460 u38 38) u102 102),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u71 Z2023 71),(R (R Z6808 u28 28) u92 92),(R u71 Z2023 71),(R u71 Z2023 71)⟩,(R u121 Z2955 121),(R Z4486 u112 112)⟩,⟨⟨Z926,Z5668,Z926,Z926⟩,⟨Z2254,Z7147,Z2254,Z2254⟩,Z3318,Z4702⟩,⟨⟨(R Z1203 u32 32),(R Z5770 u112 112),(R Z1203 u32 32),(R Z1203 u32 32)⟩,⟨(R u121 Z2547 121),(R (R Z7649 u28 28) u92 92),(R u121 Z2547 121),(R u121 Z2547 121)⟩,Z3645,(R Z5027 u78 78)⟩⟩,⟨⟨⟨Z164,Z5255,Z164,Z164⟩,⟨Z1822,Z6476,Z1822,Z1822⟩,(R u63 Z2843 63),(R Z4108 u78 78)⟩,⟨⟨Z519,(R (R (R Z5521 u38 38) u93 93) u102 102),Z519,Z519⟩,⟨Z2083,(R (R (R Z6841 u28 28) u92 92) u99 99),Z2083,Z2083⟩,(R u57 Z3021 57),(R (R Z4539 u38 38) u102 102)⟩,⟨⟨(R (R (R Z994 u18 18) u28 28) u52 52),(R Z5690 u112 112),(R (R (R Z994 u18 18) u28 28) u52 52),(R (R (R Z994 u18 18) u28 28) u52 52)⟩,⟨(R Z2319 u61 61),(R (R (R Z7255 u28 28) u52 52) u92 92),(R Z2319 u61 61),(R Z2319 u61 61)⟩,Z3375,(R (R Z4930 u78 78) u112 112)⟩,⟨⟨(R (R (R (R u90 Z1337 90) u92 92) u94 94) u122 122),(R Z5799 u112 112),(R (R (R (R u90 Z1337 90) u92 92) u94 94) u122 122),(R (R (R (R u90 Z1337 90) u92 92) u94 94) u122 122)⟩,⟨Z2613,(R (R (R Z7736 u28 28) u31 31) u92 92),Z2613,Z2613⟩,Z3722,(R Z5064 u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R (R (R Z5142 u38 38) u84 84) u102 102),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u62 Z1510 62),(R Z5845 u112 112),(R u62 Z1510 62),(R u62 Z1510 62)⟩,⟨Z2700,(R (R Z7756 u28 28) u92 92),Z2700,Z2700⟩,Z3803⟩,⟨⟨(R u7 Z306 7),Z5280,(R u7 Z306 7),(R u7 Z306 7)⟩,⟨(R Z1869 u99 99),(R (R Z6565 u28 28) u92 92),(R Z1869 u99 99),(R Z1869 u99 99)⟩,(R (R Z2904 u52 52) u64 64),Z4231⟩,⟨⟨(R (R (R Z646 u78 78) u79 79) u93 93),(R Z5551 u93 93),(R (R (R Z646 u78 78) u79 79) u93 93),(R (R (R Z646 u78 78) u79 79) u93 93)⟩,⟨Z2175,Z6880,Z2175,Z2175⟩,Z3105,Z4592⟩,⟨⟨(R Z1101 u18 18),(R (R Z5723 u38 38) u102 102),(R Z1101 u18 18),(R Z1101 u18 18)⟩,⟨(R (R (R Z2396 u78 78) u102 102) u112 112),(R (R Z7568 u28 28) u92 92),(R (R (R Z2396 u78 78) u102 102) u112 112),(R (R (R Z2396 u78 78) u102 102) u112 112)⟩,Z3505,(R (R (R Z4991 u38 38) u78 78) u102 102)⟩⟩,⟨⟨⟨Z35,(R (R Z5173 u84 84) u112 112),Z35,Z35⟩,⟨(R u65 Z1704 65),(R Z6068 u31 31),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2764,(R Z7810 u52 52),Z2764,Z2764⟩,Z3860⟩,⟨⟨Z387,(R Z5427 u93 93),Z387,Z387⟩,⟨(R u7 Z1987 7),Z6718,(R u7 Z1987 7),(R u7 Z1987 7)⟩,Z2927,(R Z4374 u93 93)⟩,⟨⟨(R u65 Z851 65),(R Z5582 u93 93),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z2238,(R (R Z7097 u28 28) u92 92),Z2238,Z2238⟩,(R u126 Z3201 126),(R Z4654 u112 112)⟩,⟨⟨(R u71 Z1161 71),(R (R Z5745 u38 38) u102 102),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R (R Z2478 u16 16) u64 64),(R (R (R Z7595 u28 28) u52 52) u92 92),(R (R Z2478 u16 16) u64 64),(R (R Z2478 u16 16) u64 64)⟩,Z3574,(R Z5012 u78 78)⟩⟩,⟨⟨⟨Z88,(R Z5226 u93 93),Z88,Z88⟩,⟨Z1762,(R (R Z6412 u28 28) u92 92),Z1762,Z1762⟩,(R u126 Z2809 126),Z3882⟩,⟨⟨(R (R Z461 u12 12) u26 26),Z5468,(R (R Z461 u12 12) u26 26),(R (R Z461 u12 12) u26 26)⟩,⟨Z2047,Z6813,Z2047,Z2047⟩,(R u121 Z2959 121),Z4502⟩,⟨⟨Z941,(R Z5673 u112 112),Z941,Z941⟩,⟨Z2276,Z7164,Z2276,Z2276⟩,Z3326,(R (R Z4909 u78 78) u84 84)⟩,⟨⟨(R u96 Z1210 96),Z5775,(R u96 Z1210 96),(R u96 Z1210 96)⟩,⟨Z2560,(R (R Z7689 u28 28) u92 92),Z2560,Z2560⟩,Z3661,(R Z5034 u78 78)⟩⟩,⟨⟨⟨Z194,(R (R (R Z5261 u38 38) u102 102) u112 112),Z194,Z194⟩,⟨Z1829,(R (R Z6493 u28 28) u92 92),Z1829,Z1829⟩,Z2855,(R Z4142 u84 84)⟩,⟨⟨(R Z545 u79 79),(R Z5529 u93 93),(R Z545 u79 79),(R Z545 u79 79)⟩,⟨(R u121 Z2112 121),(R (R Z6845 u28 28) u92 92),(R u121 Z2112 121),(R u121 Z2112 121)⟩,(R u63 (R u57 Z3031 57) 63),(R (R Z4544 u38 38) u102 102)⟩,⟨⟨Z1038,Z5698,Z1038,Z1038⟩,⟨Z2330,Z7287,Z2330,Z2330⟩,Z3385,(R Z4934 u78 78)⟩,⟨⟨(R (R Z1364 u28 28) u31 31),Z5805,(R (R Z1364 u28 28) u31 31),(R (R Z1364 u28 28) u31 31)⟩,⟨(R Z2635 u52 52),(R (R (R Z7740 u28 28) u31 31) u92 92),(R Z2635 u52 52),(R Z2635 u52 52)⟩,Z3756,(R Z5096 u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z5148 u84 84),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u96 (R u80 Z1640 80) 96),Z5863,(R u96 (R u80 Z1640 80) 96),(R u96 (R u80 Z1640 80) 96)⟩,⟨Z2709,(R (R (R Z7761 u28 28) u52 52) u92 92),Z2709,Z2709⟩,Z3825⟩,⟨⟨(R u71 Z325 71),Z5287,(R u71 Z325 71),(R u71 Z325 71)⟩,⟨Z1897,(R Z6580 u31 31),Z1897,Z1897⟩,Z2912,Z4322⟩,⟨⟨Z658,(R (R Z5559 u93 93) u112 112),Z658,Z658⟩,⟨(R Z2186 u122 122),Z6960,(R Z2186 u122 122),(R Z2186 u122 122)⟩,(R (R Z3120 u92 92) u122 122),Z4602⟩,⟨⟨(R u82 Z1114 82),(R (R Z5730 u38 38) u102 102),(R u82 Z1114 82),(R u82 Z1114 82)⟩,⟨(R u63 Z2407 63),(R Z7581 u99 99),(R u63 Z2407 63),(R u63 Z2407 63)⟩,Z3515,(R Z4996 u78 78)⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z5181 u84 84),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1726,(R Z6200 u31 31),Z1726,Z1726⟩,⟨Z2770,(R Z7827 u99 99),Z2770,Z2770⟩,Z3864⟩,⟨⟨(R u65 Z415 65),(R Z5447 u112 112),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u7 Z1995 7),(R Z6741 u99 99),(R u7 Z1995 7),(R u7 Z1995 7)⟩,(R u57 Z2933 57),(R Z4391 u93 93)⟩,⟨⟨(R u90 (R u82 Z895 82) 90),(R (R (R Z5656 u38 38) u102 102) u112 112),(R u90 (R u82 Z895 82) 90),(R u90 (R u82 Z895 82) 90)⟩,⟨Z2242,(R Z7121 u99 99),Z2242,Z2242⟩,(R (R u63 (R Z3232 u61 61) 63) u64 64),(R Z4668 u112 112)⟩,⟨⟨(R u71 Z1169 71),(R Z5754 u112 112),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R u57 Z2512 57),(R (R Z7603 u31 31) u52 52),(R u57 Z2512 57),(R u57 Z2512 57)⟩,Z3591,(R Z5016 u78 78)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R Z5232 u93 93),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z1779,Z6428,Z1779,Z1779⟩,Z2826,(R Z4064 u78 78)⟩,⟨⟨(R u76 Z470 76),Z5475,(R u76 Z470 76),(R u76 Z470 76)⟩,⟨(R Z2054 u38 38),(R (R Z6819 u28 28) u92 92),(R Z2054 u38 38),(R Z2054 u38 38)⟩,(R u121 Z2963 121),(R (R Z4518 u38 38) u102 102)⟩,⟨⟨Z961,Z5677,Z961,Z961⟩,⟨(R u76 Z2283 76),(R Z7218 u31 31),(R u76 Z2283 76),(R u76 Z2283 76)⟩,Z3339,(R (R (R Z4914 u78 78) u84 84) u112 112)⟩,⟨⟨(R (R Z1231 u72 72) u84 84),Z5783,(R (R Z1231 u72 72) u84 84),(R (R Z1231 u72 72) u84 84)⟩,⟨(R (R Z2586 u18 18) u52 52),(R (R Z7693 u28 28) u92 92),(R (R Z2586 u18 18) u52 52),(R (R Z2586 u18 18) u52 52)⟩,Z3691,(R (R Z5039 u78 78) u112 112)⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),(R (R Z5265 u38 38) u102 102),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨Z1855,(R Z6508 u99 99),Z1855,Z1855⟩,Z2864,(R Z4156 u84 84)⟩,⟨⟨(R u80 (R u76 Z577 76) 80),(R (R (R (R Z5535 u38 38) u93 93) u102 102) u112 112),(R u80 (R u76 Z577 76) 80),(R u80 (R u76 Z577 76) 80)⟩,⟨(R u121 Z2121 121),Z6857,(R u121 Z2121 121),(R u121 Z2121 121)⟩,(R u121 Z3046 121),Z4554⟩,⟨⟨Z1053,(R (R Z5708 u38 38) u102 102),Z1053,Z1053⟩,⟨Z2344,(R Z7325 u99 99),Z2344,Z2344⟩,Z3413,(R (R (R Z4955 u38 38) u78 78) u102 102)⟩,⟨⟨(R Z1388 u92 92),(R Z5817 u112 112),(R Z1388 u92 92),(R Z1388 u92 92)⟩,⟨Z2646,(R (R Z7744 u28 28) u92 92),Z2646,Z2646⟩,Z3763,(R (R Z5109 u84 84) u93 93)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R Z5155 u84 84),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1659,(R Z6004 u99 99),Z1659,Z1659⟩,⟨(R Z2717 u84 84),(R (R Z7765 u28 28) u92 92),(R Z2717 u84 84),(R Z2717 u84 84)⟩,Z3829⟩,⟨⟨(R u71 Z332 71),(R Z5296 u112 112),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R Z1920 u102 102),(R (R Z6596 u31 31) u52 52),(R Z1920 u102 102),(R Z1920 u102 102)⟩,Z2917,Z4334⟩,⟨⟨(R u7 Z723 7),(R Z5564 u93 93),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z2198,Z6987,Z2198,Z2198⟩,(R u126 (R u121 Z3156 121) 126),Z4614⟩,⟨⟨Z1129,(R (R (R Z5735 u38 38) u102 102) u112 112),Z1129,Z1129⟩,⟨(R (R Z2449 u79 79) u112 112),Z7587,(R (R Z2449 u79 79) u112 112),(R (R Z2449 u79 79) u112 112)⟩,Z3525,(R (R (R Z5003 u38 38) u78 78) u102 102)⟩⟩,⟨⟨⟨(R u82 (R u65 Z64 65) 82),(R (R Z5211 u38 38) u102 102),(R u82 (R u65 Z64 65) 82),(R u82 (R u65 Z64 65) 82)⟩,⟨Z1741,Z6244,Z1741,Z1741⟩,⟨(R u62 Z2777 62),(R Z7846 u52 52),(R u62 Z2777 62),(R u62 Z2777 62)⟩,Z3874⟩,⟨⟨(R u65 Z424 65),Z5452,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u71 Z2012 71),Z6766,(R u71 Z2012 71),(R u71 Z2012 71)⟩,(R u57 Z2946 57),Z4474⟩,⟨⟨(R u90 (R u82 Z910 82) 90),(R (R Z5661 u38 38) u102 102),(R u90 (R u82 Z910 82) 90),(R u90 (R u82 Z910 82) 90)⟩,⟨Z2247,(R (R Z7132 u28 28) u92 92),Z2247,Z2247⟩,(R u126 Z3301 126),Z4680⟩,⟨⟨(R u71 Z1175 71),Z5758,(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R u121 Z2538 121),(R (R Z7644 u28 28) u92 92),(R u121 Z2538 121),(R u121 Z2538 121)⟩,Z3633,(R Z5021 u78 78)⟩⟩,⟨⟨⟨Z141,Z5249,Z141,Z141⟩,⟨Z1791,(R (R Z6456 u28 28) u92 92),Z1791,Z1791⟩,(R u63 Z2834 63),(R Z4092 u78 78)⟩,⟨⟨Z493,Z5482,Z493,Z493⟩,⟨(R (R Z2079 u72 72) u102 102),(R Z6832 u99 99),(R (R Z2079 u72 72) u102 102),(R (R Z2079 u72 72) u102 102)⟩,(R u62 (R u57 Z2971 57) 62),(R (R (R Z4528 u38 38) u102 102) u112 112)⟩,⟨⟨(R Z968 u84 84),Z5685,(R Z968 u84 84),(R Z968 u84 84)⟩,⟨Z2295,(R (R Z7251 u28 28) u92 92),Z2295,Z2295⟩,Z3355,(R Z4922 u78 78)⟩,⟨⟨(R u121 (R u90 Z1271 90) 121),Z5792,(R u121 (R u90 Z1271 90) 121),(R u121 (R u90 Z1271 90) 121)⟩,⟨(R u82 Z2599 82),Z7708,(R u82 Z2599 82),(R u82 Z2599 82)⟩,Z3710,(R (R Z5059 u84 84) u93 93)⟩⟩,⟨⟨⟨(R u71 (R u65 Z233 65) 71),(R Z5270 u112 112),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨Z1860,Z6532,Z1860,Z1860⟩,(R Z2875 u127 127),(R Z4168 u84 84)⟩,⟨⟨(R u80 (R u76 Z585 76) 80),(R (R (R Z5539 u38 38) u93 93) u102 102),(R u80 (R u76 Z585 76) 80),(R u80 (R u76 Z585 76) 80)⟩,⟨(R u121 Z2128 121),Z6862,(R u121 Z2128 121),(R u121 Z2128 121)⟩,(R u121 Z3059 121),(R Z4564 u112 112)⟩,⟨⟨(R Z1073 u93 93),(R (R Z5712 u38 38) u102 102),(R Z1073 u93 93),(R Z1073 u93 93)⟩,⟨Z2348,Z7342,Z2348,Z2348⟩,Z3425,(R (R (R (R Z4968 u38 38) u78 78) u93 93) u102 102)⟩,⟨⟨(R Z1392 u92 92),Z5829,(R Z1392 u92 92),(R Z1392 u92 92)⟩,⟨(R Z2663 u99 99),(R (R (R Z7748 u28 28) u92 92) u99 99),(R Z2663 u99 99),(R Z2663 u99 99)⟩,Z3780,(R Z5128 u84 84)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z5136 u84 84),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R Z1472 u61 61),(R Z5841 u112 112),(R Z1472 u61 61),(R Z1472 u61 61)⟩,⟨Z2695,(R (R (R Z7753 u28 28) u92 92) u99 99),Z2695,Z2695⟩,Z3789⟩,⟨⟨(R (R (R Z295 u72 72) u78 78) u102 102),Z5275,(R (R (R Z295 u72 72) u78 78) u102 102),(R (R (R Z295 u72 72) u78 78) u102 102)⟩,⟨(R Z1866 u99 99),(R (R Z6560 u28 28) u92 92),(R Z1866 u99 99),(R Z1866 u99 99)⟩,Z2888,Z4195⟩,⟨⟨Z609,(R Z5546 u93 93),Z609,Z609⟩,⟨Z2159,(R Z6876 u52 52),Z2159,Z2159⟩,(R (R (R Z3093 u28 28) u52 52) u64 64),Z4582⟩,⟨⟨Z1079,(R (R (R Z5718 u38 38) u102 102) u112 112),Z1079,Z1079⟩,⟨(R u62 Z2364 62),(R (R (R Z7360 u28 28) u52 52) u92 92),(R u62 Z2364 62),(R u62 Z2364 62)⟩,Z3498,(R (R Z4975 u78 78) u93 93)⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z5167 u84 84),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u65 Z1694 65),Z6056,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R Z2741 u61 61),(R Z7799 u99 99),(R Z2741 u61 61),(R Z2741 u61 61)⟩,Z3854⟩,⟨⟨(R u7 Z340 7),(R Z5419 u93 93),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R u7 Z1981 7),Z6656,(R u7 Z1981 7),(R u7 Z1981 7)⟩,Z2924,Z4360⟩,⟨⟨(R u82 (R u65 Z845 65) 82),(R Z5577 u93 93),(R u82 (R u65 Z845 65) 82),(R u82 (R u65 Z845 65) 82)⟩,⟨Z2221,(R (R (R Z6999 u28 28) u52 52) u92 92),Z2221,Z2221⟩,(R (R u62 (R Z3194 u61 61) 62) u64 64),(R Z4650 u112 112)⟩,⟨⟨(R u7 Z1145 7),(R (R Z5741 u38 38) u102 102),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨Z2459,(R (R Z7592 u28 28) u92 92),Z2459,Z2459⟩,Z3547,(R (R (R Z5008 u38 38) u78 78) u102 102)⟩⟩,⟨⟨⟨(R u82 (R u65 Z69 65) 82),Z5220,(R u82 (R u65 Z69 65) 82),(R u82 (R u65 Z69 65) 82)⟩,⟨(R Z1759 u102 102),Z6292,(R Z1759 u102 102),(R Z1759 u102 102)⟩,(R u126 Z2800 126),Z3879⟩,⟨⟨Z436,(R (R Z5461 u38 38) u102 102),Z436,Z436⟩,⟨(R Z2024 u99 99),Z6810,(R Z2024 u99 99),(R Z2024 u99 99)⟩,(R u121 Z2956 121),(R Z4488 u112 112)⟩,⟨⟨Z932,Z5669,Z932,Z932⟩,⟨Z2256,(R Z7153 u99 99),Z2256,Z2256⟩,Z3319,Z4704⟩,⟨⟨Z1205,(R Z5771 u112 112),Z1205,Z1205⟩,⟨(R u121 Z2548 121),(R (R (R Z7650 u28 28) u52 52) u92 92),(R u121 Z2548 121),(R u121 Z2548 121)⟩,Z3647,(R Z5030 u78 78)⟩⟩,⟨⟨⟨(R Z166 u12 12),Z5256,(R Z166 u12 12),(R Z166 u12 12)⟩,⟨Z1823,Z6484,Z1823,Z1823⟩,Z2848,(R Z4116 u78 78)⟩,⟨⟨(R u76 Z522 76),(R (R Z5525 u93 93) u112 112),(R u76 Z522 76),(R u76 Z522 76)⟩,⟨(R u57 Z2086 57),(R (R Z6842 u28 28) u92 92),(R u57 Z2086 57),(R u57 Z2086 57)⟩,(R u57 Z3022 57),(R (R Z4540 u38 38) u102 102)⟩,⟨⟨(R (R (R Z996 u18 18) u28 28) u52 52),(R Z5691 u112 112),(R (R (R Z996 u18 18) u28 28) u52 52),(R (R (R Z996 u18 18) u28 28) u52 52)⟩,⟨(R Z2320 u61 61),(R (R Z7256 u28 28) u92 92),(R Z2320 u61 61),(R Z2320 u61 61)⟩,Z3380,(R Z4931 u78 78)⟩,⟨⟨Z1341,(R Z5800 u112 112),Z1341,Z1341⟩,⟨Z2630,(R (R (R Z7737 u28 28) u31 31) u92 92),Z2630,Z2630⟩,Z3733,(R (R Z5066 u84 84) u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R (R (R Z5144 u38 38) u84 84) u102 102),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u62 Z1520 62),(R Z5847 u112 112),(R u62 Z1520 62),(R u62 Z1520 62)⟩,⟨Z2703,(R (R (R Z7757 u28 28) u52 52) u92 92),Z2703,Z2703⟩,Z3805⟩,⟨⟨(R u7 Z314 7),Z5281,(R u7 Z314 7),(R u7 Z314 7)⟩,⟨Z1871,(R (R Z6568 u28 28) u92 92),Z1871,Z1871⟩,Z2908,Z4239⟩,⟨⟨(R (R (R Z649 u78 78) u79 79) u93 93),(R Z5553 u93 93),(R (R (R Z649 u78 78) u79 79) u93 93),(R (R (R Z649 u78 78) u79 79) u93 93)⟩,⟨Z2177,(R Z6881 u52 52),Z2177,Z2177⟩,Z3114,(R Z4594 u112 112)⟩,⟨⟨(R u82 Z1103 82),(R (R (R Z5725 u38 38) u102 102) u112 112),(R u82 Z1103 82),(R u82 Z1103 82)⟩,⟨Z2401,Z7575,Z2401,Z2401⟩,Z3506,(R Z4992 u78 78)⟩⟩,⟨⟨⟨(R u1 Z36 1),(R (R Z5174 u84 84) u112 112),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R Z1706 u99 99),Z6188,(R Z1706 u99 99),(R Z1706 u99 99)⟩,⟨Z2766,(R Z7813 u52 52),Z2766,Z2766⟩,Z3861⟩,⟨⟨(R u1 Z389 1),(R Z5428 u93 93),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u7 Z1990 7),(R (R Z6721 u28 28) u92 92),(R u7 Z1990 7),(R u7 Z1990 7)⟩,Z2928,(R (R (R Z4379 u38 38) u93 93) u102 102)⟩,⟨⟨(R u65 Z853 65),(R (R Z5653 u38 38) u102 102),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R Z2239 u99 99),(R Z7100 u99 99),(R Z2239 u99 99),(R Z2239 u99 99)⟩,(R u126 Z3202 126),(R Z4656 u112 112)⟩,⟨⟨(R u71 Z1163 71),(R (R Z5747 u38 38) u102 102),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R (R Z2480 u16 16) u64 64),(R (R Z7596 u28 28) u92 92),(R (R Z2480 u16 16) u64 64),(R (R Z2480 u16 16) u64 64)⟩,Z3575,(R Z5013 u78 78)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R Z5227 u93 93),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R Z1763 u102 102),(R Z6416 u31 31),(R Z1763 u102 102),(R Z1763 u102 102)⟩,(R u126 Z2813 126),Z3883⟩,⟨⟨(R Z462 u12 12),Z5469,(R Z462 u12 12),(R Z462 u12 12)⟩,⟨Z2050,Z6814,Z2050,Z2050⟩,(R u121 Z2960 121),Z4506⟩,⟨⟨Z943,Z5674,Z943,Z943⟩,⟨(R u76 Z2277 76),(R Z7165 u52 52),(R u76 Z2277 76),(R u76 Z2277 76)⟩,Z3328,(R (R (R (R Z4910 u38 38) u78 78) u84 84) u102 102)⟩,⟨⟨Z1212,Z5777,Z1212,Z1212⟩,⟨(R Z2581 u52 52),(R (R (R Z7690 u28 28) u92 92) u99 99),(R Z2581 u52 52),(R Z2581 u52 52)⟩,Z3663,(R (R Z5036 u78 78) u112 112)⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R (R Z5262 u38 38) u102 102),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨Z1831,(R (R Z6496 u28 28) u92 92),Z1831,Z1831⟩,Z2857,(R (R (R Z4146 u38 38) u84 84) u102 102)⟩,⟨⟨(R u80 (R u76 Z573 76) 80),(R (R (R Z5532 u38 38) u93 93) u102 102),(R u80 (R u76 Z573 76) 80),(R u80 (R u76 Z573 76) 80)⟩,⟨(R u121 Z2115 121),(R (R (R Z6846 u28 28) u52 52) u92 92),(R u121 Z2115 121),(R u121 Z2115 121)⟩,(R u57 Z3032 57),(R (R Z4546 u38 38) u102 102)⟩,⟨⟨Z1046,Z5699,Z1046,Z1046⟩,⟨Z2332,Z7291,Z2332,Z2332⟩,Z3388,(R Z4935 u78 78)⟩,⟨⟨(R Z1365 u28 28),Z5807,(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨Z2640,(R (R (R Z7741 u28 28) u92 92) u99 99),Z2640,Z2640⟩,Z3759,(R Z5098 u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R Z5150 u84 84) u112 112),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u96 (R u80 Z1642 80) 96),Z5869,(R u96 (R u80 Z1642 80) 96),(R u96 (R u80 Z1642 80) 96)⟩,⟨(R Z2714 u84 84),(R (R Z7762 u28 28) u92 92),(R Z2714 u84 84),(R Z2714 u84 84)⟩,Z3826⟩,⟨⟨(R u71 Z326 71),(R Z5292 u112 112),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨Z1909,(R Z6584 u31 31),Z1909,Z1909⟩,Z2913,(R (R Z4327 u38 38) u102 102)⟩,⟨⟨Z677,(R Z5560 u93 93),Z677,Z677⟩,⟨(R Z2187 u122 122),(R (R Z6961 u28 28) u92 92),(R Z2187 u122 122),(R Z2187 u122 122)⟩,(R (R Z3121 u92 92) u122 122),Z4604⟩,⟨⟨(R u82 Z1115 82),(R (R (R Z5732 u38 38) u102 102) u112 112),(R u82 Z1115 82),(R u82 Z1115 82)⟩,⟨(R u63 Z2411 63),Z7582,(R u63 Z2411 63),(R u63 Z2411 63)⟩,Z3517,(R Z4998 u78 78)⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z5190 u84 84),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1732,Z6212,Z1732,Z1732⟩,⟨Z2771,(R (R Z7828 u52 52) u99 99),Z2771,Z2771⟩,Z3866⟩,⟨⟨(R u65 Z418 65),Z5448,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u7 Z1996 7),Z6751,(R u7 Z1996 7),(R u7 Z1996 7)⟩,(R u57 Z2939 57),(R Z4392 u93 93)⟩,⟨⟨(R u90 (R u82 Z899 82) 90),(R (R Z5657 u38 38) u102 102),(R u90 (R u82 Z899 82) 90),(R u90 (R u82 Z899 82) 90)⟩,⟨Z2243,(R (R (R Z7128 u28 28) u31 31) u92 92),Z2243,Z2243⟩,(R (R u63 (R (R Z3233 u31 31) u61 61) 63) u64 64),Z4674⟩,⟨⟨(R u71 Z1171 71),Z5755,(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R u57 Z2515 57),(R Z7604 u31 31),(R u57 Z2515 57),(R u57 Z2515 57)⟩,Z3596,(R Z5017 u78 78)⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R Z5233 u93 93),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z1787,Z6432,Z1787,Z1787⟩,(R u63 Z2827 63),(R Z4074 u78 78)⟩,⟨⟨(R u90 (R u76 Z480 76) 90),Z5477,(R u90 (R u76 Z480 76) 90),(R u90 (R u76 Z480 76) 90)⟩,⟨Z2055,Z6821,Z2055,Z2055⟩,(R (R u121 Z2964 121) u122 122),(R (R Z4520 u38 38) u102 102)⟩,⟨⟨(R Z964 u84 84),Z5678,(R Z964 u84 84),(R Z964 u84 84)⟩,⟨(R u76 Z2284 76),(R (R Z7238 u28 28) u92 92),(R u76 Z2284 76),(R u76 Z2284 76)⟩,Z3351,(R (R Z4915 u78 78) u84 84)⟩,⟨⟨(R u57 Z1248 57),Z5784,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2589,(R (R Z7694 u28 28) u92 92),Z2589,Z2589⟩,Z3696,(R (R Z5040 u78 78) u112 112)⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),(R (R Z5266 u38 38) u102 102),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨Z1856,Z6512,Z1856,Z1856⟩,(R Z2872 u127 127),(R (R Z4162 u84 84) u112 112)⟩,⟨⟨(R u80 (R u76 Z579 76) 80),(R (R (R Z5536 u38 38) u93 93) u102 102),(R u80 (R u76 Z579 76) 80),(R u80 (R u76 Z579 76) 80)⟩,⟨(R u121 Z2123 121),Z6858,(R u121 Z2123 121),(R u121 Z2123 121)⟩,(R u121 Z3047 121),Z4556⟩,⟨⟨Z1056,(R (R Z5709 u38 38) u102 102),Z1056,Z1056⟩,⟨Z2345,Z7329,Z2345,Z2345⟩,Z3415,(R Z4958 u78 78)⟩,⟨⟨(R Z1389 u92 92),(R Z5819 u112 112),(R Z1389 u92 92),(R Z1389 u92 92)⟩,⟨(R Z2660 u99 99),(R (R Z7745 u28 28) u92 92),(R Z2660 u99 99),(R Z2660 u99 99)⟩,Z3775,(R (R Z5111 u84 84) u93 93)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R (R Z5158 u84 84) u112 112),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u1 Z1663 1),Z6008,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R Z2718 u84 84),(R (R (R Z7766 u28 28) u52 52) u92 92),(R Z2718 u84 84),(R Z2718 u84 84)⟩,Z3830⟩,⟨⟨(R (R (R u71 Z333 71) u72 72) u79 79),Z5303,(R (R (R u71 Z333 71) u72 72) u79 79),(R (R (R u71 Z333 71) u72 72) u79 79)⟩,⟨(R Z1921 u102 102),(R Z6600 u31 31),(R Z1921 u102 102),(R Z1921 u102 102)⟩,Z2920,Z4347⟩,⟨⟨Z811,(R (R Z5570 u93 93) u112 112),Z811,Z811⟩,⟨Z2202,(R (R (R Z6992 u28 28) u31 31) u92 92),Z2202,Z2202⟩,(R u62 Z3190 62),Z4616⟩,⟨⟨(R u7 Z1132 7),(R (R (R Z5736 u38 38) u102 102) u112 112),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R (R (R Z2450 u79 79) u112 112) u127 127),(R (R (R Z7588 u28 28) u31 31) u92 92),(R (R (R Z2450 u79 79) u112 112) u127 127),(R (R (R Z2450 u79 79) u112 112) u127 127)⟩,Z3528,(R (R (R Z5004 u38 38) u78 78) u102 102)⟩⟩,⟨⟨⟨(R u65 Z65 65),Z5212,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1746,Z6248,Z1746,Z1746⟩,(R u62 Z2781 62),Z3875⟩,⟨⟨(R u65 Z427 65),(R (R Z5456 u38 38) u102 102),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u71 Z2013 71),(R (R Z6769 u28 28) u92 92),(R u71 Z2013 71),(R u71 Z2013 71)⟩,(R u57 Z2947 57),Z4476⟩,⟨⟨(R (R u82 Z913 82) u84 84),Z5663,(R (R u82 Z913 82) u84 84),(R (R u82 Z913 82) u84 84)⟩,⟨Z2248,(R (R (R Z7135 u28 28) u52 52) u92 92),Z2248,Z2248⟩,(R u126 (R u96 Z3303 96) 126),Z4696⟩,⟨⟨Z1182,Z5759,Z1182,Z1182⟩,⟨(R u121 Z2541 121),(R (R (R Z7645 u28 28) u92 92) u99 99),(R u121 Z2541 121),(R u121 Z2541 121)⟩,Z3641,(R (R Z5022 u78 78) u112 112)⟩⟩,⟨⟨⟨Z160,(R Z5251 u112 112),Z160,Z160⟩,⟨Z1818,(R Z6460 u31 31),Z1818,Z1818⟩,(R u63 Z2836 63),(R (R Z4094 u78 78) u112 112)⟩,⟨⟨(R Z514 u12 12),(R Z5488 u112 112),(R Z514 u12 12),(R Z514 u12 12)⟩,⟨(R (R (R Z2080 u72 72) u102 102) u112 112),Z6838,(R (R (R Z2080 u72 72) u102 102) u112 112),(R (R (R Z2080 u72 72) u102 102) u112 112)⟩,Z3018,(R (R Z4532 u38 38) u102 102)⟩,⟨⟨Z969,(R Z5687 u112 112),Z969,Z969⟩,⟨Z2310,(R (R Z7252 u28 28) u92 92),Z2310,Z2310⟩,Z3357,(R (R (R Z4926 u38 38) u78 78) u102 102)⟩,⟨⟨(R u121 Z1276 121),Z5794,(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R u82 Z2602 82),(R (R (R Z7733 u28 28) u31 31) u92 92),(R u82 Z2602 82),(R u82 Z2602 82)⟩,Z3712,(R Z5061 u84 84)⟩⟩,⟨⟨⟨Z268,Z5271,Z268,Z268⟩,⟨Z1861,(R (R (R Z6536 u28 28) u31 31) u92 92),Z1861,Z1861⟩,(R Z2876 u127 127),(R Z4172 u84 84)⟩,⟨⟨(R u80 (R u76 Z590 76) 80),(R (R (R Z5540 u38 38) u93 93) u102 102),(R u80 (R u76 Z590 76) 80),(R u80 (R u76 Z590 76) 80)⟩,⟨Z2131,(R Z6864 u99 99),Z2131,Z2131⟩,(R u121 Z3060 121),Z4567⟩,⟨⟨(R Z1074 u93 93),(R (R Z5713 u38 38) u102 102),(R Z1074 u93 93),(R Z1074 u93 93)⟩,⟨(R u62 Z2351 62),(R (R (R Z7353 u28 28) u31 31) u92 92),(R u62 Z2351 62),(R u62 Z2351 62)⟩,Z3427,(R (R Z4969 u78 78) u93 93)⟩,⟨⟨Z1452,Z5832,Z1452,Z1452⟩,⟨(R Z2664 u99 99),(R (R (R Z7749 u28 28) u92 92) u99 99),(R Z2664 u99 99),(R Z2664 u99 99)⟩,Z3782,(R Z5129 u84 84)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R (R (R Z5138 u38 38) u84 84) u102 102),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R (R Z1473 u31 31) u61 61),(R Z5843 u112 112),(R (R Z1473 u31 31) u61 61),(R (R Z1473 u31 31) u61 61)⟩,⟨Z2697,(R (R Z7754 u28 28) u92 92),Z2697,Z2697⟩,Z3792⟩,⟨⟨(R (R (R Z297 u72 72) u78 78) u102 102),(R Z5278 u112 112),(R (R (R Z297 u72 72) u78 78) u102 102),(R (R (R Z297 u72 72) u78 78) u102 102)⟩,⟨(R Z1867 u99 99),(R (R (R Z6561 u28 28) u52 52) u92 92),(R Z1867 u99 99),(R Z1867 u99 99)⟩,(R (R Z2899 u52 52) u64 64),(R (R Z4211 u38 38) u102 102)⟩,⟨⟨Z615,(R Z5548 u93 93),Z615,Z615⟩,⟨Z2162,Z6878,Z2162,Z2162⟩,(R (R Z3094 u28 28) u64 64),Z4584⟩,⟨⟨(R Z1098 u18 18),(R (R Z5719 u38 38) u102 102),(R Z1098 u18 18),(R Z1098 u18 18)⟩,⟨(R u62 Z2367 62),(R (R Z7361 u28 28) u92 92),(R u62 Z2367 62),(R u62 Z2367 62)⟩,Z3500,(R (R Z4976 u78 78) u93 93)⟩⟩,⟨⟨⟨(R u65 Z33 65),(R Z5168 u84 84),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u65 Z1695 65),Z6060,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R Z2743 u61 61),(R (R Z7801 u52 52) u99 99),(R Z2743 u61 61),(R Z2743 u61 61)⟩,Z3858⟩,⟨⟨(R u7 Z341 7),(R (R (R Z5420 u38 38) u93 93) u102 102),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R u7 Z1984 7),Z6672,(R u7 Z1984 7),(R u7 Z1984 7)⟩,Z2925,Z4362⟩,⟨⟨(R u82 (R u65 Z847 65) 82),(R Z5578 u93 93),(R u82 (R u65 Z847 65) 82),(R u82 (R u65 Z847 65) 82)⟩,⟨(R Z2236 u99 99),(R (R Z7000 u28 28) u92 92),(R Z2236 u99 99),(R Z2236 u99 99)⟩,(R u126 Z3195 126),(R Z4651 u112 112)⟩,⟨⟨(R u7 Z1148 7),(R (R Z5743 u38 38) u102 102),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R Z2475 u64 64),(R (R Z7593 u28 28) u92 92),(R Z2475 u64 64),(R Z2475 u64 64)⟩,Z3550,(R (R (R Z5009 u38 38) u78 78) u102 102)⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R (R Z5224 u38 38) u93 93) u102 102),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R Z1760 u102 102),Z6404,(R Z1760 u102 102),(R Z1760 u102 102)⟩,(R u126 Z2803 126),Z3880⟩,⟨⟨Z440,(R (R Z5462 u38 38) u102 102),Z440,Z440⟩,⟨Z2030,(R Z6811 u99 99),Z2030,Z2030⟩,(R u121 Z2957 121),Z4490⟩,⟨⟨Z938,Z5670,Z938,Z938⟩,⟨Z2259,(R (R Z7156 u52 52) u99 99),Z2259,Z2259⟩,Z3322,(R (R Z4904 u78 78) u84 84)⟩,⟨⟨(R Z1206 u32 32),(R Z5772 u112 112),(R Z1206 u32 32),(R Z1206 u32 32)⟩,⟨(R u121 Z2550 121),(R (R Z7651 u28 28) u92 92),(R u121 Z2550 121),(R u121 Z2550 121)⟩,Z3649,(R Z5031 u78 78)⟩⟩,⟨⟨⟨(R u76 Z182 76),(R (R Z5258 u38 38) u102 102),(R u76 Z182 76),(R u76 Z182 76)⟩,⟨Z1825,(R Z6488 u52 52),Z1825,Z1825⟩,Z2852,(R Z4132 u84 84)⟩,⟨⟨(R u76 Z529 76),(R Z5526 u93 93),(R u76 Z529 76),(R u76 Z529 76)⟩,⟨(R u57 Z2089 57),(R (R Z6843 u28 28) u92 92),(R u57 Z2089 57),(R u57 Z2089 57)⟩,(R u63 (R u57 Z3029 57) 63),(R (R Z4542 u38 38) u102 102)⟩,⟨⟨Z1023,Z5694,Z1023,Z1023⟩,⟨Z2323,(R (R Z7263 u31 31) u52 52),Z2323,Z2323⟩,Z3382,(R Z4932 u78 78)⟩,⟨⟨Z1355,Z5803,Z1355,Z1355⟩,⟨Z2632,(R (R (R Z7738 u28 28) u31 31) u92 92),Z2632,Z2632⟩,Z3735,(R Z5071 u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R (R (R Z5145 u38 38) u84 84) u102 102),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u96 Z1584 96),(R Z5850 u112 112),(R u96 Z1584 96),(R u96 Z1584 96)⟩,⟨Z2704,(R (R Z7759 u28 28) u92 92),Z2704,Z2704⟩,Z3818⟩,⟨⟨(R u7 Z315 7),Z5282,(R u7 Z315 7),(R u7 Z315 7)⟩,⟨(R Z1893 u38 38),(R Z6572 u31 31),(R Z1893 u38 38),(R Z1893 u38 38)⟩,Z2910,Z4240⟩,⟨⟨(R (R Z651 u79 79) u93 93),(R Z5556 u93 93),(R (R Z651 u79 79) u93 93),(R (R Z651 u79 79) u93 93)⟩,⟨(R Z2183 u122 122),(R (R Z6891 u28 28) u92 92),(R Z2183 u122 122),(R Z2183 u122 122)⟩,(R Z3118 u122 122),(R Z4596 u112 112)⟩,⟨⟨Z1105,(R (R Z5726 u38 38) u102 102),Z1105,Z1105⟩,⟨Z2402,(R Z7576 u52 52),Z2402,Z2402⟩,Z3509,(R Z4993 u78 78)⟩⟩,⟨⟨⟨(R u1 Z37 1),(R (R Z5175 u84 84) u112 112),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1712,Z6192,Z1712,Z1712⟩,⟨Z2767,(R Z7823 u99 99),Z2767,Z2767⟩,Z3862⟩,⟨⟨(R u1 Z392 1),(R (R Z5443 u38 38) u102 102),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u7 Z1992 7),(R (R Z6738 u28 28) u92 92),(R u7 Z1992 7),(R u7 Z1992 7)⟩,Z2929,(R (R (R Z4380 u38 38) u93 93) u102 102)⟩,⟨⟨(R u65 Z854 65),(R (R Z5654 u38 38) u102 102),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R Z2240 u99 99),Z7104,(R Z2240 u99 99),(R Z2240 u99 99)⟩,(R u126 Z3207 126),(R Z4662 u112 112)⟩,⟨⟨(R u71 Z1165 71),(R (R Z5748 u38 38) u102 102),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨Z2507,(R (R Z7598 u31 31) u99 99),Z2507,Z2507⟩,Z3579,(R (R Z5014 u78 78) u112 112)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z5229 u93 93),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R Z1764 u102 102),Z6420,(R Z1764 u102 102),(R Z1764 u102 102)⟩,(R u126 Z2816 126),Z3885⟩,⟨⟨(R (R Z464 u12 12) u26 26),Z5471,(R (R Z464 u12 12) u26 26),(R (R Z464 u12 12) u26 26)⟩,⟨(R Z2052 u38 38),Z6815,(R Z2052 u38 38),(R Z2052 u38 38)⟩,(R u121 Z2961 121),(R (R Z4514 u38 38) u102 102)⟩,⟨⟨Z954,Z5675,Z954,Z954⟩,⟨(R u76 Z2278 76),Z7216,(R u76 Z2278 76),(R u76 Z2278 76)⟩,Z3335,(R (R Z4912 u78 78) u84 84)⟩,⟨⟨(R u96 Z1217 96),Z5779,(R u96 Z1217 96),(R u96 Z1217 96)⟩,⟨(R (R Z2582 u18 18) u52 52),(R (R Z7691 u28 28) u92 92),(R (R Z2582 u18 18) u52 52),(R (R Z2582 u18 18) u52 52)⟩,Z3665,(R (R Z5037 u78 78) u112 112)⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R (R Z5263 u38 38) u102 102),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨Z1833,(R Z6500 u31 31),Z1833,Z1833⟩,Z2858,(R Z4152 u84 84)⟩,⟨⟨(R u76 Z574 76),(R (R (R Z5533 u38 38) u93 93) u102 102),(R u76 Z574 76),(R u76 Z574 76)⟩,⟨(R u121 Z2117 121),(R (R Z6847 u28 28) u92 92),(R u121 Z2117 121),(R u121 Z2117 121)⟩,(R u57 Z3033 57),(R (R Z4547 u38 38) u102 102)⟩,⟨⟨Z1047,Z5702,Z1047,Z1047⟩,⟨Z2336,(R (R Z7322 u28 28) u92 92),Z2336,Z2336⟩,Z3390,(R (R Z4952 u78 78) u93 93)⟩,⟨⟨Z1378,Z5811,Z1378,Z1378⟩,⟨Z2643,(R (R Z7742 u28 28) u92 92),Z2643,Z2643⟩,Z3760,(R (R (R (R Z5104 u38 38) u84 84) u93 93) u102 102)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z5151 u84 84),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u96 (R u80 Z1652 80) 96),Z5984,(R u96 (R u80 Z1652 80) 96),(R u96 (R u80 Z1652 80) 96)⟩,⟨(R Z2715 u84 84),(R (R Z7763 u28 28) u92 92),(R Z2715 u84 84),(R Z2715 u84 84)⟩,Z3827⟩,⟨⟨(R u71 Z328 71),(R Z5294 u112 112),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨Z1914,(R Z6588 u31 31),Z1914,Z1914⟩,Z2914,(R (R Z4328 u38 38) u102 102)⟩,⟨⟨(R u7 Z716 7),(R Z5561 u93 93),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z2189,Z6968,Z2189,Z2189⟩,(R (R Z3123 u92 92) u122 122),Z4608⟩,⟨⟨(R u82 Z1121 82),(R (R (R Z5733 u38 38) u102 102) u112 112),(R u82 Z1121 82),(R u82 Z1121 82)⟩,⟨(R u63 Z2413 63),Z7583,(R u63 Z2413 63),(R u63 Z2413 63)⟩,Z3519,(R Z4999 u78 78)⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z5208 u93 93),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R Z1734 u38 38),Z6216,(R Z1734 u38 38),(R Z1734 u38 38)⟩,⟨Z2772,(R (R Z7830 u52 52) u99 99),Z2772,Z2772⟩,Z3868⟩,⟨⟨(R u65 Z421 65),Z5450,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R u7 Z1997 7),(R (R Z6754 u28 28) u92 92),(R u7 Z1997 7),(R u7 Z1997 7)⟩,(R u57 Z2940 57),(R Z4399 u93 93)⟩,⟨⟨(R u90 (R u82 Z907 82) 90),(R (R Z5658 u38 38) u102 102),(R u90 (R u82 Z907 82) 90),(R u90 (R u82 Z907 82) 90)⟩,⟨Z2244,(R (R (R Z7130 u28 28) u92 92) u99 99),Z2244,Z2244⟩,(R (R u63 (R (R Z3234 u31 31) u61 61) 63) u64 64),Z4676⟩,⟨⟨(R u71 Z1172 71),Z5756,(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R u57 Z2518 57),Z7608,(R u57 Z2518 57),(R u57 Z2518 57)⟩,Z3613,(R Z5018 u78 78)⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R (R Z5247 u38 38) u102 102),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z1788,Z6440,Z1788,Z1788⟩,(R u63 Z2830 63),(R (R (R Z4078 u38 38) u78 78) u102 102)⟩,⟨⟨(R u76 Z481 76),Z5478,(R u76 Z481 76),(R u76 Z481 76)⟩,⟨Z2062,(R (R Z6829 u28 28) u92 92),Z2062,Z2062⟩,(R u62 (R u57 Z2966 57) 62),(R (R Z4524 u38 38) u102 102)⟩,⟨⟨(R Z966 u84 84),(R Z5680 u112 112),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨(R u76 Z2288 76),Z7245,(R u76 Z2288 76),(R u76 Z2288 76)⟩,Z3352,(R (R Z4917 u78 78) u84 84)⟩,⟨⟨(R u121 (R u90 Z1265 90) 121),Z5786,(R u121 (R u90 Z1265 90) 121),(R u121 (R u90 Z1265 90) 121)⟩,⟨(R u82 Z2590 82),(R (R (R Z7695 u28 28) u52 52) u92 92),(R u82 Z2590 82),(R u82 Z2590 82)⟩,Z3707,(R Z5042 u78 78)⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),Z5268,(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨Z1857,Z6516,Z1857,Z1857⟩,(R Z2873 u127 127),(R (R Z4164 u84 84) u112 112)⟩,⟨⟨(R u76 Z581 76),(R (R (R Z5537 u38 38) u93 93) u102 102),(R u76 Z581 76),(R u76 Z581 76)⟩,⟨(R u121 Z2125 121),Z6859,(R u121 Z2125 121),(R u121 Z2125 121)⟩,(R u121 Z3048 121),Z4560⟩,⟨⟨(R Z1070 u93 93),(R (R (R Z5710 u38 38) u102 102) u112 112),(R Z1070 u93 93),(R Z1070 u93 93)⟩,⟨Z2346,(R (R Z7333 u28 28) u92 92),Z2346,Z2346⟩,Z3422,(R (R Z4959 u78 78) u112 112)⟩,⟨⟨(R Z1390 u92 92),(R Z5821 u112 112),(R Z1390 u92 92),(R Z1390 u92 92)⟩,⟨Z2661,(R (R (R Z7746 u28 28) u52 52) u92 92),Z2661,Z2661⟩,Z3776,(R (R Z5113 u84 84) u93 93)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R Z5159 u84 84),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u1 Z1666 1),Z6012,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2719,(R (R Z7767 u28 28) u92 92),Z2719,Z2719⟩,Z3833⟩,⟨⟨(R u7 Z335 7),Z5304,(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R Z1922 u102 102),(R Z6632 u99 99),(R Z1922 u102 102),(R Z1922 u102 102)⟩,Z2921,Z4348⟩,⟨⟨(R u1 Z823 1),(R Z5572 u93 93),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z2207,(R (R Z6995 u28 28) u92 92),Z2207,Z2207⟩,(R u62 Z3191 62),(R Z4624 u112 112)⟩,⟨⟨(R u7 Z1135 7),(R (R Z5738 u38 38) u102 102),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R (R (R Z2451 u79 79) u112 112) u127 127),(R (R Z7589 u28 28) u92 92),(R (R (R Z2451 u79 79) u112 112) u127 127),(R (R (R Z2451 u79 79) u112 112) u127 127)⟩,Z3531,(R (R (R (R Z5005 u38 38) u78 78) u102 102) u112 112)⟩⟩,⟨⟨⟨(R u65 Z66 65),Z5213,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1752,(R (R Z6256 u28 28) u92 92),Z1752,Z1752⟩,(R u62 Z2783 62),Z3876⟩,⟨⟨(R u65 Z428 65),(R (R Z5458 u38 38) u102 102),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u71 Z2018 71),Z6806,(R u71 Z2018 71),(R u71 Z2018 71)⟩,(R (R u57 Z2948 57) u61 61),Z4478⟩,⟨⟨Z917,(R Z5665 u112 112),Z917,Z917⟩,⟨Z2250,(R (R Z7136 u28 28) u92 92),Z2250,Z2250⟩,(R u126 (R u96 Z3305 96) 126),Z4698⟩,⟨⟨Z1189,Z5762,Z1189,Z1189⟩,⟨(R u121 Z2542 121),(R (R Z7646 u28 28) u92 92),(R u121 Z2542 121),(R u121 Z2542 121)⟩,Z3642,(R Z5023 u78 78)⟩⟩,⟨⟨⟨(R Z162 u12 12),Z5252,(R Z162 u12 12),(R Z162 u12 12)⟩,⟨Z1819,(R Z6468 u99 99),Z1819,Z1819⟩,Z2838,(R Z4099 u78 78)⟩,⟨⟨(R Z515 u12 12),(R Z5489 u112 112),(R Z515 u12 12),(R Z515 u12 12)⟩,⟨(R (R Z2081 u72 72) u112 112),(R (R (R Z6839 u28 28) u31 31) u92 92),(R (R Z2081 u72 72) u112 112),(R (R Z2081 u72 72) u112 112)⟩,(R u63 (R u57 Z3019 57) 63),(R (R Z4535 u38 38) u102 102)⟩,⟨⟨Z976,(R Z5688 u112 112),Z976,Z976⟩,⟨(R Z2316 u61 61),(R (R Z7253 u28 28) u92 92),(R Z2316 u61 61),(R Z2316 u61 61)⟩,Z3359,(R Z4927 u78 78)⟩,⟨⟨(R u121 Z1277 121),(R Z5796 u112 112),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R u82 Z2605 82),(R (R (R (R Z7734 u28 28) u31 31) u92 92) u99 99),(R u82 Z2605 82),(R u82 Z2605 82)⟩,Z3713,(R (R (R Z5062 u38 38) u84 84) u102 102)⟩⟩,⟨⟨⟨(R Z269 u38 38),Z5272,(R Z269 u38 38),(R Z269 u38 38)⟩,⟨Z1863,(R (R (R Z6544 u28 28) u92 92) u99 99),Z1863,Z1863⟩,(R Z2877 u127 127),(R Z4176 u84 84)⟩,⟨⟨(R (R u76 Z596 76) u92 92),(R Z5542 u93 93),(R (R u76 Z596 76) u92 92),(R (R u76 Z596 76) u92 92)⟩,⟨Z2136,(R Z6865 u99 99),Z2136,Z2136⟩,(R Z3069 u127 127),Z4570⟩,⟨⟨(R Z1075 u93 93),(R (R Z5714 u38 38) u102 102),(R Z1075 u93 93),(R Z1075 u93 93)⟩,⟨(R u62 Z2354 62),(R (R Z7356 u28 28) u92 92),(R u62 Z2354 62),(R u62 Z2354 62)⟩,Z3430,(R (R Z4970 u78 78) u93 93)⟩,⟨⟨(R (R Z1469 u31 31) u61 61),(R Z5838 u112 112),(R (R Z1469 u31 31) u61 61),(R (R Z1469 u31 31) u61 61)⟩,⟨(R Z2665 u99 99),(R (R (R Z7750 u28 28) u92 92) u99 99),(R Z2665 u99 99),(R Z2665 u99 99)⟩,Z3783,(R (R Z5131 u84 84) u112 112)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R (R (R (R Z5141 u38 38) u84 84) u102 102) u112 112),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u62 Z1509 62),(R Z5844 u112 112),(R u62 Z1509 62),(R u62 Z1509 62)⟩,⟨Z2698,(R (R Z7755 u28 28) u92 92),Z2698,Z2698⟩,Z3801⟩,⟨⟨(R u7 Z304 7),Z5279,(R u7 Z304 7),(R u7 Z304 7)⟩,⟨(R Z1868 u99 99),(R (R (R Z6564 u28 28) u52 52) u92 92),(R Z1868 u99 99),(R Z1868 u99 99)⟩,(R (R Z2900 u52 52) u64 64),(R (R Z4212 u38 38) u102 102)⟩,⟨⟨Z621,(R Z5549 u93 93),Z621,Z621⟩,⟨Z2173,(R Z6879 u52 52),Z2173,Z2173⟩,(R (R (R Z3097 u28 28) u52 52) u64 64),Z4590⟩,⟨⟨(R Z1099 u18 18),(R (R Z5720 u38 38) u102 102),(R Z1099 u18 18),(R Z1099 u18 18)⟩,⟨(R u126 Z2380 126),Z7567,(R u126 Z2380 126),(R u126 Z2380 126)⟩,Z3501,(R (R Z4977 u78 78) u93 93)⟩⟩,⟨⟨⟨(R u65 Z34 65),(R (R Z5172 u84 84) u112 112),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u65 Z1703 65),(R (R Z6064 u28 28) u92 92),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R Z2745 u61 61),Z7808,(R Z2745 u61 61),(R Z2745 u61 61)⟩,Z3859⟩,⟨⟨(R u7 Z344 7),(R Z5423 u93 93),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R u7 Z1986 7),Z6680,(R u7 Z1986 7),(R u7 Z1986 7)⟩,Z2926,Z4364⟩,⟨⟨(R u65 Z849 65),(R Z5581 u93 93),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R Z2237 u99 99),(R (R Z7043 u28 28) u92 92),(R Z2237 u99 99),(R Z2237 u99 99)⟩,(R u126 Z3197 126),(R Z4652 u112 112)⟩,⟨⟨(R u71 Z1158 71),(R (R Z5744 u38 38) u102 102),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R (R Z2477 u16 16) u64 64),(R (R Z7594 u28 28) u92 92),(R (R Z2477 u16 16) u64 64),(R (R Z2477 u16 16) u64 64)⟩,Z3572,(R (R (R Z5010 u38 38) u78 78) u102 102)⟩⟩,⟨⟨⟨(R u82 (R u65 Z71 65) 82),(R Z5225 u93 93),(R u82 (R u65 Z71 65) 82),(R u82 (R u65 Z71 65) 82)⟩,⟨(R Z1761 u102 102),Z6408,(R Z1761 u102 102),(R Z1761 u102 102)⟩,(R u126 Z2807 126),Z3881⟩,⟨⟨Z447,Z5467,Z447,Z447⟩,⟨Z2038,Z6812,Z2038,Z2038⟩,(R u121 Z2958 121),Z4494⟩,⟨⟨Z940,Z5672,Z940,Z940⟩,⟨(R u76 Z2272 76),Z7163,(R u76 Z2272 76),(R u76 Z2272 76)⟩,Z3323,(R (R (R Z4907 u78 78) u84 84) u93 93)⟩,⟨⟨(R Z1207 u32 32),Z5774,(R Z1207 u32 32),(R Z1207 u32 32)⟩,⟨(R u121 Z2551 121),(R (R (R Z7688 u28 28) u31 31) u92 92),(R u121 Z2551 121),(R u121 Z2551 121)⟩,Z3651,(R Z5032 u78 78)⟩⟩,⟨⟨⟨(R (R Z190 u72 72) u84 84),(R (R Z5260 u38 38) u102 102),(R (R Z190 u72 72) u84 84),(R (R Z190 u72 72) u84 84)⟩,⟨Z1827,Z6492,Z1827,Z1827⟩,Z2854,(R (R Z4135 u84 84) u93 93)⟩,⟨⟨Z535,(R Z5528 u93 93),Z535,Z535⟩,⟨(R u57 Z2095 57),(R (R Z6844 u28 28) u92 92),(R u57 Z2095 57),(R u57 Z2095 57)⟩,(R u63 (R u57 Z3030 57) 63),(R (R Z4543 u38 38) u102 102)⟩,⟨⟨Z1032,Z5696,Z1032,Z1032⟩,⟨Z2326,Z7284,Z2326,Z2326⟩,Z3384,(R Z4933 u78 78)⟩,⟨⟨(R (R Z1363 u28 28) u31 31),Z5804,(R (R Z1363 u28 28) u31 31),(R (R Z1363 u28 28) u31 31)⟩,⟨(R Z2634 u52 52),(R (R (R (R Z7739 u28 28) u31 31) u52 52) u92 92),(R Z2634 u52 52),(R Z2634 u52 52)⟩,Z3737,(R Z5090 u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R (R (R Z5146 u38 38) u84 84) u102 102),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R (R (R Z1605 u79 79) u93 93) u127 127),Z5860,(R (R (R Z1605 u79 79) u93 93) u127 127),(R (R (R Z1605 u79 79) u93 93) u127 127)⟩,⟨Z2706,(R (R Z7760 u28 28) u92 92),Z2706,Z2706⟩,Z3823⟩,⟨⟨(R u7 Z317 7),Z5283,(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R Z1894 u38 38),(R (R Z6576 u31 31) u99 99),(R Z1894 u38 38),(R Z1894 u38 38)⟩,Z2911,Z4244⟩,⟨⟨Z657,(R Z5557 u93 93),Z657,Z657⟩,⟨(R Z2185 u122 122),(R (R Z6922 u28 28) u92 92),(R Z2185 u122 122),(R Z2185 u122 122)⟩,(R (R Z3119 u92 92) u122 122),Z4599⟩,⟨⟨(R u82 Z1108 82),(R (R Z5729 u38 38) u102 102),(R u82 Z1108 82),(R u82 Z1108 82)⟩,⟨(R u63 Z2404 63),(R (R Z7578 u28 28) u92 92),(R u63 Z2404 63),(R u63 Z2404 63)⟩,Z3512,(R (R Z4995 u78 78) u112 112)⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R Z5176 u84 84) u112 112),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1720,(R (R Z6196 u28 28) u92 92),Z1720,Z1720⟩,⟨Z2769,(R (R Z7825 u52 52) u99 99),Z2769,Z2769⟩,Z3863⟩,⟨⟨(R u1 Z398 1),Z5445,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u7 Z1993 7),Z6740,(R u7 Z1993 7),(R u7 Z1993 7)⟩,Z2930,(R Z4386 u93 93)⟩,⟨⟨(R u65 Z856 65),(R (R Z5655 u38 38) u102 102),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R Z2241 u99 99),(R (R Z7118 u28 28) u92 92),(R Z2241 u99 99),(R Z2241 u99 99)⟩,(R u126 (R (R Z3210 u94 94) u122 122) 126),(R Z4666 u112 112)⟩,⟨⟨(R u71 Z1167 71),(R (R Z5750 u38 38) u102 102),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R u57 Z2509 57),(R Z7601 u31 31),(R u57 Z2509 57),(R u57 Z2509 57)⟩,Z3589,(R Z5015 u78 78)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z5231 u93 93),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z1773,(R Z6424 u99 99),Z1773,Z1773⟩,Z2825,Z3927⟩,⟨⟨(R u90 (R u76 Z469 76) 90),(R Z5474 u112 112),(R u90 (R u76 Z469 76) 90),(R u90 (R u76 Z469 76) 90)⟩,⟨(R Z2053 u38 38),Z6817,(R Z2053 u38 38),(R Z2053 u38 38)⟩,(R u121 Z2962 121),(R (R Z4516 u38 38) u102 102)⟩,⟨⟨Z958,Z5676,Z958,Z958⟩,⟨Z2282,(R (R Z7217 u28 28) u92 92),Z2282,Z2282⟩,Z3337,(R (R Z4913 u78 78) u84 84)⟩,⟨⟨(R u96 Z1223 96),Z5780,(R u96 Z1223 96),(R u96 Z1223 96)⟩,⟨(R (R Z2584 u18 18) u52 52),(R (R Z7692 u28 28) u92 92),(R (R Z2584 u18 18) u52 52),(R (R Z2584 u18 18) u52 52)⟩,Z3689,(R (R Z5038 u78 78) u112 112)⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),(R (R Z5264 u38 38) u102 102),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨Z1836,Z6504,Z1836,Z1836⟩,Z2863,(R Z4154 u84 84)⟩,⟨⟨(R u76 Z576 76),(R (R (R Z5534 u38 38) u93 93) u102 102),(R u76 Z576 76),(R u76 Z576 76)⟩,⟨(R u121 Z2119 121),(R Z6856 u99 99),(R u121 Z2119 121),(R u121 Z2119 121)⟩,(R u57 Z3034 57),(R (R Z4548 u38 38) u102 102)⟩,⟨⟨Z1049,Z5703,Z1049,Z1049⟩,⟨Z2342,Z7324,Z2342,Z2342⟩,Z3412,(R Z4954 u78 78)⟩,⟨⟨Z1384,Z5814,Z1384,Z1384⟩,⟨Z2644,(R (R Z7743 u28 28) u92 92),Z2644,Z2644⟩,Z3762,(R (R Z5107 u84 84) u93 93)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z5153 u84 84),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u96 (R (R Z1654 u92 92) u94 94) 96),(R (R Z5992 u28 28) u92 92),(R u96 (R (R Z1654 u92 92) u94 94) 96),(R u96 (R (R Z1654 u92 92) u94 94) 96)⟩,⟨(R Z2716 u84 84),(R (R (R Z7764 u28 28) u52 52) u92 92),(R Z2716 u84 84),(R Z2716 u84 84)⟩,Z3828⟩,⟨⟨(R u71 Z329 71),(R Z5295 u112 112),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R Z1919 u102 102),(R Z6592 u31 31),(R Z1919 u102 102),(R Z1919 u102 102)⟩,Z2916,Z4330⟩,⟨⟨(R u7 Z720 7),(R Z5562 u93 93),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z2194,(R (R Z6982 u28 28) u92 92),Z2194,Z2194⟩,(R u126 (R u121 Z3155 121) 126),Z4610⟩,⟨⟨(R Z1126 u94 94),(R (R (R Z5734 u38 38) u102 102) u112 112),(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨Z2438,Z7585,Z2438,Z2438⟩,Z3521,(R (R (R Z5002 u38 38) u78 78) u102 102)⟩⟩,⟨⟨⟨(R u65 Z62 65),Z5210,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1740,Z6224,Z1740,Z1740⟩,⟨(R u62 Z2774 62),(R Z7844 u52 52),(R u62 Z2774 62),(R u62 Z2774 62)⟩,Z3873⟩,⟨⟨(R u65 Z422 65),Z5451,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u71 Z2007 71),(R Z6757 u99 99),(R u71 Z2007 71),(R u71 Z2007 71)⟩,(R u57 Z2945 57),(R (R Z4472 u38 38) u102 102)⟩,⟨⟨(R u90 (R u82 Z908 82) 90),(R (R Z5660 u38 38) u102 102),(R u90 (R u82 Z908 82) 90),(R u90 (R u82 Z908 82) 90)⟩,⟨Z2245,(R (R Z7131 u28 28) u92 92),Z2245,Z2245⟩,(R (R u63 (R (R Z3235 u31 31) u61 61) 63) u64 64),Z4679⟩,⟨⟨(R u71 Z1174 71),Z5757,(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R u121 Z2535 121),(R (R Z7633 u28 28) u92 92),(R u121 Z2535 121),(R u121 Z2535 121)⟩,Z3620,(R Z5019 u78 78)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z5248,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z1790,Z6452,Z1790,Z1790⟩,(R u63 Z2833 63),(R (R (R Z4080 u38 38) u78 78) u102 102)⟩,⟨⟨(R u90 (R u76 Z482 76) 90),Z5479,(R u90 (R u76 Z482 76) 90),(R u90 (R u76 Z482 76) 90)⟩,⟨(R (R (R Z2078 u72 72) u102 102) u112 112),Z6831,(R (R (R Z2078 u72 72) u102 102) u112 112),(R (R (R Z2078 u72 72) u102 102) u112 112)⟩,(R u62 (R u57 Z2970 57) 62),(R (R (R Z4526 u38 38) u102 102) u112 112)⟩,⟨⟨(R Z967 u84 84),Z5681,(R Z967 u84 84),(R Z967 u84 84)⟩,⟨(R Z2289 u112 112),(R (R (R Z7248 u28 28) u31 31) u92 92),(R Z2289 u112 112),(R Z2289 u112 112)⟩,Z3353,(R (R Z4919 u78 78) u84 84)⟩,⟨⟨(R u121 (R u90 Z1270 90) 121),Z5790,(R u121 (R u90 Z1270 90) 121),(R u121 (R u90 Z1270 90) 121)⟩,⟨Z2598,(R (R Z7696 u28 28) u92 92),Z2598,Z2598⟩,Z3708,(R Z5044 u78 78)⟩⟩,⟨⟨⟨(R u71 (R u65 Z232 65) 71),Z5269,(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨Z1858,Z6524,Z1858,Z1858⟩,Z2874,(R Z4167 u84 84)⟩,⟨⟨(R u80 (R u76 Z583 76) 80),(R (R (R Z5538 u38 38) u93 93) u102 102),(R u80 (R u76 Z583 76) 80),(R u80 (R u76 Z583 76) 80)⟩,⟨(R u121 Z2126 121),(R Z6861 u52 52),(R u121 Z2126 121),(R u121 Z2126 121)⟩,(R u121 Z3058 121),(R Z4562 u112 112)⟩,⟨⟨Z1072,(R (R Z5711 u38 38) u102 102),Z1072,Z1072⟩,⟨Z2347,(R Z7341 u52 52),Z2347,Z2347⟩,Z3424,(R (R Z4967 u78 78) u93 93)⟩,⟨⟨(R Z1391 u92 92),Z5828,(R Z1391 u92 92),(R Z1391 u92 92)⟩,⟨(R Z2662 u99 99),(R (R Z7747 u28 28) u92 92),(R Z2662 u99 99),(R Z2662 u99 99)⟩,Z3778,(R (R (R Z5127 u38 38) u84 84) u102 102)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),(R Z5161 u84 84),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u1 Z1672 1),Z6016,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2723,(R (R (R Z7768 u28 28) u52 52) u92 92),Z2723,Z2723⟩,Z3835⟩,⟨⟨(R u7 Z337 7),Z5308,(R u7 Z337 7),(R u7 Z337 7)⟩,⟨Z1923,(R Z6636 u99 99),Z1923,Z1923⟩,Z2922,Z4352⟩,⟨⟨(R u82 (R u65 Z840 65) 82),(R Z5573 u93 93),(R u82 (R u65 Z840 65) 82),(R u82 (R u65 Z840 65) 82)⟩,⟨Z2210,(R (R Z6996 u28 28) u92 92),Z2210,Z2210⟩,(R u62 Z3192 62),Z4627⟩,⟨⟨(R u7 Z1139 7),(R (R Z5739 u38 38) u102 102),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R (R (R Z2452 u79 79) u112 112) u127 127),(R (R (R Z7590 u28 28) u92 92) u99 99),(R (R (R Z2452 u79 79) u112 112) u127 127),(R (R (R Z2452 u79 79) u112 112) u127 127)⟩,Z3534,(R (R (R Z5006 u38 38) u78 78) u102 102)⟩⟩,⟨⟨⟨(R u82 (R u65 Z67 65) 82),Z5218,(R u82 (R u65 Z67 65) 82),(R u82 (R u65 Z67 65) 82)⟩,⟨Z1753,(R Z6268 u99 99),Z1753,Z1753⟩,(R u62 Z2787 62),Z3877⟩,⟨⟨(R u65 Z430 65),(R (R Z5459 u38 38) u102 102),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u71 Z2019 71),Z6807,(R u71 Z2019 71),(R u71 Z2019 71)⟩,(R u121 Z2954 121),Z4480⟩,⟨⟨Z919,Z5666,Z919,Z919⟩,⟨Z2253,(R Z7145 u99 99),Z2253,Z2253⟩,Z3317,Z4700⟩,⟨⟨Z1195,(R Z5768 u112 112),Z1195,Z1195⟩,⟨(R u121 Z2544 121),(R (R Z7647 u28 28) u92 92),(R u121 Z2544 121),(R u121 Z2544 121)⟩,Z3644,(R Z5026 u78 78)⟩⟩,⟨⟨⟨(R Z163 u12 12),Z5254,(R Z163 u12 12),(R Z163 u12 12)⟩,⟨Z1820,Z6472,Z1820,Z1820⟩,(R u63 Z2842 63),(R Z4100 u78 78)⟩,⟨⟨(R Z517 u12 12),(R Z5492 u112 112),(R Z517 u12 12),(R Z517 u12 12)⟩,⟨(R (R (R Z2082 u72 72) u102 102) u112 112),(R (R Z6840 u28 28) u92 92),(R (R (R Z2082 u72 72) u102 102) u112 112),(R (R (R Z2082 u72 72) u102 102) u112 112)⟩,(R u57 Z3020 57),(R (R Z4537 u38 38) u102 102)⟩,⟨⟨(R (R (R Z992 u18 18) u28 28) u52 52),(R Z5689 u112 112),(R (R (R Z992 u18 18) u28 28) u52 52),(R (R (R Z992 u18 18) u28 28) u52 52)⟩,⟨(R Z2318 u61 61),(R (R Z7254 u28 28) u92 92),(R Z2318 u61 61),(R Z2318 u61 61)⟩,Z3373,(R Z4929 u78 78)⟩,⟨⟨(R u90 (R u82 Z1322 82) 90),(R Z5798 u112 112),(R u90 (R u82 Z1322 82) 90),(R u90 (R u82 Z1322 82) 90)⟩,⟨(R Z2607 u122 122),(R (R (R Z7735 u28 28) u31 31) u92 92),(R Z2607 u122 122),(R Z2607 u122 122)⟩,Z3716,(R Z5063 u84 84)⟩⟩,⟨⟨⟨(R Z270 u38 38),Z5273,(R Z270 u38 38),(R Z270 u38 38)⟩,⟨Z1864,(R (R Z6548 u28 28) u92 92),Z1864,Z1864⟩,Z2878,(R Z4180 u84 84)⟩,⟨⟨Z599,(R (R Z5544 u93 93) u112 112),Z599,Z599⟩,⟨Z2151,(R (R Z6867 u52 52) u99 99),Z2151,Z2151⟩,Z3071,Z4576⟩,⟨⟨Z1076,(R (R Z5715 u38 38) u102 102),Z1076,Z1076⟩,⟨(R u62 Z2358 62),(R (R Z7357 u28 28) u92 92),(R u62 Z2358 62),(R u62 Z2358 62)⟩,Z3441,(R (R Z4971 u78 78) u93 93)⟩,⟨⟨(R (R Z1470 u31 31) u61 61),(R Z5839 u112 112),(R (R Z1470 u31 31) u61 61),(R (R Z1470 u31 31) u61 61)⟩,⟨Z2693,(R (R (R Z7751 u28 28) u92 92) u99 99),Z2693,Z2693⟩,Z3784,(R Z5134 u84 84)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p19130 ok19130)
