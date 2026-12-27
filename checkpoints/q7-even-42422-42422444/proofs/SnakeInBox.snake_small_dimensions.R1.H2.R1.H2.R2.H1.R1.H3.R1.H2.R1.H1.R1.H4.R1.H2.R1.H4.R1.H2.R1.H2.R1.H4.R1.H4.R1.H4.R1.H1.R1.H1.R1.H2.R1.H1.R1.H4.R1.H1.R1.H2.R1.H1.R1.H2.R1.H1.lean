import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H4_R1_H1_R1_H2_R1_H1_R1_H2_R1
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
private def s26525 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 819740897981153308) (lf 90117) (lf 90117)) (node (lf 12013854883) (lf 8855401042256591503444) (lf 12013854883) (lf 12013854883)) (node (lf 117112149942421) (lf 972858889278636052) (lf 117112149942421) (lf 117112149942421)) (lf 206716307161204)) (node (node (lf 95118293049477) (lf 864785690750566444) (lf 95118293049477) (lf 95118293049477)) (node (lf 11879702695) (lf 137998641971220) (lf 11879702695) (lf 11879702695)) (node (lf 1810525) (lf 127556502732868) (lf 1810525) (lf 1810525)) (lf 3162391)) (node (node (lf 10537312389) (lf 119858981978166) (lf 10537312389) (lf 10537312389)) (node (lf 4362575917) (lf 138001058709546) (lf 4362575917) (lf 4362575917)) (lf 129757943210210) (lf 3359083)) (node (node (lf 18143888236565) (lf 1053968763756265530) (lf 18143888236565) (lf 18143888236565)) (node (lf 128107668906181) (lf 7231844327605877866504) (lf 128107668906181) (lf 128107668906181)) (lf 7449960527) (lf 109960223064122))) (node (node (node (lf 1335431) (lf 7822320292945868685340) (lf 1335431) (lf 1335431)) (node (lf 88859811120682653817520134) (lf 8855491117547673960538) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 122610110881943) (lf 87965628137504) (lf 122610110881943) (lf 122610110881943)) (lf 2056429)) (node (node (lf 1695883) (lf 9150485875051465343020) (lf 1695883) (lf 1695883)) (node (lf 132503030849709) (lf 138004279771158) (lf 132503030849709) (lf 132503030849709)) (lf 6510338139) (lf 3227943)) (node (node (lf 14429708439) (lf 8634040096878999814198) (lf 14429708439) (lf 14429708439)) (node (lf 4362477601) (lf 138002266783818) (lf 4362477601) (lf 4362477601)) (lf 1108016365720846502) (lf 3187075)) (node (node (lf 990878240020267148) (lf 9150539929242110165056) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 1053955576127045770) (lf 7231889363602151653384) (lf 1053955576127045770) (lf 1053955576127045770)) (lf 7584210993) (lf 954873081225707592))) (node (node (node (lf 10000343173) (lf 8265123215508996046876) (lf 10000343173) (lf 10000343173)) (node (lf 90068884532267570048622602) (lf 137997836386312) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 66526426865737) (lf 118753161953316) (lf 66526426865737) (lf 66526426865737)) (lf 1157561459784024256)) (node (node (lf 3288604689) (lf 8855419034664868462636) (lf 3288604689) (lf 3288604689)) (node (lf 1507506) (lf 1130494776672829472) (lf 1507506) (lf 1507506)) (lf 6510338081) (lf 3162439)) (node (node (lf 12416360585) (lf 981890277923356730) (lf 12416360585) (lf 12416360585)) (node (lf 14161633475) (lf 1130525566756962392) (lf 14161633475) (lf 14161633475)) (lf 61030076604459) (lf 117656804573195)) (node (node (lf 10671579287) (lf 136352864600136) (lf 10671579287) (lf 10671579287)) (node (lf 16040714443) (lf 8191237149027105013768) (lf 16040714443) (lf 16040714443)) (lf 13651122103079349665842) (lf 1008922873824018516))) (node (node (node (lf 79791760605864921497911300) (lf 14227767336) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 97318390292621) (lf 1130494775330652172) (lf 97318390292621) (lf 97318390292621)) (node (lf 1794139) (lf 972878686393663536) (lf 1794139) (lf 1794139)) (lf 3178765)) (node (node (lf 10403094675) (lf 7896071254737473241142) (lf 10403094675) (lf 10403094675)) (node (lf 1515703) (lf 16844898340) (lf 1515703) (lf 1515703)) (lf 7181492323) (lf 3473749)) (node (node (lf 50031738724379) (lf 15435874362) (lf 50031738724379) (lf 50031738724379)) (node (lf 47834058006599) (lf 5903633718300100444168) (lf 47834058006599) (lf 47834058006599)) (lf 7315693613) (lf 954857688062918700)) (node (node (lf 10805813393) (lf 131955623329876) (lf 10805813393) (lf 10805813393)) (node (lf 5704933395) (lf 76970511859724) (lf 5704933395) (lf 5704933395)) (lf 8121147495) (lf 1080987064931844192)))) (node (node (node (node (lf 155659) (lf 7822239228152575868956) (lf 155659) (lf 155659)) (node (lf 1017911383730471075) (lf 8855446078252865290324) (lf 1017911383730471075) (lf 1017911383730471075)) (node (lf 990910679573217476) (lf 747680006213517334) (lf 990910679573217476) (lf 990910679573217476)) (lf 141303956185305)) (node (node (lf 774704907479523466) (lf 1026915279751823404) (lf 774704907479523466) (lf 774704907479523466)) (node (lf 16040452263) (lf 1130534358286712852) (lf 16040452263) (lf 16040452263)) (node (lf 6510321749) (lf 8781650096957661364312) (lf 6510321749) (lf 6510321749)) (lf 3293463)) (node (node (lf 14295408773) (lf 128655075131446) (lf 14295408773) (lf 14295408773)) (node (lf 532539) (lf 1130522265135022122) (lf 532539) (lf 532539)) (lf 61029808365607) (lf 3285391)) (node (node (lf 88521223397525) (lf 7822320312737077985344) (lf 88521223397525) (lf 88521223397525)) (node (lf 127556839309448) (lf 1044923083607244808) (lf 127556839309448) (lf 127556839309448)) (lf 132507192090831) (lf 119856096297018))) (node (node (node (lf 1335443) (lf 119857237147676) (lf 1335443) (lf 1335443)) (node (lf 1035923583015338118) (lf 137999447662624) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 1108004270019068054) (lf 882793492593016864) (lf 1108004270019068054) (lf 1108004270019068054)) (lf 1941725)) (node (node (lf 1433759) (lf 123156845821996) (lf 1433759) (lf 1433759)) (node (lf 132503030833297) (lf 1130494776270176282) (lf 132503030833297) (lf 132503030833297)) (lf 123710025195735) (lf 3244331)) (node (node (lf 10134659209) (lf 8855419040162426601526) (lf 10134659209) (lf 10134659209)) (node (lf 106115221553312) (lf 1130522266879852612) (lf 106115221553312) (lf 106115221553312)) (lf 136905372803303) (lf 3416479)) (node (node (lf 2214846487) (lf 8634058116775067467840) (lf 2214846487) (lf 2214846487)) (node (lf 1695823) (lf 792708305905909768) (lf 1695823) (lf 1695823)) (lf 141303419363505) (lf 1026930675263766600))) (node (node (node (lf 13221666949) (lf 94561892663336) (lf 13221666949) (lf 13221666949)) (node (lf 783720904639398026) (lf 138001058430984) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 14564384981) (lf 792724798580326438) (lf 14564384981) (lf 14564384981)) (lf 3227907)) (node (node (lf 10805715085) (lf 12214288438) (lf 10805715085) (lf 10805715085)) (node (lf 1499191) (lf 1130511269347491872) (lf 1499191) (lf 1499191)) (lf 141302345490649) (lf 3293511)) (node (node (lf 14563942537) (lf 1053947873035026490) (lf 14563942537) (lf 14563942537)) (node (lf 55531042054213) (lf 7231754255613330292744) (lf 55531042054213) (lf 55531042054213)) (lf 13355938164705535279146) (lf 963856091224653852)) (node (node (lf 1318945) (lf 9150539933640156676168) (lf 1318945) (lf 1318945)) (node (lf 7583948873) (lf 972852292208869384) (lf 7583948873) (lf 7583948873)) (lf 2023603) (lf 1117009264881107028))) (node (node (node (lf 221195) (lf 963886874261880872) (lf 221195) (lf 221195)) (node (lf 129754184654988) (lf 137998105100300) (lf 129754184654988) (lf 129754184654988)) (node (lf 52232909840411) (lf 8781623053369664536624) (lf 52232909840411) (lf 52232909840411)) (lf 3293453)) (node (node (lf 12013723795) (lf 8486367065097252634678) (lf 12013723795) (lf 12013723795)) (node (lf 16711688377) (lf 138004682096676) (lf 16711688377) (lf 16711688377)) (lf 15369789603) (lf 3359067)) (node (node (lf 85232590831888008332066826) (lf 963886874261880890) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 98531217785703672605851654) (lf 828744803935240200) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (lf 16175177957) (lf 900819990092513334)) (node (node (lf 123708011454621) (lf 128657491050586) (lf 123708011454621) (lf 123708011454621)) (node (lf 14295916739) (lf 882782497476739084) (lf 14295916739) (lf 14295916739)) (lf 974935) (lf 774704900767809564)))) (node (node (node (node (lf 548899) (lf 981870486714007580) (lf 548899) (lf 548899)) (node (lf 10773348921001831055364) (lf 9150666041026793046100) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 990910679573102740) (lf 882787995034877974) (lf 990910679573102740) (lf 990910679573102740)) (lf 1153058410315055288)) (node (node (lf 81605370723245044590002182) (lf 7379562415175108132908) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 62125695672361) (lf 1130494776001740822) (lf 62125695672361) (lf 62125695672361)) (lf 14832853205) (lf 3211553)) (node (node (lf 14295408773) (lf 8265096208204882935862) (lf 14295408773) (lf 14295408773)) (node (lf 483383) (lf 138001058758704) (lf 483383) (lf 483383)) (lf 13208400242012121219142) (lf 3391859)) (node (node (lf 121506572230797) (lf 116561118134336) (lf 121506572230797) (lf 121506572230797)) (node (lf 58829979607107) (lf 6494001586253917896712) (lf 58829979607107) (lf 58829979607107)) (lf 131407411994799) (lf 126453166161978))) (node (node (node (lf 872488965) (lf 128653330300956) (lf 872488965) (lf 872488965)) (node (lf 22542605918217) (lf 16845832309) (lf 22542605918217) (lf 22542605918217)) (node (lf 53332287348821) (lf 972868784883023908) (lf 53332287348821) (lf 53332287348821)) (lf 909407)) (node (node (lf 1187857) (lf 136350985551916) (lf 1187857) (lf 1187857)) (node (lf 1080961229026328720) (lf 1130511268944838682) (lf 1080961229026328720) (lf 1080961229026328720)) (lf 1008928926708973774) (lf 3244337)) (node (node (lf 12416458903) (lf 9150593966940080570422) (lf 12416458903) (lf 12416458903)) (node (lf 1153027619828400288) (lf 138003205521478) (lf 1153027619828400288) (lf 1153027619828400288)) (lf 136904835899593) (lf 3408255)) (node (node (lf 253979) (lf 8634085138372831739968) (lf 253979) (lf 253979)) (node (lf 909391) (lf 101164197134344) (lf 909391) (lf 909391)) (lf 9445818464107210014896) (lf 14228185172))) (node (node (node (lf 319495) (lf 963870381587218472) (lf 319495) (lf 319495)) (node (lf 1417261) (lf 1130525561388253192) (lf 1417261) (lf 1417261)) (node (lf 16711885015) (lf 999900283486847014) (lf 16711885015) (lf 16711885015)) (lf 3350935)) (node (node (lf 11879587985) (lf 1008906378532044854) (lf 11879587985) (lf 11879587985)) (node (lf 101717107859607) (lf 1130525562998865952) (lf 101717107859607) (lf 101717107859607)) (lf 1153045214564942040) (lf 3342667)) (node (node (lf 972865490509791368) (lf 954873077803057210) (lf 972865490509791368) (lf 972865490509791368)) (node (lf 125907571875973) (lf 5903624711100845686792) (lf 125907571875973) (lf 125907571875973)) (lf 9224444023324234301610) (lf 109960223064104)) (node (node (lf 87046201075363972919820304) (lf 9150548940839411433544) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (node (lf 1513262256589701136) (lf 8191264170624869285896) (lf 1513262256589701136) (lf 1513262256589701136)) (lf 1859795) (lf 1026938371845161046))) (node (node (node (lf 1269899) (lf 1117010363385823272) (lf 1269899) (lf 1269899)) (node (lf 7449485359) (lf 1130534357749841932) (lf 7449485359) (lf 7449485359)) (node (lf 122610379350219) (lf 122058139484230) (lf 122610379350219) (lf 122610379350219)) (lf 3244303)) (node (node (lf 46731190509587) (lf 109963377180726) (lf 46731190509587) (lf 46731190509587)) (node (lf 4094124059) (lf 1130511269750145062) (lf 4094124059) (lf 4094124059)) (lf 15772442819) (lf 3408225)) (node (node (lf 120407194837147) (lf 981902372551442490) (lf 120407194837147) (lf 120407194837147)) (node (lf 4899528773) (lf 8191029983444245594120) (lf 4899528773) (lf 4899528773)) (lf 62129856929895) (lf 1008906381149601846)) (node (node (lf 8265006124671624773776) (lf 128658162139236) (lf 8265006124671624773776) (lf 8265006124671624773776)) (node (lf 1744981) (lf 8191327223218675843084) (lf 1744981) (lf 1744981)) (lf 16712130791) (lf 774704901707366428)))) (node (node (node (node (lf 1204357) (lf 1080949679992553500) (lf 1204357) (lf 1204357)) (node (lf 56628540153895) (lf 9150593984532266614870) (lf 56628540153895) (lf 56628540153895)) (node (lf 48934106488855) (lf 747682205236772890) (lf 48934106488855) (lf 48934106488855)) (lf 893021)) (node (node (lf 1433745) (lf 8265006130714777223212) (lf 1433745) (lf 1433745)) (node (lf 91882494582086001678942224) (lf 137998776188950) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (lf 14832803997) (lf 3195173)) (node (node (lf 10256777044239291965446) (lf 9150539923744552026166) (lf 10256777044239291965446) (lf 10256777044239291965446)) (node (lf 450591) (lf 1130525564072607792) (lf 450591) (lf 450591)) (lf 1108016365787996386) (lf 3424633)) (node (node (lf 121506572181645) (lf 128655746220096) (lf 121506572181645) (lf 121506572181645)) (node (lf 99740291233317385788735498) (lf 7453232278088559411208) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (lf 1080995317645164718) (lf 900825487650652224))) (node (node (node (lf 1409392645) (lf 8043735265026314502172) (lf 1409392645) (lf 1409392645)) (node (lf 58827026571307) (lf 1130484879457419272) (lf 58827026571307) (lf 58827026571307)) (node (lf 66526963769431) (lf 122058139484196) (lf 66526963769431) (lf 66526963769431)) (lf 17249018049)) (node (node (lf 139277) (lf 8855392013067104190508) (lf 139277) (lf 139277)) (node (lf 1499315) (lf 1130525562596212762) (lf 1499315) (lf 1499315)) (lf 1004422578034032798) (lf 3211583)) (node (node (lf 14564139159) (lf 900825483422728250) (lf 14564139159) (lf 14564139159)) (node (lf 5570617411) (lf 1130522267282505802) (lf 5570617411) (lf 5570617411)) (lf 61030211084363) (lf 9328607239)) (node (node (lf 778271) (lf 9150620994035402981440) (lf 778271) (lf 778271)) (node (lf 6375989319) (lf 127555697967112) (lf 6375989319) (lf 6375989319)) (lf 1153054011597586608) (lf 15436144742))) (node (node (node (lf 1368199) (lf 128649974464552) (lf 1368199) (lf 1368199)) (node (lf 59926672416811) (lf 1130485979237498892) (lf 59926672416811) (lf 59926672416811)) (node (lf 15101272265) (lf 999890383050162214) (lf 15101272265) (lf 15101272265)) (lf 3211529)) (node (node (lf 1812127763) (lf 1080963973643714614) (lf 1812127763) (lf 1812127763)) (node (lf 9076626847213796245654) (lf 138000118136868) (lf 9076626847213796245654) (lf 9076626847213796245654)) (lf 1153045214564909216) (lf 3342673)) (node (node (lf 972878685320413320) (lf 14362001466) (lf 972878685320413320) (lf 972878685320413320)) (node (lf 1026930679425286276) (lf 666607516339306504) (lf 1026930679425286276) (lf 1026930679425286276)) (lf 7315742821) (lf 123154362794024)) (node (node (lf 123705863954589) (lf 119860995244116) (lf 123705863954589) (lf 123705863954589)) (node (lf 1728595) (lf 8781623031379431981064) (lf 1728595) (lf 1728595)) (lf 991349) (lf 1117010364392734806))) (node (node (node (lf 80999653353768227677749252) (lf 7084369473998944649260) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 385063) (lf 137998641692692) (lf 385063) (lf 385063)) (node (lf 9224371956933029675162) (lf 127557845844056) (lf 9224371956933029675162) (lf 9224371956933029675162)) (lf 3178773)) (node (node (lf 14295408787) (lf 8633977046484216512566) (lf 14295408787) (lf 14295408787)) (node (lf 11584825526706189451290) (lf 1130525563401519142) (lf 11584825526706189451290) (lf 11584825526706189451290)) (lf 13134604257418382426148) (lf 3391845)) (node (node (lf 981871590655615114) (lf 1035947767908483130) (lf 981871590655615114) (lf 981871590655615114)) (node (lf 48933166964745) (lf 7969687068957837836296) (lf 48933166964745) (lf 48933166964745)) (lf 7584211047) (lf 1053942377691824182)) (node (node (lf 2886000675) (lf 136355146301546) (lf 2886000675) (lf 2886000675)) (node (lf 102762974726248130400632852) (lf 81368558370836) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (lf 16577650871) (lf 8412490002516081475612))))) (node (node (node (node (node (lf 155653) (lf 7084369465202851627036) (lf 155653) (lf 155653)) (node (lf 15235080355) (lf 9150548947436481200212) (lf 15235080355) (lf 15235080355)) (node (lf 121510599237829) (lf 999880487445512212) (lf 121510599237829) (lf 121510599237829)) (lf 1693419988264583256)) (node (node (lf 6346382602072256233604) (lf 11543199788) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 16040468655) (lf 1130514567077117972) (lf 16040468655) (lf 16040468655)) (node (lf 6510321755) (lf 999917870841004102) (lf 6510321755) (lf 6510321755)) (lf 3211543)) (node (node (lf 1286293) (lf 123157516910646) (lf 1286293) (lf 1286293)) (node (lf 4362575901) (lf 1130511270018580522) (lf 4362575901) (lf 4362575901)) (lf 129757741859012) (lf 3391851)) (node (node (lf 18143888236557) (lf 1080990361923141690) (lf 18143888236557) (lf 18143888236557)) (node (lf 128106595131529) (lf 720650711867850760) (lf 128106595131529) (lf 128106595131529)) (lf 7449927759) (lf 1138746))) (node (node (node (lf 1597575) (lf 8265042150715703230492) (lf 1597575) (lf 1597575)) (node (lf 88859811120685952419553286) (lf 9150666047623862812768) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 1108007568621101266) (lf 828753601639006240) (lf 1108007568621101266) (lf 1108007568621101266)) (lf 2056413)) (node (node (lf 1302663) (lf 116559775957036) (lf 1302663) (lf 1302663)) (node (lf 132504104607919) (lf 1130534358420930582) (lf 132504104607919) (lf 132504104607919)) (lf 6510338135) (lf 3260711)) (node (node (lf 14429905047) (lf 8265123229802647207990) (lf 14429905047) (lf 14429905047)) (node (lf 106115288670369) (lf 138003206307928) (lf 106115288670369) (lf 106115288670369)) (lf 132506789404901) (lf 3219847)) (node (node (lf 990879889489035404) (lf 8043744292016778559552) (lf 990879889489035404) (lf 990879889489035404)) (node (lf 1053962173398212746) (lf 765686708141637640) (lf 1053962173398212746) (lf 1053962173398212746)) (lf 1657386792662171696) (lf 963880280480464968))) (node (node (node (lf 13221568645) (lf 8486511165991677591580) (lf 13221568645) (lf 13221568645)) (node (lf 90068884532267569981440010) (lf 1130494775062216712) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 66526963769417) (lf 122052099489828) (lf 66526963769417) (lf 66526963769417)) (lf 3162371)) (node (node (lf 270353) (lf 9150593961442522431532) (lf 270353) (lf 270353)) (node (lf 12349489300) (lf 1130496975696117792) (lf 12349489300) (lf 12349489300)) (lf 6510288929) (lf 3211591)) (node (node (lf 14563844233) (lf 1008911876090232890) (lf 14563844233) (lf 14563844233)) (node (lf 15235375299) (lf 138004280361054) (lf 15235375299) (lf 15235375299)) (lf 58830516477995) (lf 123154362793995)) (node (node (lf 14966579355) (lf 7896161336625625464904) (lf 14966579355) (lf 14966579355)) (node (lf 16040845519) (lf 1044942874816839688) (lf 16040845519) (lf 16040845519)) (lf 2056439) (lf 1026937272333533268))) (node (node (node (lf 9740205152083120300038) (lf 15033172008) (lf 9740205152083120300038) (lf 9740205152083120300038)) (node (lf 129754184655018) (lf 1130496974353940492) (lf 129754184655018) (lf 129754184655018)) (node (lf 52233044189259) (lf 127555698294832) (lf 52233044189259) (lf 52233044189259)) (lf 3195149)) (node (node (lf 12013707411) (lf 8043645207327418089526) (lf 12013707411) (lf 12013707411)) (node (lf 16711622839) (lf 138002265882660) (lf 16711622839) (lf 16711622839)) (lf 15504023779) (lf 3490133)) (node (node (lf 50031738740763) (lf 15704342586) (lf 50031738740763) (lf 50031738740763)) (node (lf 56630687899719) (lf 675614713312362504) (lf 56630687899719) (lf 56630687899719)) (lf 16175177963) (lf 963864887317676076)) (node (node (lf 12953329821) (lf 136353669906516) (lf 12953329821) (lf 12953329821)) (node (lf 6107619411) (lf 747674508655378444) (lf 6107619411) (lf 6107619411)) (lf 8121147479) (lf 1117015861950873696)))) (node (node (node (node (lf 286731) (lf 864776894657544220) (lf 286731) (lf 286731)) (node (lf 55528357437477) (lf 9150593983432754987092) (lf 55528357437477) (lf 55528357437477)) (node (lf 990910679573217428) (lf 101165136658454) (lf 990910679573217428) (lf 990910679573217428)) (lf 141303956185273)) (node (node (lf 253969) (lf 1035922479140782124) (lf 253969) (lf 253969)) (node (lf 1071953480082866342) (lf 1130488178931875862) (lf 1071953480082866342) (lf 1071953480082866342)) (lf 6510321693) (lf 3195163)) (node (node (lf 1745045) (lf 131953610063926) (lf 1745045) (lf 1745045)) (node (lf 4362526767) (lf 1130525563669954602) (lf 4362526767) (lf 4362526767)) (lf 65428391780391) (lf 3457393)) (node (node (lf 88521223397517) (lf 8043681241621995257920) (lf 88521223397517) (lf 88521223397517)) (node (lf 127557845983368) (lf 101164196855816) (lf 127557845983368) (lf 127557845983368)) (lf 132507192090799) (lf 123151745236999))) (node (node (node (lf 1597587) (lf 123155772080156) (lf 1597587) (lf 1597587)) (node (lf 1035927981061849222) (lf 16845283364) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 1108007568621101206) (lf 972865486348402720) (lf 1108007568621101206) (lf 1108007568621101206)) (lf 140754267504860)) (node (node (lf 1695903) (lf 125355869110316) (lf 1695903) (lf 1695903)) (node (lf 132504104607889) (lf 1130496975293464602) (lf 132504104607889) (lf 132504104607889)) (lf 123710025195727) (lf 3260715)) (node (node (lf 12416376981) (lf 8486511180285328752694) (lf 12416376981) (lf 12416376981)) (node (lf 140750441873584) (lf 1130525565414785092) (lf 140750441873584) (lf 140750441873584)) (lf 132506789404873) (lf 3441021)) (node (node (lf 270367) (lf 8855419045659984740416) (lf 270367) (lf 270367)) (node (lf 647243) (lf 7969786148149640167432) (lf 647243) (lf 647243)) (lf 132507057856689) (lf 1035937874518523976))) (node (node (node (lf 1105927) (lf 11543085096) (lf 1105927) (lf 1105927)) (node (lf 1053937981860438154) (lf 137997836664840) (lf 1053937981860438154) (lf 1053937981860438154)) (node (lf 123709622509769) (lf 7969786164642314584102) (lf 123709622509769) (lf 123709622509769)) (lf 3252619)) (node (node (lf 11879456909) (lf 954863182198292534) (lf 11879456909) (lf 11879456909)) (node (lf 3691405351) (lf 137999447277600) (lf 3691405351) (lf 3691405351)) (lf 123710025179297) (lf 3342663)) (node (node (lf 14564139169) (lf 1080969471201902650) (lf 14564139169) (lf 14564139169)) (node (lf 125907571876035) (lf 630578719320277000) (lf 125907571876035) (lf 125907571876035)) (lf 131407411765419) (lf 1008892087498440732)) (node (node (lf 53330676293661) (lf 8043744296414825070664) (lf 53330676293661) (lf 53330676293661)) (node (lf 7584096329) (lf 999873890375745544) (lf 7584096329) (lf 7584096329)) (lf 2056419) (lf 981902375571374166))) (node (node (node (lf 352267) (lf 1008922871206674472) (lf 352267) (lf 352267)) (node (lf 1433647) (lf 1130514566540247052) (lf 1433647) (lf 1433647)) (node (lf 50033349713947) (lf 107764488126532) (lf 50033349713947) (lf 50033349713947)) (lf 3326221)) (node (node (lf 14161207443) (lf 8633941017687197483062) (lf 14161207443) (lf 14161207443)) (node (lf 2039993) (lf 1130496976098770982) (lf 2039993) (lf 2039993)) (lf 15772475619) (lf 3391835)) (node (node (lf 85232590957989897477251082) (lf 981901273039798330) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 98531217821735768226848774) (lf 7231799291609604079624) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (lf 16175177901) (lf 12214951990)) (node (node (lf 12953329809) (lf 136354072559706) (lf 12953329809) (lf 12953329809)) (node (lf 14295916691) (lf 972854491232124940) (lf 14295916691) (lf 14295916691)) (lf 7986798679) (lf 85765799608348)))) (node (node (node (node (lf 77978150488493595035746308) (lf 1026906483658801180) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 1368103) (lf 8265123247394833252438) (lf 1368103) (lf 1368103)) (node (lf 1761367) (lf 972859988790263830) (lf 1761367) (lf 1761367)) (lf 1153058409375531192)) (node (node (lf 1187979) (lf 7822284272944942678060) (lf 1187979) (lf 1187979)) (node (lf 62126769446957) (lf 1130496975025029142) (lf 62126769446957) (lf 62126769446957)) (lf 14832853149) (lf 3244321)) (node (node (lf 1237015) (lf 8486457137089800208438) (lf 1237015) (lf 1237015)) (node (lf 483375) (lf 138000521019440) (lf 483375) (lf 483375)) (lf 13208400242012121219110) (lf 3252619)) (node (node (lf 88521223348365) (lf 117660629778496) (lf 88521223348365) (lf 88521223348365)) (node (lf 12175256455500754599946) (lf 828753600028393480) (lf 12175256455500754599946) (lf 12175256455500754599946)) (lf 1080995317913796814) (lf 128649974464519))) (node (node (node (lf 1409359877) (lf 131951865233436) (lf 1409359877) (lf 1409359877)) (node (lf 26940786663433) (lf 138002266234954) (lf 26940786663433) (lf 26940786663433)) (node (lf 48934106603593) (lf 96761721258020) (lf 48934106603593) (lf 48934106603593)) (lf 210014640652382)) (node (node (lf 1140957193) (lf 7896161321232462676012) (lf 1140957193) (lf 1140957193)) (node (lf 1080969475564880016) (lf 137999044624410) (lf 1080969475564880016) (lf 1080969475564880016)) (lf 1008928926708973726) (lf 3260721)) (node (node (lf 14563942551) (lf 8634112154473037873206) (lf 14563942551) (lf 14563942551)) (node (lf 1597507) (lf 138003608223814) (lf 1597507) (lf 1597507)) (lf 1117024664621465828) (lf 3441023)) (node (node (lf 6375596059) (lf 9150593972437638709312) (lf 6375596059) (lf 6375596059)) (node (lf 5302214727) (lf 909828288926007304) (lf 5302214727) (lf 5302214727)) (lf 1085498367919587504) (lf 14362402902))) (node (node (node (lf 581639) (lf 981884780365135912) (lf 581639) (lf 581639)) (node (lf 26941055131685) (lf 138004279656456) (lf 26941055131685) (lf 26941055131685)) (node (lf 15101272277) (lf 127555698212902) (lf 15101272277) (lf 15101272277)) (lf 3482023)) (node (node (lf 1204243) (lf 1026920777309962294) (lf 1204243) (lf 1204243)) (node (lf 828762948696850582) (lf 138004279853088) (lf 828762948696850582) (lf 828762948696850582)) (lf 1013431976714764448) (lf 3178833)) (node (node (lf 972878685320429716) (lf 981894675969933370) (lf 972878685320429716) (lf 972878685320429716)) (node (lf 125908377182341) (lf 6124985639985762959368) (lf 125908377182341) (lf 125908377182341)) (lf 9224435015574619766954) (lf 1105960)) (node (node (lf 10625756967207516225552) (lf 8265123239698251857992) (lf 10625756967207516225552) (lf 10625756967207516225552)) (node (lf 1513271052682723344) (lf 1044946173351772168) (lf 1513271052682723344) (lf 1513271052682723344)) (lf 1859763) (lf 1035945571099918422))) (node (node (node (lf 1400971) (lf 1008926169741606952) (lf 1400971) (lf 1400971)) (node (lf 3154468903) (lf 1130485979774369812) (lf 3154468903) (lf 3154468903)) (node (lf 122610245066955) (lf 15570763846) (lf 122610245066955) (lf 122610245066955)) (lf 3260687)) (node (node (lf 1243008891726479364) (lf 7822320307239519846454) (lf 1243008891726479364) (lf 1243008891726479364)) (node (lf 3959840811) (lf 137999849930790) (lf 3959840811) (lf 3959840811)) (lf 15772442787) (lf 3440993)) (node (node (lf 120407060603027) (lf 1008923970718318650) (lf 120407060603027) (lf 120407060603027)) (node (lf 40136939708425) (lf 1044917586049024008) (lf 40136939708425) (lf 40136939708425)) (lf 7584211051) (lf 1035927978913873974)) (node (node (lf 1335331) (lf 131956697071716) (lf 1335331) (lf 1335331)) (node (lf 51132995625029) (lf 8781623033578455236620) (lf 51132995625029) (lf 51132995625029)) (lf 16712130775) (lf 7084324429206577840156)))) (node (node (node (node (lf 1335429) (lf 105563585773596) (lf 1335429) (lf 1335429)) (node (lf 56628540137507) (lf 9150639020528540401750) (lf 56628540137507) (lf 56628540137507)) (node (lf 52232641372183) (lf 972878684917268506) (lf 52232641372183) (lf 52232641372183)) (lf 761917)) (node (node (lf 1695889) (lf 8633941012189639344172) (lf 1695889) (lf 1695889)) (node (lf 91882494649641645491191824) (lf 1130514567211335702) (lf 91882494649641645491191824) (lf 91882494649641645491191824)) (lf 1008927827197329564) (lf 3309861)) (node (node (lf 84023517546408279781031942) (lf 8043744286519220420662) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 11732417493144888000542) (lf 138004279984176) (lf 11732417493144888000542) (lf 11732417493144888000542)) (lf 1071984270166999206) (lf 3449251)) (node (node (lf 720662262378037388) (lf 136352327729216) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 129207314800843) (lf 7969741112153366380552) (lf 129207314800843) (lf 129207314800843)) (lf 1076488969238724782) (lf 12886007872))) (node (node (node (lf 2483134469) (lf 8265096193911231774748) (lf 2483134469) (lf 2483134469)) (node (lf 58827831877675) (lf 1130485978969063432) (lf 58827831877675) (lf 58827831877675)) (node (lf 66526426882121) (lf 15570763812) (lf 66526426882121) (lf 66526426882121)) (lf 17248952545)) (node (node (lf 2214731785) (lf 9150539918246993887276) (lf 2214731785) (lf 2214731785)) (node (lf 1466531) (lf 138004279803930) (lf 1466531) (lf 1466531)) (lf 1843297) (lf 3244351)) (node (node (lf 10805747849) (lf 12885426234) (lf 10805747849) (lf 10805747849)) (node (lf 13624713411) (lf 1130525565817438282) (lf 13624713411) (lf 13624713411)) (lf 61030211084331) (lf 105562176487435)) (node (node (lf 10805829787) (lf 8855491103254022799424) (lf 10805829787) (lf 10805829787)) (node (lf 7449731143) (lf 882780298453483528) (lf 7449731143) (lf 7449731143)) (lf 974947) (lf 16107233392))) (node (node (node (lf 1122313) (lf 1053947873035026472) (lf 1122313) (lf 1122313)) (node (lf 24741897609229) (lf 1130488178260787212) (lf 24741897609229) (lf 24741897609229)) (node (lf 16711950553) (lf 127554489466918) (lf 16711950553) (lf 16711950553)) (lf 3227913)) (node (node (lf 3422773267) (lf 7379562420672666271798) (lf 3422773267) (lf 3422773267)) (node (lf 1107986675685179542) (lf 138000520839204) (lf 1107986675685179542) (lf 1107986675685179542)) (lf 1153045214430691488) (lf 3375445)) (node (node (lf 1269787) (lf 14630469690) (lf 1269787) (lf 1269787)) (node (lf 8412670170696942895236) (lf 7969660047360073564168) (lf 8412670170696942895236) (lf 8412670170696942895236)) (lf 7315742765) (lf 131950455947304)) (node (node (lf 12953329823) (lf 123159530176596) (lf 12953329823) (lf 12953329823)) (node (lf 5839167571) (lf 1044957168468213768) (lf 5839167571) (lf 5839167571)) (lf 958565) (lf 1008926172627337306))) (node (node (node (lf 9887580933094851559428) (lf 7379517379178834346028) (lf 9887580933094851559428) (lf 9887580933094851559428)) (node (lf 7449468967) (lf 1130494775867523092) (lf 7449468967) (lf 7449468967)) (node (lf 9224371956933029609626) (lf 1071975470918910040) (lf 9224371956933029609626) (lf 9224371956933029609626)) (lf 3195157)) (node (node (lf 10537312403) (lf 9150485880549023481910) (lf 10537312403) (lf 10537312403)) (node (lf 4362575931) (lf 138004279902246) (lf 4362575931) (lf 4362575931)) (lf 128108474425541) (lf 3457381)) (node (node (lf 981870491076804746) (lf 1053962166686400570) (lf 981870491076804746) (lf 981870491076804746)) (node (lf 5973286981) (lf 1044919785072312328) (lf 5973286981) (lf 5973286981)) (lf 7584211023) (lf 1080963975187660854)) (node (node (lf 3422871587) (lf 136355548954736) (lf 3422871587) (lf 3422871587)) (node (lf 102762974708232082422267924) (lf 747678906701889556) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (lf 1117028512710705334) (lf 8486276978811053899804))))) (node (node (node (node (node (lf 286725) (lf 7379517370382741323804) (lf 286725) (lf 286725)) (node (lf 12013887651) (lf 8265123246295321624660) (lf 12013887651) (lf 12013887651)) (node (lf 119311307415701) (lf 82468069998614) (lf 119311307415701) (lf 119311307415701)) (lf 206716307144792)) (node (node (lf 702640716170477700) (lf 954857684640153644) (lf 702640716170477700) (lf 702640716170477700)) (node (lf 11745452199) (lf 1130522263658627092) (lf 11745452199) (lf 11745452199)) (node (lf 6241869909) (lf 127558247759942) (lf 6241869909) (lf 6241869909)) (lf 3227927)) (node (node (lf 14295474325) (lf 125356540198966) (lf 14295474325) (lf 14295474325)) (node (lf 4094009373) (lf 138000118366250) (lf 4094009373) (lf 4094009373)) (lf 129757943210180) (lf 3441003)) (node (node (lf 15944730714125) (lf 1080992560946430010) (lf 15944730714125) (lf 15944730714125)) (node (lf 128107668906121) (lf 7969714090555602108424) (lf 128107668906121) (lf 128107668906121)) (lf 110620845065368920025317422) (lf 116557292929082))) (node (node (node (lf 1335435) (lf 116558702215196) (lf 1335435) (lf 1335435)) (node (lf 88859811120685952352403462) (lf 137997837049864) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 999917878962176150) (lf 747685503771656224) (lf 999917878962176150) (lf 999917878962176150)) (lf 2105581)) (node (node (lf 1433735) (lf 117659287601196) (lf 1433735) (lf 1433735)) (node (lf 106114751766673) (lf 1130491477735243802) (lf 106114751766673) (lf 106114751766673)) (lf 6376087639) (lf 3309863)) (node (node (lf 7896026205551422750854) (lf 8486484158687564480566) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 141300197695665) (lf 138003608961118) (lf 141300197695665) (lf 141300197695665)) (lf 136904835916005) (lf 3375485)) (node (node (lf 1302559) (lf 8265105220901695832128) (lf 1302559) (lf 1302559)) (node (lf 1053962173196812426) (lf 828759097586614280) (lf 1053962173196812426) (lf 1053962173196812426)) (lf 141303419363561) (lf 981894678989979720))) (node (node (node (lf 10000375941) (lf 8634085118581622439964) (lf 10000375941) (lf 10000375941)) (node (lf 129204361732267) (lf 1130496974085505032) (lf 129204361732267) (lf 129204361732267)) (node (lf 123709622509781) (lf 999917870841004068) (lf 123709622509781) (lf 123709622509781)) (lf 3187075)) (node (node (lf 401425) (lf 864791188308705334) (lf 401425) (lf 401425)) (node (lf 1458324) (lf 1130500274231050272) (lf 1458324) (lf 1458324)) (lf 12986944728738600517664) (lf 3227975)) (node (node (lf 14564139157) (lf 1026926274868150330) (lf 14564139157) (lf 14564139157)) (node (lf 1613893) (lf 1130534363252768862) (lf 1613893) (lf 1613893)) (lf 13355938164705535475786) (lf 900805696441352220)) (node (node (lf 14966579351) (lf 8265096218100487585864) (lf 14966579351) (lf 14966579351)) (node (lf 130856783569098) (lf 8781532959386884407304) (lf 130856783569098) (lf 130856783569098)) (lf 2023651) (lf 1035944471588290644))) (node (node (node (lf 900799099506311300) (lf 15301640232) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 1062946280693907596) (lf 1130500272888872972) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 51133398212635) (lf 972874282441424944) (lf 51133398212635) (lf 51133398212635)) (lf 3244301)) (node (node (lf 14161191059) (lf 8265006136212335362102) (lf 14161191059) (lf 14161191059)) (node (lf 12953526455) (lf 138003608223780) (lf 12953526455) (lf 12953526455)) (lf 15772459235) (lf 3359063)) (node (node (lf 50031738707987) (lf 16107044922) (lf 50031738707987) (lf 50031738707987)) (node (lf 56630687883331) (lf 6124994647185017716744) (lf 56630687883331) (lf 56630687883331)) (lf 15906726117) (lf 100064618299446)) (node (node (lf 15100813469) (lf 125358687682646) (lf 15100813469) (lf 15100813469)) (node (lf 14430150867) (lf 792710504929165324) (lf 14430150867) (lf 14430150867)) (lf 8121147447) (lf 1035953267681312868)))) (node (node (node (node (lf 286739) (lf 10469457948) (lf 286739) (lf 286739)) (node (lf 10773096719422698307588) (lf 8855491114249139077204) (lf 10773096719422698307588) (lf 10773096719422698307588)) (node (lf 972894631594852500) (lf 972878684648833046) (lf 972894631594852500) (lf 972894631594852500)) (lf 136904835801273)) (node (node (lf 647185) (lf 1053936877918699564) (lf 647185) (lf 647185)) (node (lf 1450033) (lf 1130491477466808342) (lf 1450033) (lf 1450033)) (lf 6241820701) (lf 3244315)) (node (node (lf 10537312389) (lf 136351656640566) (lf 10537312389) (lf 10537312389)) (node (lf 532535) (lf 138004279935018) (lf 532535) (lf 532535)) (lf 61029808136231) (lf 3482023)) (node (node (lf 121506840682651) (lf 8265042170506912530496) (lf 121506840682651) (lf 121506840682651)) (node (lf 1663051) (lf 74771488604168) (lf 1663051) (lf 1663051)) (lf 132507192058063) (lf 125351036928007))) (node (node (node (lf 1597603) (lf 125354795368476) (lf 1597603) (lf 1597603)) (node (lf 1035927981531652230) (lf 138000118751274) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 1108007568553951382) (lf 999887084515278880) (lf 1108007568553951382) (lf 1108007568553951382)) (lf 974959)) (node (node (lf 1695919) (lf 128654404042796) (lf 1695919) (lf 1695919)) (node (lf 864788446912544912) (lf 1130500273828397082) (lf 864788446912544912) (lf 864788446912544912)) (lf 123710025162959) (lf 3309867)) (node (node (lf 14563860629) (lf 8634085132875273601078) (lf 14563860629) (lf 14563860629)) (node (lf 140750441873568) (lf 1130534361507938372) (lf 140750441873568) (lf 140750441873568)) (lf 136905372803301) (lf 3359103)) (node (node (lf 6375612447) (lf 9150566950839874437184) (lf 6375612447) (lf 6375612447)) (node (lf 647239) (lf 8191147077034557440008) (lf 647239) (lf 647239)) (lf 141303419314353) (lf 1080973870792310856))) (node (node (node (lf 73735) (lf 100059450884136) (lf 73735) (lf 73735)) (node (lf 1053936882281627786) (lf 1130514566271811592) (lf 1053936882281627786) (lf 1053936882281627786)) (node (lf 15101272279) (lf 101166210400294) (lf 15101272279) (lf 15101272279)) (lf 3285391)) (node (node (lf 10805715081) (lf 963870381587251254) (lf 10805715081) (lf 10805715081)) (node (lf 3691307031) (lf 1130514567882424352) (lf 3691307031) (lf 3691307031)) (lf 141302345490593) (lf 3195211)) (node (node (lf 14564139145) (lf 1116998268757737530) (lf 14564139145) (lf 14564139145)) (node (lf 125908377182403) (lf 7969624018563054534664) (lf 125908377182403) (lf 125908377182403)) (lf 9224444023324234498250) (lf 1116978478555529244)) (node (node (lf 10625612834976808796176) (lf 8265105225299742343240) (lf 10625612834976808796176) (lf 10625612834976808796176)) (node (lf 6510157841) (lf 127552476200968) (lf 6510157841) (lf 6510157841)) (lf 2056403) (lf 1008923973335646294))) (node (node (node (lf 614411) (lf 1117009263874179112) (lf 614411) (lf 614411)) (node (lf 3288719399) (lf 1130522263121756172) (lf 3288719399) (lf 3288719399)) (node (lf 12765570287955625001034) (lf 127556503666756) (lf 12765570287955625001034) (lf 12765570287955625001034)) (lf 3162383)) (node (node (lf 12013756563) (lf 8855301946572114755638) (lf 12013756563) (lf 12013756563)) (node (lf 16711688377) (lf 1130500274633703462) (lf 16711688377) (lf 16711688377)) (lf 15504007363) (lf 3277151)) (node (node (lf 85232590957989897410068490) (lf 1008922871206674490) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 98531217821735768159698950) (lf 675614715594063880) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (lf 15906676909) (lf 954863185621057590)) (node (node (lf 15100813457) (lf 128657893703776) (lf 15100813457) (lf 15100813457)) (node (lf 14698602707) (lf 999876089399001100) (lf 14698602707) (lf 14698602707)) (lf 7986798647) (lf 10469310492)))) (node (node (node (node (lf 1106053) (lf 1035913683047759900) (lf 1106053) (lf 1106053)) (node (lf 30239321546787) (lf 8634085150467459645526) (lf 30239321546787) (lf 30239321546787)) (node (lf 52232775721031) (lf 999881586957139990) (lf 52232775721031) (lf 52232775721031)) (lf 2056427)) (node (node (lf 1187975) (lf 7896071249239915102252) (lf 1187975) (lf 1187975)) (node (lf 62126769446953) (lf 1130500273559961622) (lf 62126769446953) (lf 62126769446953)) (lf 15101305045) (lf 3277089)) (node (node (lf 10256632915856606773254) (lf 8634031089679745056822) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 483359) (lf 1130514568956166192) (lf 483359) (lf 483359)) (lf 135805726957799) (lf 3375481)) (node (node (lf 121506840682645) (lf 119859653066816) (lf 121506840682645) (lf 121506840682645)) (node (lf 12175328513094792527882) (lf 7231871349203642138632) (lf 12175328513094792527882) (lf 12175328513094792527882)) (lf 1080995317913796782) (lf 128652189450298))) (node (node (node (lf 2483101701) (lf 136349911810076) (lf 2483101701) (lf 2483101701)) (node (lf 26940786647049) (lf 138003608412254) (lf 26940786647049) (lf 26940786647049)) (node (lf 66526426882133) (lf 972874282441244708) (lf 66526426882133) (lf 66526426882133)) (lf 17249018097)) (node (node (lf 2214731789) (lf 8265096202707324796972) (lf 2214731789) (lf 2214731789)) (node (lf 1080969475564863632) (lf 1130514567479771162) (lf 1080969475564863632) (lf 1080969475564863632)) (lf 1008928926708908190) (lf 3309873)) (node (node (lf 12416376969) (lf 8855473083357955145782) (lf 12416376969) (lf 12416376969)) (node (lf 4765294659) (lf 16846225478) (lf 4765294659) (lf 4765294659)) (lf 1117024664621465800) (lf 85770966892555)) (node (node (lf 253975) (lf 8634112159970596012096) (lf 253975) (lf 253975)) (node (lf 6375989323) (lf 972878683709308936) (lf 6375989323) (lf 6375989323)) (lf 1153054011731837104) (lf 14630871130))) (node (node (node (lf 1122439) (lf 105557411708968) (lf 1122439) (lf 1122439)) (node (lf 33538393350187) (lf 1130534357481406472) (lf 33538393350187) (lf 33538393350187)) (node (lf 14564368585) (lf 882796791127900198) (lf 14564368585) (lf 14564368585)) (lf 3514795)) (node (node (lf 1543675923) (lf 1035927976698921014) (lf 1543675923) (lf 1543675923)) (node (lf 1107986675685277862) (lf 1130534359092019232) (lf 1107986675685277862) (lf 1107986675685277862)) (lf 9445746397716005191840) (lf 3211601)) (node (node (lf 972878684649324680) (lf 1008916274136809530) (lf 972878684649324680) (lf 972878684649324680)) (node (lf 1026937276696404162) (lf 828743704423596040) (lf 1026937276696404162) (lf 1026937276696404162)) (lf 1941613) (lf 116557292929064)) (node (node (lf 10805829789) (lf 8634085142770878251080) (lf 10805829789) (lf 10805829789)) (node (lf 1513271053890732048) (lf 8191327221019652587528) (lf 1513271053890732048) (lf 1513271053890732048)) (lf 1728691) (lf 1035945568885194763))) (node (node (node (lf 1663115) (lf 1117015860944044072) (lf 1663115) (lf 1663115)) (node (lf 385067) (lf 1130488178797658132) (lf 385067) (lf 385067)) (node (lf 122610245001371) (lf 972888582535184458) (lf 122610245001371) (lf 122610245001371)) (lf 3293455)) (node (node (lf 10182981046450943836164) (lf 7896107283534492270646) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 3959840795) (lf 1130514568285077542) (lf 3959840795) (lf 3959840795)) (lf 1876069) (lf 3490145)) (node (node (lf 711654513434574986) (lf 1008926169741606970) (lf 711654513434574986) (lf 711654513434574986)) (node (lf 5973286983) (lf 7231817306008113594376) (lf 5973286983) (lf 5973286983)) (lf 62129856929871) (lf 1053942375476805639)) (node (node (lf 2617548835) (lf 136354743648356) (lf 2617548835) (lf 2617548835)) (node (lf 48933972254741) (lf 675621312663830548) (lf 48933972254741) (lf 48933972254741)) (lf 16712130743) (lf 94568469331996)))) (node (node (node (node (lf 1597573) (lf 8043645193033766928412) (lf 1597573) (lf 1597573)) (node (lf 88858040197222780681601030) (lf 9150666042126304673878) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 103367511432038939215151174) (lf 8781623041275036631066) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (lf 1711431637323710524)) (node (node (lf 1302667) (lf 9150449846254446313516) (lf 1302667) (lf 1302667)) (node (lf 91882494649641645491159056) (lf 1130522263792844822) (lf 91882494649641645491159056) (lf 91882494649641645491159056)) (lf 1826911) (lf 3162407)) (node (node (lf 14429642899) (lf 8265105215404137693238) (lf 14429642899) (lf 14429642899)) (node (lf 1581121) (lf 1130534360165761072) (lf 1581121) (lf 1581121)) (lf 1108013067185963174) (lf 3473785)) (node (node (lf 990879889489084564) (lf 7896161332227578953792) (lf 990879889489084564) (lf 990879889489084564)) (node (lf 129207314768067) (lf 8191102041038283653128) (lf 129207314768067) (lf 129207314768067)) (lf 1974385) (lf 1008911878707740736))) (node (node (node (lf 2483200005) (lf 8634031075386093895708) (lf 2483200005) (lf 2483200005)) (node (lf 90067113590792198824411146) (lf 1130488177992351752) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 53332287332425) (lf 107756837699620) (lf 53332287332425) (lf 53332287332425)) (lf 17248952513)) (node (node (lf 3288473609) (lf 8265105209906579554348) (lf 3288473609) (lf 3288473609)) (node (lf 1466515) (lf 1130534358689366042) (lf 1466515) (lf 1466515)) (lf 6510338137) (lf 3277119)) (node (node (lf 12416458901) (lf 954868679756480570) (lf 12416458901) (lf 12416458901)) (node (lf 14161584323) (lf 138004280197194) (lf 14161584323) (lf 14161584323)) (lf 59930564976683) (lf 109960223064075)) (node (node (lf 10805829783) (lf 9150639008433912496192) (lf 10805829783) (lf 10805829783)) (node (lf 7449862223) (lf 7453367386077380771848) (lf 7449862223) (lf 7449862223)) (lf 974931) (lf 16644104312))) (node (node (node (lf 9740061023700435124228) (lf 1080969471201902632) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 26941055082509) (lf 1130491476795719692) (lf 26941055082509) (lf 26941055082509)) (node (lf 16711885001) (lf 8191327237512327004198) (lf 16711885001) (lf 16711885001)) (lf 3260681)) (node (node (lf 5570256915) (lf 105565330604086) (lf 5570256915) (lf 5570256915)) (node (lf 1107986125593821334) (lf 16845832228) (lf 1107986125593821334) (lf 1107986125593821334)) (lf 6913040483) (lf 3391829)) (node (node (lf 50029859676187) (lf 15033172026) (lf 50029859676187) (lf 50029859676187)) (node (lf 1026937276495052932) (lf 8191020976244990836744) (lf 1026937276495052932) (lf 1026937276495052932)) (lf 7584194661) (lf 94561892663303)) (node (node (lf 15100813471) (lf 125358553464916) (lf 15100813471) (lf 15100813471)) (node (lf 6107603027) (lf 8781650052977196253192) (lf 6107603027) (lf 6107603027)) (lf 958549) (lf 1026943869403299936))) (node (node (node (lf 9887652990688889487364) (lf 100067101294636) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 909359) (lf 1130496974890811412) (lf 909359) (lf 909359)) (node (lf 9224362949183415074970) (lf 127558248497246) (lf 9224362949183415074970) (lf 9224362949183415074970)) (lf 3227925)) (node (node (lf 117108525670547) (lf 116560447045686) (lf 117108525670547) (lf 117108525670547)) (node (lf 4094124077) (lf 1130534359494672422) (lf 4094124077) (lf 4094124077)) (lf 130307766132933) (lf 3408231)) (node (node (lf 981871590588432522) (lf 1080983764853276730) (lf 981871590588432522) (lf 981871590588432522)) (node (lf 4899512329) (lf 6125039683181291503624) (lf 4899512329) (lf 4899512329)) (lf 7449960551) (lf 1116992772206690358)) (node (node (lf 6644097059) (lf 8265105231896812109908) (lf 6644097059) (lf 6644097059)) (node (lf 102762974726248130400518164) (lf 101165002440724) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (lf 2039929) (lf 8633850931400998748188))))) (node (node (node (node (node (lf 548869) (lf 100066027552796) (lf 548869) (lf 548869)) (node (lf 15235113123) (lf 8634085149367948017748) (lf 15235113123) (lf 15235113123)) (node (lf 121510330671253) (lf 828753600967917590) (lf 121510330671253) (lf 121510330671253)) (lf 141303956300009)) (node (node (lf 774698310208405636) (lf 981879282807029804) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 16040452267) (lf 1130525562193559572) (lf 16040452267) (lf 16040452267)) (node (lf 6241869853) (lf 8191327257303536304202) (lf 6241869853) (lf 6241869853)) (lf 3277079)) (node (node (lf 1220741) (lf 126456051843126) (lf 1220741) (lf 1220741)) (node (lf 4362559543) (lf 1130514568553513002) (lf 4362559543) (lf 4362559543)) (lf 1892455) (lf 3211631)) (node (node (lf 18143888187405) (lf 109964048269376) (lf 18143888187405) (lf 18143888187405)) (node (lf 127557845983428) (lf 8191075019440519381000) (lf 127557845983428) (lf 127557845983428)) (lf 132507192090855) (lf 117656804573242))) (node (node (node (lf 1597579) (lf 117658213859356) (lf 1597579) (lf 1597579)) (node (lf 819750800901554310) (lf 137999045009434) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 9076798002144061571222) (lf 101165807747104) (lf 9076798002144061571222) (lf 9076798002144061571222)) (lf 2105565)) (node (node (lf 1695879) (lf 119858310889516) (lf 1695879) (lf 1695879)) (node (lf 132504104607917) (lf 137999044345882) (lf 132504104607917) (lf 132504104607917)) (lf 105784551419033653416149022) (lf 3195179)) (node (node (lf 10805764245) (lf 8634058111277509328950) (lf 10805764245) (lf 10805764245)) (node (lf 141300197630113) (lf 138004682702958) (lf 141300197630113) (lf 141300197630113)) (lf 128108608659657) (lf 3391869)) (node (node (lf 2214846491) (lf 8265123235300205346880) (lf 2214846491) (lf 2214846491)) (node (lf 8634058124478159274122) (lf 7231916385199915925512) (lf 8634058124478159274122) (lf 8634058124478159274122)) (lf 132507192074417) (lf 1008916276754251848))) (node (node (node (lf 13221601413) (lf 9150638988642703196188) (lf 13221601413) (lf 13221601413)) (node (lf 129204227498147) (lf 1130500272620437512) (lf 129204227498147) (lf 129204227498147)) (node (lf 119311441764553) (lf 1071975465952673828) (lf 119311441764553) (lf 119311441764553)) (lf 3195139)) (node (node (lf 9731940489) (lf 900819985864540214) (lf 9731940489) (lf 9731940489)) (node (lf 1507476) (lf 138001058627616) (lf 1507476) (lf 1507476)) (lf 123710025212121) (lf 3260743)) (node (node (lf 12416458889) (lf 1035933474257109050) (lf 12416458889) (lf 12416458889)) (node (lf 55531042021443) (lf 828739306377019400) (lf 55531042021443) (lf 55531042021443)) (lf 13355938164705535475754) (lf 954848891969896476)) (node (node (lf 999887088878043286) (lf 8634031099575349706824) (lf 999887088878043286) (lf 999887088878043286)) (node (lf 6510207049) (lf 909801896486158344) (lf 6510207049) (lf 6510207049)) (lf 2023635) (lf 1080980467862077524))) (node (node (node (lf 106507) (lf 16107044904) (lf 106507) (lf 106507)) (node (lf 129753983303820) (lf 1130511268005314572) (lf 129753983303820) (lf 129753983303820)) (node (lf 52232909905995) (lf 8191327243009885143088) (lf 52232909905995) (lf 52232909905995)) (lf 3260685)) (node (node (lf 10403111059) (lf 8412580088802280210486) (lf 10403111059) (lf 10403111059)) (node (lf 1581241) (lf 16846225444) (lf 1581241) (lf 1581241)) (lf 15369789635) (lf 3490135)) (node (node (lf 85231410240267290920763402) (lf 16643981370) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 98530627489893313900199942) (lf 6493929528659879837704) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (lf 15906726061) (lf 864791188308672523)) (node (node (lf 123705863938193) (lf 123159932829786) (lf 123705863938193) (lf 123705863938193)) (node (lf 14698586323) (lf 101164465569804) (lf 14698586323) (lf 14698586323)) (lf 974951) (lf 1080990363466727526)))) (node (node (node (node (lf 548883) (lf 954848888547131420) (lf 548883) (lf 548883)) (node (lf 88255274378863047984037892) (lf 9150639019429028773972) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 990909030104334484) (lf 999900282413105174) (lf 990909030104334484) (lf 990909030104334484)) (lf 1153058410315186360)) (node (node (lf 647199) (lf 1080958476085575724) (lf 647199) (lf 647199)) (node (lf 35737416605737) (lf 137998775910422) (lf 35737416605737) (lf 35737416605737)) (lf 15101305051) (lf 3178785)) (node (node (lf 14295474325) (lf 7896161326730020814902) (lf 14295474325) (lf 14295474325)) (node (lf 3959873583) (lf 1130534359763107882) (lf 3959873583) (lf 3959873583)) (lf 65427854647335) (lf 3359091)) (node (node (lf 86322065875085) (lf 9150485886046581620800) (lf 86322065875085) (lf 86322065875085)) (node (lf 58829979639883) (lf 972852292208590856) (lf 58829979639883) (lf 58829979639883)) (lf 131407411994831) (lf 126452897726522))) (node (node (node (lf 7158066364012550996100) (lf 126454307012636) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 26940786663461) (lf 138000521404464) (lf 26940786663461) (lf 26940786663461)) (node (lf 1777753) (lf 91264163037220) (lf 1777753) (lf 1777753)) (lf 974943)) (node (node (lf 7600842271574581133446) (lf 131952938975276) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 1080969475564880044) (lf 138001058578458) (lf 1080969475564880044) (lf 1080969475564880044)) (lf 122610245099727) (lf 3178801)) (node (node (lf 10805764233) (lf 8855446061760190873654) (lf 10805764233) (lf 10805764233)) (node (lf 140750441808032) (lf 138002265882694) (lf 140750441808032) (lf 140750441808032)) (lf 132506789388489) (lf 3383707)) (node (node (lf 2080595991) (lf 8486511185782886891584) (lf 2080595991) (lf 2080595991)) (node (lf 778319) (lf 882806691161735176) (lf 778319) (lf 778319)) (lf 1153054011731837160) (lf 1117002667811340360))) (node (node (node (lf 188423) (lf 864791188308672552) (lf 188423) (lf 188423)) (node (lf 1053937981793255562) (lf 1130522262853320712) (lf 1053937981793255562) (lf 1053937981793255562)) (node (lf 14564384969) (lf 972878685722574886) (lf 14564384969) (lf 14564384969)) (lf 3318163)) (node (node (lf 11879456905) (lf 981884780365168694) (lf 11879456905) (lf 11879456905)) (node (lf 7986405415) (lf 1130522264463933472) (lf 7986405415) (lf 7986405415)) (lf 141302345441441) (lf 3293515)) (node (node (lf 828750302433935496) (lf 13422362682) (lf 828750302433935496) (lf 828750302433935496)) (node (lf 125908377215173) (lf 5534689829625983565832) (lf 125908377215173) (lf 125908377215173)) (lf 9224444023324234498218) (lf 3892641799)) (node (node (lf 10625756950164884652048) (lf 8634040106774604464200) (lf 10625756950164884652048) (lf 10625756950164884652048)) (node (lf 7583899665) (lf 7969903241739952013320) (lf 7583899665) (lf 7583899665)) (lf 2056371) (lf 1008923970718318603))) (node (node (node (lf 1155211) (lf 1008923970718318632) (lf 1155211) (lf 1155211)) (node (lf 401455) (lf 1130525561656688652) (lf 401455) (lf 401455)) (node (lf 12765570287955625000986) (lf 118759604551750) (lf 12765570287955625000986) (lf 12765570287955625000986)) (lf 3211535)) (node (node (lf 1220629) (lf 9150449851752004452406) (lf 1220629) (lf 1220629)) (node (lf 4094124075) (lf 138001058676774) (lf 4094124075) (lf 4094124075)) (lf 15504007331) (lf 3318163)) (node (node (lf 87421711769747) (lf 1117009263874179130) (lf 87421711769747) (lf 87421711769747)) (node (lf 1646665) (lf 7969669054559328321544) (lf 1646665) (lf 1646665)) (lf 1957999) (lf 963870384875814966)) (node (node (lf 15101075617) (lf 136354475212896) (lf 15101075617) (lf 15101075617)) (node (lf 8043744303020015894674) (lf 127552744636428) (lf 8043744303020015894674) (lf 8043744303020015894674)) (lf 7986667575) (lf 6715389547731715719196)))) (node (node (node (node (lf 1138821) (lf 1053928081825677340) (lf 1138821) (lf 1138821)) (node (lf 30239724216359) (lf 8855446079352376918102) (lf 30239724216359) (lf 30239724216359)) (node (lf 52232775720983) (lf 127553415725078) (lf 52232775720983) (lf 52232775720983)) (lf 2056411)) (node (node (lf 1302673) (lf 8043645201829859950636) (lf 1302673) (lf 1302673)) (node (lf 91880723694654925561987088) (lf 138001058545686) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (lf 15101304989) (lf 3178789)) (node (node (lf 10256777031044682629126) (lf 8855392018564662329398) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 450607) (lf 1130522265537675312) (lf 450607) (lf 450607)) (lf 131407277777063) (lf 3408249)) (node (node (lf 121506840682637) (lf 123158187999296) (lf 121506840682637) (lf 121506840682637)) (node (lf 12175328519692063694858) (lf 747672309632122888) (lf 12175328519692063694858) (lf 12175328519692063694858)) (lf 1080995317913600174) (lf 136348502523962))) (node (node (node (lf 4630585349) (lf 7896161312436369653788) (lf 4630585349) (lf 4630585349)) (node (lf 1400875) (lf 1130480481410842632) (lf 1400875) (lf 1400875)) (node (lf 53332287348809) (lf 12348604452) (lf 53332287348809) (lf 53332287348809)) (lf 17249018081)) (node (node (lf 3288473613) (lf 8634031084182186917932) (lf 3288473613) (lf 3288473613)) (node (lf 1466419) (lf 1130522264061280282) (lf 1466419) (lf 1466419)) (lf 1008928926440472734) (lf 3391803)) (node (node (lf 14563860617) (lf 9150639002936354357302) (lf 14563860617) (lf 14563860617)) (node (lf 5033746499) (lf 138004682096710) (lf 5033746499) (lf 5033746499)) (lf 1117024664621449416) (lf 100064618266635)) (node (node (lf 6375596055) (lf 8855473088855513284672) (lf 6375596055) (lf 6375596055)) (node (lf 7449731147) (lf 999900281473581064) (lf 7449731147) (lf 7449731147)) (lf 1153054011731804336) (lf 15033491552))) (node (node (node (lf 1237127) (lf 119852807700520) (lf 1237127) (lf 1237127)) (node (lf 26941055131661) (lf 1130484879725854732) (lf 26941055131661) (lf 26941055131661)) (node (lf 16711885013) (lf 972868784883286054) (lf 16711885013) (lf 16711885013)) (lf 3178761)) (node (node (lf 1812111379) (lf 1053942375476838454) (lf 1812111379) (lf 1812111379)) (node (lf 1107986675685277846) (lf 137999849668644) (lf 1107986675685277846) (lf 1107986675685277846)) (lf 1153045214564941984) (lf 3244369)) (node (node (lf 972878685320429704) (lf 1117002666804314170) (lf 972878685320429704) (lf 972878685320429704)) (node (lf 954873085387358340) (lf 7231790284410349322248) (lf 954873085387358340) (lf 954873085387358340)) (lf 7584194667) (lf 117656804573224)) (node (node (lf 106113677910173) (lf 9150593976835685220424) (lf 106113677910173) (lf 106113677910173)) (node (lf 12396716473472877395984) (lf 1044953869933281288) (lf 12396716473472877395984) (lf 12396716473472877395984)) (lf 1126035161941164210) (lf 1080981567373705302))) (node (node (node (lf 1155085) (lf 819749694074175532) (lf 1155085) (lf 1155085)) (node (lf 7449468971) (lf 1130491477332590612) (lf 7449468971) (lf 7449468971)) (node (lf 9224371956933029675210) (lf 999917876880851032) (lf 9224371956933029675210) (lf 9224371956933029675210)) (lf 3326223)) (node (node (lf 1220755) (lf 8265042165009354391606) (lf 1220755) (lf 1220755)) (node (lf 3959775259) (lf 1130522264866586662) (lf 3959775259) (lf 3959775259)) (lf 13134604257418382426180) (lf 3514795)) (node (node (lf 8043492070650799079562) (lf 1026940568519524410) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 4899528713) (lf 693629114103578632) (lf 4899528713) (lf 4899528713)) (lf 62129856929839) (lf 1053942375476805643)) (node (node (lf 2885984291) (lf 131957099724906) (lf 2885984291) (lf 2885984291)) (node (lf 102762974726248130400632900) (lf 720657308937617428) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (lf 16577781975) (lf 7822194192156302082076)))) (node (node (node (node (lf 1204359) (lf 8633941003393546321948) (lf 1204359) (lf 1204359)) (node (lf 88859811084653856798556166) (lf 8855473103149164445786) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 103367511405016791359471638) (lf 101165807468576) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (lf 2105595)) (node (node (lf 1433739) (lf 109962706092076) (lf 1433739) (lf 1433739)) (node (lf 106114751783085) (lf 1130525562327777302) (lf 106114751783085) (lf 106114751783085)) (lf 53332690034775) (lf 3211559)) (node (node (lf 12282224791) (lf 8486466144289054965814) (lf 12282224791) (lf 12282224791)) (node (lf 4362575921) (lf 16845832262) (lf 4362575921) (lf 4362575921)) (lf 1108016365787996326) (lf 3506553)) (node (node (lf 990879889489084556) (lf 8265096213702441074752) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 981897982089117834) (lf 8781397851398063046664) (lf 981897982089117834) (lf 981897982089117834)) (lf 62129856946225) (lf 1080969472745799744))) (node (node (node (lf 9463472261) (lf 8265105201110486532124) (lf 9463472261) (lf 9463472261)) (node (lf 90068884478223274941366282) (lf 1130491476527284232) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 66526963769429) (lf 111055641034788) (lf 66526963769429) (lf 66526963769429)) (lf 17248821441)) (node (node (lf 139273) (lf 8634058105779951190060) (lf 139273) (lf 139273)) (node (lf 12282388627) (lf 137999446999072) (lf 12282388627) (lf 12282388627)) (lf 53332690018337) (lf 3350935)) (node (node (lf 14563942549) (lf 963875879145439290) (lf 14563942549) (lf 14563942549)) (node (lf 15235326147) (lf 1130534361910591562) (lf 15235326147) (lf 15235326147)) (lf 61030076801099) (lf 1105931)) (node (node (lf 14966595743) (lf 125357748158536) (lf 14966595743) (lf 14966595743)) (node (lf 14966972619) (lf 7969876220142187741192) (lf 14966972619) (lf 14966972619)) (lf 811091) (lf 963886877550231636))) (node (node (node (lf 9740205138888510980100) (lf 13422362664) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 59926672416805) (lf 137998104821772) (lf 59926672416805) (lf 59926672416805)) (node (lf 9150593986187843240136) (lf 101166881488944) (lf 9150593986187843240136) (lf 9150593986187843240136)) (lf 3293449)) (node (node (lf 10134659219) (lf 7822284278442500816950) (lf 10134659219) (lf 10134659219)) (node (lf 12953526455) (lf 138001863180324) (lf 12953526455) (lf 12953526455)) (lf 7181475939) (lf 3424597)) (node (node (lf 50029725442067) (lf 15301640250) (lf 50029725442067) (lf 50029725442067)) (node (lf 1026937276696404100) (lf 1044916486537379848) (lf 1026937276696404100) (lf 1026937276696404100)) (lf 7584194605) (lf 900814492534374444)) (node (node (lf 123708011454623) (lf 126458065109076) (lf 123708011454623) (lf 123708011454623)) (node (lf 5704933443) (lf 675616914617319436) (lf 5704933443) (lf 5704933443)) (lf 991351) (lf 1035951068658057312))) (node (node (node (lf 95118293082253) (lf 8855256905078282829868) (lf 95118293082253) (lf 95118293082253)) (node (lf 11879702699) (lf 1130500273425743892) (lf 11879702699) (lf 11879702699)) (node (lf 9224371956382669815962) (lf 972885277557702724) (lf 9224371956382669815962) (lf 9224371956382669815962)) (lf 3277077)) (node (node (lf 14295408787) (lf 117659958689846) (lf 14295408787) (lf 14295408787)) (node (lf 4094124061) (lf 1130500274902138922) (lf 4094124061) (lf 4094124061)) (lf 1062977070778040516) (lf 3457383)) (node (node (lf 1286173) (lf 1117015860944044090) (lf 1286173) (lf 1286173)) (node (lf 5973286921) (lf 828750301493461000) (lf 5973286921) (lf 5973286921)) (lf 61030076833871) (lf 105557411708939)) (node (node (lf 11476983971) (lf 8634040113371674230868) (lf 11476983971) (lf 11476983971)) (node (lf 119311307530437) (lf 882786895523250196) (lf 119311307530437) (lf 119311307530437)) (lf 1693419988264583256) (lf 8855211860285916020764))))))
set_option maxRecDepth 524288 in
private def p26525 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0xcc53c4d939a8a19926c8c0d90229363e17b823c9b1b03440dd8cb9003e00a466480710b9e170c16e8281045202bc2c682b2922b24540484d7b8bb235ea2c6c58d0b96170c28c417980e2188c30b8281055a025c0658179197203840d14d8b8c421854134826704fe093a53ac61514e936260f48d8105c233242e785c305ad1ade39486b69b0f013405d81a9039a04544db86929b0b188c30b861f09b612c26bcc6230b86187c30a85cd1af119ae35f866a9b071bbc3344d8183d20b8455746518ca21b6253ac1ff050a093a496ccc90c2a02ac0e1859712432a7c3bcc63115451dde14082268eeb180438dc61d0e2e1ca439341e983d20c4438d42ed885a04cc21141e985da1c6c6b58d710c2e18543ba8777124e1de41898315124207a40f181db03de05e44968a75094200cc55c84b507522acc05f8d7f86ee33060488cc100bd07a66bf871b0c2a0c5418987790c2e249c3bb8d6b1ae228f466481bb1972338c51d817901a628dc0f4892d094229245288323096a12c452383a9082602dc69f4d7f85da173c0a382c2926f006401f81a302f524866b58d710c3e35b2176c71b0c2e35fc0388cc901c205ec65c818903860bb248ac7090ce50bb66b58d710c3e0cb42e185cd020a0bb40a284270622185c30a8927122a24dc49084a5086a2d026bfcd6b1ae20b9c5574d7d8c3e04ec0a0832c8f2b04ac093832c8e3718543ca8d6b1ae20b9c30b861f155e1c6c19646558caa1b8a652cca5098935ee2ef86009af312fc20b849d084e135450a4d7785ce0b02375c7310e521baa38dc1bb03c605e238cc71b0e311b7639486dc9aeb113426a4d6d85ce0cb26b5c31d0c2a35b46b54d718c2a35c26b9c5a11309226e30a888d0612226a6b8cd6d129135be0288615199608746888aaa9adb0c4430a830911d535ae18688d69ad316742ca4d6780e21854126824b005202a465c4d658376338a664c1c11991063e038861701c2063c0bd4ced819233b26b1caab0a822ad2259c4b31479358630f86210c2a0f0c2dc85969abf0cdc0094d5d87722bca6adc23515ad356604b809d1975295e6ac8d5b14ae060452d4d5b830e060c53a4d5994ee2a940c28a5c9aaf18542ca859b0b3a0ea414d4d55959a06a454d464d8c9a160a6a9c11501b2035453a458380a219cc35180910b06089266fc09119be1a9a6a8c3a91a6a34726a7c1f90a1a08926a6c7130d41352e08a8a929a9302f405b8a369a8f08bc1198a409a8b1c4c32d4d2f80a208cc6974d3d818234f45604d438a822bd2325c64b19fd35061dd8af29a7f013c0488cf9023534f605e8d3b828e290a69cc6170826106c25c8af89a6f03140484d358c2e1854699c075074534c606080bd147d34be019805c9a5b2bd42868b2e9a571c8c3314cc5998a0a62694caa90a1a2aca648c5c10c3a32443874d219a42349267bccf70d41069e0d38183012201ec693c66d0e421982692c06f007e020a691c6150ae62602690c623025e04a40ce4d1f8c4600fc02081a08c8b00c43278061043e195c00886450d820da268ec3b707762cba678c6cb0ca3024432886768c9f1a7435286450c9e195c3648cf09a3719c40484d19818a09c430b8cef15562c1452283bb0b42287c4c181631a2f024433686710c8a192c32b86c519e333c40304d158e261b12689c05100a62bca688c1f3049d343e0fc821e9a1b2c4c2868d0b866e0db2684cb131a0f0cdc20d836c9a0b00a41274d0399c62b12680c3bb162533260388cc899ff1a1408a4cfd80ba000c08a4cf3818a0ec4679429b8536024267dccf9012133d667a8090936f1c4c342485d8c2a26ec2be89b690b7185442d857310b933e63428cf78e2619c267ac64d0ce533ce04885a1053719d414d86b58c9e1ad2678c00706d133be034806b155533b60378193197533ae390868099d3013c01a80bb00ba0244660ccc10cad2b7e56f8a4106e62b82673c31d03993396351864d8c9a1a1c08a4ce38316336a670c7210d81337e391866e99bb07340488cc10d1d336e30b807102f132f665e818300de29c266cc0970559335e08a805d0d021c8432b4cd581e61a4433dc7230cf5334e0a38a5499a31ca43814ccf8d4a024432786749993185c6644ccd80e23322665c1f904393326073817c998f0a5c662c09119871abc660c7210cd932fe06282970d5e19143368091075a2cda65ec17f0302060c5448a7119770114041470b87722cda329c6530e1532e630b820380e205f2100c2010406175a32ac6550e3d17ae2f58363083932de15c82c2996b048c2144cb3898a17741ed86f30dbe0fe2658c3e5089232be24c8105081532b6173810b058532ae2f984510c720ba430846df8e361b7a654c0d10559329e36d86e58e5e1b92151c2ab054602ba652c7190e361bca31bc01900560d5a309c6370c25328e34e87210d5d32863848686993f06fc25a4c9d8142029c0174c9b878602ba64cc6390c250f561d583d4992f025405181f0992b034419182b299271b04374c7210da510ae21585c7084912ce526846914a112c625980ab096111b6236861d0dd232463978724991f0a1c1254c8d83fe092250bc5d90c0213e4504c7170df31ca437c472d8e5e1cb2500ca01141210d450b4a01887210fc50046038bb217943014c8b87d20fac01745778aea15dc04845ff8bb217fa4f7c3cb13dd) (q (ReplayFast.packedGroup 6 0x36943848a610cce01e23e7cde31aca07346c386951b361c2453d8667031e01e453042398ef206ec0e18cc90156027430b86151b2e37943e78ddf04711f3e31185c30c3e17340358ac3160a106c21684d709821f3a11ccde51b2e0c2c3bc81bb038633240d2804d04722b0c05d8dbb012219c46738713000633fa6ddcd971586188c2e1861f0b9a135c2168b050982106c189897299cf1de40dd8d97158602ec6f2830b034a025c054809d009a185c33686710e421c4c330868f0d0a04546dd80d3063a0c840bd8aff02fe0ab4673825100f108e605f830b0ef2069402682390006375211cc0bf06161de40d2809d009a185c11c817b01a6375608a86870e1219cc6f342398376016c11c8dd5047209d40bf8de506161de40dd81a5009a0244336867119ce1c843898de90d1e1a1412b81191bd62b1211cc17f1bca06940268239017e379c673c30b0ef206ec0d2804d0cda19c439087130d1e1a1408a811901aa339c6f5c4a3039d339e52e818f14ed08e60bf8d9702b636240dd81a5009a01dc0598de90472096c048866d0e421a3c6734de98166069402680790cc61c8c3378de784ea02426f2cd9706161de40dd81c3034a025c054809d009a185c5688b0b017601ac13a8de5012219b433887210e26198434786851b76045418e832101a6000c06a8b1902f62a1c156817f031e094403c8a6e9bcb070c1d68b3286170c2c0e182c904262be46cb8b0b02b6362405580a90146027430b8615044e2d0c016877f074e2d146e0c54116750c2e10981bb034a02ac054809d009a185c30a8dc11aca2b046ae8de315e22bac6b3824f04a200a4016817b074e2b5c0bf8af500da0c2c391866300f229846d28aed064209bc11a8cc6861719bc348809106160732578c2131aba1de46b2815b1b12069405580a9009a18540358275012219c438986c515e22bd42a08afd0b36141c6838af29bc700c40198a61031e29ea578c2131aba1de4055809d009a185c30a83a715e60ccc19d841b06ce0dcc5784dc18156027430b86151b82377e1da83b91baf0e8c5974dc19b821b1438986711b2e06ec0d2804d1bbe2b0c05d8dd7161a01b43bf80911bc309f45874ddf9b821b143898671034a013403582751bbb02fc0484ddb86420a7256fc0ab013a013402d86170c2a2b8c1d38ae106660cec20d8adf06cd37666cb8ad89b8337046ebcd97059206ec0d280ab0152028c04e804d0c2e18541138029005a05ec1d3817f159a2c1c05d806b04ea024433687210d1e0c340e64dc19b2e0b243bc815b1b1202a4051804d1b82150411685071a0e2c126e0c2c90ef202a4051804d045a141c6838b371b6f1dfc59a4d1186e60da2496c5070451214e26083d68ef333240e18a9f04262a4455087790eff02ac05486150a2e166a109c1bb038633240d280a9009a1dfc4298a8d153e02ec13c8dbd0426370404886710e261a846e187678152027430a8ccb043a344454942139992214c13c81bb151a02ec3bf85cf0b86084c16e804d0c3e0cbc54a823306421d9c49648538376016c4298db71bab02ec6988ac49b6f214c6db823304622b6a6dbc77f034a09e466b4ce58152027430a8ccb043a34445614cd7809a33f437786a5043a00340028cd690a71dfc0e181a50152027402686151b6e09e4672885319fa1bbc3528ccb043a34445854cfd809a197c3448cfc99cb36dc13c877f03760694054804d017602cc52e818f1b4a29dc56180d519ca332a429cdb704f21dfc0d280ab0152013430a88530e1219cc351821d0446002c28380910b3637161de870a90a71dfc4298dcd1b8933de67b82229b8b06ec05580a90c2a3712429cdb70efe33242e785c304260b7430b88529ba72b4c2d38ad49ba3185c18488ce9b9f0e8c59d4dcd8d2a1a1c0d2809d009a185c08a811901a6127c0bd817f039d36de05480971b6e0acc11881c315ca2b9c31885a715d136de11880bf038602ac0548615063a36dc56c8ae51ace0a9c2cb863115d1371e3188b0e9b6f1dfc0ad8d890376070c0d280ab0152013430a8db70e121a1c34a8dbb15a2371656986311b422b526ddc1a5013a013430b8115039a034c6dd477f859a06ec664804d0c3e2a3405d82791b8a0cbc6dc8233064224b4188877e925b33240dd8a8d0642070c54f8dbd034a02a4048866d0e421abc14e859d125937166648dc514b200c40e18a9f1b7a09e40dd8a8d0176069402680a91b82024433687210d1e198404b809d0c2e371c0bd817f039a01e46e5c31d1b9309441564dc7999206ec54680e114e6061c03d4dc59992070c54f8dbd04f206ec54680bb034a01340548dc1012219b43908657031e29cc019805d1b8708c45474dc180d6019c5498dbf9b4a29626dec3b9153136ee0bf817a9b730b3454a4ce7834a025c054862104ce2afc67382ac9b6f09cc0fc806b0c2a19cc3518091044a141c2bf859b0e162d126dac9b70d1936ce6b589489b63169c2ca4dab9b562af26d7c3a715c536b636283669b570bdc5874da98b4e32526d3c26b1b4a09d45754da580de1854130824a9b4718541d48d4115fa0a0c6d0c5a70b2d349e69380909b3f1c8c33780908dd302441eb86e90cd9367614185ae9acb02ec0598ac11aca29826cdc0d701aa2aa46648a909aa7185c6a9811500e2034c0bd4d9985ee2bfa6cbc07314e9365617b816694f3) (ReplayFast.packedGroup 6 0x88454981f905ee090c2c08aa3047f166c2cb85a70a39088610981c5151601a40df8a8d017602a404e861504963694128823f14b107760348279034a02ac054809d0c2e18543b386a50d421bbc38986750d76024418d82f71526093c01683a707562a6a089c5cf0b86044c110830f0d620b3416e87cf19fa213435182cd0226084c0e3892901b20b3413c80ab01520274026861503ba0bdc6518223043a141c0f9859b049e371a651c1a50c2e1a9437786890236128c252869103be248a573c3bb159524a610981c7164a2c64191869112522312426c221061e1ac416681130b9e170c16e87cf19fa09e402680bd19462b9c351884d16891a8e16687cf0d4633f2426c06904f2350458582f7109935060d280ab0152027430b8615049e092c0168251074e331c1db8b3a95cf013413c82cd0f9e02f46518cfd00d2084c0d280a9013a2b9c0ee86310c2a32fc6d58cff84a2092a651c0ab015218542cd85970a0e1674651822299fb09e410980ab0152027430a86b31ade1a7439086af0c622af42cb859d19fa2ab405e829c99fb02ac30a80a90b2e084c673c5a715751f3e1098231154e08c455f823104660b340df87cf03ba2b6c56e83230d220584250880303b223920eec61703ba233a672c26d015602a430a859b0b2e141c2ce821f1947328c14e4af1849e2b0a573c04d034a339435286ef0d123642358c30f0442044c10985cf0b860b3416e86b10d661a8c3e78926925301a413c80a9013a013430a82f702c22c2c127824b1b4a07cc1288a6f043a02cc01880791b061a92493c30910991f3e1188ae48d470b3413c81a5009a06fc6c886870e121a8c6728231157d1de6128823c8d672ae40df8aa48d630b340898213093a071c6e8830903bb12840ee88d0861f08840898213015602a404e86170b9e170c30a85cd15522b040df82dd15f20c3c2ba846915ea0e9c579842d005a106c1278aeb05ee0c344664575861a3742187c221158206fc57c8d5d0152044c2e785c305ba084c5548069034a02ac04e804d0c2e18541878afd0b2e16742ba8aeb049e092c0168251074e2bd42348691054e2bb405e826f05351a4630b866791c60c444a0457584422b040df8af90226084c55486170b86173417b857512821294216893e8aeb02a41108ac104ea02ac30a830f15fa165c2ce81bf15f235742ba8aed06462bba2bac213155201a40d2804d017a0a6c1298ad6861f088456081bf0c622be2185c2511ab108e60268231006a0172110c1a5061e199c1858239017602a404e804d0c2a09e466b82310442092c2ba8d910d0a1c4c35d831b05ee2b622bac2130c2a02a404e824b19de069404b804d155a2aec55582b103f2169c55e83b1012234a43388d4d0449088633381a5061e0c2c08985cf0b860b7411c8213015602a42e586150aea36245568221054e165c55e8d290a4215cc49a4575834a02ec13c8cd70462072405580a9009a185c30f861500d203646c88d870d0e1a143848713044219cc35d832f054e024418d859702c22ba449385751251199e18781c90226084c0e3823901760694054804d155203646c886671b0e1a14530817f03021c4c53d86bb1ab21ac457582750cb70bdc18d430f8392044c10981c7047202ec0d280a9009a0b34554806901b22bbc3338a61061e05fc0c08a7b1ab209443588aeb04ea0bdc56b8145006a07dc57b823d0d521a9c38987230cb61a14348805f022e10dc0e946b184a201346d28aed15ae09bc11a8035052e01746a286b0861f199c5308213155208e405d81a5015202740268615039a1aac34a830f05ee1c2457586b3049636941288aed15ae08d414b466784262aa4034823901760694054809d009a18540c181cd0d561a5417b870915d6199c1258251006201e2355c0d900d2059c346c6170d1a1a2c38987230d0a1a4408b81cf0aff104c25d84b084730c3418e80bb0426069404b80a9009a088455480691b221a0434387210e12198432b86730472024456b803500ba08d457682ad1b4e09442bf8a60847f00c42bf4239815602a42e585c30c2a350457e859b06422bb46d1851c8443084c11c8aa70176084c0d280ab0152013430a823103ea335c67e827b0dde2af43528220847306941858239017601346c886810e42195c11f8a6515b600c4118805c861702ec119826d19ad08fe02681a51b221a1c38486a30d021c8432b8661047202ec05580a90c2a08fc1858cd700ba09ec002803515d2088611085838a0e166a185c0bb012e02a40268231055a0acc1288583061609ec57485a715cd160e03480a9013a18540f98005049e298c2bfc18300f10c2e03481a50d4602ac0548615044a141c2cd858315d108fe02681a51b221a1c38486ab00d2025c05481f904e60ab41288d8e847302ec0d280970152013411c80691b221a0434387210e12195c33986a30d560c2c119823115b6369415682b304a22b6457381f904e6169c11f8091044a15fc574430b8176069405580a9009a185466b805d04da09cc13d8005006a2b6c1108da50a0e166c58742398176084c0d280a90472335c1368273155a36945554239842608c45534213834a02ac054809d0c2e173c2e186151992070c0dd82130ef20c2c11c82dd1aca2be45608de315e22bac6b3824f04a200a4016817b074e05fc57a806d0f9e0c846e88aed1b9a))) (q (ReplayFast.packedGroup 6 0xc3c2cd877f0a0e09bc2bd81bd037e1aec04886710e261b143e78b431542341c20d8b3d06da0ccc1d347cf8426044c6cb8cef04de069402680910cde1c8c34580ab15662ccc5828a9905ee03640b684690e1734d459746bb8156027430b86150d762ccc1da8dd68d7702ac04e86170c2a0ee41d98dce8af70c3c089877f0af62b4a1dec04d1a2d0c3e35d81131b2e09bc2bd821319de0694026861f0c2a1c2c1de80910f9e19c45528ac3065e1c4c17b89490d8a150418747cf837e15ec0898d9704de1aec385821319de069402680910cda1c84357863116161f3c572470b8426044c6cb8cef034a013456a8b0f037e2d1438580910cda1c843578ae90f9f08d412982968d77044c6cb826f0af6084c67781a50156027402686170c2a1aec55e8ad51b5606f40df8aa3168a036438580910cde19c439187130d161b140b68469167e0e9c59b83330676106c1b3837316591aee0268213022615ec6cb826f19de069435d885b0a820ef404886710e261b14187c3bd0156027402686170c2a18c42be830f037e2b341d38acb06660cec1b4837315910c3e055809d009a185c30a8b3b074e2ccc199833b061d0ef657383bd0f9d1aee6778d810d76216e5618859837e21563188b0a8d77069417b86310d761a9c391866f01222b9c3e7c3bb037e2cca35dc61504820a3c42c4651883634fa2bdc3210ca2044c05586150152165c30f81c9065e1aec3e78d9704de084c310857b157a2c3c13182ce8af7084c0898d9719de069405580a90146027402686170c2a15ec663823510aa089c6ec8d71005a15046d748558426044c6cb8cef034a01342bd80910ce61c2435e866d0e421a3c30b861505920c6c2b98d81135205840e647cf85220a4c42a8291052602ac30a80a90b2e084c0898d9710b636aa35dc61f0392044c0558615015219442cb832f1b2e084c30b86bb064226ac4a589bb04762c3c555863102ca05841888b0b038a361c54946bb8226365c0558615015219442cb826f0c3e07241978213034a01341908cef0c2a0a6c4a589bb0b0236aa328c61f0c4219442da46b19a3a2cdc1d98b3e8cd319b404846518c3e1884089877f0b710b3e19082f7110107766cb8b0c8227084c0d280ab0152027402686230c3e18540ee8113037a0b3c2cb859d0d7619445548ac115f2357403480bb0cd20cbc5768321053609441258aeb09ae0bdc26089428cd3194435882ce8ca302a430a82cf022606f40ee809d009a194456880bb0cd21f3c58c832119ca07cc0fc89288cd3194416781dd04662c643348b429253093c58546518d7602ac0548615059e166c2838113037a084c0d2809d009a185c4948651154a02ec5788afb049e00b40f983a70d5201b455a4afb99de2aac0fc86a895e30ee4559465192521aec05580a90c2a0b3c2cd8507022606f40d2804d00d2194457880bf0d520ee45654af18152027430a81f303f22bc2328c0bb00d224a435d80ab0c2a02a416785970b3a069402687cf15f61944048832119860a7257dc0a90c2a02741dc8b13064233940f981f9049e2c12494c0ab0c2a02a416785970ade044c0de823315f602ec1d7865184260b3c67e8069022606f42b780ab0c2a02a42cb8afb0d7606940268651125133f65568b2b8cd22aea57dcdd3158924a6055861501520b3c2cb859d0f9e2c4c260884d86ee0f5a3e7c0ab0c2a02a42cd85cb0b8619a428e476785ee25d235dc279059e09bc57686b18cd22bea167c2cf0d4709f413c8afc859f02fc08981bd03ba084c0d280a9013a013430a82cf15fa2af456a8b450e1601a4048866d0e421a5c3518b0f049e092c0f9825115d208c401a820c8d47084c55e8069034a013438580910cde1c8c353868b0156025c04e86170c2a0bdc0fc823d04a232f40b5846907462cfa167c0bf03ba084c3188af915720b3c58582f70d460eec59946a3859e2c2c0fc8213157201a40d280ab013a013430b8615012219bc33887230e261a9c36282430a822cec1d38b3306660cec286830f9a222caa167c213157201a40d280ab0152027402686170c2a093c01681f3074e2b9459d8231076e1aa42868b3284430b3c1658c90822707740898213034a02a40268a8b15222a7c03482211b7a1a8c5498a8f04621ac4551827b061e1aa405e80b31b7e2a52358c11304262a2c0ee8a9f015618540548a91151e08c46de822100d20694026859b0a0e02fc13c86a9999e087a351c11303ba2a7c6de8a910442084c5458069034a02ac054804d0c2a09cc3518aa30b36141c354821f0d4a1bbc33a8ddc8d5308cc54a866915411a8e08981dd0c622a7a0eec113038a2a446e181dc8d3b172c2e186150a422602334c0ab015218546d041dd8226071454881bf151a173c2e182dd03ba35ac2ba822104262a2c034827901760694055804d0cd21a94377867501220e3c69a8a9a8cd309e42bbc30d0439077608981c51522088413c80ab0152013430a81dd043e141c2cd8aa3061f143454c42218152027430a81f303f2093c54941dd809a044c0e2821315162a440df8a8d0176077403482790b9e170c16e81a5015602a430f86150d4a1a7437787210cea1abc1108db9065e0a746b8859d0aee165c5514221838a044c0df8a8d0176084c5458069152209e40d2804d0d4a1bbc33a80910d421c4c3548669015602a42e585c30c2a) (q (ReplayFast.packedGroup 6 0x36861d5804d066e36826d3c6150b36141c1d580bf00d2013413a80910cde19c439187130d161a9c36286bb1666368e0268da186ee0da20aec6150b2e16740b280bf02c601a403b804d0c4201cc53a824b049e2be41288021015e2b941548231163209a41368cc500fe05743f54d9b82ca2cec0b28b3306ee0cdc05083ab017e01a402686150362096c5858275012219b433887210e261b4c36283690a0e36562ca859d07a5096e0268a7515f209e412d8ae49b0f02f40598a649b071b4c1e94d6f84661aa265dca6b04ca0b3e12b82ce82cb185c30a816504ea344465d4d65875e02fc026837707ae127c1b54cbb80d211a405f81b3009a0ebc048866d0e421b4c597837719753566001805e925b01340f9801103f20da44968af499770ebc25083d0877305fc04d80a10302060c5418cbb14d5059623481b300d205946ae83b9160905961d78859165d058e0b181651ab2357e034861505ee2c2c0398a75050e35741278af9167607cc13c8ae5006a013405f83ab012219bc39186471abe2cca6acc46905ee35645828b2f1abb01cc30a8287049e00b430b83c1074d356617b816307730ee423480690c2e18546888859809a2c1c0398a75017e2162688c07507820e8a42cc37715ea09e4571825b812208c401a86711a8a018203bc0bf00ed084e5a2841b1545058656f8b3e8227106c4b84077842601dc55980770426044c6cb8cef034a01340b0825b037a06fc42c8335012219bc391868b0d1b2a646ac8b0484b7344412d868c8d570bdc0b5425b84b6058403b86170c2a1aac6ae82f712f6160459b4d5d8d56044c03b88590426365c67781a5009a024433787230d4e1b626acc0d91a9b0bdc0b64d41800e017a688c1131a2201dc42c4d1184b6044c03b833502c2084c6cb8cef034a0134048866f0e461a9c3458cef034a34440b582f71251344649486d985ee1b62661c6311b812cb60b6800d047919de33b809095bf18c459d49218a821aec1ca4855953e11a454d430f8c622cca0b0c0ab00ee05840df809d0c2e185459984691bad058618781610d1b071403b82130226365c67781a5009a2b2c54c885501b21a3242cc2751b2e2c1242aca99160a03646ca416182c2096c03b80ab166e0edc3854779871e258a324c7130c9105860898d9704b626a40b080770426044c6cb8cef034a0134048866f0e461a9c35586d982fe2b2c0c08183150229a46ac877915c11aae0898d9700ee2c1219ac3af16650c3e03b825b06172ccc3188b3684b701dc6db811280ef0eb436c82130226365c67781a5009a26a4048866f0e461a2c35386ab061606f40df808900ee0c3c0b38929001a035c06c823d14e609446768a8f04b62962187c1131b2e084c6d582f710b10226677808902da036449040899b560bdc42a407782fe084c0898d9719de0eb40d2804d0db226a404886ab061606fc0de86710e261b1433787230d4e1a2c0b08929061e01dc19a808904a208f456f81f7151d022604b809d01110cd6661863114e101de03b8185198618c4544430f834a044c1098d9719de0eb436c89a9009a0244355830b037e2cb4187833495bf084c0898d9719de08f412081f715d22b942a08ade965b00c46a0492990aa2c3a355c3ad0db2044c10980ab0152028c04e86170c2a2cb41d3892906762ac2185c2130226365c67783ad034a013436c89a9012219c438986850cda1c84347830b1a222c3c3558ac29a230c2c10981131b2e33bc1d681a5009a1b644d480910cde1c8c353868b05ee34440b34a679586060453e430b8616084c0898d9719de0eb40d2804d0db226a4048866f0e461a9c3458a6705ee05b4688c00f001a08f412883771a21299e10981131b2e33bc1d681a5009a1b644d480910cda1c8432b837715b200d402f430b82fe084c0898d9719de0eb40d2804d0db226a4048866f0e461a9c0b08a671a82001401a8a7915b2297c185823c9a83084c0898d9719de0eb40d2804d0db226a46bf4d1d86ee017a3bcc1f70ef1345e026811694cf060c5618abf03ee096c11e43358156025c04e86170c2a0e8c0428a6b08d229ba187c1131b2e1b644d483ad061e084c67781a5012e02a40518049008a298c19a8a668d571aac42a4d118426044c6cb8cef075a069402686d91352024433987090d7a19c438986c5061e025c05480a306d2341e2838cfd845a0ab4164831d06350cd602680910ce61c2435e86710e261b1433787230d4e0dcc19a83690a0e08a411681f3059208f46e5831a99872a7c5438a6f01b206140b34b2d8226365c1098b1b9b12358c55e4afb8a820e62569c2f515930bc464846ab8426044c6cb8aab034a01340e28a931b221aac18381cc935309d46f049298ce21c4c3628333005a01341b9892d06d1216e558803706e6017a3bfc2c9044d1b661d680ab0c2a02a42cd850702261dfc1098d9719de069404e804d0c2e2c3413a8377012219c438986c507460da419b8b3c8daf185c30a86d70db21c4c35f86c50cee0da40488333066e09d41d38b068f9f33bc55582750dd3130437446bb84ea0bdc007801102da0e44121430f861e2c6c109830f155a044c6cb8aff05ee069402686210efe2c7435d8ac50c622c640e28a950d5605fc0c0818314fe29941318d588d7706fc2bdc63116310c3e10981131b2e33bc0d280ab0152027402686170c2a) (ReplayFast.packedGroup 6 0x9d40d88069009a024433787230d161a9c36681fb0772143c59743b983f6057419c8b370a760ee4597453b8c2a0a242cd851716690ee630b815d00ee0ce425a84bb02be09d403481b1009a024433687210da6185457981f9166e0ee423685930b3a0f52236c04d0a0e1aa41198b1287730a0c1dc41b3836201a40d943b9809a024433687210da6185c03b8339096a12ec30a83d50b3a165c59b433987862cda0fdc15f04ea01a40d8804d012219c438986c50cde1c8c36686a70d160bdc0ae849d00ee185c0fd850f14660ee425c841306ee0d9c353868b00d2003c008833902ce090c11e8487060a14ec23643b982be09d403481b1009a024433787230d161a9c36681fb0a1e0ee402c86710e261b1433687210da60bdc0568377125a08f4128884d162a16841e9484d86ee026c056805900d206c402680910ce61c2435e86710e261b1433687210cae1e3c6838da28f1f01346a0473189760f5a1dcc1fb0ade057c13a80690362013404886710e261a84362866f0e461b34353868b05ee01dc2e585c30a42143c57a8d2d03f21aa41128d230f1e1e4411e8233061a260c1288b151642251c19182a3159a368c1dc800f02cd143e0d88069124107ee0ae861f0c4218540fd850f1b7e2cfc1e187038512165c2cd85170b71143e0fd815f04ea01a40d8804d012219c438986a10cde1c8c35382f702ba12746df8af5162a07e41198243047a343c2ad84e10a8a143c38187290e6218ca0fdc15f04ea01a40d8804d012219b439086d302ba01dc30b861503f60a046df8b3f0786165c25a859d097621320fdc15d0b96170c30a8dbf167e0f0c0fd4dbf82be09d403481b1009a024433887130d8a19bc39186a70d1619b439086d302ba1aec2bfc04d0c2e0ddc1b3857f07a1057e0ae86170c2a057c6dec07514eb0efc1d1415f82ba167c3588a7504fa06c40ae8069009a024433686710e421c4c36986c502be365c583869716092b5e1eb857f06cd1a5e19b804d0c2e0ddc6d08367082612c425d857907ad057e53a827d036205746df815f0d2e06c40348af304fa0134048866d0e42195c11c8ae08d2f09f403481b1009a024433887130d4219b439086570a162bd46968b150466087c002805c8a1701a402680910ce21c4c36280770c2e0cdc52f8aed0d2e02b425c84130a151a5e039866d0e421a5c30a824b049e09440f98ad7006a08d41064a5f809a024433887130d8a36f20afc07300d20134048861504fe0964125824f04a207cc0af866d0e4219840348daf14d1057e034804d012219bc39186470cda1c843308a5f006a370457a8a61066e057a6e0c04d0a1a08c43544a5f8cde1c8c323866d0e421984034804d15c6297c19b803102bf057c03c4dbf84fa01a40d8804d012219c438986c5160e2bac5828dbd8a1a368253ac15d0b3e1ac4587807314ea1a8c0d88069009a36dc0484dbb86ee0134030803515d136de33687210cae2c3c0398a7515fa08e4574459f8c2a0f0c2cf8d970512166c28b8b0c8b3f14245648d9b0b3d36961198cd7859a335a6cdc3ad07562cba564c26f04f22bb22cfc509078606c4034804d0c2a024433887130d8a1a842cf8b05130b17bc14385828bdf013430a8af3160a2c4c0398287049e08cc0f9821e8b3f185c03b83c30972104c0268859066e142e1bb83668a130f0c11fc5cb0b8618540fdc283047d06ce06c82cd1a7d05760ae81b303f6142413bc0bf00d206c417b8b4504ee142c59983bb0b3e2c642f7861f0c4218542d085b50afa26122f7c3bd046a2b922cfc50b168a2ccc1dd8277009a024433687210cae19c438986c50b3e016433787230d4e0a042f78da30a0e08a40f9857d048517be03a86170c2a36da2cfcb4516660eec0268af90a1a35041b4450982ba06cc5a281fb16660eec0348b0b017e06c4284450b86ee2cca284cb3300ea0ddc12d41fb817e07ea165caf9168a172c2e186151666148412fc50d1301096613f8da483f706cc59d815d03662d141db8069009a06c413e80910cde1c8c34586a70d9a07ec6cb8921161507ee0ae81b3168a0edc03481b1009a09f4048866f0e461a9c57c81fb1616150417b81f9048507ee0d98af902ba2d141db80690362013413e809108ca11ac51a8259163208cc12f859f03f62cca0fec53f192107ee1db8069036209f404886710e261a8436285cb0b860cdc28685210d520db41118d2303f607f42f78ac884bf01cc13e80910ce21c4c350866d0e421abc51a8615053a331418f8251049a07cc354821d15ca142c28482cb04be324212cc0730cda1c8433081b300d2185413f8da5049629bc1288dae82bf057c00941b382ba09646cd81b300d202fc3188dc504ea013404886710e261b1459b804d06ee01d430b8615094a0d9c6dbc3330749366e12c80750c2e18546cd80ad0745366e0ae82590c62366a6d7c03100f9366e03a86170c2a2c3c127802d0749344609882d484b3057423482558c622cfa110c1311641057630b86151a2205720b2c3c11a69058e1d680bf0c2a165c2cd859d0a0e0f4c6498da282bb059459d846508d628d40b18069009a185405f83ab02ba02b4135828305120a1c58c8af9161608cc0fc81b10d520244283866f0ce2164c39187130b3a1a9c3508cc50486332c12c82550a8608820aec16516760eac6cd815d161606c40b28da71675)))) (q (q (ReplayFast.packedGroup 6 0xddc0ae8069009a188c30b861f0c2a135c67b8a791586024417b83bd1a0f1e241d14cf78c2e130442987db0dad2bee19b8afa966b185c4ba84a312e1284e20d8116931717342e1842d0c3e188c26b861715862a4c260841b142515fe0038d970afe262c0ae86170c2a2cdc3188b0505ee25ec2a08b33077e2cba4c5c1b1000e365c2bf89a900d2013404886730e121af433887130d8a19bc39186a70d16262c04d828100b2057459a82f702da003c0068da3047a141c1288cfc966b365c58583bf0d2f19c438986c50cda1c843698d971b6e1a5c583498b8afe01a402680910cde1c8c345866d0e42195c1bb815d131618c46db457f800e365c0ae8069009a0f040d8857f160a2cbc13a89e7812219bc391868b0d4e1b34185457f80d201344f3809104ea001c6cb857f16011986311861f0392130426b866093cf15fc1bb83c10786001c14086150cda0ef439085070da616542ce83d7164a0f041bb86ab8946279a2bfc3c10786026c00382811b2e01a4026857f0d56024453c83230566169c13a8b0c94f309d456146ab8afe001c1bb82811b2e01640ae806900ee013430a866d0cde19c41de87210e461c4c28386d30d161a142ca822d0b3a0b2416883d7097629e419181f102fe36443558a9294f32b44546841b13cd15fe0038d9702ba01a402686230c3e072426b857f0122198426082751615198630b831312e915fe00383770502016402686150cda19c439087130da61a141de85070b2a08b42ce82c905a2214c6c88a9e877b19c438986c50cde1c8c3458d071b450e6626081d2872f33dc048436b854e092a185c6bb07250586361805b8e461b32003c00707520eb41d8823f166d001e02d8007047e1a8c30b80770972104c11f80690362013404886710e261b14044866d0e421b4c25a84bb15e606cc54c842116620dfc1e84089809a0ddc1b540078362016c034804d07860efc35180910cda19c439087130da61b140038af315ea0cdc2bf400780d206c402680910cde1c8c366866d0e4219841df80ad0142057430a808906ee0ce45978397072615040038160811301a40d8804d012219bc39186cd0cda1c8432b83c3077e05741858b2f01120e4a185c06903620134048866f0e461a2c33687210cae05744c580690362013404886710e261b146db850d077a36841188ae280b70e6402d823f0615262e17b89539ab205b242cc04d012219b4390865700c20014354478f8c2a01cc12582a9015d0e6602d815d009a0e6418546cb8c622bf21ccc1b1075202b405080690c2a0f045978af304f20244336866f0e421c8c330868b0d4e1b341c980070d7605865828259049629a4128807c81130134003806104622b8202dc05b047e1a8c1bb83ad02ba01a40ad8077009a185c2e785c30c2a06c4048866f0ce21c8c389868b0d8a0dac209839901a2058403a83a7004600ac057827f0112344409241618ce21c4c362866f0e461b341d6815d00d205846d186cb072634b23b3caeb04b22982365c3ad02ba058433787230d9a01a41c98b3e82c30cdc0b04399847e19c438986c50cde1c8c366866d0e421b4c32b86170c2a19ac6998377075a0574034878f1b4634b4286839915f22b042b888528cd7187c31184d702ba185c5a28ad51b6e13043b3436b86ce0dac1998337165234b459f405b86ee0eb4034804d0362016c35180910cda19bc33887210e461c4c32b868b0d8a19ac20986cb10b2049c02f80070066368c544850d14f52166053815d00ee01342e785c31a32049416a812b00be00d453c46cb80d206c402680910cde1c8c34580ad014205740ad86150112084c12d824f08362a3c0f98dc1152119ae33887130d8a19b4390865706ee0eb41c5c04d1669016e0d883ad00d201344c5866b00b6024413c8af908361054548813315ed016e335898b078206c40568377075a0574026805b0c2e1854336866f0ce21c8439187130cae1b4c34586c51a0e368c28385950b3a169c1eb8dbd0266017c1c5800312a6128c6af466b878206c405680a106ee0eb4034804d0c2a279c048827504f22164575833704b2092c1b38a6104a21b2c3358dae93cf013433786710e461c4c34586c51a0e0d9a4c5c1b1075a0574034804d0c46185c30f84d71316024413c8af9158213044f3498b878202b40538377075a057403b804d00b6185c2e785c30c2a19bc33887230e261a2c3628d0706ce368c20985070b2a169c6de8d191a8204941c582d505ca254c184898a9b7b2d0c20d8aa09a83029c2e785c31a32049409c82d49a3306c405680a100d2185401480d301be093c0b6816905ee299a683c1b102ba01a4007833702da0bdc42c4c93812233e408b4b3580be001c1b34a3385120eb430a85970b3616742838a329653185c30a8075074d28ce1b58c9307ad1cc633887130d8a19b439086d306ee013430b83371b420d9c286841315da12c42d087309307348c4c1450b946601a4026850b162a2bd411985a1198928ce138827b15d92586026805b15fe2bac119850d1a3124b630a892192c615f44b046d580620cdc03d86650cc61c4c39186c50daa15fa0aec0bf02b921362a088d68ef3016414080ae8a1f2c3c12c8a7082bf1a2c35386cd0a1d05760ae86170c2a36f40af41fb86f20dcc594415f83f60eb4597815f03f60bdc30a877887730c844a441fb82be) (q (ReplayFast.packedGroup 6 0x1de407086fc8a7702fc1c8823e8747185414180bf0722165c2ce859b0a0e14ec13a806b000e013430b83ad047e1e240dc80910af619b433887210e261b4c3628d6515722cec03883a28723001c1e181b907820ea405380a10a7609d40358283009a024433887130d0a0e443658703800e01dc0268617156633240be8a990052034c08a82c90eed1b2e0038077009a185c2bd8ab5167633240be8a9b01a6284a1c8c53b00d609d400383c303720ea402680910cde1c8c32383c101420a0c365806b000e362403b804d0c2e2acc5798b2f02fa07e41c880d301c2004c0198a808d97001c1e181b907820ea405080770c2e15ec55a8b3b15ea1946664817d1536034c2f7c2cd0ca114ee141800700ee188c30b80bf0bde365c555853b00e2336c0be80e10d961de437ec0cb01a2068a365c00715563324549861700e201dc0be80e114fa00cc6c4804d07820f0c2cf8b0b0b060e441bb841b00be1a461b3866b99c2195a2f7c23f017e0a0c00380a107820f0c2f785830b3e06e413c83a9050615ea2c1c00700ee185c30a8ab30b062c122f7c00700ee185c30a8aa90b062baa2cfc00700ee185c30a8ab5160e160e682817c837306d40dc8a9f19922ae22bdc06d06ee013430a850b0122141c33685950e4216746c1450b809a01b46788da0800f02fc003446d82620b721dec32112810a5e2ba869085230c84348425b9a022c720aecd5d1b3503766a18afc81b701cc048866d0e421abc30a83970d520b240f98575049a094414b40078a76001a044c2f7059a233a003c0dd04b6365c003861f0c42036c2da808902ba185c59b8b050b420bdc4be425b81ba057404480db000e187c31085b50b96170c59b85210a15037600380891625036e044800702ba01a4026825b01b6365c2bf826f078206c459789e71609036e0d8808904b615bc003815d00d2013430b861504de024433787230d161a9c14882f712f605b400680dd01b608f412983bd12f213842f385110dfa1ca43888a2b0b810a460038069009a022412d826f012219c438986a105222c1430a8984877b11b45794291800e0574034804d0c2a028405681b115e609e411980910cda19c439087130d5e1a8414885070b2a1674662829d04a215d412582c919962c12148caf3009a343c2f7425b800e2c4a044c1b1077a02246cb89a900d20134048866f0e461a9c345866d0e421b4c32b815d000e187c31085b50e16096c1bb80770522185c58785a107ae18c425d84b51615022600383bd04b60574034804d0d4602240d880908113170c2e585210c3e18842da837700ee185c33686710e421c4c32b86c50112104c25c857b0b06142e2d0850a8b0701342c18afc8af715ec58e43bd800e096c2bf81b1077915fe30f86210c2a1c0a1dec37700d201341de8275012219b433787210e46195c34582f70afd160e11980628aff0574034804d12a50ef60038ac90afe096c1bb8069009a1854048859f1aba0a1c2c183bc8b3f01a402680910ce21c4c350866f0e461a2c33687210d5e195c0ae861515d608cc42c80610a0e000c002859302da08742ce8307053915fe0038aff1aba0a1c2cf866b1631096e0d8815d000e096c6cb857f0c3e18842da870b13520ddc034804d012219b433786710e421c8c38986570d161a9c36286cb05230bdc0ae8069009a185c0b6897d00060034030829104791c2e30b86151b322c744bd857312f91b2e30f86210b6a185c30a8aff161e168451086310afa2c2c6d083bf160d15fe0d8857e8d572c6420d8a948aff0f04056837700d2013430a857f04ea024433683bd0e42141c3698d948aff0f041e1825b1b2e02b41bb800700d2013430a8b0b15fe09bc2bf425b8362096a285c6170c2a28842be8a1e84b7001c12d86a30a1608dc034804d0122170c2e585210c3e18842da837702ba1aac365870b15f22bf41df82f70e6234b44c146cb8b86172c290861715da366458e850d12f11aae11b80070d461aac365870b80d20134048866f0e461a2c33687210cae05740ad823310b2018428680031b5605b2355c6311639142e0038615015a02840ad837704b61c2c125824f04a200b4034804d012219b439086570d561f6c1e2850b15fa08cc6dd47db8c2e18541d2470b8b86172c290861f0c4216d44b08b0e8d572bb456d8b1d03ea370212dc1b104b51a5e2838d6884b70f0c0508377000e057403486170d2e2be458c823304b62c2c17b88568d2f0f04056866b86ee001c034804d0c2a2b242bfc0910cda0ef439085070da616542ce86ab07ad001e003853b87520eb41d5870a800f06c4003427789821f6a003c57f000e09dc29d8d9702ba185c30a8b371a6a2c1417b897b0627150459742778afe001c6cb8069009a0ddc189866b1352024433887130d8a19bc39186cd0d16001c6cb815d00d201dc026861704ee12e42098d3506ce1a5c0078d4c84ef05740348b45161609dc57d8b3a8cd7001c1408d970cd61e261bb8077009a185c25c84b5082612ec519466b82ba185c30a8b0b1b4e0bdc6838b3a8627001c6cb8069009a0c4c4d480910afe001c1408d9700b205740ad80770c2e19ac06880af0f1218c46d5466b893a18c43354cf785ee13045614313800e0a042bf86150b36141c2cb859d1b2e01640ae806900ee013430b8cf701a202bc03a8789077a0c4c0484cf7893a) (ReplayFast.packedGroup 6 0x6d40d581b9151a12e425a84cb0851167e03b80bb017a340c6c34577866e0ecc0368ac90c2e01c403b817d01a6332402680910cda19bc33887210e461c4c32b86470d0a1a842bb859f0ca32a4469c81168b3f185c038807702fa03840698cc9009a07e4009803314fe29cc11982cd199515de30b807100ee05f40708aff14fa34bc57543918c2e01c403b817d003e33242e186150b9a166c057850701620e44285c4b912a612d21c8cac9000e170c2e681b9085a0de458a8af515362cec119841b059a21421bcc3b30a15018e19c80070c2a2ad403182890b36058e28b8aba80c70cdc1d98313000e2ab405e80770c2e173c2e1861f155208cc0b184b9096a018c55b84210896132c54582dd065e2a9416683770642236a031c61700ee12e4209804d06f20d9c36087210cae018a0b1c007155208cc0b18287155607e41d9806d04de02f4026861503720244354866d0ce2141c39087130b261abc350859d0aee0a720b1c33706ee058a19cc313000e01dc02686170c2a028405380ad07520f0c05f81b9067233240be802901a60384127857b07222c4c5978a99150201b4048866d0ce21c8438986570d0a34bc08a877f15e50e4618980ad0c2a028430b8077067205f4014824f0af6038400383c30372029c1c882290a0e1e222bdc27504de2bfa1ebc0bf009a29f40198d1c872302b430a80a10c2e01dc189833902fa00a412780e101a6332400383c3037202fc1d4804d1592167c03580910cda1c8432b8391162a2bd46978a8287230ea41898ac9000e0f0c0dc80bf015a15ea19cc007078606e405f83a9015a013430a8aad156a2ae4559826f00da142c1bb83370122141c33686710b2a1c84389859d0da61b141eb8367097a106c55b8a8b02722aba189c39100ee185c30a83390626365c14083a31a6614ea189c339000e01dc30b86150ca20c4c03a83a7156600ac0be43138ca20e443518339000e362403b8703074609fc59b831319922c1c54981b50d93185c038807702fa034c66480071b12013403683b70a822bac54982cd022a1a1c3848673012202ec0598ac319c6298a2c1c0070372185c038807702fa034c664804d161e2d143da806b1b8a1a1c38486730b060242328c3390c2e185469983390c2e01dc32884b9082612d41c886a30b8617343648cc912a7113421446c98d62001c0268abd15522ad4286833706da2a9c36481f504621bbc352821e8ca30e4419c800700ee185c30a895300ea0e9c0158cb90ca1254e1c886a30672001c6c480770d621b2c1d1827f125201ac661864b8c2e01c403b817d01a6332400381b91546084c57e82cd1a7e160e05d80b30df90e8e3118617074514ee0038b1a86730ea405380a10722001c03b804d0c2e02fc29d83390372160c6cb89a90e0633240be802901a62c1454c806b01221ddc33882c90c95160e003853b067206e41c886a312a50ce605680a1000e362419c83bf0626160a4a9c0bf075202b40508077009a185c30a8703199205f401480d3049e2c145798a9900d61f6e1668cf48f9f0ea40038d89009a167c03580910ce21c4c34287b50a822bd43888a9a8f6b0134551871115f9167e1d480ad014201342cf8aeb152601b4166809119f2352a381c007156514ee05680a701420e440038d8900ee185c30a853b199205f401480e1049e26a406e82290a0e1c0c1df87310f130ddc05f83a9015a0284026850b0b3e2a0c035803319811c0e1c887030a75037605686150142185c03b817d0052093c0698cc9000e362438183bf01ba1cc60da8aa3153619362a08a9281bb26a405f83a9000e3624026864d0c8a01ac04886710e261a1406e804d0a1a2a8c388c2cd0229193605f83a9015a0284026850b167e2bd42cf864d15351c0e30a80a10c2e01dc0be802b074a0f1237ecad519c629c2326c06b03f20b343264645961e1434575453b800e362455e86451b2e14ea322c007157a09f41bb80bf07523624554850d0c8a14ee6b183bf0a751916003804d04b22a9c52d82310c891b2e0038651957a14ee3188ab8872314ec1c886cb0ca21bf430a82830b2e001c03b80590ef20a8c55980d1055205e237ec53b047d194630a82830b2e02fc1d68377047e1e2432846cb8c2e1ed2328c0070372365c02c859d017e01dc026877905460344154817915721f3c552453b8a76001c1e181b90752029c05080bf050601dc02686170b062acc0358275199205f40488a9901a619c43898685022a1c0c1668af28a77001c1e181b907820ea40508391017e0a0c03b86170b86173429d859f156a2cec0358275199205f454d842d01a6106c4b883111a7d14ee3288d97000e0f0c0dc83a9014e028405f828300ee013430b853b199205f401480d30452141c6d0850b0d8e09d43848b0b15261a1c509453b8ca2365c00383c303720ea405f82830c2a2aac13a853a8ca3001c1e181b907820ea405080bf050601dc30b86cb15ea167c55a8b3b04f201ac32846cb800e0f0c0dc83a901420a0c03b86170c2a1b2c664817d0052093c37e870b84ea09e457546fd866e01b41bb80bf0506013430a850b0122141c33885950e26169c3628dbd06cd1b2e00383c303720ea405f82830c2a2aa413c853b8a16141c6738594874701c466d817d003e038437e80ae872302fc1c8800700ee188c30b83a30a762acc0388cdb02fa))) (q (q (ReplayFast.packedGroup 6 0x17342e1842d10aa11a457c8b33059a233420c8149168104ce2e685c3085a0ea468986230c3e135c11188550266036457a8b2f1676084c2f742238c2e233c59a8af9059a2a7a099c3a908d2215457c8ad101b20b340618cf48113173c2e182dd000e185c5218a3b0966022203bc5cf0b860b745838aeb15260b3454986170b8617342848b05085a2c2c20d84691235018e03b80631636088c09941fb8c46187c0fd4133826604bc2e185cb0a42015c30b82f705962bd45978b3f0a1a18c44c1879116760a8c25c8947061a048c46a42cb8c46185c30f8277096a12e421084da84ef0bdc13b85410c620b2a13bc6230c3e2d1423481fb89ae07ea111c06300ee04cc097807700c604cc11181351641088e0318cef00ee04cc38582f70b86172c2908d1307521854111854102be2604391866f0122030c560850d1595088e1d4809b15fa2b540fc80c3012219bc391868b0d4e08f41288cbd02ce035c0948a888443030c6cf815e83f7185c17b863112ea130456a41658a820b2a099c0070b96170c30a8a43149a295417b85410a42097c5254063847e018c0038133025e28f2099c3c300c6001c1108133025e2942099cd130752018c03b870b19de07ec391866f0d86024409784691a260f0c1d480070c46185c30f8a4b05ee0cdc0b28975026613420b2c4a302c907ee1d486cd0d4e1a2c234830a80c71c2c0fd8aa50186018c11f41fb847e01dc38583c300c6084c0fd80c315a1084e0618acc83f70bdc045861f0c46135c2e185cd08d22cd40b6c137084505961e683668117001c0618a3e80ef001c522812f00ee33bc5618b07161e0edc57580510e16022c061809081172c3c1db8aeb00a2001c52286710e261b1458283370c8a0da41ba8137161101de0038a45025e0a0c0038a45019e2aac58380570e16188c30b861f1586030c0318509015e135c585846904ed018e68983c3075233bc048806300ee022a06ecb21011f11a4592408b81360a0c0458ce70565022e1d48d13012219bc39186a70d160f0c04d8283055a094417b823d001a07e40b68af508d22be203bc61f0c460f0c26b8007065a01dc003808b026a2942045c0070b86173417b8139026a108c2598b3480ef04d451e40638ce61c24376866f0e461a2c1d48b0715562c145858ac308d213042538413082a35045844037878615fa005c7090cfd001e18980070c2e185403180750016365c2bd8165006e29d40dc40378c2a185c03a800700ee00dc59b8ab302fa00ac1d383bf061d00de30a861700ea01dc01b808b02fa00ac1d2408b800e01dc0268617155a2a2c6778abd017a0eec04886710e261b141118b2906660cec558837306ce104c20d84b9157100de003804d19922ab46778abd017a0eec048866d0e42195c1118b290676216a005c61700c60c4c0038077009a002c045808f03720efc25c8b290d82104c199833b199210845588aad15662aa40fd803704661a44030400b86262b24003800b16262acc57980bd1992119a005c31300c62b2410986150c2e01d403b800b02fa00ac06e83a680172b241098007009a2af45568aa91a520eec05e823304462ca419d8ab106e62164327800b043d088e1df86ca8427001c03b804d07823574594802b067632e45588aad15662aa4677803706e602f411980610cae1c8433683ad0121018e1098b2f00c6088c10980071b12365c59b85411609088e10987031992088c0da8a9884470c4c03182130d461c0c2cf8cc904461dfc589422380c61a8c18982130e060c1c1d58d6700da185c038807702fa034c2cf8cc9009a024433686710e421c4c32b86850f6a0f5c1118de31ab60172111c06d009a024433887130d4219b439086af04a2001c6c48233053215c4354822303ea0b3454743d7809a2a543888aec860f1b2459b421380c60c4c0038d89060e365c29d8cc90b3e0c54398853b0c2e01c403b817d01c226a4358804d04260f5c5838a8300d600cc6bf43d79352013403680910cda1c843478657000e362430b807100ee05f40708cdb02fe0f5c36a85410dfa0ce619081cc842714ec30b807100ee05f40698cc90d62001c6c4804d067201b404886710e261a141cb850b0a82084c08b450b809a284c58543978c9a2a8a19cc04d160e2a6c59d806b0836324a18acb1515fe150458e430780c60c4c351831519920c1c06e86c0860f0c4c03186a3062a185c038807702fa034c01485c31992167c2e683390a16018c3518313062a01c4664859f0c2e01dc0be802901a60ce4358804d072e024433887130d0a194403183130d460c5466483970c2e01c403b817d01a6167c35885770b06359c1288306872f17342e1842d0b9614840368b3f15362cec696841b0fa90c1e11985c30b961484026864b198e33142868d23060e0e5a2c1cb151b722a54355806d1a7d15de18a80711992167c30b807702fa00a406983390d6201342bb89290b062c5403581f91a5a35ba19cc615015a093c3e743158b86172c29086b1000e187c3108abd156a2aa428683390b6a0c544c1433980da001c55680bd14bd018e18983390afe0c4c19c80630e0633242cf8ac916262bcc36084679b4a2a62231c1b519ad0e4623384631921018e19c83130afe0ce40318cc90d820c4c2cf85cf0b862b2416e8391050e15dc58a877f95ea369454d46c1800e01dc30b85c30b9a) (ReplayFast.packedGroup 6 0x2072066c0070c2e29145238a3f09660bdc1de407d80c601f406680d7028e2bba06bc0cd15d60bdc0318aed0c46185c30f832f15820c844a08469074e2be2066c06300fa2b240d880690c2e014412f80d7078612d4265841508ce0bdc0fc80cd04a2129c11e86ad0dde19d4268c3ab1a6d033606681e51a49129e0a38b1088cf0f0c30b84b908262b240d8806915fe2c240628466882b0f0c30b84b9082612d42658051159218841328415094d12b612b8882882b01440d88069075612b45328a6d018a02443388713082a29a2256c3ab05ee02e40d9888304ae04bc54a44a78786185c25c8413159206c40348aff14c62c2405b8467875602443388b050e26105619b83751b59035e0288ac903620f5c20a82f703f210841d580cd00d22c6406280910cde1c8c34586a7047a09446928ced02fe2a1c06b8166882b108458543d78c4209941eb82f7082a29bc210c469028e10662e785c30c3e0b541958296882b185c441895b04ae11a458c43d78c2e173c2e18b0b08d2256c188814705aa240212fc06300fa2b2431186170c3e0cbc12f816b074f0f0c1b5c4b50972113426d416b818e01440d8806906660bdc0fc83910cde1c8c34586a7047a0944692836b02fe05ac0b380d910a90e461d58091018a030c562436b818e3482199c61f0c46135c30b8aff15862c2c189c32108d213044d3425f8c3e018c19786230c2e173c2e1819f04be0f0c187c4b50972136c210823f85ba08fa12fc617061e0bdc12f846912b50c3e30f862309ae2bfc5618b0b064213044cb407d959206c40348007148629145238051018a0eac17b81f9012219bc39186a7047a094c52040638c2a018c04e80a9034a01f455a8aa900da014413c8b2b16362af412c824b076e2a9c52d82510076088405a86310d650c2e2a08db283f711a40fd411b859a036413c80510c2e0bdc0fc88cf044a129408d86a484ef06fc04b80a3000e188c30b861f148a2b0c5758a93007e0eac06181b3082612c4032845909b508fe311819f04ee0bdc464830b059a2b0411f8a6086172a3411f8a5884ef2b0c5758a631526060c166880684bf29bc568823f830620320dcc61f0c46135c00386170966294451f8165898225d2094c141033901f62e18063015608fc2e58521015202742e7861500fa2bd459f8d2d02520b7454d82cd11aa24cc17b83090ae62c1c474836b126904a60e28ade80fb018c055823f0d46170c2e7812905ba01f40df8164834f0bdc42641658b86172c29086b11a26097c57e8aa3034e0b3417b88c880fb173c2e1812905ba018c055823f0b96148468980a9013a18540b289290496093c12881f300f904a603180ab047e1a8c3588d1300d2173c2e1861f037a07141838277125204d416a832d052e11a45728ad104b204a453741a780d2143c5748ad5025302e401d81a680c7018c0dc8abd1552173c2e585c30a422acc286812905ba0c3c545412980c6001c51e8135155d018e0d880690372018c2e785cb0b86148409482dd06162bd454d8b3f1a5a0c3e1668906861701cc13f86150496094412785c30b96148468981f3046e01f603e825f84be0c44496425f8c2a241c2be890880fb01a4551850f15d22cdc06c807c82db0bd4178862d192104a62e181b90b9614843588d1300c61854039827f049e00a4010824b04a2096431185cf02da097c0678135015e0b540928129026e04bc25681a114ae2c9c1858af71582130c415430b963e2b1c591850d0986210a0b6c1b900c61854039827f049e05b4183c00714aa0bce3188a508373018c30a807304fe093c00385cf0b86173417983c303722ae45598a3d155205b416e8a8b085a0b3420d88fe85e71854039827f049e00843c78596837301a40dc861500c601cc13f824b04a2093c12c8d130a12366c12f816d05e62bd454d8b2f14d62cec13c82cd01b2106c05c8d3e85e7173428485c3085a173c16e823f0136344c034862304b21854039827f049e07cc010801b0496094411b861705e603641838469052e01941858d7d059a068453d8767030a20a2185c6171236106c20b84a316621164491430796662b94537807d866e00ec05c807d0026192433242f38c2e21544ad8311120105b601480210b9e170c2e6813505aa05b4092425f800e290c5208a3704f200ec05c82219a4e01f2031c063037206c458d41b9836214240dc411b8dde1a2408d407788d221541668af880c7170c03b85cb0a420bcc58d85cf00c60b7417b822115ea2a6c59f8d2d059a2352110c2f300ee2c6c2e785c300c60b743858cef0441088e400830d1015088617b82211192170c2e585210c2a088c57e85411ad62bbc1918948844718541668a9915460e5c12f422185ee1ac468988c904462bf41108ac084470b3454c8aa3072e143434e416585ee173c2e182dd0b9a10b413b822308d205945a242f380ee2c6c2e785c300c60b745838aeb15260b345878a2d0c2e172c2e18615160a148432288d5124a24cc177c2f505e211ac232862d059714fc29c8c9080ef173c2e1806305ba01dc55a8aab15522a2c1668d810a8614f451386170b8617342848ab3085a2ae420d88cd123604ce31782ef05e60e4203bc06300ee173c2e182dd0e1633bc28480890b9a170c284842d047e0bdc099822310aa0b2c57a8b2f16760b3420d88cc84470a5c0f782228597)) (q (ReplayFast.packedGroup 6 0xb7430f832f1592185406d811b15822b0c56a8a8d059a069a08dc29708ca11ac0d88069064203046b8838f072e013c04886730e121af408d85410a7e14e45168aeb059a06cc46285e915a5046e0d88afd161e0b3432d40db8c2a0c546cc8db28113187c031832f000e02241de8a46819b185c30a8941129211a405ac541168901f60318077159206c4034861700fa2bd458a8b3f159a014419080c1016a095459d811b096a036c34a87090ce6354404840b5962a2b341908b3f0c3e0cbc3108615160e0bdc4a485730b6a252a03ec61f00c60cbc03b8ac9036201a430b807d016a02240668ac115aa2b1c0b584b50972001c51f844d0b86173409a842882d7014457380730c2a02b41258251018a168455f822f1989057629f853902da2312066cac90642033457e80b78b96170c30f86210b6a148405b40cd81820c840d880690c2e014406683b7012219b4390868f0236036c25a411b80a201cc30a80ad0496094467940cd80a2030419081b100d2185c06684b501b61a5438486730756024206dc4bb03a5033602880730c2a02b41258251197e08bc57440898c3e018c1978077060e036c066808915f1036e30f832f0b9e170c12f8ad0819b187c19785cf0b86033414881b100d203040288ac9076e024433887130d8a187c1978089064211942358a35076e01442e585c30c2a148459983370a1a0db44a389b50bd20bd417882ca819b173c2e18b4508d20a4205ac61f065e2b240d88069000e291c5768ac504b62c740448b19016a00fc0638051000e291c02a8b1307220cdc28686710e261b14032836f06d102d602881b100d2185c53280b5012219c438986c5019a02b425c84131a19033603986210c2a09a412540898b9e170c12f407d8c3e018c1978077159206c403485cb0b861884145807d019a0154044806f018e02bc1d485b51a26148406d82f709a219bc39186a7023607e40af8afc8237031c01f806f047a094404340db961e2b0c19080b78b422172044c06300ee187c197807d0c461884132819f016e0b3c03180770c3e0cbc03e8623033e02dc04486170b9e170c18781f900a22b240d880690752036c391866f0721036e17b80690d4e057c11e825714e102de31082651592185c30a8b0f145a2bac5618a6300a20c840c180b7103a1fcc405881f090611ac2ad82fd05ea18b40fe40cd800e185452a8a45147e150417b83b88113018c03b861f065e0e9c06b80cd159205ac0fd8af880fb2b2430a831515da2bfc6cc825b163a1e4c4a4830d02be1c8c34f8d4f162501de003807700fa0224047c577149901f631080630c2a01f403982870496093c1348077019207cc0108ac90b9e172c2e180ab037a166c2cb82dd0a0e046c32281bf037a001c52184b314a2351c51d80510aea087c06c82cd1945022631080630c2a01f403982870496093c13480770192008456481b100d2057405783c31a2610840448147011e1062044c2870c2a01cc1258251000e290c25980c51a8e036c34b8cc480ef01f4143861500e6092c1288063159206c4034807715ea2c545718acd00a208bc19080c102ba331a03bc0630c2a01f40398287049e07cc010801b0b96170c03b80970156166c2cb811b0112001c5218a3f1a62351c028832119c9046e010801b000e172c2e18a470113160c28e40778c42185403982870496093c13481f30042094456481b100d2001c0ae8077078602bc063811b148d01de30f832f159206c403486230c2e022408d84d71a2601dc560831315f101de03481b115920e4433887130d42187c19785cf0b8608fc16e829708d201dc572822f043908fe03481b115920e4433887130d4219b439086af0c2a08fc28385950b3a09dc2348135083109de5688ae5018208bc6ed423f843e08bc09a8adc8237001c5218a3f1a62351c0288321198d022631186170c3e2b1458c846909ae13044d3830912e901f60d880630b9e170c30a807d015202ac2cd850701122bd4583823f037a06fc16e8a9b02362cea11fc007149a185405580a90b2e166c04b80a30c3e0cbc566850f0bde2cf2044c61500fa02ac05485970b36025c05185cb0b8608fc0de81bf04ee0f5c322808887af025c0518007148a17bc586427780c6129c1eb8088847f185403e80ab0152165c2cd80970146018c2e785cb0b86187c197859f038a0b7411f827705ee18bc322c5ef0a3918be0038a43148e28fc51d8321059a23122f7c03f0b0509de0e28ac904ed08fe2e785c300fa028c04b80ab0c2a02a42cd85970b3e071411f42cf95820b3c530459f8c3e018c1978621019a035c01f85b90b0714ac03243a78c3e018c197833280fb018c003807d149a0e9c2bbc14716410e9e58382f7162a188c30b861f065e2b3419083a70a77185c4a086230c3e2cec25284a1127e35d44a1450f960e2c543108cba8a17051c59245098c3e051c1954421800e291c2108b18894f2c2c2348419000e051c5224467864224ea0e8c263010d02de0d880690c2e185457f8a631586060c05b832103a2207c40e8695071e245220ac67301210ef62e785c31632097e234841904be0a5a148c2910832097e09a82dc81af188c3108265033e035c17b825f077a11a456882cf14dd0ef630b8941110e0c8412b8a5c84bf185c5628a651632060c234881081af185c57f8a6315862c2c0c1832108d2) (ReplayFast.packedGroup 6 0x48c0c18b26816f185c22c844f0961028630f86210b6a185c30a8aff161e28b456183210b4226ec4d582ef1295027619981fb05ee2c6456883210199023e020803f1a3e295c406408d80c6010c30f832f00ee365c310857f0142026c1e180d7007e074203bcd97000e29145238a3f05ee119a021c0770086036c0038a4d00c6023c59f8d97160e06c44d48cef0c3e188405b82130b5e0ec4048808d0139036e0298b2e813b033c140866f0ce61c8c38486a70d7a363c06d8dc8811b365c58381f715c5010e047807700c6365c677809d008604a404680cf1b2e26a414080590c46185c2e1861f0c42173405b859d0b5e04dc2a0815f0e461ae438380db0b0a060c2838229003601941c284db196a12c209bc0c315a904a66cb80c31585010e0318d9719de01dc047809d036226a430f862100860bdc05b85af02521854358809100a61e4c2a08b3682530bdc06782810cde19cc39187090d4e1af406d82ad04a209046c781f70a822ba206dc2f7019e06c41408059063a0a9c32d8cfd0592160c00d8776816f033c14086230c2e170c30f85cd05660cb409a814d09b610a425840439b2e26a458783b7160a033c30b8053066e024433686710e421c4c34786d30d8a02dc2ce8ad71b2e01641b7837100ca010c58140b79b2e2b0c067828105660c746be8a67039902760d88d971352001c30a8a55148a0edc2a082f70f26057c391866f01160242047c0630502185403b83c30b2e169c59e80630502185403b83c30b36141c2cb85a70ade365c677809d019e023c15681dd05ee036c05b80c31ba502de12880b71ba5036e1e1804f00a61ce454c81c50ef102de17b8275075606c42ce80b7012219b433787210e461b4c34586a71b1e00340b381cb07a9023e03183ab1b2e33bc30a828100ee0f0c2cb85a70b36141c04e856f0b96187c310831d065a0a9c28081dd05ee036c05b808f018602e452e408f819e188c04740b7816e374a06dc0530e9e1e343ae820b15c102de13a80cf03620164048866d0cde19c433987210e461c4c384868f0d161a9c36286bd0d76196c164877700360094032877906de07341b486d8813b001c529407780c6365c03b8b0705ee001c5268b3b159a188c30b85c30c3e173426b84c112ea12944b98423026e10b203bc1b100c6365c67780771b2e027456880c30756187c31184d71352185405b809d168a2c2c17b854103ee1e4c66f8242813b07ec6e340778362018c1408d9719de01dc06780db02ca05ac04e82ad056609442d3812902da030c563416d812219bc39186a70d162c9423481a7161904a66cb816b01b6187c31184d7036204a4048866f0e461a2c0b641a785ee2cb20b6cb430362365c2e185cd08d20a5c168842d0d1a2cd417b898a813b365c0b5816501b6187c1968129013905ae13a8a79161611a4330416587660cd2094c61f0c46135c6cb85c30b9a030c5618ad105ee11a459a814d0845036e30f862309ae014c5828b3315960bdc260878a813b06c46cb8cef013a169c2e586210a02024433787230d4e187c31184d71b2e185c05b8b4308d2036c42b8cf710e5036e30b8469161a0bdc0fb823d041625da05bc61715b22b9455f82f708d2059204ec0cf0502365c31186210c2a165c15880a104ce00fc6be819d010901de0038a4505ee06e2031c06300ee01f65578007028e28f2031c077156a018c5648aad0c3e0cbc5528321013a01f455e80b7155901f6554807d07662aca03ec0c10356014403680910ce21c4c362807d018206ac02880910ce61c2435e866d0e421abc19086151bb60a6c12880db155601cc64740db9576001c51e80551b0208ec12b831b1296296c10c80c70bde251a03ec3c30c2e18542ce85970b2602a428384b900fa2aca04ec06300ee2aa45648aad154a030455a806d0356014455c8af1012219b4390868f06422ae455280c10731023e0948d2481130a1c2cd407d8826342a03bc00700fa023c03b80630c3e188403e80db0b6a12740e48ac9036201a42e785c302da02241db809d02d60b5420c8465034e0c7c6b58aef146214e402880c50b42134430e866d0e4e1c8439486d30de20f541e984c506ea2c7a0d3c5a112960c44476416b80fa001c69d80690362018c564807700fa187c31085b501120edc04e816b028e001c2e785c30b4204c416e8a3b059a0c2446c409d813a2c420c1c61505ee0c2a044c089164d05b630f8ac9036201a418e832b01120edc04e816b828e001c52180c500a202442d0866d0e421abc6a3829c8237001c30a8a4505ee15046b940db80fa036c003808e81b7036c03e8063000e046c2858a508237173c2e18469083211b414b40db8c3e018c195807d00ee051c183409d800e051c5234089800e334a03ec07700c62b240d880690b9e170c30f8615065e01f404e80a901122bd458a8b3f159a014419080c104aa2cec0e282dd153635c416688c505ee16042b98b0719fe0a6a044c07d0152027430f8063065e01dc2e785c30c2a02240e282dd01b6092c0b58ac114522b1456a8a8d157e0b341178927023505ae12885cf0b860b7414b8ac9036201a40b58321018235c41c7816d034e2a440278182834f35c402881838ae60a6a0b6cafd15d201441178cc682d7173c2e182dd15da28bc58e8db90236057618488c882370a5c232846b02ba35c206dc5cf0b86))))) (q (q (q (ReplayFast.packedGroup 6 0x2c5c04e83151af22c642148d84813b016414480af044e2c4c1e182c90d56030c69f408d80da00946cb857b002e332404e83ab011902760298a98811701b46648007148e34c451d8a3f009e06d4190808b1472035404e81c314a20ed4048866d0ce21c84389868f0d0a074c08a81170592127c14b409d800e332451d804f00da185c66d817f039a1a4c34a87130e121a1433981170122104c1d483b509722942045c007148a291c51286170c42063c0708a3704ca32e412b889b112e070c440853d0a8604cc5284043802e33240218025000e022c5268af5162a35545668a9b02820b340608321150600dc0a6868116721c8434784c303a5022e00b8cc90b9e170c16e861f004a0cbc14b8ac902b607a4021806d071e022c0a6808d036a027404b80b1016a024204ec017004a33242e785c305ba187c197829702b607a41c7808b02820534066805500ca0dbc6648043159201b404681b5014219b433887210e261b4c34280b50386035c0bf809d01aa29fc5428a87097a0f440608a7681af06d4664804300e2185c0bd8d5301a60b3408b8af7082e2be205accc9008601c430b8cdb02fa05fc069809c814301b41c8409d836a19b433887210e261a3c3428115059a2bb45608d3d067102366648a8d152a06ac0608321012219b4390868f03a6073454e84bf02fe2a7c0e18cda811733240038a43148e28ec51f82cd0642351c427403781aa0452012c0250502365c02c8017199201c400386170b9e170c04581bb19c6034466d817d07460624014801907521ddc11482d70646363415682b30a2e09442c189a91496293451d8a371472014c03681b5017200da045c0250502365c02c80171992056c2e785c30c3e1884045832d05ae05e40f48777045a099c04e801b0052141c065806519720acc1b780ab034a070c2ce8b2102b607a414b807100da0e3c046804f158e2c7c59280c30dae214a046ccc900e22a3454f8a990186214c02986d68117005c012805905c21ddc0148cb90386170c66485cd02b607a404e801b012e05342138141034a01c430b817b005a188c30f84d701162b3454d8b39167612fc20b891d062225ca045c05900ca0dbc0bf82811b2e332404689a9072e013c04582b3063a02841d5806d01863372046c6230b9a102c02c80650b96188404683870a020d7204ec0251b2e001c5268a45013a150452a40a19586150456a408b8b3a022c0508ac30a82374a050c3ab00da030c374408b816a2c2a012c017004a33242e785c305ba06ec66d81891992173c04582c2811f001c524408b8646051c0038a4314760b3403b4063960215045934025802e33242e785c305ba009403886230c2e1854031825904fe023a031c0171992173c2e182dd0116187c031832d0141033602080cc8143056c0f48cc901422c82066c0710c46185c49b40a1872e028403b40b78b9e0b12050c2cd15d6150457e408f849e00a40bd81a31afa050403ec07d152d022e14180171992173c2e182dd004a033c30f8063065a0acc2d38aa100fb01dc1668aee80ef057446e4063804a173c0a082c48087013c0288a90806f00e4110402582b607a46648071000e18545218a4d147e28ec13c81ab059a009452a8541148a09fc12780291972070c179402580da014400386150506022c1d580910ce21c4c3508025044a07cc0fc824f1489009614180070c2a141c2ca85a714a5005e0318d97002e2c6c012807d1b2e2a940d58aab04ea2ab40608321155a2acc02982891b2e2aac6778aa704a6058c6ab4025802e018c6cb8b1b011a2aea00bc077002e010c03185cf0b86009401b8147025e0b5c04780a1164d023e14480590b9e170c16b8297045a145c6b080dc806f010c01280170a11009603b82f7002e010c0318d97000e185c3108a47016e009401b885712820a3c1318886806f001c01b84b2804b018c30f832b011e006c01240b7800e291c526861f0c4229542da811a804b365c01280c900de001c52380590c2e18841448a4104c6094c041888703ae326c259408f800e292c14480590c2e170c2e68229044e145c1688d61147612cc528842d022500960038a470c4209942568a36802f010c0318d970b9e170c00b89a900ee023c097814705ae2c9c01280a183062c82012c0630086005c6cb89a900ee023c310802504ce00fc068806f03c60212012c0d1050201642e785c305620ab40128323003602843bb408f85ee365c6778007149a292c19b800714aa15041db80d10502023c156825104821ab437786cf0729009619180d1050201642e785c3025e0b5c0ed8777045a00942c1858d0ef1005e0318043013a005c01f8147016d005e0a3808d01a20a046cb80590b9e170c3108267056202dc00d80170eee08a416b858d037a02ba05bc5cb011a188428080d100b2188c2e785c30b9a04bc03282d7029204ec3bb840b070e00b41ae40a1825e0b5a04ec007011a294a047c00706462922046c2810c2a145c6d8407780c6010c0038d97148a051c58040438c3e010c19780631b2e016400386210c2a01dc5268b15159a2c1c287832105ee00fc06389490a7600dc59f85730afa252c4a385830b6101de03180430c3e0cbc03b8d97011a028417b808f013a02dc31186170c3e025c04d836a816f365c30f832f0142027402c86230c2e170c2e68065016e136c2588429026a) (q (ReplayFast.packedGroup 6 0x11ee0bd871703ed11e603780730ada099a132c06f00e60a9c132447780de01c424c810f034111be24a844505ad11b62ec877488d70f740fd423b84761522132c56b04c905e6270855b047605e42a344698ba60b12233c6270f2911963c183110ed500c6018805f1b2608720cfc06f00e2125c0f2819e884f19540fd44218be61842193c32702ed10662ec831282930a140ff814887fb011c04343fb8b7616fc20e43f9840a081c2eb43f781a20c8c1564227876e0cdc2868226841b08c40fa820c87af032c130808687ab28240fc43d380ae10aa1e8c30f0a8d0ef62d186530e390bbe177822887731bac23743b581da080a1d4c04f1925039e0e080e701b50e9e0d48cfb02310ad60658086855f0ad404c82ae874b1cb4319430b89460c2c30d843119650e8e0c781dd89ba07721d0c3db086207ea1cfc1ef06590e661f6812886bf038405a43558ac618aa00ec355003a0d7a1cbc04706760d5a18ac52d06290e562e98502872712441f3840a87231c5c6bd438f8dba1be40f485bf03e50e161f3840e86db14bc27f436b85ce0b1a1a7c34f08210da631d84da86cf174428042d787ca102a091c5f902460b5a1aec71903f10cfe31d862a867313940694307860e1bca19ac1b906671c7c2ff43278dbe07ea192c63d0c55079e37886f30dba1c640fd85bd0bfd062627484e7005d05e60c4817883b3079c0ec80ae863f043c162431b828a067218ac4e50a010c4e38d85fe861f1c64382430b83920cb2183c7190bfd0bde03780c9015d08ae023808480c308ac335806085eb13ac06942f3892e068a177c66b00bd0b760e080e701690b6e22c82d589b2189c26942d39932184c0f842d1836a0b3408a42578aca095a031c4f300c50b3e03781a085971264315424f808a093a164c24b06ad0a76193862a85370c94315429785720b02148c2b10c7a0cb2147c5ad0c550a2e14185a7056109de01f808484eb0054042426f808a021212fc5990b2e13ac092425b8b1202ba12cc0df01b5095e272812483af075c3324255822e33ac33c425399aa073a0b4c1171b6a05a2127c19301920212126c0c9010d092e19f833d0bad09260bf80848487183429a424185a6172416d422180ce088211fc0530c9d08f60d48ce8836709e40d94037835200da116c1a91a2d08760338dae80c30134030405d809a017202fc04d00bd0146028821c82d301a40b4422b80a60da2114c05306cd089e029836c843f014410f4117809e045a08cc04f023104560278114844b01b41c9407b80ce01ea109c5dd07f507f62ee83fc83f717741fc41f98bb218020fbc5d90c0907ce2ee83f683d3176c27b41dd8bb613e20bdc72902f5075e389867c83a31c84334416d8e4205b20e6c6f70de9072e37b86e683731bdc37141a78e1a1bfa0c7c70d0df505d6397817483131cbc38041838dde1a6a009c723002505f6391869882f71c9c30e41798e4a18720bbc72b0c3905d638785c08027191c009416d8c86004a0b5c0590eed059e03a839e810f01bc043416580b2089a0b1c0750741057e03a83a482a718542a7414d80b208aa0a4c0590451051e02c822c828301cc127413780e6092209ac073049504ce0398c8c825f01cc12641298c2e11e2092c6150aa5046e30b847a8227185c23e40dd8c2e11da06dc057024902160378084810701bc04140d78c2a1542069c6150a99019602a8064819b01c40bb40b580e205d2058c07102f5028630b847e813b0e3400b4007800e2942048c007149d02360038a4c8117001c525407d800e28ea03cc0071471018e278802e808702f469740258d7e1b4200bc0431642005c664804300f206ec0ad85cf0b860b5c0f480251b2e185c038817d003e00a4113828900c5009600b85cf0b86332402182d70c3e0094195807c80f3005c01280430b9e170c66482d70c3e0cac03e80791b2e15ea03cc017004a010c04780cd02b6173c2e18cc905ae07a430f832b00e2188c30b8621052e0e3c03e8d9700f232e40bd80a9012e070c13180870346050c0468091158d01e606680551992172c2e1802901c2089c115815301320a2403283850a31010e0128017000e010c0a38a4d00da06ec66d818902fe338c6648007148e28ec6a48a37147209bc02781b50072022c03c86630e4619bc268408b800e094412b8d671489010e30f8025065e005c66480070c46170c2e68043149a2c545668a9b02820304190814d1672022c0e18b3b09aa109c20b84bf1349022e59c8cc915362a0c06a804f159a355466d817f039a1a4c3898685022e104c20b8d851675010e01280431b2e15ec30f832f002e022c0a0814d011a013c0da809d0152070c0b2809114ee2b3c56880d5082e0282048c5c319921734213861f0c4613540da80b101820c84027806d00e2185c048817b02fe3372058cb171632105c25f89a5061225ca048c04f00da016401480d3044e08a41648507022a1a1c38486730d8e02440608d091631027600b80250c3e0cbc6cb857b011602340da804f00e2188c30b8cdb02fa068c06980c70162027405a80a1822e1a1c3848673014102d65678413082e361456840b180b20ea405782890d61027600b8cdb02fe009430f832f1b2e15ec045808d036a013c036809d01820c8466e409d802e188c66d81a3018e185c038817d01a600a403680251b2e15ec66485c30b9a) (ReplayFast.packedGroup 6 0x28c02a80070af62ee42cf8413096a0ddc02a837517ae05145af818f0af600940a5816c804b06a423080d501b2045c5bd868308ea016c14a8bd2800f0dc41bb8375078e0f3405380a300ae015402580070b4a16b417181b3004a07a425b8bd5176e2dc45d6814502962d745c380d503521cfc2a68bdd04e233d20f4c3cd078e0dd41bb80070b4a16b41b7837105c606cc012822703d10096230805900ae01540258b9b17262e745b28b9f172211d41388b9900da0cdc11280250cee06a40a58b7c844f0fb4209846100aa0c2c23a834717b2089c5e7430b80ae01545ee842d0a1a17e42fb854d0ee5089e19b822702c208920f4c37106ee0dd41e3801300aa2efc5d781e9178106ce1b783cd078e0dd41bb8371000e189c2d282e30026029c0518055061612dc0d98347175e07a622481e88367028c05384b70826016402b805516de2e6c0d98b78868f11240eb430b97aa2f04094839907fe117a171c0a70146015425a8bd5176e2f0402a8059014e028c25a8b9d17ba09ec02b8b71009605140a58b5d170e141c06a81a917a201b42a68cf4800f0dc41bb8375078e004c05380a300aa001c5df8baf178207a425a83e70922051420740f1814e008c07841e980aa0dc402b837716d60dd45df836f08be052c0a284131702164c0d480d5022e1a0c02d81e908c203645ba8475177a0a5619b822483d3029c05184b483af008c00a8356800f008c00a836f06ae0dbc0eb8375000e07a42a88007014e028c25a821b892218aa109c04b059a09e439b83a6800f029c05180550c2e12d400341e986de086c0ebc023002a13f41ac407b80f6075c07a40f18ac6058a02fc3a908921d02009c421002603c4306805f03d2115c109421b880618aa109c36f014a025402c8055004600541098bb1189a16341ad852d0aa60acc1c5421386de029404a805900aa008c00a837706e22e4c5d7835b0a5a154c159854083d30dbc30680550046005422b84510f9a084c294852d03d1084e3ac879d014a025402a87e105660a545d2837718bd07a63ef835b06c616345d8406180aa2ee2008c05516bd0016008800500c1063e02b805516e505b602a8b8881e3017c2bd8421014e028c22884b680bf004c21082eb0a8e03c42a4805e81e31174210401385d2108422b86390026183c2ba8c7c80bf11743b440138a8e004c2108451014e028c02c853f0b29004e02f80130a521eea009c42108a2004c077845d00be084c217816d0f521f943e880f10f8505b60098421027e1144077863908ba017c109842f02da1e843d687a30f56122410a83db03f61d443af86e10ac2082c1d1416d8026108409f845101de18e422e805f0426008c00a835b00aa05b43e287bf0f8e0d8c10a87550ec2082c61e837d171905b631c8421085e05b4244834903fa1b8436d818f0dca08543dc84dd03d215843b183db0bd5085615383308427108421787a70f821f743f08451069214a43e687df07b617ac653821280bf008c00a8421002611741ad80ef085e015402f87a70f821f7422883490aba1f341ed82130dc21b6c0c786e503d20fec1bb8bae80bf18e422e80ef07961e843d484510bba12242ae87a307421b7c18581768027108422e8013084210bc011801500be164c1ad85250a5a114410a83cb02da1f1a10ac7cd0fbe0d8c5fe416d8fc21f9c3eb80f189120f6c2f58ca70741017e0098421085e015c02a87a70f4211440a784890f46072465940138a9e00cc02a8057029e078c0e4842108ba02fc217804b004600542ce816d0a5214941ad858d0e7a1e9c3d0805f0e8a1d443d687a909121964078855d098a0b8c3788769071e08541a3801282db10842a780330b3a015c228845d017e012c2cf8c71181e0ddc06a873d00be1e8c3d5865706ca05b410d82e30ed1167e05380a3096d16762108451014e028c02c8595896e31422a7c421014e028c02a84510a9d164e2c9837706fa2ffa2c9c05516b20dc45ab458d86ee0df4635453f8a7e154c3ac45858046005427e835a8af70154642837717b515de2b6862a8aa301545ea8377190510862a884208aa714c4296875107961d6a29cc3db03e5108621082eb18ed10863a9853905d218e430885f10b9210841718cad0b0a154c2bb84310af514e602b805505d6055c0aa8103192d0b8e2fa82e30a71161602c855118a114fe292852d0a7e15dc1e5877b04321f9a2c1c05900aa2e5c61782351891160602c805506ea0dfc5cb453f8a4a14c429f457f845e08c45d5457b8f8a08643b645778ee208643ef4575814e028c2f984b68aa71f4c3b782190ead154605380a300ae12dc25a85f307da10a22a7c4b7176d153602b8055059a2dc22a4c30d0f31151e02c80570481150e24c83568a832e2c1178ba48a7f1da410c87aa8a7b15b429dc395058114e602c805705720b62287c4e30a39142e02a8bb1046230da1c5c055176208cc62f423f8cba1b1c1bb838a843f08fc10f40ed81da038c0ce4509813602642cd45078676059a27fc20102c90d0e1a185d682d316cc31285b681b306bc06c818102d113e6063806489ef17e42eb44f189be07a226cc2e1196d135e272824502a503fe15e80ff0589134e2b884e10a8913461a58351005d12fe2298392897b15f428944b38c7a0caa256c5010ba60b02253c5e3086a0c4a23fc63f05ce0e7a23ec5690c55))) (q (ReplayFast.packedGroup 6 0x26dc168438b80aa004404a801506e705fc0c3808516950d9602a8bb100ae2db41b28bc902962e0c1b984c10f6d0dce02a8413014e028c25b8bca86cb105c21b843b00261f8a1b1c5a50c550d6e02a8b8106e22e0a1a4c05505c72f341b88bc282fb0dc45d3406d8b563252008c17d00220154036834917610a6e02b805506e22daa036c01100da05142c941b386e22e520bec37d06ee00440368c6b028a2ffa008c06d06de008c00a8357080a05f4171801100ae0154229844902960ddc5a781b316a108f6021822585360a3c112417d85c601b4008835b02fa13040a58bf682fb01545ac8363075e015c5fa805917f6052c5fb817d0e862fe4118823c86c7016413c8bfa86b70b8c0a2806c85c701b402a82e3080a2d541bb8bfc83eb008c00a840306ad05b62ea85c9085901e62f185fe80db004424e827100f20d6c09e81f500da084c1bf8c2b098205b20fac49d06b604f40fa435b827a0b5203cc07906ee0dfc600407980aa01e45ac427186b60ddc1bf8c6e80a30ddc1ba805083eb0ddc1ba849d07a6015c02a8b8516de06ce260841b0f9901b624e83d300ae01545c18bc909862db420b87cc80a301545eb401180a20ddc008806d036601440fa837f06de31bc1be836518fd089e14682330b0507d631f863b03ea0ddc112837f18c907d61bb821304da08cc0fa80bd08c507d602b837f182501460d9806d00220dbc02b8055044e0d6c1388bc904262db41bd8bbb171a07d41b2863f0c7613341128b831752030c117832100a20f243cf427186b60154113836f06ea0dc41d68bbf04e22e3c1b1805900aa2e6c0fa805716de18fc31d84cd044a2e145d580c3045e014613681a900960b3419080510e76333a1b2c27106c704f426d435b80aa2ec41ba8bb4868f15ac3154271804600542038356844f01545e5837517a908960528095056506ce008806d036608941b7805506e2051422981d7175d0276053805500462ca4046c09d011908960d9822700210876242846a836701b4008836f028a114c0eb858c81b30ddc613406d8022036400987e3043a0894217806d0fbe0d8c2f087cd0bfe1c5c36e81b306e610bc22487c103fa1234081874a83670894008814501b2004c3f1806d0fbe089421785e10bfe1c54396821d00b201545c9850d0c6501b6112842f043a0364009874300220dbc02b80550096008c00a837704e20d1c0a2840500da2da422f813f06b6104c5bf85230fc20f3c1d681b2868f08741bb8055068e0d261b88bae868f00440a2822484e30ddc02a8145177108961128270861717fc1d2871484e3087406c80130fc601543e0844104e20b8c1b88bbe85c70dbc0eb427186ee0872124cbc906fa31fa113c055028a2ec210ec0d90022089400987e300aa1f042208227043a084a113c059028a31342858758844b042c008421d979205b60b68210842701642c08c5684230dfc620401181b2016402a801117f62d64108816d17f10846008817c841f1c5c36e81fc82fb01545ac837f1802164c1b780f280230ddc008416d84621d6208cc393097103ce011801508a60d5a008c0d900aa2d7400880f30e86104c02c8b5300ae2d3c5aa804b075a0dd45ad814b16a2030c0d940f380ae0154079844d02a103ce2658078802301545aa801116a2052c03cc37516b5004602a8b5d00ae01e41b781c902a203cc26384c908a6164c00885850c5503ce02a859f16b9036625d800880f7138c280406d80b201545cd81451725016e29b853509c6140a021c0a5012a16ac29b856d0561003628f85c50a35002e118875280130dbc02c8055004600541e6800700122ec4626837f0b1a31bc0058bfd080a0d6c27a850b186e00d411c81f50019002e004800700ae302c02c8c4d079a03541128055176201646268239186d002600380570012036460a40098012001c03680a70146002c25b8c02801700241b78013079a001c02d804308be0fc40a58095002a00cc06a80d9185a01ec5f6824900b2316401980f50016197411c8c4280f7061c03d40d98012167a021c37f014e028c021406d8012029c051805b06fe0514021c4b70aa10026209805b06fa0dfc00383c7079a0dbc02c8057004600540b6806d00120d6c021406d814e015c02a84490aa205441c98c9e80130024209837d06fe016402b804398fe164c6088c5502960354614822d1942197411c8c3c80130dfc1b7841300b2015c113814b001230246128bfb0066035411686830cf6015c02c8c0901aa028c00f80f302fe060405a8c18801313d402b800917ea301401981f5046208e4006c65902fa0842004c14b09ea104c02581b500860944004823918422fe406a822d0d0634ac10e8be1072e06cc0368c3e8013012c32b865919d605f408b81190012000c00680d503a22fe410b820e8087029404a80d90cae08e46108bf9008630cc15682e50425089e02c80571826315c6008c4101aa08e4112c65719d60b420f4c5df0c6505b602d837f000e0f340b641b3859a09e41d3416d8826051409e8c2b00ae304c0d4805918ae310411c865701b333ac166811880b7004c02d84430f79016e00380551796016c1e383cd014e028c5e4814502962d645c180d9082612da06cc05500ae2db40d480d500b22e5c13c83a880b7015405380a300da01a45e38b77004b11d425a400787961eec1bb83c7014e) (q (ReplayFast.packedGroup 6 0x5ec1c841b585ca09020d9c5df08d906be0008744835b00043d041ab886e27fa0d4c43d087e10c44e8418f88720c4a05fc0bf047d062e05f8378806b00d410641858c7616e200ac1c3002905fe31e821482fb159c26b41598aae134a099c489074104662b48314822f159419c41158206136207ac03f09f103ce142813281ab113c21540cd841615840ee40c5861e17fa060c4e50aca1402048c5d505b1022e12c8158800b001410f406d890a01b2041c083011615744f8408b93ee020e2ab855913e501f645b855f141901b6246882880d71254205403786ee00da034c0c704ed019e1f3812880c3070c1af405f89de00ba02ec5df0615009631e85b4802b0efc01240118c6a0bac307400b8c760d1a003c0070f8210e43df4007887e10d43e6400180160004003837700ae01541ba8b6e800f015c02a8001000e002c008837702962d82008c00b06ee01540008057002a01f4003800b06de00440fa818f019a183411e8b6700aa015c02c8b6516c608bc3ac401586de002c00080f300230ddc14d4009890a0f740f94001802200041b78023002a0d5c229844900161edc3d9841b0011010e216845e807318f41974011801600e402e8055008605f41368001000e052c1ad80c10352004406a804b00c203340e9805f05ce1cea030c0550072010c005817d0002001c0a5832106b5017e349868f136e07441b08116808700e4000800706de0d24306804300b6002c02a80390022001c00083490b4e017c1dd805d02960d6c0d480d5002a0184061806900d6019c5d083d7169101a613d804b0fb501861b8800a80bf0dc45e2405d80b201540d9405187de175a000c00b06ee002c1ba8000807b1c646bd4001802203bc02b805502a2001c005801106de01540288371075a2efc030805f071601a4036803d01aa0154025811519ea1a0c03380010cf601745a6406d80aa024405280c5175601b4112403d86de01540058371177e017c1c5801101de029c05181b7007a1542034c05500b20b345cd405f8022001c06a800b075a017a030c05900aa2e6c052826d04f62eac6d48bd880bf0154051809500be07c403080591736012c13c82cd036a33d41e687b680c3019c0348b4d03162de202fc05900aa2e6c0258323175609b406282cd036a33d41728736807b075c1c982d70971001e02a803906de004402b8b6901aa09c400583ad06e22ebc00381b70836017c5d280830d0619ec0c28061011e008c00a835706b20fc420184fd053a2e2c01e80f502fe114c64b405f80aa015c5b480591726008c00a826d018a017c1ab4007830a00e402a800b04e2016402b8bb70996001c045805500ae2da402c82cd1725020e01c80550022015c5b480d500b20b445c9403986ee002a019c05702a9002e00580390022015c60580d50066020c05f8119099606aa08cc00b0072004402b8c0b01aa02fc08c81ab98e206dc1d7805718160164626804b048209e4166873719e90466005805718160164626849d00120b34045c2410ee1020e0088057001601540778154801700cc005803880bb02540118015010a0d5c0bf808a806f0df4640400b8296084c0058210806700e402c8033184a002c6104033810600dc0d58039002202ec01980cd039e1a4c6a2811900b9022e1f880f4806f0614066803906fe0df401b8083002202ec019836f011603540d48252819b12ec066408b80aa022c02b8023002a30446098c170c1a150c11e41878926080a01bc083002203bc02b8055029e054421787350072004405d803306de012c1be81af0976114c226845b044e1d1c3a4874d035a0ebc1ed85e3039e17fc349868f0e2a35144db81d10dca017420f8037042e0154045805918aa316c0fa860d0479020e008818702fe025402b8015010602145ef408382fe00440c3809500b20054041808517c5020e0d4801102fe00e41be837f030e02ec02a808b06de020c5f38be917de2fac30681f5047a2f9413c8da4844f10bc229844d08b61d1c3a4874d07b6178c20e81cb066506be066874a830b0044077818180ae01540a74119844e160c1188c328107025413a403980aa00445d8811900722e0c04184bb00aa015c5b681a901aa045c4db8693012a00540618373039d020e02a805716da00445d8811900722e0c0d480d5022e26dc34980c3019a073c0bf818701062d2a066c4c10011020e061805500ae2db40d480d5022e1a2435a8ca100b22e5c04a804b002a020c0c08ba3019a09841e583c917521d0c13684148303030c02a805716da06a406a8117136e1a4c02c8b970146007c035827307520f1c0e780b503022dda066c095002a020c128805900aa2e5c1308b8d175208bc13680c1053100e602a803902962f2201cc05506de008c00a803907e20fd41ab8bba8073015402b842f01de028c00f818500722d2c0d78b77019a062c0a841af80aa03bc0c280391696025400a808500aa015c5b680d5035e045c341867b02fe03d401e8b8c8073015402b8b6d01aa0d945bb81af04aa00e21b2c0a3003e080a0c2c42f00ae0e4c3df842b093a12a400987c108861f2208cc01100aa015c5b6836f08260d945e4841706f62f2c08c8bba807300e40c280f4823303bc05380a30232075a1c5c023002a12541ab4365802201545d8836502962e0c061805716da06a425d80d500b22e5c1c581cf0d26) (ReplayFast.packedGroup 6 0xb419e8141015209ac00b81e90b6a189c00283d7093a05c60b880fd022a266c0c3c05d02fb061c188817c830f23ac2be88e882fb25242be894682e3045417c80bd9af61c54184830d0e5a235c10588d4800b080c25a8103058e045418d83a5085606a40028631030d00166448c4518ce321c6418c5d17aa0edc286822f017a0012068c047011215a4272811702a605f41cb833b048e034407f8c9c81a30e5c03f804700de141c1fa83e7093202bc10a8171080a06fc09440898ad2034404482630b4e16a428085cb09ce04662a1862a811315a4143808902820f040168159002e0d5c2d282ca81a315a430a84e501a21404249836281a3159c06884e5023207d6297850082bb2ee4631823318a5046606881190c2a159c06884e502ba126431585a50a0105762b384e502ba14020f4c497067d071e21e895682bb03442c481e9048a13942b386150b4a169c315815d038e09a20ecc49d0079071e24b80730ade01fc04080f50332065c2818255068a008c05782c50572054409081a9030d05762b380d10b4e0574134419b861a0c2446884a1119d057630a856701a216943158497085e16240f4824500e615bc272807f032e0644281834503ea02bc0c9849d02ba0454075419388be04840e3418781d603a20adc103058d04761ad891881fb03f44c789a1087a26ca07ec349088210fc4c640ed83ca0b52075c3b905f103a60ae815b01bf03940fb87170dba002433340d183d2091c12284e50ace1854281850101a21494298859901360f0c15982690102037c31b849907d603f431586090815037e29880f50156327419e834d01be06640c9862b0c16181c3048423030e09640ab40df85d60b1a068c1d90ace07a412284e50a02140c30a80d101da149c1c08599078603a406f80e3085617ea074c1e9048a159c27285010c2a140c06880ed03b2159c27285010a4e140c30a819b023a03a407582bf8bf6175a076c5350c6e145424c83eb01fa18ac2eb840b0c82133c07641878092061c1ab41d981a203ec15f82c48337159c30a8381070605540a88c9503ca09a432081970c55034608180d081cb237c188893c81a307a40398245048e159c27285030a020fc42c780d101ca185428a80810a4e0fd401781878572092a0adc9ad094226ca068c24500e6159c30a82690566025404b80d103b2061c0cd40e58ace139428081e900e60914123850307e2149c2c7854b046e15bc30a807f010203d41a282c50baa0adc07286410c56124c24c8191032e0d5c01180af02b612740ae803d05f30c34486415d807a266a0adc1c70242056c186815c82b706a44cd805d07aa0c8c18888e481cb125c0f2862b033a056c07284c90386054402b80ae81cb07941eb82d5085e114c22680e505f20f1c1dcc1f7061a1c5c18486dd1196002446742f9861a0c2446683b9119d03964cd81f70e2e1adc072861b05f200f44a084a5127d03961f1831101c90fd6000820d06121e021f8c5990a6a029c26840e591c20ee447140e381c603942eb41d98c56068c0ec864087c725041dc893e837f06fc0ce43dd8406066a1ebc49301b90f56191894283d313942b385010ace098c2d3826704c601fc14182b2807b00f40f443d38c76125c0f284da87a300043af400586ee00121e7c573077a07da1b4c45906d10f366348bf304ba311a126c10304990ee62f484a507c60ee431943c9813612e21e3c9eb090a278a0c7c5d9031d017e276805e83af179426f855903ad0eee21c843f11650eb621381f68647128419143a78432144a1d2c12b02620672139c02d07dd09c6138827287470a2427f43a182060b1218ac57306290e4608682c48637052c18d436d8ad20db2112c225051205921c7c56904790e2e48483798ab621f2126c19d049a06821b9c01b005a0d5a1b2c9e90ab6229a1b0c9ed0ab622a21aec3d103f101f603e85570ab622e21adc931087a23ea1acc12708490d264cf844313110776488844111ed06a61ac81a903ba0d221acc35d06b60d621aec9fd141610ec4e2435b886a11044e6435993ae10cc50c4349940610dc4e442cf80e20b3a0f0c1e10346031c0a84347815a026c1584343890624021a0c33b02c50c3e187855b0aae22ba19cc3391442156c46043398aae157c45f43338ab6155c43f43238946268a190c62506590c561de8d7a861f0c3c4fb4313891620c2187c55f115909d650485fe83e307c413a40258ad60092185c30b0906121c41d430b940a122c41c43078ab20f5427842d98ac205ea14dc48d05350b460b2852084db09b4699429b890a1224420420b8afa179c31941d78416285a0b4c2ad02d1072e6ce85b88373072c0dc85e907b6128c0eb42998bc207e213bc341068509c62ac827084db02b404d826c84eb13842be854484e727c42b088ac84e3156c455426d855a089a12ac5030a0214bc1ab425384a6209424589da84a71224246882a847f0a34131423d89c6148c2804227878216d2112c5f70a31087e21a883e842f00043d3421580ea322c204840b067603f40174213860e1312108c0010f5d08360008798831f178c0c741f38bee108a0acc2070a0103162f080c502b100f601e873283e3177c1ae870483bb10e422189c283af07cc1b8841c83a70cd40fe408b8116055a010c021014a05020e8c43d0862273a0e7c1bb015d00961538024836f)))) (q (q (ReplayFast.packedGroup 6 0x14040ac84e5005906362b4826700e609a427d85ad0036362c315417189d2006a07ec56904ce09a428182a109d213940a0402d84ce09a41508140802b0054217802d0ad203f408782d7081617340f48171042200043d384390f45057e0d68001087e1e9a07ec015085e08140af83d301fa0454186811c82bf005421783d3002a081407e83090321005e0328150802b057c2b480150c7608140f4861704da15a400b81e882bf00542b4861503d1005600a820502be05c62b4802d021e0b3c0ea816986a608520b3c34d07d2103a0afc20d00020c3408a8768825f156c4b140eb8b0e054a00ac205002a066a05ec18d0329006e2b4801a813f15a4281804902f1005600a8569017a140200ac09f0a4600541028569074217542e982b90a0604bc1a28192813f005410280bd0ad2057c1c6852302f20e442ea82b902d205c2015c075044d005627285690a0213942b4802d0c2a18ac2d28117040a07dc01580050ad2140c0bc804907220b1c0d081a30baa172400a814b0846027c0b386310799027e38f80eb013d05e62b481f104a9059e6228bf104ba319a074c30d061221da04fc8931122226444a81b91126122444c402b805a0814002856901d2026c0b380170c5616b411e8101013e0d9c00b809b032a00ac273820307ae127425b8179025d027e08181a08127024c04f82ac832b140428285d307220d5a0b3c56902ce058c0c6c4e70a01059e2b485ad0c56185c699409b815a026a074c02d011b139430a85690119034613f8136805b126424b802d040a0342016c02d040a066a016c6270ad203a40ee86270902124c24b802d01d215a408a81b681d3125c01680e9031a065410284930902189c2b48ca9039617640e482c702960732016c4990926189c102816709ca15a401682170a05077629185b8823304644cd40e9893208140028569047a07740748499092e034607e80d1061a045404440e981d2066e08a806e81d3045424b8493025e066c0748995062212844a141018152336200cc01902020f720b3c4e50ad2140c28085a7022e054c19d827f02ce026e04d82ac840b078c11741b7833207dc38e81a70b6a15bc02e82050bbe17642508365114e06dc17e88cf12f2215c4bd84e1074d07362d381cd040908be31e8d6c844f0cec017420586c208144ae42178676089c0b341cd83ee1c7c0e684c5094218c41b2895b183a0bc423d420b85ce056a0c8c19112aa11044b64191887e0642102c5d908f60bf4454415f82be139c0f8c33b0a050776249856909ca00b4281833b0c6e09540b3810d03b900b6016811683bb02ac1ee402d8ad213940c5801b803600b412a419992ce0c4448640b7854e09a2002c0050c7a06642b48499021e02dc3154199800a07740cc836a83bb15a431e862b0b96140c1cb801683ab103c2e88502811307742218088838f2ed46308233189d06fe04b83c883631394281417d885e10ac0d44179857213da0b8c12f093a0f5c1c6817d1af61c5c66881711102251c4a484e10ab615120b8cd7b0e2e3344188838b11d608ec43c4169861a0c241c588d703e2235208cc30912cd03a647184a111c9036606c8b7e800b001405ec5d3074100162b480050a05022647988f7087e23ea002c569047a0012037c2f901110016002825100de011c05e85690a02061c2728095014a029c2cd8168817b00141288047056a0014128856901d20e5c05e84970c7604642da40bd800a094405e80e9808e01bc0b840bd800a0e5c0748257017a06c44d989a1129a26e44de85dd09120bf42be8178836303f40d840bd81d202f408a82f8817b0e5c12b81b1085e06a40818115058a02f42ea85c9093a108a0d8c39704ae0d140818115058a04bc2ea8193893a0f5c06f40e9872e03a206fc3b901bd034607e830901a2071c4bf419188862542068c9a1061225ba002c047000a0ad40688569000a011c03783d1030d062e092858b026d061e28085d309ce13a4162817381f600ba068c005008e01bc068839702e30ff404a821481d70c2444140d181a20014023806f0ad20f4410a80ea82df0aec15e802e81d7011c1fe8097013614242da86270c7603ac1ab8637067a0f5c101824c81d7127425b8cb1022a05bc07e80bd01d505be09782f9113904be0df8186823f176423d41198b4a005c31540eb9142230c21e88ba81d30344002812f040a0e82068c4fb000a15a430a8117024a16942c58137005a011c08c4005808e01bc0688005072e0cec1a080a70415023614785008113253418888ee80ff31d46278c6f176a31ec60d827b0a1a06c40c5400581a2011c044807f00de15a400282630542023424c834d020a32c400b862b0b5a14042e884e9081607a4074849d078a0f5c07580010f4a128410b40eb805e02bc0ea816f033903a621780e9000208440df879881d300bc07484b102e6044a074c3c518fa02bc0b7831a811b15a4002826305420344023808901ea0d5c27385010b5a02340f4862b0322065c0cc8493008e0d5c011807f068a03d40378171093a0f14057819302a2048408f81a901d603a4191822e81d706a4075422f936215f44d7400581a2011c0378021000a02b40a0802d04160d5a002c0d10042011c0378005042b0d34105c105029106fe02e83091241052607f82c5057600ba002c14904c203440238089068a03d42b483570c6e) (q (ReplayFast.packedGroup 6 0x1ef40c882e7006603bc02a805702ae07241b3801f09020d843db809d01aa127426286f30e32180c0f3876c813b0b8c0e4805900ae31bc6278c0d04260b3420d876e8007015400180a4803f0dfc1b3801e8047043c18f85d50405007e0c882e7013a0d8401181e3003d000e02c805700aa02d41188c230176000a05acc1f098230e200fc0a70146016400f84b7058202d42ea812902f231441188c38813b027401183610f6e064405380a300aa12dc17380a596fe13045db409d80460d8404e81e3014e028c02a801f027e052c16180b50baa12dc0948179176d02761b08023000e01540c882e71769001e08c80068047015c01180d48123015c0b64023804600660c8805900ae0b94048801880470d8405380a3096a0fb40f1801f0162008c0528191013a0b9c14e8362814b0d843db819100b2015422782e7038e025421f878506221db204ac38b0ef9008e0c880a5012a1894078802305620b9c1954023814e008c2b3816287170c443cb41e383220b9c0f1436186c20dfe173819086c311641bf41e38322015c02a81e306c10e1622d837f8322015c02a81ef02ad0dee248838486cb17841bd419186ca0b840c8437b8aae15c417843758bca11b21b8ccaf0baa0c7a00cc057089e00621b3c455021600ca1b2c54703231e6c186819086c7015c02a844f02ad0d86081814e8327064c60641af830203bc000805700aa055c081842f089a06bc3d1848d02610476246811c846b08d45cd435d821612fa171c5e30bca1dba10dc2fd05fe0c443f741f18ba617242e785d50a3a0e8c10d403380aa00ca092c0d3024a0a1c0f84037806e0b8a1adc10b06d50d6643b830510010d5624c8410839f0eec45e8435116901c603881ce869f034c044434988be0d060d48c788143028424d433f904a20d4413806d06450cf621a843f10dd0cde1738328840b178410242959402288c50e843114210a462b384f3048e054a08dc39b023506f618288848237123c255811a833702a404b81bd052204020b0c29502c2066a193c56d0a5e141400784d085eb27d42b088b08443091c104407b8a4e01ea05cc0b904410b762c882f48447088c1848311100508861d5822085ab2574245880c82130fb41cc82dd084903f62e485cf0baa03f2018cbf100622f52030c06103420b52058c0b1022503e607c8109005d0b662f382d8852b0ecc14a403f8c7a00fa0fac56903e9073615381cc816f15ac05b41c183823332191c5dd094d062e2b1818a805b15ac016431b9396128c4e94249819208aa048c5c7012108ee124837504750926124837b06fe2eea15ac639056909b6085826c861711541a742cb8ad60b2a155c63d055615a429785b880f30724652807885f3177419342f1877a07e2177c57909ba081a175c30302ed0b7e2ab83ce85b3138425e42d7824a034c1438598859f0d6426a42b585d20b042e48610836315940d842b3887201e20e1c63d04fd04c61ed85e30261051e28b814681bb03743f982fb0fe1037618082fd101502c605a80b103860372150c52f018100fe2b5803e853f062413541498c52052414dc39505890a3e31d827e851314842b7805c850b0bfc20c427f8c2a0d5212dc58b04b509f60b782c484f70b8414b41ed83da0b6a13ac625065509b622482d682930d341a98407029103ee15e80fb058909ae2b6850284c30444162425d808e00aa12cc439087e26720c1c1830cbd09562b38268849b0ec413e8d1a8487015406780ae84770dc41bb8bbe84030804473831112890806186830911a503a6100830d047502ce074887906222202018c0b3006108fe61d8c5304622ee2001cc2318a2301c6268b93075e000a11ec9870612231c186893884770c2446a41e988e207a211bc48d13bd08b624b81e506d1089e1ed843503f5086e2e485d30a3102fe13a80be842f085c2438485101d085e408848d12d501ce039807504ad085613380cb81960212003c0070fb1083607a8150840f17b41d3420589c215c41ae4053846e08fa027c56d0a010136026804f00a62db201fc6170435006e01f801a81d713ac07542038932103a100c947062223a20ffc287028107c61fc813683d30efc28341dd8bfa14da0b2c1ff050a05920eac381048506562b28194839b15ac13141478512051a0ddc16f005e03dc16141b987b610d41d641238572048a0dbc2ff02f506d616f829680730a9c01c412385c2048a08ec435023a07da0d0c1bb01690536100814c83370ecc19b8228826b04d409b820701a50656272815280cf12440334193859a313a0c8c3090ec9063600087a282fb016402b81b482f31edc25184a10f950566244843f042504c621385fe8007106c001411d8e2e1b7429c41198826001c3e484310fc503f61fc814081d7158c07540f385360c2a05fc55909e1003e2b6818c800702fc1bb8ca1045a003c00182ee81bf176c16c40db8bb605ea063c2a5053e02ba05ec04906ad023606d82bd058501ae229806a811309a4133829f0281021e05480ab0b2d00860a980f30a41006e0638086803317e4214401581120472002c0050ad20054134826708f203f400c808d02b200840b440198932125c2b48015000a09a405e85a701fa13ec00d802d022e124c28383bf013e0b1c0bc8205015600641c882b9026205f408c834501bd0636274850082b315a413380fd031a) (ReplayFast.packedGroup 6 0x3c2fe811f03ee15542ab83790e2e242c47e86dd016a0b140b880090ba609f4016890104d6039c115400f81fe02fc08c85fd0382081c00a81e102c615b4063800f03020724029806283c306ec081829c838307dc08c81c10309072e46f83031011070638b86dd01fe02fc08c85fd037615b40e082fb1196002407388ce8383046446e40ff81fe02fc08c80a3037f0de40d940ff817e046407f81058146058a07fc119020a03fc0dd40bf823205440e381af1962041447f85e3037e0e4c1bd842f068a02fc48241bf8686240a0c6c8fd087e240a0b1c20502c5061613088dc82a3061408c81510365061608c88dd05f623220a8c559120903ee11b8489091a2112078c4410011026e21a8335013503b621a809a816b03bc08380f7016a07f2004c21d001203bc1a2829a803711340f2849702060bcc0ce801b02a2070422684a901d90246116800481031134081808101220e8414e853501e2175410f40e782060b142e7829d0ada124c31580050c8102a60f2810305e6067407381e10419028e08580fe80db186403640818016040c11680f080b7001407d82c50102016c04880a30b920aec1da85350152021c168409b813614e20b3c45306e10466186818c820311e429e82c106960d4403c409b844e0d14077846904d5024e2b4863b08b214bc06381850126072c15683f703da04640df40938ad218ec22c852f030a072c0808093013632a4121808a816b0d1405a40ff84ba11e407f82c502ce0d4c03c40c788f2031a02dc617092e00142b682c50c560204061809100b61754264833b07ad0786081849703ca068c22c8151053a006a00bc49703ca0414229830b033a0d54073835303c2005a14ec47901f60b142e982bb00ba09aa005c617091e002a007c527001d086610c82d885330d3403c427d8ad6026415480fd81fa098a029c05306c909ce07e82c4812311e42b685010ba60e44048416182c214420b9c173100d098618182fb1001081618183010fdd03fe07f80b504d6174c13040638aae0812011c0630045097623c80ae816b11e405a4133826610fc21c8836837b097417f81bc84bb203c17e87f684b3096418282fd102d096e17f87ee84b3223417f87fc82c7200c182887880c711dc03140ab861a232a033c0e102c602ac1af8066849b175c1258401017902ce1008561016505d62ec84df060e0fcc0ba4237940e122c41e41ad83120c340d64231862627b20b6c16d0fd60c1442442298452204c182888884530bf417f87f8844b089440c82fd0ffd089617f8305111d087e25481f2840f087c1038910843f10fc21c890e830324bc21f891680db01b40c0848713b1084e11b882e8303186c19f416f82de2782007c00f09c608940c0421182160b12103c4351239031e06381e7040703dc1624191832227720fdc5e1120d05e62f0817883cf174c15d82bd00ba0db20f1c1e30ff60bfc44541e3860a0bf440a41c9925610fc48941c79206122447e4007800e0b120ddc1bb06020bec43b41bb918a0bf443c41af900e122c48141ad9322123440d4191891a20b20c6c3111275062647e848d100d061e430848d0fd906062fb850e82fb23e42ad887a82f3178c2f2891e825312a40944173890e24020b7c48d106505b617f82fd0fd1015e31e832b065a076c02b4169827e0514196415f8ada09a20a4c33d029105664b4843912d9053e12c89a5086a267a099c21f1075037606e813305fe0c14440411383de0da2033c067077e03861f38491016302c407081128297185c1f385d6829321a421c886a82670c0c06e4119891e136a019c03302322082094c3e5092a11bc22282ce823300cc24589c4821f0c6c25084a5139900360b2800c8213123c2548108821b23c4188894e81f306dc38b40f58b1e164402a40f1892e0794179819d01ea07040a840718bc611b2000c00100e1035600080f8818f000419340c3800209f205ac001053d017e000805e815f00040a440a78002096a052c00104b9028e0008188813b00040634095800206ea048c001030d00ae000802a80f300040b74063800205a202ec00109a1016600082f680af00041514055800202ba017c001005d012e2b0889e806712342448822804313ac01040298e2e0a6200fc02904e5006617e846c802700040314007800204340b94001832200041748001070a004c3db84a30322000465587b2800715b425640018ea6000c1088001000e000c0c881ef035a0dfc0d74001800e000c0c8805700aa1edc00084130232117c15981ad0e2e12241ed86dd03f603bc17381548003000c0c680070006064400080190f6e057c0c882e70c061c740d387170dba17940d6848900021cf402b804b003e07ec1ec85bf07c20f7c019849d02b201741d880c3062e0c6412683a91a2a08a460540338002016402b842d0bee1eac10c82070c62314200fc1ad01de06040e48159093a0244161401982fa1da2003c35b0321000e0c8817d012a001c227842f03220b9c1b383610f6e000c3c287650f0e180c38b86dd026603bc25180188007028c003844f06c21edc05384b7003e128c001401f86221dba001c007003204fc0c882e706c2000c3db4019800e0254217819105ce007c24083610f6e015c02a8079029d001e0c882e706ce0d840198007003202541b0819105ce0d9c01987b7087e1ec2019c19102fa))) (q (q (ReplayFast.packedGroup 6 0x19e033827701c101de1238052801f003c4ad4063869a0352028c24b00a1012e031804a80eb0dd40fd846c8083056421a843f12e5006e2728209003500d61118041006a04740374029840202cc0d6802880e30d4c14c4065823201da031c2f50882016e4ee85611145012e02589be80af06b40378041047a01342ef81d280a70854131402980de03a406d8028809b01bc220804181ca0c24055403b836215940158124806f004c2c382be806b23fc1868992804f158c0c580d2803b00742af855d115500764f98561115d00461738041041611fc173808f003a048c008401d802232ac00e402380ae10b200ec053003a00dc29a82e700ea01c200ec36b05ce0b040f8805300220b9c01b835b0bee007416085d500b6041c06582bb09c6038c290806300fe02f427e802b004e020412882a5011203d40d28121085a0134214849d085e019406c8023006a2e2c5a38bb304f200ec05c408185060d1c068825e80ff0c8429d401d86b600dc29b810d003a020203ac2c1047e0aec0b5405385ce014c163406585122702029c03700ca014a038c07110bd014e29a82e7058217542e4814d02ba014c086406585ce0b042ea80110bee0ca4031c13f024e10a202bc12d084500de0da8057011a18f4173832d06b6004403184af006d018e03182c30baa17241764063824e04fc215405785ce119402b4037893611f4192810d003a16ac01b405b850213fa02ac82d10621fd441a81d7100d014e43183cb10cd0046105835b002100362c3800d01d500862c38020806717541f480d5058900c60b281470329008e0298b92803706c401582568023018c00d863d05ce008c008832c80470b9c011801b0c7a09fc2b181b51aee0dac2e982bd0576041c2328095006207ac0f781db014e034c1ce849a806318f42b1817f0662169c068803280370b9c00b8065002e0dac0838d7705760af401185370a6a01cc2b281b10056045c16e858f003607ac0ed80548037008c30a8d770b92175400b85370aca174c17382bb06d6041c15e81b1005604941288535022e163c03983370196027400d815708fe119c0e281a90162016c087803080b731bc1bb8bb4806b02ec02980930472060c01a405386ee3132019c15301ae01d4009402d805a15fc5c78233186900b662582351861008e17380410045004617382c100a61724008808a8047008c016803300a70b9c31e82c30b920044042403385ce00b402d81eb027e076c1698086805b0b9c02082e7004618f419582e7004606d423282c7020e0b0415d8095057a173c02982a70b56169c0b5832508ce00b40ab847f034200cc0d4823b067601fa016c2e7005a0b1a049c377186d023617384b2810b32dc23f832d08be076c0464033824e07bc09f81a9006609040c988fb10f6201447b88f502fa0c140c7405b845e008a029c2e7004618f41638169056900b6011863d02d1008e02d8085004611fc07d802d00b609641b580ef061e047c4238a1b141e0f6c029408d811a0552011c05b063a17f4011408585ce006c15a847f010a14dc1a440859aee0aec2e485cf05ce021429e401b802e006a040c2e7010102162b68084812306f40bb40858112011c11580cb0592026407e405b80b6018e173804080b7016c0318084811707bc09f8340810b0b9c2fe806588fe0d22031c05b0bfa01940f781a903ba0b9c16380ef04a6093c031827502be14ec18783450bbe10642ff820f0379018e032805b0bfa077429a82e7058e07ac08382c10576174c2e4829702d6018c145852080cb0b9c02d806505ce17f422f8329065a1894042408783de0d02032c63f065901061638041027601940678336810b0b1c08382c105760a5c0458087012e0214044408782ae066c045408197720df4636407197720ddc639405b88fe016a031c0cb05ce14f42b6806306e607fc133406385ce14f42b682a506ae0cec1158373069d016e17380170352117c4fd805b13a2275c2b984a318f631dc04383c3096d016e4f789fa80a70d6c507848d05f1008e0118998805b00b44e789c708622752016c02d03a210cc50a402d8356281a011c01713f1006e23f845e802f0ad431c82e702d20b1a00ac0c50ae20582007c959093e2572005c95b090e2032004c00902322422004c00b023200240118015001e17f400d8188801704640058017005a177c029402d8012008c00785fd0037020400d400b8012005400781190bfa02440c485fd0012003c04881190016058c0df400b823200240078569002a031c00585df03f21c5c36e88fd120203c447840238046005408c81890059008e0168481001e0024054842f03ca116408181a3033a17f40cf805b00c6046446e887d0046242a031c02d002a003c00481190bfa024c0028188805b04640078015005a018c0b1837911fa0c8c47f406380c6005c03888ff0bc6026a038c90f039601c2031c38f02f223f40fc87170dba03b447f4053830a11b2016c00f001204642fe81e5092e040c054819d0346067c2178459000a016c19981bb023d008e14982de802b003c0048119002a0414051835d06f205cc0d940178aae242a00accb1002d003e08c800902a2003c0c48119120a040c004811902a2003c46e85df03f21c5416282b702ea0c24465400f86ba059c0b94009823202fc00481c7004606ba004c11901fe063408c80bf01fe) (ReplayFast.packedGroup 6 0x3c008828d05e225940468311030100461b582e704aa093c1944005841617f4001800b0002005414881b502d60a442b3801106d635dc00280f7020e17242e9834f00561484299838702860e2200ac00b0522159c00081b5000617f412a826302ca001600880051aed004e41981b712c9003e020855d06222592002c0690b92174c15e80d3014a148429983888003002c0008025016e07341438039049e09ca000c00b04ca02dc0e682a70c7a15ac00881b50c2a0914123801300020b2c01f8033000a16d42b7803d0072093c2068447001e0c4448084a112050006153863d0ad616d405b81cd048a004c0e1856f0b12152c01e849d007203241278001058a17540cb80a0802700942c4803903be0162006c1b500060062005c1b508ca17f41b58103001500261188831036e258a003c0450025001631e82a7016e09241974003800a001c001811500c9000e00682b9000a11e42e9826b00e2000c0f38011068a002407785fd00ad0026002800d0b9e000c23c81e70ba6013c135807105720044004801b0aee17f41a285d50b920b1c00a849b003a007c2118034803f04e4021401d893a11c400e401b8ada16942d68117072e09a200ac0050006003415c847903ce174c1358011001201c42ea85c9051e005400d8423093a07a400ec03d0ade045a00dc3450bfa00d200ac3450bfa113401a400d800a000c162801b058200540028003058a0b0423c85fd0c2a13940d882a1001a093404f80490c6e171c08b827b025605142b7803703b210aa00dc011016e0aac137401585c20022009c05304de02640a0400d836201242b6847900ee018a001c00508f2000c13585d309ce13a401782c480070014001800780220b9c0804003800a09ec00480c109ca000c29380a30bfa00340038005009e000c05185fd068a002401880130baa1724144849d004600d2009c61501ee01240278479044200bc015824b0a2a045a003c005009e000c29380a30bfa1364003800d809a08f2003c4d9000a013c0048031058e0b142e485d50006028c1a285fd051200d424e80910845000e002804f0ada11e42fe853500060d441a582e10186014c0178247001100162fe800d022a040c0ad82e708ca0b14004808f000e17542e785c9057a06c4060856500ba001401d81250a6a011c0098493003e163c28340138c56068c0f28640800b07d400240078ba6139c2748006801b09ec23285fd001700340098065002a0044005821b11060c14406400b803235ec38b86f90bbe006c236800b062205cc0c481af0c7e04a2005c00b05aa220c1f684a90c7e112c09480cd03e6084a00dc561010100560b6801506b6061a00cc95f0622241200acd7b0e2e219406f884a8027003403280130032005410d81b30622062200ac0110036005418740198bbe07e438e81a70e2e00340328013004e00642ec801b003a00840bd807d04b208640f14027802201cc6bb40218022094c10b844b021100760978882803700440d8834b06a201e46bb4019830e05b400881b300fe00560f38d768027042c057826c801b066400c801d00520dac00680ef002a177c2e48013004e006c010402988fe094a010cd7b0e2e17640d981bd037225640db8826802700442ef8013004212041298191022600a2010cd7b0e2e1be40d981bd045205b40f181b9019a2292009c6190026016a00ec015003202cc06e81ad0365006600a800d0baa0d6c085806b0031006e2aa80210039006606e80b3003606ca00ac00d057a0aec2e98019005a0044173807300ba079c0d88503061e0054312839e805b003400c800903620d1401a401980320d6c004402983f21c740d3802908da084c0c3818905de05ba014c07d02da078c1778224803706bc18882d4801b080c006401383720212006c00d1aee01ba006c211058a004c6bb810700be06b46bb800901de041c00d802d005214ac00640298bbe00a402d804b011500b606e801d036500a606e81b2803718540d88565018201ec0188373049a006c015851505ba04d2013c27108da01540b6401f832a045c09b80ad0a0d004e6bb82c50bf6007c009802701ba00a2013cd77010e17ec00f82c50026185c27281b10bae093416082a1036203041c0856509ca04f4016806105b6046c01340138c2e04440a5801300cd009e23982d6803f35dc01382c50bf608440288107010e1854009801e80a3007406e806d00ea01ba013cd77058a17ec08580870c2a014200fc5d707de007c13b802680a315942728050812304e4216402f81ee041c017408f85760e82001c1010a6a000a046c96504a60a14419407d86b20bf412d40738a4e07c202ac055060a0bfc44140418aba242a00ac25300220dbc0bc836b01de0054230808c803301cc03881b0802b03cc0bc8015052a073c020855f003100562ec80f30bfe1c5c38e87190dba069c03e8419012208940f18259043a089c00a407d8672087403e408d8bb20234020813301f207e2046c5ff0e3a069c2368225037a078c12c8131002b138400a408b8bfe1c5c36e8227010b22942b089e4805b021c03780c10a6a00c4157817903f21c64045802d010a04ca045c25301ba022c20c807f80fe219a045c14910ea21c4218886c810f0024037402d836207541c1802c810b1764129814f052a0bac2af808190fa0c44441407f8abe212a028c0510a05)) (q (ReplayFast.packedGroup 2 0x9ec0324001800606d400380008007000c1848004800f0c44001400180022432002c0011335000e4b3800184f601941058005000600040418d7b0e2e002c2ec835b05ce0dac6bb82bb08fe001c13a828d001a0c54004400d84a617640094007800e0222002c00d041600142b7847f001600040da85df06b6) (ReplayFast.packedGroup 0 0x1002e))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok26525 : (runProg 6 (evenMask 217) (s26525,get4 s26525 0) p26525).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H4_R1_H1_R1_H2_R1_H1_R1_H2_R1.H1 := by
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
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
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
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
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
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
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
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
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
  have Z440 := (m.sepC 9 (by decide))
  have Z447 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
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
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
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
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z603 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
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
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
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
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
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
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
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
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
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
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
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
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1359 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1459 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1674 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1829 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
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
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2091 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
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
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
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
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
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
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2486 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2490 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2499 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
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
  have Z2560 := (m.sepC 49 (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2626 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2631 := (m.upC 50 0 [54, 58, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2633 := (m.upC 50 0 [58, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2698 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2704 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2722 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2723 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2729 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2731 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2738 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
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
  have Z2828 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2829 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2833 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2837 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2854 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2857 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2864 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2882 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2913 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2917 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2922 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2925 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2927 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2929 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2930 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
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
  have Z3032 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3034 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3047 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3102 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3155 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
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
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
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
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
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
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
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
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3899 := (m.poolC true [13] [2, 4] 1 0 (by decide))
  have Z3915 := (m.poolC true [26] [2, 4] 1 0 (by decide))
  have Z3918 := (m.poolC true [28] [2, 4] 0 1 (by decide))
  have Z3923 := (m.poolC true [31] [2, 4] 1 0 (by decide))
  have Z3927 := (m.poolC true [35] [2, 4] 1 0 (by decide))
  have Z3931 := (m.poolC true [37] [2, 4] 1 0 (by decide))
  have Z3939 := (m.poolC true [42] [2, 4] 1 0 (by decide))
  have Z3947 := (m.poolC true [47] [2, 4] 1 0 (by decide))
  have Z4074 := (m.poolC true [13, 35] [2] 1 0 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4086 := (m.poolC true [13, 42] [2] 1 0 (by decide))
  have Z4094 := (m.poolC true [13, 47] [2] 1 0 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4133 := (m.poolC true [19, 28] [2] 0 0 (by decide))
  have Z4142 := (m.poolC true [19, 35] [2] 1 0 (by decide))
  have Z4146 := (m.poolC true [19, 37] [2] 1 0 (by decide))
  have Z4150 := (m.poolC true [19, 41] [2] 1 0 (by decide))
  have Z4154 := (m.poolC true [19, 42] [2] 1 0 (by decide))
  have Z4162 := (m.poolC true [19, 47] [2] 1 0 (by decide))
  have Z4178 := (m.poolC true [19, 55] [2] 1 0 (by decide))
  have Z4197 := (m.poolC true [21, 28] [2] 0 0 (by decide))
  have Z4206 := (m.poolC true [21, 35] [2] 1 0 (by decide))
  have Z4214 := (m.poolC true [21, 41] [2] 1 0 (by decide))
  have Z4218 := (m.poolC true [21, 42] [2] 1 0 (by decide))
  have Z4314 := (m.poolC true [26, 28] [2] 1 0 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4328 := (m.poolC true [26, 37] [4] 0 1 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4353 := (m.poolC true [26, 52] [2] 0 0 (by decide))
  have Z4355 := (m.poolC true [26, 52] [4] 0 0 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4358 := (m.poolC true [26, 55] [2] 1 0 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4374 := (m.poolC true [28, 35] [2] 1 0 (by decide))
  have Z4380 := (m.poolC true [28, 37] [4] 0 1 (by decide))
  have Z4382 := (m.poolC true [28, 41] [2] 1 0 (by decide))
  have Z4386 := (m.poolC true [28, 42] [2] 1 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4393 := (m.poolC true [28, 47] [2] 0 0 (by decide))
  have Z4397 := (m.poolC true [28, 49] [2] 0 0 (by decide))
  have Z4402 := (m.poolC true [28, 50] [2] 1 0 (by decide))
  have Z4404 := (m.poolC true [28, 50] [4] 0 1 (by decide))
  have Z4405 := (m.poolC true [28, 52] [2] 0 0 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4414 := (m.poolC true [28, 59] [2] 1 0 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4426 := (m.poolC true [31, 37] [2] 1 0 (by decide))
  have Z4442 := (m.poolC true [31, 47] [2] 1 0 (by decide))
  have Z4458 := (m.poolC true [31, 55] [2] 1 0 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4482 := (m.poolC true [35, 44] [2] 1 0 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4502 := (m.poolC true [35, 55] [2] 1 0 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4514 := (m.poolC true [37, 41] [2] 1 0 (by decide))
  have Z4518 := (m.poolC true [37, 42] [2] 1 0 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4526 := (m.poolC true [37, 47] [2] 1 0 (by decide))
  have Z4534 := (m.poolC true [37, 50] [2] 1 0 (by decide))
  have Z4542 := (m.poolC true [37, 55] [2] 1 0 (by decide))
  have Z4546 := (m.poolC true [37, 59] [2] 1 0 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4566 := (m.poolC true [41, 49] [2] 1 0 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4578 := (m.poolC true [41, 55] [2] 1 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4595 := (m.poolC true [42, 47] [4] 0 0 (by decide))
  have Z4598 := (m.poolC true [42, 49] [2] 1 0 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4603 := (m.poolC true [42, 50] [4] 0 0 (by decide))
  have Z4610 := (m.poolC true [42, 55] [2] 1 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4662 := (m.poolC true [47, 55] [2] 1 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4674 := (m.poolC true [49, 50] [2] 1 0 (by decide))
  have Z4698 := (m.poolC true [50, 55] [2] 1 0 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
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
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [19, 26, 44] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [19, 28, 52] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [19, 31, 52] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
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
  have Z5428 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 52] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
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
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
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
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 52, 55] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 52, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [37, 52, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5874 := (m.poolC false [3] [57, 60] 0 1 (by decide))
  have Z5890 := (m.poolC false [12] [57, 60] 0 1 (by decide))
  have Z5894 := (m.poolC false [15] [57, 60] 0 1 (by decide))
  have Z5898 := (m.poolC false [17] [57, 60] 0 1 (by decide))
  have Z5906 := (m.poolC false [20] [57, 60] 0 1 (by decide))
  have Z5910 := (m.poolC false [23] [57, 60] 0 1 (by decide))
  have Z5914 := (m.poolC false [27] [57, 60] 0 1 (by decide))
  have Z5930 := (m.poolC false [36] [57, 60] 0 1 (by decide))
  have Z5942 := (m.poolC false [46] [57, 60] 0 1 (by decide))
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
  have Z6004 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6072 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6088 := (m.poolC false [5, 43] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6104 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6116 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6128 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6144 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 36] [60] 0 1 (by decide))
  have Z6156 := (m.poolC false [9, 43] [60] 0 1 (by decide))
  have Z6160 := (m.poolC false [9, 46] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6196 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6220 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6228 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6240 := (m.poolC false [12, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [12, 27] [60] 0 1 (by decide))
  have Z6264 := (m.poolC false [12, 33] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [12, 34] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6280 := (m.poolC false [12, 43] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [12, 51] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6308 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6312 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6320 := (m.poolC false [15, 33] [60] 0 1 (by decide))
  have Z6324 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6336 := (m.poolC false [15, 43] [60] 0 1 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6344 := (m.poolC false [15, 51] [60] 0 1 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6364 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6372 := (m.poolC false [17, 33] [60] 0 1 (by decide))
  have Z6376 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6396 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6420 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6436 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6456 := (m.poolC false [20, 27] [60] 0 1 (by decide))
  have Z6464 := (m.poolC false [20, 33] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6480 := (m.poolC false [20, 43] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6488 := (m.poolC false [20, 51] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6496 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6520 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6544 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6548 := (m.poolC false [27, 36] [60] 0 1 (by decide))
  have Z6556 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6568 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6616 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [33, 46] [60] 0 1 (by decide))
  have Z6628 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6640 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6648 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [36, 43] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [36, 51] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [43, 46] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [46, 51] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 23, 46] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 36, 46] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 46, 54] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 43, 54] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 43, 54] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 27, 46] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 34, 46] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [36, 43, 46] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [43, 46, 54] [] 0 0 (by decide))
  intro h28 h31 h38 h40 h52 h63 h64 h76 h82 h84 h90 h93 h94 h99 h102 h104 h127
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u31 := posOk (f:=f) (i:=31) ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mpr h31)
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u40 := posOk (f:=f) (i:=40) ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mpr h40)
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u99 := negOk (f:=f) (i:=99) (fun eq => h99 ((cell (p:=z) (x:=34) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u12 := (R u76 Z546 76)
  have u26 := (R u90 Z1288 90)
  have u95 := (R u31 Z1553 31)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u122 := (R u126 (R u121 (R u90 Z2998 90) 121) 126)
  have u61 := (R u63 (R u62 (R u57 Z3125 57) 62) 63)
  have good : Claims4 f s26525 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),(R Z4952 u93 93),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u65 Z851 65),Z5758,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z2171,(R Z7154 u99 99),Z2171,Z2171⟩,(R (R (R Z3093 u28 28) u52 52) u64 64)⟩,⟨⟨Z290,(R Z5222 u93 93),Z290,Z290⟩,⟨(R u71 Z1161 71),(R Z6144 u99 99),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨Z2348,(R (R Z7801 u52 52) u99 99),Z2348,Z2348⟩,Z3422⟩,⟨⟨(R u76 Z477 76),(R (R Z5456 u38 38) u102 102),(R u76 Z477 76),(R u76 Z477 76)⟩,⟨(R u62 Z1515 62),(R Z6456 u28 28),(R u62 Z1515 62),(R u62 Z1515 62)⟩,(R (R Z2608 u82 82) u122 122),Z3801⟩,⟨⟨Z653,(R Z5577 u93 93),Z653,Z653⟩,⟨Z1858,Z6785,Z1858,Z1858⟩,(R u63 Z2839 63),(R Z4374 u93 93)⟩⟩,⟨⟨⟨(R u65 Z26 65),Z4992,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z941,Z5832,Z941,Z941⟩,⟨Z2222,(R (R Z7404 u82 82) u99 99),Z2222,Z2222⟩,(R u126 Z3197 126)⟩,⟨⟨(R u71 Z326 71),Z5256,(R u71 Z326 71),(R u71 Z326 71)⟩,⟨Z1212,(R Z6228 u52 52),Z1212,Z1212⟩,(R u63 Z2404 63),Z3501⟩,⟨⟨(R u76 Z526 76),Z5477,(R u76 Z526 76),(R u76 Z526 76)⟩,⟨(R u31 Z1614 31),(R Z6548 u28 28),(R u31 Z1614 31),(R u31 Z1614 31)⟩,(R Z2665 u99 99),Z3866⟩,⟨⟨(R Z703 u94 94),Z5615,(R Z703 u94 94),(R Z703 u94 94)⟩,⟨(R Z1920 u102 102),Z6821,(R Z1920 u102 102),(R Z1920 u102 102)⟩,(R u40 Z2888 40),Z4474⟩⟩,⟨⟨⟨(R u65 Z63 65),Z5029,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1047,(R Z5976 u82 82),Z1047,Z1047⟩,⟨Z2256,(R (R Z7548 u82 82) u99 99),Z2256,Z2256⟩,(R Z3315 u127 127)⟩,⟨⟨(R u7 Z342 7),Z5289,(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R (R (R u90 (R Z1336 u82 82) 90) u94 94) u122 122),Z6300,(R (R (R u90 (R Z1336 u82 82) 90) u94 94) u122 122),(R (R (R u90 (R Z1336 u82 82) 90) u94 94) u122 122)⟩,(R u40 Z2463 40),Z3642⟩,⟨⟨(R u76 Z586 76),(R Z5513 u93 93),(R u76 Z586 76),(R u76 Z586 76)⟩,⟨(R u65 Z1703 65),Z6692,(R u65 Z1703 65),(R u65 Z1703 65)⟩,Z2735,Z3939⟩,⟨⟨(R u71 Z742 71),(R (R Z5661 u38 38) u102 102),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R u71 Z2019 71),Z6860,(R u71 Z2019 71),(R u71 Z2019 71)⟩,(R (R u57 Z2948 57) u61 61),Z4562⟩⟩,⟨⟨⟨Z164,(R (R (R Z5138 u38 38) u84 84) u102 102),Z164,Z164⟩,⟨Z1105,Z6052,Z1105,Z1105⟩,⟨Z2295,(R Z7693 u28 28),Z2295,Z2295⟩,Z3372⟩,⟨⟨(R u65 Z418 65),Z5434,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u90 (R u76 Z1423 76) 90),(R (R Z6376 u82 82) u99 99),(R u90 (R u76 Z1423 76) 90),(R u90 (R u76 Z1423 76) 90)⟩,(R u57 Z2518 57),Z3712⟩,⟨⟨Z609,(R (R (R Z5537 u38 38) u93 93) u102 102),Z609,Z609⟩,⟨Z1770,Z6749,Z1770,Z1770⟩,(R u62 Z2790 62),Z4214⟩,⟨⟨(R u76 Z795 76),(R (R Z5714 u38 38) u102 102),(R u76 Z795 76),(R u76 Z795 76)⟩,⟨(R u57 Z2093 57),(R (R Z6952 u82 82) u99 99),(R u57 Z2093 57),(R u57 Z2093 57)⟩,(R u57 Z3020 57),Z4662⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z4956,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R Z859 u82 82),Z5771,(R Z859 u82 82),(R Z859 u82 82)⟩,⟨(R Z2183 u122 122),(R Z7220 u99 99),(R Z2183 u122 122),(R Z2183 u122 122)⟩,Z3114⟩,⟨⟨(R Z297 u102 102),(R Z5229 u93 93),(R Z297 u102 102),(R Z297 u102 102)⟩,⟨(R u71 Z1174 71),Z6168,(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R u62 Z2360 62),Z7850,(R u62 Z2360 62),(R u62 Z2360 62)⟩,Z3428⟩,⟨⟨(R u76 Z481 76),(R (R Z5460 u38 38) u102 102),(R u76 Z481 76),(R u76 Z481 76)⟩,⟨(R u63 (R u31 Z1557 31) 63),Z6480,(R u63 (R u31 Z1557 31) 63),(R u63 (R u31 Z1557 31) 63)⟩,Z2626,Z3823⟩,⟨⟨Z679,Z5588,Z679,Z679⟩,⟨(R (R Z1867 u99 99) u104 104),(R Z6791 u52 52),(R (R Z1867 u99 99) u104 104),(R (R Z1867 u99 99) u104 104)⟩,Z2854,(R Z4392 u93 93)⟩⟩,⟨⟨⟨(R u65 Z31 65),(R (R Z5004 u38 38) u102 102),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R Z966 u84 84),Z5894,(R Z966 u84 84),(R Z966 u84 84)⟩,⟨(R Z2239 u99 99),(R Z7461 u99 99),(R Z2239 u99 99),(R Z2239 u99 99)⟩,(R u126 Z3207 126)⟩,⟨⟨(R u71 Z330 71),(R (R Z5261 u38 38) u102 102),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨Z1224,Z6244,Z1224,Z1224⟩,Z2428,Z3521⟩,⟨⟨(R u76 Z574 76),Z5485,(R u76 Z574 76),(R u76 Z574 76)⟩,⟨(R (R Z1653 u94 94) u95 95),Z6616,(R (R Z1653 u94 94) u95 95),(R (R Z1653 u94 94) u95 95)⟩,Z2697,Z3875⟩,⟨⟨(R u7 Z710 7),Z5628,(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1977,(R Z6832 u99 99),Z1977,Z1977⟩,Z2913,Z4490⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R Z5059 u84 84) u93 93),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R Z1070 u93 93),(R Z5992 u28 28),(R Z1070 u93 93),(R Z1070 u93 93)⟩,⟨(R u76 Z2272 76),(R Z7581 u99 99),(R u76 Z2272 76),(R u76 Z2272 76)⟩,Z3321⟩,⟨⟨(R u71 Z362 71),(R (R (R Z5420 u38 38) u93 93) u102 102),(R u71 Z362 71),(R u71 Z362 71)⟩,⟨Z1341,Z6320,Z1341,Z1341⟩,Z2486,Z3649⟩,⟨⟨(R u76 Z590 76),(R Z5517 u93 93),(R u76 Z590 76),(R u76 Z590 76)⟩,⟨Z1726,Z6723,Z1726,Z1726⟩,(R Z2743 u61 61),Z4086⟩,⟨⟨Z758,Z5670,Z758,Z758⟩,⟨(R u40 Z2036 40),(R Z6865 u99 99),(R u40 Z2036 40),(R u40 Z2036 40)⟩,(R u121 Z2957 121),Z4582⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R Z5148 u84 84),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R (R Z1128 u82 82) u94 94),(R Z6076 u99 99),(R (R Z1128 u82 82) u94 94),(R (R Z1128 u82 82) u94 94)⟩,⟨Z2310,Z7729,Z2310,Z2310⟩,Z3378⟩,⟨⟨(R u65 Z427 65),Z5438,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u90 Z1433 90),(R Z6400 u82 82),(R u90 Z1433 90),(R u90 Z1433 90)⟩,(R u121 Z2542 121),Z3733⟩,⟨⟨Z621,(R Z5542 u93 93),Z621,Z621⟩,⟨Z1788,(R Z6754 u28 28),Z1788,Z1788⟩,(R u126 Z2809 126),Z4322⟩,⟨⟨Z800,(R (R Z5728 u38 38) u102 102),Z800,Z800⟩,⟨(R u121 Z2117 121),(R Z7009 u99 99),(R u121 Z2117 121),(R u121 Z2117 121)⟩,(R u63 (R u57 Z3030 57) 63),(R Z4904 u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R Z4971 u93 93),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R Z888 u26 26),Z5786,(R Z888 u26 26),(R Z888 u26 26)⟩,⟨(R Z2188 u122 122),(R Z7265 u99 99),(R Z2188 u122 122),(R Z2188 u122 122)⟩,(R Z3120 u122 122)⟩,⟨⟨(R u7 Z317 7),Z5235,(R u7 Z317 7),(R u7 Z317 7)⟩,⟨Z1195,Z6184,Z1195,Z1195⟩,(R u126 Z2380 126),Z3470⟩,⟨⟨(R u90 Z486 90),Z5466,(R u90 Z486 90),(R u90 Z486 90)⟩,⟨(R u63 (R u31 Z1566 31) 63),(R Z6496 u28 28),(R u63 (R u31 Z1566 31) 63),(R u63 (R u31 Z1566 31) 63)⟩,(R Z2634 u52 52),Z3835⟩,⟨⟨Z687,(R (R Z5598 u38 38) u102 102),Z687,Z687⟩,⟨Z1888,Z6807,Z1888,Z1888⟩,Z2864,(R Z4404 u93 93)⟩⟩,⟨⟨⟨(R u1 Z36 1),(R (R Z5008 u38 38) u102 102),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z973,(R Z5914 u28 28),Z973,Z973⟩,⟨Z2243,(R Z7497 u82 82),Z2243,Z2243⟩,(R u63 (R u31 Z3231 31) 63)⟩,⟨⟨Z334,(R (R Z5266 u38 38) u102 102),Z334,Z334⟩,⟨(R Z1231 u84 84),Z6264,(R Z1231 u84 84),(R Z1231 u84 84)⟩,(R Z2448 u127 127),Z3547⟩,⟨⟨(R u76 Z578 76),Z5492,(R u76 Z578 76),(R u76 Z578 76)⟩,⟨(R Z1658 u94 94),(R Z6640 u99 99),(R Z1658 u94 94),(R Z1658 u94 94)⟩,Z2706,Z3882⟩,⟨⟨(R u31 (R u7 Z719 7) 31),Z5634,(R u31 (R u7 Z719 7) 31),(R u31 (R u7 Z719 7) 31)⟩,⟨(R u40 (R u7 Z1987 7) 40),(R (R Z6841 u28 28) u99 99),(R u40 (R u7 Z1987 7) 40),(R u40 (R u7 Z1987 7) 40)⟩,Z2926,(R (R Z4514 u38 38) u102 102)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z5093 u84 84),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z1076,Z6020,Z1076,Z1076⟩,⟨(R u76 Z2278 76),(R Z7594 u28 28),(R u76 Z2278 76),(R u76 Z2278 76)⟩,Z3328⟩,⟨⟨(R u71 Z368 71),(R Z5424 u93 93),(R u71 Z368 71),(R u71 Z368 71)⟩,⟨Z1375,Z6340,Z1375,Z1375⟩,(R Z2501 u104 104),Z3670⟩,⟨⟨(R u76 Z594 76),(R Z5522 u93 93),(R u76 Z594 76),(R u76 Z594 76)⟩,⟨Z1754,Z6733,Z1754,Z1754⟩,Z2769,(R Z4142 u84 84)⟩,⟨⟨Z782,Z5678,Z782,Z782⟩,⟨(R u40 (R Z2052 u38 38) 40),Z6871,(R u40 (R Z2052 u38 38) 40),(R u40 (R Z2052 u38 38) 40)⟩,(R u121 Z2961 121),Z4598⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),(R Z5163 u84 84),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R u7 Z1139 7),Z6100,(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨Z2323,(R (R Z7751 u28 28) u99 99),Z2323,Z2323⟩,Z3385⟩,⟨⟨Z447,(R (R Z5443 u38 38) u102 102),Z447,Z447⟩,⟨(R u31 Z1450 31),Z6420,(R u31 Z1450 31),(R u31 Z1450 31)⟩,(R u121 Z2550 121),Z3759⟩,⟨⟨Z629,(R Z5551 u93 93),Z629,Z629⟩,⟨(R u40 Z1819 40),Z6761,(R u40 Z1819 40),(R u40 Z1819 40)⟩,Z2826,Z4342⟩,⟨⟨Z808,(R (R Z5739 u38 38) u102 102),Z808,Z808⟩,⟨Z2136,Z7031,Z2136,Z2136⟩,(R u121 Z3046 121),(R Z4923 u93 93)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z4976 u93 93),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z926,Z5800,Z926,Z926⟩,⟨Z2198,(R Z7325 u99 99),Z2198,Z2198⟩,(R u62 Z3191 62)⟩,⟨⟨(R u71 Z321 71),Z5240,(R u71 Z321 71),(R u71 Z321 71)⟩,⟨Z1205,(R Z6208 u99 99),Z1205,Z1205⟩,(R u126 Z2393 126),Z3489⟩,⟨⟨(R Z518 u12 12),Z5471,(R Z518 u12 12),(R Z518 u12 12)⟩,⟨(R u63 (R u31 Z1572 31) 63),Z6524,(R u63 (R u31 Z1572 31) 63),(R u63 (R u31 Z1572 31) 63)⟩,(R Z2660 u99 99),Z3860⟩,⟨⟨Z696,(R (R Z5604 u38 38) u102 102),Z696,Z696⟩,⟨Z1897,Z6812,Z1897,Z1897⟩,(R Z2876 u127 127),Z4422⟩⟩,⟨⟨⟨(R u1 Z40 1),Z5013,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1027,Z5960,Z1027,Z1027⟩,⟨Z2248,(R (R Z7528 u28 28) u82 82),Z2248,Z2248⟩,(R u126 Z3303 126)⟩,⟨⟨(R u40 (R u7 Z338 7) 40),Z5274,(R u40 (R u7 Z338 7) 40),(R u40 (R u7 Z338 7) 40)⟩,⟨(R u121 (R u90 Z1265 90) 121),Z6284,(R u121 (R u90 Z1265 90) 121),(R u121 (R u90 Z1265 90) 121)⟩,(R Z2453 u127 127),Z3608⟩,⟨⟨(R u76 Z582 76),(R Z5509 u93 93),(R u76 Z582 76),(R u76 Z582 76)⟩,⟨(R u1 Z1674 1),Z6660,(R u1 Z1674 1),(R u1 Z1674 1)⟩,Z2722,(R Z3918 u93 93)⟩,⟨⟨(R u31 (R u7 Z725 7) 31),Z5645,(R u31 (R u7 Z725 7) 31),(R u31 (R u7 Z725 7) 31)⟩,⟨(R u7 Z1995 7),(R (R Z6846 u28 28) u52 52),(R u7 Z1995 7),(R u7 Z1995 7)⟩,(R Z2930 u104 104),(R (R Z4534 u38 38) u102 102)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R (R Z5111 u84 84) u93 93),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z1080,Z6036,Z1080,Z1080⟩,⟨(R u76 Z2286 76),(R Z7615 u99 99),(R u76 Z2286 76),(R u76 Z2286 76)⟩,Z3352⟩,⟨⟨(R u1 Z398 1),(R Z5428 u93 93),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1391,(R Z6356 u82 82),Z1391,Z1391⟩,(R Z2505 u104 104),Z3696⟩,⟨⟨(R u76 Z598 76),(R (R (R Z5533 u38 38) u93 93) u102 102),(R u76 Z598 76),(R u76 Z598 76)⟩,⟨(R Z1761 u102 102),(R Z6741 u99 99),(R Z1761 u102 102),(R Z1761 u102 102)⟩,(R u62 Z2777 62),(R Z4162 u84 84)⟩,⟨⟨Z788,(R (R Z5709 u38 38) u102 102),Z788,Z788⟩,⟨Z2083,Z6880,Z2083,Z2083⟩,(R u62 (R u57 Z2966 57) 62),Z4614⟩⟩,⟨⟨⟨Z268,Z5209,Z268,Z268⟩,⟨(R u31 (R u7 Z1146 7) 31),(R Z6116 u82 82),(R u31 (R u7 Z1146 7) 31),(R u31 (R u7 Z1146 7) 31)⟩,⟨Z2344,(R (R Z7764 u28 28) u52 52),Z2344,Z2344⟩,Z3412⟩,⟨⟨(R u76 Z470 76),Z5450,(R u76 Z470 76),(R u76 Z470 76)⟩,⟨(R Z1472 u61 61),Z6440,(R Z1472 u61 61),(R Z1472 u61 61)⟩,(R Z2582 u52 52),Z3776⟩,⟨⟨(R Z649 u93 93),(R Z5561 u93 93),(R Z649 u93 93),(R Z649 u93 93)⟩,⟨Z1827,Z6775,Z1827,Z1827⟩,(R u63 Z2830 63),Z4356⟩,⟨⟨(R u1 Z823 1),(R (R Z5748 u38 38) u102 102),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z2159,(R (R Z7088 u82 82) u99 99),Z2159,Z2159⟩,(R u121 Z3060 121),Z4931⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z4953,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u65 Z853 65),Z5759,(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z2173,(R Z7155 u99 99),Z2173,Z2173⟩,(R (R Z3094 u28 28) u64 64)⟩,⟨⟨Z294,(R (R (R Z5224 u38 38) u93 93) u102 102),Z294,Z294⟩,⟨(R u71 Z1165 71),Z6148,(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R u62 Z2351 62),(R Z7827 u99 99),(R u62 Z2351 62),(R u62 Z2351 62)⟩,Z3424⟩,⟨⟨(R u90 (R u76 Z478 76) 90),(R (R Z5457 u38 38) u102 102),(R u90 (R u76 Z478 76) 90),(R u90 (R u76 Z478 76) 90)⟩,⟨(R u62 Z1516 62),Z6464,(R u62 Z1516 62),(R u62 Z1516 62)⟩,(R (R Z2611 u82 82) u122 122),Z3803⟩,⟨⟨Z654,(R Z5578 u93 93),Z654,Z654⟩,⟨Z1860,(R Z6786 u99 99),Z1860,Z1860⟩,(R u63 Z2842 63),(R (R (R Z4380 u38 38) u93 93) u102 102)⟩⟩,⟨⟨⟨(R u65 Z27 65),Z4995,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z942,Z5850,Z942,Z942⟩,⟨(R Z2236 u99 99),(R Z7413 u28 28),(R Z2236 u99 99),(R Z2236 u99 99)⟩,(R u126 Z3198 126)⟩,⟨⟨(R u71 Z327 71),(R (R Z5258 u38 38) u102 102),(R u71 Z327 71),(R u71 Z327 71)⟩,⟨Z1217,Z6232,Z1217,Z1217⟩,(R u63 Z2407 63),Z3503⟩,⟨⟨(R u76 Z529 76),Z5481,(R u76 Z529 76),(R u76 Z529 76)⟩,⟨Z1649,(R Z6556 u28 28),Z1649,Z1649⟩,Z2693,Z3868⟩,⟨⟨(R Z704 u94 94),Z5617,(R Z704 u94 94),(R Z704 u94 94)⟩,⟨(R Z1921 u102 102),(R Z6822 u99 99),(R Z1921 u102 102),(R Z1921 u102 102)⟩,(R (R Z2900 u52 52) u64 64),Z4478⟩⟩,⟨⟨⟨(R u65 Z65 65),Z5037,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1049,Z5980,Z1049,Z1049⟩,⟨Z2259,(R (R Z7549 u82 82) u99 99),Z2259,Z2259⟩,Z3317⟩,⟨⟨(R u40 (R u7 Z343 7) 40),Z5296,(R u40 (R u7 Z343 7) 40),(R u40 (R u7 Z343 7) 40)⟩,⟨(R (R (R u90 Z1337 90) u94 94) u122 122),Z6304,(R (R (R u90 Z1337 90) u94 94) u122 122),(R (R (R u90 Z1337 90) u94 94) u122 122)⟩,(R u40 Z2472 40),Z3644⟩,⟨⟨(R u76 Z587 76),(R Z5514 u93 93),(R u76 Z587 76),(R u76 Z587 76)⟩,⟨(R u65 Z1704 65),(R Z6704 u52 52),(R u65 Z1704 65),(R u65 Z1704 65)⟩,Z2738,Z3947⟩,⟨⟨(R u71 Z746 71),Z5663,(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R u71 Z2023 71),(R Z6861 u52 52),(R u71 Z2023 71),(R u71 Z2023 71)⟩,(R u121 Z2954 121),Z4566⟩⟩,⟨⟨⟨(R Z166 u12 12),(R (R (R Z5141 u38 38) u84 84) u102 102),(R Z166 u12 12),(R Z166 u12 12)⟩,⟨(R (R Z1124 u82 82) u94 94),Z6056,(R (R Z1124 u82 82) u94 94),(R (R Z1124 u82 82) u94 94)⟩,⟨Z2297,(R (R Z7695 u28 28) u52 52),Z2297,Z2297⟩,Z3373⟩,⟨⟨(R u65 Z421 65),Z5435,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R u90 Z1424 90),(R Z6380 u82 82),(R u90 Z1424 90),(R u90 Z1424 90)⟩,(R u121 Z2535 121),Z3713⟩,⟨⟨Z615,(R (R (R Z5538 u38 38) u93 93) u102 102),Z615,Z615⟩,⟨Z1773,(R Z6750 u82 82),Z1773,Z1773⟩,(R u126 Z2800 126),Z4218⟩,⟨⟨(R u76 Z796 76),(R (R Z5715 u38 38) u102 102),(R u76 Z796 76),(R u76 Z796 76)⟩,⟨(R u57 Z2095 57),(R Z6964 u99 99),(R u57 Z2095 57),(R u57 Z2095 57)⟩,(R u57 Z3021 57),Z4666⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),(R Z4966 u93 93),(R u1 Z13 1),(R u1 Z13 1)⟩,⟨Z877,Z5772,Z877,Z877⟩,⟨(R Z2185 u122 122),(R (R Z7250 u28 28) u99 99),(R Z2185 u122 122),(R Z2185 u122 122)⟩,Z3115⟩,⟨⟨(R u7 Z304 7),(R Z5230 u93 93),(R u7 Z304 7),(R u7 Z304 7)⟩,⟨(R Z1177 u95 95),Z6172,(R Z1177 u95 95),(R Z1177 u95 95)⟩,(R u62 Z2364 62),Z3443⟩,⟨⟨(R u90 (R u76 Z482 76) 90),(R (R Z5461 u38 38) u102 102),(R u90 (R u76 Z482 76) 90),(R u90 (R u76 Z482 76) 90)⟩,⟨(R u31 Z1558 31),Z6484,(R u31 Z1558 31),(R u31 Z1558 31)⟩,Z2631,Z3829⟩,⟨⟨Z680,Z5590,Z680,Z680⟩,⟨(R (R Z1869 u99 99) u104 104),(R (R Z6796 u28 28) u82 82),(R (R Z1869 u99 99) u104 104),(R (R Z1869 u99 99) u104 104)⟩,Z2855,(R Z4393 u93 93)⟩⟩,⟨⟨⟨(R u65 Z32 65),(R (R Z5005 u38 38) u102 102),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R Z967 u84 84),(R Z5898 u82 82),(R Z967 u84 84),(R Z967 u84 84)⟩,⟨(R Z2240 u99 99),(R Z7470 u99 99),(R Z2240 u99 99),(R Z2240 u99 99)⟩,(R u126 (R (R Z3210 u94 94) u122 122) 126)⟩,⟨⟨(R u71 Z331 71),(R (R Z5262 u38 38) u102 102),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨Z1228,Z6248,Z1228,Z1228⟩,Z2429,Z3522⟩,⟨⟨(R u76 Z575 76),Z5489,(R u76 Z575 76),(R u76 Z575 76)⟩,⟨(R (R Z1654 u94 94) u95 95),Z6620,(R (R Z1654 u94 94) u95 95),(R (R Z1654 u94 94) u95 95)⟩,Z2698,Z3876⟩,⟨⟨(R u31 (R u7 Z713 7) 31),Z5629,(R u31 (R u7 Z713 7) 31),(R u31 (R u7 Z713 7) 31)⟩,⟨(R u40 (R u7 Z1981 7) 40),Z6835,(R u40 (R u7 Z1981 7) 40),(R u40 (R u7 Z1981 7) 40)⟩,Z2917,Z4494⟩⟩,⟨⟨⟨Z88,(R (R (R Z5062 u38 38) u84 84) u102 102),Z88,Z88⟩,⟨(R Z1073 u93 93),(R Z6004 u99 99),(R Z1073 u93 93),(R Z1073 u93 93)⟩,⟨Z2273,Z7584,Z2273,Z2273⟩,Z3322⟩,⟨⟨(R u71 Z363 71),(R Z5421 u93 93),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R u31 Z1352 31),(R Z6324 u99 99),(R u31 Z1352 31),(R u31 Z1352 31)⟩,Z2487,Z3651⟩,⟨⟨(R u76 Z591 76),(R Z5518 u93 93),(R u76 Z591 76),(R u76 Z591 76)⟩,⟨Z1741,(R Z6724 u99 99),Z1741,Z1741⟩,Z2761,Z4094⟩,⟨⟨Z774,Z5672,Z774,Z774⟩,⟨(R u40 Z2047 40),(R Z6866 u99 99),(R u40 Z2047 40),(R u40 Z2047 40)⟩,(R u121 Z2958 121),Z4590⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),(R Z5150 u84 84),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨Z1129,Z6080,Z1129,Z1129⟩,⟨Z2313,(R (R Z7741 u28 28) u99 99),Z2313,Z2313⟩,Z3380⟩,⟨⟨(R u65 Z428 65),Z5439,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u90 (R u76 Z1436 76) 90),Z6404,(R u90 (R u76 Z1436 76) 90),(R u90 (R u76 Z1436 76) 90)⟩,(R u121 Z2544 121),Z3735⟩,⟨⟨Z623,(R Z5543 u93 93),Z623,Z623⟩,⟨Z1790,Z6756,Z1790,Z1790⟩,(R u126 Z2813 126),(R (R Z4328 u38 38) u102 102)⟩,⟨⟨(R u76 Z801 76),(R (R Z5730 u38 38) u102 102),(R u76 Z801 76),(R u76 Z801 76)⟩,⟨(R u121 Z2119 121),(R Z7018 u99 99),(R u121 Z2119 121),(R u121 Z2119 121)⟩,(R u57 Z3032 57),(R (R Z4907 u84 84) u93 93)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z4973 u93 93),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z917,Z5789,Z917,Z917⟩,⟨Z2189,(R Z7274 u99 99),Z2189,Z2189⟩,(R Z3123 u122 122)⟩,⟨⟨(R u71 Z318 71),Z5237,(R u71 Z318 71),(R u71 Z318 71)⟩,⟨Z1197,Z6188,Z1197,Z1197⟩,(R u126 Z2384 126),Z3471⟩,⟨⟨Z493,Z5468,Z493,Z493⟩,⟨(R u63 (R u31 Z1568 31) 63),(R Z6508 u99 99),(R u63 (R u31 Z1568 31) 63),(R u63 (R u31 Z1568 31) 63)⟩,(R Z2635 u52 52),Z3854⟩,⟨⟨Z689,(R (R Z5599 u38 38) u102 102),Z689,Z689⟩,⟨(R Z1893 u38 38),(R Z6808 u28 28),(R Z1893 u38 38),(R Z1893 u38 38)⟩,(R Z2872 u127 127),(R Z4405 u93 93)⟩⟩,⟨⟨⟨(R u1 Z37 1),(R (R Z5009 u38 38) u102 102),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z976,Z5930,Z976,Z976⟩,⟨Z2244,(R (R Z7515 u82 82) u99 99),Z2244,Z2244⟩,(R (R u63 (R Z3232 u61 61) 63) u64 64)⟩,⟨⟨(R u7 Z335 7),Z5268,(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R Z1233 u84 84),(R Z6268 u99 99),(R Z1233 u84 84),(R Z1233 u84 84)⟩,(R Z2450 u127 127),Z3548⟩,⟨⟨(R u76 Z579 76),Z5499,(R u76 Z579 76),(R u76 Z579 76)⟩,⟨Z1659,(R Z6644 u99 99),Z1659,Z1659⟩,(R Z2714 u84 84),Z3883⟩,⟨⟨(R u7 Z720 7),Z5636,(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R u7 Z1990 7),(R Z6842 u28 28),(R u7 Z1990 7),(R u7 Z1990 7)⟩,(R Z2927 u104 104),(R (R Z4518 u38 38) u102 102)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R Z5094 u84 84),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z1077,(R Z6024 u52 52),Z1077,Z1077⟩,⟨(R u76 Z2281 76),(R (R Z7595 u28 28) u52 52),(R u76 Z2281 76),(R u76 Z2281 76)⟩,Z3335⟩,⟨⟨Z387,(R Z5425 u93 93),Z387,Z387⟩,⟨(R Z1388 u95 95),(R Z6344 u52 52),(R Z1388 u95 95),(R Z1388 u95 95)⟩,(R Z2502 u104 104),Z3689⟩,⟨⟨(R u76 Z595 76),(R Z5524 u93 93),(R u76 Z595 76),(R u76 Z595 76)⟩,⟨Z1758,Z6735,Z1758,Z1758⟩,Z2770,(R (R (R Z4146 u38 38) u84 84) u102 102)⟩,⟨⟨(R Z783 u12 12),Z5680,(R Z783 u12 12),(R Z783 u12 12)⟩,⟨(R u40 (R Z2053 u38 38) 40),(R Z6872 u52 52),(R u40 (R Z2053 u38 38) 40),(R u40 (R Z2053 u38 38) 40)⟩,(R u121 Z2962 121),Z4602⟩⟩,⟨⟨⟨(R u71 (R u65 Z232 65) 71),(R Z5165 u84 84),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R u7 Z1141 7),Z6104,(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z2332,(R (R (R Z7752 u28 28) u52 52) u99 99),Z2332,Z2332⟩,Z3386⟩,⟨⟨(R (R Z461 u12 12) u26 26),Z5444,(R (R Z461 u12 12) u26 26),(R (R Z461 u12 12) u26 26)⟩,⟨(R u31 Z1458 31),(R Z6424 u99 99),(R u31 Z1458 31),(R u31 Z1458 31)⟩,(R u121 Z2551 121),Z3760⟩,⟨⟨Z632,(R Z5552 u93 93),Z632,Z632⟩,⟨Z1822,(R Z6762 u52 52),Z1822,Z1822⟩,(R u63 Z2827 63),Z4350⟩,⟨⟨Z811,(R (R Z5740 u38 38) u102 102),Z811,Z811⟩,⟨Z2141,Z7033,Z2141,Z2141⟩,(R u121 Z3047 121),Z4924⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R Z4980 u38 38) u102 102),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z932,Z5812,Z932,Z932⟩,⟨Z2207,(R Z7358 u28 28),Z2207,Z2207⟩,(R u62 Z3193 62)⟩,⟨⟨(R u71 Z322 71),Z5243,(R u71 Z322 71),(R u71 Z322 71)⟩,⟨Z1206,Z6212,Z1206,Z1206⟩,(R Z2396 u102 102),Z3495⟩,⟨⟨Z519,Z5473,Z519,Z519⟩,⟨(R u31 Z1574 31),(R Z6528 u52 52),(R u31 Z1574 31),(R u31 Z1574 31)⟩,(R Z2662 u99 99),Z3861⟩,⟨⟨(R Z699 u94 94),(R (R Z5606 u38 38) u102 102),(R Z699 u94 94),(R Z699 u94 94)⟩,⟨Z1911,Z6814,Z1911,Z1911⟩,(R Z2877 u127 127),(R (R Z4426 u38 38) u102 102)⟩⟩,⟨⟨⟨(R u1 Z41 1),Z5014,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1032,Z5964,Z1032,Z1032⟩,⟨Z2250,(R (R (R Z7529 u28 28) u52 52) u82 82),Z2250,Z2250⟩,(R u126 Z3304 126)⟩,⟨⟨(R u7 Z339 7),Z5275,(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R u121 (R u90 Z1270 90) 121),(R Z6288 u52 52),(R u121 (R u90 Z1270 90) 121),(R u121 (R u90 Z1270 90) 121)⟩,Z2454,Z3609⟩,⟨⟨(R u76 Z583 76),(R (R (R Z5510 u38 38) u93 93) u102 102),(R u76 Z583 76),(R u76 Z583 76)⟩,⟨(R u65 Z1692 65),Z6664,(R u65 Z1692 65),(R u65 Z1692 65)⟩,Z2723,Z3923⟩,⟨⟨(R u71 Z733 71),Z5647,(R u71 Z733 71),(R u71 Z733 71)⟩,⟨(R u7 Z1996 7),(R Z6856 u99 99),(R u7 Z1996 7),(R u7 Z1996 7)⟩,(R u57 Z2939 57),(R (R Z4542 u38 38) u102 102)⟩⟩,⟨⟨⟨Z141,(R Z5123 u84 84),Z141,Z141⟩,⟨Z1082,Z6040,Z1082,Z1082⟩,⟨(R u76 Z2287 76),(R (R Z7616 u52 52) u99 99),(R u76 Z2287 76),(R u76 Z2287 76)⟩,Z3353⟩,⟨⟨(R u1 Z404 1),Z5431,(R u1 Z404 1),(R u1 Z404 1)⟩,⟨(R Z1392 u95 95),(R Z6360 u82 82),(R Z1392 u95 95),(R Z1392 u95 95)⟩,(R Z2506 u104 104),Z3707⟩,⟨⟨Z599,(R (R (R Z5534 u38 38) u93 93) u102 102),Z599,Z599⟩,⟨Z1762,Z6744,Z1762,Z1762⟩,(R u62 Z2781 62),(R Z4178 u84 84)⟩,⟨⟨(R u76 Z790 76),(R (R Z5710 u38 38) u102 102),(R u76 Z790 76),(R u76 Z790 76)⟩,⟨(R u57 Z2086 57),(R Z6881 u52 52),(R u57 Z2086 57),(R u57 Z2086 57)⟩,(R u62 (R u57 Z2970 57) 62),Z4624⟩⟩,⟨⟨⟨(R Z269 u38 38),Z5210,(R Z269 u38 38),(R Z269 u38 38)⟩,⟨(R u7 Z1148 7),Z6120,(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z2345,(R Z7765 u28 28),Z2345,Z2345⟩,Z3413⟩,⟨⟨(R u90 Z472 90),Z5452,(R u90 Z472 90),(R u90 Z472 90)⟩,⟨(R u62 Z1504 62),(R Z6444 u52 52),(R u62 Z1504 62),(R u62 Z1504 62)⟩,Z2589,Z3780⟩,⟨⟨(R Z650 u93 93),(R Z5562 u93 93),(R Z650 u93 93),(R Z650 u93 93)⟩,⟨(R u40 Z1829 40),(R Z6777 u52 52),(R u40 Z1829 40),(R u40 Z1829 40)⟩,(R u63 Z2833 63),Z4358⟩,⟨⟨(R u1 Z825 1),(R (R Z5750 u38 38) u102 102),(R u1 Z825 1),(R u1 Z825 1)⟩,⟨Z2160,(R Z7100 u99 99),Z2160,Z2160⟩,(R Z3069 u127 127),Z4932⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z4954,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u65 Z854 65),Z5761,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z2177,(R (R Z7208 u82 82) u99 99),Z2177,Z2177⟩,(R (R (R Z3097 u28 28) u52 52) u64 64)⟩,⟨⟨(R Z295 u102 102),(R Z5225 u93 93),(R Z295 u102 102),(R Z295 u102 102)⟩,⟨(R u71 Z1167 71),Z6156,(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R u62 Z2354 62),(R (R Z7830 u52 52) u99 99),(R u62 Z2354 62),(R u62 Z2354 62)⟩,Z3425⟩,⟨⟨(R u76 Z479 76),(R (R Z5458 u38 38) u102 102),(R u76 Z479 76),(R u76 Z479 76)⟩,⟨(R u62 Z1520 62),(R Z6468 u99 99),(R u62 Z1520 62),(R u62 Z1520 62)⟩,(R (R Z2612 u82 82) u122 122),Z3805⟩,⟨⟨Z657,(R Z5581 u93 93),Z657,Z657⟩,⟨Z1864,Z6789,Z1864,Z1864⟩,Z2848,(R Z4382 u93 93)⟩⟩,⟨⟨⟨(R u65 Z29 65),(R (R Z5002 u38 38) u102 102),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z943,Z5874,Z943,Z943⟩,⟨(R Z2237 u99 99),(R Z7416 u99 99),(R Z2237 u99 99),(R Z2237 u99 99)⟩,(R u126 Z3201 126)⟩,⟨⟨(R u71 Z328 71),(R (R Z5259 u38 38) u102 102),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨Z1222,Z6236,Z1222,Z1222⟩,(R u63 Z2413 63),Z3505⟩,⟨⟨Z545,Z5483,Z545,Z545⟩,⟨Z1650,(R Z6560 u28 28),Z1650,Z1650⟩,Z2694,Z3873⟩,⟨⟨Z705,Z5618,Z705,Z705⟩,⟨(R Z1922 u102 102),(R Z6829 u28 28),(R Z1922 u102 102),(R Z1922 u102 102)⟩,Z2909,Z4482⟩⟩,⟨⟨⟨(R u65 Z66 65),Z5038,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1053,Z5984,Z1053,Z1053⟩,⟨Z2269,(R Z7561 u82 82),Z2269,Z2269⟩,Z3318⟩,⟨⟨(R u40 (R u7 Z344 7) 40),(R Z5418 u93 93),(R u40 (R u7 Z344 7) 40),(R u40 (R u7 Z344 7) 40)⟩,⟨(R (R (R u90 (R Z1339 u82 82) 90) u94 94) u122 122),Z6308,(R (R (R u90 (R Z1339 u82 82) 90) u94 94) u122 122),(R (R (R u90 (R Z1339 u82 82) 90) u94 94) u122 122)⟩,(R Z2477 u64 64),Z3645⟩,⟨⟨(R u76 Z588 76),(R Z5515 u93 93),(R u76 Z588 76),(R u76 Z588 76)⟩,⟨Z1712,Z6708,Z1712,Z1712⟩,(R Z2740 u61 61),Z4074⟩,⟨⟨(R u71 Z749 71),Z5665,(R u71 Z749 71),(R u71 Z749 71)⟩,⟨(R (R Z2024 u99 99) u104 104),Z6862,(R (R Z2024 u99 99) u104 104),(R (R Z2024 u99 99) u104 104)⟩,(R u121 Z2955 121),Z4570⟩⟩,⟨⟨⟨(R Z190 u84 84),(R (R (R Z5142 u38 38) u84 84) u102 102),(R Z190 u84 84),(R Z190 u84 84)⟩,⟨(R Z1126 u94 94),Z6060,(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨Z2304,(R Z7714 u99 99),Z2304,Z2304⟩,Z3375⟩,⟨⟨(R u65 Z422 65),Z5436,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u76 Z1426 76),(R Z6392 u82 82),(R u76 Z1426 76),(R u76 Z1426 76)⟩,(R u121 Z2538 121),Z3716⟩,⟨⟨Z618,(R (R (R Z5539 u38 38) u93 93) u102 102),Z618,Z618⟩,⟨Z1779,Z6751,Z1779,Z1779⟩,(R u126 Z2803 126),(R Z4314 u93 93)⟩,⟨⟨(R u76 Z797 76),(R (R Z5719 u38 38) u102 102),(R u76 Z797 76),(R u76 Z797 76)⟩,⟨(R u121 Z2112 121),(R Z6985 u99 99),(R u121 Z2112 121),(R u121 Z2112 121)⟩,(R u57 Z3022 57),Z4674⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R (R (R Z4968 u38 38) u93 93) u102 102),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R Z885 u26 26),Z5783,(R Z885 u26 26),(R Z885 u26 26)⟩,⟨(R Z2186 u122 122),(R Z7253 u28 28),(R Z2186 u122 122),(R Z2186 u122 122)⟩,Z3117⟩,⟨⟨(R u7 Z306 7),(R Z5231 u93 93),(R u7 Z306 7),(R u7 Z306 7)⟩,⟨Z1182,Z6176,Z1182,Z1182⟩,(R u62 Z2367 62),Z3445⟩,⟨⟨(R u90 Z483 90),(R (R Z5462 u38 38) u102 102),(R u90 Z483 90),(R u90 Z483 90)⟩,⟨(R u63 (R u31 Z1560 31) 63),(R Z6488 u52 52),(R u63 (R u31 Z1560 31) 63),(R u63 (R u31 Z1560 31) 63)⟩,Z2632,Z3830⟩,⟨⟨Z682,Z5591,Z682,Z682⟩,⟨Z1871,(R (R Z6799 u82 82) u99 99),Z1871,Z1871⟩,Z2857,(R Z4397 u93 93)⟩⟩,⟨⟨⟨(R u65 Z33 65),(R (R Z5006 u38 38) u102 102),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R Z968 u84 84),Z5906,(R Z968 u84 84),(R Z968 u84 84)⟩,⟨(R Z2241 u99 99),(R Z7471 u99 99),(R Z2241 u99 99),(R Z2241 u99 99)⟩,(R u63 (R u31 Z3229 31) 63)⟩,⟨⟨(R u71 Z332 71),(R (R Z5264 u38 38) u102 102),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R Z1229 u84 84),Z6252,(R Z1229 u84 84),(R Z1229 u84 84)⟩,Z2432,Z3524⟩,⟨⟨(R u76 Z576 76),Z5490,(R u76 Z576 76),(R u76 Z576 76)⟩,⟨(R (R Z1655 u94 94) u95 95),Z6628,(R (R Z1655 u94 94) u95 95),(R (R Z1655 u94 94) u95 95)⟩,Z2703,Z3880⟩,⟨⟨(R u7 Z714 7),Z5630,(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R u40 (R u7 Z1984 7) 40),Z6836,(R u40 (R u7 Z1984 7) 40),(R u40 (R u7 Z1984 7) 40)⟩,Z2922,Z4502⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R (R Z5088 u84 84) u93 93),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R Z1074 u93 93),Z6008,(R Z1074 u93 93),(R Z1074 u93 93)⟩,⟨(R u76 Z2275 76),(R (R Z7590 u28 28) u99 99),(R u76 Z2275 76),(R u76 Z2275 76)⟩,Z3324⟩,⟨⟨(R u71 Z365 71),(R Z5422 u93 93),(R u71 Z365 71),(R u71 Z365 71)⟩,⟨(R u31 Z1358 31),Z6328,(R u31 Z1358 31),(R u31 Z1358 31)⟩,Z2490,Z3663⟩,⟨⟨(R u76 Z592 76),(R Z5519 u93 93),(R u76 Z592 76),(R u76 Z592 76)⟩,⟨Z1746,Z6727,Z1746,Z1746⟩,Z2766,Z4114⟩,⟨⟨(R Z779 u12 12),Z5673,(R Z779 u12 12),(R Z779 u12 12)⟩,⟨(R u40 Z2048 40),(R (R Z6867 u52 52) u99 99),(R u40 Z2048 40),(R u40 Z2048 40)⟩,(R u121 Z2959 121),Z4594⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),(R Z5155 u84 84),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u7 Z1135 7),Z6088,(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R Z2316 u61 61),(R (R Z7746 u28 28) u52 52),(R Z2316 u61 61),(R Z2316 u61 61)⟩,Z3382⟩,⟨⟨(R u65 Z430 65),Z5440,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u76 Z1439 76),Z6408,(R u76 Z1439 76),(R u76 Z1439 76)⟩,(R u121 Z2547 121),Z3754⟩,⟨⟨Z625,(R Z5544 u93 93),Z625,Z625⟩,⟨Z1791,(R Z6757 u99 99),Z1791,Z1791⟩,(R u126 Z2816 126),Z4330⟩,⟨⟨(R u76 Z802 76),(R (R Z5734 u38 38) u102 102),(R u76 Z802 76),(R u76 Z802 76)⟩,⟨(R u121 Z2121 121),(R Z7019 u99 99),(R u121 Z2121 121),(R u121 Z2121 121)⟩,(R u57 Z3033 57),(R (R (R Z4910 u38 38) u84 84) u102 102)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z4974 u93 93),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z919,Z5798,Z919,Z919⟩,⟨Z2194,(R Z7275 u99 99),Z2194,Z2194⟩,(R u126 (R u121 Z3155 121) 126)⟩,⟨⟨(R u71 Z319 71),Z5238,(R u71 Z319 71),(R u71 Z319 71)⟩,⟨Z1200,Z6192,Z1200,Z1200⟩,(R u126 Z2386 126),Z3472⟩,⟨⟨(R Z514 u12 12),Z5469,(R Z514 u12 12),(R Z514 u12 12)⟩,⟨(R u63 (R u31 Z1569 31) 63),Z6512,(R u63 (R u31 Z1569 31) 63),(R u63 (R u31 Z1569 31) 63)⟩,Z2644,Z3858⟩,⟨⟨Z691,(R (R Z5600 u38 38) u102 102),Z691,Z691⟩,⟨(R Z1894 u38 38),Z6810,(R Z1894 u38 38),(R Z1894 u38 38)⟩,(R Z2873 u127 127),(R Z4408 u93 93)⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R Z5010 u38 38) u102 102),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z982,Z5942,Z982,Z982⟩,⟨Z2245,(R Z7518 u82 82),Z2245,Z2245⟩,(R u126 Z3301 126)⟩,⟨⟨(R u7 Z336 7),Z5270,(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R Z1234 u84 84),Z6272,(R Z1234 u84 84),(R Z1234 u84 84)⟩,(R Z2451 u127 127),Z3550⟩,⟨⟨(R u76 Z580 76),Z5500,(R u76 Z580 76),(R u76 Z580 76)⟩,⟨(R u1 Z1663 1),(R (R Z6648 u52 52) u99 99),(R u1 Z1663 1),(R u1 Z1663 1)⟩,(R Z2717 u84 84),Z3899⟩,⟨⟨(R u31 (R u7 Z722 7) 31),Z5643,(R u31 (R u7 Z722 7) 31),(R u31 (R u7 Z722 7) 31)⟩,⟨(R u7 Z1992 7),(R Z6844 u28 28),(R u7 Z1992 7),(R u7 Z1992 7)⟩,(R Z2928 u104 104),(R (R Z4524 u38 38) u102 102)⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R (R Z5102 u84 84) u93 93),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z1078,Z6028,Z1078,Z1078⟩,⟨(R u76 Z2283 76),(R Z7605 u99 99),(R u76 Z2283 76),(R u76 Z2283 76)⟩,Z3337⟩,⟨⟨(R u1 Z389 1),(R Z5426 u93 93),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R Z1389 u95 95),Z6348,(R Z1389 u95 95),(R Z1389 u95 95)⟩,Z2503,Z3690⟩,⟨⟨(R u76 Z596 76),(R Z5525 u93 93),(R u76 Z596 76),(R u76 Z596 76)⟩,⟨(R Z1759 u102 102),(R Z6738 u28 28),(R Z1759 u102 102),(R Z1759 u102 102)⟩,Z2772,(R Z4150 u84 84)⟩,⟨⟨(R u76 Z785 76),Z5689,(R u76 Z785 76),(R u76 Z785 76)⟩,⟨(R u40 (R Z2054 u38 38) 40),Z6878,(R u40 (R Z2054 u38 38) 40),(R u40 (R Z2054 u38 38) 40)⟩,(R u121 Z2963 121),Z4603⟩⟩,⟨⟨⟨(R u71 (R u65 Z233 65) 71),(R Z5176 u84 84),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R u31 (R u7 Z1143 7) 31),Z6108,(R u31 (R u7 Z1143 7) 31),(R u31 (R u7 Z1143 7) 31)⟩,⟨Z2336,(R Z7755 u28 28),Z2336,Z2336⟩,Z3388⟩,⟨⟨(R Z462 u12 12),Z5445,(R Z462 u12 12),(R Z462 u12 12)⟩,⟨(R u31 Z1459 31),Z6428,(R u31 Z1459 31),(R u31 Z1459 31)⟩,Z2560,Z3762⟩,⟨⟨(R Z646 u93 93),(R Z5559 u93 93),(R Z646 u93 93),(R Z646 u93 93)⟩,⟨(R u40 Z1823 40),Z6771,(R u40 Z1823 40),(R u40 Z1823 40)⟩,Z2828,Z4353⟩,⟨⟨(R u1 Z814 1),(R (R Z5741 u38 38) u102 102),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z2151,(R Z7046 u99 99),Z2151,Z2151⟩,(R u121 Z3048 121),(R (R Z4926 u38 38) u102 102)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4983,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z938,Z5814,Z938,Z938⟩,⟨Z2210,Z7394,Z2210,Z2210⟩,(R (R u62 (R Z3194 u61 61) 62) u64 64)⟩,⟨⟨(R u71 Z324 71),Z5245,(R u71 Z324 71),(R u71 Z324 71)⟩,⟨Z1207,Z6220,Z1207,Z1207⟩,Z2401,Z3498⟩,⟨⟨(R u76 Z523 76),Z5474,(R u76 Z523 76),(R u76 Z523 76)⟩,⟨Z1606,Z6532,Z1606,Z1606⟩,(R Z2663 u99 99),Z3862⟩,⟨⟨(R Z701 u94 94),Z5608,(R Z701 u94 94),(R Z701 u94 94)⟩,⟨Z1914,Z6815,Z1914,Z1914⟩,Z2878,Z4442⟩⟩,⟨⟨⟨(R u1 Z43 1),Z5017,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1044,Z5968,Z1044,Z1044⟩,⟨Z2253,(R (R Z7539 u82 82) u99 99),Z2253,Z2253⟩,(R u126 Z3305 126)⟩,⟨⟨(R u7 Z340 7),Z5278,(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R u121 (R u90 Z1271 90) 121),Z6292,(R u121 (R u90 Z1271 90) 121),(R u121 (R u90 Z1271 90) 121)⟩,(R u40 Z2459 40),Z3610⟩,⟨⟨(R u76 Z584 76),(R Z5511 u93 93),(R u76 Z584 76),(R u76 Z584 76)⟩,⟨(R u65 Z1694 65),(R Z6668 u52 52),(R u65 Z1694 65),(R u65 Z1694 65)⟩,Z2729,Z3927⟩,⟨⟨(R u71 Z736 71),Z5648,(R u71 Z736 71),(R u71 Z736 71)⟩,⟨(R u7 Z1997 7),Z6857,(R u7 Z1997 7),(R u7 Z1997 7)⟩,(R u57 Z2940 57),(R (R Z4546 u38 38) u102 102)⟩⟩,⟨⟨⟨(R Z162 u12 12),(R Z5124 u84 84),(R Z162 u12 12),(R Z162 u12 12)⟩,⟨Z1088,Z6044,Z1088,Z1088⟩,⟨(R u76 Z2288 76),Z7627,(R u76 Z2288 76),(R u76 Z2288 76)⟩,Z3355⟩,⟨⟨(R u1 Z405 1),(R (R Z5432 u38 38) u102 102),(R u1 Z405 1),(R u1 Z405 1)⟩,⟨(R Z1393 u95 95),(R (R Z6364 u28 28) u82 82),(R Z1393 u95 95),(R Z1393 u95 95)⟩,(R u57 Z2509 57),Z3708⟩,⟨⟨Z603,(R (R (R Z5535 u38 38) u93 93) u102 102),Z603,Z603⟩,⟨(R Z1763 u102 102),Z6745,(R Z1763 u102 102),(R Z1763 u102 102)⟩,(R u62 Z2783 62),(R Z4197 u93 93)⟩,⟨⟨(R u76 Z791 76),(R (R Z5711 u38 38) u102 102),(R u76 Z791 76),(R u76 Z791 76)⟩,⟨(R u57 Z2089 57),Z6882,(R u57 Z2089 57),(R u57 Z2089 57)⟩,(R u62 (R u57 Z2971 57) 62),Z4650⟩⟩,⟨⟨⟨(R Z270 u38 38),(R (R Z5211 u38 38) u102 102),(R Z270 u38 38),(R Z270 u38 38)⟩,⟨(R u31 (R u7 Z1149 7) 31),Z6124,(R u31 (R u7 Z1149 7) 31),(R u31 (R u7 Z1149 7) 31)⟩,⟨Z2346,(R (R Z7766 u28 28) u52 52),Z2346,Z2346⟩,Z3415⟩,⟨⟨Z473,(R (R Z5454 u38 38) u102 102),Z473,Z473⟩,⟨(R u62 Z1509 62),Z6448,(R u62 Z1509 62),(R u62 Z1509 62)⟩,Z2598,Z3786⟩,⟨⟨(R Z651 u93 93),(R Z5563 u93 93),(R Z651 u93 93),(R Z651 u93 93)⟩,⟨(R u40 Z1831 40),Z6780,(R u40 Z1831 40),(R u40 Z1831 40)⟩,(R u63 Z2836 63),Z4362⟩,⟨⟨(R u1 Z827 1),Z5754,(R u1 Z827 1),(R u1 Z827 1)⟩,⟨Z2162,(R (R Z7130 u28 28) u99 99),Z2162,Z2162⟩,Z3071,Z4933⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R (R Z4955 u38 38) u102 102),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u65 Z856 65),Z5770,(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z2180,(R Z7217 u28 28),Z2180,Z2180⟩,Z3102⟩,⟨⟨(R Z296 u102 102),(R Z5227 u93 93),(R Z296 u102 102),(R Z296 u102 102)⟩,⟨(R u71 Z1171 71),Z6160,(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R u62 Z2358 62),Z7837,(R u62 Z2358 62),(R u62 Z2358 62)⟩,Z3427⟩,⟨⟨(R u90 (R u76 Z480 76) 90),(R (R Z5459 u38 38) u102 102),(R u90 (R u76 Z480 76) 90),(R u90 (R u76 Z480 76) 90)⟩,⟨(R u31 Z1554 31),Z6472,(R u31 Z1554 31),(R u31 Z1554 31)⟩,Z2613,Z3820⟩,⟨⟨Z663,(R (R Z5587 u38 38) u102 102),Z663,Z663⟩,⟨(R (R Z1865 u99 99) u104 104),Z6790,(R (R Z1865 u99 99) u104 104),(R (R Z1865 u99 99) u104 104)⟩,Z2852,(R Z4386 u93 93)⟩⟩,⟨⟨⟨(R u65 Z30 65),(R (R Z5003 u38 38) u102 102),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R Z964 u84 84),Z5890,(R Z964 u84 84),(R Z964 u84 84)⟩,⟨Z2238,(R (R Z7446 u28 28) u99 99),Z2238,Z2238⟩,(R u126 Z3202 126)⟩,⟨⟨(R u71 Z329 71),(R (R Z5260 u38 38) u102 102),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨Z1223,(R Z6240 u82 82),Z1223,Z1223⟩,Z2423,Z3519⟩,⟨⟨(R u76 Z573 76),Z5484,(R u76 Z573 76),(R u76 Z573 76)⟩,⟨Z1652,(R Z6568 u28 28),Z1652,Z1652⟩,Z2695,Z3874⟩,⟨⟨(R u7 Z707 7),Z5625,(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1923,Z6831,Z1923,Z1923⟩,Z2911,Z4486⟩⟩,⟨⟨⟨(R u65 Z68 65),Z5052,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1056,Z5988,Z1056,Z1056⟩,⟨Z2270,(R Z7563 u82 82),Z2270,Z2270⟩,Z3319⟩,⟨⟨(R u71 Z361 71),(R Z5419 u93 93),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R (R (R u90 (R Z1340 u82 82) 90) u94 94) u122 122),(R Z6312 u28 28),(R (R (R u90 (R Z1340 u82 82) 90) u94 94) u122 122),(R (R (R u90 (R Z1340 u82 82) 90) u94 94) u122 122)⟩,Z2481,Z3647⟩,⟨⟨(R u76 Z589 76),(R Z5516 u93 93),(R u76 Z589 76),(R u76 Z589 76)⟩,⟨Z1720,(R Z6721 u28 28),Z1720,Z1720⟩,(R Z2741 u61 61),Z4082⟩,⟨⟨(R Z754 u95 95),Z5668,(R Z754 u95 95),(R Z754 u95 95)⟩,⟨(R u40 Z2035 40),(R Z6863 u99 99),(R u40 Z2035 40),(R u40 Z2035 40)⟩,(R u121 Z2956 121),Z4578⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R (R (R Z5145 u38 38) u84 84) u102 102),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R (R Z1127 u82 82) u94 94),Z6072,(R (R Z1127 u82 82) u94 94),(R (R Z1127 u82 82) u94 94)⟩,⟨Z2306,Z7727,Z2306,Z2306⟩,Z3376⟩,⟨⟨(R u65 Z424 65),Z5437,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u90 (R u76 Z1432 76) 90),(R (R Z6396 u52 52) u82 82),(R u90 (R u76 Z1432 76) 90),(R u90 (R u76 Z1432 76) 90)⟩,(R u121 Z2541 121),Z3722⟩,⟨⟨Z620,(R (R (R Z5540 u38 38) u93 93) u102 102),Z620,Z620⟩,⟨Z1787,Z6753,Z1787,Z1787⟩,(R u126 Z2807 126),Z4319⟩,⟨⟨Z799,(R (R Z5725 u38 38) u102 102),Z799,Z799⟩,⟨(R u121 Z2115 121),(R (R Z6994 u28 28) u99 99),(R u121 Z2115 121),(R u121 Z2115 121)⟩,(R u63 (R u57 Z3029 57) 63),Z4698⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R Z4969 u93 93),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z887,Z5784,Z887,Z887⟩,⟨(R Z2187 u122 122),(R Z7254 u28 28),(R Z2187 u122 122),(R Z2187 u122 122)⟩,(R Z3119 u122 122)⟩,⟨⟨(R u7 Z315 7),(R Z5232 u93 93),(R u7 Z315 7),(R u7 Z315 7)⟩,⟨Z1193,(R Z6180 u82 82),Z1193,Z1193⟩,(R u126 Z2377 126),Z3469⟩,⟨⟨(R u90 Z485 90),Z5464,(R u90 Z485 90),(R u90 Z485 90)⟩,⟨(R u31 Z1564 31),Z6492,(R u31 Z1564 31),(R u31 Z1564 31)⟩,Z2633,Z3833⟩,⟨⟨Z683,Z5596,Z683,Z683⟩,⟨Z1885,(R Z6802 u82 82),Z1885,Z1885⟩,Z2863,(R Z4402 u93 93)⟩⟩,⟨⟨⟨(R u65 Z34 65),(R (R Z5007 u38 38) u102 102),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z971,Z5910,Z971,Z971⟩,⟨Z2242,(R (R Z7494 u82 82) u99 99),Z2242,Z2242⟩,(R u63 (R u31 Z3230 31) 63)⟩,⟨⟨(R u71 Z333 71),(R (R Z5265 u38 38) u102 102),(R u71 Z333 71),(R u71 Z333 71)⟩,⟨(R Z1230 u84 84),(R Z6256 u28 28),(R Z1230 u84 84),(R Z1230 u84 84)⟩,Z2438,Z3545⟩,⟨⟨(R u76 Z577 76),Z5491,(R u76 Z577 76),(R u76 Z577 76)⟩,⟨(R (R Z1656 u94 94) u95 95),(R Z6632 u99 99),(R (R Z1656 u94 94) u95 95),(R (R Z1656 u94 94) u95 95)⟩,Z2704,Z3881⟩,⟨⟨(R u7 Z716 7),Z5633,(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R u40 (R u7 Z1986 7) 40),(R Z6840 u28 28),(R u40 (R u7 Z1986 7) 40),(R u40 (R u7 Z1986 7) 40)⟩,(R Z2925 u104 104),Z4506⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z5089 u84 84),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R Z1075 u93 93),Z6016,(R Z1075 u93 93),(R Z1075 u93 93)⟩,⟨(R u76 Z2277 76),(R Z7593 u28 28),(R u76 Z2277 76),(R u76 Z2277 76)⟩,Z3326⟩,⟨⟨(R u71 Z366 71),(R Z5423 u93 93),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R u31 Z1359 31),Z6336,(R u31 Z1359 31),(R u31 Z1359 31)⟩,Z2499,Z3668⟩,⟨⟨(R u76 Z593 76),(R (R (R Z5521 u38 38) u93 93) u102 102),(R u76 Z593 76),(R u76 Z593 76)⟩,⟨Z1752,Z6731,Z1752,Z1752⟩,Z2767,(R (R Z4133 u84 84) u93 93)⟩,⟨⟨(R Z780 u12 12),Z5676,(R Z780 u12 12),(R Z780 u12 12)⟩,⟨(R u40 Z2049 40),Z6870,(R u40 Z2049 40),(R u40 Z2049 40)⟩,(R u121 Z2960 121),Z4595⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),(R Z5158 u84 84),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R u31 (R u7 Z1137 7) 31),Z6092,(R u31 (R u7 Z1137 7) 31),(R u31 (R u7 Z1137 7) 31)⟩,⟨(R Z2318 u61 61),(R (R Z7750 u28 28) u99 99),(R Z2318 u61 61),(R Z2318 u61 61)⟩,Z3384⟩,⟨⟨Z440,Z5441,Z440,Z440⟩,⟨(R u31 Z1449 31),(R Z6412 u28 28),(R u31 Z1449 31),(R u31 Z1449 31)⟩,(R u121 Z2548 121),Z3756⟩,⟨⟨Z626,(R Z5549 u93 93),Z626,Z626⟩,⟨Z1818,Z6760,Z1818,Z1818⟩,Z2825,Z4334⟩,⟨⟨(R u76 Z803 76),(R (R Z5736 u38 38) u102 102),(R u76 Z803 76),(R u76 Z803 76)⟩,⟨Z2131,(R (R Z7020 u52 52) u99 99),Z2131,Z2131⟩,(R u57 Z3034 57),Z4922⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z4975 u93 93),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z922,Z5799,Z922,Z922⟩,⟨Z2196,(R (R Z7276 u52 52) u99 99),Z2196,Z2196⟩,(R u126 (R u121 Z3156 121) 126)⟩,⟨⟨(R u71 Z320 71),Z5239,(R u71 Z320 71),(R u71 Z320 71)⟩,⟨Z1203,(R Z6196 u28 28),Z1203,Z1203⟩,(R u126 Z2390 126),Z3488⟩,⟨⟨(R Z515 u12 12),Z5470,(R Z515 u12 12),(R Z515 u12 12)⟩,⟨(R u63 (R u31 Z1571 31) 63),Z6520,(R u63 (R u31 Z1571 31) 63),(R u63 (R u31 Z1571 31) 63)⟩,Z2646,Z3859⟩,⟨⟨Z693,(R (R Z5601 u38 38) u102 102),Z693,Z693⟩,⟨(R Z1895 u38 38),(R Z6811 u99 99),(R Z1895 u38 38),(R Z1895 u38 38)⟩,(R Z2875 u127 127),(R Z4414 u93 93)⟩⟩,⟨⟨⟨(R u1 Z39 1),Z5012,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1023,Z5956,Z1023,Z1023⟩,⟨Z2247,(R (R (R Z7524 u28 28) u82 82) u99 99),Z2247,Z2247⟩,(R u126 Z3302 126)⟩,⟨⟨(R u7 Z337 7),Z5273,(R u7 Z337 7),(R u7 Z337 7)⟩,⟨Z1235,Z6280,Z1235,Z1235⟩,(R Z2452 u127 127),Z3591⟩,⟨⟨(R u76 Z581 76),Z5504,(R u76 Z581 76),(R u76 Z581 76)⟩,⟨(R u1 Z1672 1),(R Z6652 u99 99),(R u1 Z1672 1),(R u1 Z1672 1)⟩,(R Z2718 u84 84),Z3915⟩,⟨⟨(R u7 Z723 7),Z5644,(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R u7 Z1993 7),(R Z6845 u28 28),(R u7 Z1993 7),(R u7 Z1993 7)⟩,(R Z2929 u104 104),(R (R Z4526 u38 38) u102 102)⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R (R Z5107 u84 84) u93 93),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z1079,Z6032,Z1079,Z1079⟩,⟨(R u76 Z2284 76),(R Z7614 u99 99),(R u76 Z2284 76),(R u76 Z2284 76)⟩,Z3351⟩,⟨⟨(R u1 Z392 1),(R Z5427 u93 93),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R Z1390 u95 95),(R Z6352 u82 82),(R Z1390 u95 95),(R Z1390 u95 95)⟩,(R Z2504 u104 104),Z3691⟩,⟨⟨(R u76 Z597 76),(R Z5530 u93 93),(R u76 Z597 76),(R u76 Z597 76)⟩,⟨(R Z1760 u102 102),Z6740,(R Z1760 u102 102),(R Z1760 u102 102)⟩,(R u62 Z2774 62),(R Z4154 u84 84)⟩,⟨⟨Z787,Z5691,Z787,Z787⟩,⟨(R u40 Z2055 40),(R Z6879 u52 52),(R u40 Z2055 40),(R u40 Z2055 40)⟩,(R (R u121 Z2964 121) u122 122),Z4610⟩⟩,⟨⟨⟨Z247,(R Z5208 u93 93),Z247,Z247⟩,⟨(R u7 Z1145 7),Z6112,(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨Z2342,(R Z7763 u28 28),Z2342,Z2342⟩,Z3390⟩,⟨⟨(R u90 (R u76 Z469 76) 90),Z5447,(R u90 (R u76 Z469 76) 90),(R u90 (R u76 Z469 76) 90)⟩,⟨(R u31 Z1461 31),Z6436,(R u31 Z1461 31),(R u31 Z1461 31)⟩,(R Z2581 u52 52),Z3763⟩,⟨⟨Z647,(R Z5560 u93 93),Z647,Z647⟩,⟨(R u40 Z1825 40),(R Z6772 u99 99),(R u40 Z1825 40),(R u40 Z1825 40)⟩,Z2829,Z4355⟩,⟨⟨(R u1 Z817 1),(R (R Z5747 u38 38) u102 102),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z2157,(R Z7075 u99 99),Z2157,Z2157⟩,(R u121 Z3058 121),Z4927⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4987,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z940,Z5829,Z940,Z940⟩,⟨Z2213,(R (R Z7401 u28 28) u82 82),Z2213,Z2213⟩,(R u126 Z3195 126)⟩,⟨⟨(R u71 Z325 71),(R (R Z5247 u38 38) u102 102),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨Z1210,Z6224,Z1210,Z1210⟩,Z2402,Z3500⟩,⟨⟨(R u76 Z525 76),Z5476,(R u76 Z525 76),(R u76 Z525 76)⟩,⟨(R u31 Z1608 31),(R (R Z6544 u28 28) u99 99),(R u31 Z1608 31),(R u31 Z1608 31)⟩,(R Z2664 u99 99),Z3863⟩,⟨⟨(R Z702 u94 94),Z5610,(R Z702 u94 94),(R Z702 u94 94)⟩,⟨(R Z1919 u102 102),Z6817,(R Z1919 u102 102),(R Z1919 u102 102)⟩,Z2882,Z4458⟩⟩,⟨⟨⟨(R u65 Z62 65),Z5022,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1046,Z5972,Z1046,Z1046⟩,⟨Z2254,(R (R Z7546 u82 82) u99 99),Z2254,Z2254⟩,(R u126 Z3306 126)⟩,⟨⟨(R u40 (R u7 Z341 7) 40),Z5288,(R u40 (R u7 Z341 7) 40),(R u40 (R u7 Z341 7) 40)⟩,⟨(R u121 Z1277 121),(R Z6296 u82 82),(R u121 Z1277 121),(R u121 Z1277 121)⟩,Z2461,Z3613⟩,⟨⟨(R u76 Z585 76),(R Z5512 u93 93),(R u76 Z585 76),(R u76 Z585 76)⟩,⟨(R u65 Z1695 65),Z6672,(R u65 Z1695 65),(R u65 Z1695 65)⟩,Z2731,(R (R Z3931 u38 38) u102 102)⟩,⟨⟨(R u71 Z740 71),(R (R Z5657 u38 38) u102 102),(R u71 Z740 71),(R u71 Z740 71)⟩,⟨(R u71 Z2018 71),Z6859,(R u71 Z2018 71),(R u71 Z2018 71)⟩,(R u57 Z2945 57),Z4554⟩⟩,⟨⟨⟨(R Z163 u12 12),(R (R (R Z5127 u38 38) u84 84) u102 102),(R Z163 u12 12),(R Z163 u12 12)⟩,⟨Z1089,(R Z6048 u82 82),Z1089,Z1089⟩,⟨Z2289,(R (R Z7690 u28 28) u99 99),Z2289,Z2289⟩,Z3357⟩,⟨⟨(R u65 Z415 65),Z5433,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u90 Z1421 90),(R Z6372 u82 82),(R u90 Z1421 90),(R u90 Z1421 90)⟩,(R u57 Z2512 57),Z3710⟩,⟨⟨Z606,(R (R (R Z5536 u38 38) u93 93) u102 102),Z606,Z606⟩,⟨(R Z1764 u102 102),(R Z6746 u52 52),(R Z1764 u102 102),(R Z1764 u102 102)⟩,(R u62 Z2787 62),Z4206⟩,⟨⟨Z794,(R (R Z5712 u38 38) u102 102),Z794,Z794⟩,⟨(R u57 Z2091 57),(R Z6910 u99 99),(R u57 Z2091 57),(R u57 Z2091 57)⟩,(R u63 (R u57 Z3019 57) 63),Z4654⟩⟩,⟨⟨⟨Z287,Z5219,Z287,Z287⟩,⟨(R u71 Z1158 71),Z6128,(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨Z2347,(R Z7799 u99 99),Z2347,Z2347⟩,Z3417⟩,⟨⟨(R u90 Z476 90),(R (R Z5455 u38 38) u102 102),(R u90 Z476 90),(R u90 Z476 90)⟩,⟨(R u62 Z1510 62),Z6452,(R u62 Z1510 62),(R u62 Z1510 62)⟩,(R Z2607 u122 122),Z3789⟩,⟨⟨Z652,(R Z5570 u93 93),Z652,Z652⟩,⟨(R u40 Z1836 40),(R Z6783 u28 28),(R u40 Z1836 40),(R u40 Z1836 40)⟩,Z2837,(R Z4371 u93 93)⟩,⟨⟨(R u65 Z849 65),Z5757,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z2164,(R Z7145 u99 99),Z2164,Z2164⟩,(R (R Z3092 u52 52) u64 64),Z4934⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p26525 ok26525)
