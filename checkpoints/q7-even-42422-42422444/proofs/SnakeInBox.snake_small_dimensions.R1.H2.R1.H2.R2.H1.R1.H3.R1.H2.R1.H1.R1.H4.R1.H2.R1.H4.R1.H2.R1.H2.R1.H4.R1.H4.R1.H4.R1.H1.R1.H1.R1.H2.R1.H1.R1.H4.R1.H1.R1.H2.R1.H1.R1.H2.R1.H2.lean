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
private def s35044 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3449251) (lf 8191327254005001420868) (lf 90117)) (node (lf 88859811084653856798556166) (lf 1117010363385823272) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 6107603027) (lf 126458065109076) (lf 6107603027) (lf 6107603027)) (node (lf 61030076833871) (lf 8191147077034557440008) (lf 61030076833871) (lf 61030076833871))) (node (node (lf 1155211) (lf 119852807700487) (lf 1155211) (lf 1155211)) (node (lf 35737416622121) (lf 8412697176895033917484) (lf 35737416622121) (lf 35737416622121)) (node (lf 123709622509781) (lf 8412724223781565628506) (lf 123709622509781) (lf 123709622509781)) (node (lf 974903) (lf 127555697999884) (lf 974903) (lf 974903))) (node (node (lf 1220629) (lf 85765799608348) (lf 1220629) (lf 1220629)) (node (lf 3959840795) (lf 12885426234) (lf 3959840795) (lf 3959840795)) (node (lf 1008928926708973774) (lf 1130500273559961622) (lf 1008928926708973774) (lf 1008928926708973774)) (node (lf 3260685) (lf 127553415725078) (lf 3260685) (lf 3260685))) (node (node (lf 15944730714125) (lf 8855392004271011168284) (lf 15944730714125) (lf 15944730714125)) (node (lf 56630687883331) (lf 117660629778496) (lf 56630687883331) (lf 56630687883331)) (node (lf 1071984270166999206) (lf 130854232694894) (lf 1071984270166999206) (lf 1071984270166999206)) (node (lf 3260743) (lf 130857453862944) (lf 3260743) (lf 3260743)))) (node (node (node (lf 1597573) (lf 3441023) (lf 1071984269159415896) (lf 1597573)) (node (lf 32438613270563) (lf 8486322023603420708908) (lf 32438613270563) (lf 32438613270563)) (node (lf 51132995625029) (lf 136354072559706) (lf 51132995625029) (lf 51132995625029)) (node (lf 8855513644349823500462) (lf 127552476200968) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 81605370723245044590002182) (lf 1008911878707740736) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 132503030833297) (lf 1053942375476838454) (lf 132503030833297) (lf 132503030833297)) (node (lf 16711885001) (lf 137997837049864) (lf 16711885001) (lf 16711885001)) (node (lf 141303956185305) (lf 101165002129428) (lf 141303956185305) (lf 141303956185305))) (node (node (lf 14295474325) (lf 8486276978811053899804) (lf 14295474325) (lf 14295474325)) (node (lf 483383) (lf 1053952271081603130) (lf 483383) (lf 483383)) (node (lf 123709958095064) (lf 1130522264061280282) (lf 123709958095064) (lf 123709958095064)) (node (lf 3277079) (lf 828753601236353050) (lf 3277079) (lf 3277079))) (node (node (lf 2214846487) (lf 9150611967044938924060) (lf 2214846487) (lf 2214846487)) (node (lf 128107668906181) (lf 8855401031261475225664) (lf 128107668906181) (lf 128107668906181)) (node (lf 1080992019110461640) (lf 5460866824533992112136) (lf 1080992019110461640) (lf 1080992019110461640)) (node (lf 3424597) (lf 1044946175365038118) (lf 3424597) (lf 3424597)))) (node (node (node (lf 4630618117) (lf 981870490002604060) (lf 4630618117) (lf 4630618117)) (node (lf 26941055131661) (lf 7822284272944942678060) (lf 26941055131661) (lf 26941055131661)) (node (lf 52232775721031) (lf 8265105231896812109908) (lf 52232775721031) (lf 52232775721031)) (node (lf 1153054011731837160) (lf 828743704692031500) (lf 1153054011731837160) (lf 1153054011731837160))) (node (node (lf 1187857) (lf 15435874315) (lf 1187857) (lf 1187857)) (node (lf 1515669) (lf 8486403093894271664182) (lf 1515669) (lf 1515669)) (node (lf 120410684874907) (lf 137997836664840) (lf 120410684874907) (lf 120410684874907)) (node (lf 2105581) (lf 1044953870738587668) (lf 2105581) (lf 2105581))) (node (node (lf 14563860629) (lf 981870486714007580) (lf 14563860629) (lf 14563860629)) (node (lf 4765294659) (lf 1080980466318344250) (lf 4765294659) (lf 4765294659)) (node (lf 15772475619) (lf 1130500274633703462) (lf 15772475619) (lf 15772475619)) (node (lf 3260711) (lf 1071941381092065306) (lf 3260711) (lf 3260711))) (node (node (lf 10625612834976808796176) (lf 109955995090984) (lf 10625612834976808796176) (lf 10625612834976808796176)) (node (lf 129207314768067) (lf 119860189937736) (lf 129207314768067) (lf 129207314768067)) (node (lf 131407411962027) (lf 828744803935240200) (lf 131407411962027) (lf 131407411962027)) (node (lf 3440993) (lf 1071957878195994672) (lf 3440993) (lf 3440993)))) (node (node (node (lf 581639) (lf 1026915279751708683) (lf 581639) (lf 581639)) (node (lf 401455) (lf 119858310889516) (lf 401455) (lf 401455)) (node (lf 1108004270019068054) (lf 8855464092651374805076) (lf 1108004270019068054) (lf 1108004270019068054)) (node (lf 2056403) (lf 7969687071156861091852) (lf 2056403) (lf 2056403))) (node (node (lf 1543675923) (lf 1008923970718318603) (lf 1543675923) (lf 1543675923)) (node (lf 9076626847213796245654) (lf 9150539923744552026166) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 15101305045) (lf 1130534357749841932) (lf 15101305045) (lf 15101305045)) (node (lf 3195139) (lf 8781415873493153955862) (lf 3195139) (lf 3195139))) (node (node (lf 50031738740763) (lf 9150449837458353291292) (lf 50031738740763) (lf 50031738740763)) (node (lf 125907571876035) (lf 1080989262411497530) (lf 125907571876035) (lf 125907571876035)) (node (lf 15906676933) (lf 1130525563669954602) (lf 15906676933) (lf 15906676933)) (node (lf 3162431) (lf 12348604448) (lf 3162431) (lf 3162431))) (node (node (lf 12013854883) (lf 963880277192015912) (lf 12013854883) (lf 12013854883)) (node (lf 7449862223) (lf 9150548940839411433544) (lf 7449862223) (lf 7449862223)) (node (lf 16175177963) (lf 999873890375434248) (lf 16175177963) (lf 16175177963)) (node (lf 3211631) (lf 118759604551750) (lf 3211631) (lf 3211631))))) (node (node (node (node (lf 548871) (lf 3187075) (lf 127556905418822) (lf 548871)) (node (lf 100617059360931) (lf 1026943867054456872) (lf 100617059360931) (lf 100617059360931)) (node (lf 5839151123) (lf 119861129461846) (lf 5839151123) (lf 5839151123)) (node (lf 7449927759) (lf 972878683709308936) (lf 7449927759) (lf 7449927759))) (node (node (lf 1155085) (lf 126452897726522) (lf 1155085) (lf 1155085)) (node (lf 62125695672361) (lf 8855464070661142249516) (lf 62125695672361) (lf 62125695672361)) (node (lf 15101272279) (lf 8855473103149164445786) (lf 15101272279) (lf 15101272279)) (node (lf 16712130791) (lf 999876089399001100) (lf 16712130791) (lf 16712130791))) (node (node (lf 14295408787) (lf 1008892084880736284) (lf 14295408787) (lf 14295408787)) (node (lf 4094124077) (lf 1008911876090232890) (lf 4094124077) (lf 4094124077)) (node (lf 1008928926440472734) (lf 1130522263792844822) (lf 1008928926440472734) (lf 1008928926440472734)) (node (lf 3211535) (lf 8191327228716233981974) (lf 3211535) (lf 3211535))) (node (node (lf 51129505521677) (lf 8634040082585348653084) (lf 51129505521677) (lf 51129505521677)) (node (lf 98531217821735768159698950) (lf 126456722931776) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 132506789404901) (lf 1130525565414785092) (lf 132506789404901) (lf 132506789404901)) (node (lf 3195211) (lf 882806693175001126) (lf 3195211) (lf 3195211)))) (node (node (node (lf 1204363) (lf 9328607239) (lf 1204363) (lf 1204363)) (node (lf 90068884532267570048622602) (lf 900814488306401324) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 102762974726248130400518164) (lf 131956428636256) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 1974385) (lf 1044946173351772168) (lf 1974385) (lf 1974385))) (node (node (lf 1433745) (lf 954873081225707592) (lf 1433745) (lf 1433745)) (node (lf 1080961229026328720) (lf 105565330604086) (lf 1080961229026328720) (lf 1080961229026328720)) (node (lf 51133398212635) (lf 138002266234954) (lf 51133398212635) (lf 51133398212635)) (node (lf 1153058410315055288) (lf 828753600833699860) (lf 1153058410315055288) (lf 1153058410315055288))) (node (node (lf 10256777031044682629126) (lf 819740897981153308) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 450591) (lf 14362001466) (lf 450591) (lf 450591)) (node (lf 140752589652184) (lf 137999849668640) (lf 140752589652184) (lf 140752589652184)) (node (lf 3195163) (lf 1044928582373425178) (lf 3195163) (lf 3195163))) (node (node (lf 253979) (lf 11543085096) (lf 253979) (lf 253979)) (node (lf 127557845983428) (lf 8486484164185122619456) (lf 127557845983428) (lf 127557845983428)) (node (lf 1925227) (lf 630578719320277000) (lf 1925227) (lf 1925227)) (node (lf 3490135) (lf 127555698245674) (lf 3490135) (lf 3490135)))) (node (node (node (lf 1122437) (lf 3892641803) (lf 1122437) (lf 1122437)) (node (lf 11068532859376786292748) (lf 8412580083304722071596) (lf 11068532859376786292748) (lf 11068532859376786292748)) (node (lf 52232641372183) (lf 9150548947436481200212) (lf 52232641372183) (lf 52232641372183)) (node (lf 1153054011731804336) (lf 7969660049559096819724) (lf 1153054011731804336) (lf 1153054011731804336))) (node (node (lf 139277) (lf 16107044875) (lf 139277) (lf 139277)) (node (lf 3691307031) (lf 117659958689846) (lf 3691307031) (lf 3691307031)) (node (lf 9224362949183415074970) (lf 138004279656456) (lf 9224362949183415074970) (lf 9224362949183415074970)) (node (lf 974959) (lf 7969687076654419230742) (lf 974959) (lf 974959))) (node (node (lf 12416360585) (lf 1080949679992553500) (lf 12416360585) (lf 12416360585)) (node (lf 13624713411) (lf 1026938369496236090) (lf 13624713411) (lf 13624713411)) (node (lf 15772442787) (lf 137999849930790) (lf 15772442787) (lf 15772442787)) (node (lf 3457321) (lf 1071984264998666266) (lf 3457321) (lf 3457321))) (node (node (lf 10625756967207516225552) (lf 128649974464552) (lf 10625756967207516225552) (lf 10625756967207516225552)) (node (lf 1053962173196812426) (lf 136352864600136) (lf 1053962173196812426) (lf 1053962173196812426)) (node (lf 9224444023324234498218) (lf 8191029983444245594120) (lf 9224444023324234498218) (lf 9224444023324234498218)) (node (lf 3391845) (lf 999895880608301104) (lf 3391845) (lf 3391845)))) (node (node (node (lf 1122313) (lf 900819990092513334) (lf 1122313) (lf 1122313)) (node (lf 7449468971) (lf 128654404042796) (lf 7449468971) (lf 7449468971)) (node (lf 53332287348821) (lf 9150666041026793046100) (lf 53332287348821) (lf 53332287348821)) (node (lf 1728691) (lf 972854491231813644) (lf 1728691) (lf 1728691))) (node (node (lf 3422773267) (lf 1035945568885194763) (lf 3422773267) (lf 3422773267)) (node (lf 1515703) (lf 8412697182392592056374) (lf 1515703) (lf 1515703)) (node (lf 1826911) (lf 1130494775867523092) (lf 1826911) (lf 1826911)) (node (lf 3350935) (lf 8191147084731138834454) (lf 3350935) (lf 3350935))) (node (node (lf 85232590957989897477251082) (lf 117658213859356) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 125907571875973) (lf 1080992560946430010) (lf 125907571875973) (lf 125907571875973)) (node (lf 65427854647335) (lf 138001058758704) (lf 65427854647335) (lf 65427854647335)) (node (lf 3309887) (lf 130854232637472) (lf 3309887) (lf 3309887))) (node (node (lf 1417379) (lf 15301640232) (lf 1417379) (lf 1417379)) (node (lf 130856783569098) (lf 9150593976835685220424) (lf 130856783569098) (lf 130856783569098)) (node (lf 16175177901) (lf 7231871349203642138632) (lf 16175177901) (lf 16175177901)) (node (lf 3342703) (lf 127556906319946) (lf 3342703) (lf 3342703))))) (node (node (node (node (lf 286739) (lf 3416479) (lf 1071975465952673862) (lf 286739)) (node (lf 1035927981061849222) (lf 1117018059967332392) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 14295916691) (lf 128657222615126) (lf 14295916691) (lf 14295916691)) (node (lf 132507192090831) (lf 7453367386077380771848) (lf 132507192090831) (lf 132507192090831))) (node (node (lf 95118293049477) (lf 900825483422728199) (lf 95118293049477) (lf 95118293049477)) (node (lf 91880723694654925561987088) (lf 900819985864540214) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (node (lf 123709622493385) (lf 9150612004428334268512) (lf 123709622493385) (lf 123709622493385)) (node (lf 16577781943) (lf 1071984264059142156) (lf 16577781943) (lf 16577781943))) (node (node (lf 10537312389) (lf 7084324429206577840156) (lf 10537312389) (lf 10537312389)) (node (lf 4094009373) (lf 1080969471201902650) (lf 4094009373) (lf 4094009373)) (node (lf 6510338137) (lf 137999044313114) (lf 6510338137) (lf 6510338137)) (node (lf 3326223) (lf 1071984264730230806) (lf 3326223) (lf 3326223))) (node (node (lf 121506572181645) (lf 8634058096983858167836) (lf 121506572181645) (lf 121506572181645)) (node (lf 40136939708425) (lf 7896161332227578953792) (lf 40136939708425) (lf 40136939708425)) (node (lf 132506789404873) (lf 16846225478) (lf 132506789404873) (lf 132506789404873)) (node (lf 3178833) (lf 999900283486847014) (lf 3178833) (lf 3178833)))) (node (node (node (lf 1597587) (lf 123154362793995) (lf 1597587) (lf 1597587)) (node (lf 129204361715875) (lf 1008900880973905964) (lf 129204361715875) (lf 129204361715875)) (node (lf 119311307415701) (lf 131956697071716) (lf 119311307415701) (lf 119311307415701)) (node (lf 1657386792662171696) (lf 1044957168468213768) (lf 1657386792662171696) (lf 1657386792662171696))) (node (node (lf 1695883) (lf 1117002667811340360) (lf 1695883) (lf 1695883)) (node (lf 3691405347) (lf 8265006136212335362102) (lf 3691405347) (lf 3691405347)) (node (lf 12765570287955625001034) (lf 1130485978969063432) (lf 12765570287955625001034) (lf 12765570287955625001034)) (node (lf 2056411) (lf 882806691967041556) (lf 2056411) (lf 2056411))) (node (node (lf 14429642899) (lf 7822239228152575868956) (lf 14429642899) (lf 14429642899)) (node (lf 1441187618913386528) (lf 15435874362) (lf 1441187618913386528) (lf 1441187618913386528)) (node (lf 6778806307) (lf 138001863180320) (lf 6778806307) (lf 6778806307)) (node (lf 3178785) (lf 882806692369694746) (lf 3178785) (lf 3178785))) (node (node (lf 778271) (lf 1116987273641295912) (lf 778271) (lf 778271)) (node (lf 127557845983368) (lf 8486511185782886891584) (lf 127557845983368) (lf 127557845983368)) (node (lf 61030076801099) (lf 6124985639985762959368) (lf 61030076801099) (lf 61030076801099)) (node (lf 3359067) (lf 1071950177185087530) (lf 3359067) (lf 3359067)))) (node (node (node (lf 13221601413) (lf 123154362794024) (lf 13221601413) (lf 13221601413)) (node (lf 97318390292621) (lf 9150449846254446313516) (lf 97318390292621) (lf 97318390292621)) (node (lf 103367511405016791359471638) (lf 8634058127770183745620) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (node (lf 811091) (lf 6493929530858903093260) (lf 811091) (lf 811091))) (node (node (lf 3288604689) (lf 963886877550231636) (lf 3288604689) (lf 3288604689)) (node (lf 101717107859607) (lf 126456051843126) (lf 101717107859607) (lf 101717107859607)) (node (lf 6241869909) (lf 1130488178260787212) (lf 6241869909) (lf 6241869909)) (node (lf 17249018097) (lf 82468069965846) (lf 17249018097) (lf 17249018097))) (node (node (lf 101165137297544) (lf 7822284264148849655836) (lf 101165137297544) (lf 101165137297544)) (node (lf 15235375299) (lf 1026940568519524410) (lf 15235375299) (lf 15235375299)) (node (lf 1603340847750594628) (lf 138004279902246) (lf 1603340847750594628) (lf 1603340847750594628)) (node (lf 3260715) (lf 93463186325536) (lf 3260715) (lf 3260715))) (node (node (lf 3422871587) (lf 981890277923356712) (lf 3422871587) (lf 3422871587)) (node (lf 647239) (lf 8634031099575349706824) (lf 647239) (lf 647239)) (node (lf 1941613) (lf 7231817306008113594376) (lf 1941613) (lf 1941613)) (node (lf 3408231) (lf 1044953872617635888) (lf 3408231) (lf 3408231)))) (node (node (node (lf 9740205152083120300038) (lf 1026920777309929483) (lf 9740205152083120300038) (lf 9740205152083120300038)) (node (lf 11879702699) (lf 8265096202707324796972) (lf 11879702699) (lf 11879702699)) (node (lf 66526963769431) (lf 9150566962934502342742) (lf 66526963769431) (lf 66526963769431)) (node (lf 958549) (lf 828755799320117260) (lf 958549) (lf 958549))) (node (node (lf 12013707411) (lf 1026943867054456839) (lf 12013707411) (lf 12013707411)) (node (lf 16711622839) (lf 9150566945342316298294) (lf 16711622839) (lf 16711622839)) (node (lf 53332690001951) (lf 1130514567077117972) (lf 53332690001951) (lf 53332690001951)) (node (lf 3211529) (lf 999900282413105174) (lf 3211529) (lf 3211529))) (node (node (lf 711654513434574986) (lf 126454307012636) (lf 711654513434574986) (lf 711654513434574986)) (node (lf 1026930679425286276) (lf 8043681241621995257920) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 131407277777123) (lf 1130525564072607792) (lf 131407277777123) (lf 131407277777123)) (node (lf 3522881) (lf 122052099489824) (lf 3522881) (lf 3522881))) (node (node (lf 1876141) (lf 963886874261880872) (lf 1876141) (lf 1876141)) (node (lf 6510157841) (lf 8855473093253559795784) (lf 6510157841) (lf 6510157841)) (node (lf 7584211051) (lf 8191102041038283653128) (lf 7584211051) (lf 7584211051)) (node (lf 3482023) (lf 127558248497246) (lf 3482023) (lf 3482023))))) (node (node (node (node (lf 1106053) (lf 3539325) (lf 8191327257303536304202) (lf 1106053)) (node (lf 162730942472230) (lf 7379517379178834346028) (lf 162730942472230) (lf 162730942472230)) (node (lf 14698569923) (lf 125358956118106) (lf 14698569923) (lf 14698569923)) (node (lf 131407411994831) (lf 8781532959386884407304) (lf 131407411994831) (lf 131407411994831))) (node (node (lf 774704907278172292) (lf 12885426183) (lf 774704907278172292) (lf 774704907278172292)) (node (lf 106114751783085) (lf 981884780365168694) (lf 106114751783085) (lf 106114751783085)) (node (lf 16711885013) (lf 9150666049822886068324) (lf 16711885013) (lf 16711885013)) (node (lf 1693419988264583256) (lf 828747003763834900) (lf 1693419988264583256) (lf 1693419988264583256))) (node (node (lf 14295408773) (lf 7895981168451274506268) (lf 14295408773) (lf 14295408773)) (node (lf 4362526767) (lf 963880277192015930) (lf 4362526767) (lf 4362526767)) (node (lf 12986944728738600517664) (lf 138001058578458) (lf 12986944728738600517664) (lf 12986944728738600517664)) (node (lf 3277077) (lf 84667093221402) (lf 3277077) (lf 3277077))) (node (node (lf 990878240020267148) (lf 8855446047466539712540) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 5973286981) (lf 9150539929242110165056) (lf 5973286981) (lf 5973286981)) (node (lf 136904835899593) (lf 138004280197194) (lf 136904835899593) (lf 136904835899593)) (node (lf 3293521) (lf 909818389160575014) (lf 3293521) (lf 3293521)))) (node (node (node (lf 872488965) (lf 900805696441352220) (lf 872488965) (lf 872488965)) (node (lf 1053936882281627786) (lf 1080958476085575724) (lf 1053936882281627786) (lf 1053936882281627786)) (node (lf 972894631594852500) (lf 136354877866086) (lf 972894631594852500) (lf 972894631594852500)) (node (lf 132507192074417) (lf 666609712812425228) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 1433759) (lf 15033491552) (lf 1433759) (lf 1433759)) (node (lf 12282388643) (lf 9150449851752004452406) (lf 12282388643) (lf 12282388643)) (node (lf 121510733439179) (lf 1130496974085505032) (lf 121510733439179) (lf 121510733439179)) (node (lf 1711431637323710524) (lf 882786895523250196) (lf 1711431637323710524) (lf 1711431637323710524))) (node (node (lf 118209782145171) (lf 864776894657544220) (lf 118209782145171) (lf 118209782145171)) (node (lf 17181450424) (lf 963886874261880890) (lf 17181450424) (lf 17181450424)) (node (lf 15504023779) (lf 138003608223776) (lf 15504023779) (lf 15504023779)) (node (lf 3326241) (lf 127555698114586) (lf 3326241) (lf 3326241))) (node (node (lf 122056462254230) (lf 963870381587218472) (lf 122056462254230) (lf 122056462254230)) (node (lf 12175256455500754599946) (lf 8634112159970596012096) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 13355938164705535475754) (lf 7969660047360073564168) (lf 13355938164705535475754) (lf 13355938164705535475754)) (node (lf 3490139) (lf 101166881488944) (lf 3490139) (lf 3490139)))) (node (node (node (lf 1105927) (lf 819749693805658123) (lf 1105927) (lf 1105927)) (node (lf 1062946280693907596) (lf 8043681230626878980140) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 135804653068439) (lf 8634085149367948017748) (lf 135804653068439) (lf 135804653068439)) (node (lf 2023651) (lf 828747003226963980) (lf 2023651) (lf 2023651))) (node (node (lf 11879456909) (lf 1026937269984591883) (lf 11879456909) (lf 11879456909)) (node (lf 135801968320663) (lf 8043735279319965663286) (lf 135801968320663) (lf 135801968320663)) (node (lf 6241820701) (lf 1130500272888872972) (lf 6241820701) (lf 6241820701)) (node (lf 17248952513) (lf 828753600967917590) (lf 17248952513) (lf 17248952513))) (node (node (lf 118759605059720) (lf 8412580074508629049372) (lf 118759605059720) (lf 118759605059720)) (node (lf 11953868501719538221060) (lf 1117012562409111610) (lf 11953868501719538221060) (lf 11953868501719538221060)) (node (lf 15369789637) (lf 1130511270018580522) (lf 15369789637) (lf 15369789637)) (node (lf 3309873) (lf 972874282441244704) (lf 3309873) (lf 3309873))) (node (node (lf 1400995) (lf 1053947873035026472) (lf 1400995) (lf 1400995)) (node (lf 6375989323) (lf 8265105225299742343240) (lf 6375989323) (lf 6375989323)) (node (lf 7584194661) (lf 747672307484590088) (lf 7584194661) (lf 7584194661)) (node (lf 3441003) (lf 909834889216999492) (lf 3441003) (lf 3441003)))) (node (node (node (lf 106507) (lf 109960491499578) (lf 106507) (lf 106507)) (node (lf 16040452267) (lf 8043744281021662281772) (lf 16040452267) (lf 16040452267)) (node (lf 66526426865737) (lf 9150593984532266614870) (lf 66526426865737) (lf 66526426865737)) (node (lf 8121147479) (lf 101164465569804) (lf 8121147479) (lf 8121147479))) (node (node (lf 14161207443) (lf 1117015861950873696) (lf 14161207443) (lf 14161207443)) (node (lf 16711688377) (lf 9150611981338590085174) (lf 16711688377) (lf 16711688377)) (node (lf 105784551419033653416149022) (lf 1130488178931875862) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (node (lf 3326217) (lf 1044942875756363798) (lf 3326217) (lf 3326217))) (node (node (lf 981871590588432522) (lf 7896161312436369653788) (lf 981871590588432522) (lf 981871590588432522)) (node (lf 47833655337027) (lf 8633977051981774651456) (lf 47833655337027) (lf 47833655337027)) (node (lf 135805324288167) (lf 138003206307928) (lf 135805324288167) (lf 135805324288167)) (node (lf 3342661) (lf 999917870841004064) (lf 3342661) (lf 3342661))) (node (node (lf 30239724216359) (lf 1080980466318344232) (lf 30239724216359) (lf 30239724216359)) (node (lf 1513271053890732048) (lf 117661971955796) (lf 1513271053890732048) (lf 1513271053890732048)) (node (lf 62129856897071) (lf 765686708141637640) (lf 62129856897071) (lf 62129856897071)) (node (lf 3252619) (lf 972885277557702724) (lf 3252619) (lf 3252619)))))) (node (node (node (node (node (lf 155653) (lf 3473785) (lf 1044953873959813188) (lf 155653)) (node (lf 88859811120682653817520134) (lf 1008926169741606952) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 5704933443) (lf 128657088397396) (lf 5704933443) (lf 5704933443)) (node (lf 61030076833839) (lf 882806691161735176) (lf 61030076833839) (lf 61030076833839))) (node (node (lf 1269899) (lf 119856096297018) (lf 1269899) (lf 1269899)) (node (lf 62125695688745) (lf 8486484153190006341676) (lf 62125695688745) (lf 62125695688745)) (node (lf 14564384981) (lf 8486511200076538052698) (lf 14564384981) (lf 14564384981)) (node (lf 7986798679) (lf 1071957875780075532) (lf 7986798679) (lf 7986798679))) (node (node (lf 1243008891726479364) (lf 864776894657396764) (lf 1243008891726479364) (lf 1243008891726479364)) (node (lf 3959775259) (lf 954868679756480570) (lf 3959775259) (lf 3959775259)) (node (lf 8265145767599913156766) (lf 138001058545686) (lf 8265145767599913156766) (lf 8265145767599913156766)) (node (lf 3293453) (lf 1071939182068809750) (lf 3293453) (lf 3293453))) (node (node (lf 33537051025429) (lf 8043744272225569259548) (lf 33537051025429) (lf 33537051025429)) (node (lf 98530627489893313900199942) (lf 119859653066816) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 1108013067185963174) (lf 138004682702958) (lf 1108013067185963174) (lf 1108013067185963174)) (node (lf 3293511) (lf 828755801064947750) (lf 3293511) (lf 3293511)))) (node (node (node (lf 1204359) (lf 3506559) (lf 1204359) (lf 1204359)) (node (lf 58827831877675) (lf 8633895976193365557292) (lf 58827831877675) (lf 58827831877675)) (node (lf 48933972254741) (lf 125359358771296) (lf 48933972254741) (lf 48933972254741)) (node (lf 1080995317913600174) (lf 1071931485487415304) (lf 1080995317913600174) (lf 1080995317913600174))) (node (node (lf 1187979) (lf 1026926274868150279) (lf 1187979) (lf 1187979)) (node (lf 132504104607889) (lf 1080963973643714614) (lf 132504104607889) (lf 132504104607889)) (node (lf 9150593986187843240136) (lf 137999045009434) (lf 9150593986187843240136) (lf 9150593986187843240136)) (node (lf 136904835801273) (lf 882786895388737556) (lf 136904835801273) (lf 136904835801273))) (node (node (lf 14295408773) (lf 8633850931400998748188) (lf 14295408773) (lf 14295408773)) (node (lf 483375) (lf 1080973869248479290) (lf 483375) (lf 483375)) (node (lf 1153045214564942040) (lf 1130525562596212762) (lf 1153045214564942040) (lf 1153045214564942040)) (node (lf 3293463) (lf 828755800259641370) (lf 3293463) (lf 3293463))) (node (node (lf 270367) (lf 819749693805658152) (lf 270367) (lf 270367)) (node (lf 119310502109321) (lf 9150548936441364922432) (lf 119310502109321) (lf 119310502109321)) (node (lf 1117020816129425608) (lf 5682227753418909384712) (lf 1117020816129425608) (lf 1117020816129425608)) (node (lf 3490133) (lf 1044953871946547238) (lf 3490133) (lf 3490133)))) (node (node (node (lf 4630683653) (lf 1008892087498440732) (lf 4630683653) (lf 4630683653)) (node (lf 59926672416811) (lf 7896071249239915102252) (lf 59926672416811) (lf 59926672416811)) (node (lf 52232775720983) (lf 8412679184486756958292) (lf 52232775720983) (lf 52232775720983)) (node (lf 9445818464107210014896) (lf 7231790286609372577804) (lf 9445818464107210014896) (lf 9445818464107210014896))) (node (node (lf 1140957193) (lf 15704612970) (lf 1140957193) (lf 1140957193)) (node (lf 12349489300) (lf 8633977046484216512566) (lf 12349489300) (lf 12349489300)) (node (lf 9224371956933029675210) (lf 1130514566271811592) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 2105565) (lf 1071984264596013076) (lf 2105565) (lf 2105565))) (node (node (lf 12416376969) (lf 1026906483658801180) (lf 12416376969) (lf 12416376969)) (node (lf 5033730115) (lf 1117009263874179130) (lf 5033730115) (lf 5033730115)) (node (lf 15504007363) (lf 101166210785318) (lf 15504007363) (lf 15504007363)) (node (lf 3309863) (lf 8191327230915257237530) (lf 3309863) (lf 3309863))) (node (node (lf 10625756950164884652048) (lf 475176) (lf 10625756950164884652048) (lf 10625756950164884652048)) (node (lf 981897982089117834) (lf 123158724870216) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 131407411765419) (lf 7231799291609604079624) (lf 131407411765419) (lf 131407411765419)) (node (lf 3490145) (lf 882802288686039088) (lf 3490145) (lf 3490145)))) (node (node (node (lf 1122439) (lf 1053936877918584843) (lf 1122439) (lf 1122439)) (node (lf 7449485359) (lf 123156845821996) (lf 7449485359) (lf 7449485359)) (node (lf 1108007568621101206) (lf 9150611997831264501844) (lf 1108007568621101206) (lf 1108007568621101206)) (node (lf 2056371) (lf 101164465258508) (lf 2056371) (lf 2056371))) (node (node (lf 1812111379) (lf 1008923973604081750) (lf 1812111379) (lf 1812111379)) (node (lf 1107986675685179542) (lf 8043744286519220420662) (lf 1107986675685179542) (lf 1107986675685179542)) (node (lf 15101304989) (lf 1130485979774369812) (lf 15101304989) (lf 15101304989)) (node (lf 3252619) (lf 828759098526138390) (lf 3252619) (lf 3252619))) (node (node (lf 50031738707987) (lf 109961632350236) (lf 50031738707987) (lf 50031738707987)) (node (lf 125908377182403) (lf 1117018059967332410) (lf 125908377182403) (lf 125908377182403)) (node (lf 1062977070778040516) (lf 138004279935018) (lf 1062977070778040516) (lf 1062977070778040516)) (node (lf 3211583) (lf 118759604551712) (lf 3211583) (lf 3211583))) (node (node (lf 15235080355) (lf 14227767336) (lf 15235080355) (lf 15235080355)) (node (lf 14966972619) (lf 8265123239698251857992) (lf 14966972619) (lf 14966972619)) (node (lf 15906726117) (lf 127552475889672) (lf 15906726117) (lf 15906726117)) (node (lf 3244399) (lf 15570763846) (lf 3244399) (lf 3244399))))) (node (node (node (node (lf 155659) (lf 3219847) (lf 1071967769371164742) (lf 155659)) (node (lf 127005875298467) (lf 1035951066443415592) (lf 127005875298467) (lf 127005875298467)) (node (lf 14430150867) (lf 123159664394326) (lf 14430150867) (lf 14430150867)) (node (lf 7449927727) (lf 999900281473581064) (lf 7449927727) (lf 7449927727))) (node (node (lf 80999653353768227677749252) (lf 126453166161978) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 62126769446957) (lf 8634112148975479734316) (lf 62126769446957) (lf 62126769446957)) (node (lf 136903762043081) (lf 8855491117547673960538) (lf 136903762043081) (lf 136903762043081)) (node (lf 16712130775) (lf 127552744636428) (lf 16712130775) (lf 16712130775))) (node (node (lf 10537312403) (lf 1026906483658653724) (lf 10537312403) (lf 10537312403)) (node (lf 4094124061) (lf 1026926274868150330) (lf 4094124061) (lf 4094124061)) (node (lf 1004422578034032798) (lf 1130525562327777302) (lf 1004422578034032798) (lf 1004422578034032798)) (node (lf 3244303) (lf 1044953870872805398) (lf 3244303) (lf 3244303))) (node (node (lf 85837127663781805736280084) (lf 8265123215508996046876) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 1646665) (lf 128655746220096) (lf 1646665) (lf 1646665)) (node (lf 136904835916005) (lf 138002265882694) (lf 136904835916005) (lf 136904835916005)) (node (lf 3244363) (lf 101166210400294) (lf 3244363) (lf 3244363)))) (node (node (node (lf 1335435) (lf 105562176487435) (lf 1335435) (lf 1335435)) (node (lf 90068884532267569981440010) (lf 11543199788) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 119311307530437) (lf 136354475212896) (lf 119311307530437) (lf 119311307530437)) (node (lf 7584211053) (lf 8191327221019652587528) (lf 7584211053) (lf 7584211053))) (node (node (lf 1695889) (lf 963880280480464968) (lf 1695889) (lf 1695889)) (node (lf 1080969475564880016) (lf 7822284278442500816950) (lf 1080969475564880016) (lf 1080969475564880016)) (node (lf 52232909905995) (lf 138003608412254) (lf 52232909905995) (lf 52232909905995)) (node (lf 1121531562716496056) (lf 1044926382947483668) (lf 1121531562716496056) (lf 1121531562716496056))) (node (node (lf 10256777044239291965446) (lf 7084369465202851627036) (lf 10256777044239291965446) (lf 10256777044239291965446)) (node (lf 11732417493144888000542) (lf 14630469690) (lf 11732417493144888000542) (lf 11732417493144888000542)) (node (lf 1859683) (lf 138000118136864) (lf 1859683) (lf 1859683)) (node (lf 3244315) (lf 8781415875692177211418) (lf 3244315) (lf 3244315))) (node (node (lf 6375596059) (lf 981879282806915112) (lf 6375596059) (lf 6375596059)) (node (lf 118760746287240) (lf 8634058116775067467840) (lf 118760746287240) (lf 118760746287240)) (node (lf 61030211084363) (lf 5534689829625983565832) (lf 61030211084363) (lf 61030211084363)) (node (lf 3178841) (lf 1071957877793341482) (lf 3178841) (lf 3178841)))) (node (node (node (lf 13221568645) (lf 105557411561479) (lf 13221568645) (lf 13221568645)) (node (lf 11068532865973856059404) (lf 8486367059599694495788) (lf 11068532865973856059404) (lf 11068532865973856059404)) (node (lf 65426780905495) (lf 8265123246295321624660) (lf 65426780905495) (lf 65426780905495)) (node (lf 1153054011597586608) (lf 8191020978444014092300) (lf 1153054011597586608) (lf 1153054011597586608))) (node (node (lf 2214731785) (lf 16644104312) (lf 2214731785) (lf 2214731785)) (node (lf 7986405415) (lf 119858981978166) (lf 7986405415) (lf 7986405415)) (node (lf 9224371956382669815962) (lf 1130534357481406472) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 974943) (lf 1044919786011836438) (lf 974943) (lf 974943))) (node (node (lf 14563844233) (lf 1116978477548388380) (lf 14563844233) (lf 14563844233)) (node (lf 14161584323) (lf 1080981565829988410) (lf 14161584323) (lf 14161584323)) (node (lf 1876069) (lf 1130514568285077542) (lf 1876069) (lf 1876069)) (node (lf 3162411) (lf 101166210138144) (lf 3162411) (lf 3162411))) (node (node (lf 10625756967207516209168) (lf 900825483422728232) (lf 10625756967207516209168) (lf 10625756967207516209168)) (node (lf 8634058124478159274122) (lf 7896161336625625464904) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 9224444023324234301610) (lf 1044917586049024008) (lf 9224444023324234301610) (lf 9224444023324234301610)) (node (lf 3424613) (lf 127555160555568) (lf 3424613) (lf 3424613)))) (node (node (node (lf 9740061023700435124228) (lf 12214255627) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 385063) (lf 131952938975276) (lf 385063) (lf 385063)) (node (lf 48934106603593) (lf 8265123247394833252438) (lf 48934106603593) (lf 48934106603593)) (node (lf 1126035161941164210) (lf 828753600296828940) (lf 1126035161941164210) (lf 1126035161941164210))) (node (node (lf 5570256915) (lf 1008926172627337306) (lf 5570256915) (lf 5570256915)) (node (lf 16711622839) (lf 8486484158687564480566) (lf 16711622839) (lf 16711622839)) (node (lf 53332690034775) (lf 1130496974890811412) (lf 53332690034775) (lf 53332690034775)) (node (lf 3482023) (lf 1044931880639922198) (lf 3482023) (lf 3482023))) (node (node (lf 85232590957989897410068490) (lf 119857237147676) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 125908377182341) (lf 109964048269376) (lf 125908377182341) (lf 125908377182341)) (node (lf 13208400242012121219142) (lf 138000521019440) (lf 13208400242012121219142) (lf 13208400242012121219142)) (node (lf 3350935) (lf 107756837699616) (lf 3350935) (lf 3350935))) (node (node (lf 15369347235) (lf 15704342568) (lf 15369347235) (lf 15369347235)) (node (lf 6510207049) (lf 8486529204579442917448) (lf 6510207049) (lf 6510207049)) (node (lf 15906676909) (lf 747672309632122888) (lf 15906676909) (lf 15906676909)) (node (lf 3408241) (lf 999917876880851032) (lf 3408241) (lf 3408241))))) (node (node (node (node (lf 548883) (lf 3441021) (lf 127558247759942) (lf 548883)) (node (lf 1035927981531652230) (lf 1117024657037197352) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 14698602707) (lf 131955757547606) (lf 14698602707) (lf 14698602707)) (node (lf 132507192090799) (lf 7969876220142187741192) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 6346382602072256233604) (lf 900825487650652224) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 91882494582086001678942224) (lf 12214288438) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (node (lf 15101272277) (lf 8634112177562782056544) (lf 15101272277) (lf 15101272277)) (node (lf 16577650871) (lf 6493929535256949604372) (lf 16577650871) (lf 16577650871))) (node (node (lf 1286293) (lf 7379472334386467536924) (lf 1286293) (lf 1286293)) (node (lf 4362559543) (lf 1116998268757737530) (lf 4362559543) (lf 4362559543)) (node (lf 53332690018337) (lf 1130494776270176282) (lf 53332690018337) (lf 53332690018337)) (node (lf 3178773) (lf 792718200034033690) (lf 3178773) (lf 3178773))) (node (node (lf 86321998758028) (lf 8855419025868775440412) (lf 86321998758028) (lf 86321998758028)) (node (lf 5973286983) (lf 8043735284817523802176) (lf 5973286983) (lf 5973286983)) (node (lf 136904835915977) (lf 138004682096710) (lf 136904835915977) (lf 136904835915977)) (node (lf 3211601) (lf 127555698212902) (lf 3211601) (lf 3211601)))) (node (node (node (lf 1597603) (lf 819740903148535836) (lf 1597603) (lf 1597603)) (node (lf 783720904639398026) (lf 1026915279751823404) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 121510330671253) (lf 136354743648356) (lf 121510330671253) (lf 121510330671253)) (node (lf 132507192107241) (lf 8781650052977196253192) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 1302663) (lf 14228217940) (lf 1302663) (lf 1302663)) (node (lf 1499315) (lf 8412580088802280210486) (lf 1499315) (lf 1499315)) (node (lf 12765570287955625000986) (lf 1130488177992351752) (lf 12765570287955625000986) (lf 12765570287955625000986)) (node (lf 893021) (lf 101165002440724) (lf 893021) (lf 893021))) (node (node (lf 12282224791) (lf 8043600157037493141532) (lf 12282224791) (lf 12282224791)) (node (lf 141300197695665) (lf 15704342586) (lf 141300197695665) (lf 141300197695665)) (node (lf 7181492323) (lf 16844898336) (lf 7181492323) (lf 7181492323)) (node (lf 3211553) (lf 909828290133966874) (lf 3211553) (lf 3211553))) (node (node (lf 10671579287) (lf 100059450884136) (lf 10671579287) (lf 10671579287)) (node (lf 1663051) (lf 9150593972437638709312) (lf 1663051) (lf 1663051)) (node (lf 61030076604459) (lf 828743704423596040) (lf 61030076604459) (lf 61030076604459)) (node (lf 3391835) (lf 7969903260431649685546) (lf 3391835) (lf 3391835)))) (node (node (node (lf 1220741) (lf 125351036780555) (lf 1220741) (lf 1220741)) (node (lf 11611234445) (lf 109962706092076) (lf 11611234445) (lf 11611234445)) (node (lf 122610110882003) (lf 8855419056655101018196) (lf 122610110882003) (lf 122610110882003)) (node (lf 811059) (lf 675616914617319436) (lf 811059) (lf 811059))) (node (node (lf 270353) (lf 963886877818667092) (lf 270353) (lf 270353)) (node (lf 135802102669479) (lf 128655075131446) (lf 135802102669479) (lf 135802102669479)) (node (lf 6241869853) (lf 137998104789004) (lf 6241869853) (lf 6241869853)) (node (lf 17249018081) (lf 972859988789952534) (lf 17249018081) (lf 17249018081))) (node (node (lf 118757323341960) (lf 7896071240443822080028) (lf 118757323341960) (lf 118757323341960)) (node (lf 1017928978064244931) (lf 1035947767908483130) (lf 1017928978064244931) (lf 1017928978064244931)) (node (lf 1603345245797105732) (lf 1130534359494672422) (lf 1603345245797105732) (lf 1603345245797105732)) (node (lf 3309867) (lf 101166881308704) (lf 3309867) (lf 3309867))) (node (node (lf 6644097059) (lf 1008911876090232872) (lf 6644097059) (lf 6644097059)) (node (lf 778319) (lf 8855392028460266979400) (lf 778319) (lf 778319)) (node (lf 7584194667) (lf 693629114103578632) (lf 7584194667) (lf 7584194667)) (node (lf 3457383) (lf 8781623053369664536624) (lf 3457383) (lf 3457383)))) (node (node (node (lf 13490069641) (lf 1035927978913873974) (lf 13490069641) (lf 13490069641)) (node (lf 11879702695) (lf 8412670155297269645356) (lf 11879702695) (lf 11879702695)) (node (lf 66526426882121) (lf 8412724221582542372950) (lf 66526426882121) (lf 66526426882121)) (node (lf 2023543) (lf 765688907164893196) (lf 2023543) (lf 2023543))) (node (node (lf 14161191059) (lf 1026943867054456843) (lf 14161191059) (lf 14161191059)) (node (lf 1581241) (lf 8412724203990356328502) (lf 1581241) (lf 1581241)) (node (lf 6510338127) (lf 1130522263658627092) (lf 6510338127) (lf 6510338127)) (node (lf 3227913) (lf 127555698081814) (lf 3227913) (lf 3227913))) (node (node (lf 8043492070650799079562) (lf 128653330300956) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 8412670170696942895236) (lf 8265042170506912530496) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 128108608643239) (lf 138004279984176) (lf 128108608643239) (lf 128108608643239)) (node (lf 3547567) (lf 15569829920) (lf 3547567) (lf 3547567))) (node (node (lf 1876101) (lf 981901273039798312) (lf 1876101) (lf 1876101)) (node (lf 7583899665) (lf 9150620998433449492552) (lf 7583899665) (lf 7583899665)) (node (lf 62129856929871) (lf 1044926382142177288) (lf 62129856929871) (lf 62129856929871)) (node (lf 3359091) (lf 1071978769453793374) (lf 3359091) (lf 3359091))))) (node (node (node (node (lf 1138821) (lf 3359103) (lf 8781623067663315697738) (lf 1138821)) (node (lf 162730472685576) (lf 100067101294636) (lf 162730472685576) (lf 162730472685576)) (node (lf 14698569875) (lf 126458467762266) (lf 14698569875) (lf 14698569875)) (node (lf 131407411994799) (lf 909801896486158344) (lf 131407411994799) (lf 131407411994799))) (node (node (lf 253969) (lf 12886007872) (lf 253969) (lf 253969)) (node (lf 132503030849709) (lf 1008906378532044854) (lf 132503030849709) (lf 132503030849709)) (node (lf 136904298930377) (lf 9150639029324633423974) (lf 136904298930377) (lf 136904298930377)) (node (lf 206716307161204) (lf 7231817312605183361044) (lf 206716307161204) (lf 206716307161204))) (node (node (lf 1745045) (lf 8043555121041219354652) (lf 1745045) (lf 1745045)) (node (lf 532535) (lf 981894675969933370) (lf 532535) (lf 532535)) (node (lf 123710025212121) (lf 1130511268944838682) (lf 123710025212121) (lf 123710025212121)) (node (lf 3162391) (lf 972862187813208090) (lf 3162391) (lf 3162391))) (node (node (lf 120956816359564) (lf 8486529180390187106332) (lf 120956816359564) (lf 120956816359564)) (node (lf 4899512329) (lf 8043744292016778559552) (lf 4899512329) (lf 4899512329)) (node (lf 136905372803273) (lf 1130534361910591562) (lf 136905372803273) (lf 136905372803273)) (node (lf 3342673) (lf 972868784883286054) (lf 3342673) (lf 3342673)))) (node (node (node (lf 1409359877) (lf 10470121500) (lf 1409359877) (lf 1409359877)) (node (lf 1053937981793255562) (lf 1116987273641410604) (lf 1053937981793255562) (lf 1053937981793255562)) (node (lf 990909030104334484) (lf 131957099724906) (lf 990909030104334484) (lf 990909030104334484)) (node (lf 141303419363505) (lf 6124985642184786214924) (lf 141303419363505) (lf 141303419363505))) (node (node (lf 1695903) (lf 15033524320) (lf 1695903) (lf 1695903)) (node (lf 12282388627) (lf 109963377180726) (lf 12282388627) (lf 12282388627)) (node (lf 121510733373595) (lf 1130500272620437512) (lf 121510733373595) (lf 121510733373595)) (node (lf 2105595) (lf 972858889278636052) (lf 2105595) (lf 2105595))) (node (node (lf 7896026205551422750854) (lf 10469457948) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 17181450416) (lf 981901273039798330) (lf 17181450416) (lf 17181450416)) (node (lf 15772459235) (lf 16846225440) (lf 15772459235) (lf 15772459235)) (node (lf 3162407) (lf 882790194058133530) (lf 3162407) (lf 3162407))) (node (node (lf 53328528793629) (lf 981884780365135912) (lf 53328528793629) (lf 53328528793629)) (node (lf 12175328513094792527882) (lf 8855473088855513284672) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 13355938164705535279146) (lf 8191020976244990836744) (lf 13355938164705535279146) (lf 13355938164705535279146)) (node (lf 3162463) (lf 972878686393663536) (lf 3162463) (lf 3162463)))) (node (node (node (lf 73735) (lf 94567328596012) (lf 73735) (lf 73735)) (node (lf 1433647) (lf 8633977040986658373676) (lf 1433647) (lf 1433647)) (node (lf 1108007568621101266) (lf 8855446078252865290324) (lf 1108007568621101266) (lf 1108007568621101266)) (node (lf 2023635) (lf 7231817308207136849932) (lf 2023635) (lf 2023635))) (node (node (lf 11879456905) (lf 1026937272601968724) (lf 11879456905) (lf 11879456905)) (node (lf 828762948696850582) (lf 8265096208204882935862) (lf 828762948696850582) (lf 828762948696850582)) (node (lf 15101305051) (lf 137998105100300) (lf 15101305051) (lf 15101305051)) (node (lf 17248821441) (lf 747680006213517334) (lf 17248821441) (lf 17248821441))) (node (node (lf 118759605043336) (lf 8486367050803601473564) (lf 118759605043336) (lf 118759605043336)) (node (lf 11953940559313576148996) (lf 1026943867054456890) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 130307766132933) (lf 138000118366250) (lf 130307766132933) (lf 130307766132933)) (node (lf 3359031) (lf 999895880608120864) (lf 3359031) (lf 3359031))) (node (node (lf 1466531) (lf 1116998268757737512) (lf 1466531) (lf 1466531)) (node (lf 7449731147) (lf 8412679177889687191624) (lf 7449731147) (lf 7449731147)) (node (lf 7584194605) (lf 101164196823048) (lf 7584194605) (lf 7584194605)) (node (lf 3457387) (lf 972885284000301124) (lf 3457387) (lf 3457387)))) (node (node (node (lf 221195) (lf 475143) (lf 221195) (lf 221195)) (node (lf 16040452263) (lf 8265105209906579554348) (lf 16040452263) (lf 16040452263)) (node (lf 66526963769417) (lf 9150611998930776129622) (lf 66526963769417) (lf 66526963769417)) (node (lf 8121147447) (lf 909828289194442764) (lf 8121147447) (lf 8121147447))) (node (node (lf 12013756563) (lf 1053967664244621323) (lf 12013756563) (lf 12013756563)) (node (lf 4094124075) (lf 8634112154473037873206) (lf 4094124075) (lf 4094124075)) (node (lf 123710025195735) (lf 137998775877654) (lf 123710025195735) (lf 123710025195735)) (node (lf 3178765) (lf 8781532967083465801750) (lf 3178765) (lf 3178765))) (node (node (lf 1286173) (lf 8043735265026314502172) (lf 1286173) (lf 1286173)) (node (lf 47834058006599) (lf 8855337980866691924032) (lf 47834058006599) (lf 47834058006599)) (node (lf 135805726941351) (lf 138003608961118) (lf 135805726941351) (lf 135805726941351)) (node (lf 3162439) (lf 127557845057568) (lf 3162439) (lf 3162439))) (node (node (lf 56628003282983) (lf 1117009263874179112) (lf 56628003282983) (lf 56628003282983)) (node (lf 12396716473472877395984) (lf 119860995244116) (lf 12396716473472877395984) (lf 12396716473472877395984)) (node (lf 7584211023) (lf 828759097586614280) (lf 7584211023) (lf 7584211023)) (node (lf 3375481) (lf 999906875724578884) (lf 3375481) (lf 3375481)))))) (node (node (node (node (node (lf 286725) (lf 3506553) (lf 972888576092618822) (lf 286725)) (node (lf 88859811120685952419553286) (lf 1035947767908483112) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 5704933395) (lf 131955623329876) (lf 5704933395) (lf 5704933395)) (node (lf 7449960527) (lf 101164197134344) (lf 7449960527) (lf 7449960527))) (node (node (lf 1400971) (lf 123151745236999) (lf 1400971) (lf 1400971)) (node (lf 62126769446959) (lf 8634058105779951190060) (lf 62126769446959) (lf 62126769446959)) (node (lf 123709622509769) (lf 8855446081551400173658) (lf 123709622509769) (lf 123709622509769)) (node (lf 7986798647) (lf 882782497476739084) (lf 7986798647) (lf 7986798647))) (node (node (lf 10182981046450943836164) (lf 10469310492) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 11584825526706189451290) (lf 963875879145439290) (lf 11584825526706189451290) (lf 11584825526706189451290)) (node (lf 1008928926708973726) (lf 137998776188950) (lf 1008928926708973726) (lf 1008928926708973726)) (node (lf 3326221) (lf 7969903249436533407766) (lf 3326221) (lf 3326221))) (node (node (lf 18143888187405) (lf 8265105201110486532124) (lf 18143888187405) (lf 18143888187405)) (node (lf 98531217785703672605851654) (lf 123158187999296) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 1108016365787996326) (lf 1130514570298343492) (lf 1108016365787996326) (lf 1108016365787996326)) (node (lf 3342663) (lf 1044928583178731558) (lf 3342663) (lf 3342663)))) (node (node (node (lf 1335431) (lf 85770966892555) (lf 1335431) (lf 1335431)) (node (lf 90067113590792198824411146) (lf 8855256905078282829868) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 102762974726248130400632900) (lf 126458870415456) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 1080995317645164718) (lf 7969903241739952013320) (lf 1080995317645164718) (lf 1080995317645164718))) (node (node (lf 1187975) (lf 13422362631) (lf 1187975) (lf 1187975)) (node (lf 864788446912544912) (lf 1116992771199549494) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 1794139) (lf 138000118751274) (lf 1794139) (lf 1794139)) (node (lf 1153058410315186392) (lf 81368558338068) (lf 1153058410315186392) (lf 1153058410315186392))) (node (node (lf 1237015) (lf 8855211860285916020764) (lf 1237015) (lf 1237015)) (node (lf 483359) (lf 1117002666804314170) (lf 483359) (lf 483359)) (node (lf 140752589668572) (lf 138004279803930) (lf 140752589668572) (lf 140752589668572)) (node (lf 3326231) (lf 765696603746287642) (lf 3326231) (lf 3326231))) (node (node (lf 6375612447) (lf 94561892663336) (lf 6375612447) (lf 6375612447)) (node (lf 128106595131529) (lf 8265123235300205346880) (lf 128106595131529) (lf 128106595131529)) (node (lf 1117024664621465800) (lf 630578716770140168) (lf 1117024664621465800) (lf 1117024664621465800)) (node (lf 3359063) (lf 101166478835754) (lf 3359063) (lf 3359063)))) (node (node (node (lf 9463472261) (lf 1026906486276390940) (lf 9463472261) (lf 9463472261)) (node (lf 59926672416781) (lf 8043645201829859950636) (lf 59926672416781) (lf 59926672416781)) (node (lf 48934106488855) (lf 8634040113371674230868) (lf 48934106488855) (lf 48934106488855)) (node (lf 1085498367919587504) (lf 666609715362562060) (lf 1085498367919587504) (lf 1085498367919587504))) (node (node (lf 2214731789) (lf 16107044871) (lf 2214731789) (lf 2214731789)) (node (lf 1499191) (lf 9150485880549023481910) (lf 1499191) (lf 1499191)) (node (lf 9224371956933029675162) (lf 1130522262853320712) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 1941725) (lf 693636808134836246) (lf 1941725) (lf 1941725))) (node (node (lf 14563860617) (lf 1035913683047759900) (lf 14563860617) (lf 14563860617)) (node (lf 5033746499) (lf 981902372551442490) (lf 5033746499) (lf 5033746499)) (node (lf 15504007331) (lf 138001058676774) (lf 15504007331) (lf 15504007331)) (node (lf 3326247) (lf 1044953871141240858) (lf 3326247) (lf 3326247))) (node (node (lf 10625756967207516225564) (lf 119852807700520) (lf 10625756967207516225564) (lf 10625756967207516225564)) (node (lf 1053955576127045770) (lf 126457259802696) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 129207851638955) (lf 675614715594063880) (lf 129207851638955) (lf 129207851638955)) (node (lf 3514795) (lf 8191237171017337569328) (lf 3514795) (lf 3514795)))) (node (node (node (lf 1237127) (lf 100064618299446) (lf 1237127) (lf 1237127)) (node (lf 3154468903) (lf 125355869110316) (lf 3154468903) (lf 3154468903)) (node (lf 1108007568553951382) (lf 8634112170965712289876) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 1859795) (lf 882782497342226444) (lf 1859795) (lf 1859795))) (node (node (lf 1812127763) (lf 1026938369496236043) (lf 1812127763) (lf 1812127763)) (node (lf 1107986125593821334) (lf 9150548930943806783542) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 14832803997) (lf 1130488178797658132) (lf 14832803997) (lf 14832803997)) (node (lf 3285391) (lf 792716002487304214) (lf 3285391) (lf 3285391))) (node (node (lf 85231410240267290920763402) (lf 8633977032190565351452) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 125908377215173) (lf 1053968763756265530) (lf 125908377215173) (lf 125908377215173)) (node (lf 1892455) (lf 1130534359763107882) (lf 1892455) (lf 1892455)) (node (lf 3244351) (lf 122058139484192) (lf 3244351) (lf 3244351))) (node (node (lf 12013887651) (lf 14630469672) (lf 12013887651) (lf 12013887651)) (node (lf 16040714443) (lf 8634058121173113978952) (lf 16040714443) (lf 16040714443)) (node (lf 15906726061) (lf 6494001586253917896712) (lf 15906726061) (lf 15906726061)) (node (lf 3285391) (lf 130854232637510) (lf 3285391) (lf 3285391))))) (node (node (node (node (lf 286731) (lf 3375485) (lf 999917870841004102) (lf 286731)) (node (lf 819750800901554310) (lf 1117015860944044072) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 14698586323) (lf 125358687682646) (lf 14698586323) (lf 14698586323)) (node (lf 110620845065368920025317422) (lf 127555697967112) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 9887580933094851559428) (lf 128649974464519) (lf 9887580933094851559428) (lf 9887580933094851559428)) (node (lf 62126769446953) (lf 9150666019036560490540) (lf 62126769446953) (lf 62126769446953)) (node (lf 14564384969) (lf 9150639022727563657306) (lf 14564384969) (lf 14564384969)) (node (lf 16712130743) (lf 8191327223218675843084) (lf 16712130743) (lf 16712130743))) (node (node (lf 117108525670547) (lf 6715389547731715719196) (lf 117108525670547) (lf 117108525670547)) (node (lf 4362575917) (lf 1035933474257109050) (lf 4362575917) (lf 4362575917)) (node (lf 1843297) (lf 138004279771158) (lf 1843297) (lf 1843297)) (node (lf 3260687) (lf 8781623039076013375510) (lf 3260687) (lf 3260687))) (node (node (lf 85837127663781805736230924) (lf 8412697168098940895260) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 4899528773) (lf 131954281152576) (lf 4899528773) (lf 4899528773)) (node (lf 128108608659657) (lf 138003205521478) (lf 128108608659657) (lf 128108608659657)) (node (lf 3293515) (lf 909828290939273254) (lf 3293515) (lf 3293515)))) (node (node (node (lf 1597579) (lf 109960223064075) (lf 1597579) (lf 1597579)) (node (lf 129204361732267) (lf 954857684640153644) (lf 129204361732267) (lf 129204361732267)) (node (lf 117112149942421) (lf 126459138850916) (lf 117112149942421) (lf 117112149942421)) (node (lf 62129856946225) (lf 1044953869933281288) (lf 62129856946225) (lf 62129856946225))) (node (node (lf 1302667) (lf 1008916276754251848) (lf 1302667) (lf 1302667)) (node (lf 1080969475564863632) (lf 7896071254737473241142) (lf 1080969475564863632) (lf 1080969475564863632)) (node (lf 52232909840411) (lf 1130480481410842632) (lf 52232909840411) (lf 52232909840411)) (node (lf 1153058409375531192) (lf 1044928581970771988) (lf 1153058409375531192) (lf 1153058409375531192))) (node (node (lf 84023517546408279781031942) (lf 7379517370382741323804) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 1581121) (lf 15033172026) (lf 1581121) (lf 1581121)) (node (lf 6913040483) (lf 138000520839200) (lf 6913040483) (lf 6913040483)) (node (lf 3277083) (lf 792718201510559770) (lf 3277083) (lf 3277083))) (node (node (lf 253975) (lf 1008900880973791272) (lf 253975) (lf 253975)) (node (lf 127556839309448) (lf 8855419045659984740416) (lf 127556839309448) (lf 127556839309448)) (node (lf 61030211084331) (lf 5682263782215928414216) (lf 61030211084331) (lf 61030211084331)) (node (lf 3227993) (lf 972870983906541610) (lf 3227993) (lf 3227993)))) (node (node (node (lf 10000375941) (lf 109960223064104) (lf 10000375941) (lf 10000375941)) (node (lf 11068532865974057410572) (lf 8633941012189639344172) (lf 11068532865974057410572) (lf 11068532865974057410572)) (node (lf 103367511432038939215151174) (lf 8412697198885266473044) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 974947) (lf 1044916486805815308) (lf 974947) (lf 974947))) (node (node (lf 3288473609) (lf 16643981323) (lf 3288473609) (lf 3288473609)) (node (lf 11437512780695877238806) (lf 123157516910646) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 1810525) (lf 1130484879725854732) (lf 1810525) (lf 1810525)) (node (lf 909407) (lf 8781343815899115896854) (lf 909407) (lf 909407))) (node (node (lf 14564139157) (lf 7379562406379015110684) (lf 14564139157) (lf 14564139157)) (node (lf 15235326147) (lf 1117010363385823290) (lf 15235326147) (lf 15235326147)) (node (lf 13134604257418382426180) (lf 1130522264866586662) (lf 13134604257418382426180) (lf 13134604257418382426180)) (node (lf 3195179) (lf 91264163037216) (lf 3195179) (lf 3195179))) (node (node (lf 1335331) (lf 12885426216) (lf 1335331) (lf 1335331)) (node (lf 1695823) (lf 8265096218100487585864) (lf 1695823) (lf 1695823)) (node (lf 9224435015574619766954) (lf 693629111553441800) (lf 9224435015574619766954) (lf 9224435015574619766954)) (node (lf 3457381) (lf 1071953475719970864) (lf 3457381) (lf 3457381)))) (node (node (node (lf 9740205138888510980100) (lf 12214951990) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 7449468967) (lf 136350985551916) (lf 7449468967) (lf 7449468967)) (node (lf 66526426882133) (lf 8412697199984778100822) (lf 66526426882133) (lf 66526426882133)) (node (lf 991349) (lf 7231871351402665394188) (lf 991349) (lf 991349))) (node (node (lf 10134659219) (lf 1026940568519524363) (lf 10134659219) (lf 10134659219)) (node (lf 12953526455) (lf 8634058111277509328950) (lf 12953526455) (lf 12953526455)) (node (lf 6510338139) (lf 1130500273425743892) (lf 6510338139) (lf 6510338139)) (node (lf 3514795) (lf 8781442895090918227990) (lf 3514795) (lf 3514795))) (node (node (lf 120407194837147) (lf 123155772080156) (lf 120407194837147) (lf 120407194837147)) (node (lf 1026937276696404162) (lf 7822320312737077985344) (lf 1026937276696404162) (lf 1026937276696404162)) (node (lf 13208400242012121219110) (lf 1130514568956166192) (lf 13208400242012121219110) (lf 13208400242012121219110)) (node (lf 3408193) (lf 111055641034784) (lf 3408193) (lf 3408193))) (node (node (lf 1876131) (lf 16107044904) (lf 1876131) (lf 1876131)) (node (lf 7584096335) (lf 9150611991234194735176) (lf 7584096335) (lf 7584096335)) (node (lf 1957999) (lf 7453232278088559411208) (lf 1957999) (lf 1957999)) (node (lf 3441009) (lf 127557845844056) (lf 3441009) (lf 3441009))))) (node (node (node (node (lf 548899) (lf 3473789) (lf 1071978764487606342) (lf 548899)) (node (lf 8486322024707295297670) (lf 819749694074175532) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 14430134467) (lf 136353804124246) (lf 14430134467) (lf 14430134467)) (node (lf 132507192058063) (lf 8191237149027105013768) (lf 132507192058063) (lf 132507192058063))) (node (node (lf 702640716170477700) (lf 900825483422728203) (lf 702640716170477700) (lf 702640716170477700)) (node (lf 91882494649641645491191824) (lf 954863182198292534) (lf 91882494649641645491191824) (lf 91882494649641645491191824)) (node (lf 136903762026697) (lf 8855491120846208843872) (lf 136903762026697) (lf 136903762026697)) (node (lf 1117028512710705334) (lf 7969669061156398088212) (lf 1117028512710705334) (lf 1117028512710705334))) (node (node (lf 14295474325) (lf 94568469331996) (lf 14295474325) (lf 14295474325)) (node (lf 4362559535) (lf 13422362682) (lf 4362559535) (lf 4362559535)) (node (lf 6510338081) (lf 1130496975293464602) (lf 6510338081) (lf 6510338081)) (node (lf 3195157) (lf 101165404782618) (lf 3195157) (lf 3195157))) (node (node (lf 120956816408724) (lf 9150566931048665137180) (lf 120956816408724) (lf 120956816408724)) (node (lf 4899528713) (lf 8265096213702441074752) (lf 4899528713) (lf 4899528713)) (node (lf 136905372803301) (lf 1130522267282505802) (lf 136905372803301) (lf 136905372803301)) (node (lf 3244369) (lf 1071957877524906022) (lf 3244369) (lf 3244369)))) (node (node (node (lf 7158066364012550996100) (lf 85770967138332) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 8633859947400709554314) (lf 1035922479140782124) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 990910679573217476) (lf 128658296356966) (lf 990910679573217476) (lf 990910679573217476)) (node (lf 132507192107185) (lf 5534689831825006821388) (lf 132507192107185) (lf 132507192107185))) (node (node (lf 1433735) (lf 14362402902) (lf 1433735) (lf 1433735)) (node (lf 1466531) (lf 8486367065097252634678) (lf 1466531) (lf 1466531)) (node (lf 12765570287405265141786) (lf 137997836353544) (lf 12765570287405265141786) (lf 12765570287405265141786)) (node (lf 892989) (lf 972878684514615316) (lf 892989) (lf 892989))) (node (node (lf 14429708439) (lf 8412535038512355262492) (lf 14429708439) (lf 14429708439)) (node (lf 12953518256) (lf 16107044922) (lf 12953518256) (lf 12953518256)) (node (lf 6913024067) (lf 138002265882656) (lf 6913024067) (lf 6913024067)) (node (lf 3244321) (lf 972878684917268506) (lf 3244321) (lf 3244321))) (node (node (lf 14966579355) (lf 864791188308672552) (lf 14966579355) (lf 14966579355)) (node (lf 58829979639883) (lf 8855464081656258527296) (lf 58829979639883) (lf 58829979639883)) (node (lf 58830516477995) (lf 7231790284410349322248) (lf 58830516477995) (lf 58830516477995)) (node (lf 3440987) (lf 1044953872214982698) (lf 3440987) (lf 3440987)))) (node (node (node (lf 13221666949) (lf 131950455947304) (lf 13221666949) (lf 13221666949)) (node (lf 11879686285) (lf 7822320301741961707564) (lf 11879686285) (lf 11879686285)) (node (lf 135804653084887) (lf 9150566961834990714964) (lf 135804653084887) (lf 135804653084887)) (node (lf 13651122103079349665842) (lf 8781325796003048243212) (lf 13651122103079349665842) (lf 13651122103079349665842))) (node (node (lf 401425) (lf 1008922873824018516) (lf 401425) (lf 401425)) (node (lf 135802102669463) (lf 131953610063926) (lf 135802102669463) (lf 135802102669463)) (node (lf 6510321749) (lf 1130494775330652172) (lf 6510321749) (lf 6510321749)) (node (lf 17249018049) (lf 999881586956828694) (lf 17249018049) (lf 17249018049))) (node (node (lf 118759605059732) (lf 8043645193033766928412) (lf 118759605059732) (lf 118759605059732)) (node (lf 1613893) (lf 1053962166686400570) (lf 1613893) (lf 1613893)) (node (lf 1603345246266892356) (lf 1130500274902138922) (lf 1603345246266892356) (lf 1603345246266892356)) (node (lf 3391789) (lf 882802288551657504) (lf 3391789) (lf 3391789))) (node (node (lf 3422904355) (lf 1026926274868150312) (lf 3422904355) (lf 3422904355)) (node (lf 909391) (lf 9150539933640156676168) (lf 909391) (lf 909391)) (node (lf 7315742821) (lf 7969687068957837836296) (lf 7315742821) (lf 7315742821)) (node (lf 3359083) (lf 1071984266475061296) (lf 3359083) (lf 3359083)))) (node (node (node (lf 900799099506311300) (lf 105557411708939) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 16040468655) (lf 8855392013067104190508) (lf 16040468655) (lf 16040468655)) (node (lf 53332287332425) (lf 8634085150467459645526) (lf 53332287332425) (lf 53332287332425)) (node (lf 991351) (lf 7453250294686092181516) (lf 991351) (lf 991351))) (node (node (lf 10403111059) (lf 1035951068658057312) (lf 10403111059) (lf 10403111059)) (node (lf 16711688377) (lf 8486511180285328752694) (lf 16711688377) (lf 16711688377)) (node (lf 6510338079) (lf 1130525562193559572) (lf 6510338079) (lf 6510338079)) (node (lf 3260681) (lf 1071957876451164182) (lf 3260681) (lf 3260681))) (node (node (lf 981871590655615114) (lf 131951865233436) (lf 981871590655615114) (lf 981871590655615114)) (node (lf 1026937276495052932) (lf 8412616123096857378880) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 135805726957799) (lf 1130534360165761072) (lf 135805726957799) (lf 135805726957799)) (node (lf 3195205) (lf 130849266253856) (lf 3195205) (lf 3195205))) (node (node (lf 125355869618308) (lf 1008922871206674472) (lf 125355869618308) (lf 125355869618308)) (node (lf 1513262256589701136) (lf 8855491107652069310536) (lf 1513262256589701136) (lf 1513262256589701136)) (node (lf 62129856929839) (lf 8781397851398063046664) (lf 62129856929839) (lf 62129856929839)) (node (lf 3391859) (lf 130857454469230) (lf 3391859) (lf 3391859))))) (node (node (node (node (lf 1204357) (lf 3383707) (lf 1071984268219891786) (lf 1204357)) (node (lf 162730942472200) (lf 8043600165833586163756) (lf 162730942472200) (lf 162730942472200)) (node (lf 8043744303020015894674) (lf 128657491050586) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 1080995317913796814) (lf 972852292208869384) (lf 1080995317913796814) (lf 1080995317913796814))) (node (node (lf 647185) (lf 12885426187) (lf 647185) (lf 647185)) (node (lf 132504104607919) (lf 1026920777309962294) (lf 132504104607919) (lf 132504104607919)) (node (lf 15101272265) (lf 9150666050922397696102) (lf 15101272265) (lf 15101272265)) (node (lf 1693419988264583256) (lf 693635711173345300) (lf 1693419988264583256) (lf 1693419988264583256))) (node (node (lf 10537312389) (lf 8264916049926136627228) (lf 10537312389) (lf 10537312389)) (node (lf 532527) (lf 1026930672914726970) (lf 532527) (lf 532527)) (node (lf 141302345490649) (lf 137999044624410) (lf 141302345490649) (lf 141302345490649)) (node (lf 3211543) (lf 999883785980084250) (lf 3211543) (lf 3211543))) (node (node (lf 1302559) (lf 8634103132980131954716) (lf 1302559) (lf 1302559)) (node (lf 48933166948361) (lf 8265105220901695832128) (lf 48933166948361) (lf 48933166948361)) (node (lf 9150666052579048063176) (lf 138004280361054) (lf 9150666052579048063176) (lf 9150666052579048063176)) (node (lf 3375445) (lf 999890383050162214) (lf 3375445) (lf 3375445)))) (node (node (node (lf 4630585349) (lf 954848891969896476) (lf 4630585349) (lf 4630585349)) (node (lf 1417261) (lf 7379562415175108132908) (lf 1417261) (lf 1417261)) (node (lf 990910679573102740) (lf 136355146301546) (lf 990910679573102740) (lf 990910679573102740)) (node (lf 132507057856689) (lf 6272559594774731063308) (lf 132507057856689) (lf 132507057856689))) (node (node (lf 1695919) (lf 15301640199) (lf 1695919) (lf 1695919)) (node (lf 1515699) (lf 7822320307239519846454) (lf 1515699) (lf 1515699)) (node (lf 122610245066955) (lf 138001058430984) (lf 122610245066955) (lf 122610245066955)) (node (lf 2056429) (lf 999880487445512212) (lf 2056429) (lf 2056429))) (node (node (lf 10134659209) (lf 954848888547131420) (lf 10134659209) (lf 10134659209)) (node (lf 140750441873584) (lf 1008922871206674490) (lf 140750441873584) (lf 140750441873584)) (node (lf 15369789635) (lf 138004682096672) (lf 15369789635) (lf 15369789635)) (node (lf 3211559) (lf 972862187813519386) (lf 3211559) (lf 3211559))) (node (node (lf 53328528777233) (lf 1026920777309929512) (lf 53328528777233) (lf 53328528777233)) (node (lf 12175328519692063694858) (lf 8855491103254022799424) (lf 12175328519692063694858) (lf 12175328519692063694858)) (node (lf 131407546245347) (lf 1044916486537379848) (lf 131407546245347) (lf 131407546245347)) (node (lf 3277151) (lf 999900284157935664) (lf 3277151) (lf 3277151)))) (node (node (node (lf 188423) (lf 11543085067) (lf 188423) (lf 188423)) (node (lf 3288719403) (lf 116559775957036) (lf 3288719403) (lf 3288719403)) (node (lf 999917878962176150) (lf 9150593983432754987092) (lf 999917878962176150) (lf 999917878962176150)) (node (lf 2023603) (lf 693631313126834188) (lf 2023603) (lf 2023603))) (node (node (lf 96766755176584) (lf 1117009264881107028) (lf 96766755176584) (lf 96766755176584)) (node (lf 1107986675685277862) (lf 8486457137089800208438) (lf 1107986675685277862) (lf 1107986675685277862)) (node (lf 14832853205) (lf 1130514566540247052) (lf 14832853205) (lf 14832853205)) (node (lf 1157561459784024256) (lf 1044926383081701398) (lf 1157561459784024256) (lf 1157561459784024256))) (node (node (lf 1269787) (lf 8633941003393546321948) (lf 1269787) (lf 1269787)) (node (lf 97926681115941660810297348) (lf 1117015860944044090) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 15906709733) (lf 1130514568553513002) (lf 15906709733) (lf 15906709733)) (node (lf 3391803) (lf 127555160375328) (lf 3391803) (lf 3391803))) (node (node (lf 1859747) (lf 13422362664) (lf 1859747) (lf 1859747)) (node (lf 6375989319) (lf 8634040106774604464200) (lf 6375989319) (lf 6375989319)) (node (lf 7315693613) (lf 882780298318970888) (lf 7315693613) (lf 7315693613)) (node (lf 3342701) (lf 999906881764573252) (lf 3342701) (lf 3342701)))) (node (node (node (lf 352267) (lf 475147) (lf 352267) (lf 352267)) (node (lf 1071953480082866342) (lf 8855401020266358947884) (lf 1071953480082866342) (lf 1071953480082866342)) (node (lf 12691792317210438565960) (lf 9150639020528540401750) (lf 12691792317210438565960) (lf 12691792317210438565960)) (node (lf 974951) (lf 972878683977744396) (lf 974951) (lf 974951))) (node (node (lf 14161240211) (lf 1117018061242564708) (lf 14161240211) (lf 14161240211)) (node (lf 4094124059) (lf 8855473083357955145782) (lf 4094124059) (lf 4094124059)) (node (lf 123710025162959) (lf 1130494776001740822) (lf 123710025162959) (lf 123710025162959)) (node (lf 3195149) (lf 972859988790263830) (lf 3195149) (lf 3195149))) (node (node (lf 18143888236565) (lf 8265096193911231774748) (lf 18143888236565) (lf 18143888236565)) (node (lf 56630151028807) (lf 9150485886046581620800) (lf 56630151028807) (lf 56630151028807)) (node (lf 1108016365787996386) (lf 15570763893) (lf 1108016365787996386) (lf 1108016365787996386)) (node (lf 3211591) (lf 1071975465952673824) (lf 3211591) (lf 3211591))) (node (node (lf 56628540153895) (lf 981902372551442472) (lf 56628540153895) (lf 56628540153895)) (node (lf 1728595) (lf 123159530176596) (lf 1728595) (lf 1728595)) (node (lf 7584210991) (lf 7231916385199915925512) (lf 7584210991) (lf 7584210991)) (node (lf 3408249) (lf 127556502732868) (lf 3408249) (lf 3408249)))))) (node (node (node (node (node (lf 548869) (lf 3539321) (lf 999910174259494982) (lf 548869)) (node (lf 88859811120685952352403462) (lf 1080983764853276712) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 6107619411) (lf 136353669906516) (lf 6107619411) (lf 6107619411)) (node (lf 7449960495) (lf 909828288926007304) (lf 7449960495) (lf 7449960495))) (node (node (lf 1663115) (lf 125351036928011) (lf 1663115) (lf 1663115)) (node (lf 35737416605737) (lf 8855419034664868462636) (lf 35737416605737) (lf 35737416605737)) (node (lf 136904298930391) (lf 9150593986731289870426) (lf 136904298930391) (lf 136904298930391)) (node (lf 7986667575) (lf 972854491232124940) (lf 7986667575) (lf 7986667575))) (node (node (lf 1220755) (lf 981870486713860124) (lf 1220755) (lf 1220755)) (node (lf 4362575931) (lf 981890277923356730) (lf 4362575931) (lf 4362575931)) (node (lf 1008928926708908190) (lf 1130514567211335702) (lf 1008928926708908190) (lf 1008928926708908190)) (node (lf 3162383) (lf 1044946174291296278) (lf 3162383) (lf 3162383))) (node (node (lf 33537319477261) (lf 8412679153700431380508) (lf 33537319477261) (lf 33537319477261)) (node (lf 98531217821735768226848774) (lf 125357211287616) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 1108016365720846502) (lf 1130522266879852612) (lf 1108016365720846502) (lf 1108016365720846502)) (node (lf 3162443) (lf 828759099599880230) (lf 3162443) (lf 3162443)))) (node (node (node (lf 1597575) (lf 9060024331) (lf 1597575) (lf 1597575)) (node (lf 90068884478223274941366282) (lf 864785690750566444) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 102762974726248130400632852) (lf 128657893703776) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 1076488969238724782) (lf 8191264170624869285896) (lf 1076488969238724782) (lf 1076488969238724782))) (node (node (lf 1302673) (lf 13422362635) (lf 1302673) (lf 1302673)) (node (lf 1080969475564880044) (lf 7379562420672666271798) (lf 1080969475564880044) (lf 1080969475564880044)) (node (lf 52233044189259) (lf 138001863581764) (lf 52233044189259) (lf 52233044189259)) (node (lf 1153058410315186360) (lf 972858889278324756) (lf 1153058410315186360) (lf 1153058410315186360))) (node (node (lf 10256632915856606773254) (lf 9150359765465805717532) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 450607) (lf 14227767354) (lf 450607) (lf 450607)) (node (lf 140752589668568) (lf 1130534358689366042) (lf 140752589668568) (lf 140752589668568)) (node (lf 3162395) (lf 8191120065332397817882) (lf 3162395) (lf 3162395))) (node (node (lf 2080595991) (lf 864785690750451752) (lf 2080595991) (lf 2080595991)) (node (lf 128107668906121) (lf 8412697187890150195264) (lf 128107668906121) (lf 128107668906121)) (node (lf 1117024664621449416) (lf 7231754255613330292744) (lf 1117024664621449416) (lf 1117024664621449416)) (node (lf 3424599) (lf 999900283755282474) (lf 3424599) (lf 3424599)))) (node (node (node (lf 10000343173) (lf 1116978478555529244) (lf 10000343173) (lf 10000343173)) (node (lf 11068532865974057410602) (lf 8265006130714777223212) (lf 11068532865974057410602) (lf 11068532865974057410602)) (node (lf 47834326425623) (lf 8855401042256591503444) (lf 47834326425623) (lf 47834326425623)) (node (lf 1153054011731837104) (lf 7453151215494289850380) (lf 1153054011731837104) (lf 1153054011731837104))) (node (node (lf 3288473613) (lf 16107233392) (lf 3288473613) (lf 3288473613)) (node (lf 3691405351) (lf 116560447045686) (lf 3691405351) (lf 3691405351)) (node (lf 9224371956933029609626) (lf 1130525561388253192) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 140754267504860) (lf 6493947550754970746902) (lf 140754267504860) (lf 140754267504860))) (node (node (lf 14564139159) (lf 1053928081825677340) (lf 14564139159) (lf 14564139159)) (node (lf 5570617411) (lf 1008923970718318650) (lf 5570617411) (lf 5570617411)) (node (lf 15772442819) (lf 1130511269750145062) (lf 15772442819) (lf 15772442819)) (node (lf 3408169) (lf 8781623041275036631066) (lf 3408169) (lf 3408169))) (node (node (lf 87046201075363972919820304) (lf 125351036928040) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (node (lf 1053962173398212746) (lf 128656283091016) (lf 1053962173398212746) (lf 1053962173398212746)) (node (lf 9224444023324234498250) (lf 7969669054559328321544) (lf 9224444023324234498250) (lf 9224444023324234498250)) (node (lf 3375461) (lf 972874282441424944) (lf 3375461) (lf 3375461)))) (node (node (node (lf 1368199) (lf 864791188308672523) (lf 1368199) (lf 1368199)) (node (lf 385067) (lf 126455380754476) (lf 385067) (lf 385067)) (node (lf 1777753) (lf 9150639019429028773972) (lf 1777753) (lf 1777753)) (node (lf 1859763) (lf 76970511826956) (lf 1859763) (lf 1859763))) (node (node (lf 5570224147) (lf 1026938372113596502) (lf 5570224147) (lf 5570224147)) (node (lf 12953526455) (lf 8265123229802647207990) (lf 12953526455) (lf 12953526455)) (node (lf 1008927827197329564) (lf 137998641659924) (lf 1008927827197329564) (lf 1008927827197329564)) (node (lf 3318163) (lf 7969786155846221561878) (lf 3318163) (lf 3318163))) (node (node (lf 85232590831888008332066826) (lf 116558702215196) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 117111478853765) (lf 1080990361923141690) (lf 117111478853765) (lf 117111478853765)) (node (lf 61029808136231) (lf 101166881873968) (lf 61029808136231) (lf 61029808136231)) (node (lf 3277119) (lf 15570763808) (lf 3277119) (lf 3277119))) (node (node (lf 15235113123) (lf 15033172008) (lf 15235113123) (lf 15235113123)) (node (lf 16040845519) (lf 8634085142770878251080) (lf 16040845519) (lf 16040845519)) (node (lf 16175177957) (lf 828753600028393480) (lf 16175177957) (lf 16175177957)) (node (lf 3309935) (lf 999910180299456586) (lf 3309935) (lf 3309935))))) (node (node (node (node (lf 548875) (lf 3391869) (lf 127557845057606) (lf 548875)) (node (lf 1035923583015338118) (lf 1080989262411497512) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 14295916739) (lf 126458199326806) (lf 14295916739) (lf 14295916739)) (node (lf 132507192090855) (lf 882780298453483528) (lf 132507192090855) (lf 132507192090855))) (node (node (lf 9887652990688889487364) (lf 128652189450298) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 62125695639569) (lf 864791188308705334) (lf 62125695639569) (lf 62125695639569)) (node (lf 16711885015) (lf 8855464099248444571744) (lf 16711885015) (lf 16711885015)) (node (lf 16577781975) (lf 1044953870201716748) (lf 16577781975) (lf 16577781975))) (node (node (lf 14295408787) (lf 774704901707366428) (lf 14295408787) (lf 14295408787)) (node (lf 4362575901) (lf 1053947873035026490) (lf 4362575901) (lf 4362575901)) (node (lf 6510338141) (lf 1130534358420930582) (lf 6510338141) (lf 6510338141)) (node (lf 3293455) (lf 8781650060673777647638) (lf 3293455) (lf 3293455))) (node (node (lf 86322065875085) (lf 8486484144393913319452) (lf 86322065875085) (lf 86322065875085)) (node (lf 48933166964805) (lf 136352327729216) (lf 48933166964805) (lf 48933166964805)) (node (lf 136905372803303) (lf 138003608223814) (lf 136905372803303) (lf 136905372803303)) (node (lf 3342667) (lf 972878685722574886) (lf 3342667) (lf 3342667)))) (node (node (node (lf 1335443) (lf 1105931) (lf 1335443) (lf 1335443)) (node (lf 129204227498147) (lf 981879282807029804) (lf 129204227498147) (lf 129204227498147)) (node (lf 121510599237829) (lf 128658162139236) (lf 121510599237829) (lf 121510599237829)) (node (lf 7584210993) (lf 8781623031379431981064) (lf 7584210993) (lf 7584210993))) (node (node (lf 1433739) (lf 1035937874518523976) (lf 1433739) (lf 1433739)) (node (lf 3959873587) (lf 8043645207327418089526) (lf 3959873587) (lf 3959873587)) (node (lf 50033349713947) (lf 1130484879457419272) (lf 50033349713947) (lf 50033349713947)) (node (lf 2056427) (lf 1044931880505704468) (lf 2056427) (lf 2056427))) (node (node (lf 12282159251) (lf 100066027552796) (lf 12282159251) (lf 12282159251)) (node (lf 4362477601) (lf 15301640250) (lf 4362477601) (lf 4362477601)) (node (lf 7181475939) (lf 16845832224) (lf 7181475939) (lf 7181475939)) (node (lf 3391773) (lf 7969786158045244817434) (lf 3391773) (lf 3391773))) (node (node (lf 6375596055) (lf 1026915279751708712) (lf 6375596055) (lf 6375596055)) (node (lf 1044953874296242312) (lf 9150566950839874437184) (lf 1044953874296242312) (lf 1044953874296242312)) (node (lf 59930564976683) (lf 666607513789169672) (lf 59930564976683) (lf 59930564976683)) (node (lf 3277145) (lf 127554757902378) (lf 3277145) (lf 3277145)))) (node (node (node (lf 1155205) (lf 1105960) (lf 1155205) (lf 1155205)) (node (lf 11879686315) (lf 8855301941074556616748) (lf 11879686315) (lf 11879686315)) (node (lf 103367511432038939215151126) (lf 8486484175180238897236) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 974931) (lf 8781316788803793485836) (lf 974931) (lf 974931))) (node (node (lf 139273) (lf 16644137080) (lf 139273) (lf 139273)) (node (lf 101717107957927) (lf 125356540198966) (lf 101717107957927) (lf 101717107957927)) (node (lf 6510321755) (lf 1130485979237498892) (lf 6510321755) (lf 6510321755)) (node (lf 210014640652382) (lf 101165136347158) (lf 210014640652382) (lf 210014640652382))) (node (node (lf 14564139145) (lf 105563585773596) (lf 14564139145) (lf 14564139145)) (node (lf 14161633475) (lf 1008926169741606970) (lf 14161633475) (lf 14161633475)) (node (lf 1603345246266892386) (lf 1130525563401519142) (lf 1603345246266892386) (lf 1603345246266892386)) (node (lf 3244331) (lf 127554489204768) (lf 3244331) (lf 3244331))) (node (node (lf 2886000675) (lf 963875879145439272) (lf 2886000675) (lf 2886000675)) (node (lf 647243) (lf 8412670170690432434248) (lf 647243) (lf 647243)) (node (lf 9224444022773874507946) (lf 828747002958528520) (lf 9224444022773874507946) (lf 9224444022773874507946)) (node (lf 3359079) (lf 8191327243009885143088) (lf 3359079) (lf 3359079)))) (node (node (node (lf 79791760605864921497911300) (lf 963870384875814966) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 909359) (lf 7896161321232462676012) (lf 909359) (lf 909359)) (node (lf 53332287348809) (lf 8634058128869695373398) (lf 53332287348809) (lf 53332287348809)) (node (lf 958565) (lf 747674508655378444) (lf 958565) (lf 958565))) (node (node (lf 10403094675) (lf 1026940571136852058) (lf 10403094675) (lf 10403094675)) (node (lf 136902151184567) (lf 8855419040162426601526) (lf 136902151184567) (lf 136902151184567)) (node (lf 6510338135) (lf 137998641971220) (lf 6510338135) (lf 6510338135)) (node (lf 3178761) (lf 101165136658454) (lf 3178761) (lf 3178761))) (node (node (lf 120407060603027) (lf 125354795368476) (lf 120407060603027) (lf 120407060603027)) (node (lf 954873085387358340) (lf 7896107289032050409536) (lf 954873085387358340) (lf 954873085387358340)) (node (lf 13208400238163494748198) (lf 1130522265537675312) (lf 13208400238163494748198) (lf 13208400238163494748198)) (node (lf 3440961) (lf 118753161953312) (lf 3440961) (lf 3440961))) (node (node (lf 1417349) (lf 16643981352) (lf 1417349) (lf 1417349)) (node (lf 7584096329) (lf 8634112164368642523208) (lf 7584096329) (lf 7584096329)) (node (lf 62129856929895) (lf 7969741112153366380552) (lf 62129856929895) (lf 62129856929895)) (node (lf 3457393) (lf 1071975470918910040) (lf 3457393) (lf 3457393))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3506557) (lf 130857453862982) (lf 77978150488493595035746308)) (node (lf 26940786663433) (lf 7084369473998944649260) (lf 26940786663433) (lf 26940786663433)) (node (lf 14430134419) (lf 123159932829786) (lf 14430134419) (lf 14430134419)) (node (lf 132507192058031) (lf 1044942874816839688) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 774698310208405636) (lf 900825487919087680) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 91882494649641645491159056) (lf 963870381587251254) (lf 91882494649641645491159056) (lf 91882494649641645491159056)) (node (lf 14564368585) (lf 9150666047623862812768) (lf 14564368585) (lf 14564368585)) (node (lf 2039929) (lf 8781325800401094754324) (lf 2039929) (lf 2039929))) (node (node (lf 1220741) (lf 7822194192156302082076) (lf 1220741) (lf 1220741)) (node (lf 532539) (lf 954873077803057210) (lf 532539) (lf 532539)) (node (lf 6510288929) (lf 1130500273828397082) (lf 6510288929) (lf 6510288929)) (node (lf 3227925) (lf 882790193923620890) (lf 3227925) (lf 3227925))) (node (node (lf 120956816408716) (lf 8412724189696705167388) (lf 120956816408716) (lf 120956816408716)) (node (lf 48933166964745) (lf 8412670166292385923136) (lf 48933166964745) (lf 48933166964745)) (node (lf 132506789388489) (lf 1130525565817438282) (lf 132506789388489) (lf 132506789388489)) (node (lf 3260753) (lf 882796791127900198) (lf 3260753) (lf 3260753)))) (node (node (node (lf 1089541) (lf 864776894657298439) (lf 1089541) (lf 1089541)) (node (lf 1053937981860438154) (lf 1053936877918699564) (lf 1053937981860438154) (lf 1053937981860438154)) (node (lf 990910679573217428) (lf 131956831289446) (lf 990910679573217428) (lf 990910679573217428)) (node (lf 141303419363561) (lf 5682263784414951669772) (lf 141303419363561) (lf 141303419363561))) (node (node (lf 1695879) (lf 14630871130) (lf 1695879) (lf 1695879)) (node (lf 1466515) (lf 8633941017687197483062) (lf 1466515) (lf 1466515)) (node (lf 122610379350219) (lf 1130494775062216712) (lf 122610379350219) (lf 122610379350219)) (node (lf 761917) (lf 127555698065428) (lf 761917) (lf 761917))) (node (node (lf 14429905047) (lf 8486322014807327686684) (lf 14429905047) (lf 14429905047)) (node (lf 140750441873584) (lf 16643981370) (lf 140750441873584) (lf 140750441873584)) (node (lf 6913024035) (lf 138003205521440) (lf 6913024035) (lf 6913024035)) (node (lf 3277089) (lf 999900282681540634) (lf 3277089) (lf 3277089))) (node (node (lf 14966579351) (lf 12214255656) (lf 14966579351) (lf 14966579351)) (node (lf 58829979607107) (lf 9150611986836148224064) (lf 58829979607107) (lf 58829979607107)) (node (lf 13355938164705535475786) (lf 666607516339306504) (lf 13355938164705535475786) (lf 13355938164705535475786)) (node (lf 3473755) (lf 8781623050071129653290) (lf 3473755) (lf 3473755)))) (node (node (node (lf 1613957) (lf 819749693805658119) (lf 1613957) (lf 1613957)) (node (lf 15906250925) (lf 7896107278036934131756) (lf 15906250925) (lf 15906250925)) (node (lf 122610110881943) (lf 8412724220483030745172) (lf 122610110881943) (lf 122610110881943)) (node (lf 2056439) (lf 6272586616372495335436) (lf 2056439) (lf 2056439))) (node (node (lf 9731940489) (lf 1008922874092453972) (lf 9731940489) (lf 9731940489)) (node (lf 100617327796375) (lf 136351656640566) (lf 100617327796375) (lf 100617327796375)) (node (lf 6510321693) (lf 1130496974353940492) (lf 6510321693) (lf 6510321693)) (node (lf 17248952545) (lf 127553415413782) (lf 17248952545) (lf 17248952545))) (node (node (lf 972878684649324680) (lf 8265006121918684200988) (lf 972878684649324680) (lf 972878684649324680)) (node (lf 55531042054213) (lf 1080983764853276730) (lf 55531042054213) (lf 55531042054213)) (node (lf 15638241507) (lf 138001058709546) (lf 15638241507) (lf 15638241507)) (node (lf 3178801) (lf 96761721258016) (lf 3178801) (lf 3178801))) (node (node (lf 1368227) (lf 1035933474257109032) (lf 1368227) (lf 1368227)) (node (lf 5302214727) (lf 8043744296414825070664) (lf 5302214727) (lf 5302214727)) (node (lf 7315742765) (lf 1044919785072312328) (lf 7315742765) (lf 7315742765)) (node (lf 3391851) (lf 107764488126532) (lf 3391851) (lf 3391851)))) (node (node (node (lf 1138699) (lf 109960223064122) (lf 1138699) (lf 1138699)) (node (lf 11745452199) (lf 9150539918246993887276) (lf 11745452199) (lf 11745452199)) (node (lf 66526963769429) (lf 8855446079352376918102) (lf 66526963769429) (lf 66526963769429)) (node (lf 8121147495) (lf 792710504929165324) (lf 8121147495) (lf 8121147495))) (node (node (lf 12013723795) (lf 1080987064931844192) (lf 12013723795) (lf 12013723795)) (node (lf 2039993) (lf 9150593966940080570422) (lf 2039993) (lf 2039993)) (node (lf 6376087639) (lf 1130534358286712852) (lf 6376087639) (lf 6376087639)) (node (lf 3293449) (lf 882787995034877974) (lf 3293449) (lf 3293449))) (node (node (lf 981870491076804746) (lf 136349911810076) (lf 981870491076804746) (lf 981870491076804746)) (node (lf 1026937276696404100) (lf 8486403099391829803072) (lf 1026937276696404100) (lf 1026937276696404100)) (node (lf 131407277777063) (lf 138002266783818) (lf 131407277777063) (lf 131407277777063)) (node (lf 3227973) (lf 972888576092618784) (lf 3227973) (lf 3227973))) (node (node (lf 1368103) (lf 1026937269984591912) (lf 1368103) (lf 1368103)) (node (lf 1513271052682723344) (lf 9150639012831959007304) (lf 1513271052682723344) (lf 1513271052682723344)) (node (lf 7584211047) (lf 7231889363602151653384) (lf 7584211047) (lf 7584211047)) (node (lf 3473779) (lf 909834881834991684) (lf 3473779) (lf 3473779))))) (node (node (node (node (lf 1335429) (lf 3408255) (lf 8781650096957661364312) (lf 1335429)) (node (lf 1400875) (lf 8264961094718503436332) (lf 1400875) (lf 1400875)) (node (lf 1744981) (lf 131956025983066) (lf 1744981) (lf 1744981)) (node (lf 1080995317913796782) (lf 999873890375745544) (lf 1080995317913796782) (lf 1080995317913796782))) (node (node (lf 647199) (lf 12886040640) (lf 647199) (lf 647199)) (node (lf 132504104607917) (lf 1035927976698921014) (lf 132504104607917) (lf 132504104607917)) (node (lf 16711950553) (lf 9150666053121420951658) (lf 16711950553) (lf 16711950553)) (node (lf 206716307144792) (lf 7969687075554907602964) (lf 206716307144792) (lf 206716307144792))) (node (node (lf 117108525670533) (lf 8412490002516081475612) (lf 117108525670533) (lf 117108525670533)) (node (lf 3959873583) (lf 1035937872303685690) (lf 3959873583) (lf 3959873583)) (node (lf 1153045214564942040) (lf 1130514567479771162) (lf 1153045214564942040) (lf 1153045214564942040)) (node (lf 3227927) (lf 1071941381091754010) (lf 3227927) (lf 3227927))) (node (node (lf 2214846491) (lf 8855464061865049227292) (lf 2214846491) (lf 2214846491)) (node (lf 5973286921) (lf 8412679173491640680512) (lf 5973286921) (lf 5973286921)) (node (lf 1117024664621465828) (lf 1130534363252768862) (lf 1117024664621465828) (lf 1117024664621465828)) (node (lf 3391829) (lf 127554489466918) (lf 3391829) (lf 3391829)))) (node (node (node (lf 1409392645) (lf 963856091224653852) (lf 1409392645) (lf 1409392645)) (node (lf 33538393350187) (lf 105564659515436) (lf 33538393350187) (lf 33538393350187)) (node (lf 1761367) (lf 136355548954736) (lf 1761367) (lf 1761367)) (node (lf 141303419314353) (lf 6493920523659648335884) (lf 141303419314353) (lf 141303419314353))) (node (node (lf 7600842271574581133446) (lf 15301959780) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 1466517) (lf 8265042165009354391606) (lf 1466517) (lf 1466517)) (node (lf 122610245001371) (lf 1130511267736879112) (lf 122610245001371) (lf 122610245001371)) (node (lf 2056413) (lf 127553281507348) (lf 2056413) (lf 2056413))) (node (node (lf 12416376981) (lf 963856087936090140) (lf 12416376981) (lf 12416376981)) (node (lf 1597507) (lf 1035944469373550650) (lf 1597507) (lf 1597507)) (node (lf 15369789603) (lf 1130496976098770982) (lf 15369789603) (lf 15369789603)) (node (lf 3227943) (lf 127553684160538) (lf 3227943) (lf 3227943))) (node (node (lf 53330676293661) (lf 105557411708968) (lf 53330676293661) (lf 53330676293661)) (node (lf 99740291233317385788735498) (lf 9150666030031676768320) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 131407411962059) (lf 6124994647185017716744) (lf 131407411962059) (lf 131407411962059)) (node (lf 3318163) (lf 127555698294832) (lf 3318163) (lf 3318163)))) (node (node (node (lf 319495) (lf 11543863340) (lf 319495) (lf 319495)) (node (lf 3288719399) (lf 117659287601196) (lf 3288719399) (lf 3288719399)) (node (lf 9076798002144061571222) (lf 8634103163766457532500) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 2056419) (lf 7453178237092054122508) (lf 2056419) (lf 2056419))) (node (node (lf 1204243) (lf 1008923973335646294) (lf 1204243) (lf 1204243)) (node (lf 1107986675685277846) (lf 8855392018564662329398) (lf 1107986675685277846) (lf 1107986675685277846)) (node (lf 14832853149) (lf 1130525561656688652) (lf 14832853149) (lf 14832853149)) (node (lf 3187075) (lf 1044928582104989718) (lf 3187075) (lf 3187075))) (node (node (lf 50031738724379) (lf 8855301932278463594524) (lf 50031738724379) (lf 50031738724379)) (node (lf 117111478853827) (lf 1053967664244621370) (lf 117111478853827) (lf 117111478853827)) (node (lf 15638241477) (lf 1130522265135022122) (lf 15638241477) (lf 15638241477)) (node (lf 3440955) (lf 1071953475719790624) (lf 3440955) (lf 3440955))) (node (node (lf 11476983971) (lf 954873077803057192) (lf 11476983971) (lf 11476983971)) (node (lf 7449731143) (lf 8855401035659521736776) (lf 7449731143) (lf 7449731143)) (node (lf 13429734148749317144620) (lf 74771488571400) (lf 13429734148749317144620) (lf 13429734148749317144620)) (node (lf 3162479) (lf 127556503666756) (lf 3162479) (lf 3162479)))) (node (node (node (lf 614411) (lf 1138746) (lf 614411) (lf 614411)) (node (lf 1450033) (lf 8265123224305089069100) (lf 1450033) (lf 1450033)) (node (lf 12691900407449987498056) (lf 9150666042126304673878) (lf 12691900407449987498056) (lf 12691900407449987498056)) (node (lf 974935) (lf 999900281742016524) (lf 974935) (lf 974935))) (node (node (lf 7748434236364146507923) (lf 774704900767809564) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 3959840811) (lf 900825483422728250) (lf 3959840811) (lf 3959840811)) (node (lf 123710025162911) (lf 1130496975025029142) (lf 123710025162911) (lf 123710025162911)) (node (lf 3244301) (lf 999881586957139990) (lf 3244301) (lf 3244301))) (node (node (lf 18143888236557) (lf 8412670146501176623132) (lf 18143888236557) (lf 18143888236557)) (node (lf 56630687899719) (lf 116561118134336) (lf 56630687899719) (lf 56630687899719)) (node (lf 9076870068535266394278) (lf 16846225592) (lf 9076870068535266394278) (lf 9076870068535266394278)) (node (lf 3227975) (lf 1071978764487606304) (lf 3227975) (lf 3227975))) (node (node (lf 88858040197222780681601030) (lf 1008923970718318632) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 5839167571) (lf 125358553464916) (lf 5839167571) (lf 5839167571)) (node (lf 7449960551) (lf 792708305905909768) (lf 7449960551) (lf 7449960551)) (node (lf 3424633) (lf 1071964470836248644) (lf 3424633) (lf 3424633)))))))
set_option maxRecDepth 524288 in
private def p35044 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x427c077819aa3630c341438330a3431abc8d051afa316468c17490ad0cc6195c16f475d90221d728d6c05b019606840e0812721ea1cd28d5c6bf0d621aec2948500a30b1afc32b86bb0d5e19848c251a98efe0e128d3c7bf0e05469606c82550549468e8c582e91a3144b604080d904aa44b23b7c7ff0edd1b9e373879aa343077c13b823aa33f42b435780bb036a188c8cecd0b23371b34687519984e608328cbc69b232b1ae43fe8811101d1d263f88748a3270e54853c0a1214e01b28c8c01d008a066c0bb518f8fca1c328c6c6bb02920ce28c5d17122ea0bcc35d83388ddb1bb43d1518984e61fba83dd07b0a31460e35f80b9014e460c15251878cea1a6a8c2c513088613a422f852318e9460e12a819aa303207c3d9c8110f651ffe40087fea2ff1c3c050517d8f521f14411479f90221e7a8bdc113058545e62448522a2e70bcc19c5171865a1abc8b99170a2eb1abc8ba51778d5e28dc18b8a4ca2eb2c3c8b9c3210d5e0c5c55b517186362a828b7c0830d5e08e411b802f0172427a8b6d15b19f142b60d990aca2d7020c35880ef031e05da38ac71510161bc28b4cd150b66347a282c5051965459e12e825f1a7d45961ee8d48a2c7029c05690a299cb458c6728ccd02fa3342672c18502fe33928b1cce71a2206046695161858232ba8afcd350342341a89bd13719f2067c67d515d833a34ac0cf81a11a2a42b467f46e58dca45628adc12701ca0384672515980be1c343a080a10c12081a8abc0a121aa1d323a5c8090e9545561e6913f0f05454e0e78567040d45463fc873ea29f049c67f514d8e6a1bce3fc86f2a26b017c10b9134a297034469451498b66352a371c6e321f9451e1ef8d48a28b017405090f30259450e358843f0892142c6a7514181aa028289fc6b1227b1abc89dc087078d44e606880cd196944de0d081a71a2144d601d806aa267352c2b38d8aa263202c37e50aba1560a4a897cd130ace3472822c6550d7241143f9512d809e024a890d121224944ae39e912990161d32878d0f10e7d449e38388090df5449604080450125448e35785f116c9448635f813d032943ae35f8045008e06623c1c3db07be362a374c7850dcf028437487108dbf1cec3a186df0dce1bbc3c190eaa23f1c2c050511d81aa098c35890e91a2a356c65c83df0c5e32245b3816122370284383870b0dbe1b8c377877f21d743ac03751198682445e05083850e1644563fc877ea227094c11b511180be01846a4510f839a08ea886c1cf0401442e6b591098ace441e1a28388a20b35ac881c34508920e22880c02f047543fe1ef8d6aa15b020c85650fd8e3e049a87dc0e521dd43e60358003024d43b606a83d521d90a5614a80a0a1ef43cc05050efa1de028287ac7f90e3d2eee3578bbd0bfe2eea879c71f21e31fe438550ef8dca1c32876c0a10c5e0a5638782950eb31b9c3ac50eb800e0e12874c07b00fa3452873c8090e35439603590e38142429e85386ee8e5b1f9439650e1865a0702372c6e50e42049a86fc1a7024d43764058728a1b7076411d50d990121dea86bc72921ab202c38450d38e62070a868c1c1219f0284866d0a70e61432e35890c9810605d2852d0a502fe020467050c7814e0a92862c7210fca1d02861c12700d61c6c40486eea183070485fc103217b1ccc85dc80b0e29418e0439062a1731b9c3a150b790221f5a85ac74301421b9c38750ad8d6242b2859c6ff0dc61c5c08150b1810642b2857c1cf03fd42b607a817885230a44855c0a121531d5c853c8090e0d42960bd817d02fe33dc67090a3809a024a850c3dd1b251fbe0eb820c8dd71bac3f7509f8d62078e041817883c307840f1866aa13b164c35246ed8dda201284dc13705c14266341837f0899425e15982c2a12b1a3417586a885df1a3436a82ef0d51424e09b8460a123077401a4a89851a2a22847c1d9009e07d23adc81d0eb5423605e8508a1170bdc16150898816120c843c4e5022a10da842c2f302360b0a841c68b091e1b54840c2f50d511e8640087a08f6320743d8507f8f6220743fd507d8b361a923d2c81d0f490a76151829d017d18ce31986c6a0f71ffc40087c0a0f3158c3628434a0ef19c423583ff084941d600e803106dd1ab636986aca0e71b4c36b85a6a0e31cec40487568ec320243b0506f87263882836c78120d71f943905069816202dc01a50678cde1554832c6b90f96200440941dd83b60774335506387c60f2a830c6410c9609d41f380bea0bf1b54356505d8d121aaa82dc3cf07f141661a5834d057e19aa3ddc8090f75415e24d86aca0ab018c06d8074a0a7018c1d28074a0a31dec827c8090f21413608381e90069118e13a862488bb118c32d845c8a0b330c2568cc68a03141405d8500a097105420b904983e607b401a504789621ae43d89045903a2032821c279046d41060ef8232a07f19b434d854f207b1ff43e4c8110f9140ee334865b03660b7a81cc0f301fa065281bc7fb1037207440d50358da60bc4819c49f0d5140c607e817298ef199432d85830afa09ec1064c5ba062316c2368c76a06311c423b8c468d3b19b433d869c92bf257c183830f1291257e4af830b1621293e1878311149d40be4af830d124940b62078411006940ae2f985f5014140a626784eb204f101c25850258516176c12346998cda1a62811c3ef1855) (ReplayFast.packedGroup 6 0x482c04446fd8d7e195c35d866100fa34ac6ad844908ca149428a88e08113486c8e891fd10ea06d4856819d00b6022469580cb21c2028438586fd0ff2000c87e50e1a3a234ac35f86570d76198429284651ab614542248323168d1bf643a91d11a56032c90d91fd033a029c05c80ad00b61ac4383870b10121fe437d87310e3e049c87080df065a0cbc0bb8d5502f60a9490f823d0115022606791fd10ea067402d808900061bf2044c0cf23fa21d40ce80ad00b61ac4044817701be1bf609387210fca1c3490e408980d2022487c808904ce05ec90d91fd10ea067402d80a10e0e1c2c90f88090ff21bf4398871f048204ac9108d2c811305ec90d819d00b60224067921d243f47f443a819d00b61c1c38588090ff21cc438f81270256038490f922189de070a90fccd322d6339a044c17b0d7e1aec044819b0dfa08f40ba82c106711bf6061819d00b6022c37e880b0e12487613380a0a43747448fe8875036a067405380b9015a016c3588d391ac2032c03e826724360284383870b10121fe437d87310e3e4384093832d065e037c00180e11ae205dc67a82a502f645ac11e808b19bd486e0da83d11b1d47f68fe81b5058a18046a791d11ac205748d780bb017202cc05686b10d5e08346ce803310ce0f2c6cf92198b66365a8fec601017202b435791fd1a8e440e86d8d3e9a8f18048b2887523ae05748d7819d017602e402d86af00fa099c050870b0ff21dfc6a38d4b0b66354c31385652206352290ac039007633548b58ce89a8f18048b28875017602b402d86b10d5e0f2c6a4833f069211241c183911a8d47f605d80ad0d621abc8fe920b87b20f741e38d8aa3fb47f43bf87f90e1647440ce805b242a34ac065920b1ac601fc43380a1242f09bc6b25215a3fa1dfc3fc870b033a016c03e8267019e0282909c32f052d47f68fe920ba3a20b140ce80bb017202cc056805b0d621abc106802f006605dc1e5817b1a6a3574065807d04ce028438388090e620c6c0e051fda3a20b1443a815d235e02e4059805b23fa16cc10985652206356a8fec2c523fa21d2903c2c5240b02e405987eea3fb02e4059805b042615948818d9323f7219c6c851f987220e128cfc565041d466e28a83fa90eb42b40da8d0b0c0233f4686919b10cf02ec05c86af0aee189a300c1b5215a067405d80b900b61abc43a860119f6342c065826b23f6219c8fe80a10e161fe439f91cd19fe073c10385650c4e466a887c0b9015a1abc85781ff221e33fa433d0ad0c0209ac67d80cb10ea198c32b81f705ca016c35d833b1a02085c1978867233d180603491f90c0243e606591391a5918068fc8875215a198c32b81f705ca05748d781b5033a02ec05c805b21f2085c6b88d2d23e218043f287210e6e482490790e0a1f321d40ce826b0e45430e05c80ad0d5e42bc0ff910f1a551c8e02d87230f7e1d0c0ff8011000a430a391c05b0dee1c8c87c43e187c24282878d0f1040947e68fc80b9014e481c15580cf10ea42b4331865703ee0b940ae91af036a067405d805b240a18043f2920f241606d490892091b3e18e46ce52119a7618e469e520f8d62483618b8a98a41705748d780b9017606d405392070556481405686b10d5e16cc36683c71b2d482639b8721033a02b402d86b1024e04ac06f84eb02ee05ec0e15205a39a35849028d62a3f3033c8fc5207819e0cb48fcd1f9036a47346b08d63240e481631c9204a40f473405d80b90d5e188c902c6cd1ac9480e3f28766a3ff473469551f990ea05748d781b5033a02ec05c805b0d5e18043f287210e6e438469c8d3b0d9a478c69e50e1833a02b402d86b1024e070406f91f890eb0b2443a50cd814243340e44875a15a016c35d8cfb019609ac870833b2306085c197919f064221d28cfd0ad19f60cbc0da8d0b23f6067405c80a10e0e20243ab82970c52467a870d0ad21c2333c01c81b51a1647ec1358cfb0196067402d80b923fa028438388090e621bec05380ad0d6247fc0bb817b0382022c1969201847a0a928ffd0ad19f603bc67181850119438685681b51a1647ec1358cfb0196067402d80b923fa028438388090e6245ac870912ca3fb01f403c8cff23ce333a8fdc3dd1a0947e60bd8176a3070b2468050e182f642b40ce8cfb21c2460a300c265039e01f4357870d0e82028410385650c02189c8508d9ea3ef43d439551f5a2e22c3a86ac0170142435437047538f7e1d4a8f9c6390c3d47c63578d5523df021486d51ed84ea189a8f5d1eb1a4d47360ec91cca3d70c0c6b247778ff21dda3c2c76b0f0947a631c82aaa3cf02043578251046d479635783cd228e354c13a91e38c72188a893d1270141478640591df8e12028286bc3030142435c0b2504f8142413c1fa51dd81420fec827d04f0e0d476e13a8640a3b300ec02d80cb02fa01b438ac7150205475e0658d28a3ab038c0708d13215a33f28adc6b122b6049c04180df02ed44de0ce90cb226d474e1818d54a3a302148d0476f8ede0cc28e7c0d9054947363578085049e08e28e5d14d038147261818164a38f00e401d8ccd225a33b28e2c6f30dfd470e0728126a3830c0c11251bf899e101c27584b2a37b019c8c451bb80fa08928dcd187236f08648dac7491005463e8c780a0a30f19b48c351b38c2a197c32b857c82eb020c35f86b104e60a9405380d902ea)) (q (ReplayFast.packedGroup 6 0x224691807b033a02ec056805b0d621abc05087090e16202c3fc874d0efe08ac2d98d970796363c19f83490ace47e46c4473b817202b4165c6af21b50b1e16582c720891c0e85a8200862b0c5404486630cae1abc0db82e519f233f438182171a0234348e68cff06061c3c687873b03fa17fc550473b862a06dc67e8703042e3404686870f011233e48e68cff06061cec3a1c65f0cae1abc2c38b648e7706dc18a8cfd0e06085c6808d0d0e1e343c0448cf9239a33fc03d826b19f6032c0ce80bb015a016c35886af0b66181468380a107961c2c682833f0ff20e548d4470f817602e435791e28e070c540db8cfd19f6198c32b82e50e0645c4300873b011233e403d826b0196067405d805b0e9e1d0c3df870f01420ed489f8d068e9f09ac3a0c31b03fd1c0e18a81b719fa1cec13580bb0172016c3578703040215943138d0f0ace341239dc0b9015a1abc0e681cf047633fa381c05b062a06dc0448cf919fa33ec065874100f609ac331865705ca067405d80b90d761abc3a1873b0f7e202438787570e06460c19d829722ea18a481586231a1d1c0e0db831519f6032c0448cf900f633f4135819d00b61d0c3df870f01421cfc3fc874f0e0602ec05c865f0cae1abc8618cff039e0c0c11586051a1e438631386230c72160a861c089036e33e403d8cfb019602e405686af046e479c11e90fd199d1d0603d826b033a02ec05c80ad0d621abc88787430e7e1efc3fc870f0eca0284195830319fe08ec01983cb079e341a18ac19d0172016c18a90e1234e09ac16491592412486c06187412186334c39f91e70ff234ac3b291e4a4370674164826b22b21c8a907c3df1a651d0690486bb06761d02905c23d046d48260448d10a3ff18e469251598112344410b82c904d6067405d80b900b61abc03d8d2d019e47fc0e7830306561d943b387f90fca1cfc8ac820723ae34f2838c25f017602e435786270c461594314820120e20a5a8fec23b1a55475640887f50ca9469e19690e1062a02243a08d109367469c3a14875862e26ca3a0c07b059209ac0ce80a70172016c8e187210fca1d043a890c3042e34b48ff82a5039e21d2881c7f90e3e470a870c3151a5133a618d8a968c030c6c90745f38d622abc1908b06862b06748818ce921c20c5406580b9015a016c35d86af04d617cc11b91d501ca470c8d6871f02f605fc3fc86010eca0cec1958303225a335a8eac0890d5e02e4056823721d20674053805b1a2e349468a82a9039e18e469383d5014244bc3859151040d17ce674819d2206438409286630cae0b9418a8089017602e432f86af0be646bc68b8601053e188c693912f0b0e17c457e45f3833a032c13580bb0172016c35886bb0d5e01ec07291c3235a1c8438f87e50ff21804386876506760a7c050832b0c460c0c0af90f915da17cc5774ce9a206049404481b9062a067402d8d1301ca470c8ea91ad0e3e33540bd817d0ff233a43b2916304a634fc13391e586060caa881c125011206e41648d13220605f467482c11a89440e0448d130196067405c80ad00b61abc8b38303220547560448d1300f60c54065819d017202b402d86af02fe07048b3873706061f9469f8701046e08f401c808aa2cf039403d872b02c9451e87180708e571ac439587290ff2202c38f87330252070c6a3c43f0a1a140218ac31b065a032c044819d00b60c543008d1300f6470c38d872110121f9437d86ef0e1a351c05080cb014e02b402d914700d600dc01c8cd5225a024c6a0825322cd451e0448d1300f60cb406580a701720a046a0912d054a335411e90fd807247526a3c0bb0172197c32b86af228e354c313832f1a8247942c146018112067405d80a7017202b435886af21c2180468b91af239a0aac69286391a4e0f1c8b44601833a4384065805b00f6470c39087e50e1a1d043008d46a1c3032c10b825f0e45180602d819d23861c843f2871b10121bec30090e121f9475e2b28626a1fb032c05380b900b60a94155823d23ae43f413690f90c7247346b151d780f602e405686af039a001411d8cd723ab05fc04550fd80f606743a080bb01721abc10385650c4e456487cd1cd1ac9438602d819d23861c843f2875100f6029c05c81cf04ca0a9443ac23d23811806065819d0172016c300807b23861c6c39088090fca1bbc386874110ea085c8d28d47833a02ec05c86af23e2073c13280a1040e43fc2b286271ae90c5619680890d7e065c18a860100f61afc044819700b6067430091c30e36202437787210fca1d0443a82170e3e1fe439580e502f602e40b28d4723e2087c8e94d478172469243ac0cb033a02ec05c805b0d5e1c8c035825f04ca09b400291f10406479c2b286271ac918060658089033a02e4300872304be099468b91e71a29180604480b9042e469468b4315811205ec0658125033a02ec056805b0d621abc689807b01ca470c390871f0fca1fe4386872b02ca059c18a83c71a950c5603d819d0cc6195c1729171062a0ed40504089833a02ec05c80ad0d62198c32b86af215a06d4300887523fa022417291d71a9e34a490a8d471a7e45bc11d823d005e00cc0bb83cb02f6352c03f90e1065e483c6a0920923ce1f9466a87010115438690a91d7038246b439b91d50fca33a4380916b01163352044c875036a42b405d80ad0d621abc8e8921b0dfa) (q (ReplayFast.packedGroup 6 0xfda915c2170e05337666e82590e77090439d52298d621abc9148267244a48aa919c3d3019e016c1ca83fb09d60e1a915c07b095a033c0d5805b07a6028438388090f22362c1ca922aa463000c036519f80b6073400a81cf070a467c6a5522b87a613b41fa50a382f602ac058817d02fe33c48518cdca1b748ac86d522f804e02fa86dc6af0606436c6b0522d810a1abc13c823b00661ac41f283caa4570c0c914c4ad0d621abc91292278d5e357486dc08504f2436a912c08707ca0f1a044c0cf0111219e6cf84491a1d058e8e48d9a8113022443381631a39488e6828d5b01ca4886181816aa43f001c03652198d9a4862904c16b00220892388c711014147263668d96a23716cc6a883ba8e57342c2568d06862b1b346c74163a236058c0db886701120c548e890e9033a016c6998d052392039439551c99a0a356c07291c8a40f0ed4599416390ce058c8fdc17b1a6605fc8968cdaa33b0f4c6c7511b90ce446c8b3cd8f0d9a364a88dc86723f60c52433c3d110ce022418a91d121d2067402d91650142459c88d49c9a1d227240b580e5233927268f583031391478e4e48d64a2370f444338315011202ec05c80b3015a1ac435791e30796446c1a48d1aa2cf022418a91d121d20f440ce805b10ce4594050870b0ff21c7c38388090e6248249038d6522ce34aa903d20901120c548e890e907a2067402d886722ca0284384880b0e9a1ca4181920702c94876695817d19d5481e0098011044a08f41ca9206a41348240b1521b872a01b290bc05b025148260bd8315011202e405986630cae075c896820d19ca0b0409982dea2cf459c4e4520781120c548e890e907a2067402d886722ca028438687e50ece1c2c3fc877f02c6029c05c80b3070a47f62b291f984260a94162832d0655478e18a91d1011246b68d791691a4d46a62d983bea34f0c048b8c2fd2089459e044831523a234540ce805b036e33fc8e19167062607028b2c267242d446e38587f90efe0cfc019805b0722467c1c2510f9a3600f41c8806ca2070b14106486787a202ec35780b90c4e159418a886701124744874819d015a016c3588d6304ce0e54050870b0ff21dfc1e38385068a366285ac6b10d5e1e543cd87f90ed61dfc388838501420cfc1a2826707963572854d0e91a2a099c6b9c51523b934ee379879482c7058c05d80ad0d621abc69d8d6b07ae0f1c6b64d5184ce0c0c009801502d60edc1154d3b81120c548e890e902c63554133819d00b602846b9870b0ff21c7c04481631a2e0c540ce805b10ce35d43668d71036e34040729207024d34c63668d708ecb44fc6c541638eca0c5443381631a752eae02d911a8ecb1d9418a91d104c2058c04490e9033a016c35d86af1a7a483c050870b1a2234ac19d87f906062c3c3bf85b317551d960b18d3d00b6022418a816323a20984874819d0eca34ac2d9920f01421c2c3fc877f1757483c05d80ad00b61ac435785ff1a6a0f2c699833f06920e141c88d308ecb43a48d187651a5527263668d608ecb067418187650e9a202c384920f01411d963578229050e27222fdc4492289058e1978d51062a02ec35780b90c461aec19d816304c217ec0eb831523a202248f58d27033a02e4059805b041a360c16282d10656343c88187648bf70c549028089062a4744874819d00b617ec050870d0fca1d9c38388090e621ac435782c5065617c48d18bab02be07020b1c6bb062a02ec35780b91aa2188c19d91d101121ac4854832f175a2c445de82231aca3454366816302be0c846b081b7235a33fa854c31523a202ec35780b91aa2188c13086bb067602240ce805b065e43a4357829516222ef430291ea9aa31aec35e8d510c8d41c619782948f071e0c6c983d71b3540ae38380a09aa31aec35e831510ce192a39dc32f0606289a387d1d11ac50c56044819d017602e4056805b0d7e1aec35783150e76188c314902b0e1e344c6948d4f22ca01ec0658d51067635041978295047a08dc69f8525060614545844d518e1e354439d470f81721abc39d8315015a016c8548d3901961c3c85a8d71065e41c40e681cf221d1c3e854873b062a085c6b8870f1b39443e11d8d60a15340ac05d80b90d5e1cec313856501120674056805b0d62443c8548d11019643f48b8823b006607341e5870300fe347a8b8d0e91a2a073c38150fd87ba3472854d10f205602ec05c86af0e76189c2b2819d00b601ec85490fd019e1c0c1ee8d32a1fb02e405686af039a073c8fe50a9819601ec887902b01761abc05c873b0c4618a40ce805b216a45c487e80a1065e42a414b517181721abc05683dd1ad60cbc83881cd039e08ec6ad510f81761abc05c873b0c4617b410b910f01960f4c87ec0890e7645c403d85ed01761abc05c8623221e40ac0ce805b0dce43f28b8cd1722b31c3c692510fa42234b287ec0bb0d5e02e439d86230c5242d46b5851521870e541fd50b581761abc05c86270cbe195c3878582a1430c0c5a7502b84d61cec1308d411aa31c3c6a8473b8e761d3e137826b1aa51cee0678315017202b4357873b1aa634f46cf874f21b635923a7c0891a4e01ec0ce805b21420284384880b0e9a1ca405d80a7015a1ac43578303039e089411e90a502d212b41e38d9a8e77033c18a80890d9a353c691873b1ac20c0c3a783df1b1d1d3e39d8d61039e) (ReplayFast.packedGroup 6 0x1ac40e880890ad2141c28691a104ce01ec0d4805b01421c1c40487910d5e35240e78d930b5a222430e862920b5222602d85650e06085c6b545ad84ea16b2163c1a900f60b1a2d6c05b01421c1c40487910d6202242b485070a1a1abc82d86290c46364a2b4c3e71b250d1e8d0826700f606a402d80a10e161fe43bf870910161e243a687290606074427480890d6215a45d58ca91112142c21f839507061d34394807b002600541a381650456089426983110b5a411a444d1a104ce01ec0d4805b01421c2440587290e9a1e242b48bab1112019c38587f90efe1c1c4048791060602f41ca919f044a08f488d8d6d0c5e0fda88dc395015602f4033807b0352016c050870d0fca1d9c38587f90efe1c1c40486ef214647f491e50a380b6487a6a3c50d07f522262b485ed2342099c03d81a900b6028438587f90e7e1dfc384880b0f121d3439483030112197c32b85871756352c89981cf0e06081c89188891116089410b831b16ce08f46b68b0d053a34d491e90a3002605925d5c1a900f6446a2b4c1d10d761af43578bab0ad2351c6cd83e724c709ec31186270aee192a2b4cbab2342099c03d81a900b6028438587f90e7e1c24405874d060607442748d471a9635b40e782170456089488685d70a6616dc2b487d78fae2044861c81f0d9d2eae8d0826700f606a402d80a10e0e20243c881d101121ac43578bab04e6351c6cd83e70c46141c314850d21852eae0e8865f0cae1abc6a38d9b07ce2eaa6a3d1a104ce01ec0d4805b01421c2c3fc877f0e12202c3a687290e0e20243c881d11aa2016c35883950706351c1fa51a183a21ac435791a124c3021c92fc3e3078d4926197894ca34307449238783234209bc0d481d100f6016c05087070e1620243fc87910efe49248e88d5d24b6356a92ec3fb1a8e0e0a92dc34500b61ac41ca923b070610fc280850d0bee0fea924d1a103a249648e6925b035201ec6a4826f00b60284042870710121d5c3578d6b042e4924137862f0525496e137807b0352016c050870b0ff21cfc38388090dde49046a591331ada085c100800500d5490603d805b01421c2c3fc877f01121ac41a291ef017a142c21f9240a4af016c050870b0ff21dfc92b525984de01ec0d4805b01421c2c3fc877f1aba34fc6ad92578ace48ea8d0c1d1248e366c3c18d65010a46846a9874f035201ec02d80a10e0e1c2c40487f90dde1dfc87c8d75042e364c929c345072a0214044805b0d621abc1c1806f087e00e42858ce1222702f488952478d5e0f9c92391d104f6189c2bb8d62a48f48e49289253248d495610b872385921c8a929c3d1079e362a928c26104d63502923d23907ce06a403d805b0d5e028438587f90efe1cfc9238d5b249f493413c91d6a49b016c3578d491ab635ac04282790476085c0e68200a48f1ac404483e70a1610fc02d9227068a49061ca8382a4730f9c870c65f0cae1abc5d5c27521c10b1e07282c922890746163923903a22eac6c4c0cf00f606a41818d9f04d249346c783df00b60284383870b10121fe4377877f2482491c6b88d890d761af4357862f0c8e17fc5b44d8980b6028438587f90efe1c24405874d070a00541a08d9d044a36240eb855f00ae08f40fa5247a49a367c6c783df04d2016c050870710121bbc38587f90efe4904033870910161d341399247247a159410781cd0bfe08aa923c0870d621abc92352419b3e363c1ef805b1a9e159c90f838497570b1c91c8d9f03a2363c1ef808700f635848d08d4f04da159c06781a9010e46846a7924d1b1e49045d582171ae149361ca8d8ea483021c13882ca83a3033c0e851e79a9e367c32f86570d5e363c2c391718ace2d92316c27123cd074691c8d97058e48e46cf83db00f6016c0d4826f01421c2440587290e9a1e240e891d1223635820e8c2c72472367c1ed807b0352016c13780a10e12202c3a68d4f03a235842d98303039e08aa0e8d2391a9e0b1c6cf83db00f606a402d826f014212a42578cab248235c410b924d0c5a07446c741d38b6241120e8c3db00f606a413780a10e161fe439f877f0cbe195c1a285670b0e1c0c1c48205224607440e9868722e14936042826f0d5e42ac924c23d03b208e2920c0850e0e202437d923900f61abc13891e7046e337c11e9242a4730b1c91c9241035601ec06786cd07c2099c02d80a10e161fe43bf92491b25492e05582aaa45f48bc1e5524980b60e5404386b10d5e13dc1c19247867e0f22920d239010e1ac43579241017a0f1a922c54b03e9490616392390d9a4902921c039011d490604386b10d5e359411d8033079148e616384ad244b1b346cd42c78d621abc91282c6a4530f9489f50db87a2033c35786230c4e18a42b283f720a248f2163d2291b2e12a42578cab21b601ec02d86af019e0f3c91c80bd04b609d413d82791ae2353c6b08217039e06a438180a10aca1c24385861d10161fe4314874d0e7e42ac11590af048608fc2da82c6a47348a491c91ef1ac206a4914923f1b2d48ee1e7805b068a48ea91fc6af0c4e15941e780cf00f6016c13380a10e121c2c40587f90e521d343bf8d511b1e48f602d923b872a0e128f7c6af23dd48e69148d972452363c1ca834501620f3c067807b00b61abc0d482cb1ac2099c05087070e1620243fc87910efe0e142b292378c3e18a41fb52358f22)))) (q (q (ReplayFast.packedGroup 6 0x49dc85ac07b00b60284384880b0e521c1c40486ef03a2057410b927900de159c00191eb02d542863668d749aaf0ef435780bd016205741ca82cb1aae08dc11d823d006601ec02d80a10e0e1c2c40487f90dde1dfc8f890a107d2487c6a98d9b042e494a850c6b10d5e0f226abc6570cbe161c35d86bd0c8e44746b242cb83520f9c05e80b1077a07443588d571a9e35c410b82cb1ac20c0c4e24d5787ca02f4654c395077a01ec02d86af24a223ae0508707244e20242b287910c3e18a493a83fa877b0ef43b2c3cd07a20f3c3b243bd83520ef23c4c51511d50ef66ab83bd0f1232a48e881d10d621abc6c9913f1ab60c0c5aa8d898b66362a3c4cd57077a474403d805b072a428485a916501421c2c3fc877f0e12202c3c48729077a47440e8807b0112016c3588d890a1610fc89f838324b6004c9104d8983a201ec6cf8d611b1246a46cb50b5877a09cc8e890b520a30e54044805b0d62142c283843f0a1a414285ac1d10d621abc6b0923f060649f46cb50a1a16a13a436690a0a16b0ef41398d570d5e189c2b286230c524744274839503a201ec02d86bf0d621aec3578525216a49fc69580a10606489c93ec883078d42d63588515233623ac85a51a9868a46a293dc6b1169e13bc5a25259889204a2635c6610cae119435d86bf0a4a1ac46958cff0a2a11246354d57877a47446ab925903a21ac43578d930d9a356c1818b550b66363c1f18d8aa4b306a41de91d11aae459403d805b01421c343f287670e161fe43bf870910161d343949259015609cc03381d124f60c0c0b58013002248f41128565047a47e293dd1d11ac20f8c92dc70b0ff21dfc38388090f22474487c925b1ab949666ab807b00b60284384880b0e521c1c40486ef072a074493d86cd21f1355e1de91d103a201ec02d83e50352355c6ad8d8b04ce470e050870910161ca43a6878924b1355e03d805b24fa028413383bd23a2470c6ab43238d7e1aec28a8525064549f68e1839507ca0f9c1de82730d5e1c1c91388090aca1e4430f862907f635ec1f2839524eb13bc93a51c387ca0f9c1de91d100f6016c8e1927d014249fe1338d2aa4fb470c1de839504e6019c913856504260b4469c8cfb089249d28e1c3bd23a2074403d805b0d7e1aec29291c301420c8c28a82671ac10c8e3588323169d470e1de839504e6019c02d86af0e0e1c2c40487f90f221c7c91385650c3e084c31482c505a2466c8e18d0aa44f1c2c3fc877f0e12202c3949227247949ce28a81c8a1e343c4050526f853e08da92ccd51077136363be89c990161e221dec3bd079a0f441ea90e11b250ef64e483bd21c21d3c6c651c7810a09c405f4d8d8d620224285843f21c201ec0d4805b01421c2c3fc877f22ce1c1c40487910a0e14346a482c71a0a115c6c6839f07e9459e02d8395238d0ef64e483e70e9e01ec0d4805b01421c2440587890e0e202437d83e3017a02c40e886af22ce0e542b48d8b077a0ee42d9800724dd459e1f383e300f606a402d80a10e12202c394870710121bbc0e8927b21f2473492c49c9a4e627248709166a4f70c0c918d23102d549e602d80a10e0e2024377806f000a1c0a939c9c903a2016c9399166a4ef1b346a9527383520f3405e80b100f61abc1f28d8b1a9209ac05087070e12202440586fb0e521d343c483b9000e3544937cd5b0c5a08dc66d823d011d27264e490e10e9e0f4403d805b03520284870870b0ff21dfc384880b0f121c1c40487910dde1ac435790a122760e541e881d100f6428c91e91330ace0efc6a78d290bde466a850c6bb0d7e14940e886b11b3e34f487c85152141471e1c18387067e0d1493391331b3527261ca83d104fe01ec02d81a924e61d3c05087070e12202440586ef0e5249dc21f89c9016e07440ae808900b61afc331865724de04ec16e813f00da06548e349c980f606a402d80a10e12202c39480bd016207440ae82cb139149de38587f90efe1c1c40486ef072a0f44934c05b24d149d602d87090e16202c3fc87290efe489c1c1527383520f440e8807b00b61afc35886bb0a4a49cc050826b1a9e34a428a8c16a4e70f9405e80b7072a0f440e8808900b601a435886630cae1abc384870b10161fe4394877f244e0e0c91e843f0aca187c31c8d0d24de49c409d83b105ba0bb458d831716e134366ce84491a1949c605b86630cae49bc09d814705b949be0d480bd016201ec357802f01be03b411d816b02ce0c0c90e52278352074403d8013068a05ac1819226a4db02848798128a4d70284383870b10121fe4377877f24d301b40038382a0a309ec1e886af0c46189c314856520a1499e35886af24cb021c1e55051870e41441fd4d478e161fe43bf870710121e441ca805b0d620d1491d83830ace10fc6a085010c5e351a920d12316cd487e90f807b00b649046b68d4b042e18bc855521f84c609b46a0511d80b601a46aa8d3f042e159c88e52078d5e47f659985ff1661074606781d0a34316cc5504bab80ce09cc05f43478e521d343c48baa83a3074435886af24c20d1a6c3c3970722361a8cfc39b07e90d1e1a383d11b1646841a383030d5e481a88dc32f161d411e03885ada29a07221a3d1a104ce06a403d805b01421c2440587290e9a1e241a385ad1756362a2d6c34703a215a46c98ca90b5a362a654c6af04f6189c2bb8d908b5b) (ReplayFast.packedGroup 6 0x23ac68686af04ea188c074808900ce2eac14e8d1d054205d2686c76521c123ae35782750c46033c1e8839521c241444754b458d6222da475c0e90fa247440338629019e022402d8bab053a0a840ba8d23215234423b2c76501d20f9c3e883cd016e02c406782750112016c35887f51a3a01f413390ad02f2028468280df0e161fe438f812721420b246a4476581d20f9c3e883e5079a02c41db80cf04ea022435886570cc21d944448d1f1b2e01f413390ad02f2341c23280df08922d1419091448ecb23ac8e880e907ce1f441e680b70162033c13a808900b61ac43b290ad02f200bc06f820f0aca48ec2f9878104ce1f946b08cff0e4249623b2c8eb23a203a41f387d1079a033c13a86af1a2a099c3b248eb81d20f9c3e883e5079a02c4067827501121ac46868d4b1112347c6cb826b00fa23aa686c0e907ce1f441e680b104ea022435886af1a6242b40bc802f047634346a3c26704d634fa686c34500fe0e54067827500b61abc2f980a10aca1c2c30f87f90c721dfc68683829a6303a41f387d1079a033c13a86af1a2609ac3b2c5f30aca47fc30f43c78106432c0bc802301de351c05f43b7819e0edc07480890d7e1ac41e387651a3a020c8658179175603bc6a34765819e0edc87043c78d5e09d406783b70c4618a431385650eca099c03e80e900b61ac41e890e120a21f4405086010e0e1c2c40487f90f221dfc9198d231b2e020c1e343b781d20f9c3e883e5079a02dc058876504ce01f413a805b01421c2c3fc871f076e34c4850c0e90112016c3588d1d215a05e4682802f01be049c16291989a6303a4044805b0d62180468f8d97215a05e468380df24b10ede3b2807d04ce03a41f387d1079a016c050870910161b841f280b104ea34c403e80e9235e022402d86b11a3a35246c58179039e0edc06f80ef002e00ec6774d3181d20f9c3e883e5079a02c404486b10c02347c6cb8d4b11d742b40bc8d0701be17ee16485fa8ecb09d407480890d7e1ac406788eb23a234543b28083219605e40778d311756351e06c819a9a6303a468a90ad19fe1ac4041808902f203bc675803b235e016c1f283e7111235843fa83b7072a11240368ca98706329e86c86ee91d74384067827501d202c41f283e711d61fd444487d104d60f3413a86008feb03a404486b10d5e34743fa8d5a91d703a404486b10d5e344c3fa8d3e911303a404486b10d5e347c6ae87f5a20205e23e8c1ad0362342c8568d228c0301fc1ca805b0d5e17cc05085650e0e187c4048629246917ce02d807f0dd248ea074c0cf01d115461978b06877b18042f942cb865e17ca121d0ff1ae9074621f850a81d745246a940e98eca03ac12191d1077a1aec35e80e90c8e0b2c0e886b11b26356c317830316ad090e07581d1059603a41de86bb0d7a191c32f86571b26161c6a340eb877a0b2c6b540e985960ef40e8807b00b623ac07491d1227e09841f281a91b16470c6ad40e983520b2c47585ed077a074403d805b0d621aec35e86af04c2028438387091012202c37787290e9a42843258d3106062d54654816b0736004407580e9044a090c4448b530a6619f42b587cf0fa2207440887c70fea154432a8b510abe329a698c3bd00f6016c16588eb04c2028438587f90e7e34c46ad86af249d428603d805b059623ac13080a10e12202c3948d31077a0744357861d21420c0c0b58011111322246a450a1859623ac69886af0c3a159403d805b01421c2c3fc873f077a4932698c3bd03a201ec02d86af016202f40d48d4904d6085c05087070e1620243fc87570e7e34c42b2861f0c5242ac14b823d0c0208dc16290af1ab534c66a4805b221a4932475c3bd1ad50b2e0d488eb1a6247448b2807b00b60284384880b0e9a1ca438388090f221bbc0e883bd0d761af432390b505960e54044911d0d62359431783fb0d9a14342838d609a630ef447582cb03a201ec02d874f1a6206a40504d318cae197c2c386bb0d7a191c1ca80890d621c1c38588090ff21bbc3bf9167087e142c69890a11a8f18bc6a350a180b642846a94d319a6235d2475c3bd059644fc0d488eaa27f1aec35e86af24c523ae1ca807b00b623ac13380a10e0e1c24404880b0dde1ca41818ca8a143085c0384ca983a201ec02d923091d70ef492888eb05960e5403d805b0d5e0284654922d04f2475c9134ca980f6016c050870b0ff21cfc384880b0e521c1c40487570dde07443578d3f042e49e403785650006001430e816b03fe18a4189829691d70ef46aa922d04f2491c6548d70859706a40e883bd0596474447586bb0d7a191c85a9165072a01ec02d80a10e0e1c24385880910161fe437787290e9a1dfc850911d8606074403d805b0d6205ac5ab8003002201bc1448224a16b1ac435791d31aea2d542f88b56a1431aec35e86470d621abc6aa8d650c5e322c36685ff1ac248ec1f18d5c91d706a44754d579ae2112468048eb87ca02f41ca807b00b61abc475826701421c1c91388090aca1e4491b48eb87ca0f9c16591d1017a0e541de807b00b61abc6b08d5504c223aa165c1a90595351e35886af191617fc64442cb877a0b2c3a78d57043e01ec02d80a10cae197c2c386bb0d7a191c1ca81d12142447485a8d4f1aa60f8c1818d472266490288ec6570cbe161c3588d4123a635d42b38b52a143087c1de874f2142)) (q (ReplayFast.packedGroup 6 0x1c1c38588090ff21bec38f90a10dc6081490a808b04a63352102c07f00b6028438587f90e7e1c1c40487570df608f407491af042e0a4c2f78703040a0014164808f04a6333a371c05b1a0234346a046018fea364a148c2a102ea03a48d7829123a21b8c8568aa7076e34c437186b1010602240bc80ef22ca1e0c02d86011aba33c403e803b232518068b2805b00fe028438388090e621bbc07491af0d62020c044817901de432c0bd86010b6634f4372c32f03810f863728d0e876f35b46aa85b31ae90a4615081750e9e0edc8568ceb02ea0a843a783b70d62020c044817901be00bc32b90ad154e19846c4877b05421d3c0ba83b7010642b455386b1011205e401780df1b121e0c02d886701421c2c3fc871f19c60a840ba874f076e42b443386b1010602240bc80df154e1e0c1f089b922de08f414848678cc2195c232865f0b0e01fc6cd8d071b2e44cc22488e88523085c32b865f0b0e016c43382912156159c891831321e126e66b691831a02355c03f914487c30edc04190ad154e1ac40448179005e037c6c4878300b626e48f183e11ada01f40e791332455362635780bd0476429a1dbc6570cbe161c3c180e90d761af46938d1f1a26159c1db8647064a49021dbc07f01d2345c0669256854305d4150913f02ea0edc5a290ad154e49446b58d4919d6346692a8d048e8306b439144a78956129c82243b7854205d489f82a1076e42b46758175154e198c32b925105ca1d0413c89b91ada33be6a592551a0d33ae0d681a319f52a9e06580cd1a5926e61a283d700fe49443588083011205e406f90ad00b6028438387090e16202440587f90dde1b8438f873f13722a9c671ccfd228604a2553c6b1010602240bc80ef01be42b402d81cf002e00ec6768ce3042e0b2485749b98d62020c044817901de355467591351a7d1d063588083011205e401190ad0cae1abc3308627017e159406087410ef7142c87985068e83494407486570cc21f4423285f31ada352c6838d97042e112416489b88be70f5c2f943b7854203a43578d1f076e09ec31385771a490ede1a283d702ea03a468b80cd01121ac433186570d76344c10b83b70a16141c3a08d2108ae121467c82e5067634441648395065e2a9a3a0c6b10112142c21f805b072e0e0c3bd88090dde01c21dbc0e91a26085c1db82791a2a073c1eb807f04c2033402d86af0fa2028438187070e16159440487f90c3a1d5c39f86290e820a5a1dbc345072a436a150c17501d2022402d86b10d5e02c405b80bd079a0f9c06787d1054242b40bc802f01be03bc11d8889076e35ac6c58d0519de01fc05087070e1620243fc86ef0e3e44d409391031a910ede0ba80bd0d5e02c43588089054205e4017823b111203bc07483e70fa202dc1db820f0aca4142444c26704c23552300c0cf00b633ac01d921a876f02f435780b10d6202240ba82a102f200bc11d80ef01be42b407483e70fa2033c1e6805b24a2222403e80a10e0e202437783b71ada352c89a8cf0876f0f340ba925101d20f9c3e880cf017a1802150c0e907ce1f4406783cd017a016c3578d171a3e348c68e826100fe17cc1ca834501421594383870b0c3e20243fc86290f221dfc1fd83830a2211246908cf9028e34620bac17501121ac435782a1076e474413983c722761b8a1dbc2a101d2022435886af076e362404383cb1a3a00c40bc4d89876e05d43a782a101d246bc0448b45078e09c46c98d89215a357467f81ad0feb1ac4041808902f2037c85680e9235e016c03f83db0b6634fc67f82c9024e1c843f2870d0142032c69543e181d21f443588083011205e406f90ad00b635946cf90a100fa0f8439087e50e1a1fd405043b785421ac4357913b05421ac404483b70a16141c0ba86570cc242d485690f38912118285ad1cd0dc50ede0ba82a101d2022435886af216a021c1e58031213e0eda85ac1750e9e0a8407491af01121e0c3b283c704e2478c03e921910cf1ac4041808902f2037c85680e90fa2343c4338d53059245143fac0cb1a790f1e35f86b1078d1b8e07491ac8ad301f48a242a1879a02dc058817501d2022402d86b1019e0a842b487d10fea47448b28b45215a05e401780df1ab6341403e80a123321c2c16286e28feb03a415085690fa205d43a790b48ad302f405880e9235e15a41f18d890fe942d606783cd017a02c4044805b0d621abc5a290ad02f200bc06f823b1ab63524682807d21530b2487750a7879a03a48d7805b111201f4050870b0ff21c7c85085b31a96343468350a180b6343c6868d5291130f3405e80b100b6222469f8cff00fe0b2405090f3229d2d160748d1c854302f405b80b102ea03a48d780890d621abc15090ad02f200bc077823b22ca03ac1078565168a0f8c6989051872a033c1e680bd0162016c2f9888919e201f401d90a6968b05d45a282a081d702f435780b10d6202240bc802f0476037c85680e9235e2d141f180eb1a6306b46878d070dcb16cc67f40eba2ca033c1e680e9235e016c37288eb00fa028438587f90e3e03ac02d85671a1e343616481268dcb033c1e680bd0162016c2f98d9b1a9622243728d06968b1abc05886b1011205e401883c907d11b9603e81cf05921b92475cd650ace34fa150c0e91a4e46bc8e6916907c60a823b2c0e9076f349c150c6cd1a4505d63b283b7168a) (q (ReplayFast.packedGroup 6 0x34a41978b07095a21d46a748e9879e45023b2c6630cae1aec16e8337077918060ba860124a21afc35886bb06761d940b4887587ce1cae283850b091214a20b4c0d700be06a403d88670606073c445870910161ca43a68225047a449443a817b02d20594072872a91170f3c05080d501a634b243ac0d72241219e35d86bf0a4a1ac46aa8d2b1ac20cbc256851517491d9635d817506761afc35886630cae065c3b283e70feb141c285852908ae1d0e17287428ecb1ac43fa83030eca12b459547f58d761afc2928d551a56358419785151709180692881a900f6022465b8cb91976017c06a83cf01421c343f28767060606a404486bf0d621aec65a8703065e0f9c283850b23ca14a41648457196105d60ba860122b247348d647d18b6647d218ac4ad06291e2643a89b48ef7029c05980890d7e1ac435d8cb91a5634fc67f8045079e034c163843f0a0201d424e85288e871afc0cb877b06062a4c3c482c91a521d0c66a478999f61d0c667477b9a5634fc66b8cff02fe0b24497476599be34e43a1c17f12751c0e35d86bf0a4a02243588505198e32d428a8b4e8c03195c0ba80bb21c2197c2c380b9015a198c35786011a96366c899870305ca341c1648a9f15f60c0c18b85f11aba2ad49378afc8e0706dc8e4460182ea02ec87086570cc6180417287028e330c0c8d047038cae197c2c387031aa6343c87c82c906062a4a300c175017643840db8601239a478a381c7030642481a381c6af15a217fc56946cb8112332c1e5c6cd198d05d68e68174840b449c047417582ea08140d491ac840b06a491c87d082eb195c102865f0b0e1b2c8d6866302ea0b9418183cb1a96341c6cd913305922a7a1e5c6cb040a46b4331865702ea0b946a390e907951b8e494831b12710f2e181878322222a4c3718d53079634a2371c2c91a0a343c1f085670e851b2e10291ad0cc6195c0ba82e51aba34fc67f82c91aca3294358865f0cae1abc6ad858711d62a7c5758afb0bf70c0417e84af09521b24253c5b10b564112102c6630cae05d417282051a3e34546898cf90592468c2da85af19461ac432b8661247234742328d2308922a5c57182938d960bec17f84a6840b05d410286630cae0b946a390e92472438418186610cae11941e691110d7e1aec29286e30e560a4c0728d4b1b16365c15085fa8dc71ac454c927b1a9e0b246854293879a12b43958d4f1a72039416480d321dd0816331865705ca357469f8cff059233fc35886570cc248e46ad84651ac211242568ae282eb08140ba91ad05261b8a18ac6bf0d760c52371c6570cbe161c03286b106061b8c6a58d8b1b36159c36692411116365c14e850b161a0c6c09b8a9e8dc71afc35886bb0c02141c28584570a51180618186010b661b348f346018d7e1aec6cf84ad062b149418a4293840a05d41498601028635da300c17521d208141498d470606195c32f858722220f3435786010b660d1c5b2880b0e1202840698d290ace34ca300c3cd0156354c69e81cf01a60284384880b0e521d34112823d214a0594071813d19ed0f2e06991e1068d0c5635883030d9a2d3c28a8d3c8527022432f86570d5e32dc6618ccb060616cc2c39171198105d66a382931a22034c0ba90e0852743841028d4707ce05d4150829301a634e2150c0d31a690a4e18182910d761afc29286570cc212b493d814508b50a4604480d31969081610290e91a5635746b283db1a7e017c6a3829101a60282148cd6507b634fc02f808919721c2c3fc877f1ab60d144758385072605146af420584ea022465c80db1a2a35740328d470d7e1ac435d8d2b01a605d491c80bf0a4a3584256878882eb44441f383cd21d202840ba8205015609d414891ff05550a461e6911101421c24405874d0e520f9c0558275054a08f418182250022073c0b58d4b095a353a102c6bb0d7e0f9c29280890672081404482910286331a148c0890cae198418181470286116c282927a840b050c65941758e1a1f943de870910161ca41e68d5d1a2a356c6b08d2b095a145427c843f088249c46af40eb87ce44fa074c7e50e3102260ba80e90d621abc102808701d6474444492290112497c3e840898d5e1ac404380e901120a446c98d1d02f200c41e583e306290a4635786b1010e0224148829302f200c41e4429381d2022402d86b11a2e33e48748d27019a0f7c050870b0ff21dfc1499267067e0d2468d8391070610fc224850b1a450a46074805b215a345c8748d27019a0f7c050870710121bbc14992670692443a075c6b1040a05d4074808900b603ac04d809f0fa20f8c285926719d610fc19f8349215a115c68d8d171a3a344c6c3803d042e32a403740eb82ea494407480eb1ad634746a480cd215a3462075c175040a494414886af0d62021c04482a102f200c407583ca8543494414880e900b6349c68b8d13225e0f7c06682170526499c1a48d1b072249e436f800d04010a4e1f18764852303a4044805b07ca48b493380310692427c68d8d171a3a344c874803d0722033410b806f0dde202438383d1014108161488d8b0542081414880e9235e47446c985b31ab508161488b45215a08140d68d04840b05d415082910e9e2d1455390ad040a33bc6b5420585421d3c0ba8291168a18041e7916f047a01fc3588083011205e406f90cb02f62a9c856805b0142) (ReplayFast.packedGroup 6 0x330c6cb8d350d7e1ac432b86bb0cc2149428a8b4f09ee2d1c22d814508c905d60b4827302ea1b2c06d81d30556019c35d86bd0c8201240eb8ca3041d0b2e8ab822a82eb06a40b4827323a243a40ba80db046e0c0419181d3054a0aac11e8639059612a40698d2e89530284384880b0e9a1ca46bd84ad095e358a165d1d1064608dc35d86bf0a4a06a416580a10e12202c39484a8895f0c0c90444a99b3a06a48e886570cc212b41de82d108ca488c93d830318d50c8e133927f1ac212b4191430187ae4672165c6bb0d7e14948e886570cc2034c6958d39060612b493d814f08b508de35d86bf0a4a01846ad8d8f1a660c0c28a888483a71aec19c806705da46220bac08919720c0c381416982d2347c0ba92511a2e1aec19d8d11065e0b2c11b8d2703a6345a11bcd13046e0f5c68e423781a2068c02f807f01421c2c3fc877f046e03440d1805f01421c343f287670e0e20243ab832f0d5e484c14a823d06023454253c08520850c0669280891966018c8d1822304820cac5888cd103fa035c6678b0c846f0f9c35886af0c52188c30e80b90aca142c11b8d1c859705d40b48d1324a2345c68880d11a3e01fc0d1805f1a4643f4050870710121cc41978d231a220344939427d80c6012403a4237887e441a112c6af06061f420b4c60102ea49440d4807b0cc6195c35d86af067605a405680b9044a352c6b68d9b1a6a017c19780d1244a365c0db82e51a0e45d41648a8f060618142f88d5d24160a52112c169017205d43008225036e47bc11b4243862e2a4a11bc6630cae0b9435d833b24a21abc11b82431a5234ac69e8cfb05921c62121c3bd095212bc0d4807b065e03448ba83b507c20174050870d0fca1d9c12185b30b6216ac6528d3f05920b1c547867f234d090e0d48d531aca0b248f242378d5e0edc8e991f4844b1aec0ba833b011208944758cba838f1ac43578b07161e12b42d98d9e82d305d43009251035201ec35881691a9635b46cd8d3500be0cbc06881c7244a365c11b850705961cdc3f2870d22aa02820e3cd6d1a6a0cbc6cd86bb06761af43578d5d06062c3c2f88647162105a635d8175067618043588169048608940e383011a5e09f4283850b011232d424486570cc2050c2304301a4a20cbc1808d5303a7197c32b86bb0d7a191c2c381d2846f017c04286af017a08dc11e90ec8603017c068832f035201ec358827d0a0e0b2c39b87e50e1a0f3c05042cb8a1a072213ec0850d5e444a0e3d251035201ec35f86b1032e47bc05e85070a16143421f81c71a5234f49078cd300be031c050870b0ff21dfc8848d32838f06a403d832f01a209f466a817f106e071a13ec1a900f6017c0e3817f19c20f6c050870b19b61fe41a285670efe0e220e3c6b10d5e071a112c6bb02ea0cec30086cb059609f41128d4e85971aec19d86630cae1d9469c427d8d760cec331865704fa0b2c0d4807b01a2017c92883db01421c2c3fc877f0d760cec112832f095212bc65583db00be197c32b86af0b0e363c1a2856707122c345dc867f06020bf4253427d8cc6195c6cf84ad0595090e35d833b24a206a403d80891976350469682431aea08946b8827d008a035c02f80891976018c6b5888b068a159c38587f90efe01d41c5838484fb017c0d4807b0d62336406280a10e161fe43bf91ef017a142c21f910a844b198c32b876482d31aec0ba833b0c0249440d4807b0cbe195c35e827d0e7a141403181690102035c05f83cd0c8e44442c386c9060623a4384880b0e9a08940e783471aa5089606b80450102089411e80968d933594695832f03a718bc5dd416982ea180435d833b0e7a1afc35e8259032e074c39d81750c021aec19d873d0d7e065c0e981690d62198c32b87f5039e017c92881a900f60f34364880b0e12222a364c30300f61d341a38225048233820e9c6bd04b2494435886af1aca329469f8d2b19ae017c197817f154e2554488893912ba133c25785d706120c0436481d28a0b02243578ccb197232d42d98303223505a60ba86010d760cec43a85510a0a49440b483151a9d1cf692886af076e35046aa91d3048635d44468b0f06360d1c405873d22a635aa300c60104f247ba300c1750c021d0c0448cc30d5e02ec05c86230c4e029c05986bb067634d457e8ccf1b311d0e3578601017602e43118627014e02cc0ba86630cbe195c35d833b195206dc17287430ef60c0c66e8ccf0b0533760448cb7197632d4658832f05922a3a667c04519451dee0db92510ef51d0e33186570c0202cc05380bb0d5e02e43138623195206dc3a1473b9a521cec66a4ca98d7605d419d86bd0a0a1544022864b1947164403a48758d7605d419d88668c0305d43008d5d060635b435f86b10d760cec69a832f10ea2d163588b070d7e1aec6cb84f709da2c148bc8b0895fb35746b686bd19b92bee1978b00954f06a403d86b10d5e355466b8d2b02fe031c19781c7838e25744aa8737076a463a4dcc70d014123ae33186571ae21d96256876511d60ef2165c2cb0eca23ae0a182e48aa31afc35e8259032e154418188eb137212b469c873b19bd26e63588b07145e0cbc1208cd291d71ac46968cd91ae205fc25689408aa31ac46aa8cd71a5635840bf832f095a2552282c0890d6232e465d8cb50a0a0c0c2a846018c0234fc18181751a821afc35886bb0676))))) (q (q (q (ReplayFast.packedGroup 6 0x3ac85686630cae0b9435d816306760ef4928918b046e01fc1da829b029e0a840d68323014e03041e380a0864703ac0b190ad0cc6195c17286bb06760ef48c583b5053605240a7831500c601d41c590ad046e494403f82a1035a0d1c383870b10121fe43c8871f078e06d41e5817b064603846768cf319ea14441fa80d119cd0f2e0d690ad046e020c358817722b6037c16481291a9a110c6a743c7a15a08dc04186b1219605e40bd80df06450d1e03f888a864706b4383870b10121fe4398871f024e0b246a08d2922961b92150d0ad19f634040d180d1065e028438388090e6207240e08d090a2605ec68581b521950a6e1de918b076a01fc92890ad046e022465b8cbb227232c416481ad01421c2c3fc871f22c205d6070812682c7058c03380eb215a198c32b817505be46220bac16300ce0ba48c44169811232f20b1c0eb215a198c32b82e502d2020c35f86b10d5e058c31682710541058e07590ad0cc6195c17281750e9e1aec0b1833905350c5602383148537462c856829b1aed0c5604186bf0d62464214dc3e1062a08920b1c6bb02d2053c35f85290292036c85680830d62195c330804905e60d1c230850107d2058c152809701720c8a0b1c29b04aa058c1e343478d7e0aac15680b904aa0c8e0cd90ca82c706d40ce918b215a020c35f86b1095e066c0bb80df02c608dc03f83e1079e028438587f90e3e049c18ac2c91a7e16cc6a9417584ea03ac85686630cae0b940b480830d7e1ac435781750c5a0a8611d802f02ee066c8c681490487340c11282c91a8908961218aa882eb03ac85686630cae0b940b480db04ea351c0ba807d23161aec02490550716089419c82ab234a18a46bb84af077a08dc1da8d03035a071a112c169009241541c5827501b6462c85680830d7e1ac43308149029e0bcc21b82ab054a0ef48d28629033605dc0f8803106ea08946a58d0719e236546c282c908462b1a112c237076a089211bc05d00be33f2112c4af0d7e066c89b81c781421c1c404923482eb42b46ae8d3f1a56457467f807f00be0b241e780d301421c2c3fc871f0e7e049c02f86af01be004484f82070176475a0b4d18b215a020c04486af196e330c65a8cb104d6068c1648169199616cc65c8271047600bc84f81b5079505a603f805f01121abc13a8291079e028438587f90e7e05a410381cd039e08ec65c416984ea022435785650c3e18e466440eb82d247440758d1f235a34741eb834502ea47448748d11034634740308d1504ce345c06880a10e161fe438f877f0e0e2024398832f04f6022465980670cc6195c0eb81c7041a083c16f8565039205141c2838908de34820e3cd1d00c209ec0448cb300ce075c106814902860b148b6417581d605a48e891ad1a4a09cc357857723e503ae35d8175067605a48e8806701121af435781c7198635b469a8d5d15fa0cbc181804501ae2c3c5a280eb1b3617c42ff8b11161a328c32141d383ae07d20e3c16902ea1aec19d81d323a208dc18a83030542071c11286bf0d621aec05380ab0e5508968e886bb06760c540e380670d7e1ac432b866100ea0c8c294850108c2050c09b82251b050c8e358849d091a140218ac6bb0d7a191c35886af1aaa35946528d2b065e18bc5de8bad0bf62c420e3c867062a0c0c6b88d39065e071a150c047008a43ac672893a846f05a413d81750d760cec0e981a923a222248748067227e02ac1f3855110ce08dc022888b0e121c2c40587f90e521d343bf8d510542075c10742a1a3a208dc03385650aee0a841c5807485430f3c1c28d9083a747440448cb9197632d41818afa82eb05d419185ab0112330c06d816903a6366c8e88d5d0352459413990e90d761af428282a10c820f540508347095116ae0308d8a8953036c13987090e1a202c3f2874d0ece47042d59200868f022466180670b610c8e0e9817502d2474487483230952180404e80db23a2459413980670d7e1ac432b86bb0d7a198428286290c821b242d9834710161d8c3f085ab0c1a08942b2820f003e01d41d3852921261402364c0d31a7918068e880d31a5512a60b491d121d205d40e983230352459435d86bd09520c0c28286410c021abc3c180a100c222342d98d928c03036c13980670e121c3440587e50e9a1d9c2d582a5047a47042d8c1cd041e012465145ab8606036c0d4827300ce0cb414f91e523f20b14651801f2331141606d82730d7e1ac432b86bb0cc20aac19c8143029e14a42308500895347448b28d6507b6356c06d86b100c20d1405087070e1620243fc87310f221dfc254862924ba4744033838b071a01d40258d588953474469580db04e60aac196918d243a0702191c1a923a2459404486af199632e41ed85b3060622341a3880b0e120a4405041d382d209cc357817507ce188c31c8d9902d209cc357817507ce189c2b286230c7217b48e890e90646036c0e982a50e1e0c0c28284a901a64842254c23d09524842282c3e700ba01844148d05036e2eaa254c30304ce0f3c0d486290952028438387091012202c3c887290e9a47040088165037e416a0e9c1d302d112be06980c919a512a6908826701b606a403380a10e0e1c24385870d1012202c3fc87e50e621ca43a6877f0ece35448f282c52332007c03a838b03820e148fd4323811233220bac16923a205d46ae83030112) (ReplayFast.packedGroup 6 0x435a165c07d04ce0c0c165433386661b1a3f7c0d90fdd206615488178db20ce240ac3d30e85204e01c839b00da471404648118df21c341fd480f8c7e1b1a026c04d012d203629d8562901709d4152480984ea18e4154480187aa071a3fcc04501291fde134911e8fdf013c3f747f5803202523f9c04d01291fc612b85510cce0b0a3f7c255012d1fa631286230fcf15042a847e58a2e0fd23f0c34107051f7e30880be8fbb03b409d47dba2621cca3eac34d06e51f4e29d85508fa31c5c37f47cf8a82160a3e6c5e10aa11f2e28b81c28f8b0af433547c38252431410347bf80660dc23dec1dd03e904b6224812c8f731d0c86947af884604123d6d0bf03851ea609491f702cd1e9e1a083848f47176435f479b8f220fd23c7c55f06e51e1e859808a8ea71d4c113434d869a0d2c33542e382f6025216dc2db0cba0b8a3a8c75124060caa1a3c05b068d081603c82048dbf018436f4783822e41323bfc0cf233d1dee1e9919a8dfb13a437e477980fe46a2163c26b058d1dd607191d882eb06840ba477380c6328a3b8c1a1242d1dae1e8923c8ed301e49214767873e41ba037c05b00dd01ae02d806a80db016c036407180b601c22a9c66f0aa507fe02f81fe811f01e4047422780fa089a0b3c07b02cd05ae03d816a870b01841c2408b80f2022a1ddc07f07750e0e0308382871301841c4438780c20e1a101c05f0405081e02f82068403017c100412d80ba04b2094c05d025104ae02e812a824f017409343b980fe0ee2046c079011910a63388428884f19c4213422b80fa08aa1dfc07f077d1a6e336869a8d3f19b434f44258ce21092114c07d04511d96527902e8ec70c3481245558cde15522a6c66f0a99153e337854e8eaf20043d3475590021f2a35fc8110d7d1d3e40887548e5f2044397474d8ff21eb238bc7f90e2d1d0e404902a8e7f20243ef473d90121e1a39dc7730ee11cde3e287c28e571f143dc47298f8a1ea2393c7c50f451c863f887da8e3f1fc43e9471b8fe21f322fdc81d0bf51c6640e87d48e2b20743e745df8ed6177a387c76b0fd11c363b5879a8e171dac3bc47098f7e1f9a383c7e50f791c0e3f287ae8dc31f9439b40179016005a365c80b0ee91ae640c86b88d93205c35c46bf901e1ae235ec80d0d71195640a86b88c5b204c35c46018fee19522fdc7f30ca9177e3ee85de802f1b8400b43b58196016c1da45cf860606a4133832a8b9b016c0cf80cd042e00ec0be83b48b9703942e4c05d21bd05960cf81648b8f019c8cc45b58da241f22d8c05720a50f0e04383c28133020404c40978102025a106c06704190f1604383c48793021c1e445af8d5e172210ac067042908460338210841f019c107421380ce084a11dc085047508ce0428232846b021411a45ab810a410211cc0850471131635884c48aa31abc2e644c78d62131a264c6b10991130e35884c28277019409d409581020252049c0810125148e35785ca8a0b1abc2e744cb8d5e171a03ac06300e912be041903082e7020c0b94171810605c20bbc08302ed12a635884ca88bf012482a40898112331a1f4c08919890f860448cc08797022465f43c7811232c21dec089195d0ede39a81c0876b472c035416580f6038c0be8164868f145c1cf90468647151c01a43158076033438a91348603033489a42a18abe0dc214dc5e504b10a4e3df876884871b0c19b423789de29e20bcc13d0585058e3b5878e81d7202439340a181d6058c050816900c6198c32b90ad05be1aec19b824302f2427c05c87ee82f30c5403190ad0cbe195c01780ef041a08440aa80a904f601d41d3857c81431aec0b1833b01d642b404486bf0cae19840508cc31ada34d4683814901a20cbc0a78d9502f206d46cb852308be110c2898b9c82f336548568d0719e2038402e8d3522be432c0bd81c10e6a1fe438f8129087e110c8d58d968143058c11b91d111121aec19d80eb052605240a7829b00ba06b40bc80b9036a0c040508ce71a6e34e40708443068d028632b90ad0cc2117c35d86bf0a4606b415080d1065e017403f80830d6202840bb817b21a10a866b78d710886144c5ce8317168d028602e807f00ce00bc06f820d041e0b142b281270e421f943868781014203448828d7082f303ac0b186bb067647444448293053606b402e80830d7e1ac486581790336037c06b832305420ed41a3c1290e421f943868346876b34dc21f8443235634e2191c067079a02fc13d8782854303ac865817b02c61aec19d91d111120a4c14d81ad00ba01fc15080d1065e4342150c0eb0d7e432c0cd80d70d62020c0bc80df005e01fc0b191d1111242b432b86611ade0a841db91851ae211848d542a180ce09ec05f820d1ad60f9c1628d5701a6451214dc07f02c6474444480eb215a0a6c1e782a085370184682429380fe42b40448cbb227232c465a805d035a0cbc1498caf01c20a6c0da8cc707b20284383870b10121fe4398871f0392049c09482c509d60ef214dc089215a32c402e807f0d62432c0bd81c10e6a1cdc3fc87e50e3e1c3409480a1087e0f341ec850b198d0a4e0448cb91976328435886bd22d603bc6568259213e09048bb8a45036a289c2d785b50526331a11bc0eb215a08dc0b180890536330c6a58d6d22be34d46838149059203441978cf102ea053c38d8d9510121cc428b81c88537)) (q (ReplayFast.packedGroup 6 0x2cc28388a189ba1b1a044c0b70166018c35885070111224e1c5855b114121464288daf1b4205fc6d6485190a236940c08dcc90a306140be8da28ab7009c00c855b06e11f4604687d1020921368788cdd22061a8c449885109322132450c42f0d8d21361c580b5014a019c0318027003222847028f8b21e60dcc2ca884d0556432a450c38b00c6009c00c8395071a1e3c701485187161a8c03180270032126424788df10a2163c2ca910890a3214445080b5014a018c47b82ab051a37ec1ca8fb8a21323d41b9837f220f43cc7024b4f80c636f200ac015000a2d3a6e5c06500c6372a882c0631bc5440e4498e3121e202dc059848f0a11224e66e90f105ee438488288932205441625090f0a207128443451018bce158a87fc5dd0aa943f614f833ca1f3018c0328150a1ef02dc05985089b6b36d41ca839b1d7136d60318db7071a36d2879c39507363f5a5cecb9d0119404e01380190ab60dca718c06320260e54718500d8bd61b1a42ac0631c560e54806484d8b32165442683ef10a910961ff8424a1e3019403182f702b143b61468330954f0d0455350eb80ce018c1c9839f1bd543a6032806305923722449c31b11254386033806505b5437e272836ea1b7093c15250d789be1b1a869c1f10549434629c8582a197018c70282171f711b7e37a8781072a49a2100c6df0401431626f819aa17f0d041c783829ebb3d7410b8f4ea16b02ac0548626a1670d241e150af83c208323c6c3bb0c1a1c243c650a7895a05aa852c41521430d44335464984ca081a322c6450d82192283ec18f19d51ea60d380e502fa1ea283cc0d700e941be07781e28b7f0f942df8351078900ae033820f005602fa82dc6930cd54156297854c8faf138c292472185d2425a327c5d309da1c84328864f0fae16da390c4ed0ba61c84828404d8d8a065c02681949cd314e47344cd78ac6015c66b50538d26116a828c4cf09da12c22f7c5ef0a6616da1b4c36106d200d2826c5dd061a0a1c1265047892633423f3c087010a1f9a822c33704fe18c2821cde71f120e447c5504189421682818c5ff0ad91fb63aa87eca05f07f47c9502b8d121b5435350258daa12643544ea18cda11ec26b8ca49d333ea474082411f7d39a62c685629b3f1a243534d9d8cd20b0a688cd110a31366e2438d589b3319e42368ca49b2f1ff434d4d958db645ca6c9c5e70d8d36462a885050bc218926c7c60f0c85362e35f87fd0d3d36267508e9902fe39026c3c4d3116d361624884349adb0204042829f1ad9360e36282589af7020404184e5024206626bbc67b0d3532f627084811979358e05880ad010e020c6b18509098d35d6336919690ff021c04285d70bba21fa6b8c401084d16ee11185ba9adf021c04184dd081a13222b8c5710cd535b62f48258917f096405780a305551fa63f4852290ff230c3e988be90db21fc190886c9ad7117c19e4d6589da12ca6b1c0870106104c2644d5f807201b48e287689ab7044c0c946ed8dda109a6acc68b0d51355e37586548f431e843164cd599aa10926aac66d1949354e0c08e689aa309dc0ef820e9a9f09cc6a44d4d80a2025a0f3c1e503ce19aa6a5c07d04ba45fa6a4c1d7041d351e1ed83450ace0e226a0c567070d34fe0728d0c9a7b01fc1ec87429a7309ac0d8911e84a3036412880969a6f0e6c7ed4d3584e2093c699c1d9046534c6740803f1d6d34be2ec8cfa9a5b14bc81f4d2b8aaa34a681e869a9a4b18c4375880294f329e41c14d23a30212ca690c3c30a09346e01c808c9a330e541c34d17895a0ee2688c7370d911ebe02187ae9a1f03840728e369a1b01749364d0b80ae00d2683c5431a0b1a4433547b7836603d409d472b834243dc09547218e56208c3db87210be216dc32686ce855b036404b42a7855a02a41534d0387ce118a680c6b719f213bc3ce8cfd90361b3a356c49f0d5933ee296854e99f30ffc234842699ef15b438a87c699eb1b543634cf389c21b1a678c4e1086933be34685950da21a9a676c413098933ae077817099cf19748454cdd8daa3372672c4350cca158a671c40d086933862f086c699bf0f9c3124cdd85ea0ce266dc6d10d8d0dde2f3864a86db0db4010837699b3014466bc34906dd335639386c899a713b4267851899a313742068436896b13dc25a4cb78ba632da667c40d0875332e2cb8562999304dc3498464998f102c21c4cc589de11c428c4cc386ca10f2660c6d70a5132fe332856300ae0d2c1b74cbd881610da65dc693026e0b7a65cc7ff0d3532de2f885ba996b1b5c3634cb38a76132a658c6db067131ae1b290788f8331ac3e04caf900a1a623d0c7a1084d32b636c86c6995714fc29e8034995301fc03e85d30b75329e0a68194994b465434c45b5892a16d2651c7ff0fb132868df87b518d71ffc34c4bbb8db61b1a300c56d0e3e18023edc1c10fb6022a5dcc05101292e76898877c969f0e14653806e968b06140454afd8a82132a195c261065e45fc149832a95f7138c0cd4aa7807a0e441c28a79994e01b2527c1b301ea05c2293c49d0a43149c361852091d703ec0b848e981b616c21dac32f03460ed2446c2e90275222e0d682c9024d222609d845702b522160fa82b5058521d60648041011d1f4e2f187d290cf01241d3807486471524191483787a60f44803482989ca1b1a40ec07d04ce) (q (ReplayFast.packedGroup 6 0x37140d0850d01c2019c6f58daf03861cd4445d0f5111536be03182a1014a00646d6c17b030a02546d44dab80c6377c6d58515117136ae031843f016e02cc2848e1e9b1b018c6ee838d1bbd35c60318d479c420e3470b4741871a369a1f9c38d1bf90a861f982a100c61d046dd8e0499db0194031838d1b851d061508741029a36d247bcdeb101f0e346f447238d1e11921f9c39b072a0a843a08fd7029a3ae2150c7410716009c00c836f086223dc150806500c6124c24183951b560fcc6d743338e460ccc40787d08dcf1b9c1fc48f791ee3afc074c38b01d123de47b814d0e812d3e2fb856a91ef1d040318dad086236cc1ca8eb291eb009c00c842f06dd232e4658e05073a3f5a465c397071e380a42ac6790d311d063a082c110aa0e541cf8eba90ab018c42a8db68e8323d41ca839f1fc11cae7fe839d201d10ce1c8839720050fce28a844911bd0a8647b839505420fcc39588f70e820e7c1c5839b08663fe23a0c6db0dae1d041ca87d1073e3f1a3a0c3951196097c10b8b4f019a1d025a7c065073e3bf247bc72b05420b0447a4433886614a247ac0631c0a0e4c70448938bd21b1a418c1a1039110ce013801908660dba3e8c0b5014a0aaa395c2a107e61cac3e8838b00c60e340a684931126380a3e8c72b1a8e0a823c7c4d11ae11cae1f982a107160534249889321e510a61ca8f6a87e70a843e8884d11f22d3c676846707e623d41bf867711be1a643fe879f0e560e44233848311aa10a426c811310851cae67682a1029a1f4442688f907e623d467684670cee1a643fd881b169e019c0318de70ace1b3a1f9cced08ce2d3c3e8884d10620a841c5806500c601640138019072a36346d8814d08621e3c6e084a306e610fc6ed858911ee0fcc1e8872a9b632d3c1ca80631b6236ee1c68e029b630a840a68cec9b1b0e54031814d1c1933b66768d8c99fb1a6467e87fa9b1b2d3c3e8884d11f2018c46a84791b1a36b41c68e129b5b0e2c4494d8d872a2d3e3e8884d11f20a840318b4f19da235423c8d8d1b4738741cd8ff89b1b018c0a691069a8f018c0a68e04969f1f441508ced109a23e446a8479169e0e2c0a682c71fc533b608d82a0969f0b047f048cb80ce43ac7cd482f873e403a150c38b004e00644178db505423afa417c3950fa2018c41788cb106210fc0338db100ca36ac02c83d11b5e034c39548cb80ca018c244815290ab0e4c6dc482f80c636ec03283bd0716054c417851b0a3a124c6da8b4f20261b1a417c06321ee36ea3e8c50d01111f163c0911520d6447c00581288f5314bc2ea854e8f1f019c0318def029a379a3b4c6650cb21182391c0b5014a18f42d385eb05511616296854c8b0309ac39144538b0a19642c043f180724392163c02700321e3a044c089058e018c70290f307163f8c074c02700320a82044c2c700ca02243b48efe81130224163882f016e02cc07485091d7903a6044838b109a0fc416387a908a6128c20f80a5003200ec07087691ee206843e28e8905c6019c7ce803b016a041438b80e90e6a1bd40e08301065a46947e447c5830a1f423b4c08921ed115622a8f190302399a22ac18502fa3972229c39f016e02cc2848854811310fc3d4839b058e0fc41c5806700ca009c00c8025105e114c04483731b6a3bdc7cb80e11ed61dc438e906b22621bd41808fc30ed207d2229c06500c6120c0a940898112232c1cd839f1ff23fec7fe845508a6155c3e24769847a09543b48e8491970e7c044855f1c62403c22a84530ab21f12463c6750d9d20be3d4839b073e0b1c1c5882e8e570b24135872a905f009c00c814d201e0a847fc47a9909a1ea423d88ca8f530b1c0318e1f0f520fac1f880b7016638740a68db71bbe20bc21f8508905f018c0328dc5034203840338deb04d634323d4c063016e02cc03f807b1c36374c2adc4bf0a0d0b1e1f788c7072a0fac05b80b300c60b1c7188e0d21ee10fc283839500c60e4c716814d1b7a372c71891050342129407087a90252375c38e84bf1392369471442c7871a0e541c983eb07e202dc059806500c601642ad86370c7e36b41638d8d19da14247158e0b1b9238040a68dbb1bc203840d0882f21d238cc13190ee99db0fc41f58393072a156c31b863f07160e346d682c71b1a351c6764d8d894a019c032806300b237c46df8df51bca12fc1318ded00fe0d141dc81630e2206846ec4d47882610fc25280631b1a12fc6e68e2f1a8e38926c6c06500c638cc23285670d261a3c87488729a8f0d146a38d8d077133b61c6839507260fac42680631c26380c6d18e14858f0e2c1f883eb07260e541c6855b0d8618dc6d6884d016e02cc0318ced0a120b1c6e68e031b47120c6d142c7816602dc284843f00ce01940318dc71bde0b1c6ea4dcd8906224a676ce2b1c2a1314676842b094536b605b80b300c6141c7158e0b1c2a018c03380b70166141c6f88e3304da01946e48059029a36ec6f090b301c20684713807f21d243ba2adc38d072a0e4c1f5884d016e02cc031855b1c26380c70a8da30a0e103426e814d0875368e031838d00ca0e546e183931c260e2c251814d087e37746da81a101c204a438e89c91b4612943d48dd1097e38446d2c3450771368e05b80b30a0d34fe0d38d3e9127009c00c836e8ab7009c00c838b06de0e2c2ad83930112224c42a8089016e) (ReplayFast.packedGroup 6 0x22c603588b08f1b19e43c6476f8ede1a626cbc5330cee47546cb4e1d86a20d242b14e199c22114622888209c2f105c01a47d98cea32e43ec4e038b1614e4701418d837e0632708c67d0bee1b3a701c6890af938067a985151f792fc62f885ff17e137ee25083a8979711c423d8bca9bef10048284ded8802414433a8dec9beb105c3354df181aa071a485c90b133640bc49a4d379a6e38226f7c6d70a4937b683f869a8fbb1f740ac4d2d8baa34b25a5c317169537a627785189bcb0c5c5b14bf586ae41da468c8d117e9378623a846917b9203e14f880e9bbb0bb416d46b98bb21ae26ecc52f196d375e33a8d74996f19d481f483980d620e2651cca3196d22a603588a8831706fc0c54dd588de31126e9c1df04ee08ea6e8c47508ee11a45f04ca584f2188a3c6c47119490f6e1ed878c911306dc444481d83522072165c1a905950d1e06783469117033c445474187ca1d02074c3dd01d12d3e33e8b4e8dbf033c36f4d3980be34e2680c0cb03851cae33f8d008be7033c2f9443388661caa327c5f10c9d37360d590a69a830f7c6a04dcb819202325a2c03f168912d620384b49b7f1b5c32548138192204a3bdc0d30ef51bf609286fc8ef30f5c3bc4d8589c23612423c057108d1f461e787d08ab706d42ad4daf836a0cca693c03f1b5d347e36c90fc9a3b0be481245ef8ba617ba67cc4d519f105d602e81749a2b1b4c82b4d1380f601fc68f8d1d00fa34548e88d13245a349c32f86571b7d32ce2f18cb283c315cc0f04d9b8da6366a6e4c1130e41370e02290788b5709dc2d540158ace00526e0c3e704f202fa6dfc5670b0e2302431cdbf10c2178c4314dbf8bd6179447d4dbd83ae08326dac48d08b936c62ee8cfa9b5709cc1094da7a4d600040078a789b1b0e5c7cf4d7183ae08426a9c66905c10ed601d83b48fbb1f740ad420187ca09e42e18620802b00541004649839e192267ec3070616254a47ac4d111e933de7f48ff50b663ea2676cced19ee17646174cf7987633b62e985d5186123d626c896a8f5b1eb46a98f1a91bf138421b48d58bb234bc2a7852f186904161ca810491a317dc2f88bee91271a4429c857c905f036c1554767905e1d9c716482f872a20ba3f6c7ed0c61222e1cf851707f51fe606b87f8908f093c2af884383b207d241fc40d0989081606483d5040920f6335834d1057151401a48258cea33f2407c6d90c8d1f461a183b88e83170c1e246a381fa13040f1455b87c6156a30fc4e30c3b1b5c44943f38c3a02f430f43eb8a5a34bc2fb8cf683c3196432f866503c20dee139820e81d301ec030844103561ba485f40898112235423888d0811311dc23688de80d701ac1ca808900d60dec0748dca86f70e5467640b58d46169a044c0b507d60e2c013801906de124c241806b117222d42248088866712fc0b943158342034468642a18db20cea05ac06b062a203c03180b507e6097c6da8d8d01a2068415080e100b21d0419981c906f60bcc415474180c60c5405a806b07e60cbc6c6437b8e6a1cc487a874306f604a205ac31500d60a840318d8d0342209405a87d1047a0cb412a8741007e1f6e0c280c50fb520960358063062a0a846b88639104a0f7c4078d8d0342038400c883d01a620fc03e80791bee09446d3483f84da0164854483d871a01aa412c38d1c31203e0338063101d02d605a80a505511fd620e866a8f5b06140be8e6088a31ffc8c343eb85420404032806302a50c561ca806a86033fcc7f385b31f4d0b1e032815683f306bc2248128820b0e6c7fe406b87d60a840358f61020a3d5c0fc8255014a006404b41f98076399c06181f9058e1bfc045823d016a02946df42c780ca3b44070806711163d320fcc0b3004605ec1634105854201ac1f580b3004604140bd81f9058f05c422a41f985420fac0358dab020b019476880e100ce0c547a6406b8fea01ac0d183eb0542032c01d838b00ce01941cd833303861cd4379871703f20c0476d8f97020a3e7a0fcc0651f863f2c7728105858e038420f810480d736d419983eb073e0e6c03587f50542032c01d838b03f203840d087ac866714346d841f980c60f84032802700323bdc77e8f010d46437c199406b8fea0a84080806500c605440a98467104a0fac15080cb00760e2c02c839b108614342498489093e36f441e883f108e06941e983ff0cf2070c34c87350e621fec37990f50e861e94035845102ea07e403183e100ce3e5c7cf88f50d460cca6dfc2f305491fd6150818502f6029403280190fea025472947f582f60a840c280a500ce00643fa80951cdd1fd60d082a102f60fac1cd839f030a032c03183e107161fd473c8e851d163a1c35188f5066639dc13592549b7b119c2498489093e20f441f884707fe19e4657c44d0e5232ba421cdb1108536d61508db3820243e26d6c26d04ca3ec26d5c17b0feb02943fa43eb80c60a846d58ddf07d6143403180651b8a0684070812921ea1cd4052801901a636b40e143eb80c601946e282a11b56377c0d080e1025243d439a80d31b62070c0bd818507d636a26d8c51501110fae03183eb1b6237e21f5c0d300c601946e281a101c204a487a873500ce37ac059802300fa099468683eb038605c40be8dd29b5f06146d74db1814a006412980929b5f031404642e58d260b926d5c2a100c636ac6ef80d300ca)))) (q (q (ReplayFast.packedGroup 6 0x1aec887819503b600d48ed816f0cd631e4339868f23b21a643fd881b104a469c11b8a4683b700bc0ed81e3107a47445cc51f98d22474c33551f7a3422ae230bd1e70a721624251868f23ee095406c82a50c2e09cc2bf51f7a3ce128c34785390b1207b46e486450c2e08342c151cf8c963bdc8e751f582160b0a8f9c03b00d947c60d08d0c8f1326fc3c451a98bce08e48f28cb2973310348cc4b5d972a0c5c5a191a916b92d0e5cc83171685479e02881f1055a479a8f7c2e5094547b63498df4a3cf07c404085e70abe191432586c323ce33641a483e51a9a42cc0528121209205bc0ca51eb8aa207648f251e78abe179c0f8864500a207b42ac91e5216a025a8f2c5510c2608ca8f1c10b0069478618b8a2aa3b70ad415b8034a3b3468452851c9a39a47228ebc66d1b15474e15c91d2a3ab06dc0ac4413882646628e8c501081a47428e9c2bb006926fe18d8321137d43f613d820e96e743f45b94f459f6a0c0c7a251d18a02137c264816d0a120f9c3224ab996260c8455c4c7189de31c28e5c4e92331470e8e18b9523952d3618b8b4ca39b209418b91fca3972e3c8e4c825238b472419091c4a3932adc2ff8ab4a38b2c3c2ff8b0ca38746848e0d1870ff60c5c18d881b15423e7454f51af9c1a3efc10b8f92a35b1a4c20b82bb0cd5426620384f72131464e36783212325469e8d386cea35713948168035021a10da65ac4e3196946a623a8b24a34f0c6c18b8a9b09da2a6284dc693213533a633482dc999333242514af7862e33a2570caf715c12ece23b8a94972b2e545be8b9908ea2eca5cacb9508f211dc5b951a588f22c628d1cfbb065e3d8a6d3c0611b4d2aae555832116052d365a68b58a3430c6c56b519f88a22e3a079caad1a462aba078c0f101e619aa340c6750d014676272819aa337078c0c94b4d9a462d328ccc4df0985465e17882dca32743f458442cb839e0b2a8c8cb09160e37b4581518f84ea0aaa228c451118d29be3a5873094af138c5dd4a5594aa11e42368a5694ab29bc2398a54a31b463423c846d17b946365e8847318892e465b684731721462e2688c1ca31317c4692869e99831274660516d822606523d8c7b10d792b9633f916d0d9d1a0633f868115c9427634486d309364272691c67f09ee101c69186cea30b02ac285518398421344603518186ae2f22624c401080e31228bec4e5086d45e629985b8a2ef11c4621478d8cda1e328bac68f0cd620ae2a1882aa2e3428401a516da2fa113a41ec68f107945ae06981c69cf339e42a7516988e211dc5374ca188e2328282bc4150a86415a8b3c6ed0d3d4596043922e8eab1d546974edb8da21a341758edaa2c3014c0e9515f851a18c2245c48b0d5508de2768236a1fb13b487e515d8a5e16e28adc1fd0ad945661f185029d6700cc20e4e8b9d163aca717c66f1c5d42be13d90aea2af02ac2844ca18cf232828aac4152091454e1468a3c979b176c2fb8bcca29f0a2c14489d0a2970bcc8bd51398b3244e28a4c2890c61450e20a866aa28317c487b513f85d6425a3d8c7b1096544e625082f920bd38462778e10a26f0a344d5513586d2158a899c2f10d5544be1458630a1871afc861512787c60f12665c5e71995394e7298f9b84f6083211ac1d9046934167cd8d04a24b2b4c6e8c5d714350b9609b82e49acb007c019836e9a0b2ff42678bfa98f314e46824c5d88023592620cc270bae298a5e6c28921ed2f2e144824695ef2bdc23a8ac4972b2e5423d8b6c95b72b6c23c8abe88df2f346e88bcb08dd2f365e6912518f12f366208c5d08e62f32892c46d08f22f6263ccbe908d631e2237cc4908de2f52891c0ab0a0544860528034a23b066c06b8152a23719ec33c8aaca22702f405582a8a223133c565423584e208d2887c349078944362f888c6a1cb43942eb85d314d543ee02e90faa217442c64585d7150d442e2e985db1509442661e85d714d944162eb85d31449440e2728115092e10f287ec4ef173543de6929186a1e313bc2388824a0bb128482e476d8eda0cc2872d0e5187543ae26b8972a1d30d241e450e58bb629a286fc4cf1839062e26b818aa19711c423d8bdc9c4b13b471250a99842133c61550a795e20c6c5d750a18d221514335507f89ee13b463c5079970a133c5c15077899e241a4abc955099e255a639c4f718e540f681e86988fb31f6475c50658bce14e42c48562a0af1a3c3355029892e10da812cc2309ae25ba809cb8509ae253a7fcc4dd081a015c029843a901f17a44074c4b9896133c269897c9897312c26b897a9a53175469490549fcf177435f4fd787fe31c27d8c4d91f61389e71386989f63134426a898a9f3b17fc33e86ce9f37134426a8c169ee30f943204f4d89de1b3a78dc7150ff53bfe2968677207d3bde8ed864a9dcb47b432542e18d220b8266ac67119a93b6e2c786a69da319dc34d4099809e026275fc34f21413af62c484530c8a224c8de4ebb88da11dc6394e8b8baa3a2a75cc5330bfe16da759cc2f0bba29a2745c5d714c93a26744896709ae2ff2744c4d509b225b2743c04f012939e681e869e9cef17544b74e6f837e1dba730c3e50c8d3976648846918f5394e347857c9a2313bc6884e3388da2612718c46d18e938be29785d51c5341942a74e278ffa1ecc81447c18f821462712c4ef18d9388623d847318e9) (ReplayFast.packedGroup 6 0x23e28cdc443088a4052376c6ed0d3146662248a78a32717a436c829f0c8546463fe91858f3e10928bdc81f0f9234ba8aec2890bb643da47cc36519c523761b28e68811310fc04488dd08d223e20c5c30f03150fae33e83ea8dbf0f4436f44878d16121a444c4e9111137d62f08df49f6317548ae4c4b9f62312a82ac5d520a92d160628b4499c7137467150358d1a40d2877c05d21dd0cae0d1832a8fe3093c3f847c580ba1f128b6c1a1156d45561cd803d00d929e636f839520d61dc4009800314f134fe03d8d3ea28701248484fe78cde3f9a892c48d0761448633786be890f121c352510f8926237a863c1bf09ae1462772cee50c8142ee05c80bb0c4542a62d785ab0b0d42968e991eca0ff196c32e80fea0b7035c04b50538a7a0d8c2b14b7996ee17fc5bc4c878cce196416f4ae18d22160a0edc1db15c1009e0f8802698e341fc6388c86a07310541a950378d26450a5ccc1f317313f5e1598d06915b22a4035847711592e465c8846d08f22dba75ac07502a538261b1840f087537de2eb8b329beb183c2d74dcb8bae2e2a6c7c68f1be92dce60384d5185503ce0438b72804f03cc01381130335356e18d83171429336605180af0549315605e8cd896bb09c413a85ae957f14ec2f3860f157b34d42d7483d84e208ca079cc4909c613945ae8c491b1e179c27180f3107a312434f87fb1036137c2668675157e37dc55e8824957f1b0c2f68646907b03cc62484e309ca137c36180270bce31542db83c3069e191c2e18abf172a14ec41e855b1ab52afe2f683b31b962afc5c74dcb89c61a7c3fd881b0ffa1ecc27284df0cea372c6fbcdc9234d372e5c28b831bee2dfa5aecb9516ba0c6c6e481da9b1f37248fb4abd9b1e2af45844d8f89da2e0a5d7c0570ac52c3e2f385891b1d2b6e143821c81e7137c62480270ce603cc8bd8113056e466a079cc490ce6137c2728baf09c6009c160819303c641d48328dc904fe03ca339c0b9218d03ce8e180f30ce630ac2768ada957b310458740f3971e2af407991b903fa0c845864d8ba16a202a66cc0ab054933260208dca994f076411c4c558bce18447308cb298931b648b94baf9a6a179c29d85b70b5e18e466b4b73869200d25a6c3491cc20f0a587c66d1b160c245314adb96b20c845784ac58252002c3a14ab781c204a2013c02703e2013c55b4ab98cc6452a55bc6d9012e036419d488987b220da1f0c033005e1ac40f180bb0797499c0504237869e0f0a013c081004e08dc1e3c4e5024210ec21e8669081a103c20882c32092329c05981e283b72b6c23d81da877b16ec8f69154852338247dd82171f1d08de0138dc30bce18a411b8cb505220b040b4429187960ef402184e30a1a05ec1488195215a0f841e383d1071a03841fd810321761e4a283c0a7230908de11b81f10a0e222402781ed010218548908096876b085c1da48898a0e07c401385e70a76158c0278097015214ec26f86b10bce07b436382330c6e16ba3ecc4491a7d141e02787d9046e07c401390651b8602042f383c9012e029405380ab01b242d428386470142191436185572092042c81c819501ea22245628b8f111a16ec22e91c9169a2c242768b06911b119c22e846e9113372433991a08fb308dc0f8804f0b6e025c05583c28b6f14ec2f391eb196508de0f8802720ca179c29e8563046e1ac426f86c70c6e222420c86b10b6e11bc5ca85bb16ba1f648e045bb8566416a2dbc419111a372455c91c909d246641d991c5230e1ff485b85bb144e2c3458785330bae16da2ddd1870ffa42dc1909125156e16ec50b488d883237248d091cd0fb313a48cc83b306360c5c8928aa10fb22a7a444c3c1196508de11b846f082a2e5401981f10042179c013853d0062419404b80a9014e02ac06c823303c6141c41e90b5111120f623784670b5e17b4829883c846f07c42f3802720ca08dc4464b4d999247241908abc8ce747043668672911b00840188097014e036485a81e31113191c361916c846f1abc01981f10042179c013853d0ac600c48328dc3012e02a405380ab01b208cc10781e30a0e16bc3e985ed0c6e1b1c0c88889094608dc4468ac58946054a55fc317166d22261a783b311122e3c8cf919106422af415991ef20a52af655784ed156122263578889214a1a4c41e4889856620f68d086738cea461c81b91a68c2b137c20d816f0c2a185e89384c88c2b137c8cc84c5078a05bc83445cd98923f5c62a434b9cc244ea11bceb51e6a38247dd8f8f1ec6468c2e641db957a2afc23b8ac481e7274c27689d0804f179c8f38589004e1b5c0f891ce804f01440408237047a03cc8d5805106de33640798237047a479c2c485e700a2370c040802700620d2c3b38ebd1a9a185405380d90c96028436181db08de14248cc81e3032a0b048d18b731fd5076e3478461107a116c15e82bf05662222079c237047a479c29c85890bce014404084670c2e13941b184310856353405280a701560364322864b0bda183c35d910f032a05740ed803523b605bc3358c790ce61a3c07990a9169a2e8c6918bae81e71a643fd881b234e41e48c980f2a3570d8c6a680a503da46aa5ccd04923b647d211bc23703e2479c2c48dc30ece294a11bd1e70a7216242f380510102119c30b84e506c610c421581f11a9a029405380ab01b2191432585ed0c1e)) (q (ReplayFast.packedGroup 6 0x44103400d801600343e14df18c5e37c2149c32f0e861cc48bf8293058a0b442e78e351c6e43bc0e080df241d1cfe21f84490e7d49ae2bb8e4c9ae70f4c6b94ac58f2a1e4487a8ac4a4d3021c7238e4d0bea3912931c5650c4a18e4726525f80c6036c05f520f82f605c28f4c1a304c21d0a685c07d04ce447a3f1c3d11c89188e1a68d0a8c0706b437445f5a4aa17d49078e3e8beb068c3f18e4b01a60d1403083cf00fe180c1c2877d222a27243ca911f07761a2c12d85a90c5217d472783e70c45180e06d925901a60d1403083cf00fe145c3f287930f221e5c4e487430dc20eec12d81c90c060cb48f48e4e8fc7034c1e7851507ea1e5488a87e2a4bb1894727520fa41e06846c48e34a41f077c030807f079e034c3a18791241e034c1e787e51c91496e05480ab0c49077e12d825d04be098c71e8e3b03be393a92ac39324b11f8e8e48449088238d40a28e488e7f04ec71a44f18f3238ec0eb80d50e7e1e443f191150e120f7c030839507f613c42b28d511c7a352c0d68e35042249461688e4089e30e541ef876b24760e1c92a8e4709e2156c72550db84e2436a3ccc26d0ace0f7c06a862f002a3684720814f1c9238e492383930f2a1e6488a8709070a0e1c306833f068a110492852599c92483e0a78e40802b03541368217072a00522adc3d10ab61f8c88a83850682483c721455b84c618bc06a83d10c1a16a492c8385222a1e541fd850d0ab6495a92cc33f224d483e90784bf24af06a471b5255801e098c31780d507a201840e352539aa238f2928c5a91c8e449c725524f8286051c6d083971c9149360d18e389cb3032c71c4e138d9a392a6c4c1431c8115c62ba8570956b0e341ca8e12956739646c44a9d953a2acc1908b0a953b0c6c18b8a9c953f2ad418d8a9e9ab7356c50b8321144d2ece2888ed4953747dc926831715360c6c5d9524d955611dc55883211611070606581c0a4970684222812aa48f0f4428b839307f5490e07090ee86eb015c1ba4d5f8186357a91fd23f07ed490634585b3247f1e4c4e483baa47b033c1cf83fb1a7601b291cc6891b2f183c6cb52379a1a1f1491ac013070546666d591ff1be93d767a58f911db23e2c6f383d32331378e7ae8de295370c5c18d8a9a95232dac18b8a9106362bfa919c1892099270618b89c092270c341878912953f0c5c54f404b809601d2918c4b7241d330626c8c0090f30c5c43c48e389c6330246bc087010a1f32469c8d308da11dc47148d391a611c446b4e9d87fe11b42134cf38dae33ca3d6c7ad1d3922ee2708491198522de45d84cf116d237e24888de85370204042829a89170bdc245522f8d62136c363522d8bca1f9a731c65d0cce15f222ac4551cc548ae26d84c89b2302c40578087010a3642914c17f0385489e88a8384a44b1e1475152238be245723dfc5390f7d41562f48cdaa07b40f482a522189ae13544bf495792ae135c2698ba4a1bf437c613521f810a021c3e94d2b8bb218c228fc48509f6147a259c5d91a550bf617e84b2a43b44c46934b9d81922e748e44ab7835a2ada90dc0cf22a948666e18152a42f17948adc5410b5d1a16342915aa42b084c6d5864299df38741e24cb985d633ba3afccb90ebd1efe8ff8586803f007c3df50a5a14a00d20d5c1a7033e06ac76a50938d26424a450c6b11141416e27688c6a03b136c27181729d4f011482d4df58a8237d272ccea7242a39627d0c63904013ca6272843a9e2f183c57e4ea7830a3962674c65b19d13a9603e807b1e512ad65868321156900561ef80149d47068c06987109d3f09e411d4ba18ce2136435f4b4b96962e82732cfa12012159c80e4e5b9cb606040be8e649cb7396c0c28f169cc7398c72247cf8c461f3c3124e9d9c923a7c0bf8ea69d373a6c0bf8ea29cc73a940bf8e9c9cb3398c0be8e58a42b060478a521381ca04a2908c1e70465483e1f190b283bf077c2bb820ea4171a5c2d352098ae619aa05ac55f0169481e1a283d70709480e01c806ca403138424985289caf01f403d8e568e171c2c38247cb81a61f2a8ffc1df04ee08328fec1d323f70acc1738053058547d613a924b08c51f961c987e4a387178c8e1421384f6084a345c3cf07ed121e369848689171a2c24551efa3b600d408382c2a2cf0ffc236916699770acc65d51ed8236125c21c51eb8242425a8ddc6770bfe1b3a1a8c665098a13241a89126a08b0f8c1e14e61824233425adc7eb20892bce5ad832115e5365e2a0857e9953398430884ca91cb07dc16e47518782130a2f7c41708c116e617390968ad707c447244ab86161afa0eac5f10cea19b4299918708a243dc8ae87fd100606c41468283051e42dc38f8ca90bde16e42b5856d07b201841a281fd0e2207540b18d9709560ee20eac2ff03aa1d448dd433b8be20cec13f90f685430a7c15051e780ae03ca65dc2e91975464623691910d3d47662b38fe2a3a303542d98269079e01ec8ef9129060608a28e7c1af08862ada85fc3dd217d47361e88445217d47261eb83450705471628981a51a0104b60d7812c994b170c65251c38a7616ba41fc4dd107d219618b886488130384204844ea3830ecc26551bf80d622aa6eec06700ca37728d5c15f237d40a627281152051469e24b8cd0a29b032c0e0914d00d946861b28cca90df13bc43747c189aa11dc3e0519f892e) (q (ReplayFast.packedGroup 6 0x49741e882c921dd07fe91d8e4680df00bc03781ff250e0dec71f41ff82ba01bc10a802f052e07fa10ace450456008c014802f016a0f341ef83dd1c9e392c13d8215017e0aec07f841b082e141a037d25d0aca39342b9857700de391472783df03ff08ac71a807b034e05ae06f926b21dd01be7228e4f07be08ac71a81a700f6017493580df006200bc05a82c5059638fc943820d23fe477c38880bd1c7a43743c2830302d6129469092651c8e0d146e6838903a2392a002c06f000a07fa1dfc50d0a110b2e139802f24ed0a5e16282108457391416585711c9e09d471f827b1c761cb402f80f51c6e09e471e8303039e4a1c1df807b24d6037c72081431b42493c0388e390dde1bd437b832f0e9603ac3a186e10eb20a5c0e4822b02d60f5c327472d842e4a322b8c72d059615c471f82731c76017c07a8e37077e01ec935928123be362472c8da08e5b03d471b82cb0ae238fc1388e3d060609cc71d81cf077e02f493580df006244a486e822b02d616a42d984a524ca391a2b8c4591c7600bc07b80f9199a393472082d1042215e490444598f3239121dfc0f524ad0b2e94c8e3b00be03d471b807b24d6037c01781a92536497494f872d05960f341f383e50e2239147258e4702c612b46e6834506064a741df42cba53603e407b8ccd059615c472642cba53e1cb494d925d01ea38dc0d492991c76037c018802f0fc64a8c1658e47254208ec8318e3d094a1f0a165d29b2546391492e80f51c6e01ec93581a9253238ec02f80f701f21f8c3888163068a189c02f80b5199a16a41df84a508b219ac2e082ca88b3116428552a3a536497407a8e3700f649ac0d492991c76017c01887e30e22058c94f872d01be00bc72592a31c8e12b46e683031c7a08ec2d483bf068a3912951ce37078a4a8602f85a90b860b2e1658e3ca53f497407a8e3703524a6471d805f00f649ac3f189b8a537497494d529d8b5208ec71e529b9c9e4a047228e41253238ec2b3805f01ea38dc03d926b0352447c37991150286493c09a8da0a5334944017820ca4d749ac1378e4ea4ab0e5492a8da0a4d7343c12d802f24d549f60d28d72a4a706b402e925d24fa4a6437786f321b2439c09380131c8a0f443b58d0b0aca494a94cd25d252b01b41ca8e44a4fb06b40038003024e1c946a787850aca1dac722527187aa09bc88f511980be38f403e86ef249a1d0a383ce4507161c1c2b38e3b24e223862fb877a8e0f14540d284e91c8a0d041e8838b24ba02d41c28781222a1c1c3ca877b1c9a0e9c7248521088213e42fe84a5223203a44708e3721621172913ce431c8a0d041e88061010e0e2c92e80b507c649f47278e39252a018c06d8bab238e38ec71e85670346489c6855295810e49f47278e451c86368494c856525294a661e8925d154d49f61f18e451c8602d413a925f075a38e431c80b507c609d492f8da107a2497493e8565154d49f61e8806124ba080471e807d0346099c93e5297819601b2851c1b107be09a403e929721464a562b39294a14701f413483df00c2497438887850e861bbc1ca90a2a52f018492e87110f0a1d0c37783950aca428e851876aa233497403088e91c72390c0d28325871a4462114c273055208f41f18d031c8e48ec3be9129049e38f413485b30be60c941144d038aca340c94acd4f1c75340e2b285671a06393a949c7c5070549fe05a825b04c6497c71f40b5816a391293ed11f0de6455292ec0d31c71343e1358e3a816b49f471d805f033a02ec05c83d11a1e38d40d981b71c6e392c71c826b00f6034c88f911524fe36841ca8d730c52497405a84411c924a547279293070a0d0472683a11c854a5693f8da1072a49f471d805f1a1e38d471c80d307a206cc71b807b033a09ac88f86f3222a159c09ac06d000e0e1205ad27d1c76343c71a826b033a06cc71b807b1c72034c0db8e4b00be49fc6d083951ae618a41e8911f222a04d405a8567252a393a05ac3850682390472680b51c854a566878e351c72034c0d98e3700f6067493e8e3b00be09ac0db8e4b24fe36841ca8d730c5202ec05c92938aca189292ed27d1c76343c71a826b033a06cc71b807b1c72034c0db8e4b00be49fc6d083951ae618a41e8911f222a02ec05c925ca4ff343c71a927f028a04d2947c38d0fc104d66878e351c7206dc72585151c9214841c98441026a2f6293fc3d11a1e38d40d98e3700f6067493e8e3b00be38e4069826b223e44540db8e4b017602e41c58d730c524a4c724844124bb0e1c6a0856524b9343e1e8927d1c76067471c80d3251e112472581b51c6e343c13582c924fd4a4e1d38e4ca51f38e41e880d314f2368492c8e3907260f440698517251e1c94948c70d07e94a3e93e8e3b0592492a946cd891b414a2e72392898b8608ea943c0d11c714a163668e4ea5071114722526ba4d6083a940c3df1c8949fe03d90eea4fb02e493dc7211b7949e612782a8a4ef0b14106527587c6392a939c1ad1a152c7618b8b1c87770f3c1a183baa4e30d0406983d100c21e543869115070a15946a88e3d00fa09a40d18710a4df0d141c2470f8aca1c3a936c32f03911c3e13b8e3d00fa09cc71f827b1c9e017412d80bd017203541ea862f0e22477c38790dd0c1a16cc3668e471c96142c25284bf1c6e343c3e1c30302d500460d6805d0592003488f914522a2) (ReplayFast.packedGroup 6 0x3462012c011000a07046d08015004a38ec115868f0dde030405280a3001a33348aa8e43237a075c16b8622804b1bbc0028015002210fc06081c11b42393472081471c920e7c8aa8e43108e38f41328e4507a200669268da68023004400ac00503820372008c0051c8a003405a813b0fc60b1405580a9002238ec00a856724c6393a00ac005018207046d08e390346016c5538e431c9a211c09a8e3c8023003405a9251027500167228019002238ec12f81c11b42085c94380b5002a00141ca83d11c9e009471e808504f202fc0328e35035a209c02d9146804b004471d807d07a207046d083950032097c10b928700b649348a3401180324a1c0e08da100b600346668067004a02bc12d827b04ee393c71e807d07aa18bc72283951c9a075c27880110aca15e430686cd0b6639047258e470056156c1928e42802307046d0802504ee38f46b880111c7100ae15e8622804b393400c81c11b4202d46668e4507a235242b285770af215cc72782630c5e39042788dbd05a218341678e350b521b3433581ad1c9617cc72383e3097a459200cce3f03be391414980b50032391c0128e3d010a471c5d58e3b00ca38d40e08da1035a09ac2f940259c8a0a4c0e08da10032391c01580251c7500ae10f8e45052607046d080191c8e48ec3be89c903be393405a81e100562eac2828e4f010609a42d987791c6e17cc0b0888e804b099492685f2803300640ef80b5010e2eac71d8e45052600947278275017e019471a81ff194a38f20ffc3d10382368492e805b249a0b2409acd0b22a21922012c3d1038236841ca925d0526016c1368e390346009471e91191a16445409a402584e249e200cc1df016a021c5d58e3b1c8a0a4c72686391c8207fc14f829d004a006403281f51c6a0b2475e82e710e507fe72686391c9e18f431f8ccd0d8e07046d090db1c7a428c72583d124ba0a4c9188aa71c85077e72282931c9a07046d080bd03be0e241558e4f0c5207fc72383e31c96428c86d8e3c83ff07046d0839524ba48ec88a87950d15077e1c883cd052607046d082291c7638e406581df1c9e0f9c1f281ff1c96391c88a807f1a71077e0e08da104da093c71e924d214617cc0ef41ff838236841f281fe84530e4414f8e4d1a9e15dc72781c11b4208a472590a31c7a05ac8ff4391852602f472688090552393c62a8459072238ea22cc1c11b4209b471c81a30be6391c1f18e128723353c8de858923f90e2631c918e85270a4c71d8e4d072218e41c44391852638ec726839110120e221c8ce45052638ec11e85650ace0f446818e4f0722093c71e43919c9649740e08da100b601f413281cf03620fcc8bf85a90ea50e2672785671c890a4e2b28d4e8383070472641dfa4ea391a0e0ce45038238fc0ef8d891c6a38e492e925902c70f440d08393088a058c007923682c70e4c0b141c19c7249a40e08e4f052639020e0ce39016a070472285f51c8d0a4e4748e431c7249a41c8814f071239147248399087e0f5492e8e391b1238d40d085f506824a4c149845c872323a47218e391c8a1c1c2fa8e4b244e391a1c4c8e91c86362471a814f1c924a0c72483991c72145c1ea925d1b1238d40d08bd90a4239142fa834125260a4e72383e324fd07061f2827524bd058e0d08445252500de1e8838d0f4d00167228e3b04be018492e83cd0156003405a87991c9e0f941f38e471c9601fc1a29255006e45fc3a1911f21721bbc88a8e4d07061cfc22082c51c9200144338da0806f069471c40119c8200440b18e3e8023099c03e81a301960b14033805b001a02d4720829303ae070401b806d0712390c02b8010806f019c0068037007a390c008c0f30021070619781c087130e4472241c1801a02d437786f50ec21b842e781c1241e38da115cdab02d739040b1c2c505a2494c71a412d834649b2015c27b0aee00aa037c1a51a79004672383d71c8900360188e4500de38dc00683cd07ba0f5c0088e4a801b003471c4011825a391a006c16b0022393c1c4925d001a08ac71a926b01be47c2008c00d045638d40b18e3b24ba49ac0088e4482d700340b18e3b1c8a08ac71a926b24ba05ac0088e4e82d700340b18e3b045638d493580df04f238f40d682c90ad100462b38010801b49741158e35001a068471c400d845638d421f81631c760b240b5822b1c6a49ac06f90ef001a392c0378e37004600a405a807f1c8e0f8c25f8507017d05ae0068e4b00de38dc05a80bd02d601fc72381d1897e142a0b5c22b02d638d20b1c459001a392c13b8e3d04f6393c03e926b04e638fc943822b1c6a01740d6871102c615c405e80df016a0744686457180de38dc72284a5097e1de4723445980de38dc07e8031003a008c014802f199a083410791f90ae63932165c3e3025b12fc1e1400da4ba391406f822b1c6a0b2c09690f5001a38ec0d7844900ba49ac8a28d0b1c7a09dc1c492848597003471d82c5045638d40d784e900de38dc07e802f04220834391870e801b08ac71a82c91c8a0b2c7278567045638d40d7844924d6037c92e800d22890b2e1658e3f045638d40d78e45089249ac06f827524ba34341c4c02f00fa01fc9458e3c859708ac71a81af1c8a112493580df250e11647278d0d005e01f403f8e3d1c8e0a5e13c9288842b0f743ec406f80de38ec1158e35034e01ec722926b01be)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x33ac5f189cf18fe0f440b18da1065531fe80b8faf2012474479f49cf939e3f2a63bc13d05823bca5d1cc6907460e2c0eb81f700d2018c8ff91bd041a35c409e8c7704b609ec0a483350f5613c45d18f111e0238ec7758edf07aa034c3178061034601f48ee4ba39fc6273c16b84451fd9273e0b18fd085af0cbc4e78ba322360b5a634c1491ecd08a66a7813d0451159e7c08f730ace3d3a62dc53b1b461cfa132cc5b192e31fc2348c68839f073c13282269c8b17942a4822f0b5d390e0b18f2e9c8306b40d481a31d8906060c086e29c7f25d426b8c2881ff106c07f4dc1810a370271ec3cf01a601bc3cd4e3b8a2e3c2a00ac01500e916762ce8fec9be33fd48ec8f928f0f0f546f840c7807e031c1208786903302e405388190ce51e1e07181810f0d38de71b81929c7305ec3fc4e37a18a2f5a71ac07d04ba447a709c07d00f239ca061c0cb0186399a701c1b507c6427c01892669b9b30cc2ee8a6c9b8f18e48e14d539aa61ff23c7c4770f1d36e61f283c29b4f17546eb4da58bb22cba6c4c6931b11368e30d8afc83d707ac89a4da18b3e3d126c4c1e108c11b8e37183171b1136666cc813f0292371a6ccce95028636e26c4c321125533c62058cf09aa71e7c3c74d41965a135c49d408f818a023a69ecb2708ee2cb269ccc030ba63012692c667057644d25dec9e90bb227b22bfcbb50baa2ef2135c26b04ce3e0a0f3c6670cba198c33481e71ba63a7c2bf447d88fa1322690c0fb02ed346620384f708992c6618b8b18995f19e420384eb195d345e565811986362e0a084c109023200d2487c19f121d343e2ed912e8e9719f43a544f18d1e13c20b1c0d302c5340e0d0812a99eb034c9234ce18cfe3d32654c5e1195118560178614999b0f5c6d24827892e209a3e6c6d50f9915a636c8568864b0bc4192457d8d5e15f2661c3d1251d0b4634782d0994b094c8474c9f8b1e48e264ec0c32405326e22090be901b178c4064c5d8bc23c5a5f1c0791cad2f5e0d990b09797018c8a14bab8ce2366257bc5e123c90cae068832a8c2b007430a4ab5822a4672556c4d118b929e615c90a094772f5c2778be283ff12fc0ff493980a64242487c0c52451069e0d392128423084410782c504b643ba1b8c05106920dc247cc65b1aa523a64748393156923a66d18399073e383a414c49719851a1e2f488288adf1a1c1bf852d03fa15ba42ad07b10a910263448e0321a209ec6de43b787fe19e423b84d50d321f043fe87fb0f3e1e9474e8425089e102402181a10206034c38b83b6911f18bc7b448738b2640aa423c40d2051209e08c83670871205601385a28f4319c43d047ed86be10d23d8c4d302be1ec23f1cd250d351f7e24888f88fb30d5473447cd8d124202384c5f70a5a1a12306c7090c191176244845c8f8707f47cf47ab8b2641723d3c6b1081a3fe43de47998bb62f2a3bcc5d323111d867d58e8304823f023acc759193a17fc64f47598be217dc64d43f180f2016c06183f08ea70ba48f7874d822e425a3a5c53320610e4614483908e7f154426582790c490ef615983bc8e5b0c6c50c47238226056a387c04106b21c2c04647078bfe45e2247c48f1ab11bde23888548d570c8c3e6464f8db20e2231fc3ff0cf21bb231ec3d114f118d60d081c28c4718ec31a86c6842715dc10945f58bea2444183890e8beb0c34184893889870c441858a3a88fb05c40bb81b50985015602a87d4813f17c47d8409d88fa1eac3a690d90e6a0e0c04f809d0385173e3e590bd0f5d16061ec8d168333014c02781988afb179467a457185663f5c8b845698bd222822adc0ef02e5141636b83888797476c1e5866a89e3123423044c195ee2ab225ec3e5216501362f4804c88b300bc00e81f48723176c2fb87ed1b610e263578ce0864b128434686aa85cb1b642f4829f0c950b5e34d91b504350b4e30987de85a3150c2be42cf806a041c390429385660b9213bcfa906063ce2138c2e7067108ae1878307128108a634882de83ff06d48ac41e18cb619a416f41dfa1fa16ba0e0c3650872199466541618bda470a079c0f306360c840b0416b8b22464a0b0c65d22962c2209ac65b02423ca41aa855481e71a4456640b5861a3f9a052c10b03290096333865905b900661e981b10e850046361819a801b034c40a400b80a203ca002c3f30c4a0f942a840038006343c00181c11b42098471f816b2379000e3f180111c6a001406081c11b42016c0d6800b1c7e006471d82c900063932005c00b038236840128217001a075c71d4025800a03040e08da1002238d40d680190b0238ea00cc00b03ae001400ac0a90419003600280a90382368410b820d1c75002e0058e3b001a01ec71b807f1c8e01f471e8005015633347268d511c8215cc34882cf0cd6130411b400d802238d40d68005018202a40e08da100b6447c88a800d1c8635247228565006d003600280a5014600346668e41059e0b4c0eb862280170b140088e35035a001406081c11b42016c2c082171c9a38fc001c00b0e8643bc37780032529002e00280111c6a03040e08da100fa002c71e8127108e41ac72186f522a9004600880b51c750046722802521b2001400a8011087e03040e08da1072a0f446a091c9070e393c72385651c9a3e8471e8265003102d601290d9002a004421f81c11b4208ac2b28e450fc6) (ReplayFast.packedGroup 6 0x223c1df48678bd236fa3b9c4910af7138421e44c1818e0b5e09284ae842b40b421d4143852a08540a1814f07510856390821485a340dc85242158286075c02482bd0aee15cc2c885930af2031c092829503ee01a403191bd041a481430180af017a096c278895f111e142c29383bf042a0b4422d919b01aa130416b8f748983058c1e88d3f1e3d116e5098f5e85a3099431782d1088a110c7e443bf973a078a10ac5770af2050c90281d7041a02f40318049018e049405784f10b1a0af42b9888f0a16096c8de860303a647fc90b85910b260e9c2b281f7077e3df47a38fd32022407c068807b04290efe1d38125071644ec1df862f1f8e3f3c22482d08287050c063812500e6219c0aa43038606111413284431f9218bc80a430380ba116c2248f43203e0c0c7e7445b9e7a40447e3830380f61e1a168cb4b098218bc8fb91b9137d050e0eb8ade818f075c0248063018e0c0c09e81430ee60b0c07b82b3041a21b48f780b904f60b4409d4303818e075c22d857b06f635c46a8820f21fa02e462581491b9233ac77a83351dbe3b2c4fc8303161a17dc5884c4b8af62ece3908d7093f33b5c1978eea8af7075c14a80c7095e46f4106825b23fe15ec2b2838b1dae068c7758f1101a23be47808edf068201f403083df222d15ee13d857b01d236f222dc0c703ae116c0a5814f13f22b7e16187211f36398a4fcc1d706f643f432244af8d2203a222dc0c7052a0ea2063c07303ae219c0638d71041e02e405e84af0a1a27e456f86930a12116c76a85171e112b7e4fc80c701d235c2178c2f118d127e606387739ae2140e09e8720895f031c6b8872103ae031c107825b21fa35441bd838b027a05247778ecf095e0cbc77144af87a2018406981a303921cc439c87430e1a01f446083fb0bee3b8222dc4e9095e144c5d94181810e2f8c3a940c7818e116c174857918d103a61748c68818f116c024858d03a6075c2bb85730b2601cc3b985790aca219c14a8063237a083405780b9017a096c278895f018e05240838113057e1e0c3018171067e03a444781810a05223e35889f881d30e2c2748527153603a4257c5151da5031e031804903ae0a542c6820d015e257c22d84f104b602f405c81d30aee47fc90b91bd0ae6164c03985790aca219c03480c709d2312c56f82c30a4e223c3718a9b1a123664769866b02fa12dc2578ec8911f13a4293807310ce0e2c0248063111e44ec54d8f0d1dce18bc1df4adf80e6219c15e815481d303a456f4c4ba37a180a56fc6cd1dd903a606a8c4b1e063c3476680e91df5031e031804903ae0a5410680af12be46f430180c692bf40b48f640c780c601240eb845b041a02bc27880bd01722b7c06381818a16149a063cadf0a1a075c10680bd017202bc02491ff237a116c2bb85730af215941c580630d62257c25b866b07960af4475833f0ff2031c7288ec703023a4a063cc4b1d2e395476680c71dc1312e06a83d5139e1e5488a83851ddd2b7e031804903ae116c10680af09e202f405c91bd0aee15cc2c980730ee615e443385030d62055415e89f98cd612de20d84b689e313c420a8e168a07140c7848ee91b423c3a4afc1d7041a02bc024845b0ae601cc2bc886700c6223e26f86b102aa065415e816f0cd612de20c803488b7075c024858d03a615dc2b9859300e615e4433829500c604f40a18721058647fc8de820d10da19a407b91db242e180c05c80bd23da04ec81c845b18ee1fe489d84b7097e06522bfc95f189615fc64a8e2f191d15fe2bf89f90a2e223c7a949f99fde18bc7dd457f92be47dc3368adf0ffa200c35f87490afe086c8d1847713f12b7e34f869b08ee19ec56f4c77817238dc6c1825911d61b0429486e315361eb25f1c34f1fad2e7601880fd079525de01f8185173906ae09281a1035606bc78e4295874a0a52374c96712ee25a447a8baa8c1b11b423b89fe8c070bcc19a45b387a20f541e7900a877f0efc7be8f771eb23dbc76983d500fe49bc06a80610c050efe37483d5077e3c1477e807f24de018491243bf87aa034c02e81a1077e3f1c8028fad1a9616cc30643bf80ba0efc63f8fb2877f068402e80d300fa342c93e8ea3222a1c3493783fb077e4062374c0d31e1a3edc808901b0346017403e83d10dd249ba509c1631f99276e293922b0a1526c650989b10516276a5d1c17d01c6031401f90c0852b2e8c63b8294956f0f9c285429597461c845f1838b17460a5455b8d71192e398c1614da18c5e099264bcd710aca075c106825b07a201840a18ed71e0e31fe03f922524dd2f8e5d181d700920d2463b8be323fe08346b880bd18fe074c90b83c498ff0d248e183c498ef09ec93d4ab79e02050c7f149cf87aa18bc1fd429597460e8c1c5829517c647fc8de8d711ee6159402e83d118ee3dec2228387222a2adc75689cf1d5d31de1e8872521ea1e1463b8445070d31de02e8fd11f6a273e06a9272852b0e8c5f180d3034201740eb91ff237a0834054825b04f6273c63b900f1f6a40841e8807d065e18bc14a823d048235347474c7781a6068402e851702c63ebc80b807d065e0f54867883097c71c845d1c10717462f8c0a48c77024a31a615982de97c72e8c02483250292018c0eb91e718d231dc0d0805d058a0e8c32e86910452354410790fd015e02e412d864506d2074c11e81130ff2)) (q (ReplayFast.packedGroup 6 0x3d723c3c4950cc622e427580b70166018c28482f31bb61454705449589d60bcc24a472590660c8441a445b820216e20e5c4eb05e6116a0e2c1cb01360712331c6630d4b0bcc2754663893a198a22dc06500c6116a340c49f0cc7019403181588c7f0a3469545c789b614122bfc4dd199d15e61e8838289e3179436344eb89e20ba427544f1a1c213ae44d831b10c912560328063091a056222dc11302a110b687c810100d6019403181590226119c24488391156136431f433982423674794430389b24642163c6d70c8d095e08d904684870c241858926833b06742169085056e19a4181811b05e6090c21d8057006a3824442424384860674163848308ce046c8428669221e0f7c32e8d1d0cce198c179909706061b1426684e509ba10bc2b181f50042140412b8e8b0d020ce46aa8c711fe10ce6184830b0642243212bc49507860f9405e82330b5d090e08d90850cd20adc17983030486479c21d86c30671090e181811b05e6425c84286690cba347416384970486171c21682b70cce095c2d385a30c72161a12bc55f06a64122121c243066e10ec36c855f0b4d067608d860304aa2ad40f882f3210a19a432e86671a3a0b1c24b842d08b613ac8c982b7060607bc12b8d350b5e33b422f9097098235c42418467221e0f7c19681510276293c19c819d0d8608541aa84f10eb23b0c7488f4917463e02278c66d0d3e1ff43e48555204a12ac48544eb89d6046c1799097210a197468e82c7092e07c422d84c11ae2197468f87cf07e60f943f8833489d70bcc14c83348983199c32e86630cd2160c8578e6288b7347c2d3442d82360bcc84b886c86f7169c2c142c782360bcc84b82c710da0dea163c063058d0dee08d90850cd210e402b843705e6421c15b8cd102ee0f7c32e8d1d06060dec01a8363085a116a257c05711091256265855104f2484222dc6c30b4e0cdc69a8276885b015c68f81f487bf0bcc65882f3210a19a41ef91ed165a197468e8b37162a046c21d84dd099a10e424184671e5224ec5948b2b09d632bc6508855071a05f47584105820a351a1efd0850cba347459b82f302360c0c84b90850cd2198c32e82b710da015c216835f162a2cb4179811b0606425c84286690cc6197415b886d00ae0f7c216834903e20d5423d8a930cf62cbc34c87fd0f9212cc6948553166a2ccc2968c5d16610f7e08d805705e6425c43690850cba0adc331866906060f7c22d842d806a01ac216445b86c62cba216c0351796019443b849702ad0f7e181805724890efe50a831112510dee41391ef06be257a181c2b521090bc62cc8365092a1a9436086c319c90b5e272843c852b196432d849518d5070624b81c0845303c4216893884230c8450f420da2d229ec2368a70808f011c03a41db931613dc4c241af894606b62378fec82873a040c28f66818f076c18d8b94802b075c02480c7002a01d40548d49028612ba0d5d003071a403a0a1c049018e075c2818014818f031c12d8d49098236f2063c0c7024a050c4fc8d5082872c340a181ab09d2149c063812502920f7c1c5804903ae07dc0348063035a1eac2bc858d0b2215cc2bb81d3242e046c08982bf095e46f410680af111e0cd40d7857f1fca18bc7dc41af87a606bc2248211001d06b606381ab035e050c1ef82950716075c1bd8d71041e43f416280b904520f4c0d68449001e04ac06a80d30e4a3d6456f8f54835b06b406a8786835b0f4c0d7805d035a3d045d98f191e4a18bc03e8d728453044c675400fa46e003c949421181aa034c7a941e180f201fc72f41ad80f643ea0d5c1ab035a2c340a18149018e049402481d700c6084c1068d71015e02e405e85790ae613c415f888f0a163fca0d6c1ab035a050c0a483df018e049414a804903ae0b5c6a8820f21fa02bc05c80bd03c236241148fef01aa0b140a4821105e203bc0f184bf1efe058c80a42f181aa049472082f106060f447f2430380ba43bc88f80e521ea3d049258f1e85e301f403d8f2a842305240928c87058a018c1a985b3006a037c0778e4113b643bc28482108453116c7e941ad818e04946a784af237906ae586814302920f7c063804900c606b42bc8573057e0c0c0d58229237906ae15f81250716075c16b820d015e02e405e84f1111e142c1df821103560bc2546c0832076223c2ad478781a63d5a181c0c7024a27e20d6c5ed161a050c0a483df018e04941c581d700920dec6b88d51041e02e405e8d89035a165c0e985e9020e044c32381710dae3904284821105e301743c38a8c842301f403d8f26835b031c0928d71035a1a3417841ad87be050c0a48d71018e04940eb820f1b12078405e80b9015e0b146a8837b052a0e2c0248303035a148428584bf024a39046a8805d07aa2e745d9807b01ca172c108872501a61e147ac8f57239a3d525d9cf2d1c863c4a5cec78700fa01ec79141ad80ba14240d68a8d0f0e01f47d34a8d9f923f3c0b18f5a860705240928c87066a0b142f6838b00c60d4c084803501be03bc72089db024e142439283030f0a2d2c3178a8d1f9d2c4628a8e3c961b0a541ef83a895bf1e1464d46619eca39fc0bf8f3687bf052c0a1438787be0e1a230c69308c21da4330866905a1050e0a18bb28e3b1c74365835a951b3f148e68fc894270a1c1468a8c93f312bc8ff49bf80fa01e403f8e74877f) (q (ReplayFast.packedGroup 6 0x285e1868307145924ae4958311142d254e521831112a52c1667e8b04949b2904188895092bb385c526831112b9385e186830f124537766ee8b010616253a700c31b1529377618783071275376e2f48cf28ccf1a3c333858695bf2a341e280bb19d62b7a6c2ca9d1ab717746ad45fb86be3612210c66d0a5e34a421085fa976b2ed463088a9133d37066a3831b202536f626784d7131924c649884d909a224ca498cad909a624c25adc5f116b5237e4b984d318390d9e8758c2686bf0d9c1af8109092a237a638cc7112020c444d24a7b94f6250c1888a3294f70c24185891e947329ec4a1830f1615252651c89490612249251cc30b062228e253dc307061625623d8ca7b13c50ab612a82ac880f101c27b87b09b67325c4b74da38db614a2374c8f50dd236862698bfa9b3336644824d9d899e25b26ccc4d313c9330666089709b2725cc26c8c028dd31adc3744c95992a30126c4c5391ca6333a6c1c15b01da05623f6c495092e10dc24b87ed02112c367128b0c988b11dc2388c4497332e646aa4d1d9a3a2ffa5ccc67b0cee2b424edcebb13b5292e2eb8c34856b199c15a82b714930da466548ad915a308a4a2cb9914922562490c94512420c2c51a494586220c244a248ff98fe240c18688fe92b7292c490830d12b5292e187831114952b7657a847715b935ce1848b088c2b18543304d4b959a1354563408981121a941614a8f951e0c341838a14951f2a3c1848a169a8f24bc26b8acc9a7f2dfc26c894e9a4b279c26b89049a3b13644b74d0d86422c02684c11b234d33c656384d9125d33964f184d91209333e34790d0995f06fc8d84cab89ca04847048437082219825e3ca8d19a1294e52985d7178d25d64ba84d3183d32862698aca94930c445244c9789a63062551ca2506122a8a64ac4d912e931fe188830f134d31de179872498e7136c23e4c7186160c2447f4c6b88e611e4621442b8ab210aa634c0ed190d315e02780530335102e20585390b75117609b845c9897125421a4c258bb6299a2f5c5eb1775289e5138c249817301426a8c2897db00c43a9498b8d8209c2306c1ed03e612548f641eb8bd607aa242c60d13150ec624283b097b7134c60d4bd98d5e14ec8d64bd588ee11b46054bcf9d1a3d0c0bf8f7883bf35440ef4bcb86ca440a308c61121652f061768bb382660b6a59ecb3908e22cf24bece3312f910ae215866a84b33a1c12c4ba3833a128a5cec1ed0ea514fe29f810897330c34187891e875f00541d74a2789aa300249cc5d5186922d624b8cd1116a338a2fac5f512720c2c1888a26972b00cc01081f4961b31cc6404adf907e0f8c5464abba1962f9a546c40d09ba11f407784c885470a8c3254a7b89aa279a538c0a722ad296e028819a947717843078640927f0c3c49f4a318d62103433549f9892a1e0a1d6cb0d075927d68c2881e93b745dc62b498b93e211c44fa4985861a28c24afd161058525365ed846d179d24e618785f492271b5c362864092170b9c8f543b789de0eda230c13908c122e626d8528916b0d7c08448b189b213444c648af8a0e149a105c20b15c122b626a8bfe8ae312dc2b848ab8cc61c82454c30f1741105620a87ce9137213c4b14481890233c2447c6b109b62eea43bc3091fcd21be1e084ca90d328ec27684f717b1114e8ff8452867b1b6c19e486595760c8458a461b8c32186c05f484d89ae35d23e3c2e910991c663e387191f61215624a8436909f134c5e0484d8236425a41cc43b106b104420781ef03d200d2257c2bd095d08a61538fbe8047008c114421580460852419c0231b8111860118460905b008c546482b8046223a25bc023096d0b4601182d08303008c0c0419d80460672084c023021107ae01181ea904f008c692475380461d4a355c0230d550b3e01182ce8fe3008c41547cf804645d21e5c023079515c6011857085a7008c169400b8046002a015c02300551e1e01191e68f07008c8fc4751804632aa392c02323dd1b360118b98877b008c1de46a58046476a342c02323a50da60118368853b008c14e468180464182331c0230f051986011904889d7008c82540bf804602fa01ac02300691256011902c88cb244c4a68311147910b62ee85d514b510162a090a8880700bc75943df861235d2194c5a519ad0c8e5ea918117d9072e01184b70ea200d20b0c0230645055e10f8160823b046c66840b78bc2191a044c023023a478a035c6d70c81008e275802305ea008c340884d117213bc2758023210622d2033c34106b101961ff87a080c712741d540238046213a02cc6d906ed008e01188b100b202dc01188a90d4a10b202cc0b7004613ac03280631172016421f808909461bdc45487fd09aa0ffc3cf842702020bcc0ab4059804646fc05b802309d601ac0e588b9115a13ac179869d10061c7c3fe879f0cf622a426a806b105a019402c8db3084e0ff432884050806019c27487c1104a0f540698327065249c4686911507063bba033c06b00ce0194232868f115e07f434286cd1f2102de01184eb00d602dc0e5cddd10d102de275832107bd02ce36c8d92804713ac1798787092a072c0598663016e142445c87cf042e38040598663016e142445c806700ca44b416d80230fe2145476740238166008c0b886610e491fc6032806705b60b2443747cf80ce3d2c065806500c6) (ReplayFast.packedGroup 6 0x13ae2d28c4c86f731240ad8107022e0afc436868f0fe21f3c20a84eb03ae0dea14ec4ff09fa0a7247bc6af0a8210566c78415006923461cd83951f851c8e2d18bce82b70bcc0ad845f0669056e66e815b1b2a2e8a0adc15b05e61c8a0adc19d02b5114e30784531be910163078404842747fc10991c28cc7198c6f348cb820a1c6e38d8ff4866f353c19b471b97e223421f4c6a517d106be28083e8835b232c69b415b82b623dc0ad81ad0e360bcc0d741ad82b61c6c2d381ad243e056c38d82f31ad6012413e81ed0abe1b0c36d872514e2128c237803103960fa44c5cfe1071a3f6a432cdf52386168a0adcc4902b51d9e42185228cc70e547c54005800a16ba32ace15071a387a1f4c8691fd50d3e13c823282b70bcc32a866319ba056c19e8da082b7195433181ad1a6a2f4469a815b00a6360c1a783e903a607d42a48ae113162d740028522869f34d402985e503d20a641a786158a46118c002854720d10d3e02982bf0d5e48b41a786150ece21925e8c53b0bc6335c3e945238b5e148c0438160979f041443246638c060bcc0d686af1a6a195466e85a70b4a1f4c0f681f103020fa21a7c5410bca48b4331834f0aa123de17986d91ad51f7606290cc835b31240d642c99de20b247c841ad855206b238dc2f31a0d10ce8c68c7d18ce11ac5fb4273996e23da0d6cd95035a09cc32a8b971b1109ce32a871b08660bcc2d3827307d11f365e8916717ed1c6e0d6832d0d2e1c6a219c6550f9a07c42d3823d1b2a180c896836d08651f36179905f0f9a07c42d0465599ba1952203c30b080d06be22f833d035d06b60d682a988be180a0d6cbe11a8e0aa46ca82f303590aa66a38d7303e20bcc1f48d9505510fa63ee8334855335cc5f086971a8e09ce30185a50d2207cc17981ed0aae056c15f846f07d231e4416855f03e244b468688e904e60aa40518a71105621a47158e8d20022f3c4094da188de36261798fec9ae736541798d4717c2482c0d6c697035910ce2378e8f0866400c378913110e9351e5f086970ca908d61278234886711bc2518e8f1c5a10cc64e47dd90321f72686c2b30f0f1a4416e43738f0e0d240f683729a0f1b546b54cb787360e547cb4ca19bfa0e346ff4c7581960722626ce0d072a3f8a5f4c10905851e7638a879c97c336541798cdd08de128c61f8c4d17c22fa42f884ef1fde3fac85d83e70a1131368118c3e97bb441c8798dba975709d4310471b8e362e2a5cbcb9717ba2f442348be6972f2e5c6f0846b18e92e5e6ea8c588e37337461e46559b2a128a2a6c6710caa1c6c1ab854d0ca233525c9cf1b0d352b1e60484d312d12a4e6d08966930f2e5c2368b9e92ff24542698a6092a32cac269893a92532e0c269894e921325442698b92916322c462684d312fd23be62184d9130d185e6b7884509a623ba264c40d0c2e0d2426448b989a625b23bcc90909a6280a30acd070fe21e0a1b5c6b31d723e741d991ca82a7054c6238ad282a722e462386150ef20dac549815319e122e662388b9196e2b1c33a8928958f18543bc8a9302a707c40a948b98c2a0dac5498c470d2e285c67886970c2a2a4c50b8c47117224ac70448b983e22a4a3bcc77906d6311c6788ac68ef32b1c2668a930c2a1dcc23381f11172311c5548a1b0ef22b5245ccac706d62a4c30a8c470d2e22e40138cf0958f311c549836b194207c44958dd1158e2eac5644929925235d2650ca930c2a311c34b84e30ee6119c24e802703e2441454791d68ef30a2c3bc436b95261854623836b1b1207c412b8dd11942375a65bc5d315a90dae844836a9527311c5678a93160b14bc3598cb68c2b311c6868d73099a352c6a38b05116e045430a4d739ae6343462381f11c1337446eb4d739ae634326c4c1f1125535ce62381f1151d34366238a931a96351c8448115159219e45828cd10afe119c1aa903d159d2c168888acc92572c14495492992522aa2549ca93188e34346eb4a93988e2aa41838a929a1b175456746159c121852635cc0309aa309a45fc085010222fa57dcdc31bcd291e26c8d7289f716346c441538912138c0898afb032a3a9c0a98bd7091213ec2904a1791c6009a4c2ca1708ee1ede523830713091dce0898afb032a1edc3b9921892330c3c1868cab08da2462374c6b30dd122de6b788b6932f32042698996988f0c6c6864b39962e11cc59c4bf997fa11c45fc4bd3988e11cc5e9494d98d625326b9c4d112a922e62f386d7093a165c0f88dbf1dee0a9429388b90a0d20a63e487a88ee7044c271819b093a20a21afc77303d20d7a414c15303e23a9a1b5c4e3022a124c414819505ae1edc1b5911d1d69291e6b98a46907f3a745c04617881a185c41f461d8d62136c30e4339867235ec1b186cc8e9707f43a54e178b2e009a6cec3ef14c53466183830d145533f651f8ccf86122c02655c30f061a245a650cca1125d24a6187830712512c16187830d12192b166ce896a939f03544e74a438cfe34623f2c0d30fc918f6065863c83ab174c0ea43c79af60f1a520c58d199d25f66bd8caa916b35bc45a42958b320a520f0c07b03c1162e1e7924080bb017456244098b1610224bcc0d123d100360d2800c8fcb0f443f2494792fa11dc23889789247248c1888309128d28b6185890c924728dc1858922927f33f449f8b04942f285c52083091605)))) (q (q (ReplayFast.packedGroup 6 0x18946c7416b94ba152c2ea816b13d633b433a8ad305ca1a6c49c880303fa14b438f856d0bda203a0b5c10514ba2ef40b58d82977b152c6b885d914ba1a5c5de82f31a3e30dc2cf902f17c12ef62a58a5d05422ef252ecda114ba2f3c2fa8d5b1b82193252ec54b1d160d9c52e864c86cf37641b34bcf833a152c5e78da11b763a243268c7d06120c2c48a4dbb820a056c36c859114752f3e0ce8da1230e2f3c3fe4dab89de260a275c4eb0afd0b96082859105c905ae307816a9b4336541124d8f925e0c8449d4d5392e212ac5984a5d8cea297481f83110a5e29a219ec27f067929e66a9869e916b103453c88b494bb19d469689729173297426c891488fb103423e44c989ba1322413c5e3104d147e36b851e85e3133c45c4295852a0bc2416c66910590cee2e9833a9b1345bc9084c5b81a649f22c5c3430b15072e69c81ca904f02f462d42b98572209a6c1cbe10bb20c8459a433d85e60cf2433c29f10cd19363268d74979f1f245e78a2714ce21dc5984bcf9b622f3a6b9c07301b932ae65589e88373051c0dc4d398106021c263451f89b6147a686c2ab0a0e148259ccb3908da46923c1c6b11ade10343c1413982720b7a52dcd0d08da34e2088c11114b535ae2ed8a3e9a8f17b48e04d3786ce25cc2558b329577388455d4d199b9628fa308c53b0bc6154430891c29a1b34342e98c109a1b34e42368c129a0f488c6724bc78ba6450256fcbc719a2338c1a48ade99fb139408f819a92430bb419e420983aa2482002c209000927c667e8ad493bf277c23989f099fb176c50d4cf78bb6298a663c1bf16d52a46098869486071a5c18148cb91962a424adc6d7245d1d964ad895d03aa1d9265bc5dd143532ae2ee89a89943067468e4c7d94560c4449d4c73965e319e1908ace98c737dc51544058bc2101241ec83d1b8d31666ca8e8892d312ac4b44c4b8642286a509c15b1bad27668e18cb3046602f4859442b885628aa3d3ccc119ca32540ea8d9286730ce43d341e3832a066c02781e29363284c4d8437b934e175c4ec43518bca0dea14dc6c306a1028e05180af05560a6a5dfc5e70b2e36fa1bac34d06e929460539122839f44ac0e744838906331a2c3c5410b0d284e5098bbf14262942623c107022e00d23f1c5db04930a2412447198bb61f8a0b7c7190f51029626f816f0149310e26a8a5c95bb013c04b442b8bb62cd219cc33912fa0f1c15e842a945b475c56e8d74877f0efc1848a2c94a30a245284bf783fa2d4a5f9c2871cdd2fc615e829097a72f4c6154be99cba318a5f0c5d915a92ece2ec8b3487d307bc0f483e8949338c462c4a0d83da1d42500cbb313d912162428a0d140211a44fd47518ea229225efc15323ed2f4e2348c1497a30dfc3e14bcf94360c845154ba3892a443a3b3c4590ecd1f8e14487e294db2e8c53649979b7a265a5d9c5db13512bde0cd8af703291f3e4688ca08eab1d5431643238f9e0c8a5d5c3530069000e72d8e9b00052e8e2ed8c3e968f03c401a4a93952619dc6604a939aaa23d4549436386c604223fac34d0fe92cf616985ae86a712dc1a949539766142a355c03507821aaa437c523010a058443780348fcf043c0918035069a1f9a275c4eb02110fae47283ea92332f4c236847917bd1b1634b86c5123211b44a9464d8c9a185239fc3e70e7d2c2625890270802310a581cb3d08da11dc5a34add8cee19ec56e4af780a2078a564cb0909aa2c0a561c5dd14c52aae85a82c6924f177451f47238e46249c5284a8d97ee17fc5f949278e46249a214c39b085129360c787f28ccf33042fb8c9486071b8c43f8667060647da2c1c0330b05291e09185fa855b152415647e78246312a112cc4704490ab60b082ad010a148a0f1c19b012e029c0f1471b8d62435a2dec71b0fce3262156c3f302c217042de80af0559160e2a3858292c3346467e494b804200cc0438ebf105644f211cc5c30471246648c830d124f0c3c49341ab83560e641c98ffc86a70f041a947e78bb230fa3e7c7cf0fce318a484ca4712110ebe01883ae919747dc23c887f95560c5c700485f90fe217a3f3c35718651f3e1ab8c068933408c5e44437893210dc36186a88d8b32ac52644a9898a12a43628f7107891c8e188830d12c11c6e2ec8c328bf712542fd466795920c6c5c0462589ae305a30ac66f1c51160e2f08af7099511f601884dd078211f2275c3c11519130e69a8614895f08cc00243af878231ca15bcd9105a10ab62a3852320d21892154c34d075e160a11fc23f1f09056e0ad85db0bb229920adcc310bba29aa082c2a902b63724082415b85e60ab468f81f102b6420c0ce85a7056d118e0f481ef01110ab6179833510da041417984630d9a00840898151055a38da231cc49020a452c15f84af179e33742d3410585e605a4082437b8fce23da121c2430986252a1b9c55f0b4504160828cbb02b504160ad908302090ade1b68bce820b180c62482f3033a0dec39182c3056e34d46d585a50cce07cc0f89113020a0dcc3e98bab09d6277467b8bef205e2b0a082d1130b4a203408284630e351c8e301837b1892067417980530b4a041c33381f12226118c3918373196613ac38d47238cce169440688ca8ccf0db4391437b8c063124179837b0586130417982c302b644b48de85a70abe07c43338809014e23ac5ee8ab312c5) (ReplayFast.packedGroup 6 0x133436c80b3115a209c3fe87c907121ea4635457d99ba2dca287c50f22190dae17a88730209042e3e98aad099a34143588e8902161b5480688ad20aa302c2be8c6b0d66358c17a810508c62d6c4398419216e289c8bd836a82172dcc4118d051d1213343598d6303e247ec2dc88ad03d2042c77f8571144d208e12a81f111591f4e41187d2904f461c5b948239b923a2240ac68d232d1fde59684d5164d1f4e6a5832106362b22353c68d05d61a9c82090948f7f068c0d48f148ebf139409088388c23165c308880c85f30be43d5475781961ee21b6c55f06d91c763368597230e294c8ca427b8aee09ec6a447038de6327223fc441071e326c3c0870308fd069e03e87f682cf1ccc86e873521ea03940d38167087e196e25285008b3b11bc251859c8c9f028405e913a898300b4260841489731efc8e14437823612e421b46458da640ca31dc5db229118de0a082908c471a242d045d5820a2dec18b8b22885b161c21684c9820a2c745ba442d89920fcc2f684bb0cfe14b4311845121e240fc27b842d0baa2f9430e8be68c47041414d44c98b4613241748ff48b0f04145bb8317163d132625d867f151a1a6c3fe87c909922fac3d48bee899304145bc85ff062e2c8225dcb190975131617585410d5e1a4484b8e4514ba014c5a344bb820a2dba25cc66921150f2e5438287140d0a6e5be83171649016604385e71c3a01641e483c3101a02f405580bb07ca184459e8645049e1b6415240598bce387402c80871739016614d805904490a6e2f38e1d1a6a1ac414d84bb0c46470c1e286c70db207c462a429b8796179c70e86650a76449c14d84a88797131431d85e71c3a0f941e28a3b1142335c35886230972440402b8087099200bc1e582b50b0e18ce623907e8b0f03b416182d505ee2a42264c0870cc113162f38e1d220234d404386410b0e470c36186d9017a02ac1f184c9098a335c20d81eb0549161e1e2853b157910ee2f386d70c820f942df910112b642ca208c5e712b510165e98c0686e3032c03842d78b2e179c13cc45f0c8d02460488dc903c508e62728cd122fa0b5c2088af6846718dc31941e384aa054a048c1e312721a442a088d70c1e10142a086af1c8a02444fc41e388a6152c62e860f1bea47fc2c884e502420e242c380110cb60dc421d40638eae165c42180570092018a0aece071c1612b46e740b7816e087c11c8843102a16442cd8823194e078c26f8ff90332193c0ae8dc9153a47dc33a8233130a09e438e875f060909e633a86530e3a40fc1578cb6846747dc119871d0ca60abc65b8e7884671a7c3fe871d0eba1f4c18241e3994e178411c884300a600740ec82331a6a078c13c86c30c8d208e47180b6902b08e4421804f00a6004430947d386422a3a38ec71d160236143e988ad1dfe289a3e9c7d314663bfc51a47d3861a2a6c5cc471d96260c6c5524239816e165c0ec8d350472191205bcca70e3a02dc3e9860f10291f4e05b8027194e17844218053009e34d400886468eaf1b5c30947559586308a38ec6130d8602dc0138c571085184e0ec82331a6a329c30985e10c8502de38e81050da2076486d8233194e184c05b471d815234ca33ec4711c4d132e2ec8754889b058426543818fa6209c699417587fe19f426a84ef08d233844fa8ae5103e2084411879f0eae1cdc67c844d0a32010c0ba83810e390d4e3fe87fb0f66206c1a940059aa200140ef49c1820a27044e54a0f88823d924d7c3cf0efd100e87390d908920f7491a81f883bb100c0ee48fd9d7e0f0c2e383c490a32d746864455814e23aa1cac851072a1152473c05b00c2381246dcd9d14d522ee08d88ba908b239c46d88fd22ce185e42284d90c2e236a29ed09700a607b429e83bc85170a2c1438a88851726bc1458a0e8d0b2b1484b400380060e3422a453d8a7a04e2276c4ed1b5504e63498685027200d232ac655072a0e6c7fd4a578f1a18ac87845c19ad62e3229fc67318aa142a253c6af0bc6295a0e0c5e70b2e46840e090530a7d08e625385c1047246a25e7c5db0bee2f3a2ccc59906492f3e6ab9148977b075c0ef4a4983ae29225b2c3f30eb23f5259ec5e105a619022d5c6911bea16ac6cb4ac58d1a1b44354814101d1047e17784a1020904362bf811f021a05845d546838cde1764341454d8bb215324fac9f519c11a0e34185f709de430a556cc4314c5278609981588933126461f49df982a0dfc61c462597aa2fe2178cac505e2189223cc9df08da11e44f04a8b8bc22cf22b8c6b10ae113c635784f08123024467e4a5d8d5e17945f18afc949343f46a7864692731abc5f18c5c916b374c16e46198d6222d211bd2170aa2186411b4885817202ec31347798cd20b4239fc73f09951bb66228a4884ab1bb40b5811322e6004412a86028ddb152c0b5861582260bcc8b988850d86315a2a9cb6506122a2a275c5dd0c2912ce39e879a86cf03548274353a0b6351c82842e586aa154a0c1c77909ae41da0b5c225030605ac35a8da10cde19d48c3903f0ffa14bc69b4183833a19bc6d0816b230e1ff452e86b50cea40fc17286b71dfe354c91687c90aaa0d543d986510a5607bc0f482f30e4a0d4c6c784ab164e34f459586ed03062ab2172c6b70d6a25b42558b2c82d729740f48da102d6193426682f11d1222dc1b3864f0cea38fc259835509d6)) (q (ReplayFast.packedGroup 6 0x22c1a340d99f221a5c7c78f4b01ae3e24289847f1f15035e08d836d1f25022e0008046801f0e6c0a58de6800f1c2c1ad4001800e022c79080011e9605f4007408b800e00040bd845480033d2c0008f91034a145406081c300023e4428a83d30f6203049488738801701847c540018f623d2c0d180011f12022c6f3921b007a1bc4898800b19920362005c00b1cd600041298f88801700047c4808b1bce486c377873d01ee3d2c00380a702fe002c7908f8d01f605cc25287d0811703dc7a58007014e035c7358189011503668a68e6b01b20cbc7c340f782f600047c480f71bce204c1298e6a81ef05ec045c0011f123d2c0d180c101b6035c7c38e6b19921c0437086e480033d2c3d880c10002379c06d80d71f0e39ac07b8f8f07463e2c03083d103ca08040a58ea9032600fc096808b04ba1bea100cf4b0002379c06b8e6b01ee3e3c0f283a301b61ec47c38f4b066a49220f2c007014e079207bc0011bce035c73580071e96029c07b81e582f606260bf88eb1e4103de7a581a30f961ce438687e51f15000603480f700020562005c18507ed00067a580f71db20684034805b000e03047c583d1031203647c382010de638d47c181e5000201fc03d8f8d1e4203ec0054201800e1ec4060806d0076003a000c0691e963e2c0c480d91f0e0f4407b8ed90342016c000832f12f21cc41008c7481ef001c00080a701ee0acc09d412d800e197433480a9047a090409643479bce486c37790d919863e2a096cd891f05000609680011e95003e15f8ea8800310fc3d880c103460d1c6f380db1f0e0cd413080011f1e115c7c5800f1db100061a38de701b63e1c19782610346000473587b10a2e01e43ee8d7311210d1e0d180011cd601e421f87b10182016c01c821f1f1e145c0ec92970dde1bd487387430dc20c644878d0102563c840bd824d949e3b62000c7b10182035c06c8de71f0e3d2c19781a3043e3e3c1a3800103b1087e1dd8f8a83b3145c2d69296825b0f447c540079f160f440ec8e6b049a3e3c0038de71e9603647c387b1025a4a5c1b880018002016c0d18979043d04b60ec8e6b049a3e3c7a5851701b23e1c06086f50dc204b20eccf4b000e379c01c824d1f1e07643d88517252e1bc437c91310e1a1ec406080a71a4e02341fa8ea9079e1f4a1fbc3331d51061e7c684a5079e12cc3e840079f160f447a580d71cd609347c781d90f621f943ca8793222a27248988d271d52061c0038383088a0a5e09e8ed8830f035c7358f4b1a4e3aa406080a7011a061c0bd817f094a156c790424d8afa09347c581d91e9606267358de700720f443d880c10b7e0eec37f878b0f2a0fd42868a51094a061e06080a71a4e023466687f680cf327437886cb0dde436401c83d1102621d46618d2707ee019c0c381890bb60192126c1d90f62030406b8de704a63e2414b806d00763e4c75483a104990a5e14b86ee877710fc22b863d1db10a5e0ec82531f123d2c06c8f871f160f4403087b11f260e8412ec32f12f20cd444a42539e9603647c380d71bce3e2c1e880610f62030405580a9007a2a9c03685650dde1be4379873d0e1a094c314862f1f2a18842d481a31a160eec7c185c31f19094e86c8cc3087e3d2c06c8f8707a201843d880c10d160fec7c6850d03fe3c8403d89788403143453841d983b23e4428a8f4a83b33e447c582011cd63d2c03c806107a61ec406081d9001a1e6a0ecc25307a61ec42ba8de701b63e1c12e8f830be61e543c99115139207647c68345239216041dc84491e4212945eb8ed883b3076414b45f38f6203041fa457587a61ec406085bf0f2a0fd2129cf9504a63e1c06d8de71e9601843d885750bfa1dec3ca85bf8f621c0a2bacde71e9601e43d8800d0dde3272129c07900c21ec4131862f18b63d2a100cf8b00c23e443d880d91f0e3d2c1008f8d00fe094c7ca82630c5e316a129cf8d068a3d2c06c8f8701ae379c0308f910f6217b42ba82531f1115d601e89af0f2a1e4c5888777139209741ad816f0775094e7c6807f1e96069406c8f8701ae379c03087b104a63e0c12e85f30aea316a129c05104a6210c2af8f928aeb1594314925a84033d2c0d280d91f0e01841e987b10182080437786f90de643643868e350ed6273c7c1833f0e823e52100cf4b034a03647c3806107a61ec406080ab10e60fec4e786291f263e541008f831c6a222c88a876a840316fc3a082010aea252a445cf4b01ae379c3d88007252d1dae3d880d91f0e273c7ca83d301820fec31480d71bce1dac2b2925a90e73d2c06b8de70f62030441c80d91f0e02ac131825d1f2a3e0c2e183c500660a5a41cc05b0f2a1e44379800d000201b23d8c7b1104f3e3c411c3931f151fde75487d386663e323d8c6630afb3e2c06d8f8700c20f447a580d71cd601e42be89790df51b568ef81a10d7b051476c457d9a4e052c754433382f605fc79080ef066510c625f8bd6849b10c41b642218cde176435e421f8f221cc4066851703920a34445410b8da2367a059c7d30166302c2be810b0d6e1ec4144822104aa352c456867b0e3235dc2f687fd0e9e1e6410f91c3178e31aa110c0b31816042c3d882890afa1a5c744817b0d661adc16288270fee1ff4401874f0e921bac3cc821d049a086431d82690442033c01c808d0dfe45442fb8206816715f434b8d050d62) (q (ReplayFast.packedGroup 6 0x3e0c2e182511f2a3e1c137862f20e1025604a80f51e96003475480fb0a1a07fc3ba8f2081f702747c4921b0dea1b841e8806101ea3d2c0698087001a3aa4000805d017e096c07d81d11e4103ee03d819f02fa1d5a07acf4b01a602747c4800d1d523e440d2851501ae070c0bd817d0ff23c846f3839b24361bbc0948f8a81af3e2c04e8f890e6a1bcc90d8de7222a3e440728cc2812b02747c4838d1f15013e3fc861f1d4d00fe0098e6b009e02747c480131cd6000404a817b1e9600347548f8f007e3c84071819f0b9d0276009812b1cd500fe01f8f91097e06d404e817b219102767c7803f1f220f8c25f90b31f120034754809d1db203843d7871321b2035a04ec03f08623e4201fc0131cd63e3c1d9800d1d52144401f81591e96069404e80d303861cd4398873921ea1c348e78ed9036603d4411877b0206021c00080bf01f60f120acc0131cd60ecc71c803f9bce033c01f40fb8b52096c0228ea7006a08f411681cd1c8a3e0c1138a6f01f50276289800d1d520cfc1a48f891f16108c1c784410139004e0068ea900263d2a096c4bf1b5e00c48224047801a3aa4009c185002500fe7c78f8d001a3aa46f3803b073e14441e9806d247a1bbc86c8103008e00fa081d0d91f1a0f947c58f95088217dc1c34047a16612946f38f8f073e0034754803b00da1bbc3dd851107a63e2c22081b109f100fe7c48c9b1f15004e0238013000216c47c94013801a3aa401f8f89102633246f386ff0e2e004c1cc810280273e2466486ff0e2e204c6f3800d1d5200fc00981039f1e040c0068ea901c21af2009ccc90dfe1c5c06484230f5e004c387412b80022ee4043834908c63532094c403049903ee13a8f8701ef034437240e79db203840fc40e58882112435e8f8e81b3117c1bb405d801a3aa40db81b51db23d2c790817d0c6900e690d8d3b135d00360068f8a802f00f494b400d8002005c3f98e6b01ca3e3c02e8f89071e003428683d1019200e41fa8de70f2a04f488a91cd1db10176072800d01b23e2c073805d1f1a48c429040e79f1603941c98f8e80bb005c0008bb91cd600340728f8f0a1a0f5c1a2805d1bce04f476c84451e960e0c0d080c50f021f1483586e124960c64418405d87ae017206ccf8b01ca3e3c00b800107a20e4c06c87950f221bcc3f98e6b193a379c09e8ed91e9611140d0808a81b33e2c0728f8f07260f4406c80e71bcd03667c580e51f1e0e4c1e8800d0a1a04f476c8da31e9614a422281630342034c67a86d704b6022c3988831050a0362073c00d0a1a033c1fa40e58296379c7c5866307a200e47c4805d819e005c006850d00022ee47358c9d25221be201cc00d0a1a039200bc0171cd63d2c0c78f21033e01ec0bd800d0a1a034c0e187350e721bcc3868f8b00c20f443dc80391bce198c1b883fb05061fbc7c340399f160f447a5800d0a1a05ec069814b1f1e0e4c01c401782f6005c023cde71e96198c02340179e96003400b814b1f1e05ec2868f8b07260f4401cc297034218d4222808b0e61005e0628f4a801f1cc414081c8801b005c7c7800d0a2e3d2a006c05d1f12003c01c800c81b320bc7c3408ba1b2439c1c18013025100367a580d3001a3e4400b800f0716379c08980e71cd6327402381590df206dc38683331f1a0f3c1fa404781a6327437891311a35003600b8f8f001a05ec0238ed9027a379c7a5808b08823e2a045d1c50dc21b7c7c54047801a05ec007838b1f16011c7a5400d9e96005c02e8f89001e00340ac8039874a3e4a006c1a501a6005c7c7851100ba3e24007838b000204f46f3805b00e21dec3148bb91cd601e401c8c9d03b21bbc19680d9001901c60d280d30f2a1e5c41c86f30dc232740388c751cd60a048968f8680bb005c7c7800f0716022c7c8851107a63d2c02e8ed9027a379c072d21b0df21c343bf405d834a034c1e9851108860fd43ca805d21ea0c9c095408b9e960d5400b800f01163b6409e83aa8117005c7c7851701a6003c1c5808b01ca3c8407781b51b5e061c0b940e58116039400b8f8f0a2e243c73580e780021fca072c0171f1e1cd488a80d7a39a3e2a045c1a1002e3e3c0bd87cb0e6644c46648e6b031e059c79040179f16003c00b806787423e4a026cde70de632740388e6b0fde46ba00bc1411db23d2c0a58de707a2034c0078467071600046a18f89007a486c1a08aa70dde1bc437c86f321ce44c438680671cd6005c5268f20802f18f4223844b0342016c069807b01ca172c00b82b10a6e49c4300404781a6145420187310c69003e7a580470296035c821800f020a2f0c6638962801f011c0a58de70116035c7c4817b001e204c735400f801e05ec0008d45031e0644790804d00f6067c2ea814b01a600046f3805b007a486c8a686ef0dea0cb437081c307da1d0c06cc25b050a0aac7c3404d809a336a045c04701ae3e2408d84a302963d2c6f3808b0c52039c023814b01b1039e01e80cb00da1be4386821f0ef63e42045c0d71f12011c08d814b1bce00f47a580cb02823b64251843f08ce02cc08080d900da1bbc37890e70d96340c3b8801301ce022c2a5835d084e1c9c402869d0931036606b90428117169c7c940478236011c7c7846f020a0a4c063404781ae3e2400080d90116011c28084a51bce486c377873d0fa23e341f191d50a11022e06b8f89087e) (ReplayFast.packedGroup 6 0x27636b85e70c8101d62eb8dd680e72f74529889b1bad01ae68c8dd6809f017c373400b815e02c4313400383e607c4039806b177e027403a86d70b2a285c29d86af009e002c654921f01ba157c08281ed0b8e141c290814f02961c9484b85830dc61b5c0538031020e0f0c00184db025a1492053c0a7175605c428380030296148206ec06b177e02742ca8bc9013a1b5c0358073177e002c25d920105ae17b431480e5020a03744ee40e594aa209427484f71bde136c52c407380d62efc03980e3820a2dac18b8b1481bb461c403873b114a2dac45391b108a20c7462d40d7947a0c5c51440738dae01ac2f380730a0a191c04e851b09b6138c29d8ca9243e157c0f8809901ba0b4c2db83c300622f740bb81b8818b0e540f087b880e71b5c1c4809d0b2a01ac5df86d7161e002c29d8ca90d5e179c26d84e1018a01cc8e18cb31aa22d341e180e3056623f406b82d50359038e34a88cb0f122fc44a540d785d20b6a039c4e109b601ac5df88e9097a01ca062c06b017f2efc082409d80d602562f38dbe80e70dbc0f8858280db387c1ec8e1a80d701ac31c8d35238501ae036853b0bce158c0358411097901b629d85e71a6a1542005c53b0bce07c42db800b0b2e01ac665851f0979002e0f885b70bce1b5c29d86af243e0ef403881050876157c2408489001609e429085ed09d247dc465882480171abc29d921f077a04143c480710bce1abc65a81f1013214ec90f83bd0dae01b45de85b7020a10ec2af81ed107a1224654848100e60b042e383c3006205dc465800a80e7232c14840718b2a121a036cabf161d019633f84ef07fe11a43388d1100ca1b2486181a301a61ca41ea826f2486113a033c35f03d2291a02ec40106a501463469132809b19dc5c9856c80971b446ac4049851a1764890874711ca0862023cd710001011629684ea808706a46854029a24a003600a804300520d84006866080870a4c4364029891a0ea2006c48b002a290400685590ac2010c022805107460124025843f071604c40398db50bde1974014873f07e6399402683f302a600540f88d4d008d01360a48df0805304c40188029005e0f8c85982cb0099014602483a3009600c4014802f1872054c0988db50bde1cfc165865d07c642cc026cc4701fd012e014802f08c1011e3ac8567202e3b0c4bb8e90808b0124009c2f30025010e0188029005e012463b800d0746105c0188029005e122c0988073212636d42f78bdf0c6606d416582d3196500360068049002700c4014802f0e490036246880d082e0054520848b0262424c3b4910103e20bcc153815313622d92005c7ad0dc500067a5800d1d52000400581a5008e034c28a8e6b00963e245dc817b03861cd487a8f8b01ce3e2c00986630726010a009c0131f1a0d14379911501a600347548579008a47cc6f3404b8096011c735800b0a2a004c7c6803915f5012e7c5838b008e39ac00581a500263e340008345009a3e240258f8f088215e43c086e100a21f2a026c0131f1a0d14005851501a60f6401c83f51bce1e5402291150af1012e1c580471cd6002c28a80d3034a00041d183a1009a1cd402881c2808b03940054043828a3e3a005c0131f1a002c1eb8f8a8017012c41380431f2a068c0258f8f1f22004c7c6807f001a3aa4000800b1bce00ec065929700ce1bd413586e11066145c02e400b80863e540258f91001a0004069800b008a09ac41981b702a901160258f8f0002011c735804505c6068c0098f8d00fe1d0c39887ca8087010c0238e6a80cf016c87192968087010c7c4826f00963e3c7c580610346004c7c6807f0002034c28b87b900a305ec5dc40438016004c7c6807f00963e3c0d1826f002e379c0068ea90086014473580c5243a477a028c38b1b85010e0258f8f01a6004c7c6807f034609bc1a1800d1d52108c021911f0eee0d6200bc05b073a032c871801680973e44033804b008e198c6e18e6a809700347548f910096379c01d80cb00da1bbc07590e70de601c40098f8d1f160f5c030807f008e39ac028809d1db203840d081270e8602540da8f21063e059204ecf9100e2011c73580511f160034754804b1bce00ec065806d0dde1bcc0db81a3012b02040098f8d07ae018403f80010e86096c13080bf1f0e0f9c7ca81a704a23e0a025c07100ce0004025407180263e347c583d7068a02547c480d700e21e4c378809d070a018403f921b01a61a2c6f386d50c52159412d85f919be3e5206bcf8900263e347c583d7001a3aa428680d300720fd46f387930f2e44c43708d271cd61fe40bd81450c6a3b6204ec09500263e347c583d70efa44543ca80710a1a034c1fa407180263e344e48070812b3e2c0098f8d001a027475440679f16004c7c6800d1d520e2c033849d012a027621f84572392038c76c40959f12004c7c68f93074e379c90d86ef0e7a01c632d87d0807f163c0854013807e004c735403f9e9602747c480d3007e0f341f183e51f163e4406b8f95071a069428a81c302f61fe46f38aa700e2238201fcf4b013a3e2401f800d1d5203d404a843f08ae3e2c76c83d1071a1f84071d06d22d902567c580f5007e003404a8de70ff23a9c071851d0a36065427884bf24c1038e04a8de71d4e08f43fc817b008a0f4403080f51e96034c0068ea903fe3c840ca807b01c6067c26f913b103a))))) (q (q (q (ReplayFast.packedGroup 6 0x30e40058c3c82eb295c61041738616135c1c585f71c221a0c40f88210f661ffc8d586f702ea05cc6108c33233e301a0b9c38b0bee135c18586831c22207c0ba87b3235605cc0bb831716fd05ce0b98177852a342460c4175864205d20b9d13917fd059e1f78317020a2daa0b2cd7b0ebd056635686230c89055618685dd0e9e48cc89040719db601c20a6c66f0f4503162e986750be22f1c42680c508a105261468bc6827719e434c88050e6e1fec40d8de921e238440d1860b0c1245aa07dcdc901f503de0d180f6826319ec38c412d8cf219f2095c8d7151504a620c83ae824f15141054123916e02ca087c5d316b5042e1f389528207150c15440ff8d5e0ada07dc4e30ee503d6358833881d707cc50640e78a820ab2072c471097501ae70c806b109a031206ec2eb0d0903160d883d304c20d9a061c58908a502fe74e8bfc817b1a6c3fe88030e9e1bac05dc76302ae343a055c3611cd1029e05e83c2813b178401380b70e36184204dcec11fa23e8c7168e8f1ef606141da409585ce205a039c2f3000101c6368858f0bc2183c64f91990c8501b617b843680d717dc87b404f821e048c506403992160952015c53b2341002e1b2800a80470d3c4ec400b8b1a2032001c5e712b6000c038802b009e01b400588df004602fc0f88039231a01ac8eb806f862e318a01cc003009e02fc65d8152804704140f8895c801701cc0368023009e00ac2c48071020a07c42fa800b0d662a4a005c00300e2013c082815300161174001804f00e204140f8802300da01cc2fa871d007219d40378d5506fe175c52f40738016119c290406f804616245988317171101b6011805b8b2a385a027c0230b2a162401c807100162f244ef8105171e0c6c22e8ad68073002c0018039079a44ec1e788368073008c2ca8589007230e404a80710016016c31c804f0a4201b403f8bc913de157c3e7827b0caa2f7413981b1028e053410b825f03fa37149218db680db0254011805b0c72013c36b85e700060d2c314850d1c3601bc2af8ff680b7008c2c4800b0006179c36b86290a1a14943238d4f00da01cc04e805b013606c480390e900de3fea04ecf99019e01bc8748f9680b702742af850d00b63dac067806e813b08d46d6405b8196016c286806f0a1a3fdc1e4913b046a1fbc01880bb1d0a384c80e87b902fe3cea039c0230b121b5c2f386471a9e025400580030c5214346ef8e1f1c4637ac0d880d300be09b411a87ef1c261b9a036c0230b121b5c2f386471a9e002c04a86290a1a01fc0368ddf1c3e388c6f581b101a6017c13686e680db008c2ca803900e22f2404a800b00da157c32a406d8046162400180710b2a00e45e4807300161484244806d187101ce1cd855f1ffd01b62ca8c1509ee17fc646404f809e377c0688dfe809f03340658f56807301b4027805b0046157c00585e70dae18a428687d7013a00e44448647019e09ec0398ff71f863e5c7b5807f042e097c0d283f121563a1411e809880e7033c444806fa4360e6c408403980da013c011855f0b12000c2868639046a353c0378dad1f3200e47cb406f8c52008c2af804f00da18e400182350fde030c039850d001602740d2806e813b3fec01c900680e710a47b68f6b1ea2162c7ba406f80da008c31c85b3009e1fbc0618003046a26fc02d855f0c5214343a1879100de10a41fd406f809e1fbc061805b00da000c11a89bf004618e42d987430e62143463a832d009e016c286806d0fde000c11a89bf0016008c31c85b30eae030c3a1873118ea0c3c29086d70a4a13343eb855f012a01c40f886730e3a01cc0a690c9018901b603880030bce1b5c1a5913b017a02ac08290d2809f008c2af8589012a01c400580030bce1b5c6ef8e1f1c1e0694027834b227618e411a87ef1a9e02f40558e231bf236a46f58105054a09a4020805f047a0812027c0951bbe002c70f81a50046162400186290a1a386c036807f00de18e411a87ef1a9e388c6fc8da91bd60324134804e80df002c04a806d1c36008c70f8ddf0bce1b5c314850d1bfe0344323827b07f237ac3c8805f04be01ba015c00b09c237ba011c1f1014e01c401580230926179c32b865d197e31e400186d7013a42d405f880b0c95008e0538493093e000c24480710bce00ac32c8563017e054c8c185cd06aa119c01381f10e46442401140bf80e20412015c0a7092601c42f380bf0ac641d406e8baf06de00b46b28cd7014200aa06ec5e7017e029c249807119ae32fc2448095014219ac15f81510bce158c83a86d703e20acc3258819027502fe038865f020a179c29c80030dae07c432586c71b16244a053c00b0a41025604a80710bce1b5c22f864a812b01c400185e70b1209f422f8aaa80e3002c293402399aa2d0a006c00d0162142a005c1f10006008c00585e70dae14fc0388589012a22143234095956e191a038c00b004614fc04a40238dae45ca006c5070d01002e005800d053a02fa006c4fd00064984005800d0dae179c0388ee509fe155c93080a1014e2f7a006c68f20ca14e42c484ff0bce1b5c340864b01b602841d8800d197a414c011400d80ae14e41b78cbf1aca16ec260400b83e2000c93080dd00e2003408285e70dae3364072800b0c8d0396016801b20ca0284467836f0816054a006c597001a0ec206ec0b1015a142a053c3bd0a15) (ReplayFast.packedGroup 6 0x15c28181690e42040408d81410faa1a3434885a300c905e607482e9056605e407482e9024a0acc0828169034a06841a6868d058604040a0837300cb3f8c706839700c9068608281a0834b0acc348834d034102062af80810cc1068617481f1173a157c040ccd9010103a617482db01d21a443468373002a31320cfd15b1871064e2b7879d17e901b6036811b19cd007600e8012831f03ac0f9801282c70f2c5d640c183fa03020a3d14f226e29120a1c1ef092904e60fe804785ee011a06dc2f3008d030614491b71aed022e17a836b008d003e7f1827d07a23d9c06d8fbf018202a46e181391fda145c1c989c1028604f4779844502c60684045800e82873d9c28b8fbf1d023adc0a38143168a1c0438286e10e1a07141468cf4827309f47b380db1f7e02a46e181451de606840a3832f0271051e11e8d331d3104e66e1814b1d0234c43ed8eb681df3b740a38fa2812b233c1b2860c808b0c44022407f89e61824228407b89ae06ec27a851880f3175c3834077834a01dc8c3819280ef22740c9807900ee232436c807b00fb09c412a407b910e0c8404a887080ef1ff403d810523f607c42dc81ed119201dc36c87510b2e03bc3098ea480f707c43ae887d00f60c8442c407b80f601f41848305055e21aa03cc89d00f2064c12a807f10e20c84443407f83e221743fe874f035901e644e87fd0f9204e42ec81b3033e01dc03d807f00f247ec17382b30b7207a467d854f118214ac348866b036a3ccc73d818f1059067e357819e836b1a440788be3006906ce2a5807b00f201f48fd82e70b72210c7388f2320fa063c8b141398ffa1d3c09c81f110ba06b603c807d0bb606cc1258309109104e63a7807900fa214c3f181ad11f61abc2dc810105660b9c8fd807710c2218c0f481b50ad60b442a38138836b1ecc3cf807b00fe12d4476888f11e633e40ce88d8836701e403e8248835b064c03f807d1946461a0d3c66f0d71064e0c9889d034b0c5c43e419f9a260f84358819f0c9e08ea0cfcd13215a01fc03e8cff1aba1bf47018d6083273374466418381d204d60a09096825b35b4043411184aa089207ac4710d3e1fec3d290f104de290c096909907de0de41ed401f803e06740c9401f803e1f1c0c9401f81ea060c0c9823d0a96078c0cf907909ca048409a80a50afe007c8448ab502222b7453881ca833f03d42ee8b010612375a09ac121092e08e207ac317030619d434d87fd0f92064c2ee8135061a35d411e831b01ea2cb42678dc91531060e2ee8675047a17d46ba8183129e0c5c6a04193832609542dc8101033e02cc0c185dd0cea461c6eb903f0ffa0c24328879f1606109c6e4893c833f08f42a5819f03260acc17391fd2135064e0c9830d199d067e0c9830d0612095458041958bba375a0c9c675016617746ba418382f60c442ee823d0a961934059819d062217740b5864d1dfe2e548c384d7016617743fe88070f921cec2a7852b030605544ab8193176105560aa91b0830702cc0c18a0b03273fe43c14191a04a25146eb4087810a021c05780b10fd106263e3908902ea47da0c3c0330bca1524117817c82ff1b64343417d8b5e36e42a840818102021404182771d32216a0bbcb49062e2e7a0bac16b153904762d385a30c1e219207dc11d01f611b4601817501f619e4696417581f611b40178bfe81f730440c28c0d005f03ec0ba800314b600bc0f88d950d8a375a07dc0fb02eb04740ba86970dda234c237848502ee054c0f189db03e207cc1068013244603ac13241779b92461c4a387fd06221f2410687a903e2276a0bac02f02ea07c408e86ed1b4e276a0bac11d005e1bb403a820c823b046c0ce872102a503966e48152805f039401781159b9236540a940fb88ce03ea017c02f022a1a5c3744115823a00bc0728467022a19e446f8d2906aa046c2bd4115805e0454582811d805e2b1c01780e508da11cc08e84d317f6213c45d8c96823b259c44d88bb1b6504564c484d318dd00be2338697005e045408e8432822b1acc6ec802f01ca041408a8479172225340a48003123100be072825702ea0394358817f1b2634740018c950be205dc8c3802f08a2200c66084410e3e14cc5a7417780063254266815319e217ac0be8ce4805f14e4266869108a213a469c8177005e007415d882a830b461c41487fc82eb119c56f817511de05fe3598dd91b2505f609888b882ef05dc2c687a682ef32546c981770a721e9a0bac0e50006119c56f8d93192a17c40ba417783d6341c45c417588a213a429040e581ca0bc4059811588ce0472072c0b308ce398407280b3022a02cc5e5910321be19d41aa8d2918450456267847b08e212ec4238c0881cb0bc405984cd08ce2aec08a843d02ea11ec07241758cea0d5469480b308ce25f4611417393821754144915282cf07f4616413f85ee1eaa032cf0b1fda04fc760400b8016059c0b9806506420be456884a105dd01960b3817300160c5c1128b890b260c92005c30b02ea23340bb817d02e630e4032800b180d019618584d709de19fc234817f103e1b3c315832100c905fe3cf8ba1084a17443ec417d861605d418b8105171d05de1858175119a135c314850d186616f433786830642101c61c8ad7184201946038619093105d626b8a56801705cc18584d7233e05d40af91ab1a461ed42f887ff0dee)) (q (ReplayFast.packedGroup 6 0x22c1b58bf7153104a60a5830b02762d441158b07026a04ac0b5812916aa179408e414b826a08ac09d86b70d6a21044aa898d0296265433a816b230e0acc2dc91fb0ffa04040f487c9207e3bfc3d4852b131e264447b86910d5e260c3359167028625ea0a5c907023e022c1b5893303fa263a09dc1f1026b04ac48d830b145d04ae1848311128101ce4d581fd00e504a68c387fd0f921ea45a881f1145d01d61848074824f2a1454181d5135503be09381f101dd049e2e8811d825a07a417385b923f6347c084811d000a0b6c19a80ed0532130a08ecc6902c1042635785b923f615040da85511a6a180a077c2e71a3e33b2070cc190bba298206cc2c502d60b1454e40958cde19c450889fb012a003a06ac9db17d103360a58dc31565031e876873b034d02c62798054812704140078152811f098406a8054810311c4049407f8c76055c3cc400d83e2003c08284530019001e003808e80cb1894202406189a61afa028c19720de066a026cda516c100ee05b8610801b0134361800300b2009c00685e70a9618a433a8d71007601840328699100e1cec02891b10dc60c6c00181bf1599014600686750e5a01448dc832f1e9d014634c88070e76201439b81530b520c6c4958a1f1442243403d807f03f60142032c1f303da00344368467018e414c084885480c300ec0068124807727345b5800d1ae2000c8c388030e9201845d88ab10f8607f41be821b1b1a00ea030cb89001a11ec554807f007700346b8902f03fa2f4416091b91d563e8c077827f029e03846f1803b0c160192026c0b1023a179c32085ed01b2003490a89cd00770034554867517123b4481781fd08a21fec160804d23723e7c6f98eab03620c9c3ad86530a6a14dc03083dd0076033416680e1010102c608e85e7016219042f6800d024a0c6c006867500b2009c001892b024e2b0449b8a2115ea11ec5f94127801a16a40018451159a016476888070e760c740d8802700fe049c50c8caf1259049e495854b0c521b8c028c47b037e3a848d8876f0bbe035442b8050824b0c6c4db411d801a01648fb40b180b200345ef405999ba037405881f10da216542f38409242a01646c582f71be22a7a02cc59500b207c42db40fd89da076a07cc0590b6d02c62ca86d106ed02b605680b10a1103de12c81e91d3d03c60e7864881d30bac00785931f7d037e2ec8efe8087068c13080f70dc2010a06bc00f05d200ba067c29f1241015e1c58056818b0b9c68f40a39b32488c46f407780ee2002049c077027501ae03b806a810701dc062401780ee005a00cc0770031020603b90d480cb01dc18a405f80ee0caa02ac077038d014603b8710808701dc4dc402f805e14e42c68ae11fc601441d6858d002a38342b080431fd20f946774043819e0f442c6802900c20e2c2b29207068a1df43c09115139241ac02a82b903ce020c7d480431e7101561b2858d1afe14e43488c7900aa1fd425283b880ab0b1406f80f901fa3bcc2e48f3880a3163429c81271afe1a442f1921f101a0ae41b480f1058500be2c68892801f0ba43a6805103ae003413d8057001e2704082802f0b4a168c6a7820f1aa2049401381f10aba155c05485af0536024c8c388070e76035c03280e90ec100be34882b300a200540b48057001a075c01785730cd6125441582b31976003c02b81050586040402f831700a9017e5be8b71172229e45b64055964a2c6c58b8b3914f100be082802e80a30a4c159800d001e01443c3812480a3425c6e4807700ae0414028846500a6040425d800100be003c00682b30236128c23780b31af201546748c7917922f1409d8bc280ab13244218e2f023a1f32028c00f001a0acc0f887870b45003e159868d05ba003c00a8169001a09ec0f482b30586014c0f8868d00ae041402886c10d8641cc36886a1117e1f9c2d08573098a0b4441581b5116a06bc280886906022e5a028c68d05660b7c34681350d51003e007868d0566257c16e400f80ae0414007802f90f2225a007c057020a32e40b982a71ad214f40828cb9054e015c0b9800d0d1a015c15981f303da155c41590350a0221a47de400d85d20acc161810700a61f1c02a8057001a175409580511b9227040828d7f001e3fb4706802f047a07a40408fbf051a225c5be87f105a22e42040d12d1abe3a0202ac00d025601446e482e900ae270415981051976003c01781ef03e20b0c3e3842d0b3a041c05181610bca22ac5de91af02522142017c2a702e63efa006c057005e32ec25d812b00a20ba43e3800f1fda11bc00186d713c210b42f085c71fc600342208ff0805f1f1c17482b305861a4409580511afe3fb401781e903e2060402a8c5d1fbe32ec07d8322805f04ac1748fed1afe0acc161810700a61f1c028869100ae0acc08282dd0b56074c14d85e70a7200bc2b19057010104ae09582e9030504ae09582e905660b0c174814105b504ae02b86930d221a3432c8dc905d20acc08280151a9e354416c8d49015202e40a884a3058633ac0bc812b000610b20bcc9c10baa3efc13b828d15fd054608d815081d32de42ff91b112ca06fc5f340658b0e015e174805717ba015c159801501d2019484b813d02960b840d581258b46000c2d240e985662052032c27d002a0a4c53882b300ae0b0c09e814b023622344c5405782f20ba407481250566) (q (ReplayFast.packedGroup 6 0x1ff43a7803f147d01260f8867513da01244e689ed0cea02f418989a4809326d405e89a2804f00cc04981f1020a461c3fe88030e9e1bac0248027139a28fc5c6803f92c201fa013c0e3020a00cc0f88049230e200c3a480930d2e009c061800d013234fc6b883731552273451f85f51712375c0fe91b9007e086a024c033230e201c39d869703e2049401d802700060c6c50d892f195e2b3201dd18710061bac3fe874f006607c4049831b143602ec56a4033822200860828a9c8027004c03a8cdd1705004e0258073004201240a98079047a004c029803b006501e6045807900e607c45a8408b862e00840248321155d01e6039804b004201240a98053002600ec54040738096012408840538096014c010804902a5014e025804900f226ec33d802113a201cc02981f1017a26aa03cc04b00e6014c024802100ea2abc6bb87fd10061d3c37581f1148a01fc1848b0680eb01240644073809200840944053809200cc088804a80670124574813b00430084025804904a900860258013183207c402986af243e14ec010802b006601cc4e28a2f070245740f981ed0b7217dc0da8b5280e72b2c0828013183201cc5e58bfa80e701cc01980531832012c00984a703e201d403c801314fe320c07981310bda12e203ccc19009604140f6807300260cb40bd83b7183613ec604407580a6306402581050026129c196817b140628140f683b709f627f2039c9e500a630642f1804b0a7615945de80330bee07c433a871900e500ce0098c1903e2014c015802116ad00ae36c809c804304140298c190096004c0f891870ffa129c90f8071006600c40108751179602cc015830914c100ae336802b0d7d01c629d85e302fa02dc69980a7070101660be8023046234ca029cc1900a601c402591870ffa42dc0f88c49150e322c1118321020a01e45778059191101c602591870ffe07c43368629221601c436d833b150a0c24316819d23163142038cc1d0096461c3fd881b03e217c41908071140626ac287807480e3012c8c388030dd607c431d8135024e003c02cc2e7005d014e60c81f10096014c5aa89c5244628ba029cc1900262d5c4418027056a452a01dc03b004d012e0098b590642372457840499b92004a022c5ed0bee067a01fc245073639b2009c01319ba004c036808b009201c40298013007e011484e8059009602cc08c89bb143a2abc57382871fce06fc3b6404b80962ba2022c05300b204fc0508071009202c45d48909008a2912058c0a100a601c4024831b143a2bac4988044814301b400940538092004c02c80dd05d60a9c0958d6900da1a3489f8053197607740fa40718092004c02c8907131a255448d8287063624cc06e82a713260e44074898e809301640248c1880970dac09d40498026022c025807101420bc4058811f05d61a3460f82b30cde279402484cb175102c64f280c9009601c405080b105e2022c1108715002633745578709175102c607080128143004c01f849b0da6425466e8d1680e3004c01f859b00e20bdc68a407180261b4403880a1071101c6009803f00e2028603684e680e317a42cd8cdb014243a46fd404b802600fc3448593213a012c2da85e900e2139c66d80a1236644ea025c013007e4274178836b011625ac4f28b83183e305c0df80c6808f2aac07b40138026308201fc0130162038c02c808b00da0bdc0a38467027211ac23a8047007e31b46cd8c80808f27f46cd8a02807f0bdc007814f007e012c607804703fa2b8a0a7c0e306ae0bdc0ac80b3190a1764833413985ee01b4007813901c5051e17b806d001e038c0a3813982721a2401f864518a60fbc5fe413993e62b6409c8c4e828f2794082800f028e255418d8932828f038c0a382f7020a022c26c81570636053c2478b9b03262ea4344803f160e19145d6800b1749055e0078aca829f1b442a68bac828f04140078059027f2ba409dc31b174d04ae0a3816281c327b4644813915dd01660f880131842038402c8cdd02561664094412b81c20a54095808b027629144e88b7f0ce22f3c09f8ba88277038418b831b0b322a62095c8f517f503860828b83001e032618d920c8163003c08290a680b3004c02c8c208027004c47a8951062e2fec0ce89288027004c0458dd6802702c40158013165500ae60f85db14c1004e05880e10c5204ac05880e103e6217c0f68751002602c4070885f00560c5c68c40b1827602c40778b2b062e2e0a058c08b1bae133406491870ffa1f24058814f0a0a05463d488de829f022c6eb80c9029e25d406f8bdb131d053e09d808b1bae03248c387fd0f920acc00780b10d2e07bc0f487a911be179404383510bf61ba2064c1f10116052c0f88b51019204ee0f8813a829736cc6eb40b183e202c409dc16b15d20c845a840b183e219b48c387fd01622d444c689970956032618b80ef174d02c63e3813b230e1ff404580b3029a02cc04587210202305c4b59187100e1cec3fe872f001e0e2c33a8317037e062c0c68881138a2cec19887c10352032414080b08277022c3e380b31bae03bc5c1413595da488c50e412b820a003c09480030256274418d89ba825707c48c388070e7604644998aaf143a32bc5734129975a0c6c577402b8a76000c66580eb00560d541788bfb232230245ec8d16811708ac0a5830b138a2c1c0948b59023e) (ReplayFast.packedGroup 6 0xde01e8789007a00fc00e804f03e207cc0f6886d0ea227b46ca89ad0bb6067405980371bad013e00f8d95141100f601e85b9020206748c387fd0f3e32ec6ca89ff016602fa01ec2e91b9200fc1c5801f007a275442589d3120607c40178675000631fc4d389d713da176c035403d803e00f418b89c6807b372401f81f111fe279c45d8003140233946eb40398166013c1b28214806f0c245964033899a1fb4059401f803e0674019401f8072176400f803d02d637748c387fd0c9a1f242a787a90a5600dc46a815111861a4403c4037807217648c387fd0f92153c2958033003e179401b840f081a05f40c38085028500de00f85e50d5e00e42ec803d230e1ff43e4855506aa377432684cd0c5200cc21a86c70d2e00dc36e403d8066461c03087fd0f9200cc272801f0d2e00e431486dd09e21ea403e8b8a807301d4019801f007a422401c85e90122023444c889f17022e248c387fd0ff61f2440d808f19e604445c284ef21e246ec2f68b8b1c8a024c08683550b0a1acc02b808081272e1444c801320f203d4040408f8d5e1ac45c5801309ee46ea046cab902fd00e6019803d00ea00e45c6403d807a05aa03ac31700ea1abc019801f166a376c019854b0d2e007c196818916522cd48c388050e6e1ff43e48b2d09de11c4863893b01222cc429682e502c901d60c2807c807b1f1c0194037892200fa019c111011a00dc03a8033007a0acc00f85e5010e2cd406f8b310a822ecc8c387fd160222a449d86af10061bac3d9808f0026061c26881ef1386105431f8b290bda13dc8e09026811f1abc59a80df16621504348866b003e2c045d985e5010e461c40186eb09be024c04785ed1c8a066425b40938a821abc348866b160205b43518afd0bda023e8af89c2811b00dc2a58ced230e1ff43e480330a9e14bc5994075a30e1ff43e4807500661ea459940759b2a00f401b80331766461c3fe87c9003e1abc2f2808d0a9e19443cf8d3d08b6109a019c01f00ea1abc2f28033011a00f48c387fd0f3e007c33685b91b9232ec08080ef1d3a25a2046c4cd177602ca019c03700ea007c2f28087007a00cc2688013062e2e3406f8b890d22150403cc2b303d207bc4154033862e1abc8c387fd0f66007c5c680df029a2e243488541056607bc33583fd03d200cc25b8b81002613dc17e4075807a00dc8c387fd216e1ffc2a5866d19da01d403c808d0c5a0c1c5c682fb013d02368c387fd0cea1fec85b8421062e2e3417f809e80f30c5c5c54075806e00f40c285b90202007c0f482e723f60acc2a58ced230e1ff43e4854f0a561e7c61d88c301be30d4348882b00261e3c6588c26807b00f40c28c02807b007c2f28037180a2c9c06f8c0111660c5c5bf81e9021100de01b803d16fe0c5c593403d9b9218a403a8079011a00fc1c59187007a0c5c43d407980ea135401b91870ffa1e7c03c4075806e461c3fe8dc90f3e01d469f80798e4232ec080883e80eb461c3fe87c90f5201e44b9896d0a0a133403a407d862e2cca03cc4d900eb0c5c8c387fd0f3e1c8465d81011d3a2ca201ec30f100e1cec402873708ee06fc863833107a606c40474037818a007e01e801f0db201f200fd1870ffa1f243d480750bb2007c01e8255230e1ff43e482c50a9647ec17391fd03ea210c69785550002073407880790e8a1e1401b8fa480f3461c3fe87c91a5e200c3758749058a080c103828300a634aa03ac01f007a09542dc81011b9224940ce8a7509b232ec8b38a7c803f007c6ca803d80f200f4286801f145601e401e850d062e01d203ccdc9022101d600f8a3e80c300fc6bd8074807b024c03c803f007a124404c809b230e1ff43e4866d0aaa0d5467180610025026e2ee91e1124d02664a7808d862e24ea01ec09b007a244469f8098807b026c2a580d900f224548c388070e76200c3a487fd0e9e1f242ee809d21fe36c48d8828715b641342a78247043200f4065808d0a62099c4d98206813b461c3fe890119ca21da04dd187100e1cec3fe809b013a055467280b4813b478404dcb7f09b228fc04cc0790329024e00f8a628117342401f407980f237242fa4079951e0b140884075892201e2011c3610a76487c2f181ed0cc20294011817c8017024c005808b15f1002e6f28bb705ce32c46f28bb705ce31ec03a89a116c6324400588171931024e0458cbb15f1022e1908b6280eb01d45b14079824245f441a823880eb37241908af880e72cbc5e3831704fe00ec5c340698f8e318202cc8c5010230a2029c26304da0862025cfdd1fb212b47984049979600fe007800c80770bb419a40338cca1de2013c5e30a760162006c033012614ec357886d0d2e009c00682130abe00ec0618003078e07cc0f6849501c6046c21c857f09061a54280866b057a34845ee80cd125e051407e82c8807700cc006810501c6012401d803f03e228fa01fc6750d36200c3a481f1054e2734144803e809307c4153867513da1a6c4018749171a00fc143804a807f157c468821c801b009c019809310da07c40828697001a19d434d88030e92012401f8b8d03e607b4357880d0bc60414153836301c6012c143821d043201a40fb8ba30dba1b1c272842f073e026404d404b8636289201fc0e3006604140498027001a2034436804903e207cc0f686750d360d8c01f80bd1746236a01fc8030dd6)))) (q (q (ReplayFast.packedGroup 6 0x27c4190842a800308941798037001a00fc003803903e20894023804103e600740f6853b243e0da42f18bab033a01540098d71000207f44f88d95145a013c1888a1a809f00dc768800d009e01744cc8bcd1239013e4c08bcd122d007600e8224808f089401c800d243e00fc0c780470072001c33a800d006e30dc4b8869b06221ff4401874f0dd601fa023c03903e2001c53340418b2e03e201cc039003e001c01b816702ea001c06d4039803e2b3a014cd1d1b6612446684019803e3032003c01f0032001c633804e800f0acc0038019197600a40ad80390082011a02bc01f0321011e00f8dc9128a4094606878d1845010601c8019000e00a40ad8cbb003e37240ce8c5914f6276c8eb40399b2a0064014801f000e056c00685410d22461c3fe866d1b92251401c8a311a3a1afa01cc01f128a36cc5094029800e00342d58591007d001e014800d245a179465d85410d221abc335800708ce00fc0238039115e2bf445582e90c36040c099857711f1001e00685410d221abc33585e5008e08dc00c8ca5245a20d41ba81ef03d200a411e8cbb00ae107419f803f0716007c174849d1fb639f47b18041000d015e01882ce8073003435781e9030100a600685e51976150434886af0cd60ff48c38019007202cc01480478a821a44357866b083648b40f481ef0ae100a63fd881b0ffa1ecc00f8013161a12c41d9802915f900e691685410d221abc41a866a805317b446340279fda0e8c8d74019801a178c01f81f1015639a4013803f001a07cc90f85e3015607b401a80a50d4a035c47b8e6906aa237400e8302801b00e40ce8019005221b401c800d007e07b40238e690d8245ca023c01d06d1003601480470166006401b8d7100ae00340f88597194e016c8c387fd10061fec85b871f1036018403380690bae28b418485ff1d7246ec3a5905b21e20ecc2748a97077e104c0094069816601a46fb8aa1145a07f411f91b880d30c84569406780ce288c1908a3680cf461c401871f18961d2c50a406194ce02cc5258a2d06122cc202dc675165a31041ef821080af02cc33691870ffa015c35f81f1230e200c38f805b00c207545e68a6880c32a8c030832116d101863a58aa280b7154c02d8b6706422a8a02dd22314cd015e0f890e48053372401c803f00320b9c01781f1008e00a48c387fd016600dc336805721ca1afa02bc92304122522014c039008e00642f386d9007e0acc17385b90b2e00bc0148d7f066e03ec3638bc11fda452c00e8ceb028203ac47c84e7005a02b42544039808e006401c85d100ae07b40f9803f1bae048c019405780b6006201cc01903e200e426680571bae016e0f8896080af01bc68c403981ca00640f681f303e200fc0238057007217d401f81ed03e2054c6eb885f17da03aa01cc1230071015e34b86dd21ca1b1c35885f505e2375a023c019000600dc33a8115008e015c0a9805b21ca01846ba80d70ec901864bf80a312e9016e02b8047022a006401b803f0fbe054c33a800301ae015487287651ae9015e33a8037003204540238057000643946ba89490cea00dc00c8115008e015c00190e51aea0cf45e3892280af07b40f9803f0006015c2fd8d6f1b0e20ea02bc8b9192a488c6c940559172199c8ae8c94808f07c400cc055008e0064035808b003e3a2c0a54055808e0064035801f033a2512023c01900d6007c53d8057008e0064035803700c2375c01b806b0032011c02b805b003e22c426c899d123e488c02a899e80c3016c00f8a7318be375c91188b100aa318202dc0b3003e29ec6eb405780323a2a02ac51f007d011e00c806b003e29ec74580fb23ae007c68e402180ce00fa00cc019003e30ba00cc03700d600640108047007d013e00f8b2e808f007c0238b6100b61b6c19d40478716007c0238149009e36544ac404f803e0c2c45e8082808f007c6184021803201ac00f85e9009e00840a98867053e203c2c88046809f0064067801f009e2cba00cc01f1846006402a82a102a5015600c8061197618a407d80c5230e201439b801f02ee01ec26b801f09de43c466290c70c0e18140de88a300ae0152030c0190bd2461c401871f00d600dc00f80610042054c49a86d9053e1d2c4cd859123260a8c07b406180d639dc00f806b0032250c0308dd7018a28e2030c01f2442265c18b856912b1006600f806100e601ac00c8061230e1ff400f8069083e01c46768bb480e3007c4cf84d7230e1ff433680ef00e101a600f806900c101c62558b608033007c6478af3230e1fec40d910d006e2f1c141801f11e20a3c00c879107a6015c1fa406b9b92018600f8c7280b7007c5af8b6102922c2a027c01f062e2e1a01bc05b009e07c40248c71007e00dc28680491a4a07c46eb885f03822802027c04f00b7007c4f4404f9386013c48281f100b60c244d4405b83da07cc0f8803f006e1434059805b1bae217c0758031014a022403883171a320c841738dd113d5016e0f880370a1a02cc5008dd6809f007c0bd804f18e20c2c0f889c6809f270c01b850d0166007c4f18477009e475c18b89d5195603bc19089bc809f013c4f689e3062e00dc23b850d0166475c01f81f103e6165c0f6885f0ea203e400e837a809f00dc00f8629009e27dc0f8867514022132027c03708ee18a428680b323ae007c4f481f1140100f60a9805b01f1) (q (ReplayFast.packedGroup 5 0x1d241c0921f00060064009402194560024625401d8002003400d84a701661a5c000800d003600ac004801d1bad006e000801b09c6001c0068009007a14ec2f1921f007e07cc0f68023095e02a405c809700421b340188bab00a10086160819a80371a5c0048001007a00348c387fd0dba178c38d8013009202cc29d801b00ba21fa00dc0090cda1edc00e86be800737b40018cd280330f04052866080133724000400581a2010a001c3cf001a16a401b81a30a2a034c228923f00a6002403b4001800a000400181f10032006c2fa8021001a001490f81f303da00fc00c85fb03e2000c003803700aa375a010c5c1062e10aa00dc2e719610066003800d0002000c00285e30a7607b40f88019095e2d7401d4019803200140f681f3001a487c8c387fd007e19b400d80330d7d006e00281f10be900660018007001a001490f86af000214ec1de81f1230e1fec40d88030dd61ff43a7803f07161acc00c8c1300b230da00cc6b5000e003401b8c2500fe33dc7088a5e800b000c01080370002461c403873b0036007c006801903de179445f86af0d2e1b7436381e9000e167c01f802509ba0ba465d8721020e0354073886f175600148fa8026804b1f1c2734021804a006c00180070d2e167c00f8001230e1ff401f800d0cda28e435f85d102b60134043802119760ba424e8fed062e261a012c01b0006001c34b859f007e007c68e8617170e00a4010828b058208a200dc01f230e1ffc006866d003617442f28a7b194218b200dc01f000200348fd8003230e1ffc33680870036056c22c8b9514f6210c0b0862d02fa223c812401b801a0474000400380020ba4001801b000e00fc00685e10dae29240f48001056607bc01280ff212e18742f0849d020e00b4163824f0a4500b608585208037000c00081ef03e200342f091870ffa1ecc357801f0d2e409400d801305d21f1c65d8721020e139c586850102022c247f88845076608cc226401b80020ba4001800d003611f46b783e88037000c000909703d20acc0f781f1001a178400386af006e007c34b801b005a00c42a390370d56077c06a824f05b604f431b401b8002425c08081e903de07c400f86970036321c07680351976211200dc001000e00346c888aa8033007c01c40038006461c403873b006e007c00c801b0073015c3aa8a6512de32bc5c3401b800200fc00d800c8033000c00685e1000200fc35791fb195a133400c801ba43e07b400d8752803300048c387fd001a007c3368a7b0ece1afc2f68cbb0eaa43c400c401b806203ac5ca4003801a1784000803f0d5e000c5ca85c700c605f433286590a921ef400d8752803b) (ReplayFast.packedGroup 4 0x16e408081e923f6001c001803d0bca00dc00f80231b2a006c006801d00ca0ffc39587a0804700fc01e81f100020acc17380190d26008c1f5802c800f00640f880010be205bc01280b3000e0bec7174025803200fc00581f100021ea43e482e70db6043a00fc6af0bee0094018802d0b8a06d2005c00b003d00962f685f70069006600c803f102e0bcc01f4023a3f60acc0f488f68037006c011802500560104082803e8037001c18b80290542006a014c1f10051010e27b8c0e807f001c18b801a8027131c0094037883e00da01ec5e5025900ee33784ca807303743534037816613444478012806b2bf4016400b8642001a000c001001500ce000809480630004022402d800230e2015c00114d900a600085bc804f0004121402580023732011c001221100860008c06803f000456b401d8002305200dc001171d00660008c3e801b00046154009800229da003c001166d000e61e8001800607c403580008007000c004801f159e000c000801f06420c6c30a8b0a8007000402486970002003400d802b000e0e0429d85e30032000c1c583288033007434b8001001a006c01580090042001c01b8309152a2d040608b3e800700740038675006e008418480030e3217dc59840038002003400d84a706122cb423b86970056461c40287371006))) (q (ReplayFast.packedGroup 3 0x45c62390590f7e148c75f88e7002605740258009001616cc00680171f763d8c79a800502be017a00bc017141d00367f080171ec1002e5a58177127e00ea004c003181e010c1808feb18ca11a464940078002166400740039b4240d4000c03f033a00fc0828003003218a400582e7000200bc01685f7000e19c40198d811afa002492d88090512359a003c019001600fc08282e7000200bc01685f700060034013800700361afc3f5863104fe0cd2000c03f0006002c00682b305ce00640038027000200ec01691fd0f0d004605c908c801b00fc179811322e600443f78334800f00fc6ca80b28007008400c803f0016) (q (ReplayFast.packedGroup 1 0xacc34682df000e000c06e82dd001e0b146a881371b9201b41928133094204bc0b880b300721b0435d86c3002a353c0eb8d4904f644fc057825b0022) (ReplayFast.packedGroup 0 0x105ee000466e8001044a003c3d58001044a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok35044 : (runProg 6 (evenMask 217) (s35044,get4 s35044 0) p35044).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H4_R1_H1_R1_H2_R1_H1_R1_H2_R1.H2 := by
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
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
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
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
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
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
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
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z582 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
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
  have Z658 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z666 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z667 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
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
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z781 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z828 := (m.upC 16 0 [20, 24, 0] (by decide))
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
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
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
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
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
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1092 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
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
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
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
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1359 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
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
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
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
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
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
  have Z1674 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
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
  have Z1767 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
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
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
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
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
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
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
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
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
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
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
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
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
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
  have Z2297 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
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
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2456 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2486 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2516 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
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
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2583 := (m.lowC 49 0 [48, 51, 53, 33, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2590 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2605 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2633 := (m.upC 50 0 [58, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2640 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2644 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2648 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2657 := (m.upC 50 1 [54, 58, 18] (by decide))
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
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2722 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2723 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2729 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2731 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2738 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2746 := (m.upC 52 1 [53, 54, 48] (by decide))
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
  have Z2828 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2829 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2832 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2833 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2834 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2837 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2838 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2840 := (m.upC 54 0 [52, 62, 22] (by decide))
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
  have Z2882 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2905 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2908 := (m.upC 55 1 [54, 53, 23] (by decide))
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
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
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
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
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
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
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
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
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
  have Z3899 := (m.poolC true [13] [2, 4] 1 0 (by decide))
  have Z3903 := (m.poolC true [19] [2, 4] 1 0 (by decide))
  have Z3918 := (m.poolC true [28] [2, 4] 0 1 (by decide))
  have Z3923 := (m.poolC true [31] [2, 4] 1 0 (by decide))
  have Z3927 := (m.poolC true [35] [2, 4] 1 0 (by decide))
  have Z3931 := (m.poolC true [37] [2, 4] 1 0 (by decide))
  have Z3947 := (m.poolC true [47] [2, 4] 1 0 (by decide))
  have Z4062 := (m.poolC true [13, 26] [2] 1 0 (by decide))
  have Z4066 := (m.poolC true [13, 28] [2] 1 0 (by decide))
  have Z4069 := (m.poolC true [13, 31] [2] 0 0 (by decide))
  have Z4074 := (m.poolC true [13, 35] [2] 1 0 (by decide))
  have Z4080 := (m.poolC true [13, 37] [4] 0 1 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4086 := (m.poolC true [13, 42] [2] 1 0 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4094 := (m.poolC true [13, 47] [2] 1 0 (by decide))
  have Z4100 := (m.poolC true [13, 49] [4] 0 1 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4135 := (m.poolC true [19, 28] [4] 0 0 (by decide))
  have Z4137 := (m.poolC true [19, 31] [2] 0 0 (by decide))
  have Z4142 := (m.poolC true [19, 35] [2] 1 0 (by decide))
  have Z4146 := (m.poolC true [19, 37] [2] 1 0 (by decide))
  have Z4162 := (m.poolC true [19, 47] [2] 1 0 (by decide))
  have Z4167 := (m.poolC true [19, 49] [4] 0 0 (by decide))
  have Z4178 := (m.poolC true [19, 55] [2] 1 0 (by decide))
  have Z4193 := (m.poolC true [21, 26] [2] 0 0 (by decide))
  have Z4195 := (m.poolC true [21, 26] [4] 0 0 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4211 := (m.poolC true [21, 37] [4] 0 0 (by decide))
  have Z4212 := (m.poolC true [21, 37] [4] 0 1 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4314 := (m.poolC true [26, 28] [2] 1 0 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4327 := (m.poolC true [26, 37] [4] 0 0 (by decide))
  have Z4328 := (m.poolC true [26, 37] [4] 0 1 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4347 := (m.poolC true [26, 49] [4] 0 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4374 := (m.poolC true [28, 35] [2] 1 0 (by decide))
  have Z4376 := (m.poolC true [28, 35] [4] 0 1 (by decide))
  have Z4377 := (m.poolC true [28, 37] [2] 0 0 (by decide))
  have Z4379 := (m.poolC true [28, 37] [4] 0 0 (by decide))
  have Z4380 := (m.poolC true [28, 37] [4] 0 1 (by decide))
  have Z4389 := (m.poolC true [28, 44] [2] 0 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4393 := (m.poolC true [28, 47] [2] 0 0 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4402 := (m.poolC true [28, 50] [2] 1 0 (by decide))
  have Z4404 := (m.poolC true [28, 50] [4] 0 1 (by decide))
  have Z4405 := (m.poolC true [28, 52] [2] 0 0 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4421 := (m.poolC true [31, 35] [2] 0 0 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4423 := (m.poolC true [31, 35] [4] 0 0 (by decide))
  have Z4424 := (m.poolC true [31, 35] [4] 0 1 (by decide))
  have Z4425 := (m.poolC true [31, 37] [2] 0 0 (by decide))
  have Z4426 := (m.poolC true [31, 37] [2] 1 0 (by decide))
  have Z4427 := (m.poolC true [31, 37] [4] 0 0 (by decide))
  have Z4428 := (m.poolC true [31, 37] [4] 0 1 (by decide))
  have Z4442 := (m.poolC true [31, 47] [2] 1 0 (by decide))
  have Z4445 := (m.poolC true [31, 49] [2] 0 0 (by decide))
  have Z4469 := (m.poolC true [35, 37] [2] 0 0 (by decide))
  have Z4471 := (m.poolC true [35, 37] [4] 0 0 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4516 := (m.poolC true [37, 41] [4] 0 1 (by decide))
  have Z4518 := (m.poolC true [37, 42] [2] 1 0 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4526 := (m.poolC true [37, 47] [2] 1 0 (by decide))
  have Z4528 := (m.poolC true [37, 47] [4] 0 1 (by decide))
  have Z4529 := (m.poolC true [37, 49] [2] 0 0 (by decide))
  have Z4532 := (m.poolC true [37, 49] [4] 0 1 (by decide))
  have Z4535 := (m.poolC true [37, 50] [4] 0 0 (by decide))
  have Z4540 := (m.poolC true [37, 52] [4] 0 1 (by decide))
  have Z4541 := (m.poolC true [37, 55] [2] 0 0 (by decide))
  have Z4542 := (m.poolC true [37, 55] [2] 1 0 (by decide))
  have Z4543 := (m.poolC true [37, 55] [4] 0 0 (by decide))
  have Z4546 := (m.poolC true [37, 59] [2] 1 0 (by decide))
  have Z4547 := (m.poolC true [37, 59] [4] 0 0 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4556 := (m.poolC true [41, 42] [4] 0 1 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4567 := (m.poolC true [41, 49] [4] 0 0 (by decide))
  have Z4568 := (m.poolC true [41, 49] [4] 0 1 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4595 := (m.poolC true [42, 47] [4] 0 0 (by decide))
  have Z4596 := (m.poolC true [42, 47] [4] 0 1 (by decide))
  have Z4599 := (m.poolC true [42, 49] [4] 0 0 (by decide))
  have Z4600 := (m.poolC true [42, 49] [4] 0 1 (by decide))
  have Z4603 := (m.poolC true [42, 50] [4] 0 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4628 := (m.poolC true [44, 49] [4] 0 1 (by decide))
  have Z4649 := (m.poolC true [47, 49] [2] 0 0 (by decide))
  have Z4651 := (m.poolC true [47, 49] [4] 0 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4662 := (m.poolC true [47, 55] [2] 1 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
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
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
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
  have Z4998 := (m.poolC true [13, 35, 52] [] 0 0 (by decide))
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
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [13, 42, 52] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [19, 26, 44] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [19, 28, 49] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [19, 28, 52] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [19, 31, 50] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [19, 31, 52] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [19, 37, 52] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [19, 44, 50] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [21, 26, 50] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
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
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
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
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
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
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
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
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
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
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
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
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 35, 52] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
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
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 52, 55] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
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
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 52, 55] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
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
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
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
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 52] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 52, 55] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5874 := (m.poolC false [3] [57, 60] 0 1 (by decide))
  have Z5890 := (m.poolC false [12] [57, 60] 0 1 (by decide))
  have Z5906 := (m.poolC false [20] [57, 60] 0 1 (by decide))
  have Z5922 := (m.poolC false [33] [57, 60] 0 1 (by decide))
  have Z5930 := (m.poolC false [36] [57, 60] 0 1 (by decide))
  have Z5942 := (m.poolC false [46] [57, 60] 0 1 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 33] [60] 0 1 (by decide))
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
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6104 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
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
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6409 := (m.poolC false [18, 27] [57] 0 0 (by decide))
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
  have Z6493 := (m.poolC false [23, 27] [57] 0 0 (by decide))
  have Z6496 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6520 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6548 := (m.poolC false [27, 36] [60] 0 1 (by decide))
  have Z6556 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6561 := (m.poolC false [27, 51] [57] 0 0 (by decide))
  have Z6564 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6565 := (m.poolC false [27, 54] [57] 0 0 (by decide))
  have Z6568 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6608 := (m.poolC false [33, 36] [60] 0 1 (by decide))
  have Z6616 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [33, 46] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6640 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6648 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [36, 43] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [36, 51] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [46, 51] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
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
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 36, 46] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 46, 54] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 10, 54] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 54] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 10, 54] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [10, 12, 23] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 43] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [10, 12, 51] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [10, 12, 54] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [10, 20, 51] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 20, 54] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 23, 54] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [10, 33, 54] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 54] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 36, 43] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [10, 36, 51] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [10, 46, 54] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [12, 15, 54] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 20, 46] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [12, 20, 51] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 20, 54] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [12, 23, 34] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 23, 43] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 27, 33] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [12, 34, 43] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [12, 34, 54] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 43, 54] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [12, 51, 54] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 20, 34] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 36] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 36, 43] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 46, 54] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 27, 34] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [20, 27, 46] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [20, 27, 54] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [20, 34, 43] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [20, 34, 54] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [20, 36, 43] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [20, 43, 54] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [23, 33, 46] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [27, 36, 46] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 46, 54] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 36, 43] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [34, 36, 46] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [36, 43, 46] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [36, 43, 54] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [36, 51, 54] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [43, 46, 54] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  intro h28 h31 h38 h40 h52 h63 h64 h76 h80 h82 h84 h90 h93 h94 h99 h102 h104 h127
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u31 := posOk (f:=f) (i:=31) ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mpr h31)
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u40 := posOk (f:=f) (i:=40) ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mpr h40)
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := posOk (f:=f) (i:=82) ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mpr h82)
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
  have u18 := (R u82 Z864 82)
  have u26 := (R u90 Z1288 90)
  have u95 := (R u31 Z1553 31)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u122 := (R u126 (R u121 (R u90 Z2998 90) 121) 126)
  have u61 := (R u63 (R u62 (R u57 Z3125 57) 62) 63)
  have good : Claims4 f s35044 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3861,Z7812,(R u1 Z4 1)⟩,⟨Z940,(R Z5163 u84 84),Z940,Z940⟩,⟨(R u57 Z2089 57),(R (R Z5712 u38 38) u102 102),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨Z2837,Z6836,Z2837,Z2837⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),(R Z4389 u93 93),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨Z1187,Z5286,Z1187,Z1187⟩,⟨Z2269,Z5817,Z2269,Z2269⟩,⟨(R u63 (R u57 Z3031 57) 63),(R (R Z6999 u28 28) u52 52),(R u63 (R u57 Z3031 57) 63),(R u63 (R u57 Z3031 57) 63)⟩⟩,⟨⟨Z440,(R (R Z4907 u84 84) u93 93),Z440,Z440⟩,⟨(R u31 Z1459 31),(R (R (R Z5510 u38 38) u93 93) u102 102),(R u31 Z1459 31),(R u31 Z1459 31)⟩,⟨(R Z2448 u127 127),Z6192,(R Z2448 u127 127),(R Z2448 u127 127)⟩,⟨Z3376,(R (R Z7276 u52 52) u99 99),Z3376,Z3376⟩⟩,⟨⟨Z657,Z5018,Z657,Z657⟩,⟨Z1779,(R (R Z5599 u38 38) u102 102),Z1779,Z1779⟩,⟨(R Z2662 u99 99),(R Z6565 u28 28),(R Z2662 u99 99),(R Z2662 u99 99)⟩,⟨Z3647,(R (R Z7488 u52 52) u80 80),Z3647,Z3647⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),Z3883,(R Z7851 u52 52),(R u65 Z23 65)⟩,⟨Z1028,Z5217,Z1028,Z1028⟩,⟨Z2141,(R (R Z5730 u38 38) u102 102),Z2141,Z2141⟩,⟨Z2874,(R (R Z6867 u52 52) u99 99),Z2874,Z2874⟩⟩,⟨⟨(R u7 Z317 7),Z4442,(R u7 Z317 7),(R u7 Z317 7)⟩,⟨Z1224,(R Z5427 u93 93),Z1224,Z1224⟩,⟨(R u76 Z2288 76),Z5874,(R u76 Z2288 76),(R u76 Z2288 76)⟩,⟨Z3114,(R (R Z7072 u28 28) u80 80),Z3114,Z3114⟩⟩,⟨⟨(R u90 Z485 90),Z4932,(R u90 Z485 90),(R u90 Z485 90)⟩,⟨(R u63 (R u31 Z1566 31) 63),(R Z5528 u93 93),(R u63 (R u31 Z1566 31) 63),(R u63 (R u31 Z1566 31) 63)⟩,⟨(R (R Z2502 u80 80) u104 104),Z6280,(R (R Z2502 u80 80) u104 104),(R (R Z2502 u80 80) u104 104)⟩,⟨Z3427,(R Z7322 u28 28),Z3427,Z3427⟩⟩,⟨⟨(R u7 Z710 7),Z5045,(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1858,Z5622,Z1858,Z1858⟩,⟨(R Z2715 u84 84),Z6713,(R Z2715 u84 84),(R Z2715 u84 84)⟩,⟨Z3710,(R Z7621 u52 52),Z3710,Z3710⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4092,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1079,Z5237,Z1079,Z1079⟩,⟨Z2194,Z5754,Z2194,Z2194⟩,⟨(R Z2925 u104 104),(R Z6891 u28 28),(R Z2925 u104 104),(R Z2925 u104 104)⟩⟩,⟨⟨Z334,(R (R Z4535 u38 38) u102 102),Z334,Z334⟩,⟨(R u90 (R u82 Z1328 82) 90),Z5449,(R u90 (R u82 Z1328 82) 90),(R u90 (R u82 Z1328 82) 90)⟩,⟨Z2339,(R Z6004 u99 99),Z2339,Z2339⟩,⟨(R u126 Z3201 126),(R Z7168 u52 52),(R u126 Z3201 126),(R u126 Z3201 126)⟩⟩,⟨⟨(R u76 Z576 76),(R Z4971 u93 93),(R u76 Z576 76),(R u76 Z576 76)⟩,⟨(R u1 Z1663 1),(R Z5548 u93 93),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u121 Z2544 121),Z6408,(R u121 Z2544 121),(R u121 Z2544 121)⟩,⟨Z3503,(R Z7382 u99 99),Z3503,Z3503⟩⟩,⟨⟨(R Z779 u12 12),(R (R Z5103 u84 84) u93 93),(R Z779 u12 12),(R Z779 u12 12)⟩,⟨Z1914,(R (R Z5655 u38 38) u102 102),Z1914,Z1914⟩,⟨Z2758,(R Z6754 u28 28),Z2758,Z2758⟩,⟨Z3760,(R Z7696 u28 28),Z3760,Z3760⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4231,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R u31 (R u7 Z1137 7) 31),(R (R Z5260 u38 38) u102 102),(R u31 (R u7 Z1137 7) 31),(R u31 (R u7 Z1137 7) 31)⟩,⟨(R Z2239 u99 99),Z5776,(R Z2239 u99 99),(R Z2239 u99 99)⟩,⟨(R u121 Z2959 121),Z6928,(R u121 Z2959 121),(R u121 Z2959 121)⟩⟩,⟨⟨(R u1 Z389 1),Z4595,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1391,Z5471,Z1391,Z1391⟩,⟨(R u126 Z2386 126),Z6100,(R u126 Z2386 126),(R u126 Z2386 126)⟩,⟨Z3319,Z7237,Z3319,Z3319⟩⟩,⟨⟨Z615,Z4989,Z615,Z615⟩,⟨Z1741,(R Z5574 u93 93),Z1741,Z1741⟩,⟨(R u82 Z2605 82),Z6484,(R u82 Z2605 82),(R u82 Z2605 82)⟩,⟨Z3606,(R (R (R Z7446 u28 28) u80 80) u99 99),Z3606,Z3606⟩⟩,⟨⟨(R u65 Z851 65),(R Z5129 u84 84),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u7 Z1997 7),Z5678,(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u126 Z2800 126),(R Z6790 u80 80),(R u126 Z2800 126),(R u126 Z2800 126)⟩,⟨Z3820,(R (R Z7750 u28 28) u99 99),Z3820,Z3820⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3866,(R (R Z7821 u52 52) u99 99),(R u1 Z11 1)⟩,⟨Z954,(R Z5172 u84 84),Z954,Z954⟩,⟨(R u57 Z2099 57),(R (R Z5717 u38 38) u102 102),(R u57 Z2099 57),(R u57 Z2099 57)⟩,⟨(R u63 Z2842 63),(R Z6844 u28 28),(R u63 Z2842 63),(R u63 Z2842 63)⟩⟩,⟨⟨Z247,(R Z4402 u93 93),Z247,Z247⟩,⟨Z1195,Z5300,Z1195,Z1195⟩,⟨(R u76 Z2275 76),Z5829,(R u76 Z2275 76),(R u76 Z2275 76)⟩,⟨(R u121 Z3046 121),(R Z7019 u99 99),(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨(R u76 Z470 76),(R Z4914 u84 84),(R u76 Z470 76),(R u76 Z470 76)⟩,⟨(R u62 Z1509 62),(R Z5514 u93 93),(R u62 Z1509 62),(R u62 Z1509 62)⟩,⟨(R Z2452 u127 127),Z6220,(R Z2452 u127 127),(R Z2452 u127 127)⟩,⟨Z3384,Z7287,Z3384,Z3384⟩⟩,⟨⟨Z667,Z5025,Z667,Z667⟩,⟨Z1791,(R (R Z5603 u38 38) u102 102),Z1791,Z1791⟩,⟨Z2693,Z6620,Z2693,Z2693⟩,⟨Z3663,(R Z7589 u28 28),Z3663,Z3663⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),(R Z3918 u93 93),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1047,(R Z5223 u93 93),Z1047,Z1047⟩,⟨Z2162,(R (R Z5735 u38 38) u102 102),Z2162,Z2162⟩,⟨Z2878,(R Z6872 u52 52),Z2878,Z2878⟩⟩,⟨⟨(R u71 Z321 71),Z4474,(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R Z1231 u84 84),(R (R Z5432 u38 38) u102 102),(R Z1231 u84 84),(R Z1231 u84 84)⟩,⟨Z2304,Z5930,Z2304,Z2304⟩,⟨(R Z3120 u122 122),(R Z7097 u28 28),(R Z3120 u122 122),(R Z3120 u122 122)⟩⟩,⟨⟨(R Z515 u12 12),(R Z4952 u93 93),(R Z515 u12 12),(R Z515 u12 12)⟩,⟨(R u63 (R u31 Z1572 31) 63),(R (R (R Z5533 u38 38) u93 93) u102 102),(R u63 (R u31 Z1572 31) 63),(R u63 (R u31 Z1572 31) 63)⟩,⟨(R (R Z2506 u80 80) u104 104),(R Z6300 u80 80),(R (R Z2506 u80 80) u104 104),(R (R Z2506 u80 80) u104 104)⟩,⟨Z3443,(R Z7341 u52 52),Z3443,Z3443⟩⟩,⟨⟨(R u31 (R u7 Z719 7) 31),(R (R (R Z5062 u38 38) u84 84) u102 102),(R u31 (R u7 Z719 7) 31),(R u31 (R u7 Z719 7) 31)⟩,⟨(R (R Z1865 u99 99) u104 104),Z5627,(R (R Z1865 u99 99) u104 104),(R (R Z1865 u99 99) u104 104)⟩,⟨Z2719,(R Z6724 u99 99),Z2719,Z2719⟩,⟨Z3722,(R (R Z7650 u28 28) u52 52),Z3722,Z3722⟩⟩⟩,⟨⟨⟨(R u82 (R u65 Z64 65) 82),(R (R Z4135 u84 84) u93 93),(R u82 (R u65 Z64 65) 82),(R u82 (R u65 Z64 65) 82)⟩,⟨(R Z1099 u18 18),Z5241,(R Z1099 u18 18),(R Z1099 u18 18)⟩,⟨Z2207,Z5759,Z2207,Z2207⟩,⟨(R Z2929 u104 104),Z6897,(R Z2929 u104 104),(R Z2929 u104 104)⟩⟩,⟨⟨(R u40 (R u7 Z338 7) 40),(R (R Z4543 u38 38) u102 102),(R u40 (R u7 Z338 7) 40),(R u40 (R u7 Z338 7) 40)⟩,⟨(R u31 Z1358 31),(R (R Z5455 u38 38) u102 102),(R u31 Z1358 31),(R u31 Z1358 31)⟩,⟨Z2346,(R Z6024 u52 52),Z2346,Z2346⟩,⟨(R u63 (R u31 Z3229 31) 63),Z7184,(R u63 (R u31 Z3229 31) 63),(R u63 (R u31 Z3229 31) 63)⟩⟩,⟨⟨(R u76 Z586 76),(R Z4976 u93 93),(R u76 Z586 76),(R u76 Z586 76)⟩,⟨(R u65 Z1692 65),(R Z5553 u93 93),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u121 Z2551 121),(R Z6424 u99 99),(R u121 Z2551 121),(R u121 Z2551 121)⟩,⟨Z3512,(R Z7397 u52 52),Z3512,Z3512⟩⟩,⟨⟨(R Z783 u12 12),(R (R Z5111 u84 84) u93 93),(R Z783 u12 12),(R Z783 u12 12)⟩,⟨(R Z1922 u102 102),(R (R Z5661 u38 38) u102 102),(R Z1922 u102 102),(R Z1922 u102 102)⟩,⟨Z2767,Z6761,Z2767,Z2767⟩,⟨Z3776,(R Z7715 u99 99),Z3776,Z3776⟩⟩⟩,⟨⟨⟨Z141,Z4322,Z141,Z141⟩,⟨(R u7 Z1145 7),(R (R Z5264 u38 38) u102 102),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨Z2243,Z5786,Z2243,Z2243⟩,⟨(R u121 Z2963 121),(R Z6942 u80 80),(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R u1 Z404 1),Z4603,(R u1 Z404 1),(R u1 Z404 1)⟩,⟨(R u90 (R u76 Z1423 76) 90),Z5482,(R u90 (R u76 Z1423 76) 90),(R u90 (R u76 Z1423 76) 90)⟩,⟨Z2401,Z6120,Z2401,Z2401⟩,⟨Z3328,Z7245,Z3328,Z3328⟩⟩,⟨⟨Z623,(R (R Z5003 u38 38) u102 102),Z623,Z623⟩,⟨Z1754,(R Z5581 u93 93),Z1754,Z1754⟩,⟨Z2633,(R Z6496 u28 28),Z2633,Z2633⟩,⟨Z3611,(R (R Z7452 u28 28) u80 80),Z3611,Z3611⟩⟩,⟨⟨(R u90 (R u82 Z895 82) 90),(R (R (R Z5142 u38 38) u84 84) u102 102),(R u90 (R u82 Z895 82) 90),(R u90 (R u82 Z895 82) 90)⟩,⟨(R (R Z2024 u99 99) u104 104),Z5691,(R (R Z2024 u99 99) u104 104),(R (R Z2024 u99 99) u104 104)⟩,⟨(R u126 Z2813 126),Z6810,(R u126 Z2813 126),(R u126 Z2813 126)⟩,⟨Z3825,(R (R Z7757 u28 28) u52 52),Z3825,Z3825⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3875,(R Z7829 u99 99),(R u1 Z15 1)⟩,⟨(R Z967 u84 84),(R Z5181 u84 84),(R Z967 u84 84),(R Z967 u84 84)⟩,⟨(R u121 Z2119 121),(R (R Z5721 u38 38) u102 102),(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨Z2854,Z6857,Z2854,Z2854⟩⟩,⟨⟨Z290,Z4421,Z290,Z290⟩,⟨Z1203,(R Z5419 u93 93),Z1203,Z1203⟩,⟨Z2279,Z5841,Z2279,Z2279⟩,⟨(R u121 Z3059 121),(R Z7036 u52 52),(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨(R u76 Z477 76),Z4924,(R u76 Z477 76),(R u76 Z477 76)⟩,⟨(R u62 Z1520 62),(R Z5518 u93 93),(R u62 Z1520 62),(R u62 Z1520 62)⟩,⟨(R u40 Z2459 40),(R Z6236 u80 80),(R u40 Z2459 40),(R u40 Z2459 40)⟩,⟨Z3390,(R Z7292 u52 52),Z3390,Z3390⟩⟩,⟨⟨Z696,Z5032,Z696,Z696⟩,⟨Z1822,Z5608,Z1822,Z1822⟩,⟨Z2698,(R (R Z6648 u52 52) u99 99),Z2698,Z2698⟩,⟨Z3689,(R Z7594 u28 28),Z3689,Z3689⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3947,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1062,(R Z5228 u93 93),Z1062,Z1062⟩,⟨Z2177,(R (R Z5740 u38 38) u102 102),Z2177,Z2177⟩,⟨(R (R Z2900 u52 52) u64 64),(R Z6881 u52 52),(R (R Z2900 u52 52) u64 64),(R (R Z2900 u52 52) u64 64)⟩⟩,⟨⟨(R u71 Z326 71),Z4506,(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R u57 Z1250 57),Z5436,(R u57 Z1250 57),(R u57 Z1250 57)⟩,⟨(R Z2316 u61 61),Z5964,(R Z2316 u61 61),(R Z2316 u61 61)⟩,⟨(R u126 (R u121 Z3156 121) 126),(R Z7129 u28 28),(R u126 (R u121 Z3156 121) 126),(R u126 (R u121 Z3156 121) 126)⟩⟩,⟨⟨(R u76 Z523 76),Z4956,(R u76 Z523 76),(R u76 Z523 76)⟩,⟨(R (R Z1632 u28 28) u64 64),(R (R (R Z5537 u38 38) u93 93) u102 102),(R (R Z1632 u28 28) u64 64),(R (R Z1632 u28 28) u64 64)⟩,⟨(R u57 Z2516 57),(R Z6320 u80 80),(R u57 Z2516 57),(R u57 Z2516 57)⟩,⟨Z3469,(R Z7354 u28 28),Z3469,Z3469⟩⟩,⟨⟨(R u31 (R u7 Z725 7) 31),(R Z5071 u84 84),(R u31 (R u7 Z725 7) 31),(R u31 (R u7 Z725 7) 31)⟩,⟨(R (R Z1869 u99 99) u104 104),Z5633,(R (R Z1869 u99 99) u104 104),(R (R Z1869 u99 99) u104 104)⟩,⟨Z2731,Z6735,Z2731,Z2731⟩,⟨Z3733,(R Z7672 u99 99),Z3733,Z3733⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z4162 u84 84),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1105,Z5245,Z1105,Z1105⟩,⟨Z2213,Z5764,Z2213,Z2213⟩,⟨(R u57 Z2945 57),Z6906,(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨(R u7 Z342 7),Z4554,(R u7 Z342 7),(R u7 Z342 7)⟩,⟨Z1375,(R (R Z5459 u38 38) u102 102),Z1375,Z1375⟩,⟨(R u62 Z2354 62),Z6040,(R u62 Z2354 62),(R u62 Z2354 62)⟩,⟨(R u126 Z3301 126),(R (R Z7195 u80 80) u99 99),(R u126 Z3301 126),(R u126 Z3301 126)⟩⟩,⟨⟨(R (R u76 Z593 76) u80 80),Z4981,(R (R u76 Z593 76) u80 80),(R (R u76 Z593 76) u80 80)⟩,⟨(R u65 Z1704 65),(R Z5560 u93 93),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R (R Z2583 u18 18) u52 52),(R Z6444 u52 52),(R (R Z2583 u18 18) u52 52),(R (R Z2583 u18 18) u52 52)⟩,⟨Z3522,(R (R Z7427 u80 80) u99 99),Z3522,Z3522⟩⟩,⟨⟨(R u1 Z825 1),(R Z5119 u84 84),(R u1 Z825 1),(R u1 Z825 1)⟩,⟨(R u40 (R u7 Z1984 7) 40),Z5668,(R u40 (R u7 Z1984 7) 40),(R u40 (R u7 Z1984 7) 40)⟩,⟨Z2772,Z6771,Z2772,Z2772⟩,⟨Z3786,(R Z7728 u52 52),Z3786,Z3786⟩⟩⟩,⟨⟨⟨(R Z166 u12 12),Z4347,(R Z166 u12 12),(R Z166 u12 12)⟩,⟨(R u71 Z1158 71),Z5270,(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨Z2248,Z5794,Z2248,Z2248⟩,⟨(R u62 (R u57 Z2971 57) 62),(R Z6972 u28 28),(R u62 (R u57 Z2971 57) 62),(R u62 (R u57 Z2971 57) 62)⟩⟩,⟨⟨(R u65 Z421 65),Z4649,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R u76 Z1430 76),Z5486,(R u76 Z1430 76),(R u76 Z1430 76)⟩,⟨Z2408,Z6148,Z2408,Z2408⟩,⟨Z3352,(R Z7254 u28 28),Z3352,Z3352⟩⟩,⟨⟨(R Z646 u93 93),(R (R Z5007 u38 38) u102 102),(R Z646 u93 93),(R Z646 u93 93)⟩,⟨(R Z1761 u102 102),Z5590,(R Z1761 u102 102),(R Z1761 u102 102)⟩,⟨Z2640,Z6524,Z2640,Z2640⟩,⟨Z3619,(R (R Z7471 u80 80) u99 99),Z3619,Z3619⟩⟩,⟨⟨(R u90 (R u82 Z908 82) 90),(R Z5148 u84 84),(R u90 (R u82 Z908 82) 90),(R u90 (R u82 Z908 82) 90)⟩,⟨(R u40 Z2048 40),Z5699,(R u40 Z2048 40),(R u40 Z2048 40)⟩,⟨(R u63 Z2827 63),Z6815,(R u63 Z2827 63),(R u63 Z2827 63)⟩,⟨Z3830,(R (R Z7766 u28 28) u52 52),Z3830,Z3830⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3879,Z7837,(R u65 Z19 65)⟩,⟨(R (R (R Z992 u18 18) u28 28) u52 52),Z5210,(R (R (R Z992 u18 18) u28 28) u52 52),(R (R (R Z992 u18 18) u28 28) u52 52)⟩,⟨(R u121 Z2126 121),(R (R Z5726 u38 38) u102 102),(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨Z2863,Z6862,Z2863,Z2863⟩⟩,⟨⟨(R Z298 u102 102),(R (R Z4425 u38 38) u102 102),(R Z298 u102 102),(R Z298 u102 102)⟩,⟨Z1210,(R Z5423 u93 93),Z1210,Z1210⟩,⟨(R u76 Z2284 76),Z5860,(R u76 Z2284 76),(R u76 Z2284 76)⟩,⟨(R (R Z3092 u52 52) u64 64),(R Z7058 u28 28),(R (R Z3092 u52 52) u64 64),(R (R Z3092 u52 52) u64 64)⟩⟩,⟨⟨(R u76 Z481 76),Z4928,(R u76 Z481 76),(R u76 Z481 76)⟩,⟨(R u31 Z1558 31),(R Z5523 u93 93),(R u31 Z1558 31),(R u31 Z1558 31)⟩,⟨(R Z2477 u64 64),(R Z6256 u28 28),(R Z2477 u64 64),(R Z2477 u64 64)⟩,⟨Z3417,(R (R Z7300 u80 80) u99 99),Z3417,Z3417⟩⟩,⟨⟨(R Z703 u94 94),Z5039,(R Z703 u94 94),(R Z703 u94 94)⟩,⟨(R u40 Z1829 40),Z5615,(R u40 Z1829 40),(R u40 Z1829 40)⟩,⟨Z2706,(R Z6668 u52 52),Z2706,Z2706⟩,⟨Z3694,(R Z7612 u99 99),Z3694,Z3694⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4074,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R Z1074 u93 93),(R Z5232 u93 93),(R Z1074 u93 93),(R Z1074 u93 93)⟩,⟨(R Z2186 u122 122),(R (R Z5745 u38 38) u102 102),(R Z2186 u122 122),(R Z2186 u122 122)⟩,⟨Z2911,(R Z6886 u80 80),Z2911,Z2911⟩⟩,⟨⟨(R u71 Z330 71),(R (R Z4526 u38 38) u102 102),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R u121 Z1276 121),Z5441,(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2326,Z5984,Z2326,Z2326⟩,⟨(R (R u62 (R Z3194 u61 61) 62) u64 64),(R Z7145 u99 99),(R (R u62 (R Z3194 u61 61) 62) u64 64),(R (R u62 (R Z3194 u61 61) 62) u64 64)⟩⟩,⟨⟨Z535,(R Z4966 u93 93),Z535,Z535⟩,⟨(R (R (R Z1655 u80 80) u94 94) u95 95),(R Z5542 u93 93),(R (R (R Z1655 u80 80) u94 94) u95 95),(R (R (R Z1655 u80 80) u94 94) u95 95)⟩,⟨(R u121 Z2535 121),(R Z6340 u80 80),(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3475,(R (R Z7360 u28 28) u52 52),Z3475,Z3475⟩⟩,⟨⟨(R (R Z754 u80 80) u95 95),(R Z5093 u84 84),(R (R Z754 u80 80) u95 95),(R (R Z754 u80 80) u95 95)⟩,⟨(R Z1893 u38 38),Z5643,(R Z1893 u38 38),(R Z1893 u38 38)⟩,⟨(R Z2741 u61 61),Z6744,(R Z2741 u61 61),(R Z2741 u61 61)⟩,⟨Z3739,(R (R Z7690 u28 28) u99 99),Z3739,Z3739⟩⟩⟩,⟨⟨⟨Z88,Z4195,Z88,Z88⟩,⟨(R Z1126 u94 94),Z5250,(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨Z2234,Z5770,Z2234,Z2234⟩,⟨(R u121 Z2955 121),(R Z6922 u28 28),(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R u71 Z363 71),Z4567,(R u71 Z363 71),(R u71 Z363 71)⟩,⟨Z1387,Z5465,Z1387,Z1387⟩,⟨(R u62 Z2367 62),Z6060,(R u62 Z2367 62),(R u62 Z2367 62)⟩,⟨(R u126 Z3305 126),(R Z7217 u28 28),(R u126 Z3305 126),(R u126 Z3305 126)⟩⟩,⟨⟨(R (R u76 Z597 76) u80 80),Z4985,(R (R u76 Z597 76) u80 80),(R (R u76 Z597 76) u80 80)⟩,⟨(R Z1734 u38 38),(R Z5564 u93 93),(R Z1734 u38 38),(R Z1734 u38 38)⟩,⟨(R u82 Z2596 82),Z6464,(R u82 Z2596 82),(R u82 Z2596 82)⟩,⟨Z3550,(R Z7440 u80 80),Z3550,Z3550⟩⟩,⟨⟨(R u82 (R u65 Z843 65) 82),(R Z5123 u84 84),(R u82 (R u65 Z843 65) 82),(R u82 (R u65 Z843 65) 82)⟩,⟨(R u7 Z1992 7),Z5673,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u62 Z2783 62),(R Z6780 u80 80),(R u62 Z2783 62),(R u62 Z2783 62)⟩,⟨Z3805,(R Z7742 u28 28),Z3805,Z3805⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R Z4376 u93 93),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u71 Z1171 71),Z5277,(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨Z2256,Z5800,Z2256,Z2256⟩,⟨(R u57 Z3021 57),(R (R Z6994 u28 28) u99 99),(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨(R u65 Z428 65),Z4666,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u76 Z1439 76),Z5497,(R u76 Z1439 76),(R u76 Z1439 76)⟩,⟨Z2423,Z6172,Z2423,Z2423⟩,⟨Z3359,(R Z7270 u52 52),Z3359,Z3359⟩⟩,⟨⟨(R Z651 u93 93),Z5012,(R Z651 u93 93),(R Z651 u93 93)⟩,⟨Z1767,Z5594,Z1767,Z1767⟩,⟨Z2648,(R Z6556 u28 28),Z2648,Z2648⟩,⟨Z3641,(R Z7483 u80 80),Z3641,Z3641⟩⟩,⟨⟨Z922,(R Z5154 u84 84),Z922,Z922⟩,⟨(R u40 (R Z2054 u38 38) 40),(R (R Z5708 u38 38) u102 102),(R u40 (R Z2054 u38 38) 40),(R u40 (R Z2054 u38 38) 40)⟩,⟨Z2832,(R Z6822 u99 99),Z2832,Z2832⟩,⟨Z3854,(R Z7799 u99 99),Z3854,Z3854⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3862,(R Z7813 u52 52),(R u1 Z5 1)⟩,⟨Z941,(R Z5165 u84 84),Z941,Z941⟩,⟨(R u57 Z2091 57),(R (R Z5713 u38 38) u102 102),(R u57 Z2091 57),(R u57 Z2091 57)⟩,⟨Z2838,(R Z6840 u28 28),Z2838,Z2838⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),(R Z4392 u93 93),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨Z1189,Z5287,Z1189,Z1189⟩,⟨(R u76 Z2272 76),Z5818,(R u76 Z2272 76),(R u76 Z2272 76)⟩,⟨(R u57 Z3032 57),(R Z7000 u28 28),(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨(R (R Z461 u12 12) u26 26),(R Z4908 u84 84),(R (R Z461 u12 12) u26 26),(R (R Z461 u12 12) u26 26)⟩,⟨(R u31 Z1461 31),(R Z5511 u93 93),(R u31 Z1461 31),(R u31 Z1461 31)⟩,⟨Z2449,(R Z6196 u28 28),Z2449,Z2449⟩,⟨Z3378,(R Z7277 u99 99),Z3378,Z3378⟩⟩,⟨⟨Z658,Z5021,Z658,Z658⟩,⟨Z1787,(R (R Z5600 u38 38) u102 102),Z1787,Z1787⟩,⟨(R Z2663 u99 99),(R Z6568 u28 28),(R Z2663 u99 99),(R Z2663 u99 99)⟩,⟨Z3649,(R Z7568 u28 28),Z3649,Z3649⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3885,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1032,Z5218,Z1032,Z1032⟩,⟨Z2151,(R (R Z5732 u38 38) u102 102),Z2151,Z2151⟩,⟨(R Z2875 u127 127),(R Z6868 u99 99),(R Z2875 u127 127),(R Z2875 u127 127)⟩⟩,⟨⟨(R u71 Z318 71),Z4445,(R u71 Z318 71),(R u71 Z318 71)⟩,⟨Z1228,(R Z5428 u93 93),Z1228,Z1228⟩,⟨Z2289,Z5890,Z2289,Z2289⟩,⟨Z3117,(R Z7074 u80 80),Z3117,Z3117⟩⟩,⟨⟨(R u90 Z486 90),Z4933,(R u90 Z486 90),(R u90 Z486 90)⟩,⟨(R u63 (R u31 Z1568 31) 63),(R Z5529 u93 93),(R u63 (R u31 Z1568 31) 63),(R u63 (R u31 Z1568 31) 63)⟩,⟨(R Z2503 u80 80),Z6284,(R Z2503 u80 80),(R Z2503 u80 80)⟩,⟨Z3428,(R Z7333 u28 28),Z3428,Z3428⟩⟩,⟨⟨(R u31 (R u7 Z713 7) 31),(R Z5058 u84 84),(R u31 (R u7 Z713 7) 31),(R u31 (R u7 Z713 7) 31)⟩,⟨Z1859,Z5623,Z1859,Z1859⟩,⟨(R Z2716 u84 84),Z6715,(R Z2716 u84 84),(R Z2716 u84 84)⟩,⟨Z3713,(R Z7628 u52 52),Z3713,Z3713⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4094,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1080,Z5238,Z1080,Z1080⟩,⟨Z2196,Z5755,Z2196,Z2196⟩,⟨Z2926,Z6893,Z2926,Z2926⟩⟩,⟨⟨(R u7 Z335 7),(R (R Z4540 u38 38) u102 102),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R (R (R u90 Z1337 90) u94 94) u122 122),Z5450,(R (R (R u90 Z1337 90) u94 94) u122 122),(R (R (R u90 Z1337 90) u94 94) u122 122)⟩,⟨Z2342,Z6008,Z2342,Z2342⟩,⟨(R u126 Z3202 126),(R Z7172 u52 52),(R u126 Z3202 126),(R u126 Z3202 126)⟩⟩,⟨⟨(R u76 Z580 76),(R Z4973 u93 93),(R u76 Z580 76),(R u76 Z580 76)⟩,⟨(R u1 Z1666 1),(R Z5549 u93 93),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R u121 Z2547 121),(R Z6409 u28 28),(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3505,Z7392,Z3505,Z3505⟩⟩,⟨⟨(R Z780 u12 12),(R (R (R (R Z5104 u38 38) u84 84) u93 93) u102 102),(R Z780 u12 12),(R Z780 u12 12)⟩,⟨(R Z1919 u102 102),(R (R Z5656 u38 38) u102 102),(R Z1919 u102 102),(R Z1919 u102 102)⟩,⟨Z2761,Z6756,Z2761,Z2761⟩,⟨Z3762,(R Z7705 u99 99),Z3762,Z3762⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z4239,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R u7 Z1139 7),(R (R Z5261 u38 38) u102 102),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R Z2240 u99 99),Z5777,(R Z2240 u99 99),(R Z2240 u99 99)⟩,⟨(R u121 Z2960 121),(R (R Z6936 u28 28) u80 80),(R u121 Z2960 121),(R u121 Z2960 121)⟩⟩,⟨⟨(R u1 Z392 1),Z4596,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R Z1392 u95 95),Z5473,(R Z1392 u95 95),(R Z1392 u95 95)⟩,⟨(R u126 Z2390 126),Z6104,(R u126 Z2390 126),(R u126 Z2390 126)⟩,⟨Z3322,(R Z7238 u28 28),Z3322,Z3322⟩⟩,⟨⟨Z618,(R (R Z4991 u38 38) u102 102),Z618,Z618⟩,⟨Z1746,(R Z5575 u93 93),Z1746,Z1746⟩,⟨(R Z2607 u122 122),(R Z6488 u52 52),(R Z2607 u122 122),(R Z2607 u122 122)⟩,⟨Z3608,(R (R Z7449 u28 28) u80 80),Z3608,Z3608⟩⟩,⟨⟨(R u65 Z853 65),(R (R (R Z5138 u38 38) u84 84) u102 102),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R u71 Z2018 71),Z5680,(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R u126 Z2803 126),(R (R Z6791 u52 52) u80 80),(R u126 Z2803 126),(R u126 Z2803 126)⟩,⟨Z3821,(R (R (R Z7752 u28 28) u52 52) u99 99),Z3821,Z3821⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3868,(R Z7822 u99 99),(R u1 Z12 1)⟩,⟨Z958,(R Z5173 u84 84),Z958,Z958⟩,⟨(R u121 Z2112 121),(R (R Z5718 u38 38) u102 102),(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨(R u63 Z2843 63),(R Z6845 u28 28),(R u63 Z2843 63),(R u63 Z2843 63)⟩⟩,⟨⟨Z268,(R Z4404 u93 93),Z268,Z268⟩,⟨Z1197,Z5303,Z1197,Z1197⟩,⟨Z2276,Z5832,Z2276,Z2276⟩,⟨(R u121 Z3047 121),(R (R Z7020 u52 52) u99 99),(R u121 Z3047 121),(R u121 Z3047 121)⟩⟩,⟨⟨(R u90 Z472 90),(R Z4915 u84 84),(R u90 Z472 90),(R u90 Z472 90)⟩,⟨(R u62 Z1510 62),(R Z5515 u93 93),(R u62 Z1510 62),(R u62 Z1510 62)⟩,⟨(R Z2453 u127 127),Z6224,(R Z2453 u127 127),(R Z2453 u127 127)⟩,⟨Z3385,(R Z7288 u52 52),Z3385,Z3385⟩⟩,⟨⟨Z675,Z5029,Z675,Z675⟩,⟨Z1818,(R (R Z5604 u38 38) u102 102),Z1818,Z1818⟩,⟨Z2694,(R Z6632 u99 99),Z2694,Z2694⟩,⟨Z3665,(R (R Z7590 u28 28) u99 99),Z3665,Z3665⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3923,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1049,(R (R (R Z5224 u38 38) u93 93) u102 102),Z1049,Z1049⟩,⟨Z2164,(R (R Z5736 u38 38) u102 102),Z2164,Z2164⟩,⟨(R u40 Z2881 40),Z6878,(R u40 Z2881 40),(R u40 Z2881 40)⟩⟩,⟨⟨(R u71 Z322 71),Z4478,(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R Z1233 u84 84),Z5433,(R Z1233 u84 84),(R Z1233 u84 84)⟩,⟨Z2306,Z5942,Z2306,Z2306⟩,⟨(R Z3121 u122 122),(R Z7105 u52 52),(R Z3121 u122 122),(R Z3121 u122 122)⟩⟩,⟨⟨(R Z518 u12 12),Z4953,(R Z518 u12 12),(R Z518 u12 12)⟩,⟨(R u31 Z1574 31),(R (R (R Z5534 u38 38) u93 93) u102 102),(R u31 Z1574 31),(R u31 Z1574 31)⟩,⟨Z2507,(R Z6304 u80 80),Z2507,Z2507⟩,⟨Z3445,Z7342,Z3445,Z3445⟩⟩,⟨⟨(R u7 Z720 7),(R Z5065 u84 84),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R (R Z1866 u99 99) u104 104),Z5628,(R (R Z1866 u99 99) u104 104),(R (R Z1866 u99 99) u104 104)⟩,⟨Z2722,Z6731,Z2722,Z2722⟩,⟨Z3725,(R Z7651 u28 28),Z3725,Z3725⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z4137 u84 84),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R Z1101 u18 18),Z5242,(R Z1101 u18 18),(R Z1101 u18 18)⟩,⟨Z2209,Z5761,Z2209,Z2209⟩,⟨(R Z2930 u104 104),Z6898,(R Z2930 u104 104),(R Z2930 u104 104)⟩⟩,⟨⟨(R u7 Z339 7),(R (R Z4546 u38 38) u102 102),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R u31 Z1359 31),(R (R Z5456 u38 38) u102 102),(R u31 Z1359 31),(R u31 Z1359 31)⟩,⟨Z2347,Z6028,Z2347,Z2347⟩,⟨(R u63 (R u31 Z3230 31) 63),(R Z7186 u52 52),(R u63 (R u31 Z3230 31) 63),(R u63 (R u31 Z3230 31) 63)⟩⟩,⟨⟨(R u76 Z587 76),(R Z4977 u93 93),(R u76 Z587 76),(R u76 Z587 76)⟩,⟨(R u65 Z1694 65),(R Z5556 u93 93),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2560,Z6428,Z2560,Z2560⟩,⟨Z3517,(R (R Z7413 u28 28) u80 80),Z3517,Z3517⟩⟩,⟨⟨(R Z784 u12 12),(R Z5115 u84 84),(R Z784 u12 12),(R Z784 u12 12)⟩,⟨Z1923,Z5663,Z1923,Z1923⟩,⟨Z2769,(R Z6762 u52 52),Z2769,Z2769⟩,⟨Z3778,(R (R Z7716 u52 52) u99 99),Z3778,Z3778⟩⟩⟩,⟨⟨⟨(R Z162 u12 12),(R (R Z4327 u38 38) u102 102),(R Z162 u12 12),(R Z162 u12 12)⟩,⟨(R u31 (R u7 Z1146 7) 31),(R (R Z5265 u38 38) u102 102),(R u31 (R u7 Z1146 7) 31),(R u31 (R u7 Z1146 7) 31)⟩,⟨Z2244,Z5789,Z2244,Z2244⟩,⟨(R (R u121 Z2964 121) u122 122),(R Z6961 u28 28),(R (R u121 Z2964 121) u122 122),(R (R u121 Z2964 121) u122 122)⟩⟩,⟨⟨(R u1 Z405 1),Z4624,(R u1 Z405 1),(R u1 Z405 1)⟩,⟨(R u90 Z1424 90),Z5483,(R u90 Z1424 90),(R u90 Z1424 90)⟩,⟨Z2402,Z6124,Z2402,Z2402⟩,⟨Z3335,(R Z7246 u52 52),Z3335,Z3335⟩⟩,⟨⟨Z625,(R (R Z5004 u38 38) u102 102),Z625,Z625⟩,⟨Z1758,(R (R Z5587 u38 38) u102 102),Z1758,Z1758⟩,⟨(R Z2634 u52 52),(R Z6508 u99 99),(R Z2634 u52 52),(R Z2634 u52 52)⟩,⟨Z3613,(R (R Z7461 u80 80) u99 99),Z3613,Z3613⟩⟩,⟨⟨(R u82 Z897 82),(R (R (R Z5144 u38 38) u84 84) u102 102),(R u82 Z897 82),(R u82 Z897 82)⟩,⟨(R u40 Z2035 40),Z5693,(R u40 Z2035 40),(R u40 Z2035 40)⟩,⟨(R u126 Z2816 126),(R Z6811 u99 99),(R u126 Z2816 126),(R u126 Z2816 126)⟩,⟨Z3827,(R Z7763 u28 28),Z3827,Z3827⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3876,(R (R Z7830 u52 52) u99 99),(R u1 Z16 1)⟩,⟨(R Z968 u84 84),(R Z5190 u84 84),(R Z968 u84 84),(R Z968 u84 84)⟩,⟨(R u121 Z2121 121),(R (R Z5722 u38 38) u102 102),(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨Z2855,Z6859,Z2855,Z2855⟩⟩,⟨⟨Z294,Z4422,Z294,Z294⟩,⟨Z1205,(R (R (R Z5420 u38 38) u93 93) u102 102),Z1205,Z1205⟩,⟨(R u76 Z2281 76),Z5843,(R u76 Z2281 76),(R u76 Z2281 76)⟩,⟨(R u121 Z3060 121),Z7042,(R u121 Z3060 121),(R u121 Z3060 121)⟩⟩,⟨⟨(R u90 (R u76 Z478 76) 90),Z4925,(R u90 (R u76 Z478 76) 90),(R u90 (R u76 Z478 76) 90)⟩,⟨(R u31 Z1554 31),(R Z5519 u93 93),(R u31 Z1554 31),(R u31 Z1554 31)⟩,⟨Z2461,Z6244,Z2461,Z2461⟩,⟨Z3412,(R Z7296 u80 80),Z3412,Z3412⟩⟩,⟨⟨(R (R Z699 u80 80) u94 94),Z5033,(R (R Z699 u80 80) u94 94),(R (R Z699 u80 80) u94 94)⟩,⟨(R u40 Z1823 40),Z5609,(R u40 Z1823 40),(R u40 Z1823 40)⟩,⟨Z2700,(R Z6652 u99 99),Z2700,Z2700⟩,⟨Z3690,(R (R Z7595 u28 28) u52 52),Z3690,Z3690⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z4062,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R Z1070 u93 93),(R Z5229 u93 93),(R Z1070 u93 93),(R Z1070 u93 93)⟩,⟨Z2180,(R (R Z5741 u38 38) u102 102),Z2180,Z2180⟩,⟨Z2905,Z6882,Z2905,Z2905⟩⟩,⟨⟨(R u71 Z327 71),(R (R Z4516 u38 38) u102 102),(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R u121 (R u90 Z1265 90) 121),Z5437,(R u121 (R u90 Z1265 90) 121),(R u121 (R u90 Z1265 90) 121)⟩,⟨(R Z2318 u61 61),Z5968,(R Z2318 u61 61),(R Z2318 u61 61)⟩,⟨(R u62 Z3191 62),(R (R Z7130 u28 28) u99 99),(R u62 Z3191 62),(R u62 Z3191 62)⟩⟩,⟨⟨(R u76 Z525 76),Z4958,(R u76 Z525 76),(R u76 Z525 76)⟩,⟨Z1650,(R (R (R Z5538 u38 38) u93 93) u102 102),Z1650,Z1650⟩,⟨(R u57 Z2518 57),(R (R Z6324 u80 80) u99 99),(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3470,(R Z7356 u28 28),Z3470,Z3470⟩⟩,⟨⟨(R u71 Z742 71),(R (R Z5088 u84 84) u93 93),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1871,Z5636,Z1871,Z1871⟩,⟨Z2735,(R Z6738 u28 28),Z2735,Z2735⟩,⟨Z3735,Z7674,Z3735,Z3735⟩⟩⟩,⟨⟨⟨(R u82 (R u65 Z69 65) 82),(R Z4167 u84 84),(R u82 (R u65 Z69 65) 82),(R u82 (R u65 Z69 65) 82)⟩,⟨(R u82 Z1108 82),(R (R Z5247 u38 38) u102 102),(R u82 Z1108 82),(R u82 Z1108 82)⟩,⟨Z2216,Z5765,Z2216,Z2216⟩,⟨(R u57 Z2946 57),(R Z6910 u99 99),(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨(R u40 (R u7 Z343 7) 40),Z4556,(R u40 (R u7 Z343 7) 40),(R u40 (R u7 Z343 7) 40)⟩,⟨Z1376,(R (R Z5460 u38 38) u102 102),Z1376,Z1376⟩,⟨(R u62 Z2358 62),(R Z6044 u80 80),(R u62 Z2358 62),(R u62 Z2358 62)⟩,⟨(R u126 Z3302 126),(R Z7198 u80 80),(R u126 Z3302 126),(R u126 Z3302 126)⟩⟩,⟨⟨(R (R u76 Z594 76) u80 80),Z4982,(R (R u76 Z594 76) u80 80),(R (R u76 Z594 76) u80 80)⟩,⟨(R Z1706 u99 99),(R Z5561 u93 93),(R Z1706 u99 99),(R Z1706 u99 99)⟩,⟨(R (R Z2584 u18 18) u52 52),Z6448,(R (R Z2584 u18 18) u52 52),(R (R Z2584 u18 18) u52 52)⟩,⟨Z3524,(R (R Z7434 u28 28) u80 80),Z3524,Z3524⟩⟩,⟨⟨(R u1 Z827 1),(R Z5120 u84 84),(R u1 Z827 1),(R u1 Z827 1)⟩,⟨(R u40 (R u7 Z1986 7) 40),Z5669,(R u40 (R u7 Z1986 7) 40),(R u40 (R u7 Z1986 7) 40)⟩,⟨(R u62 Z2774 62),(R Z6772 u99 99),(R u62 Z2774 62),(R u62 Z2774 62)⟩,⟨Z3789,Z7729,Z3789,Z3789⟩⟩⟩,⟨⟨⟨(R u76 Z185 76),Z4350,(R u76 Z185 76),(R u76 Z185 76)⟩,⟨(R u71 Z1161 71),Z5271,(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨Z2250,Z5796,Z2250,Z2250⟩,⟨Z3018,(R Z6975 u99 99),Z3018,Z3018⟩⟩,⟨⟨(R u65 Z422 65),Z4651,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u90 (R u76 Z1432 76) 90),Z5488,(R u90 (R u76 Z1432 76) 90),(R u90 (R u76 Z1432 76) 90)⟩,⟨(R u63 Z2409 63),Z6156,(R u63 Z2409 63),(R u63 Z2409 63)⟩,⟨Z3353,(R (R Z7255 u28 28) u52 52),Z3353,Z3353⟩⟩,⟨⟨Z647,(R (R Z5008 u38 38) u102 102),Z647,Z647⟩,⟨Z1762,Z5591,Z1762,Z1762⟩,⟨Z2643,(R Z6528 u52 52),Z2643,Z2643⟩,⟨Z3620,(R (R (R Z7472 u52 52) u80 80) u99 99),Z3620,Z3620⟩⟩,⟨⟨(R u90 (R u82 Z910 82) 90),(R Z5149 u84 84),(R u90 (R u82 Z910 82) 90),(R u90 (R u82 Z910 82) 90)⟩,⟨(R u40 Z2049 40),Z5700,(R u40 Z2049 40),(R u40 Z2049 40)⟩,⟨Z2828,(R Z6816 u52 52),Z2828,Z2828⟩,⟨Z3833,(R Z7767 u28 28),Z3833,Z3833⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3880,Z7839,(R u65 Z20 65)⟩,⟨(R (R (R Z994 u18 18) u28 28) u52 52),(R (R Z5211 u38 38) u102 102),(R (R (R Z994 u18 18) u28 28) u52 52),(R (R (R Z994 u18 18) u28 28) u52 52)⟩,⟨(R u121 Z2128 121),(R (R Z5727 u38 38) u102 102),(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨Z2864,(R Z6863 u99 99),Z2864,Z2864⟩⟩,⟨⟨(R u7 Z304 7),(R (R Z4426 u38 38) u102 102),(R u7 Z304 7),(R u7 Z304 7)⟩,⟨Z1212,(R Z5424 u93 93),Z1212,Z1212⟩,⟨Z2285,Z5864,Z2285,Z2285⟩,⟨(R (R (R Z3093 u28 28) u52 52) u64 64),Z7060,(R (R (R Z3093 u28 28) u52 52) u64 64),(R (R (R Z3093 u28 28) u52 52) u64 64)⟩⟩,⟨⟨(R u90 (R u76 Z482 76) 90),Z4929,(R u90 (R u76 Z482 76) 90),(R u90 (R u76 Z482 76) 90)⟩,⟨(R u63 (R u31 Z1560 31) 63),(R Z5524 u93 93),(R u63 (R u31 Z1560 31) 63),(R u63 (R u31 Z1560 31) 63)⟩,⟨Z2481,Z6264,Z2481,Z2481⟩,⟨Z3422,(R Z7303 u80 80),Z3422,Z3422⟩⟩,⟨⟨(R (R Z704 u80 80) u94 94),Z5042,(R (R Z704 u80 80) u94 94),(R (R Z704 u80 80) u94 94)⟩,⟨(R u40 Z1831 40),Z5617,(R u40 Z1831 40),(R u40 Z1831 40)⟩,⟨Z2709,Z6672,Z2709,Z2709⟩,⟨Z3696,(R Z7614 u99 99),Z3696,Z3696⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R (R Z4080 u38 38) u102 102),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R Z1075 u93 93),(R Z5233 u93 93),(R Z1075 u93 93),(R Z1075 u93 93)⟩,⟨(R Z2187 u122 122),(R (R Z5747 u38 38) u102 102),(R Z2187 u122 122),(R Z2187 u122 122)⟩,⟨Z2913,Z6888,Z2913,Z2913⟩⟩,⟨⟨(R u71 Z331 71),(R (R Z4528 u38 38) u102 102),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R u121 Z1277 121),(R (R Z5443 u38 38) u102 102),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2330,Z5988,Z2330,Z2330⟩,⟨(R u126 Z3195 126),(R Z7154 u99 99),(R u126 Z3195 126),(R u126 Z3195 126)⟩⟩,⟨⟨Z545,(R (R (R Z4968 u38 38) u93 93) u102 102),Z545,Z545⟩,⟨(R (R (R Z1656 u80 80) u94 94) u95 95),(R Z5543 u93 93),(R (R (R Z1656 u80 80) u94 94) u95 95),(R (R (R Z1656 u80 80) u94 94) u95 95)⟩,⟨(R u121 Z2538 121),(R (R Z6344 u52 52) u80 80),(R u121 Z2538 121),(R u121 Z2538 121)⟩,⟨Z3498,(R Z7370 u99 99),Z3498,Z3498⟩⟩,⟨⟨Z762,(R Z5094 u84 84),Z762,Z762⟩,⟨(R Z1894 u38 38),Z5644,(R Z1894 u38 38),(R Z1894 u38 38)⟩,⟨(R Z2743 u61 61),Z6745,(R Z2743 u61 61),(R Z2743 u61 61)⟩,⟨Z3750,(R Z7693 u28 28),Z3750,Z3750⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R Z4200 u93 93),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z1129,Z5254,Z1129,Z1129⟩,⟨(R Z2236 u99 99),Z5771,(R Z2236 u99 99),(R Z2236 u99 99)⟩,⟨(R u121 Z2956 121),Z6924,(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R u71 Z366 71),Z4568,(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R Z1388 u95 95),Z5466,(R Z1388 u95 95),(R Z1388 u95 95)⟩,⟨(R u126 Z2377 126),(R Z6076 u99 99),(R u126 Z2377 126),(R u126 Z2377 126)⟩,⟨(R u126 Z3306 126),(R Z7220 u99 99),(R u126 Z3306 126),(R u126 Z3306 126)⟩⟩,⟨⟨(R (R u76 Z598 76) u80 80),Z4986,(R (R u76 Z598 76) u80 80),(R (R u76 Z598 76) u80 80)⟩,⟨(R Z1735 u38 38),(R Z5566 u93 93),(R Z1735 u38 38),(R Z1735 u38 38)⟩,⟨Z2598,(R Z6468 u99 99),Z2598,Z2598⟩,⟨Z3572,(R Z7441 u80 80),Z3572,Z3572⟩⟩,⟨⟨(R u82 (R u65 Z845 65) 82),(R Z5125 u84 84),(R u82 (R u65 Z845 65) 82),(R u82 (R u65 Z845 65) 82)⟩,⟨(R u7 Z1993 7),Z5674,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u62 Z2787 62),(R (R Z6783 u28 28) u80 80),(R u62 Z2787 62),(R u62 Z2787 62)⟩,⟨Z3806,(R Z7744 u28 28),Z3806,Z3806⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R (R (R Z4377 u38 38) u93 93) u102 102),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u71 Z1174 71),Z5278,(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨Z2259,Z5805,Z2259,Z2259⟩,⟨(R u57 Z3022 57),(R Z6995 u28 28),(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨(R u65 Z430 65),Z4679,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u31 Z1449 31),Z5499,(R u31 Z1449 31),(R u31 Z1449 31)⟩,⟨Z2428,(R Z6176 u80 80),Z2428,Z2428⟩,⟨Z3372,Z7271,Z3372,Z3372⟩⟩,⟨⟨Z652,Z5013,Z652,Z652⟩,⟨Z1770,Z5595,Z1770,Z1770⟩,⟨Z2657,(R Z6560 u28 28),Z2657,Z2657⟩,⟨Z3642,(R (R Z7484 u52 52) u80 80),Z3642,Z3642⟩⟩,⟨⟨Z924,(R Z5155 u84 84),Z924,Z924⟩,⟨(R u40 Z2055 40),(R (R Z5709 u38 38) u102 102),(R u40 Z2055 40),(R u40 Z2055 40)⟩,⟨(R u63 Z2833 63),(R Z6829 u28 28),(R u63 Z2833 63),(R u63 Z2833 63)⟩,⟨Z3858,(R Z7800 u99 99),Z3858,Z3858⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3863,(R Z7819 u99 99),(R u1 Z6 1)⟩,⟨Z942,(R Z5167 u84 84),Z942,Z942⟩,⟨(R u57 Z2093 57),(R (R Z5714 u38 38) u102 102),(R u57 Z2093 57),(R u57 Z2093 57)⟩,⟨(R u63 Z2839 63),(R (R Z6841 u28 28) u99 99),(R u63 Z2839 63),(R u63 Z2839 63)⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),(R Z4393 u93 93),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨Z1191,Z5288,Z1191,Z1191⟩,⟨Z2273,Z5820,Z2273,Z2273⟩,⟨(R u57 Z3033 57),(R Z7009 u99 99),(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨(R Z462 u12 12),(R (R (R Z4910 u38 38) u84 84) u102 102),(R Z462 u12 12),(R Z462 u12 12)⟩,⟨(R Z1472 u61 61),(R Z5512 u93 93),(R Z1472 u61 61),(R Z1472 u61 61)⟩,⟨(R Z2450 u127 127),(R Z6208 u99 99),(R Z2450 u127 127),(R Z2450 u127 127)⟩,⟨Z3380,Z7279,Z3380,Z3380⟩⟩,⟨⟨Z663,Z5022,Z663,Z663⟩,⟨Z1788,(R (R Z5601 u38 38) u102 102),Z1788,Z1788⟩,⟨(R Z2664 u99 99),Z6608,(R Z2664 u99 99),(R Z2664 u99 99)⟩,⟨Z3651,(R Z7576 u52 52),Z3651,Z3651⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3899,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1044,Z5219,Z1044,Z1044⟩,⟨Z2157,(R (R Z5733 u38 38) u102 102),Z2157,Z2157⟩,⟨(R Z2876 u127 127),Z6870,(R Z2876 u127 127),(R Z2876 u127 127)⟩⟩,⟨⟨(R u71 Z319 71),(R (R Z4469 u38 38) u102 102),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R Z1229 u84 84),(R Z5429 u93 93),(R Z1229 u84 84),(R Z1229 u84 84)⟩,⟨Z2295,Z5906,Z2295,Z2295⟩,⟨(R Z3118 u122 122),(R (R Z7075 u80 80) u99 99),(R Z3118 u122 122),(R Z3118 u122 122)⟩⟩,⟨⟨Z493,Z4934,Z493,Z493⟩,⟨(R u63 (R u31 Z1569 31) 63),(R Z5530 u93 93),(R u63 (R u31 Z1569 31) 63),(R u63 (R u31 Z1569 31) 63)⟩,⟨(R (R Z2504 u80 80) u104 104),(R Z6288 u52 52),(R (R Z2504 u80 80) u104 104),(R (R Z2504 u80 80) u104 104)⟩,⟨Z3430,(R Z7336 u99 99),Z3430,Z3430⟩⟩,⟨⟨(R u7 Z714 7),(R (R Z5059 u84 84) u93 93),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨Z1860,Z5625,Z1860,Z1860⟩,⟨(R Z2717 u84 84),(R Z6716 u80 80),(R Z2717 u84 84),(R Z2717 u84 84)⟩,⟨Z3716,(R (R Z7645 u28 28) u99 99),Z3716,Z3716⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4100,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1092,Z5239,Z1092,Z1092⟩,⟨Z2198,Z5757,Z2198,Z2198⟩,⟨(R Z2927 u104 104),(R Z6894 u99 99),(R Z2927 u104 104),(R Z2927 u104 104)⟩⟩,⟨⟨(R u7 Z336 7),(R (R Z4541 u38 38) u102 102),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨Z1341,Z5452,Z1341,Z1341⟩,⟨Z2344,Z6016,Z2344,Z2344⟩,⟨(R u126 Z3207 126),(R Z7173 u80 80),(R u126 Z3207 126),(R u126 Z3207 126)⟩⟩,⟨⟨(R u76 Z581 76),(R Z4974 u93 93),(R u76 Z581 76),(R u76 Z581 76)⟩,⟨(R u1 Z1672 1),(R Z5551 u93 93),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R u121 Z2548 121),(R Z6412 u28 28),(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3506,(R Z7393 u52 52),Z3506,Z3506⟩⟩,⟨⟨(R Z781 u12 12),(R (R Z5107 u84 84) u93 93),(R Z781 u12 12),(R Z781 u12 12)⟩,⟨(R Z1920 u102 102),(R (R Z5658 u38 38) u102 102),(R Z1920 u102 102),(R Z1920 u102 102)⟩,⟨Z2764,(R Z6757 u99 99),Z2764,Z2764⟩,⟨Z3763,Z7709,Z3763,Z3763⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R Z4314 u93 93),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R u7 Z1141 7),(R (R Z5262 u38 38) u102 102),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R Z2241 u99 99),Z5779,(R Z2241 u99 99),(R Z2241 u99 99)⟩,⟨(R u121 Z2961 121),(R Z6938 u80 80),(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R u1 Z398 1),Z4599,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R Z1393 u95 95),Z5479,(R Z1393 u95 95),(R Z1393 u95 95)⟩,⟨(R u126 Z2393 126),Z6108,(R u126 Z2393 126),(R u126 Z2393 126)⟩,⟨Z3324,(R Z7241 u99 99),Z3324,Z3324⟩⟩,⟨⟨Z620,Z4998,Z620,Z620⟩,⟨Z1752,(R Z5577 u93 93),Z1752,Z1752⟩,⟨Z2613,Z6492,Z2613,Z2613⟩,⟨Z3609,(R (R Z7450 u28 28) u80 80),Z3609,Z3609⟩⟩,⟨⟨(R u65 Z854 65),(R (R (R Z5140 u38 38) u84 84) u102 102),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R u71 Z2019 71),Z5683,(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u126 Z2807 126),Z6807,(R u126 Z2807 126),(R u126 Z2807 126)⟩,⟨Z3823,(R (R Z7753 u28 28) u99 99),Z3823,Z3823⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3873,(R Z7827 u99 99),(R u1 Z13 1)⟩,⟨(R Z964 u84 84),(R Z5176 u84 84),(R Z964 u84 84),(R Z964 u84 84)⟩,⟨(R u121 Z2115 121),(R (R Z5719 u38 38) u102 102),(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨Z2848,(R (R Z6846 u28 28) u52 52),Z2848,Z2848⟩⟩,⟨⟨(R Z269 u38 38),(R Z4405 u93 93),(R Z269 u38 38),(R Z269 u38 38)⟩,⟨Z1200,Z5310,Z1200,Z1200⟩,⟨(R u76 Z2277 76),Z5833,(R u76 Z2277 76),(R u76 Z2277 76)⟩,⟨(R u121 Z3048 121),Z7031,(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨Z473,Z4922,Z473,Z473⟩,⟨(R u62 Z1515 62),(R Z5516 u93 93),(R u62 Z1515 62),(R u62 Z1515 62)⟩,⟨Z2454,(R Z6228 u52 52),Z2454,Z2454⟩,⟨Z3386,Z7289,Z3386,Z3386⟩⟩,⟨⟨Z678,Z5030,Z678,Z678⟩,⟨(R u40 Z1819 40),(R (R Z5605 u38 38) u102 102),(R u40 Z1819 40),(R u40 Z1819 40)⟩,⟨Z2695,(R Z6640 u99 99),Z2695,Z2695⟩,⟨Z3668,(R Z7591 u28 28),Z3668,Z3668⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3927,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1053,(R Z5225 u93 93),Z1053,Z1053⟩,⟨Z2171,(R (R Z5738 u38 38) u102 102),Z2171,Z2171⟩,⟨Z2882,(R Z6879 u52 52),Z2882,Z2882⟩⟩,⟨⟨(R u71 Z324 71),Z4486,(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R Z1234 u84 84),Z5434,(R Z1234 u84 84),(R Z1234 u84 84)⟩,⟨Z2310,Z5956,Z2310,Z2310⟩,⟨(R Z3123 u122 122),(R Z7116 u52 52),(R Z3123 u122 122),(R Z3123 u122 122)⟩⟩,⟨⟨Z519,Z4954,Z519,Z519⟩,⟨Z1606,(R (R (R Z5535 u38 38) u93 93) u102 102),Z1606,Z1606⟩,⟨(R u57 Z2509 57),(R Z6308 u80 80),(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3446,(R Z7346 u99 99),Z3446,Z3446⟩⟩,⟨⟨(R u31 (R u7 Z722 7) 31),(R Z5066 u84 84),(R u31 (R u7 Z722 7) 31),(R u31 (R u7 Z722 7) 31)⟩,⟨(R (R Z1867 u99 99) u104 104),Z5629,(R (R Z1867 u99 99) u104 104),(R (R Z1867 u99 99) u104 104)⟩,⟨Z2723,Z6732,Z2723,Z2723⟩,⟨Z3727,(R Z7669 u99 99),Z3727,Z3727⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z4142 u84 84),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R Z1102 u18 18),Z5243,(R Z1102 u18 18),(R Z1102 u18 18)⟩,⟨Z2210,Z5762,Z2210,Z2210⟩,⟨(R u57 Z2939 57),(R Z6899 u52 52),(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨(R u7 Z340 7),(R (R Z4547 u38 38) u102 102),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R Z1365 u28 28),(R (R Z5457 u38 38) u102 102),(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨Z2348,Z6032,Z2348,Z2348⟩,⟨(R u63 (R u31 Z3231 31) 63),Z7187,(R u63 (R u31 Z3231 31) 63),(R u63 (R u31 Z3231 31) 63)⟩⟩,⟨⟨(R u76 Z588 76),Z4979,(R u76 Z588 76),(R u76 Z588 76)⟩,⟨(R u65 Z1695 65),(R Z5557 u93 93),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R Z2581 u52 52),Z6436,(R Z2581 u52 52),(R Z2581 u52 52)⟩,⟨Z3519,(R (R Z7416 u80 80) u99 99),Z3519,Z3519⟩⟩,⟨⟨Z811,(R (R (R Z5116 u38 38) u84 84) u102 102),Z811,Z811⟩,⟨Z1977,Z5665,Z1977,Z1977⟩,⟨Z2770,(R Z6764 u80 80),Z2770,Z2770⟩,⟨Z3780,(R Z7717 u99 99),Z3780,Z3780⟩⟩⟩,⟨⟨⟨(R Z163 u12 12),(R (R Z4328 u38 38) u102 102),(R Z163 u12 12),(R Z163 u12 12)⟩,⟨(R u7 Z1148 7),(R (R Z5266 u38 38) u102 102),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z2245,Z5790,Z2245,Z2245⟩,⟨(R u62 (R u57 Z2966 57) 62),Z6963,(R u62 (R u57 Z2966 57) 62),(R u62 (R u57 Z2966 57) 62)⟩⟩,⟨⟨(R u65 Z415 65),Z4627,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u76 Z1426 76),Z5484,(R u76 Z1426 76),(R u76 Z1426 76)⟩,⟨(R u63 Z2404 63),Z6128,(R u63 Z2404 63),(R u63 Z2404 63)⟩,⟨Z3337,Z7247,Z3337,Z3337⟩⟩,⟨⟨Z629,(R (R Z5005 u38 38) u102 102),Z629,Z629⟩,⟨(R Z1759 u102 102),Z5588,(R Z1759 u102 102),(R Z1759 u102 102)⟩,⟨(R Z2635 u52 52),Z6512,(R Z2635 u52 52),(R Z2635 u52 52)⟩,⟨Z3615,(R (R Z7468 u80 80) u99 99),Z3615,Z3615⟩⟩,⟨⟨(R u90 (R u82 Z899 82) 90),(R (R (R Z5145 u38 38) u84 84) u102 102),(R u90 (R u82 Z899 82) 90),(R u90 (R u82 Z899 82) 90)⟩,⟨(R u40 Z2038 40),Z5696,(R u40 Z2038 40),(R u40 Z2038 40)⟩,⟨Z2825,Z6812,Z2825,Z2825⟩,⟨Z3828,(R (R Z7764 u28 28) u52 52),Z3828,Z3828⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3877,(R Z7831 u99 99),(R u1 Z17 1)⟩,⟨Z969,(R Z5208 u93 93),Z969,Z969⟩,⟨(R u121 Z2123 121),(R (R Z5723 u38 38) u102 102),(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨Z2857,Z6860,Z2857,Z2857⟩⟩,⟨⟨(R Z295 u102 102),Z4423,(R Z295 u102 102),(R Z295 u102 102)⟩,⟨Z1206,(R Z5421 u93 93),Z1206,Z1206⟩,⟨Z2282,Z5847,Z2282,Z2282⟩,⟨(R Z3069 u127 127),Z7049,(R Z3069 u127 127),(R Z3069 u127 127)⟩⟩,⟨⟨(R u76 Z479 76),(R (R Z4926 u38 38) u102 102),(R u76 Z479 76),(R u76 Z479 76)⟩,⟨(R u31 Z1555 31),(R (R (R Z5521 u38 38) u93 93) u102 102),(R u31 Z1555 31),(R u31 Z1555 31)⟩,⟨(R u40 Z2463 40),Z6248,(R u40 Z2463 40),(R u40 Z2463 40)⟩,⟨Z3413,(R (R Z7297 u28 28) u80 80),Z3413,Z3413⟩⟩,⟨⟨(R (R Z701 u80 80) u94 94),Z5034,(R (R Z701 u80 80) u94 94),(R (R Z701 u80 80) u94 94)⟩,⟨(R u40 Z1825 40),Z5610,(R u40 Z1825 40),(R u40 Z1825 40)⟩,⟨Z2703,Z6660,Z2703,Z2703⟩,⟨Z3691,(R Z7596 u28 28),Z3691,Z3691⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z4066 u93 93),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1072,(R Z5230 u93 93),Z1072,Z1072⟩,⟨(R Z2183 u122 122),(R (R Z5743 u38 38) u102 102),(R Z2183 u122 122),(R Z2183 u122 122)⟩,⟨Z2908,Z6884,Z2908,Z2908⟩⟩,⟨⟨(R u71 Z328 71),(R (R Z4518 u38 38) u102 102),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R u121 (R u90 Z1270 90) 121),Z5438,(R u121 (R u90 Z1270 90) 121),(R u121 (R u90 Z1270 90) 121)⟩,⟨(R Z2321 u61 61),(R Z5972 u80 80),(R Z2321 u61 61),(R Z2321 u61 61)⟩,⟨(R u62 Z3192 62),(R Z7133 u28 28),(R u62 Z3192 62),(R u62 Z3192 62)⟩⟩,⟨⟨(R u76 Z526 76),Z4960,(R u76 Z526 76),(R u76 Z526 76)⟩,⟨(R (R (R Z1653 u80 80) u94 94) u95 95),(R (R (R Z5539 u38 38) u93 93) u102 102),(R (R (R Z1653 u80 80) u94 94) u95 95),(R (R (R Z1653 u80 80) u94 94) u95 95)⟩,⟨(R u57 Z2521 57),(R Z6328 u80 80),(R u57 Z2521 57),(R u57 Z2521 57)⟩,⟨Z3471,(R Z7358 u28 28),Z3471,Z3471⟩⟩,⟨⟨(R u71 Z746 71),(R Z5089 u84 84),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1885,Z5640,Z1885,Z1885⟩,⟨Z2738,Z6740,Z2738,Z2738⟩,⟨Z3737,(R Z7683 u52 52),Z3737,Z3737⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z4178 u84 84),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u82 Z1114 82),Z5248,(R u82 Z1114 82),(R u82 Z1114 82)⟩,⟨Z2221,Z5766,Z2221,Z2221⟩,⟨(R (R u57 Z2948 57) u61 61),Z6916,(R (R u57 Z2948 57) u61 61),(R (R u57 Z2948 57) u61 61)⟩⟩,⟨⟨(R u40 (R u7 Z344 7) 40),Z4562,(R u40 (R u7 Z344 7) 40),(R u40 (R u7 Z344 7) 40)⟩,⟨Z1377,(R (R Z5461 u38 38) u102 102),Z1377,Z1377⟩,⟨(R u62 Z2360 62),Z6052,(R u62 Z2360 62),(R u62 Z2360 62)⟩,⟨(R u126 Z3303 126),(R Z7199 u80 80),(R u126 Z3303 126),(R u126 Z3303 126)⟩⟩,⟨⟨(R (R u76 Z595 76) u80 80),Z4983,(R (R u76 Z595 76) u80 80),(R (R u76 Z595 76) u80 80)⟩,⟨Z1712,(R Z5562 u93 93),Z1712,Z1712⟩,⟨(R (R Z2586 u18 18) u52 52),Z6452,(R (R Z2586 u18 18) u52 52),(R (R Z2586 u18 18) u52 52)⟩,⟨Z3528,(R Z7436 u80 80),Z3528,Z3528⟩⟩,⟨⟨(R u1 Z828 1),(R Z5121 u84 84),(R u1 Z828 1),(R u1 Z828 1)⟩,⟨(R u40 (R u7 Z1987 7) 40),Z5670,(R u40 (R u7 Z1987 7) 40),(R u40 (R u7 Z1987 7) 40)⟩,⟨(R u62 Z2777 62),Z6775,(R u62 Z2777 62),(R u62 Z2777 62)⟩,⟨Z3801,(R Z7732 u52 52),Z3801,Z3801⟩⟩⟩,⟨⟨⟨(R Z190 u84 84),(R Z4371 u93 93),(R Z190 u84 84),(R Z190 u84 84)⟩,⟨(R u71 Z1165 71),Z5274,(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨Z2253,Z5798,Z2253,Z2253⟩,⟨(R u63 (R u57 Z3019 57) 63),Z6976,(R u63 (R u57 Z3019 57) 63),(R u63 (R u57 Z3019 57) 63)⟩⟩,⟨⟨(R u65 Z424 65),Z4654,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u90 Z1433 90),Z5489,(R u90 Z1433 90),(R u90 Z1433 90)⟩,⟨(R u63 Z2411 63),Z6160,(R u63 Z2411 63),(R u63 Z2411 63)⟩,⟨Z3355,(R Z7256 u28 28),Z3355,Z3355⟩⟩,⟨⟨(R Z649 u93 93),(R (R Z5009 u38 38) u102 102),(R Z649 u93 93),(R Z649 u93 93)⟩,⟨(R Z1763 u102 102),Z5592,(R Z1763 u102 102),(R Z1763 u102 102)⟩,⟨Z2644,Z6532,Z2644,Z2644⟩,⟨Z3633,(R (R Z7473 u80 80) u99 99),Z3633,Z3633⟩⟩,⟨⟨(R (R u82 Z913 82) u84 84),(R Z5150 u84 84),(R (R u82 Z913 82) u84 84),(R (R u82 Z913 82) u84 84)⟩,⟨(R u40 (R Z2052 u38 38) 40),Z5702,(R u40 (R Z2052 u38 38) 40),(R u40 (R Z2052 u38 38) 40)⟩,⟨Z2829,Z6817,Z2829,Z2829⟩,⟨Z3835,(R (R Z7768 u28 28) u52 52),Z3835,Z3835⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3881,(R Z7842 u52 52),(R u65 Z21 65)⟩,⟨(R (R (R Z996 u18 18) u28 28) u52 52),Z5214,(R (R (R Z996 u18 18) u28 28) u52 52),(R (R (R Z996 u18 18) u28 28) u52 52)⟩,⟨Z2131,(R (R Z5728 u38 38) u102 102),Z2131,Z2131⟩,⟨(R Z2872 u127 127),(R Z6865 u99 99),(R Z2872 u127 127),(R Z2872 u127 127)⟩⟩,⟨⟨(R u7 Z306 7),(R (R Z4427 u38 38) u102 102),(R u7 Z306 7),(R u7 Z306 7)⟩,⟨Z1217,(R Z5425 u93 93),Z1217,Z1217⟩,⟨(R u76 Z2286 76),Z5866,(R u76 Z2286 76),(R u76 Z2286 76)⟩,⟨(R (R Z3094 u28 28) u64 64),(R Z7061 u99 99),(R (R Z3094 u28 28) u64 64),(R (R Z3094 u28 28) u64 64)⟩⟩,⟨⟨(R u90 Z483 90),Z4930,(R u90 Z483 90),(R u90 Z483 90)⟩,⟨(R u63 (R u31 Z1562 31) 63),(R Z5526 u93 93),(R u63 (R u31 Z1562 31) 63),(R u63 (R u31 Z1562 31) 63)⟩,⟨Z2486,(R Z6268 u99 99),Z2486,Z2486⟩,⟨Z3424,(R Z7304 u80 80),Z3424,Z3424⟩⟩,⟨⟨Z705,Z5043,Z705,Z705⟩,⟨Z1833,Z5618,Z1833,Z1833⟩,⟨Z2713,(R Z6704 u52 52),Z2713,Z2713⟩,⟨Z3707,(R Z7615 u99 99),Z3707,Z3707⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4082,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1076,Z5235,Z1076,Z1076⟩,⟨(R Z2188 u122 122),(R (R Z5748 u38 38) u102 102),(R Z2188 u122 122),(R Z2188 u122 122)⟩,⟨Z2917,Z6889,Z2917,Z2917⟩⟩,⟨⟨(R u71 Z332 71),(R (R Z4529 u38 38) u102 102),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R u90 (R u82 Z1316 82) 90),Z5444,(R u90 (R u82 Z1316 82) 90),(R u90 (R u82 Z1316 82) 90)⟩,⟨Z2332,(R Z5992 u28 28),Z2332,Z2332⟩,⟨(R u126 Z3197 126),(R Z7155 u99 99),(R u126 Z3197 126),(R u126 Z3197 126)⟩⟩,⟨⟨(R u76 Z574 76),(R Z4969 u93 93),(R u76 Z574 76),(R u76 Z574 76)⟩,⟨(R (R Z1658 u80 80) u94 94),(R Z5544 u93 93),(R (R Z1658 u80 80) u94 94),(R (R Z1658 u80 80) u94 94)⟩,⟨(R u121 Z2541 121),(R Z6348 u80 80),(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3500,(R Z7379 u99 99),Z3500,Z3500⟩⟩,⟨⟨Z773,(R Z5096 u84 84),Z773,Z773⟩,⟨(R Z1895 u38 38),Z5647,(R Z1895 u38 38),(R Z1895 u38 38)⟩,⟨Z2746,(R Z6746 u52 52),Z2746,Z2746⟩,⟨Z3754,(R Z7694 u28 28),Z3754,Z3754⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R (R Z4211 u38 38) u102 102),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R u7 Z1132 7),(R (R Z5258 u38 38) u102 102),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R Z2237 u99 99),Z5772,(R Z2237 u99 99),(R Z2237 u99 99)⟩,⟨(R u121 Z2957 121),(R Z6925 u99 99),(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R (R Z386 u80 80) u104 104),Z4582,(R (R Z386 u80 80) u104 104),(R (R Z386 u80 80) u104 104)⟩,⟨(R Z1389 u95 95),Z5468,(R Z1389 u95 95),(R Z1389 u95 95)⟩,⟨(R u126 Z2380 126),Z6080,(R u126 Z2380 126),(R u126 Z2380 126)⟩,⟨(R Z3315 u127 127),(R Z7225 u52 52),(R Z3315 u127 127),(R Z3315 u127 127)⟩⟩,⟨⟨Z599,Z4987,Z599,Z599⟩,⟨Z1736,(R Z5570 u93 93),Z1736,Z1736⟩,⟨(R u82 Z2599 82),Z6472,(R u82 Z2599 82),(R u82 Z2599 82)⟩,⟨Z3591,(R (R Z7442 u52 52) u80 80),Z3591,Z3591⟩⟩,⟨⟨(R u82 (R u65 Z847 65) 82),(R (R (R Z5127 u38 38) u84 84) u102 102),(R u82 (R u65 Z847 65) 82),(R u82 (R u65 Z847 65) 82)⟩,⟨(R u7 Z1995 7),Z5676,(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u62 Z2790 62),(R Z6785 u80 80),(R u62 Z2790 62),(R u62 Z2790 62)⟩,⟨Z3817,(R Z7745 u28 28),Z3817,Z3817⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),(R (R (R Z4379 u38 38) u93 93) u102 102),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R Z1177 u95 95),Z5282,(R Z1177 u95 95),(R Z1177 u95 95)⟩,⟨(R Z2264 u12 12),Z5812,(R Z2264 u12 12),(R Z2264 u12 12)⟩,⟨(R u63 (R u57 Z3029 57) 63),(R Z6997 u28 28),(R u63 (R u57 Z3029 57) 63),(R u63 (R u57 Z3029 57) 63)⟩⟩,⟨⟨(R u65 Z431 65),Z4688,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u31 Z1450 31),Z5500,(R u31 Z1450 31),(R u31 Z1450 31)⟩,⟨Z2432,Z6184,Z2432,Z2432⟩,⟨Z3373,(R Z7274 u99 99),Z3373,Z3373⟩⟩,⟨⟨Z653,Z5014,Z653,Z653⟩,⟨Z1771,Z5596,Z1771,Z1771⟩,⟨(R Z2660 u99 99),(R (R Z6561 u28 28) u52 52),(R Z2660 u99 99),(R Z2660 u99 99)⟩,⟨Z3644,(R Z7485 u80 80),Z3644,Z3644⟩⟩,⟨⟨Z926,(R Z5157 u84 84),Z926,Z926⟩,⟨Z2083,(R (R Z5710 u38 38) u102 102),Z2083,Z2083⟩,⟨(R u63 Z2834 63),Z6831,(R u63 Z2834 63),(R u63 Z2834 63)⟩,⟨Z3859,(R (R Z7801 u52 52) u99 99),Z3859,Z3859⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3864,(R Z7820 u99 99),(R u1 Z7 1)⟩,⟨Z943,(R Z5169 u84 84),Z943,Z943⟩,⟨(R u57 Z2095 57),(R (R Z5715 u38 38) u102 102),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u63 Z2840 63),(R Z6842 u28 28),(R u63 Z2840 63),(R u63 Z2840 63)⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),(R Z4399 u93 93),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨Z1193,Z5289,Z1193,Z1193⟩,⟨Z2274,Z5821,Z2274,Z2274⟩,⟨(R u57 Z3034 57),(R Z7018 u99 99),(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨(R u90 (R u76 Z469 76) 90),(R Z4913 u84 84),(R u90 (R u76 Z469 76) 90),(R u90 (R u76 Z469 76) 90)⟩,⟨(R u62 Z1504 62),(R Z5513 u93 93),(R u62 Z1504 62),(R u62 Z1504 62)⟩,⟨(R Z2451 u127 127),Z6212,(R Z2451 u127 127),(R Z2451 u127 127)⟩,⟨Z3382,(R Z7281 u52 52),Z3382,Z3382⟩⟩,⟨⟨Z666,Z5023,Z666,Z666⟩,⟨Z1790,(R (R Z5602 u38 38) u102 102),Z1790,Z1790⟩,⟨(R Z2665 u99 99),Z6616,(R Z2665 u99 99),(R Z2665 u99 99)⟩,⟨Z3661,(R Z7578 u28 28),Z3661,Z3661⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),(R Z3903 u84 84),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1046,(R Z5222 u93 93),Z1046,Z1046⟩,⟨Z2159,(R (R Z5734 u38 38) u102 102),Z2159,Z2159⟩,⟨(R Z2877 u127 127),Z6871,(R Z2877 u127 127),(R Z2877 u127 127)⟩⟩,⟨⟨(R u71 Z320 71),(R (R Z4471 u38 38) u102 102),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R Z1230 u84 84),Z5431,(R Z1230 u84 84),(R Z1230 u84 84)⟩,⟨Z2297,Z5922,Z2297,Z2297⟩,⟨(R Z3119 u122 122),(R Z7078 u80 80),(R Z3119 u122 122),(R Z3119 u122 122)⟩⟩,⟨⟨(R Z514 u12 12),Z4935,(R Z514 u12 12),(R Z514 u12 12)⟩,⟨(R u63 (R u31 Z1571 31) 63),(R (R (R Z5532 u38 38) u93 93) u102 102),(R u63 (R u31 Z1571 31) 63),(R u63 (R u31 Z1571 31) 63)⟩,⟨(R (R Z2505 u80 80) u104 104),Z6292,(R (R Z2505 u80 80) u104 104),(R (R Z2505 u80 80) u104 104)⟩,⟨Z3441,Z7340,Z3441,Z3441⟩⟩,⟨⟨(R u7 Z716 7),(R Z5060 u84 84),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1864,Z5626,Z1864,Z1864⟩,⟨(R Z2718 u84 84),Z6723,(R Z2718 u84 84),(R Z2718 u84 84)⟩,⟨Z3719,(R Z7649 u28 28),Z3719,Z3719⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4114,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R Z1098 u18 18),Z5240,(R Z1098 u18 18),(R Z1098 u18 18)⟩,⟨Z2204,Z5758,Z2204,Z2204⟩,⟨(R Z2928 u104 104),Z6895,(R Z2928 u104 104),(R Z2928 u104 104)⟩⟩,⟨⟨(R u7 Z337 7),(R (R Z4542 u38 38) u102 102),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R u31 Z1352 31),(R (R Z5454 u38 38) u102 102),(R u31 Z1352 31),(R u31 Z1352 31)⟩,⟨Z2345,Z6020,Z2345,Z2345⟩,⟨(R u126 (R (R Z3210 u94 94) u122 122) 126),Z7177,(R u126 (R (R Z3210 u94 94) u122 122) 126),(R u126 (R (R Z3210 u94 94) u122 122) 126)⟩⟩,⟨⟨(R u76 Z582 76),(R Z4975 u93 93),(R u76 Z582 76),(R u76 Z582 76)⟩,⟨(R u1 Z1674 1),(R Z5552 u93 93),(R u1 Z1674 1),(R u1 Z1674 1)⟩,⟨(R u121 Z2550 121),Z6420,(R u121 Z2550 121),(R u121 Z2550 121)⟩,⟨Z3509,Z7394,Z3509,Z3509⟩⟩,⟨⟨Z782,(R (R Z5109 u84 84) u93 93),Z782,Z782⟩,⟨(R Z1921 u102 102),(R (R Z5659 u38 38) u102 102),(R Z1921 u102 102),(R Z1921 u102 102)⟩,⟨Z2766,Z6760,Z2766,Z2766⟩,⟨Z3775,(R Z7714 u99 99),Z3775,Z3775⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z4319,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R u31 (R u7 Z1143 7) 31),(R (R Z5263 u38 38) u102 102),(R u31 (R u7 Z1143 7) 31),(R u31 (R u7 Z1143 7) 31)⟩,⟨Z2242,Z5784,Z2242,Z2242⟩,⟨(R u121 Z2962 121),(R (R Z6939 u80 80) u99 99),(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R u1 Z402 1),Z4600,(R u1 Z402 1),(R u1 Z402 1)⟩,⟨(R u90 Z1421 90),Z5481,(R u90 Z1421 90),(R u90 Z1421 90)⟩,⟨(R Z2396 u102 102),(R Z6112 u80 80),(R Z2396 u102 102),(R Z2396 u102 102)⟩,⟨Z3326,Z7244,Z3326,Z3326⟩⟩,⟨⟨Z621,(R (R Z5002 u38 38) u102 102),Z621,Z621⟩,⟨Z1753,(R Z5578 u93 93),Z1753,Z1753⟩,⟨Z2632,(R Z6493 u28 28),Z2632,Z2632⟩,⟨Z3610,(R (R (R Z7451 u28 28) u52 52) u80 80),Z3610,Z3610⟩⟩,⟨⟨(R u65 Z856 65),(R (R (R Z5141 u38 38) u84 84) u102 102),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R u71 Z2023 71),Z5689,(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R u126 Z2809 126),(R Z6808 u28 28),(R u126 Z2809 126),(R u126 Z2809 126)⟩,⟨Z3824,(R Z7756 u28 28),Z3824,Z3824⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3874,(R (R Z7828 u52 52) u99 99),(R u1 Z14 1)⟩,⟨(R Z966 u84 84),(R Z5180 u84 84),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨(R u121 Z2117 121),(R (R Z5720 u38 38) u102 102),(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨Z2852,(R Z6856 u99 99),Z2852,Z2852⟩⟩,⟨⟨(R Z270 u38 38),(R Z4408 u93 93),(R Z270 u38 38),(R Z270 u38 38)⟩,⟨Z1201,(R Z5418 u93 93),Z1201,Z1201⟩,⟨(R u76 Z2278 76),Z5840,(R u76 Z2278 76),(R u76 Z2278 76)⟩,⟨(R u121 Z3058 121),(R Z7032 u52 52),(R u121 Z3058 121),(R u121 Z3058 121)⟩⟩,⟨⟨(R u90 Z476 90),(R Z4923 u93 93),(R u90 Z476 90),(R u90 Z476 90)⟩,⟨(R u62 Z1516 62),(R Z5517 u93 93),(R u62 Z1516 62),(R u62 Z1516 62)⟩,⟨(R u40 Z2456 40),Z6232,(R u40 Z2456 40),(R u40 Z2456 40)⟩,⟨Z3388,Z7291,Z3388,Z3388⟩⟩,⟨⟨Z683,Z5031,Z683,Z683⟩,⟨Z1820,(R (R Z5606 u38 38) u102 102),Z1820,Z1820⟩,⟨Z2697,(R Z6644 u99 99),Z2697,Z2697⟩,⟨Z3670,(R Z7593 u28 28),Z3670,Z3670⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R (R Z3931 u38 38) u102 102),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1056,(R Z5227 u93 93),Z1056,Z1056⟩,⟨Z2173,(R (R Z5739 u38 38) u102 102),Z2173,Z2173⟩,⟨(R u40 Z2888 40),Z6880,(R u40 Z2888 40),(R u40 Z2888 40)⟩⟩,⟨⟨(R u71 Z325 71),Z4494,(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R u57 Z1248 57),Z5435,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2313,Z5960,Z2313,Z2313⟩,⟨(R u126 (R u121 Z3155 121) 126),(R Z7126 u52 52),(R u126 (R u121 Z3155 121) 126),(R u126 (R u121 Z3155 121) 126)⟩⟩,⟨⟨(R u76 Z522 76),(R (R Z4955 u38 38) u102 102),(R u76 Z522 76),(R u76 Z522 76)⟩,⟨(R u31 Z1614 31),(R (R (R Z5536 u38 38) u93 93) u102 102),(R u31 Z1614 31),(R u31 Z1614 31)⟩,⟨(R u57 Z2512 57),(R (R Z6312 u28 28) u80 80),(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3452,Z7349,Z3452,Z3452⟩⟩,⟨⟨(R u7 Z723 7),(R Z5067 u84 84),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R Z1868 u99 99),Z5630,(R Z1868 u99 99),(R Z1868 u99 99)⟩,⟨Z2729,(R Z6733 u80 80),Z2729,Z2729⟩,⟨Z3729,(R (R Z7671 u52 52) u99 99),Z3729,Z3729⟩⟩⟩,⟨⟨⟨(R u82 (R u65 Z67 65) 82),(R (R (R Z4146 u38 38) u84 84) u102 102),(R u82 (R u65 Z67 65) 82),(R u82 (R u65 Z67 65) 82)⟩,⟨(R u82 Z1103 82),Z5244,(R u82 Z1103 82),(R u82 Z1103 82)⟩,⟨Z2212,Z5763,Z2212,Z2212⟩,⟨(R u57 Z2940 57),Z6900,(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨(R u40 (R u7 Z341 7) 40),(R (R Z4548 u38 38) u102 102),(R u40 (R u7 Z341 7) 40),(R u40 (R u7 Z341 7) 40)⟩,⟨Z1369,(R (R Z5458 u38 38) u102 102),Z1369,Z1369⟩,⟨(R u62 Z2351 62),Z6036,(R u62 Z2351 62),(R u62 Z2351 62)⟩,⟨(R (R u63 (R Z3232 u61 61) 63) u64 64),(R (R Z7192 u28 28) u80 80),(R (R u63 (R Z3232 u61 61) 63) u64 64),(R (R u63 (R Z3232 u61 61) 63) u64 64)⟩⟩,⟨⟨(R u76 Z592 76),(R (R Z4980 u38 38) u102 102),(R u76 Z592 76),(R u76 Z592 76)⟩,⟨(R u65 Z1703 65),(R Z5559 u93 93),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R (R Z2582 u18 18) u52 52),Z6440,(R (R Z2582 u18 18) u52 52),(R (R Z2582 u18 18) u52 52)⟩,⟨Z3521,(R (R Z7421 u52 52) u80 80),Z3521,Z3521⟩⟩,⟨⟨(R u1 Z823 1),(R Z5118 u84 84),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R u40 (R u7 Z1981 7) 40),Z5666,(R u40 (R u7 Z1981 7) 40),(R u40 (R u7 Z1981 7) 40)⟩,⟨Z2771,(R Z6769 u28 28),Z2771,Z2771⟩,⟨Z3784,Z7727,Z3784,Z3784⟩⟩⟩,⟨⟨⟨Z164,Z4334,Z164,Z164⟩,⟨(R u31 (R u7 Z1149 7) 31),Z5268,(R u31 (R u7 Z1149 7) 31),(R u31 (R u7 Z1149 7) 31)⟩,⟨Z2247,Z5792,Z2247,Z2247⟩,⟨(R u62 (R u57 Z2970 57) 62),(R Z6964 u99 99),(R u62 (R u57 Z2970 57) 62),(R u62 (R u57 Z2970 57) 62)⟩⟩,⟨⟨(R u65 Z418 65),Z4628,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1427,Z5485,Z1427,Z1427⟩,⟨(R u63 Z2407 63),(R Z6144 u99 99),(R u63 Z2407 63),(R u63 Z2407 63)⟩,⟨Z3351,(R (R Z7250 u28 28) u99 99),Z3351,Z3351⟩⟩,⟨⟨Z632,(R (R Z5006 u38 38) u102 102),Z632,Z632⟩,⟨(R Z1760 u102 102),Z5589,(R Z1760 u102 102),(R Z1760 u102 102)⟩,⟨(R Z2637 u52 52),Z6520,(R Z2637 u52 52),(R Z2637 u52 52)⟩,⟨Z3616,(R (R Z7470 u80 80) u99 99),Z3616,Z3616⟩⟩,⟨⟨(R u90 (R u82 Z907 82) 90),(R (R (R Z5146 u38 38) u84 84) u102 102),(R u90 (R u82 Z907 82) 90),(R u90 (R u82 Z907 82) 90)⟩,⟨(R u40 Z2047 40),Z5698,(R u40 Z2047 40),(R u40 Z2047 40)⟩,⟨Z2826,Z6814,Z2826,Z2826⟩,⟨Z3829,(R Z7765 u28 28),Z3829,Z3829⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3878,(R (R Z7832 u52 52) u99 99),(R u1 Z18 1)⟩,⟨Z976,Z5209,Z976,Z976⟩,⟨(R u121 Z2125 121),(R (R Z5725 u38 38) u102 102),(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨Z2858,(R Z6861 u52 52),Z2858,Z2858⟩⟩,⟨⟨(R Z296 u102 102),Z4424,(R Z296 u102 102),(R Z296 u102 102)⟩,⟨Z1207,(R Z5422 u93 93),Z1207,Z1207⟩,⟨(R u76 Z2283 76),Z5850,(R u76 Z2283 76),(R u76 Z2283 76)⟩,⟨Z3071,Z7052,Z3071,Z3071⟩⟩,⟨⟨(R u90 (R u76 Z480 76) 90),Z4927,(R u90 (R u76 Z480 76) 90),(R u90 (R u76 Z480 76) 90)⟩,⟨(R u63 (R u31 Z1557 31) 63),(R Z5522 u93 93),(R u63 (R u31 Z1557 31) 63),(R u63 (R u31 Z1557 31) 63)⟩,⟨(R u40 Z2472 40),Z6252,(R u40 Z2472 40),(R u40 Z2472 40)⟩,⟨Z3415,(R Z7299 u80 80),Z3415,Z3415⟩⟩,⟨⟨(R (R Z702 u80 80) u94 94),Z5036,(R (R Z702 u80 80) u94 94),(R (R Z702 u80 80) u94 94)⟩,⟨Z1827,Z5611,Z1827,Z1827⟩,⟨Z2704,Z6664,Z2704,Z2704⟩,⟨Z3692,(R Z7605 u99 99),Z3692,Z3692⟩⟩⟩,⟨⟨⟨Z35,Z4069,Z35,Z35⟩,⟨(R Z1073 u93 93),(R Z5231 u93 93),(R Z1073 u93 93),(R Z1073 u93 93)⟩,⟨(R Z2185 u122 122),(R (R Z5744 u38 38) u102 102),(R Z2185 u122 122),(R Z2185 u122 122)⟩,⟨Z2909,Z6885,Z2909,Z2909⟩⟩,⟨⟨(R u71 Z329 71),(R (R Z4524 u38 38) u102 102),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R u121 (R u90 Z1271 90) 121),Z5439,(R u121 (R u90 Z1271 90) 121),(R u121 (R u90 Z1271 90) 121)⟩,⟨Z2323,Z5980,Z2323,Z2323⟩,⟨(R u62 Z3193 62),(R (R Z7135 u28 28) u52 52),(R u62 Z3193 62),(R u62 Z3193 62)⟩⟩,⟨⟨(R u76 Z529 76),Z4961,(R u76 Z529 76),(R u76 Z529 76)⟩,⟨(R (R Z1654 u94 94) u95 95),(R (R (R Z5540 u38 38) u93 93) u102 102),(R (R Z1654 u94 94) u95 95),(R (R Z1654 u94 94) u95 95)⟩,⟨(R u57 Z2522 57),(R Z6336 u80 80),(R u57 Z2522 57),(R u57 Z2522 57)⟩,⟨Z3472,(R Z7359 u28 28),Z3472,Z3472⟩⟩,⟨⟨(R u71 Z749 71),(R (R (R Z5091 u38 38) u84 84) u102 102),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1888,Z5641,Z1888,Z1888⟩,⟨(R Z2740 u61 61),(R Z6741 u99 99),(R Z2740 u61 61),(R Z2740 u61 61)⟩,⟨Z3738,Z7684,Z3738,Z3738⟩⟩⟩,⟨⟨⟨(R u82 (R u65 Z71 65) 82),Z4193,(R u82 (R u65 Z71 65) 82),(R u82 (R u65 Z71 65) 82)⟩,⟨(R u82 Z1115 82),Z5249,(R u82 Z1115 82),(R u82 Z1115 82)⟩,⟨Z2222,Z5768,Z2222,Z2222⟩,⟨(R u121 Z2954 121),Z6920,(R u121 Z2954 121),(R u121 Z2954 121)⟩⟩,⟨⟨(R u71 Z361 71),Z4564,(R u71 Z361 71),(R u71 Z361 71)⟩,⟨Z1381,(R (R Z5462 u38 38) u102 102),Z1381,Z1381⟩,⟨(R u62 Z2364 62),Z6056,(R u62 Z2364 62),(R u62 Z2364 62)⟩,⟨(R u126 Z3304 126),(R (R Z7200 u52 52) u80 80),(R u126 Z3304 126),(R u126 Z3304 126)⟩⟩,⟨⟨(R u76 Z596 76),Z4984,(R u76 Z596 76),(R u76 Z596 76)⟩,⟨Z1726,(R Z5563 u93 93),Z1726,Z1726⟩,⟨(R u82 Z2590 82),(R Z6456 u28 28),(R u82 Z2590 82),(R u82 Z2590 82)⟩,⟨Z3545,(R (R Z7437 u80 80) u99 99),Z3545,Z3545⟩⟩,⟨⟨(R u82 (R u65 Z840 65) 82),(R Z5122 u84 84),(R u82 (R u65 Z840 65) 82),(R u82 (R u65 Z840 65) 82)⟩,⟨(R u7 Z1990 7),Z5672,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u62 Z2781 62),(R Z6777 u52 52),(R u62 Z2781 62),(R u62 Z2781 62)⟩,⟨Z3803,(R (R Z7741 u28 28) u99 99),Z3803,Z3803⟩⟩⟩,⟨⟨⟨Z194,(R Z4374 u93 93),Z194,Z194⟩,⟨(R u71 Z1167 71),Z5275,(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨Z2254,Z5799,Z2254,Z2254⟩,⟨(R u57 Z3020 57),(R Z6985 u99 99),(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R u65 Z427 65),Z4662,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u90 (R u76 Z1436 76) 90),Z5492,(R u90 (R u76 Z1436 76) 90),(R u90 (R u76 Z1436 76) 90)⟩,⟨(R u63 Z2413 63),Z6168,(R u63 Z2413 63),(R u63 Z2413 63)⟩,⟨Z3357,(R Z7265 u99 99),Z3357,Z3357⟩⟩,⟨⟨(R Z650 u93 93),(R (R Z5010 u38 38) u102 102),(R Z650 u93 93),(R Z650 u93 93)⟩,⟨(R Z1764 u102 102),Z5593,(R Z1764 u102 102),(R Z1764 u102 102)⟩,⟨Z2646,(R Z6548 u28 28),Z2646,Z2646⟩,⟨Z3635,(R Z7475 u80 80),Z3635,Z3635⟩⟩,⟨⟨Z917,(R Z5151 u84 84),Z917,Z917⟩,⟨(R u40 (R Z2053 u38 38) 40),Z5703,(R u40 (R Z2053 u38 38) 40),(R u40 (R Z2053 u38 38) 40)⟩,⟨(R u63 Z2830 63),Z6821,(R u63 Z2830 63),(R u63 Z2830 63)⟩,⟨Z3839,(R Z7797 u99 99),Z3839,Z3839⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3882,Z7850,(R u65 Z22 65)⟩,⟨Z1023,Z5215,Z1023,Z1023⟩,⟨Z2136,(R (R Z5729 u38 38) u102 102),Z2136,Z2136⟩,⟨(R Z2873 u127 127),(R Z6866 u99 99),(R Z2873 u127 127),(R Z2873 u127 127)⟩⟩,⟨⟨(R u7 Z315 7),(R (R Z4428 u38 38) u102 102),(R u7 Z315 7),(R u7 Z315 7)⟩,⟨Z1223,(R Z5426 u93 93),Z1223,Z1223⟩,⟨(R u76 Z2287 76),Z5869,(R u76 Z2287 76),(R u76 Z2287 76)⟩,⟨(R (R (R Z3097 u28 28) u52 52) u64 64),Z7064,(R (R (R Z3097 u28 28) u52 52) u64 64),(R (R (R Z3097 u28 28) u52 52) u64 64)⟩⟩,⟨⟨Z484,Z4931,Z484,Z484⟩,⟨(R u31 Z1564 31),(R Z5527 u93 93),(R u31 Z1564 31),(R u31 Z1564 31)⟩,⟨(R Z2501 u104 104),Z6272,(R Z2501 u104 104),(R Z2501 u104 104)⟩,⟨Z3425,(R Z7306 u80 80),Z3425,Z3425⟩⟩,⟨⟨(R u7 Z707 7),Z5044,(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R u40 Z1836 40),Z5619,(R u40 Z1836 40),(R u40 Z1836 40)⟩,⟨(R Z2714 u84 84),Z6708,(R Z2714 u84 84),(R Z2714 u84 84)⟩,⟨Z3708,(R (R Z7616 u52 52) u99 99),Z3708,Z3708⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4086,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1078,(R (R Z5236 u38 38) u102 102),Z1078,Z1078⟩,⟨Z2189,(R (R Z5750 u38 38) u102 102),Z2189,Z2189⟩,⟨Z2922,Z6890,Z2922,Z2922⟩⟩,⟨⟨(R u71 Z333 71),(R (R Z4532 u38 38) u102 102),(R u71 Z333 71),(R u71 Z333 71)⟩,⟨(R u90 (R u82 Z1322 82) 90),Z5447,(R u90 (R u82 Z1322 82) 90),(R u90 (R u82 Z1322 82) 90)⟩,⟨Z2336,Z6000,Z2336,Z2336⟩,⟨(R u126 Z3198 126),(R (R Z7156 u52 52) u99 99),(R u126 Z3198 126),(R u126 Z3198 126)⟩⟩,⟨⟨(R u76 Z575 76),(R Z4970 u93 93),(R u76 Z575 76),(R u76 Z575 76)⟩,⟨Z1659,(R Z5546 u93 93),Z1659,Z1659⟩,⟨(R u121 Z2542 121),Z6404,(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3501,(R (R Z7381 u52 52) u99 99),Z3501,Z3501⟩⟩,⟨⟨Z774,(R (R Z5102 u84 84) u93 93),Z774,Z774⟩,⟨Z1897,Z5650,Z1897,Z1897⟩,⟨Z2757,Z6751,Z2757,Z2757⟩,⟨Z3756,(R (R Z7695 u28 28) u52 52),Z3756,Z3756⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R (R Z4212 u38 38) u102 102),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u7 Z1135 7),(R (R Z5259 u38 38) u102 102),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z2238,Z5775,Z2238,Z2238⟩,⟨(R u121 Z2958 121),Z6926,(R u121 Z2958 121),(R u121 Z2958 121)⟩⟩,⟨⟨Z387,Z4594,Z387,Z387⟩,⟨(R Z1390 u95 95),Z5470,(R Z1390 u95 95),(R Z1390 u95 95)⟩,⟨(R u126 Z2384 126),Z6092,(R u126 Z2384 126),(R u126 Z2384 126)⟩,⟨Z3318,(R Z7236 u52 52),Z3318,Z3318⟩⟩,⟨⟨Z609,Z4988,Z609,Z609⟩,⟨Z1740,(R Z5573 u93 93),Z1740,Z1740⟩,⟨(R u82 Z2602 82),Z6480,(R u82 Z2602 82),(R u82 Z2602 82)⟩,⟨Z3593,(R Z7443 u80 80),Z3593,Z3593⟩⟩,⟨⟨(R u65 Z849 65),(R Z5128 u84 84),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u7 Z1996 7),Z5677,(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R Z2795 u38 38),(R (R Z6786 u80 80) u99 99),(R Z2795 u38 38),(R Z2795 u38 38)⟩,⟨Z3818,(R (R Z7746 u28 28) u52 52),Z3818,Z3818⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),(R (R (R Z4380 u38 38) u93 93) u102 102),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨Z1182,Z5285,Z1182,Z1182⟩,⟨(R Z2267 u12 12),Z5814,(R Z2267 u12 12),(R Z2267 u12 12)⟩,⟨(R u63 (R u57 Z3030 57) 63),(R Z6998 u28 28),(R u63 (R u57 Z3030 57) 63),(R u63 (R u57 Z3030 57) 63)⟩⟩,⟨⟨Z436,(R Z4904 u84 84),Z436,Z436⟩,⟨(R u31 Z1458 31),(R Z5509 u93 93),(R u31 Z1458 31),(R u31 Z1458 31)⟩,⟨Z2434,Z6188,Z2434,Z2434⟩,⟨Z3375,(R Z7275 u99 99),Z3375,Z3375⟩⟩,⟨⟨Z654,Z5015,Z654,Z654⟩,⟨Z1773,(R (R Z5598 u38 38) u102 102),Z1773,Z1773⟩,⟨Z2661,(R (R Z6564 u28 28) u52 52),Z2661,Z2661⟩,⟨Z3645,(R Z7487 u80 80),Z3645,Z3645⟩⟩,⟨⟨Z938,(R Z5158 u84 84),Z938,Z938⟩,⟨(R u57 Z2086 57),(R (R Z5711 u38 38) u102 102),(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u63 Z2836 63),(R Z6832 u99 99),(R u63 Z2836 63),(R u63 Z2836 63)⟩,⟨Z3860,(R Z7802 u99 99),Z3860,Z3860⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p35044 ok35044)
