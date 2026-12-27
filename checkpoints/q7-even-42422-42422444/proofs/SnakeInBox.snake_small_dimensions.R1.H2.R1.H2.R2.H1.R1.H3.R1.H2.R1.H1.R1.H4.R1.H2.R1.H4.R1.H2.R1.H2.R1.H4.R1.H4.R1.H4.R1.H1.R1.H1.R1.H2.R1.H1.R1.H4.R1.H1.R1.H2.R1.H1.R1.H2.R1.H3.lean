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
private def s28094 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 963870384875814966) (lf 57349) (lf 57349)) (node (lf 88858040197222780681601030) (lf 11543199788) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 14430134467) (lf 136353669906516) (lf 14430134467) (lf 14430134467)) (node (lf 1153054011597586608) (lf 127555698065428) (lf 1153054011597586608) (lf 1153054011597586608))) (node (node (lf 1269899) (lf 1026938372113596502) (lf 1269899) (lf 1269899)) (node (lf 1450033) (lf 1053942375476838454) (lf 1450033) (lf 1450033)) (node (lf 52232909905995) (lf 9150593986731289870426) (lf 52232909905995) (lf 52232909905995)) (node (lf 140754267504860) (lf 15570763846) (lf 140754267504860) (lf 140754267504860))) (node (node (lf 1243008891726479364) (lf 8412580074508629049372) (lf 1243008891726479364) (lf 1243008891726479364)) (node (lf 3959775259) (lf 1053947873035026490) (lf 3959775259) (lf 3959775259)) (node (lf 6913024035) (lf 1130525562327777302) (lf 6913024035) (lf 6913024035)) (lf 3522861)) (node (node (lf 33537051025429) (lf 1026920777309929512) (lf 33537051025429) (lf 33537051025429)) (node (lf 48933166964805) (lf 128655746220096) (lf 48933166964805) (lf 48933166964805)) (node (lf 13355938164705535475754) (lf 7231790284410349322248) (lf 13355938164705535475754) (lf 13355938164705535475754)) (lf 3162479))) (node (node (node (lf 1597573) (lf 119852807700491) (lf 1597573) (lf 1597573)) (node (lf 58826892337187) (lf 8412580083304722071596) (lf 58826892337187) (lf 58826892337187)) (node (lf 990909030104334484) (lf 128657893703776) (lf 990909030104334484) (lf 990909030104334484)) (node (lf 1126035161941164210) (lf 127555698081814) (lf 1126035161941164210) (lf 1126035161941164210))) (node (node (lf 81605370723245044590002182) (lf 1080990363466727526) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 132504104607889) (lf 8265042165009354391606) (lf 132504104607889) (lf 132504104607889)) (node (lf 9224362949183415074970) (lf 137999045009434) (lf 9224362949183415074970) (lf 9224362949183415074970)) (node (lf 3285391) (lf 127558247759942) (lf 3285391) (lf 3285391))) (node (node (lf 14295408773) (lf 126454307012636) (lf 14295408773) (lf 14295408773)) (node (lf 450607) (lf 15033172026) (lf 450607) (lf 450607)) (node (lf 15638241507) (lf 101166210785318) (lf 15638241507) (lf 15638241507)) (lf 3227973)) (node (node (lf 778271) (lf 1035933474257109032) (lf 778271) (lf 778271)) (node (lf 127557845983368) (lf 8486511185782886891584) (lf 127557845983368) (lf 127557845983368)) (node (lf 7315742765) (lf 972878683709308936) (lf 7315742765) (lf 7315742765)) (lf 3424633))) (node (node (node (lf 4630683653) (lf 1035937874518523976) (lf 4630683653) (lf 4630683653)) (node (lf 26941055131661) (lf 123156845821996) (lf 26941055131661) (lf 26941055131661)) (node (lf 1777753) (lf 8634040113371674230868) (lf 1777753) (lf 1777753)) (node (lf 16712130775) (lf 828755801064947750) (lf 16712130775) (lf 16712130775))) (node (node (lf 1187857) (lf 8412490002516081475612) (lf 1187857) (lf 1187857)) (node (lf 12349489300) (lf 8265096208204882935862) (lf 12349489300) (lf 12349489300)) (node (lf 1826911) (lf 1130514566271811592) (lf 1826911) (lf 1826911)) (lf 3162383)) (node (node (lf 1515671) (lf 8412697168098940895260) (lf 1515671) (lf 1515671)) (node (lf 13624713411) (lf 1080981565829988410) (lf 13624713411) (lf 13624713411)) (node (lf 131407277777063) (lf 138001058758704) (lf 131407277777063) (lf 131407277777063)) (lf 3342673)) (node (node (lf 15100780689) (lf 981901273039798312) (lf 15100780689) (lf 15100780689)) (node (lf 8634058124478159274122) (lf 8634031099575349706824) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 7449960551) (lf 5682263784414951669772) (lf 7449960551) (lf 7449960551)) (lf 3408255))) (node (node (node (lf 1122439) (lf 16643981323) (lf 1122439) (lf 1122439)) (node (lf 3288719399) (lf 8486466138791496826924) (lf 3288719399) (lf 3288719399)) (node (lf 136903762043081) (lf 9150666041026793046100) (lf 136903762043081) (lf 136903762043081)) (node (lf 1153058410315055288) (lf 1044953872214982698) (lf 1153058410315055288) (lf 1153058410315055288))) (node (node (lf 1812127763) (lf 900805692213379100) (lf 1812127763) (lf 1812127763)) (node (lf 1107986125593821334) (lf 8634085132875273601078) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 1008928926440472734) (lf 1130485979774369812) (lf 1008928926440472734) (lf 1008928926440472734)) (lf 3195163)) (node (node (lf 50031738724379) (lf 864785690750451752) (lf 50031738724379) (lf 50031738724379)) (node (lf 125907571875973) (lf 109964048269376) (lf 125907571875973) (lf 125907571875973)) (node (lf 132506789388489) (lf 1130534361507938372) (lf 132506789388489) (lf 132506789388489)) (lf 3440993)) (node (node (lf 12013854883) (lf 1117024657037197352) (lf 12013854883) (lf 12013854883)) (node (lf 7584096329) (lf 9150593976835685220424) (lf 7584096329) (lf 7584096329)) (node (lf 7584211053) (lf 7231871351402665394188) (lf 7584211053) (lf 7584211053)) (lf 123154362794024)))) (node (node (node (node (lf 548869) (lf 1053942375476805639) (lf 548869) (lf 548869)) (node (lf 100617059360931) (lf 1008900880973905964) (lf 100617059360931) (lf 100617059360931)) (node (lf 8043744303020015894674) (lf 126458199326806) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 811059) (lf 6493947550754970746902) (lf 811059) (lf 811059))) (node (node (lf 80999653353768227677749252) (lf 1117010364392734806) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 62125695672361) (lf 7822284278442500816950) (lf 62125695672361) (lf 62125695672361)) (node (lf 12765570287955625000986) (lf 8634103170363527299168) (lf 12765570287955625000986) (lf 12765570287955625000986)) (node (lf 210014640652382) (lf 999917876880851032) (lf 210014640652382) (lf 210014640652382))) (node (node (lf 14295408787) (lf 109961632350236) (lf 14295408787) (lf 14295408787)) (node (lf 4094124061) (lf 954873077803057210) (lf 4094124061) (lf 4094124061)) (node (lf 15369789603) (lf 1130496975293464602) (lf 15369789603) (lf 15369789603)) (lf 3391803)) (node (node (lf 10537361557) (lf 117653516009512) (lf 10537361557) (lf 10537361557)) (node (lf 48933166964745) (lf 8043735284817523802176) (lf 48933166964745) (lf 48933166964745)) (node (lf 131407411962059) (lf 7231799291609604079624) (lf 131407411962059) (lf 131407411962059)) (lf 3342703))) (node (node (node (lf 1204363) (lf 128652189450298) (lf 1204363) (lf 1204363)) (node (lf 90068884532267570048622602) (lf 9150449846254446313516) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 52232775720983) (lf 128658162139236) (lf 52232775720983) (lf 52232775720983)) (node (lf 2023543) (lf 1071939182068809750) (lf 2023543) (lf 2023543))) (node (node (lf 1433745) (lf 10469310492) (lf 1433745) (lf 1433745)) (node (lf 1080969475564880016) (lf 8855337975369133785142) (lf 1080969475564880016) (lf 1080969475564880016)) (node (lf 6241869909) (lf 138002266234954) (lf 6241869909) (lf 6241869909)) (node (lf 3514795) (lf 1071984269562069086) (lf 3514795) (lf 3514795))) (node (node (lf 84023517546408279781031942) (lf 7896161312436369653788) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 175926223011888) (lf 16107044922) (lf 175926223011888) (lf 175926223011888)) (node (lf 15906676933) (lf 1130522264866586662) (lf 15906676933) (lf 15906676933)) (lf 3227975)) (node (node (lf 10671579287) (lf 954873077803057192) (lf 10671579287) (lf 10671579287)) (node (lf 12175256455500754599946) (lf 8855491103254022799424) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 13429734148749317144620) (lf 882780298453483528) (lf 13429734148749317144620) (lf 13429734148749317144620)) (lf 3539321))) (node (node (node (lf 13221568645) (lf 1117002667811340360) (lf 13221568645) (lf 13221568645)) (node (lf 11068532865974057410602) (lf 131952938975276) (lf 11068532865974057410602) (lf 11068532865974057410602)) (node (lf 53332287348809) (lf 8486484175180238897236) (lf 53332287348809) (lf 53332287348809)) (node (lf 16577650871) (lf 101166210400294) (lf 16577650871) (lf 16577650871))) (node (node (lf 3288473609) (lf 9150359765465805717532) (lf 3288473609) (lf 3288473609)) (node (lf 3691307031) (lf 8265105215404137693238) (lf 3691307031) (lf 3691307031)) (node (lf 53332690001951) (lf 1130534357481406472) (lf 53332690001951) (lf 53332690001951)) (lf 3293455)) (node (node (lf 14564139159) (lf 9150566931048665137180) (lf 14564139159) (lf 14564139159)) (node (lf 15235375299) (lf 1053962166686400570) (lf 15235375299) (lf 15235375299)) (node (lf 9076870068535266394278) (lf 138004279984176) (lf 9076870068535266394278) (lf 9076870068535266394278)) (lf 3473749)) (node (node (lf 1843393) (lf 981902372551442472) (lf 1843393) (lf 1843393)) (node (lf 778319) (lf 8265105225299742343240) (lf 778319) (lf 778319)) (node (lf 132507192090831) (lf 828743704692031500) (lf 132507192090831) (lf 132507192090831)) (lf 100064618266635))) (node (node (node (lf 9740061023700435124228) (lf 1008922873824018516) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 385067) (lf 8855464070661142249516) (lf 385067) (lf 385067)) (node (lf 15101272277) (lf 8412724221582542372950) (lf 15101272277) (lf 15101272277)) (node (lf 2056411) (lf 999900284157935664) (lf 2056411) (lf 2056411))) (node (node (lf 10403094675) (lf 981870486714007580) (lf 10403094675) (lf 10403094675)) (node (lf 12953526455) (lf 9150611981338590085174) (lf 12953526455) (lf 12953526455)) (node (lf 6510338137) (lf 1130500273425743892) (lf 6510338137) (lf 6510338137)) (lf 3211559)) (node (node (lf 85232590957989897477251082) (lf 963864884028997672) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 1026930679425286276) (lf 8265042170506912530496) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 1080992019110461640) (lf 16846225478) (lf 1080992019110461640) (lf 1080992019110461640)) (lf 3391845)) (node (node (lf 1417379) (lf 100067101294636) (lf 1417379) (lf 1417379)) (node (lf 1513271052682723344) (lf 8634112164368642523208) (lf 1513271052682723344) (lf 1513271052682723344)) (node (lf 132507192107241) (lf 7969786150348663422988) (lf 132507192107241) (lf 132507192107241)) (lf 819749693805658123)))) (node (node (node (node (lf 286739) (lf 109960223064122) (lf 286739) (lf 286739)) (node (lf 1035927981061849222) (lf 1080958476085575724) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 102762974726248130400632900) (lf 123159932829786) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 2023635) (lf 8781415873493153955862) (lf 2023635) (lf 2023635))) (node (node (lf 95118293049477) (lf 1026943867054456839) (lf 95118293049477) (lf 95118293049477)) (node (lf 91880723694654925561987088) (lf 8412580088802280210486) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (node (lf 121510733439179) (lf 8855473106447699329120) (lf 121510733439179) (lf 121510733439179)) (node (lf 17248952545) (lf 1071978769453793374) (lf 17248952545) (lf 17248952545))) (node (node (lf 1286293) (lf 8412616103305648078876) (lf 1286293) (lf 1286293)) (node (lf 4362559543) (lf 1026930672914726970) (lf 4362559543) (lf 4362559543)) (node (lf 15772442819) (lf 137999044624410) (lf 15772442819) (lf 15772442819)) (lf 3309887)) (node (node (lf 14832345229) (lf 128649974464552) (lf 14832345229) (lf 14832345229)) (node (lf 5973286921) (lf 8043744292016778559552) (lf 5973286921) (lf 5973286921)) (node (lf 9224444023324234498250) (lf 7969687068957837836296) (lf 9224444023324234498250) (lf 9224444023324234498250)) (lf 3482023))) (node (node (node (lf 1597587) (lf 12886007872) (lf 1597587) (lf 1597587)) (node (lf 129204361715875) (lf 8265042159511796252716) (lf 129204361715875) (lf 129204361715875)) (node (lf 103367511432038939215151126) (lf 131956831289446) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 8121147447) (lf 8781650060673777647638) (lf 8121147447) (lf 8121147447))) (node (node (lf 1695883) (lf 6715389547731715719196) (lf 1695883) (lf 1695883)) (node (lf 1499315) (lf 119858981978166) (lf 1499315) (lf 1499315)) (node (lf 6241820701) (lf 1130485978969063432) (lf 6241820701) (lf 6241820701)) (lf 3260681)) (node (node (lf 14429708439) (lf 8486457122796149047324) (lf 14429708439) (lf 14429708439)) (node (lf 17248559281) (lf 1008922871206674490) (lf 17248559281) (lf 17248559281)) (node (lf 65427854647335) (lf 138001058709546) (lf 65427854647335) (lf 65427854647335)) (lf 3162443)) (node (node (lf 12953313437) (lf 14227767336) (lf 12953313437) (lf 12953313437)) (node (lf 120410416439491) (lf 119860189937736) (lf 120410416439491) (lf 120410416439491)) (node (lf 16175177957) (lf 972852292208869384) (lf 16175177957) (lf 16175177957)) (lf 3391869))) (node (node (node (lf 1220741) (lf 14630871130) (lf 1220741) (lf 1220741)) (node (lf 97318390292621) (lf 8265096202707324796972) (lf 97318390292621) (lf 97318390292621)) (node (lf 66526963769429) (lf 8855446078252865290324) (lf 66526963769429) (lf 66526963769429)) (node (lf 206716307161204) (lf 127555698212902) (lf 206716307161204) (lf 206716307161204))) (node (node (lf 1187981) (lf 100066027552796) (lf 1187981) (lf 1187981)) (node (lf 101717107859607) (lf 8265123229802647207990) (lf 101717107859607) (lf 101717107859607)) (node (lf 105784551419033653416149022) (lf 1130496974353940492) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (lf 3227925)) (node (node (lf 14563844233) (lf 8855446047466539712540) (lf 14563844233) (lf 14563844233)) (node (lf 55531042054213) (lf 1117015860944044090) (lf 55531042054213) (lf 55531042054213)) (node (lf 1108016365720846502) (lf 118759604789336) (lf 1108016365720846502) (lf 1108016365720846502)) (lf 3178841)) (node (node (lf 3422871587) (lf 1008926169741606952) (lf 3422871587) (lf 3422871587)) (node (lf 7449731147) (lf 8855401035659521736776) (lf 7449731147) (lf 7449731147)) (node (lf 131407411994799) (lf 7969660049559096819724) (lf 131407411994799) (lf 131407411994799)) (lf 981870490002604060))) (node (node (node (lf 13490069641) (lf 1035944471588290644) (lf 13490069641) (lf 13490069641)) (node (lf 909359) (lf 900819985864540214) (lf 909359) (lf 909359)) (node (lf 136904298930377) (lf 8634103164865969160278) (lf 136904298930377) (lf 136904298930377)) (node (lf 761917) (lf 1044953872617635888) (lf 761917) (lf 761917))) (node (node (lf 12013723795) (lf 1053928081825677340) (lf 12013723795) (lf 12013723795)) (node (lf 16711688377) (lf 900825483422728250) (lf 16711688377) (lf 16711688377)) (node (lf 17248821471) (lf 1130534358286712852) (lf 17248821471) (lf 17248821471)) (lf 3408169)) (node (node (lf 120407194820755) (lf 1035922479140667432) (lf 120407194820755) (lf 120407194820755)) (node (lf 56630687899719) (lf 8855337980866691924032) (lf 56630687899719) (lf 56630687899719)) (node (lf 1925227) (lf 1130534361910591562) (lf 1925227) (lf 1925227)) (lf 3539301)) (node (node (lf 1876141) (lf 8264961094718503436332) (lf 1876141) (lf 1876141)) (node (lf 5839167571) (lf 9150639012831959007304) (lf 5839167571) (lf 5839167571)) (node (lf 141303419363505) (lf 972854491232124940) (lf 141303419363505) (lf 141303419363505)) (lf 1026915279751708683)))) (node (node (node (node (lf 1106053) (lf 1138746) (lf 1106053) (lf 1106053)) (node (lf 162730942472230) (lf 7822284272944942678060) (lf 162730942472230) (lf 162730942472230)) (node (lf 119311307415701) (lf 131956025983066) (lf 119311307415701) (lf 119311307415701)) (node (lf 2056371) (lf 882806692101259286) (lf 2056371) (lf 2056371))) (node (node (lf 774704907479523466) (lf 1117015861950873696) (lf 774704907479523466) (lf 774704907479523466)) (node (lf 106114751783085) (lf 9150449851752004452406) (lf 106114751783085) (lf 106114751783085)) (node (lf 120410684874907) (lf 9150666049822886068324) (lf 120410684874907) (lf 120410684874907)) (node (lf 3162371) (lf 8191327254005001420868) (lf 3162371) (lf 3162371))) (node (node (lf 1745045) (lf 117658213859356) (lf 1745045) (lf 1745045)) (node (lf 3959873583) (lf 1117002666804314170) (lf 3959873583) (lf 3959873583)) (node (lf 1603345246266892386) (lf 138004279803930) (lf 1603345246266892386) (lf 1603345246266892386)) (lf 3522881)) (node (node (lf 253979) (lf 963875879145439272) (lf 253979) (lf 253979)) (node (lf 128107668906121) (lf 8412697187890150195264) (lf 128107668906121) (lf 128107668906121)) (node (lf 9224444022773874507946) (lf 828759097586614280) (lf 9224444022773874507946) (lf 9224444022773874507946)) (lf 3506547))) (node (node (node (lf 1409359877) (lf 954873081225707592) (lf 1409359877) (lf 1409359877)) (node (lf 1053936882281627786) (lf 9150485875051465343020) (lf 1053936882281627786) (lf 1053936882281627786)) (node (lf 9076798002144061571222) (lf 136355548954736) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 7986798679) (lf 909828290133966874) (lf 7986798679) (lf 7986798679))) (node (node (lf 1433759) (lf 7822194192156302082076) (lf 1433759) (lf 1433759)) (node (lf 12282388627) (lf 128655075131446) (lf 12282388627) (lf 12282388627)) (node (lf 15101305045) (lf 1130500272620437512) (lf 15101305045) (lf 15101305045)) (lf 3195149)) (node (node (lf 1237141) (lf 8265105201110486532124) (lf 1237141) (lf 1237141)) (node (lf 5033730115) (lf 1117009263874179130) (lf 5033730115) (lf 5033730115)) (node (lf 13208400242012120989734) (lf 1130525563669954602) (lf 13208400242012120989734) (lf 13208400242012120989734)) (lf 3342667)) (node (node (lf 15101075615) (lf 15704342568) (lf 15101075615) (lf 15101075615)) (node (lf 981897982089117834) (lf 136352864600136) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 62129856929895) (lf 1044953869933281288) (lf 62129856929895) (lf 62129856929895)) (lf 3506557))) (node (node (node (lf 73735) (lf 15435874315) (lf 73735) (lf 73735)) (node (lf 15906218125) (lf 8855392013067104190508) (lf 15906218125) (lf 15906218125)) (node (lf 14564384981) (lf 9150611997831264501844) (lf 14564384981) (lf 14564384981)) (node (lf 141303956185305) (lf 1044953871946547238) (lf 141303956185305) (lf 141303956185305))) (node (node (lf 1450129) (lf 8412535038512355262492) (lf 1450129) (lf 1450129)) (node (lf 1107986675685277862) (lf 8855419040162426601526) (lf 1107986675685277862) (lf 1107986675685277862)) (node (lf 1008928926708973774) (lf 1130514566540247052) (lf 1008928926708973774) (lf 1008928926708973774)) (lf 3277079)) (node (node (lf 1777849) (lf 9150611967044938924060) (lf 1777849) (lf 1777849)) (node (lf 125907571876035) (lf 1053968763756265530) (lf 125907571876035) (lf 125907571876035)) (node (lf 136905372803303) (lf 130854232694894) (lf 136905372803303) (lf 136905372803303)) (lf 3162463)) (node (node (lf 1400995) (lf 1080987063388209192) (lf 1400995) (lf 1400995)) (node (lf 14966972619) (lf 8412724213885960978504) (lf 14966972619) (lf 14966972619)) (node (lf 1080995317913600174) (lf 6493929530858903093260) (lf 1080995317913600174) (lf 1080995317913600174)) (lf 105557411561479))) (node (node (node (lf 221195) (lf 981902375571374166) (lf 221195) (lf 221195)) (node (lf 11745452199) (lf 981884780365168694) (lf 11745452199) (lf 11745452199)) (node (lf 9150593986187843240136) (lf 9150666042126304673878) (lf 9150593986187843240136) (lf 9150593986187843240136)) (node (lf 2056413) (lf 127556503666756) (lf 2056413) (lf 2056413))) (node (node (lf 7748434236364146507923) (lf 7822284264148849655836) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 4094124075) (lf 981890277923356730) (lf 4094124075) (lf 4094124075)) (node (lf 6913040483) (lf 1130500273559961622) (lf 6913040483) (lf 6913040483)) (lf 3260715)) (node (node (lf 981870491076804746) (lf 900819985864507432) (lf 981870491076804746) (lf 981870491076804746)) (node (lf 98531217821735768226848774) (lf 119859653066816) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 61030076801099) (lf 5460866824533992112136) (lf 61030076801099) (lf 61030076801099)) (lf 3359083)) (node (node (lf 30239321546787) (lf 8855256905078282829868) (lf 30239321546787) (lf 30239321546787)) (node (lf 14698586323) (lf 125358553464916) (lf 14698586323) (lf 14698586323)) (node (lf 9445818464107210014896) (lf 8781325800401094754324) (lf 9445818464107210014896) (lf 9445818464107210014896)) (lf 900819990092513334))))) (node (node (node (node (node (lf 90117) (lf 1008906381149601846) (lf 90117) (lf 90117)) (node (lf 88859811084653856798556166) (lf 954857684640153644) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 14430134419) (lf 119861129461846) (lf 14430134419) (lf 14430134419)) (node (lf 974947) (lf 1071957876316946452) (lf 974947) (lf 974947))) (node (node (lf 1400971) (lf 1035945571099918422) (lf 1400971) (lf 1400971)) (node (lf 35737416622121) (lf 1080963973643714614) (lf 35737416622121) (lf 35737416622121)) (node (lf 52232909840411) (lf 9150612001129799385178) (lf 52232909840411) (lf 52232909840411)) (node (lf 974959) (lf 130854232637510) (lf 974959) (lf 974959))) (node (node (lf 10182981046450943836164) (lf 8486367050803601473564) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 11584825526706189451290) (lf 1080969471201902650) (lf 11584825526706189451290) (lf 11584825526706189451290)) (node (lf 15504023779) (lf 138004279771158) (lf 15504023779) (lf 15504023779)) (lf 3178801)) (node (node (lf 10478164998020038606868) (lf 105557411708968) (lf 10478164998020038606868) (lf 10478164998020038606868)) (node (lf 40136939708425) (lf 131954281152576) (lf 40136939708425) (lf 40136939708425)) (node (lf 13355938164705535279146) (lf 666607516339306504) (lf 13355938164705535279146) (lf 13355938164705535279146)) (lf 3244399))) (node (node (node (lf 1204359) (lf 119856096297018) (lf 1204359) (lf 1204359)) (node (lf 58827831877675) (lf 8486367059599694495788) (lf 58827831877675) (lf 58827831877675)) (node (lf 990910679573102740) (lf 131956428636256) (lf 990910679573102740) (lf 990910679573102740)) (node (lf 991349) (lf 1071957876451164182) (lf 991349) (lf 991349))) (node (node (lf 1187979) (lf 774704900767809564) (lf 1187979) (lf 1187979)) (node (lf 864788446912544912) (lf 8412616117599299239990) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 9224371956382669815962) (lf 138000118751274) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 3318163) (lf 1044953874362466378) (lf 3318163) (lf 3318163))) (node (node (lf 1237015) (lf 128653330300956) (lf 1237015) (lf 1237015)) (node (lf 11732417493144888000542) (lf 15301640250) (lf 11732417493144888000542) (lf 11732417493144888000542)) (node (lf 15369789637) (lf 138001058676774) (lf 15369789637) (lf 15369789637)) (lf 3342661)) (node (node (lf 1302683) (lf 1053947873035026472) (lf 1302683) (lf 1302683)) (node (lf 1663051) (lf 9150593972437638709312) (lf 1663051) (lf 1663051)) (node (lf 7584194661) (lf 999900281473581064) (lf 7584194661) (lf 7584194661)) (lf 3449251))) (node (node (node (lf 9463472261) (lf 1053952271081603079) (lf 9463472261) (lf 9463472261)) (node (lf 59926672416811) (lf 125355869110316) (lf 59926672416811) (lf 59926672416811)) (node (lf 53332287348821) (lf 8855401042256591503444) (lf 53332287348821) (lf 53332287348821)) (node (lf 16712130743) (lf 1044928583178731558) (lf 16712130743) (lf 16712130743))) (node (node (lf 1140957193) (lf 8486276978811053899804) (lf 1140957193) (lf 1140957193)) (node (lf 1499191) (lf 8486457137089800208438) (lf 1499191) (lf 1499191)) (node (lf 53332690034775) (lf 1130522262853320712) (lf 53332690034775) (lf 53332690034775)) (lf 3211535)) (node (node (lf 1777815) (lf 8486484144393913319452) (lf 1777815) (lf 1777815)) (node (lf 14161584323) (lf 1008926169741606970) (lf 14161584323) (lf 14161584323)) (node (lf 135805324288167) (lf 138000521019440) (lf 135805324288167) (lf 135805324288167)) (lf 3375445)) (node (node (lf 15101075613) (lf 1008922871206674472) (lf 15101075613) (lf 15101075613)) (node (lf 1695823) (lf 8855392028460266979400) (lf 1695823) (lf 1695823)) (node (lf 7449927759) (lf 6124985642184786214924) (lf 7449927759) (lf 7449927759)) (lf 3441023))) (node (node (node (lf 1237127) (lf 16644137080) (lf 1237127) (lf 1237127)) (node (lf 401455) (lf 9150548925446248644652) (lf 401455) (lf 401455)) (node (lf 14564384969) (lf 8412697199984778100822) (lf 14564384969) (lf 14564384969)) (node (lf 1121531562716496056) (lf 1044957170749915178) (lf 1121531562716496056) (lf 1121531562716496056))) (node (node (lf 3422773267) (lf 10469457948) (lf 3422773267) (lf 3422773267)) (node (lf 12953526455) (lf 9150593966940080570422) (lf 12953526455) (lf 12953526455)) (node (lf 1004422578034032798) (lf 1130488178797658132) (lf 1004422578034032798) (lf 1004422578034032798)) (lf 3244315)) (node (node (lf 50031738740763) (lf 900814488306286632) (lf 50031738740763) (lf 50031738740763)) (node (lf 125908377182341) (lf 7822320312737077985344) (lf 125908377182341) (lf 125908377182341)) (node (lf 136904835899593) (lf 138002265882694) (lf 136904835899593) (lf 136904835899593)) (lf 3490145)) (node (node (lf 15235080355) (lf 819749694074175532) (lf 15235080355) (lf 15235080355)) (node (lf 6510157841) (lf 8486529204579442917448) (lf 6510157841) (lf 6510157841)) (node (lf 62129856946225) (lf 7969741114352389636108) (lf 62129856946225) (lf 62129856946225)) (lf 125351036780555)))) (node (node (node (node (lf 155659) (lf 1053942375476805643) (lf 155659) (lf 155659)) (node (lf 127005875298467) (lf 1026915279751823404) (lf 127005875298467) (lf 127005875298467)) (node (lf 1744981) (lf 128657222615126) (lf 1744981) (lf 1744981)) (node (lf 13651122103079349665842) (lf 828747003898052630) (lf 13651122103079349665842) (lf 13651122103079349665842))) (node (node (lf 9887580933094851559428) (lf 1117010364661170262) (lf 9887580933094851559428) (lf 9887580933094851559428)) (node (lf 62126769446957) (lf 7896071254737473241142) (lf 62126769446957) (lf 62126769446957)) (node (lf 12765570287955624935450) (lf 8855464099248444571744) (lf 12765570287955624935450) (lf 12765570287955624935450)) (node (lf 17249018097) (lf 127557845844056) (lf 17249018097) (lf 17249018097))) (node (node (lf 10537312403) (lf 7822320292945868685340) (lf 10537312403) (lf 10537312403)) (node (lf 4362575917) (lf 963880277192015930) (lf 4362575917) (lf 4362575917)) (node (lf 15772475619) (lf 1130500273828397082) (lf 15772475619) (lf 15772475619)) (lf 3440955)) (node (node (lf 10537361549) (lf 119852807700520) (lf 10537361549) (lf 10537361549)) (node (lf 5973286981) (lf 8265096213702441074752) (lf 5973286981) (lf 5973286981)) (node (lf 131407411962027) (lf 675614715594063880) (lf 131407411962027) (lf 131407411962027)) (lf 3408241))) (node (node (node (lf 1335435) (lf 136348502523962) (lf 1335435) (lf 1335435)) (node (lf 90068884532267569981440010) (lf 109962706092076) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 48934106488855) (lf 131956697071716) (lf 48934106488855) (lf 48934106488855)) (node (lf 991351) (lf 8191327228716233981974) (lf 991351) (lf 991351))) (node (node (lf 1695889) (lf 963856087935942684) (lf 1695889) (lf 1695889)) (node (lf 1080969475564863632) (lf 9150485880549023481910) (lf 1080969475564863632) (lf 1080969475564863632)) (node (lf 6241869853) (lf 138003608412254) (lf 6241869853) (lf 6241869853)) (lf 3178761)) (node (node (lf 12282159251) (lf 8043735265026314502172) (lf 12282159251) (lf 12282159251)) (node (lf 12953526449) (lf 16643981370) (lf 12953526449) (lf 12953526449)) (node (lf 1062977070778040516) (lf 1130525563401519142) (lf 1062977070778040516) (lf 1062977070778040516)) (lf 3260743)) (node (node (lf 14966579355) (lf 963880277192015912) (lf 14966579355) (lf 14966579355)) (node (lf 12175328513094792527882) (lf 9150666030031676768320) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 16175177963) (lf 7969876220142187741192) (lf 16175177963) (lf 16175177963)) (lf 3187075))) (node (node (node (lf 10000375941) (lf 14228185172) (lf 10000375941) (lf 10000375941)) (node (lf 11068532859376786292748) (lf 136350985551916) (lf 11068532859376786292748) (lf 11068532859376786292748)) (node (lf 66526963769431) (lf 8855419056655101018196) (lf 66526963769431) (lf 66526963769431)) (node (lf 1117028512710705334) (lf 909828290939273254) (lf 1117028512710705334) (lf 1117028512710705334))) (node (node (lf 139273) (lf 819740897981153308) (lf 139273) (lf 139273)) (node (lf 7986405415) (lf 8634040096878999814198) (lf 7986405415) (lf 7986405415)) (node (lf 6510338127) (lf 1130484879725854732) (lf 6510338127) (lf 6510338127)) (lf 3326223)) (node (node (lf 1220745) (lf 8412724189696705167388) (lf 1220745) (lf 1220745)) (node (lf 1017928978064244931) (lf 1080983764853276730) (lf 1017928978064244931) (lf 1017928978064244931)) (node (lf 1071984270166999206) (lf 1130534360165761072) (lf 1071984270166999206) (lf 1071984270166999206)) (lf 3490133)) (node (node (lf 1008911880251736208) (lf 1008923970718318632) (lf 1008911880251736208) (lf 1008911880251736208)) (node (lf 909391) (lf 8412679177889687191624) (lf 909391) (lf 909391)) (node (lf 132507192090799) (lf 7231790286609372577804) (lf 132507192090799) (lf 132507192090799)) (lf 109960223064075))) (node (node (node (lf 9740205138888510980100) (lf 1008922874092453972) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 7449468971) (lf 8634112148975479734316) (lf 7449468971) (lf 7449468971)) (node (lf 136903762026697) (lf 8634085150467459645526) (lf 136903762026697) (lf 136903762026697)) (node (lf 958525) (lf 127555698294832) (lf 958525) (lf 958525))) (node (node (lf 12013707411) (lf 1008892084880883740) (lf 12013707411) (lf 12013707411)) (node (lf 136902151184567) (lf 8634112154473037873206) (lf 136902151184567) (lf 136902151184567)) (node (lf 1585320401457348696) (lf 137998641971220) (lf 1585320401457348696) (lf 1585320401457348696)) (lf 3227943)) (node (node (lf 85232590957989897410068490) (lf 981879282806915112) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 8412670170696942895236) (lf 8412616123096857378880) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 1117020816129425608) (lf 138004682096710) (lf 1117020816129425608) (lf 1117020816129425608)) (lf 3424613)) (node (node (lf 15369347235) (lf 7822239236948668891180) (lf 15369347235) (lf 15369347235)) (node (lf 1513271053890732048) (lf 8855473093253559795784) (lf 1513271053890732048) (lf 1513271053890732048)) (node (lf 132507192107185) (lf 909828289194442764) (lf 132507192107185) (lf 132507192107185)) (lf 94567328596012)))) (node (node (node (node (lf 548883) (lf 109960491499578) (lf 548883) (lf 548883)) (node (lf 1035927981531652230) (lf 1116987273641410604) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 102762974726248130400632852) (lf 125358956118106) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 2023603) (lf 828759098526138390) (lf 2023603) (lf 2023603))) (node (node (lf 6346382602072256233604) (lf 1026943867054456843) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 91882494582086001678942224) (lf 8486367065097252634678) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (node (lf 121510733373595) (lf 8855491120846208843872) (lf 121510733373595) (lf 121510733373595)) (node (lf 17248952513) (lf 130857454469230) (lf 17248952513) (lf 17248952513))) (node (node (lf 14295474325) (lf 8633977032190565351452) (lf 14295474325) (lf 14295474325)) (node (lf 532539) (lf 1035937872303685690) (lf 532539) (lf 532539)) (node (lf 15772442787) (lf 1130514567479771162) (lf 15772442787) (lf 15772442787)) (lf 3350935)) (node (node (lf 990878240020267148) (lf 136347495383080) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 128107668906181) (lf 8412679173491640680512) (lf 128107668906181) (lf 128107668906181)) (node (lf 9224444023324234498218) (lf 828753600028393480) (lf 9224444023324234498218) (lf 9224444023324234498218)) (lf 3359091))) (node (node (node (lf 1597603) (lf 12885426187) (lf 1597603) (lf 1597603)) (node (lf 783720904639398026) (lf 8412616112101741101100) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 122610110881943) (lf 136354877866086) (lf 122610110881943) (lf 122610110881943)) (node (lf 974951) (lf 828753601236353050) (lf 974951) (lf 974951))) (node (node (lf 1302663) (lf 774704901707366428) (lf 1302663) (lf 1302663)) (node (lf 1466531) (lf 123157516910646) (lf 1466531) (lf 1466531)) (node (lf 15101305051) (lf 1130488177992351752) (lf 15101305051) (lf 15101305051)) (lf 3293449)) (node (node (lf 14429905047) (lf 8634031075386093895708) (lf 14429905047) (lf 14429905047)) (node (lf 140750441873584) (lf 1026937269984591930) (lf 140750441873584) (lf 140750441873584)) (node (lf 13208400242012121219142) (lf 138000118366250) (lf 13208400242012121219142) (lf 13208400242012121219142)) (lf 3195211)) (node (node (lf 15100797085) (lf 14630469672) (lf 15100797085) (lf 15100797085)) (node (lf 129206509461699) (lf 123158724870216) (lf 129206509461699) (lf 129206509461699)) (node (lf 16175177901) (lf 999873890375745544) (lf 16175177901) (lf 16175177901)) (lf 3416479))) (node (node (node (lf 13221666949) (lf 15033491552) (lf 13221666949) (lf 13221666949)) (node (lf 11611234445) (lf 8412670155297269645356) (lf 11611234445) (lf 11611234445)) (node (lf 66526426865737) (lf 9150593983432754987092) (lf 66526426865737) (lf 66526426865737)) (node (lf 1693419988264583256) (lf 1071957877524906022) (lf 1693419988264583256) (lf 1693419988264583256))) (node (node (lf 11879456909) (lf 7822239228152575868956) (lf 11879456909) (lf 11879456909)) (node (lf 135802102669479) (lf 8412697182392592056374) (lf 135802102669479) (lf 135802102669479)) (node (lf 123710025195735) (lf 1130500272888872972) (lf 123710025195735) (lf 123710025195735)) (lf 3162391)) (node (node (lf 14564139157) (lf 8486529180390187106332) (lf 14564139157) (lf 14564139157)) (node (lf 11953868501719538221060) (lf 1035953265466703930) (lf 11953868501719538221060) (lf 11953868501719538221060)) (node (lf 132506789404901) (lf 138003608961118) (lf 132506789404901) (lf 132506789404901)) (lf 3359067)) (node (node (lf 6644097059) (lf 1080983764853276712) (lf 6644097059) (lf 6644097059)) (node (lf 6375989319) (lf 9150548940839411433544) (lf 6375989319) (lf 6375989319)) (node (lf 1080995317913796814) (lf 8191020978444014092300) (lf 1080995317913796814) (lf 1080995317913796814)) (lf 1026906483658555403))) (node (node (node (lf 900799099506311300) (lf 1080980467862077524) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 11879702699) (lf 12214288438) (lf 11879702699) (lf 11879702699)) (node (lf 15101272265) (lf 9150611998930776129622) (lf 15101272265) (lf 15101272265)) (node (lf 1711431637323710524) (lf 1071984266475061296) (lf 1711431637323710524) (lf 1711431637323710524))) (node (node (lf 14161207443) (lf 1080949679992553500) (lf 14161207443) (lf 14161207443)) (node (lf 2039993) (lf 12885426234) (lf 2039993) (lf 2039993)) (node (lf 15101305049) (lf 1130488178931875862) (lf 15101305049) (lf 15101305049)) (lf 3457321)) (node (node (lf 711654513434574986) (lf 1116987273641295912) (lf 711654513434574986) (lf 711654513434574986)) (node (lf 56630687883331) (lf 9150485886046581620800) (lf 56630687883331) (lf 56630687883331)) (node (lf 61030211084363) (lf 1130525566756962392) (lf 61030211084363) (lf 61030211084363)) (lf 3359079)) (node (node (lf 1876101) (lf 8412535047308448284716) (lf 1876101) (lf 1876101)) (node (lf 6107603027) (lf 117661971955796) (lf 6107603027) (lf 6107603027)) (node (lf 132507057856689) (lf 1044953870201716748) (lf 132507057856689) (lf 132507057856689)) (lf 1053936877918584843)))) (node (node (node (node (lf 1138821) (lf 116557292929082) (lf 1138821) (lf 1138821)) (node (lf 162730472685576) (lf 7896071249239915102252) (lf 162730472685576) (lf 162730472685576)) (node (lf 990910679573217476) (lf 136354072559706) (lf 990910679573217476) (lf 990910679573217476)) (node (lf 1859795) (lf 101165136658454) (lf 1859795) (lf 1859795))) (node (node (lf 774704907278172292) (lf 1117015862219309152) (lf 774704907278172292) (lf 774704907278172292)) (node (lf 132504104607919) (lf 109963377180726) (lf 132504104607919) (lf 132504104607919)) (node (lf 9224371956933029675210) (lf 9150639029324633423974) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 3187075) (lf 1044953873959813188) (lf 3187075) (lf 3187075))) (node (node (lf 10537312389) (lf 119857237147676) (lf 10537312389) (lf 10537312389)) (node (lf 483383) (lf 14227767354) (lf 483383) (lf 483383)) (node (lf 1603340847750594628) (lf 1130534358689366042) (lf 1603340847750594628) (lf 1603340847750594628)) (lf 3547567)) (node (node (lf 6375596059) (lf 981890277923356712) (lf 6375596059) (lf 6375596059)) (node (lf 127557845983428) (lf 8486484164185122619456) (lf 127557845983428) (lf 127557845983428)) (node (lf 1941613) (lf 7969786148149640167432) (lf 1941613) (lf 1941613)) (lf 3252619))) (node (node (node (lf 4630585349) (lf 963880280480464968) (lf 4630585349) (lf 4630585349)) (node (lf 1053937981793255562) (lf 116559775957036) (lf 1053937981793255562) (lf 1053937981793255562)) (node (lf 1108004270019068054) (lf 8265105231896812109908) (lf 1108004270019068054) (lf 1108004270019068054)) (node (lf 7986798647) (lf 999900282681540634) (lf 7986798647) (lf 7986798647))) (node (node (lf 1695903) (lf 7895981168451274506268) (lf 1695903) (lf 1695903)) (node (lf 1515699) (lf 131953610063926) (lf 1515699) (lf 1515699)) (node (lf 15101304989) (lf 138001058430984) (lf 15101304989) (lf 15101304989)) (lf 3244301)) (node (node (lf 10134659209) (lf 8412679153700431380508) (lf 10134659209) (lf 10134659209)) (node (lf 5033746499) (lf 981902372551442490) (lf 5033746499) (lf 5033746499)) (node (lf 131407277777123) (lf 138004279935018) (lf 131407277777123) (lf 131407277777123)) (lf 3178833)) (node (node (lf 1286289) (lf 16107044904) (lf 1286289) (lf 1286289)) (node (lf 1053955576127045770) (lf 7896161336625625464904) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 7584211051) (lf 8781623031379431981064) (lf 7584211051) (lf 7584211051)) (lf 3539325))) (node (node (node (lf 188423) (lf 15704612970) (lf 188423) (lf 188423)) (node (lf 1062946280693907596) (lf 9150539918246993887276) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 123709622509769) (lf 8855473099850629562452) (lf 123709622509769) (lf 123709622509769)) (node (lf 136904835801273) (lf 999900283755282474) (lf 136904835801273) (lf 136904835801273))) (node (node (lf 1204243) (lf 8486322014807327686684) (lf 1204243) (lf 1204243)) (node (lf 1107986675685277846) (lf 9150566945342316298294) (lf 1107986675685277846) (lf 1107986675685277846)) (node (lf 8265145767599913156766) (lf 1130522263121756172) (lf 8265145767599913156766) (lf 8265145767599913156766)) (lf 3293463)) (node (node (lf 14564139145) (lf 8855473069064303984668) (lf 14564139145) (lf 14564139145)) (node (lf 125908377182403) (lf 1080990361923141690) (lf 125908377182403) (lf 125908377182403)) (node (lf 132506789404873) (lf 138004682702958) (lf 132506789404873) (lf 132506789404873)) (lf 3318163)) (node (node (lf 1466531) (lf 1117015860944044072) (lf 1466531) (lf 1466531)) (node (lf 16040714443) (lf 8486511190180933402696) (lf 16040714443) (lf 16040714443)) (node (lf 1080995317645164718) (lf 828744804203675660) (lf 1080995317645164718) (lf 1080995317645164718)) (lf 109960223064104))) (node (node (node (lf 352267) (lf 1008923973335646294) (lf 352267) (lf 352267)) (node (lf 16040452267) (lf 1008906378532044854) (lf 16040452267) (lf 16040452267)) (node (lf 1794139) (lf 8412724223781565628506) (lf 1794139) (lf 1794139)) (node (lf 2105581) (lf 1071964475802632260) (lf 2105581) (lf 2105581))) (node (node (lf 1220629) (lf 7896071240443822080028) (lf 1220629) (lf 1220629)) (node (lf 4094124059) (lf 1008911876090232890) (lf 4094124059) (lf 4094124059)) (node (lf 7181475939) (lf 138001058545686) (lf 7181475939) (lf 7181475939)) (lf 3309867)) (node (node (lf 981871590588432522) (lf 12214255656) (lf 981871590588432522) (lf 981871590588432522)) (node (lf 98531217821735768159698950) (lf 123158187999296) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 61030076604459) (lf 630578719320277000) (lf 61030076604459) (lf 61030076604459)) (lf 3391851)) (node (node (lf 56628003282983) (lf 9150404810258172526636) (lf 56628003282983) (lf 56628003282983)) (node (lf 14295916739) (lf 126458065109076) (lf 14295916739) (lf 14295916739)) (node (lf 1085498367919587504) (lf 828753600833699860) (lf 1085498367919587504) (lf 1085498367919587504)) (lf 12214255627))))) (node (node (node (node (node (lf 155653) (lf 1026920777309929483) (lf 155653) (lf 155653)) (node (lf 88859811120685952419553286) (lf 963864884029112364) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 14698569923) (lf 123159664394326) (lf 14698569923) (lf 14698569923)) (node (lf 974931) (lf 882786895523250196) (lf 974931) (lf 974931))) (node (node (lf 1663115) (lf 1035945568885194763) (lf 1663115) (lf 1663115)) (node (lf 62125695688745) (lf 1116992771199549494) (lf 62125695688745) (lf 62125695688745)) (node (lf 50033349713947) (lf 8855473103149164445786) (lf 50033349713947) (lf 50033349713947)) (node (lf 974943) (lf 999910180299456586) (lf 974943) (lf 974943))) (node (node (lf 1243039678052057092) (lf 8633941003393546321948) (lf 1243039678052057092) (lf 1243039678052057092)) (node (lf 4362575931) (lf 1116998268757737530) (lf 4362575931) (lf 4362575931)) (node (lf 15772459235) (lf 1130534358420930582) (lf 15772459235) (lf 15772459235)) (lf 3309873)) (node (node (lf 85837127663780156267462668) (lf 109955995090984) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 5973286983) (lf 136352327729216) (lf 5973286983) (lf 5973286983)) (node (lf 13355938164155175485482) (lf 7969660047360073564168) (lf 13355938164155175485482) (lf 13355938164155175485482)) (lf 3285391))) (node (node (node (lf 1335431) (lf 125351036928011) (lf 1335431) (lf 1335431)) (node (lf 90067113590792198824411146) (lf 8633941012189639344172) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 1761367) (lf 136354475212896) (lf 1761367) (lf 1761367)) (node (lf 958565) (lf 1044942875756363798) (lf 958565) (lf 958565))) (node (node (lf 1187975) (lf 85765799608348) (lf 1187975) (lf 1187975)) (node (lf 1080969475564880044) (lf 8486403093894271664182) (lf 1080969475564880044) (lf 1080969475564880044)) (node (lf 1810525) (lf 16845832309) (lf 1810525) (lf 1810525)) (node (lf 3350935) (lf 1044957172897398858) (lf 3350935) (lf 3350935))) (node (node (lf 10256632915856606773254) (lf 131951865233436) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 1581121) (lf 15435874362) (lf 1581121) (lf 1581121)) (node (lf 15906709733) (lf 137999849930790) (lf 15906709733) (lf 15906709733)) (lf 3162439)) (node (node (lf 1302679) (lf 1116998268757737512) (lf 1302679) (lf 1302679)) (node (lf 58829979639883) (lf 8855464081656258527296) (lf 58829979639883) (lf 58829979639883)) (node (lf 7584194605) (lf 127555697967112) (lf 7584194605) (lf 7584194605)) (lf 3473785))) (node (node (node (lf 10000343173) (lf 1053952271081603083) (lf 10000343173) (lf 10000343173)) (node (lf 33538393350157) (lf 126455380754476) (lf 33538393350157) (lf 33538393350157)) (node (lf 48934106603593) (lf 9150548947436481200212) (lf 48934106603593) (lf 48934106603593)) (node (lf 16577781975) (lf 828759099599880230) (lf 16577781975) (lf 16577781975))) (node (node (lf 3288473613) (lf 8633850931400998748188) (lf 3288473613) (lf 3288473613)) (node (lf 3691405351) (lf 9150539923744552026166) (lf 3691405351) (lf 3691405351)) (node (lf 6510338139) (lf 1130525561388253192) (lf 6510338139) (lf 6510338139)) (lf 3244303)) (node (node (lf 12416376969) (lf 8634058096983858167836) (lf 12416376969) (lf 12416376969)) (node (lf 15235326147) (lf 1026940568519524410) (lf 15235326147) (lf 15235326147)) (node (lf 135805726941351) (lf 1130514568956166192) (lf 135805726941351) (lf 135805726941351)) (lf 3391829)) (node (node (lf 1581201) (lf 1026937269984591912) (lf 1581201) (lf 1581201)) (node (lf 647243) (lf 9150539933640156676168) (lf 647243) (lf 647243)) (node (lf 110620845065368920025317422) (lf 6272559594774731063308) (lf 110620845065368920025317422) (lf 110620845065368920025317422)) (lf 3506559))) (node (node (node (lf 1368199) (lf 963886877550231636) (lf 1368199) (lf 1368199)) (node (lf 7449485359) (lf 8855419034664868462636) (lf 7449485359) (lf 7449485359)) (node (lf 16711885015) (lf 8634058128869695373398) (lf 16711885015) (lf 16711885015)) (node (lf 1153058409375531192) (lf 101166881488944) (lf 1153058409375531192) (lf 1153058409375531192))) (node (node (lf 5570256915) (lf 954848888547131420) (lf 5570256915) (lf 5570256915)) (node (lf 1515703) (lf 8634103147273783115830) (lf 1515703) (lf 1515703)) (node (lf 1843297) (lf 1130494775867523092) (lf 1843297) (lf 1843297)) (lf 3391773)) (node (node (lf 85231410240267290920763402) (lf 11543085096) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 1026937276696404162) (lf 7896107289032050409536) (lf 1026937276696404162) (lf 1026937276696404162)) (node (lf 136905372803273) (lf 138003205521478) (lf 136905372803273) (lf 136905372803273)) (lf 3514795)) (node (node (lf 12013887651) (lf 7084369473998944649260) (lf 12013887651) (lf 12013887651)) (node (lf 7584096273) (lf 8634103157169387765832) (lf 7584096273) (lf 7584096273)) (node (lf 7584210993) (lf 828755799320117260) (lf 7584210993) (lf 7584210993)) (lf 131950455947304)))) (node (node (node (node (lf 286731) (lf 1053942377691824182) (lf 286731) (lf 286731)) (node (lf 819750800901554310) (lf 1035922479140782124) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 51132995625029) (lf 131955757547606) (lf 51132995625029) (lf 51132995625029)) (node (lf 2056439) (lf 8781343815899115896854) (lf 2056439) (lf 2056439))) (node (node (lf 9887652990688889487364) (lf 1026940568519524363) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 62126769446953) (lf 8043645207327418089526) (lf 62126769446953) (lf 62126769446953)) (node (lf 12765570287405265141786) (lf 9150612004428334268512) (lf 12765570287405265141786) (lf 12765570287405265141786)) (node (lf 17249018081) (lf 1071975470918910040) (lf 17249018081) (lf 17249018081))) (node (node (lf 117108525670547) (lf 7896107269240841109532) (lf 117108525670547) (lf 117108525670547)) (node (lf 4362575901) (lf 981894675969933370) (lf 4362575901) (lf 4362575901)) (node (lf 15504007363) (lf 138001058578458) (lf 15504007363) (lf 15504007363)) (lf 3244351)) (node (node (lf 86322065875085) (lf 123151745237032) (lf 86322065875085) (lf 86322065875085)) (node (lf 4899512329) (lf 8412670166292385923136) (lf 4899512329) (lf 4899512329)) (node (lf 131407411765419) (lf 1044917586049024008) (lf 131407411765419) (lf 131407411765419)) (lf 3441009))) (node (node (node (lf 1597579) (lf 900825487650652224) (lf 1597579) (lf 1597579)) (node (lf 129204361732267) (lf 7822320301741961707564) (lf 129204361732267) (lf 129204361732267)) (node (lf 52232641372183) (lf 136354743648356) (lf 52232641372183) (lf 52232641372183)) (node (lf 8121147495) (lf 1044953870872805398) (lf 8121147495) (lf 8121147495))) (node (node (lf 1302667) (lf 981870486713860124) (lf 1302667) (lf 1302667)) (node (lf 1466419) (lf 116560447045686) (lf 1466419) (lf 1466419)) (node (lf 6510321749) (lf 1130480481410842632) (lf 6510321749) (lf 6510321749)) (lf 3211529)) (node (node (lf 14429642899) (lf 8265096193911231774748) (lf 14429642899) (lf 14429642899)) (node (lf 141300197695665) (lf 963886874261880890) (lf 141300197695665) (lf 141300197695665)) (node (lf 1892455) (lf 1130534359494672422) (lf 1892455) (lf 1892455)) (lf 3293511)) (node (node (lf 14966579351) (lf 1053952271081603112) (lf 14966579351) (lf 14966579351)) (node (lf 12175328519692063694858) (lf 116561655005256) (lf 12175328519692063694858) (lf 12175328519692063694858)) (node (lf 15906726117) (lf 1044942874816839688) (lf 15906726117) (lf 15906726117)) (lf 3219847))) (node (node (node (lf 1155205) (lf 14362402902) (lf 1155205) (lf 1155205)) (node (lf 11068532865973856059404) (lf 7896161321232462676012) (lf 11068532865973856059404) (lf 11068532865973856059404)) (node (lf 66526426882121) (lf 8412724220483030745172) (lf 66526426882121) (lf 66526426882121)) (node (lf 2039929) (lf 972878685722574886) (lf 2039929) (lf 2039929))) (node (node (lf 401425) (lf 7084369465202851627036) (lf 401425) (lf 401425)) (node (lf 11437512780695877238806) (lf 8855401025763917086774) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 6510338079) (lf 1130485979237498892) (lf 6510338079) (lf 6510338079)) (lf 3178773)) (node (node (lf 1515669) (lf 8486511165991677591580) (lf 1515669) (lf 1515669)) (node (lf 1613893) (lf 1117012562409111610) (lf 1613893) (lf 1613893)) (node (lf 1108013067185963174) (lf 16845832262) (lf 1108013067185963174) (lf 1108013067185963174)) (lf 3359063)) (node (node (lf 1335331) (lf 1026938369496236072) (lf 1335331) (lf 1335331)) (node (lf 5302214727) (lf 8486466154184659615816) (lf 5302214727) (lf 5302214727)) (node (lf 132507192058063) (lf 666609715362562060) (lf 132507192058063) (lf 132507192058063)) (lf 900805696441352220))) (node (node (node (lf 79791760605864921497911300) (lf 1026937269984591883) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 385063) (lf 9150666019036560490540) (lf 385063) (lf 385063)) (node (lf 14564368585) (lf 8855446079352376918102) (lf 14564368585) (lf 14564368585)) (node (lf 893021) (lf 1071957878195994672) (lf 893021) (lf 893021))) (node (node (lf 14161191059) (lf 1026906483658801180) (lf 14161191059) (lf 14161191059)) (node (lf 16711622839) (lf 8855491097756464660534) (lf 16711622839) (lf 16711622839)) (node (lf 15101321437) (lf 1130514567077117972) (lf 15101321437) (lf 15101321437)) (lf 3260711)) (node (node (lf 120407194837147) (lf 1008900880973791272) (lf 120407194837147) (lf 120407194837147)) (node (lf 1026937276495052932) (lf 8486403099391829803072) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 1117024664621465800) (lf 1130525565817438282) (lf 1117024664621465800) (lf 1117024664621465800)) (lf 3457381)) (node (node (lf 1876131) (lf 7896026213243641315372) (lf 1876131) (lf 1876131)) (node (lf 12396716473472877395984) (lf 9150620998433449492552) (lf 12396716473472877395984) (lf 12396716473472877395984)) (node (lf 141303419363561) (lf 127555697999884) (lf 141303419363561) (lf 141303419363561)) (lf 11543085067)))) (node (node (node (node (lf 548899) (lf 475143) (lf 548899) (lf 548899)) (node (lf 8486322024707295297670) (lf 7379562415175108132908) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 119311307530437) (lf 126458467762266) (lf 119311307530437) (lf 119311307530437)) (node (lf 2056419) (lf 8191147084731138834454) (lf 2056419) (lf 2056419))) (node (node (lf 702640716170477700) (lf 1035951068658057312) (lf 702640716170477700) (lf 702640716170477700)) (node (lf 91882494649641645491191824) (lf 8633941017687197483062) (lf 91882494649641645491191824) (lf 91882494649641645491191824)) (node (lf 122610245066955) (lf 9150639026026098540640) (lf 122610245066955) (lf 122610245066955)) (node (lf 17248821441) (lf 972885277557702724) (lf 17248821441) (lf 17248821441))) (node (node (lf 1220741) (lf 8855337961075482624028) (lf 1220741) (lf 1220741)) (node (lf 532535) (lf 1053952271081603130) (lf 532535) (lf 532535)) (node (lf 1876069) (lf 1130522264061280282) (lf 1876069) (lf 1876069)) (lf 3408193)) (node (node (lf 1302559) (lf 900825483422728232) (lf 1302559) (lf 1302559)) (node (lf 119310502109321) (lf 8855401031261475225664) (lf 119310502109321) (lf 119310502109321)) (node (lf 9224444023324234301610) (lf 7969741112153366380552) (lf 9224444023324234301610) (lf 9224444023324234301610)) (lf 3391859))) (node (node (node (lf 7158066364012550996100) (lf 12886040640) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 8633859947400709554314) (lf 8633977040986658373676) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 1108007568621101266) (lf 131957099724906) (lf 1108007568621101266) (lf 1108007568621101266)) (node (lf 974935) (lf 828755800259641370) (lf 974935) (lf 974935))) (node (node (lf 1433735) (lf 7084324429206577840156) (lf 1433735) (lf 1433735)) (node (lf 1466515) (lf 125356540198966) (lf 1466515) (lf 1466515)) (node (lf 14832853205) (lf 1130494775062216712) (lf 14832853205) (lf 14832853205)) (lf 3326217)) (node (node (lf 118209782145171) (lf 8855392004271011168284) (lf 118209782145171) (lf 118209782145171)) (node (lf 1597507) (lf 1035944469373550650) (lf 1597507) (lf 1597507)) (node (lf 13208400242012121219110) (lf 1130514568553513002) (lf 13208400242012121219110) (lf 13208400242012121219110)) (lf 3244363)) (node (node (lf 1581215) (lf 15033172008) (lf 1581215) (lf 1581215)) (node (lf 129207314800843) (lf 126457259802696) (lf 129207314800843) (lf 129207314800843)) (node (lf 15906676909) (lf 127552476200968) (lf 15906676909) (lf 15906676909)) (lf 3441021))) (node (node (node (lf 1613957) (lf 15033524320) (lf 1613957) (lf 1613957)) (node (lf 11879686285) (lf 8486457131592242069548) (lf 11879686285) (lf 11879686285)) (node (lf 66526963769417) (lf 8634103163766457532500) (lf 66526963769417) (lf 66526963769417)) (node (lf 206716307144792) (lf 127554489466918) (lf 206716307144792) (lf 206716307144792))) (node (node (lf 1187977) (lf 7896026204447548293148) (lf 1187977) (lf 1187977)) (node (lf 135802102669463) (lf 8486484158687564480566) (lf 135802102669463) (lf 135802102669463)) (node (lf 123710025195727) (lf 1130511268005314572) (lf 123710025195727) (lf 123710025195727)) (lf 3211543)) (node (node (lf 1515657) (lf 8634103132980131954716) (lf 1515657) (lf 1515657)) (node (lf 11953940559313576148996) (lf 1080989262411497530) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 136904835916005) (lf 15570763893) (lf 136904835916005) (lf 136904835916005)) (lf 3391835)) (node (node (lf 3422904355) (lf 1026943867054456872) (lf 3422904355) (lf 3422904355)) (node (lf 7449731143) (lf 8265123239698251857992) (lf 7449731143) (lf 7449731143)) (node (lf 1080995317913796782) (lf 1044916486805815308) (lf 1080995317913796782) (lf 1080995317913796782)) (lf 1026906486276390940))) (node (node (node (lf 1138699) (lf 1117009264881107028) (lf 1138699) (lf 1138699)) (node (lf 11879702695) (lf 954863182198292534) (lf 11879702695) (lf 11879702695)) (node (lf 16711950553) (lf 8855491115348650704982) (lf 16711950553) (lf 16711950553)) (node (lf 2105595) (lf 107764488126532) (lf 2105595) (lf 2105595))) (node (node (lf 12013756563) (lf 1116978477548388380) (lf 12013756563) (lf 12013756563)) (node (lf 16711688377) (lf 954868679756480570) (lf 16711688377) (lf 16711688377)) (node (lf 1153045214564942040) (lf 1130494776001740822) (lf 1153045214564942040) (lf 1153045214564942040)) (lf 3162411)) (node (node (lf 8043492070650799079562) (lf 100059450884136) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 98530627489893313900199942) (lf 116561118134336) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 61030211084331) (lf 138004280361054) (lf 61030211084331) (lf 61030211084331)) (lf 3408231)) (node (node (lf 125355869618308) (lf 8486322023603420708908) (lf 125355869618308) (lf 125355869618308)) (node (lf 6107619411) (lf 119860995244116) (lf 6107619411) (lf 6107619411)) (node (lf 141303419314353) (lf 8781623033578455236620) (lf 141303419314353) (lf 141303419314353)) (lf 100064618299446)))) (node (node (node (node (lf 1204357) (lf 117656804573242) (lf 1204357) (lf 1204357)) (node (lf 162730942472200) (lf 8043645201829859950636) (lf 162730942472200) (lf 162730942472200)) (node (lf 990910679573217428) (lf 125359358771296) (lf 990910679573217428) (lf 990910679573217428)) (node (lf 1859763) (lf 972878684648833046) (lf 1859763) (lf 1859763))) (node (node (lf 253969) (lf 1053967664244621323) (lf 253969) (lf 253969)) (node (lf 106114751766673) (lf 7822320307239519846454) (lf 106114751766673) (lf 106114751766673)) (node (lf 9224371956933029675162) (lf 9150666050922397696102) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 3195139) (lf 999917870841004102) (lf 3195139) (lf 3195139))) (node (node (lf 117108525670533) (lf 123155772080156) (lf 117108525670533) (lf 117108525670533)) (node (lf 483375) (lf 14362001466) (lf 483375) (lf 483375)) (node (lf 1603345245797105732) (lf 1130496976098770982) (lf 1603345245797105732) (lf 1603345245797105732)) (lf 3178821)) (node (node (lf 253975) (lf 1008911876090232872) (lf 253975) (lf 253975)) (node (lf 118760746287240) (lf 8855419045659984740416) (lf 118760746287240) (lf 118760746287240)) (node (lf 7584194667) (lf 882806691161735176) (lf 7584194667) (lf 7584194667)) (lf 3375481))) (node (node (node (lf 1409392645) (lf 1008916276754251848) (lf 1409392645) (lf 1409392645)) (node (lf 1417261) (lf 117659287601196) (lf 1417261) (lf 1417261)) (node (lf 1108007568621101206) (lf 8412679184486756958292) (lf 1108007568621101206) (lf 1108007568621101206)) (node (lf 7986667575) (lf 127555698114586) (lf 7986667575) (lf 7986667575))) (node (node (lf 1695919) (lf 8043555121041219354652) (lf 1695919) (lf 1695919)) (node (lf 1466517) (lf 136351656640566) (lf 1466517) (lf 1466517)) (node (lf 14832803997) (lf 1130511267736879112) (lf 14832803997) (lf 14832803997)) (lf 3293453)) (node (node (lf 14563860629) (lf 8634040082585348653084) (lf 14563860629) (lf 14563860629)) (node (lf 5570617411) (lf 1008923970718318650) (lf 5570617411) (lf 5570617411)) (node (lf 128108608643239) (lf 1130534359763107882) (lf 128108608643239) (lf 128108608643239)) (lf 3211601)) (node (node (lf 1581213) (lf 16643981352) (lf 1581213) (lf 1581213)) (node (lf 1053962173398212746) (lf 8265096218100487585864) (lf 1053962173398212746) (lf 1053962173398212746)) (node (lf 7584211047) (lf 1044957168468213768) (lf 7584211047) (lf 7584211047)) (lf 3359103))) (node (node (node (lf 319495) (lf 16107044875) (lf 319495) (lf 319495)) (node (lf 1433647) (lf 8265105209906579554348) (lf 1433647) (lf 1433647)) (node (lf 136904298930391) (lf 8855491114249139077204) (lf 136904298930391) (lf 136904298930391)) (node (lf 1153058410315186392) (lf 127555698245674) (lf 1153058410315186392) (lf 1153058410315186392))) (node (node (lf 1543675923) (lf 8855256896282189807644) (lf 1543675923) (lf 1543675923)) (node (lf 9076626847213796245654) (lf 8412724203990356328502) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 1008928926708973726) (lf 1130525561656688652) (lf 1008928926708973726) (lf 1008928926708973726)) (lf 3326231)) (node (node (lf 972878684649324680) (lf 819749693805658152) (lf 972878684649324680) (lf 972878684649324680)) (node (lf 125908377215173) (lf 1080992560946430010) (lf 125908377215173) (lf 125908377215173)) (node (lf 136904835915977) (lf 1130522266879852612) (lf 136904835915977) (lf 136904835915977)) (lf 3375457)) (node (node (lf 1859747) (lf 1080989262411497512) (lf 1859747) (lf 1859747)) (node (lf 16040845519) (lf 8634085142770878251080) (lf 16040845519) (lf 16040845519)) (node (lf 1076488969238724782) (lf 8781325796003048243212) (lf 1076488969238724782) (lf 1076488969238724782)) (lf 1105960))) (node (node (node (lf 614411) (lf 1008923973604081750) (lf 614411) (lf 614411)) (node (lf 16040452263) (lf 1026920777309962294) (lf 16040452263) (lf 16040452263)) (node (lf 52233044189259) (lf 8634085152666482901082) (lf 52233044189259) (lf 52233044189259)) (node (lf 2105565) (lf 118759604551750) (lf 2105565) (lf 2105565))) (node (node (lf 46731190509587) (lf 8043645193033766928412) (lf 46731190509587) (lf 46731190509587)) (node (lf 3959840811) (lf 1026926274868150330) (lf 3959840811) (lf 3959840811)) (node (lf 7181492323) (lf 137998776188950) (lf 7181492323) (lf 7181492323)) (lf 3391789)) (node (node (lf 1286173) (lf 963870381587218472) (lf 1286173) (lf 1286173)) (node (lf 1646665) (lf 125357211287616) (lf 1646665) (lf 1646665)) (node (lf 58830516477995) (lf 7969624018563054534664) (lf 58830516477995) (lf 58830516477995)) (lf 3441003)) (node (node (lf 56628540153895) (lf 864785690750566444) (lf 56628540153895) (lf 56628540153895)) (node (lf 14295916691) (lf 128657088397396) (lf 14295916691) (lf 14295916691)) (node (lf 1153054011731837104) (lf 1044926382947483668) (lf 1153054011731837104) (lf 1153054011731837104)) (lf 12214951990))))) (node (node (node (node (node (lf 286725) (lf 1035927978913873974) (lf 286725) (lf 286725)) (node (lf 88859811120685952352403462) (lf 981879282807029804) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 14698569875) (lf 125358687682646) (lf 14698569875) (lf 14698569875)) (node (lf 811091) (lf 972858889278636052) (lf 811091) (lf 811091))) (node (node (lf 1155085) (lf 1080981567373705302) (lf 1155085) (lf 1155085)) (node (lf 35737416605737) (lf 105565330604086) (lf 35737416605737) (lf 35737416605737)) (node (lf 12765570287955625001034) (lf 8855491117547673960538) (lf 12765570287955625001034) (lf 12765570287955625001034)) (node (lf 909407) (lf 127556906319946) (lf 909407) (lf 909407))) (node (node (lf 1220755) (lf 8855301932278463594524) (lf 1220755) (lf 1220755)) (node (lf 4094124077) (lf 13422362682) (lf 4094124077) (lf 4094124077)) (node (lf 15369789635) (lf 1130494776270176282) (lf 15369789635) (lf 15369789635)) (lf 3359031)) (node (node (lf 10478164998020038557708) (lf 475176) (lf 10478164998020038557708) (lf 10478164998020038557708)) (node (lf 4899528713) (lf 7896161332227578953792) (lf 4899528713) (lf 4899528713)) (node (lf 131407546245347) (lf 828744803935240200) (lf 131407546245347) (lf 131407546245347)) (lf 3309935))) (node (node (node (lf 1597575) (lf 128649974464519) (lf 1597575) (lf 1597575)) (node (lf 90068884478223274941366282) (lf 8855301941074556616748) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 52232775721031) (lf 126459138850916) (lf 52232775721031) (lf 52232775721031)) (node (lf 958549) (lf 8781532967083465801750) (lf 958549) (lf 958549))) (node (node (lf 1302673) (lf 864776894657396764) (lf 1302673) (lf 1302673)) (node (lf 1080961229026328720) (lf 8633977046484216512566) (lf 1080961229026328720) (lf 1080961229026328720)) (node (lf 6510321755) (lf 138001863581764) (lf 6510321755) (lf 6510321755)) (node (lf 3482023) (lf 1044957173836922968) (lf 3482023) (lf 3482023))) (node (node (lf 10256777031044682629126) (lf 136349911810076) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 4362575921) (lf 15704342586) (lf 4362575921) (lf 4362575921)) (node (lf 15638241477) (lf 1130514568285077542) (lf 15638241477) (lf 15638241477)) (lf 3211591)) (node (node (lf 1826975) (lf 13422362664) (lf 1826975) (lf 1826975)) (node (lf 58829979607107) (lf 9150611986836148224064) (lf 58829979607107) (lf 58829979607107)) (node (lf 7315693613) (lf 1071957875511640072) (lf 7315693613) (lf 7315693613)) (lf 3506553))) (node (node (node (lf 1122437) (lf 1080973870792310856) (lf 1122437) (lf 1122437)) (node (lf 59926672416781) (lf 128654404042796) (lf 59926672416781) (lf 59926672416781)) (node (lf 66526426882133) (lf 8412697198885266473044) (lf 66526426882133) (lf 66526426882133)) (node (lf 16577781943) (lf 882806693175001126) (lf 16577781943) (lf 16577781943))) (node (node (lf 139277) (lf 8855211860285916020764) (lf 139277) (lf 139277)) (node (lf 3691405335) (lf 8043744286519220420662) (lf 3691405335) (lf 3691405335)) (node (lf 6510338135) (lf 138004279656456) (lf 6510338135) (lf 6510338135)) (lf 3260687)) (node (node (lf 14563860617) (lf 8855419025868775440412) (lf 14563860617) (lf 14563860617)) (node (lf 14161633475) (lf 1035947767908483130) (lf 14161633475) (lf 14161633475)) (node (lf 1108016365787996386) (lf 1130525564072607792) (lf 1108016365787996386) (lf 1108016365787996386)) (lf 3424597)) (node (node (lf 1843345) (lf 1117009263874179112) (lf 1843345) (lf 1843345)) (node (lf 647239) (lf 8043744296414825070664) (lf 647239) (lf 647239)) (node (lf 132507192090855) (lf 6493920523659648335884) (lf 132507192090855) (lf 132507192090855)) (lf 9060024331))) (node (node (node (lf 1122313) (lf 963886877818667092) (lf 1122313) (lf 1122313)) (node (lf 3154468903) (lf 9150593961442522431532) (lf 3154468903) (lf 3154468903)) (node (lf 123709622493385) (lf 9150566962934502342742) (lf 123709622493385) (lf 123709622493385)) (node (lf 2056427) (lf 972878686393663536) (lf 2056427) (lf 2056427))) (node (node (lf 10134659219) (lf 963856087936090140) (lf 10134659219) (lf 10134659219)) (node (lf 16711622839) (lf 8855464076158700388406) (lf 16711622839) (lf 16711622839)) (node (lf 6510338141) (lf 1130496974890811412) (lf 6510338141) (lf 6510338141)) (lf 3162407)) (node (node (lf 85232590831888008332066826) (lf 954857684640038952) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 954873085387358340) (lf 8043681241621995257920) (lf 954873085387358340) (lf 954873085387358340)) (node (lf 1117024664621465828) (lf 138003608223814) (lf 1117024664621465828) (lf 1117024664621465828)) (lf 3375461)) (node (node (lf 15235113123) (lf 7379517379178834346028) (lf 15235113123) (lf 15235113123)) (node (lf 1513262256589701136) (lf 9150611991234194735176) (lf 1513262256589701136) (lf 1513262256589701136)) (node (lf 1657386792662171696) (lf 828759097855049740) (lf 1657386792662171696) (lf 1657386792662171696)) (lf 819749693805658119)))) (node (node (node (node (lf 548875) (lf 1116992772206690358) (lf 548875) (lf 548875)) (node (lf 1035923583015338118) (lf 1053936877918699564) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 48933972254741) (lf 136353804124246) (lf 48933972254741) (lf 48933972254741)) (node (lf 2023651) (lf 828753600967917590) (lf 2023651) (lf 2023651))) (node (node (lf 9887652997285959254020) (lf 1026940571136852058) (lf 9887652997285959254020) (lf 9887652997285959254020)) (node (lf 62125695639569) (lf 8265006136212335362102) (lf 62125695639569) (lf 62125695639569)) (node (lf 122610379350219) (lf 8634112177562782056544) (lf 122610379350219) (lf 122610379350219)) (node (lf 17249018049) (lf 127558248497246) (lf 17249018049) (lf 17249018049))) (node (node (lf 14295408787) (lf 8265042150715703230492) (lf 14295408787) (lf 14295408787)) (node (lf 4094009373) (lf 1008916274136809530) (lf 4094009373) (lf 4094009373)) (node (lf 15504007331) (lf 1130511268944838682) (lf 15504007331) (lf 15504007331)) (lf 3277119)) (node (node (lf 10537312397) (lf 125351036928040) (lf 10537312397) (lf 10537312397)) (node (lf 48933166948361) (lf 9150539929242110165056) (lf 48933166948361) (lf 48933166948361)) (node (lf 129207851638955) (lf 693629114103578632) (lf 129207851638955) (lf 129207851638955)) (lf 3457393))) (node (node (node (lf 1335443) (lf 900825487919087680) (lf 1335443) (lf 1335443)) (node (lf 129204227498147) (lf 7896107278036934131756) (lf 129204227498147) (lf 129204227498147)) (node (lf 103367511432038939215151174) (lf 128658296356966) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 8121147479) (lf 8781623039076013375510) (lf 8121147479) (lf 8121147479))) (node (node (lf 1433739) (lf 1008892084880736284) (lf 1433739) (lf 1433739)) (node (lf 3959873587) (lf 117659958689846) (lf 3959873587) (lf 3959873587)) (node (lf 6510321693) (lf 1130484879457419272) (lf 6510321693) (lf 6510321693)) (lf 3227913)) (node (node (lf 12282224791) (lf 8412670146501176623132) (lf 12282224791) (lf 12282224791)) (node (lf 17248559289) (lf 981901273039798330) (lf 17248559289) (lf 17248559289)) (node (lf 61029808136231) (lf 1130500274902138922) (lf 61029808136231) (lf 61029808136231)) (lf 3342663)) (node (node (lf 1302685) (lf 1117002666804314152) (lf 1302685) (lf 1302685)) (node (lf 99740291233317385788735498) (lf 117661166649416) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 15906726061) (lf 909801896486158344) (lf 15906726061) (lf 15906726061)) (lf 3375485))) (node (node (node (lf 13221601413) (lf 14362435670) (lf 13221601413) (lf 13221601413)) (node (lf 11879686315) (lf 8043735273822407524396) (lf 11879686315) (lf 11879686315)) (node (lf 53332287332425) (lf 8634085149367948017748) (lf 53332287332425) (lf 53332287332425)) (node (lf 1693419988264583256) (lf 999900283486847014) (lf 1693419988264583256) (lf 1693419988264583256))) (node (node (lf 9731940489) (lf 7379517370382741323804) (lf 9731940489) (lf 9731940489)) (node (lf 101717107957927) (lf 9150548930943806783542) (lf 101717107957927) (lf 101717107957927)) (node (lf 6376087639) (lf 1130494775330652172) (lf 6376087639) (lf 6376087639)) (lf 3195157)) (node (node (lf 1777813) (lf 8634085118581622439964) (lf 1777813) (lf 1777813)) (node (lf 55531042021443) (lf 1026943867054456890) (lf 55531042021443) (lf 55531042021443)) (node (lf 1108016365787996326) (lf 138002266783818) (lf 1108016365787996326) (lf 1108016365787996326)) (lf 3490135)) (node (node (lf 2886000675) (lf 1117010363385823272) (lf 2886000675) (lf 2886000675)) (node (lf 6375989323) (lf 8634040106774604464200) (lf 6375989323) (lf 6375989323)) (node (lf 131407411994831) (lf 7453151215494289850380) (lf 131407411994831) (lf 131407411994831)) (lf 10470088732))) (node (node (node (lf 9740205152083120300038) (lf 1026937272601968724) (lf 9740205152083120300038) (lf 9740205152083120300038)) (node (lf 7449468967) (lf 864791188308705334) (lf 7449468967) (lf 7449468967)) (node (lf 16711885013) (lf 9150593984532266614870) (lf 16711885013) (lf 16711885013)) (node (lf 892989) (lf 882802288686039088) (lf 892989) (lf 892989))) (node (node (lf 10403111059) (lf 1035913683047759900) (lf 10403111059) (lf 10403111059)) (node (lf 1581241) (lf 9150639002936354357302) (lf 1581241) (lf 1581241)) (node (lf 15101321433) (lf 1130525562193559572) (lf 15101321433) (lf 15101321433)) (lf 3309863)) (node (node (lf 120407060603027) (lf 1026915279751708712) (lf 120407060603027) (lf 120407060603027)) (node (lf 1026937276696404100) (lf 8633977051981774651456) (lf 1026937276696404100) (lf 1026937276696404100)) (node (lf 1117024664621449416) (lf 138004280197194) (lf 1117024664621449416) (lf 1117024664621449416)) (lf 3506533)) (node (node (lf 1417349) (lf 8043600165833586163756) (lf 1417349) (lf 1417349)) (node (lf 1728595) (lf 8855491107652069310536) (lf 1728595) (lf 1728595)) (node (lf 132507192074417) (lf 1071957875780075532) (lf 132507192074417) (lf 132507192074417)) (lf 11543863340)))) (node (node (node (node (lf 77978150488493595035746308) (lf 475147) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 26940786663433) (lf 105564659515436) (lf 26940786663433) (lf 26940786663433)) (node (lf 121510599237829) (lf 128657491050586) (lf 121510599237829) (lf 121510599237829)) (node (lf 2056403) (lf 8781442895090918227990) (lf 2056403) (lf 2056403))) (node (node (lf 774698310208405636) (lf 1080987064931844192) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 91882494649641645491159056) (lf 8855301946572114755638) (lf 91882494649641645491159056) (lf 91882494649641645491159056)) (node (lf 122610245001371) (lf 9150666047623862812768) (lf 122610245001371) (lf 122610245001371)) (node (lf 1157561459784024256) (lf 127556502732868) (lf 1157561459784024256) (lf 1157561459784024256))) (node (node (lf 14295408773) (lf 116558702215196) (lf 14295408773) (lf 14295408773)) (node (lf 532527) (lf 1080973869248479290) (lf 532527) (lf 532527)) (node (lf 13134604257418382426180) (lf 1130525562596212762) (lf 13134604257418382426180) (lf 13134604257418382426180)) (lf 3440961)) (node (node (lf 2080595991) (lf 12885426216) (lf 2080595991) (lf 2080595991)) (node (lf 128106595131529) (lf 8265123235300205346880) (lf 128106595131529) (lf 128106595131529)) (node (lf 9224435015574619766954) (lf 1044926382142177288) (lf 9224435015574619766954) (lf 9224435015574619766954)) (lf 3473779))) (node (node (node (lf 872488965) (lf 1008911878707740736) (lf 872488965) (lf 872488965)) (node (lf 1053937981860438154) (lf 8855337969871575646252) (lf 1053937981860438154) (lf 1053937981860438154)) (node (lf 999917878962176150) (lf 136355146301546) (lf 999917878962176150) (lf 999917878962176150)) (node (lf 974903) (lf 1044928582373425178) (lf 974903) (lf 974903))) (node (node (lf 1695879) (lf 94568469331996) (lf 1695879) (lf 1695879)) (node (lf 12282388643) (lf 126456051843126) (lf 12282388643) (lf 12282388643)) (node (lf 14832853149) (lf 1130496974085505032) (lf 14832853149) (lf 14832853149)) (lf 3178765)) (node (node (lf 7896026205551422750854) (lf 8043744272225569259548) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 4765294659) (lf 1080980466318344250) (lf 4765294659) (lf 4765294659)) (node (lf 13208400238163494748198) (lf 1130522265135022122) (lf 13208400238163494748198) (lf 13208400238163494748198)) (lf 3293515)) (node (node (lf 1843359) (lf 15301640232) (lf 1843359) (lf 1843359)) (node (lf 129207314768067) (lf 128656283091016) (lf 129207314768067) (lf 129207314768067)) (node (lf 1957999) (lf 8191327221019652587528) (lf 1957999) (lf 1957999)) (lf 3473789))) (node (node (node (lf 1105927) (lf 15301959780) (lf 1105927) (lf 1105927)) (node (lf 15906250925) (lf 8634031084182186917932) (lf 15906250925) (lf 15906250925)) (node (lf 12691900407449987498056) (lf 8855464092651374805076) (lf 12691900407449987498056) (lf 12691900407449987498056)) (node (lf 136905775456473) (lf 8191327237512327004198) (lf 136905775456473) (lf 136905775456473))) (node (node (lf 11879456905) (lf 8043600157037493141532) (lf 11879456905) (lf 11879456905)) (node (lf 828762948696850582) (lf 8634058111277509328950) (lf 828762948696850582) (lf 828762948696850582)) (node (lf 122610245099727) (lf 137998105100300) (lf 122610245099727) (lf 122610245099727)) (lf 3227927)) (node (node (lf 1777801) (lf 8855464061865049227292) (lf 1777801) (lf 1777801)) (node (lf 117111478853827) (lf 1117018059967332410) (lf 117111478853827) (lf 117111478853827)) (node (lf 128108608659657) (lf 16846225592) (lf 128108608659657) (lf 128108608659657)) (lf 3440987)) (node (node (lf 1368227) (lf 1035951066443415592) (lf 1368227) (lf 1368227)) (node (lf 7449862223) (lf 8634058121173113978952) (lf 7449862223) (lf 7449862223)) (node (lf 8855513644349823500462) (lf 8781316788803793485836) (lf 8855513644349823500462) (lf 8855513644349823500462)) (lf 3892641803))) (node (node (node (lf 106507) (lf 1117009265149542484) (lf 106507) (lf 106507)) (node (lf 16040468655) (lf 963870381587251254) (lf 16040468655) (lf 16040468655)) (node (lf 16711885001) (lf 9150639020528540401750) (lf 16711885001) (lf 16711885001)) (node (lf 2056429) (lf 972885284000301124) (lf 2056429) (lf 2056429))) (node (node (lf 14161240211) (lf 105563585773596) (lf 14161240211) (lf 14161240211)) (node (lf 4094124083) (lf 963875879145439290) (lf 4094124083) (lf 4094124083)) (node (lf 1859683) (lf 1130496975025029142) (lf 1859683) (lf 1859683)) (lf 3195179)) (node (node (lf 981871590655615114) (lf 864791188308672552) (lf 981871590655615114) (lf 981871590655615114)) (node (lf 98531217785703672605851654) (lf 117660629778496) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 59930564976683) (lf 1130534363252768862) (lf 59930564976683) (lf 59930564976683)) (lf 3457383)) (node (node (lf 1368103) (lf 8633895976193365557292) (lf 1368103) (lf 1368103)) (node (lf 14430150867) (lf 123159530176596) (lf 14430150867) (lf 14430150867)) (node (lf 1153054011731837160) (lf 6493929535256949604372) (lf 1153054011731837160) (lf 1153054011731837160)) (lf 864791188308672523)))) (node (node (node (node (lf 1335429) (lf 119852807700487) (lf 1335429) (lf 1335429)) (node (lf 1400875) (lf 8265006130714777223212) (lf 1400875) (lf 1400875)) (node (lf 972894631594852500) (lf 126458870415456) (lf 972894631594852500) (lf 972894631594852500)) (node (lf 1728691) (lf 999900282413105174) (lf 1728691) (lf 1728691))) (node (node (lf 647199) (lf 1117018061242564708) (lf 647199) (lf 647199)) (node (lf 132504104607917) (lf 7896107283534492270646) (lf 132504104607917) (lf 132504104607917)) (node (lf 9224371956933029609626) (lf 9150666053121420951658) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 3252619) (lf 127557845057606) (lf 3252619) (lf 3252619))) (node (node (lf 14295474325) (lf 125354795368476) (lf 14295474325) (lf 14295474325)) (node (lf 483359) (lf 14630469690) (lf 483359) (lf 483359)) (node (lf 1603345246266892356) (lf 1130500274633703462) (lf 1603345246266892356) (lf 1603345246266892356)) (lf 3195205)) (node (node (lf 6375596055) (lf 1026926274868150312) (lf 6375596055) (lf 6375596055)) (node (lf 127556839309448) (lf 9150566950839874437184) (lf 127556839309448) (lf 127556839309448)) (node (lf 7315742821) (lf 101164197134344) (lf 7315742821) (lf 7315742821)) (lf 3408249))) (node (node (node (lf 4630618117) (lf 1026930675263766600) (lf 4630618117) (lf 4630618117)) (node (lf 33538393350187) (lf 119858310889516) (lf 33538393350187) (lf 33538393350187)) (node (lf 1108007568553951382) (lf 8486466160781729382484) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 16712130791) (lf 1071957876719599642) (lf 16712130791) (lf 16712130791))) (node (node (lf 7600842271574581133446) (lf 8264916049926136627228) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 1515669) (lf 8043735279319965663286) (lf 1515669) (lf 1515669)) (node (lf 1008927827197329564) (lf 137997836664840) (lf 1008927827197329564) (lf 1008927827197329564)) (lf 3326221)) (node (node (lf 1237129) (lf 8855401011470265925660) (lf 1237129) (lf 1237129)) (node (lf 6644359235) (lf 1026938369496236090) (lf 6644359235) (lf 6644359235)) (node (lf 135805726957799) (lf 101166881873968) (lf 135805726957799) (lf 135805726957799)) (lf 3244369)) (node (node (lf 1843357) (lf 963886874261880872) (lf 1843357) (lf 1843357)) (node (lf 1053962173196812426) (lf 8412670170690432434248) (lf 1053962173196812426) (lf 1053962173196812426)) (node (lf 7584211023) (lf 5534689831825006821388) (lf 7584211023) (lf 7584211023)) (lf 3383707))) (node (node (node (lf 581639) (lf 16644104312) (lf 581639) (lf 581639)) (node (lf 3288719403) (lf 8412679162496524402732) (lf 3288719403) (lf 3288719403)) (node (lf 15101272279) (lf 9150639019429028773972) (lf 15101272279) (lf 15101272279)) (node (lf 1153058410315186360) (lf 1071957877793341482) (lf 1153058410315186360) (lf 1153058410315186360))) (node (node (lf 1812111379) (lf 864776894657544220) (lf 1812111379) (lf 1812111379)) (node (lf 1107986675685179542) (lf 8486511180285328752694) (lf 1107986675685179542) (lf 1107986675685179542)) (node (lf 1008928926708908190) (lf 1130534357749841932) (lf 1008928926708908190) (lf 1008928926708908190)) (lf 3162395)) (node (node (lf 1269787) (lf 94561892663336) (lf 1269787) (lf 1269787)) (node (lf 117111478853765) (lf 1117021358502264890) (lf 117111478853765) (lf 117111478853765)) (node (lf 136905372803301) (lf 1130525565414785092) (lf 136905372803301) (lf 136905372803301)) (lf 3408225)) (node (node (lf 11476983971) (lf 1117018059967332392) (lf 11476983971) (lf 11476983971)) (node (lf 130856783569098) (lf 8855446071655795523656) (lf 130856783569098) (lf 130856783569098)) (node (lf 1974385) (lf 828753600296828940) (lf 1974385) (lf 1974385)) (lf 117656804573224))) (node (node (node (lf 1155211) (lf 1026938369496236043) (lf 1155211) (lf 1155211)) (node (lf 1071953480082866342) (lf 1035927976698921014) (lf 1071953480082866342) (lf 1071953480082866342)) (node (lf 51133398212635) (lf 8855446081551400173658) (lf 51133398212635) (lf 51133398212635)) (node (lf 1941725) (lf 122058139484230) (lf 1941725) (lf 1941725))) (node (node (lf 46731190509573) (lf 8265006121918684200988) (lf 46731190509573) (lf 46731190509573)) (node (lf 3959840795) (lf 1035933474257109050) (lf 3959840795) (lf 3959840795)) (node (lf 6913024067) (lf 1130514567211335702) (lf 6913024067) (lf 6913024067)) (lf 3457325)) (node (node (lf 15944730714125) (lf 981884780365135912) (lf 15944730714125) (lf 15944730714125)) (node (lf 4899528773) (lf 126456722931776) (lf 4899528773) (lf 4899528773)) (node (lf 13355938164705535475786) (lf 828743704423596040) (lf 13355938164705535475786) (lf 13355938164705535475786)) (lf 3342701)) (node (node (lf 56628540137507) (lf 900814488306401324) (lf 56628540137507) (lf 56628540137507)) (node (lf 14698602707) (lf 131955623329876) (lf 14698602707) (lf 14698602707)) (node (lf 1153054011731804336) (lf 101165002440724) (lf 1153054011731804336) (lf 1153054011731804336)) (lf 954863185621057590))))))
set_option maxRecDepth 524288 in
private def p28094 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xca27fcc6670106093c11c4ff78d5e1aea7fac0e102493fce25383f5098612227f8c0651fad3fbe03d82249fdb3f547f5c2190de61e927eac6231fa93fa62e686150c1a151a7f3c30b050e0ca27e4c6671f913f960bb8fd905ca3cfc30c860d05b51c263d987089fc71d047f0c7130d7d1af63ad86bc9fbb034c12a82a29fb305dc1728d0c9fa301fc06982551f351c5e3d087168d471a8c3a04fc983be09e411d4ce39a021a1c6824ad784ea0832406c651101719cc3cf87b30f611bce3c886f282ef05dc18d8fd0901310fc0a1843482ef3f647e88fc51f9219a4333880910162b5c406831d063e3f740de81b5039205dc5708ce3098a00e468b84df078634440658fdf870e3cee0508f3b00d53f767ee8fd10cce0c7c18e880d0cd22b5c4058fc51f9232cc79f81a31e663d9c658817701b632b40e18ae1098a32ec662832b09be136465c83c3084a03147d74fdd9fb218640aa82c09fb319a47ec8fdb810203a40c48178829b05341994fd99f8a3f241778d0c9fa3199c4148fc51f920bbc3348fd11a191aa6354874a9faf09d43c74f019e0213aa7eac62b0ca13f4e3e087558f661d527e8c1a3037a05da3d0c7a30f413f3e36480a09f9b03ec16047458f661d127e3c11105813f1619286671f8e3f127e4c6671f913f2e2f28b5c9f933f1c5804f8780ba199c7a082011f0e34227e3c31b0cce0c4c54a4fc5862a2a027e1c0810cce08e411b802f01723cca7e0c1a31ecd3cfe0d48f3e9f7f020433480e9031a05e27b6c0d11ed91b3e36787ad0d593ef6684857b1a25137626e8cb29f7719d433b866707ba18042ec4f3787a63492376c0a7015a3cda350c6a100ba1b1c37680a10b86081a7dcc0a11eba1bda37ac7ab0de93ede0e7852f040d3ed63cd86ea9f67049467b4fb18192031465646af8f361aba7d1c05d042e3e8a7bec57b1a4d1a7e34f8f7c9f5f016c0508f7702513eb60aa8cb49f5719a4212842d09c634aa7d4c0cd01413e9e33486671f4b02141de4fa3807201a27d0cd270a5e358a7cfc7ad0d713cf679e82929f3b341c2978d109d93182c3398ec90f253d3e28c860b1e9e1d9a7cdc04d01253dd67ba86ea9f331b043d586b69f2f01fc02180929ee3199c2dd8b588e5b0f441ea8d628d4b1cbc351c0a10d4a1b2a34dc6e70dde1a6c35186ab0e5a3dc27cac6c501413e4e06682650cd23dbc6848d33196e0f542f28c8516b6058c7c8c0a10d821b1434d869f0d561ca47b8cf7100d93e3e19b80a106ee1b147c6c79b0e513e2e12982369f13017402f8d249f0f073411d4f85839e080a7c1c33b085a0dea7c0c02f04753dfe1ea8d429e7f020479f4f7d8dae04927bdc069000a049214ac29501411c161e587049ee73dcc0504f798f361b5a7bbc6d71eeb1e6c3624f738d421b1a382c265019a02842f282958d920a5435187049ee300241bb4f6f80f201ec6844f6d80fe063c79b46d38f561b4a7b5c0a11e773cec35546a18d421b640924f69832e04927b3c18b1eb53d960a582c09ec71eb43704f6183b208ea7afc7ab0e493d763d686c29eb719a47acc08102ed3d5e05382a29eab1b643c286ec9ea7049403486d30f561aaa7a8c7ad0d9d3d3e3df87929e9b1a8c3774f4b82aa33227a4c7b30ef53d1e37780a10d461b2279fc6691e7d3d1635d869f0da204027a1c0811e7d3d060e782009e7f03bc0bd429185223cf605087031e771eac3604f39819a0a44381869b0d8202841e38d6a9e6f012c0494f3587a635aa3c7c1d704191a9e353878e9e6719a40f1c08102f507860f081e30c413cc62ae865c8d531aa43d34f2f82660b72796c62d0c9d3cae31c8371085d3ca615882c09e4f190c173866085d7190c34782eb0cc13c6e78d84ea9e131a2c7844f25826610ea791c1db00693c86275862707e21d843a3841294d30a345344f1f83b201340fa47078f7e1c1a78ec2f305813c6e3a287b30ebd3c661fb84591e2f12f4089841c9e2b0bbc789c11905813c4632084651e1f1a3c786c2f10cc11d1e3d187468ea71efc3a94f0b8ea61efc3ce4f098ab21972783c0d905453c162b2865c9e071d0c3a6c7bf0e990a6e150829b017d17a62f486809e031e843d187609dff14ac33f841a9dfb189c22283f108213bee00e803106cd3be634686649def1a34348856e9deb1b9c3d587029de70e146da40018012001400083c7070a10ac1ba81270e563bc63c286d89ddf069c26f4eed816202dc01a4eeb8c4a147c0eec6730ed61e8c3da41db83b607743104ee98bee180413b83dd017d3b9e0d384da9dcb1a3c3324ee38c7e198a770c3c507d51d663d587589dbf029405981ca9dbb11c43324edb8172072a06bc06101ae01ca76cc061072e01ca76bc0d906560aa276ac7251da71eac39d4ed1820e07a401a443d84ee176a21bc43d0c2210da26eccc10906331226cc4dd01761362767c40108063b360f981ed00693b2e24386730ea63b263df87ae9d8f09ec11b4ec583be08ca761c6230ca21464760c79f0ed31ecc3b44ebf8c3e18440d482da9d7b129c2444ebb8f3a1ef63df87bc9d731a341768eb788ea198275aceb518a2111c6364eb58896114462146538c4618c43294907920e0c1418688f2920f241c1848b02944f0c341878a269d67241c18588c69d630fec1fe80349d5f0fd42434ead85161694124464f8c46193a755c3e11849) (ReplayFast.packedGroup 6 0x3b227a9c26920593d1e362879b0e520cd4019805907063dec1bb4f359a1e00ec1c1806a9adf0b0c1064d49878e02ec33380b90bba14b40d88f5303463fec7b78195015a01643348d3b04d20e1c05086c50f361ca41de8377067635ba1ebc6af0e7d06b61eb80bb015a19a433381ad1a860f341de8d448f1f09a41808013002a05ac1d3822a835b068c0d88ffb1ede0f5c6978269032a01640508d490d8a1e6c36b81a307ae342c0d8819500b23d4c6a586871a8e06b467c80e10f1e04924c8c6871a8d0f5e0d181b11ff63dbc0ca80bb017202b402c86690cce0f5c2ee8f530a5a098c0d281a713220284362879b0e523cd46ba8d031f0610b46b7837b066a0f0279ac1a303623fec7b78263032a016405086c30f5a1b8405d8d111ace34cc67e830101c205ac2418d619f4e358a4c8c0bb015a19a433389911ace0f3c8174991817602b4334866707a60f3481046bd80b23e421ebc6bd04c635841eb81a703623fec13186bd1ac2068c7b7819500b2028436387850e1e1a1c81d8d39060226426b0c1a303623fec7b7819500b2402c0d38d771e6a028436387850e1e26463c783228d7b06c47fd826303463dbc0ca80bb015a016433486670d7a346c80581a5034e34146bb80e11e6a028436186c50f5a1e6c370872902d6120c6b883c11ad60cd41a0842d06ea0e0c6b046bd80b2068c0d88ffb04c63dbc0ca89911f7215ec1eb80a10d8a1e6c39483d70d0e17040d380bb015a016433486671ada0f046b3833506821af21ebc3d71e8d26467b78fd913223ee60d38f878d0e34e24c8c19506021a1c4c886f70f5a1b0c0508f4787aa069c6b349918cce08a414389909e7310b47d7472d8e5a35ac1e68d709deb1b0405041b1834a06c2568c38707d925d6138826d1a591af68148d5e8597199c7b042c585960b1476441b1836202e405686670d7a3d8467b470d9e8e080a35ec1b1034e340480c8cf50d7a068c6798079032a02ec05c80590cce099c4ba8d050bba14b438682030dde1d6c364902a8e1b085c67c870d1a0525d60d881a70d0e3402386c0bb0172199c80146e7862a080235ec0b9015a199c0e681cf047633da0dcc5dd0bb217bc2a641b18c32183409181b1204a0b24170870d0dce25d40d382c90d7a0384164826d017602e405680590cce40e418081b9040a080429681cd0bba08ec80f41b9832a19a4377875b0db604a426384cf1f3606e456846bd9aa6351c1958f9b0d7a29ba4bac1b1204a0b2409186190c1a0b8438686e704da01640648ef51e72069c6bb807904da3e1c69c830112e93e1e0ca80bb017202b43348667047608dc019823d07820a441e88d6c9e73016413682c90e1a032477a86e700f2068c0ca80b9015a40e434386671e72402c11e82369deb02ec05c86670bba176429685df1dea0812373c26d034602ec05c80ad0cce40ec7c386e70f561c0c3438d1b0bb2177c7dc8d0b01920a5a7dcc0bb0cce02e42ec81a30fef17bc68c470d859209b40d181950176016410b8fb920763434685832b1ff2032c3fb870d1a113ee610b82c9034e40fc7dc8d530656351a81fc0b920720c04807903f06563e6c0b084c5119a06cc547503f9ff234c281cc669207229e277acef5052d40f63d987950c15409619281b10246068c30c860d05920b84812903b034e3ee47ee46bd80f209b405c80ad00b2199c18081611a7208ec11b8251039a08f466e8201018600dc04486bd0ddd3f7618989749f7301e41368195014e02e402c82171a8e35d415182a91ff23f742f7823d1a7233746bb81cf0602030c1e58fb9044940ee0d38d16a04b0b248128313207313140db8a7a8363048c0d180bb017202b433486190c1a199c30b8d07034e0b8469581b1052a120c69383c11a4a10fc019842d047634741808f37862a29da14ac315204906c60d38d2b1e6e02e409186190c1a0b840d18d0700f2065405d80ad00b219a433390391a5a17642ef81b11a3a08ec11b8033047a0f0469384831f360a7c68f80c904c60a527cdc669151a0c6c57c41b1834e34ac09181a31a0e19a43068617060206c457c84cf087e2bda0d8c0b904d202ec33390391a5a17642ef81a71a563cdc0d88f9b1a3e0cac6914f9b8346341c03c8195014e02b402c80c9052a08f41208f9b199d40e60d386871a553dae7b5806ea06f109427284d8a06b14b42ee50339ff234f2818c57b1ad93efe01b8039199e3efc672502f877a358a816c2711a7940ae06580a08f1f0b0c05c80b30f1d40a61c183769ef714b41074f53817602e433385410bb91ace02c86b30eb61bbc1008011000e3d4a359c0590d661b6c7bd502787ae3cd27bacf75040940963349023862629e2810c3bd1ad9407e3438d3ca03b1e14387501b864a08f4151501987a633f280bc2c919f11b8e070819700f60c0416481651fea3de437150159f8a2c027aec01701423d7434e50138eb61bea808c5ef0ba9403e3338d2f200b020c7b0470d8cce073c386832306021a1c68c90051a351c36333870d0e221e6c3ad86eb0d92081c050852d07ae3cd413b85dca017402c68d4ff983b23fe2806c72906e9402e1808d3c8e431e6c39050098bde3b5a803c7130e5d094603f866704a208da802c277200717bc2ec4f999f320282800c6c301413b4e05083e71da61b027ffc2770bed3ff61808d2e9ff7020c7e447178e2e)) (q (ReplayFast.packedGroup 6 0x1794149406984e201e40cc805901421b143cd86eb0d821eac3558d5f1a4e3e846a282170406001c0344d5f80f2016405086c50f361ca404386690676413405e84e3084a357a831c05901421b143cd872920c5419e13880790332016405086c50f361ca469a8d1d1a66418e297904e9f9307447c18d710e5a34f40418fc91a5a25d40cc807900b2028436086c50f561e6c35587292066352c10b8d6b1f170cec1c38083010e0164334866706ea01b4212803709c6337c05e8f8a9f07199c1ee8f831ff609f42ee85411a753e0e655905d20c63e0a832c2170d670b243595063878e0f146b1505d84c609b468f4f8399560f740cc807900b2199c05086c50f361ca43758f831a66415e825827b2069412e02c86671a4a34cc6a1808304f608ec10b81cd04053e0e334808707ba138c212805920320cec6afc38706e932ae1ee85e38c2a183433381b984ee06e2162c0e105923eba0e8c2c5209607442f186bd819601e40cc83011aee09ac6558d6707aa016405086c10d8a1eac3cd86ab0e521af47c18d471abe19d433b86670bca17f42e08b5c9abf016405086c50f361ca436187ad0dee0ddc00a83371aea08946af81d70a4e015411e81f49f0732ac6bb8d6707aa09ac02c80a10d821eac35586c50f361ca435e80650d861eb437b82751f064144296820f039a17041154f83810a19a4333905c8d7b35dc6b383d500b234ac297902906ed178e162904b1aee07446b383d5010a01e469c8fc91a5609bc29780cb033202147e48d2b1956359c2f186bd042e351a655c3871acd178e04282730595074606581d084a314bc5ac41d384e609420e8d04b1ada0b148258d7707a201e402c819904e2028436187ad0dc21bdc39981d11ff6400c69c41d1858a412c6bb83d100f2066402c827101421b0c3d686f71a56074469c857b0602073c11541d1a09634ac1628d7707a201e40cc805904e2028423f84851956415c6a3821720c6178c6b383d100f2066413880a10d8a1e6c37587290c2a183419d852f0aa21c341bd82051ee207440e9863d1f05418e04182710cce3cf482fc23d03b208e282bc0830d821eac35b904b00f2199c1398251046e337411e9058a0970b148259057033601e40658687204e09a402c80a10d8a1e6c394905f1ad5418605582a8a07740ec1e0505f80b20e1c04286690cce133c1ba905d866a0efa82bd04b010a19a43339057017a0ef282dc51503e9415e162904b0d0e415a82cc0370119415e04286690cce34f411d8033077d41560a082d8a0970b1424186871ae13d1e0a08d4e858b19a43338f47058940c61ed8fa6a05f0f1c06586670bb217742ef852d07d23b5482842c5a05e35b423f8485195640c403c80590cce032c1e2904b017a097413b827d04f6351c6958d39042e073c0cc870d014214b436186c50ba61eb43cd85df0dee1bac79e822b1e82090c11f857d0589412e817904b209a34e40cc902f20a635b2827c3c500b20cec82750538cce177429683c5019601e402c826901421b0c36287ad0f361b8437b87290f1e359c828c059209f0e1c1bb504d8cce4012825d02f1ada40bc6b38387067602c41e280cb00f201643338199059634e413480a10d821b143d5879b0e761ca41bb852d209317542ef83e8a08f03240618cd2a08b1cec1f4503f842e1c32817c6690cce40bc1348f47207d410e1e480cb00b20e1c1f684c306f140fe03c84830196066c02c83c901421b043d5873b1ac60e1c81f5041800a01aa7bdc059039a00540e783771ef6349a81fc3c9098a0f9a818d0311ec140ee01380be9ec3199c1808f611a7140e6041866704f608ec019866907b60f02818c301205f120c33486671e8e40663338d351ec3020c13d8f609e8f02141ed83bc810f032c0434d499aee10b468241b1a03235c20cac42d1675021e0d180871a22021c0d181b11ff63dbc0ca80591e8e06940d38d4919c6028436187ad0dc233f48178d3282d30c040b4502f81c240b6180816aa0530024035501b8d0e40c2365c6cb014140663438d6ca00715ec3c783aa9f7334042418cfe9f0f1a1c6b34f478176021c0d380ad0cd2199c6b38483205d35261348ffb1a650e961d28b2699c70f246b341ad9ace1a1c6b54087878e35240d681a303623fec7b78195016601647a980a10d861eb43708f47034a069c66a808719c6059406f80e120063382671c1b11ff6068c80583011f7133567b78cd502d603846714cd5a0160c047c3408782fa068c0d88ffb1ede0f1c0ca80591a923d4c0508f47034e069436187ad0dc206b40b08cd5010e3f4480c868719bd021e043817f20321a1c6784cd5832a06c40d18ffb1ede0f1c6a48f5300b202847a381a72052335480d5029806e40a2815cf871a79400e30c860d1fae0afc16d4f47878e35240d881a3017602e405980ad0cd2199c80183c11e8e0d046875029834606c47fd8f6f078e065402c8d491ea63f7a812c38700d5406e05d80a7015a19a433383bd012a33642418cdc99ab06c47fd8d491ea60f1c0d681a31ede065405380b90166014c0258cd120363352810c52d203f084c15182c3064a0c8a80dc05901421b1c3c2870f0d8a1e6c39486c30f5a1bdc1c1833706ee14b41078213039a0b0c112901b064540666808cef19ba03840bf8164a00706c47fd81a31f233f947de8d1a875f15ec1d74f8385f6) (ReplayFast.packedGroup 6 0x41a469a4fe182d201e402c80a10d861eb437086c10f561aac1c380691fc21a1c819416980ce3fec034807900b20f6c0cc81691a66358c1348f7581421b0c3d686e10dee1ccc3c7416980f201647ba80a104d2019c7fd81691a613dd60b4838707b60f7403382750cce1b046b287ab0a5a1cec2ea85df07da354c1ed83871aeb131c6ba416987b602ac03382751ff601e402c816901420cac15485ef04d234ea0b4c067070e09d47fd806500d201e404380590cce1b0436186c51aca1eac3d6879b0a5a1cec37086d70baa084c2ef82c305a20fb4272832b039605f47fa816919ed3596362879b0e521b0c3d686e120e64142672cf7501411e3e3c783a883a71c9c0d6c7ad0e65019e03383c3078e0f2c2f18d6a80cf019c0d685e312ea074a1d6c08304e602fa0e9c669010e138c21285e300f2066402c80a10d8a1e6c39481b10d821eac39d84df09ca34941628cfd086635941c883e6836301641c38ce4835b019c1ee897500f2066402c80a10d861eb439986c10f561adc1ec80bd016201a433381ad070e0cf46b183ad075215ec00481b0835b0f741ec80790332016405086c30f5a1b8436087ab0d5601a47f090331ff2419a033c1d300ce178c0d64fe186023d86820816a9a53016405086c10f561aac03680070e1933c602a836883a7019c034805903a606b266ac6871a59074e0cc83c3017a02c403c866707b6358c692826d01421b0436187ab0f5a1adc37086f70e660ea4004878f036334cc0e9823719ae08f4046406780ce178c4ba8387078e01a403c815f010e016433486190c1a199c0cc80a10d861b143d6879b0dc21ca4672842501b206c404283c1004e00c405f827319aa415409b41b18d8a1e6c39486c30f5a1ccc1e3806900f206c48288cf107523e82678c3c700d206c436187ad0e6601e41d48d7083630cec0d84ce586ea0de419a833b206e3e846b84067870e0f1c03c80590332019c4ba80a10d821b143d5879b0d561ca4694813900d6002401c905119e214bc6724d2980f2066402c80a10d861eb437080bd016201a40af82cb19a91cbe02c906c80cf06641e3807900b21cbc03380a104da34ac216842719ea050c69440678e5e0f6c05e8387078e01a403386690cce1b0436186c50f561eb43cd873b0dc21ca483990510a5a17542ef85ef07da340c0a183a1161a131c7b0472f87b6066405e80b1070e0f1c03c80590cce35d4050826904da406468e833b03a608dc1ba8ccf047a1cbc7f090589aeb016436186c50f5a1e6c370872920e60dd2681cd75085a340a839c19900d201e4009833b02d60c0480c507181423ddc093506d80d600241ba4ed584fa0f1c33385d90bba177c2968ed4a06f19a43339021810a0f0276ac3791daa0fb2801c5df0b7a3dea7c9c6c50f361ca436087ab0e760e1c02c86690676413c1ba852f084a347c26c85e520d93dee7b88b5a9abf3dec03c80591abe351469382170bca3cf27bdc26504de347a765c05900ce34bc68e82170a5e3e4a6aecb270b822c922bac0370676022c35d86b90f361eb4394873d206d01a606580688a63019413a80be83a31b8437b87330a6101a60e886690cce41ac03443a587120e0c6ae41b9871a0f9a034c1b9078e358c03481b90602199c1d241b980d209a40cc807900b2028436187ad0dc21bdc39981b90aea14c46b145758372074419e8d6b1ad215d46b14d698cce09f42ee85411ad115d633481d1010e0cf426f84e500d209a403c819900b2028436087ab0e76199c69281cf1ad615d465485d30bbe3b82654c0590a5a1c3410b8d428aeb09dc2ba42c5833201e4162457580b2028436087ab0e7619a4043833d09be13943338ee10bbe17646b5433d87ba35aa0dcc06904d201e40cc805901421b143cd87290d861eb439986f70dc20c040e884c1010e19a40dc853119523dec2718425070e0dd437b86e100f2004c00a833d02ca08ac11284ab061e15d47654f7b80d209a403c819900b2028436187ad0dc21bdc39981b90a62400c03286c50f361ca436087ab0e760c0405e83871ef6089411e90211a8a41be2f283e8a0430e1c05580bd00ca01e40cc805901421b1c3c2870f0d8a1e6c39486c10f561aac814902120a140a602c9028a0db13941f65003837216dc034826900f2066402c80a10d8a1e6c37586c30f5a1ccc37b86e10602185430685510a62349c7d081cf0e1a081c10b83151a8a353c1958afe8a63066403c90028373074433a86770cce06e4298906d1ae20f743bdc27d0bb217742a086008a6306e4034826900f2066402c80a10d8a1e6c37586c30f5a1bdc18081d1098241b46938d45039e085c11582251f0a168427e857f0a621dec3d98ad18f821a220dcc06904d201e40cc805901421b043d5873b03a2021c3348667037209d48368d7107ba176426f85df09ca2b420dcc1d10c2a1834333906d1ae20f740dc506d80d209a403c819900b20284362879b0e521b0c3d686f70dc21b043d5873b03a21e3c81bc0590cd20e1c1ba903707cd01a60e886690cce01a4835c0851f930f641de406983a23e0c3968fc904e206640e8807900b2028436086c50f561e6c39d872900d23fec69a8d3320d30cec02c8669070e413c1ba842509b213942de83ec80d33f240e890671ff201a40cc80791a4a09c402c80a101061b043d587030cce350c10b905f04e2))) (q (q (ReplayFast.packedGroup 6 0x3cfc0bd8cfd005e036c09282c315ad2d2e033808700b219a41658d131ada3cfc0bd8cff01b61c3a1d3c16900f609a403383dd063a0f0c02c80a10d861eb434e83db016209dc5a5807b00ce3f9404380590cd234446928d6302f6073c1d380db01d2005c01c8cea9697019c1ee831d07b60f0c05880870cd20b2c6898d6d1a4e1e5679f817b19fe036c1648f3882d309dc033808701961e547fd8d0902d202045a58c8781b214c25a5c0671a123cfc67b86690102021c0bd80e919ce00e47f2805907b60f743ba8d390a360e9c1c3842d00d626461ba88239ebe1aaa3cac5e3019609dc03380b107b60f743ca851b0eea0c7413683c304ee0b2a28dc067010e19a43338d110a3634ca3cac067010e19a43338d070a3634723bac067010e19a43338d131a6a146e7c0817a863b06740d08d011e7e345a165c07d070e01643338295014214b436085d50f56177c822429580b201f4352904e80cf032c033424382820b8211bc2951f3506c67bf8d4a81cb109427140e39efa34b2033c16900cd01a618082c914f1019e07282371ff6019c33a867701c617f40d880690cd235ac69985e506022d2a11bc0e500d206c407180670cea19dc2fe86150c1a35ac2a88cd481cb019c0d88d4281c706c4033806900f2016416580e31ff61dec13183db0332358c7ba8d3281c706640d882cb0b6e019c034807900b219a433a86770cce098c05086c10d861eac3d686ab0dc21bdc18e8601046e0c045a4882302d60e3400880e501c608941218991168e13f431985330ee61dd43df87b30ece1e5428d860b168a149c653423780ce01e402c81b10596098c05086c50f361bac11b8d330cce415a18ec07900b206c4165826301421b0c3d686e1046e019c03486670ba60c74180816b002226466548d24863b06c416582370cce174c296807900b20284362879b0dd6019c825423780ce01a403c80590cce02c405e81991a4a09b410b80a10d821b143d5879b0e061bac18e852d0baa177c79e8297047a0a5411b82c31e8234ca18ecd2500b23e1482542cb80ce350a0d8c199063a06c47fd8f5300f2016405086c30f5a1bdc37086c10f561cec355806900ce19d433b85fd1ac20b2c1c380871ad219a469e85e507da1a1c27284df1a7106c6033831d059601a403c805912ea06c40cc80a08363183430a85510cea19dc2fe8387010e19a436086c50f561e6c3558729036210942718991190e33562f28cd4990f01646438d2c932326446a5431d80ce0b2c3bd819906391dee33a86770cce1dea18ec38700f2016418e826901421b0436187ab0f5a1aac37083011045321e10b806e904701a403c80591ec10c76033905d063a0b2c1c3807900b2199c0508823207209ec81a8d64904701e402c80a10d8a1e6c37586c30f5a1b8436087ab0e061aac03486671a3a085c694806d0a5a001400385d302d608042ef8311052d0c760338d2f207209ec7c188231a8d0b2e0cc806900ce0b2c7fd831d0cea19dc2fe8d611ea60e1c03c805901421b0436186c50f561eb43cd86ab0dc21bdc3948c871ad30c04034807900b219a40b58b4b000a004403682890449358633486671ffa352c5a485bb1695321e33a86770bfa19a43338d2f1a7a179464386870b8234e482783d91a690c760cc831c9abf351c2168cf8863b0f6c05e838700f20164333831d04d202843608d650f5614b439d9048863b0f6c1ee82cb1ff602f41c3806700f201643338d391a5e098c18e42cb83320b2a66ac6690cce321c2e08c848597019c16589751abe087c03c80590142183430a85510cea19dc2fe838700d233546b08d691a5634b41ec83011f263e847bd4d618c1a18542a886691a3e3ff46a5852f168d335610f806712ea358466a8d6980f2016405086c30f5a1b8436087ab0d5601a40af82171a5201b42978005201605aa6b0c6871a95357e0338667017a02c40af83870596358411b823b047a00cc03c805901421b0436287ab0f361aac394900f1ad20f7c6af8d2d1ae2085c7c54d698cd2199c1df4d618c1a18542a886750cee17f47658d3c859706641ee80bd0162019c03486691ac234ac6a38217059634e4180898a9ac30f6c05e8823870e019c03c80590cce417418ec0a10d8235943d5852d0e7617542ef8d7507d9019e033816987860f1c1e28d6080cf06640b48067063a35a47fd80690cd2199c6b58fa71a660c045a486bd8af6358a18ec16900ce3fec03c8059070e0c744118f5301421b143cd87290d861eb439986e100ce3fec0348079010e016433486bd09c610947d383751fea004c81646bd80d201e46bb8d390d7a0ebc6b6482380ce09d47fd88231dab0e1c04380590cd2138c26f842509ca3b52411c0690cd2199c69c9053060240646b6431d863a05a403382751ff60194034815f010e19a406c80bf10461a1c805431d80ce09d40b486670bba14b4032806900f2021c02c866901b202fc04288231aca0c74050501990460ef21d7c33b075d3f863348b43098e2cea387c42d024d05a60338ffb02d21c3c03486690cce35ac3438d3306022d242bd8d6707b2358a387c19900ce3fec0b48f5300f2016405086c70f0a1c3c362879b0e521b0c3d686f70dc23f84055827500ca01a480c830102d6004c0089051044a14b411e901ea0333fec69c83d91feb1b143cd87290d821eac39d8ffb2066) (ReplayFast.packedGroup 6 0x418a0a4c16902921dec0b48149052e0f7c79f86d920ba350c692872508fb419467e42cb890211f47644297829205a43bd8149052e3cfc39281690db21864306905d05c20b2c13d86bd1a8a1dd6693906519fd1c9603380870cd2183430b845f06391b660438f67208d1af619d83cd00fa41743348081010e05ec06d8f3f00b2028436086c30d8a1eac3d6879b0d561a7436b86eb0d7a1b64373ccf51f56049a36cc6690102021c0bd80e901b63cfc02c81cf002e00e46748ce1042e0b247a046bd8cd20204043817b01d234bc6738fa31a390b2e3348081010e05ec0118f3f0c1a199c30b85dd017e14b406082cb08bf138c22f84de85974174033860d0c2e0c7421f82951a8a349c67f8d6d042e10b4164897c852b0f3414a42978292019c3338d13052e09f42ee85411a310a5e19d83cd02d2019c68580c9010e19a46838217052e137c16584ef1a290b2e334808709c6109402c838906ea1c943d586ab00dd0a5e0338d07042e0b2c13d8d09039e0f3403e826301920164333831d01421c3436086c50a5a1eac3cd85d30e061bac2ef86e7052d0b2e19d8387205d05260b48067010e01643348667016202dc05e83c307ba032c18e81491e7e05ec01780db01d208ec1d382cb1a86358c67e8ceb00fa028436086c50f561e6c35586d71f4604946b78d24859705a405e8667016219a4043814902f600bc11d83a701d2019c1ee831d016e0b2c107852d19a90e9e13482631a5d0cf6065805919ce00e481242cb817a199c0588669010e05a40a4817b005e08ec07480db1e7e019c1ee831d01960f0c02c905d0eea01ec05086c10f561aac1658d451a4e3e8c67642cb878605a482e806707ba0c7406580bd0595052603383dd063a032c1e180bd00b2199c6858d131a2e3444131807d052a0e1c19d80a10a5a1b0436285d50f561e6c2ef873b0e520fb41ba84e9085a345467981491a1905a60b480870cd2199c19e86bd1ff609d41d38fa507791af619e8067010e19a433387950d7a02141e08d11006205ea35ec79502d225d419e80671fca021c1ef83a704e635ac35e8f3f1a6a33dc0ce86c78cd20204043817b01b63cfc0338fe500b201f41e8857b1a3a33dc16481250db21e1436380a101863d9c668451b80ce0c743348081010e05ec06d8f3f00b234f46bb8cdf00f6409c36c87850d8e146c0504795867a19a43338fa5067a19a4043879509c6137c0b4860d0c2e358479f845f88be10ea6b0cff907791e560b4833d00ce021c33486671ac202141e080311e661e526b0c16912ea0cf40338fe5010e1cb43fb83a704e640ac03d901b0d3f19a4040808702f6036c79f8067063a34146a48d2d05923ebc28dc0c316950e9e33483a6877b019c7c8433d878602dc058816900ce021c02c866901960ef419e831d0a363fec7a983df1e7e05ec01780db1a6633f403d80a115ae1b14161869e8a37019c1de833d063a05a44ba8d60867b02f405880671fca0cf41ec86bd0a35358606583c3017a02c404380590cd2199c1ef8f3f02f600bc06d823b1a66349467e807b05923dca681c3c300ce3f9402c877500f60284362879b0dae337c2bd8d27190e33fa66fc0591a0a321c6964775878602f405880590eea347467b807d059202847bb8fb287bf019c68843bd817a02dc058816900ce3f9404386690cce0ef479f817b005e03a411d8f5301c6083c29683df07b2329c66ac38701960f0c05e80b100b20a543ba8ced00f600e479d43df82d20f7c1de40e3817a199c0588669010e05ec017823b01b63cfc0338fe507be0f640718ca7833a341467f86a18af633da071cf5301960f0c0338fe500b21a8459d807b01421b143cd86d701c601642978d05190f0b2409246a181960f0c05e80b100b20a546b88d270eea1a8467f43df8cce02c4334808702f600c41df83de96973d9c66f46a180f6073c16486a0967734f42978d1c877b019c68d8fe51ff23ef41ec83bc8fef019c3cacd1b077b1a1c68b4169877a05a43fb87950bc51fde33488508f2b021c64343bd877a019c1ee831d078602dc05880cb04ee021c02c86690a36344403d82691e7e05ec0508cfd01b61b143cd86d7024a329c1648d24877b019c1ee831d07b60f0c0588169019609dc04386690c1a185c1de87751a2635b403d82691e7e05ec67f843f01b610b459d831b1f5d0ef63ca8ffb00ce0f7418e83c3016e02c40658277010e016433483bd1e7e05ec01780db041e14b482782950e5609a43c28d3919ee1b6438743bd8f2a3fec03383dd063a0f0c06582770cce342413483bc8f2b019c1ee831d07b60f0c05880cb04ee021c33487f71a4e1dd46898d6d04da01ec3ca47f780ce0f7418e83c3016209dc04386690cce1fdc79f817b005e08ec5a58ca984d209b468e4b4b867601f41c380cb04ee01643338295014214b436285d50f3617bc3948d0306e91fde03383dd063a0f0c06582770cce341c13683bd852a14b43fb85d4874f02040bd802301b202fa0b4c0cb074e019c0438169077a34440408c86877b032c1d385e282d3199c13b80cb074e17642ef85dd0a5a05a4134807b00ce016433483c70bc63b5418e80a105961b0436287ab0f361cec39490431a2e35b404083bc874f019c1ee831d07b60f0c05b80b102d209a403d827700b20284362879b0dae0e9c5a58ca780ce021c02c86691a22)) (q (ReplayFast.packedGroup 6 0x27c165905d033201e4334805d063e0f7426f84ef074a0e9c18081cf078208f41de82250df61d6c36483df878a3ea21e0c0d5037e3e5a1dec1551a810e9e1ee866909c6109482e819900f234bc69b80cd074d0e961ee866909c6109426f84ef00ba417433b825b077a01740cc8079078a0f046698cdb019a0284362879b074a335a1e0c3c50602031c1628a01048204fc67c43bd87ba19a4271842520ba066403c8d2f19a234dc06283a7878a02843628d330f360e9619d838520190c7e02e905d03320bfc18f8301039e0e941e280d500f2351c06680a10d861eb437086f7044a08f47cb8f6d02fa33bc06f8164863f0e9469c42ff8cee096c17f8301063e33741d2c48302aa0cf630c860d0cea0b641998236863f19a45008b1f0482120c6a342ff8cd218643068d3909062c7c18d815505b22ac2165d05d033201e40338cb5196e32e402e80cd078a0c040e780a10d861eb437086f7044a08f41208cad00fe01347b680d1195e024c06f817d02c90a4e2bd90148523017437142519fba25da071c2c901c209b402e86690602073c53c8207099e038c377416980ce33243438cc4813f3fe404f41499f32023204fc09f029206647c84149833232ac18e40e38eb61b6c094409f8c1a038c30a855102923e4430c809f05c20c040b48d2719fe35c47d082c914fd05a60a480e31f221864306809f05c205a2102c8cb062a237a0b4c30114e6183430a85510cce05a4696857b1f8a348c1958b0082d3199c1648cfd1a0a117c128414981c63e4430c860d013e0b8469a8d1d19ee0b2469e8ca30cd2185430686671a66154459d8a7f15aa2bac17f82fb090a11fc34185790ae63b22071c6190c1a027c17080e31a2634246838cf305923f642be8577194219a430686171956344421f8d17085a29dc563868505f20bf416540e3813e038c30c860d05c232ac03486170c1a32ac21f830102923ee40b48d271ac635b4164842d14ed052611b81c9029105a630b860d087e3ee42418d2b1ace0b2453b842b02ae35ca0a4c66914f23f8469582c91a0101a630c860d05c2019c3348cb51962137403440e38c3218341708d351a3a33dc1648cf70cd2183430b8cab1a6610fc69c842d09062b1a04fc09f01c63e4409f80670c2a18343338cb519823324180857b0aa2094465f40e38bc6019c071813f1965038e1ee80671e8e038c09f8cc481c73e241e1809f19523dbc0a487ad0d861c9c050813f09063e241ee83c300ce19e43348675197e0c0419d80e31686050c27a40e3898e038a0a4c3c30e661bdc37084830f1d038e1f18374813f019c09f8cb6810f353c2418d5280cf05a403386690cce0524042809f1ff60e9c81880871f920c72043c6670cd20214033808701c635ac688817b00620f041ec8f8681c7199c3348085010e038c102817b00620efa102c067010e01643348d0b19e63dbc68d80c907aa0284362879b0e520a4481b83350682343c1c18375084a10b42718d1681c7019c02c8f3f1a163dbc68d80c907aa028436087ab0d560a4481b83411e69027e334814902d2019c043805901c6027404f831d07b2138c81b8725084a0cd41a08f3f0866343c6858d111a0e0e9401d8217132201b2071c16920ba019c0718d431a2234940648f3f08f9038e0b4814920ba08143338669010a021c149817b0062038c1e04293a0ba081403380591a36342c6838f9d07aa032410b8291206e0d0468783831a521a6c006820285230f643fb420580ce021c02c83db207240dc01883411e66343c6858d111a0e3dbc01d83830192085c03686ab0f561b041e380a082930a446b18149040a0a440338fe51ff635ac2bd8d32840b0a441ef8f3f040a067467e420582d20524148897507be1b6479f82050eea350a102c14912ea05a414883df063e0f147e1823d00fa19a4040808702f6036c7ad817d0db23cfc02c80a10d821b143d5879b0d6e1b5c66f833d040a3efc0448253199d081603e805901421b143cd86eb0d821eac38186b7047a019c7f28217052616e43868205000e0b24046825319990cf602c8cf9190e347a18fc6c71ad50a460a4816900ce3f941488ffb077a3cfc36c8ca7077a19a4040808702f603a47a9872d00b20c7c19e8d3519da01ec01c8fde867b3d4c02c807d01421b043d586ab00ce3f943348081010e05ec0748f5b02fa0cf42ba857b16950c7e1de86690102021c0bd80db1e7e1cb40338fe500b20c7c03e80a10d8a1e6c36b845f0a3615ec6a481268a3701643878d3888bf1a84682431f80b234d467f8d6d00f610b483842979a8a34bc2bd8d4a852305240b48975052e3cfc14880e30e490a460b4814912ea0a5c3348081010e05ec06d802f0c1a3cfc36c8617063e117c0a4897502d20a5c0408f3f0db219a4043817b005e036c18f872d00b21a7c05086c50f361b5c373814902d225d414b8f3f0d3e19a4040808702f6036c36c872d0a361af47e1823d05211a7e30b860d087e18542a8807d1ae233fc6b68fa1085a2212148c2170c1a18542a880590d3e0a4479e852f1ee20c4467246bd9a8a405c67c8d5f00fa3eba28dc29701023cfc36c8669010e05ec01780db063e1cb402c86bd2056146c6a2807b039e3e8481f431f8cce02f411d8d02852f183430a85510e5a019c33a86771a36344c683852f052e17f418f8f7a852f01f40338d0b0192) (ReplayFast.packedGroup 6 0x1bfe06880968d87149c1b545978d86165a044cf450111089e8098226868b0d141a186208df3013412c809685bf17941e583e885af0b5c30982de86471be480e8322829301dc0a4469b80be1a6a37ec1151da106e606581b8875f01f41d742c584da0b1237dc05f1f6d0ef603083bc8def0f1c82846ef80ee4162375c3911de501b602c806c80d70164035406f80b201ba28ec6250a39059603c816484030174100408d80ee0232047c077011d089e03d822682cf01e40b3416b80f205aa1bbc05f06ed022603b8088875701f41d5437580be0dd21bdc05f06f50de602f8378840f0174103420380ba080a094c05b0251049e02d8126824b016c09243a980fa0ea2045c0770115104e3138412845701ec11546518c46194232ac6230ca9104631384108dd3289c75946e786163ab228fc6250a3d145e31285168a33189428c46e58f461daa305c7b30c151b8e3d986fc8dc31ecc37246d18f361b4236fc7ab1de915f63d5857c8db31eac3c046d78f561cc2364c71b0e311b1e38d87008d8b1d943b146c38eca1d3a360c7650e951af63c887768d731e443b645938f7e164a350c7bf0ef11a7e3df87728b231c4c2c8469d8e261e2234cc7130e811a1638987228d071d6c3c340178f5a005a33bc7ad0e3d19ce3dd86728ceb1ee4339460b8f6219ca2f1c7af0ce516a63db86728b331ed433945978f32182a2cac7970c15164e3c9860a8b231dfc2d440178d3a005a2bec699002d15e6180819904d20c8a2bbc0e10aeb016c7b4457380ca2b5a28dc68b1e09137602a8ed8877302141dc409b80fe026a04bc07f012d0836032820c877702141dd43bf810a0efa251c6670b250856032821484230194108420f80ca083a109c065042508ee041823a8467020c1194235810608d2250c0831d8908e60418238893b19a424e449f8cce165a24dc669093d11fe33484a088fb19a424d413780c604da04ac07f0129024e03f8092813301fc04c445f8cce1652219c6670b310f7e333859080e701840394175810205d20b9c08102e505e6040817887a319a425143c1874601a21d3c3c719c50c760cc831c874b18fc78440d7808e035a033c06719850cf60338cc0863f019c65f42ff80ce32f2165c067196d0a5e0338cb48527019c65642438a2200d211bc7910dfd08a62938368836316bc12d41958eb61c420bdc67d066505de389873882d31eac36f40698452353c0348f3f0452068c0af86190c1a0b6c0bb81691ff619a4040817b004600bc106827d032905a603486190c1a3cfc11482db0cea06c41998168845306c4034806702aa330403e81a31eb606240be8f671e7e019c65c8cb11f6232b4657826300b6067401e822901121ae43d686c307bd08a6033823d04823f0c65b41b1836201940348f3f0c32183411482db1fad08a60d8806505ca3f5a0d8c0691e7e186430682e103463d6c0c48f3f0c3206c4160422580ce32ea0d8c32b02aa019c65a8cb1059202820cacd310af6356a0b4ccfb01420b2469140a183622a1a043c0a10d821eac822406982d2089411480690c3218340ca829302aa04fc16d80870486356a043c27d00ca186430682db046e084c2a08fbb010d0a4e0ca8229063d06561128301045201a47fd80670526065465d429380ce32e466086750cee33242fe8296832b075c0338cbf04fa0194334860d0c2e083c106854105a23eec65884dd198a10fc0ca42438526353a114c06904863fec7a9822505fe0c047fd8f6f00ce330465f833b00ce33242bd83d101b209d416582a3047a08a437d875b0e6e0eaa121c06904860bfe0aa82fe864f069405f42ff80ca18643068fd7027e0b6a121c0670486331a165c067065632ea121c2750cce1504808422580d2019c7fd8cb702aa34c20e8c1d703e901a603481699a1a019c0aa8cb281c7020c763409f80c2011c039406980ce0e9c034809f0cea19dc0b485fd098241740cc80790c32183412181d107a2089407182d9067a11fc16583271f8a348c652857300ba03342f283df0ce61b043d887ab0f661cec3af8ee107d213ac1c28d4c85971794581831b152d038e0338fad00f2066404f80690cea19dc2fe81d101c6089417f815500ce186430685e502820b8465882c906262a0a112c2251a81038e04f80690486074430c860d01c60b2c16c8d310527199c1808292859719d433b85fd059607460e88d5a848719d40cc8079064a0ccc0e88243044a0bfe0aa808300ce199c65a805d20be1c12121c6750666074433b85fd04860b2e0aa829780ce199c65b83010af63f2a121c6750cee17f430a860d0cce0a5c7fe8b5d0aa2400a0b4c16900ce0e9a0b4c169013e019c12183a51989090e30c860d09060cf4121823682d319d404f833300d205540b4422580ce055465c41d180ce3d2a0d8c31314e5038e82e8667052e347c6978ffd0362352c4138b01062a07443d686e91f6e350a034c06904f64132034c1990c3218343338225017202ec2ee852d00d2349c69a81a5034e0b8467f80e31ad901a63338225017602e42ec85dd014e02cc30a860d034a069c16582ff086601a217fc0a70166019c65b83c11a750b2e04f82cb05fe01a2219c54d0783010c1dec55b00e508960338225074f33040aa8d4e874b05546a9431f8cea055419942cb9a72120c19e806702aa32da112c09f059608940aa8d22844b)))) (q (q (q (ReplayFast.packedGroup 6 0xd241dd4d5b80ca083c01580be9aa719243104d4f86a2353627d85169a970b947944d2b8a0634aa5a1c52b00aa2d0a6a4c6490869351e25384c5090d35162dc84fd0afd0d861ac83610069350e2348ad68e6f021404187369a7b0ccc14085e69a77170429a478d8dca1e3269cc1fd1ca134de31f8d358d1e197a699c68f08de1982698c62308aa12bc3d54d2f9cba37b41208e6a9a5b02c405780850106183c31f8d149a57155c2954d298d260cca693c085010212dc24d4d258c7e197a691c61f058119d633a84ea88bb11746774d1f8c5e111c3d54d1d8f3e194268cc6c10821345e2d886809a2b127c21985ab0bb5343e305879f0ca93436233841a99f701fc041829f19f5342e03f8081097a047c0c94d058c62194267ac0b1015a02140408cf509c2126a406c6231019340e27d85189033021404185a10b4e2062680c3f3082533fe0428081096a0fe423f4cfd857e064a29dc53b0c4133ee2d9825a99f316a435c851690af096c05780a305511ce639c845e9033216c39488568ffb206418d87fc99ef13142444cf5810a02041ff847e99e700dc0358ff70ddd1aa6354841299df19043304ced8d4e16a23a3c7470b312cee59d841099d7188c3d54ce984f2077c1074ce799ca075c2b9864705620b0409c82da99cb09d467041e7809e025a0f2c1e503ce1882671c07b04be3f3a670c1d7041d337e27784e099bb038465a4cdb81b2335e0d380be99ab0e3473b4cd384e6093c667c1d9046533366f6803d1c0133262d18cbc998f13ec7614cc58a3e330e76086509983179c35387a4997f3f4c2444cbb877210ca0b2c19701c2059233ac6c50ce91c36020870c8d9f0e3c20786cf00d532de06e80e11b811b3e367810281eb03d40f14cb580b641c257bc0550069241e28682ab8c8e1882152c2ab01520a9217bc61305ee3c7246dc3dd087923563388cb9098e1d0c335c7bd0d1118a623a8ef88863131c46a42f791b603ec32186410c7e18a43098caf02320bdc218830506120c1c47c88cd11f622d415783f103e219ac480443188620814179866f061a0c3c5378af715f627f423a8ef903e2260c57e81fd09f232f43b3869f0a6e14d41b885bd15e215944834431996a08141868af70ce20fc42218cb90e861d342638f2b08620bcc186830f14de2bc44fe82c908ee07a41088e4c996b23941868af491ab19c42218f2085ef0bcc08c88db01f6190433886290d1e0bdc1878309196a32dc65d88d5140932ee314864111b60bcc08c868f05ee0c3c1848cb5196e190c31f81e903e208441998281053e03ec337814f197632f453e8b3f088639340fe898e997b13e428c4cbb8ce219bc3b787690d821e2c65c8b410b7a179a65cc3f10886104a65bc66f165a280c0f884c7166613e428c87670f7a1a242de8333053e2cda65ac2f70612046465a81c9166132d6314864311b60bdc184830f196a32e431f8641196e072459e4cb9839229ea65bc3f103d208440f882f3039204e44c68b4f03fa19ac1638e0e996b07245044cb38b7a394a658c53511d71a7c3b342f78232184c65788db01f6190433881c905ee239c47288eb11ab0fc422184c71e36104a17bc613023232bc32182f70636234a17bc613195e190c320862905ee0c6c46a42f787e20c1c18d88b103e2236417b866b8cde19ac27c8f4e91b7190c31f861319620c24657831b11b532c631f8b24995f0bcc7e34cad89721a02655c6430abe1a2c32f4ca987fe1272653c0e902e532963098f1c9947106c30d852a99430fe420d4c878b561a025a5c68b0d010dbe2d8860086cb0d94010836e96870d041b34b3b8d8219d2581c6411e192bae26284a709d52b5e25a83f908392a5e3cf8fd4944f1d143b485170c0e1042246c4cf0919160e2ce858293230fe4210497d8ac214aa4bac1330c9210fa442c64905b50fde1fb841e904f131c22584ea8fef0d7421143438c3614ac02a834306cd1efe1fb841c8f77192409982da8f731e8432845838b76160a3dbc6910d011ed628283de8f670d7477f448b898a122a3ccc7990ec11d1e3a384128f631a4c34046058ebe1d843a287a10826181432747af8a12141c01a47ad87f211f20e0c07d00f616742c141b3838206cc05f47ab9016193a3d1c46b0a351e6e0ec82348efb1e843be47998f42193a3cbc6950d011e5603f80d1017d165629a86bd0b291e4e02780948f233e7c393478f86ee208c03647898a160f7a3c3c0c5007e05221c1c03b07060ddc411806a8f0b03d40b947819dca3be40e5477f81d2068c0c481728ef707d415982c08ef3031c01f808c8e5316b4394477782e63d6407b847c8733011c1cc80728487144c121477580fe064a3b9c4bd0d010cb6198868084ab0cb434040d381a609523b6c037071a01ac3b5cff701151d962fa86808ec71414295475b84ee0a8a3a7c2770bde0a9a193c063064d1bd6021809484ab013412a422b860209a40b486f50e960044115404b809602523a5c301033205923a0c257093e1874160425584aa025a39cc5db0bb21cde285849e8e670cdc1ba47318b9202fa396c34506d51ca6282849e8e4b142c2a647238b56127a38fc16902cd1c6e0938f55040d1c6612c86808e2700cc1b4471183b607d2387c1270da61b32094c42d02511c36207810285bf03241c882de8e0b0cdc1bb47038b46182a380c73b07cd) (ReplayFast.packedGroup 6 0x93c293880383b207d23f2c3f909391f8628780348cd718ac33547cb8d2617f23e4c33907511e3e07b849903c51b0e1ec87e08d4b1a2c179865e8bab1a446ba45d38ba602f42ea441989f233242de8cb083c3183c30a861b03c20f8e13a820e84ab01e402f842703361a941c04041808221a4225886480831144223887a800701041c38003008209546c687ca84ab0e1c44a4153892e05d2001c00302b21e3a081c4090c41000e020838700820e1400140578f423f52001c78f0082054c1be80611b0a0dfc1e38dab0f920f8c6c487e504aa1b0c06e806100ae04947b986d500ee000c7a881031af909560308067016a03346cd841904a91b0e1be806100820dfc6d583e31b12054c07d80b70166067c36188028fcb018403282c91b290f8e0a9878f01ba01041e383e28f9301940308d95016a09841378d9b201236ea1f1c061016602943e481cb0fca01946ca805704da0b240ce8f7307c6214a3f2c07700f235f40c58d908f9301940308d9500ae0cac6cd8261019a0b240ce8f7305d21f22361c6c315ae1efc271478f80c21f941be804106fe367441f878e8fcb0e1c020470f9d223a142bd8e5a8df3018c0ae4229833e10b40934041908e08a40204103814a009c00c809506ce05f408144f1871a3a5a114c22902b22282114c15906fa009c00c82290722289a081c40b0205010603081531b3e225c03080410fc90b8632482e0808301841be802700320104205840f06ce36a2020c06101f602cc0118d810e1e35ec0208d8f031605d2020c06101f636043878d7b014a006404a806100c6362c06e8197024e1b547a88f630e1e35ec05b817d0206059c0208da91ac636bc2418db3014a1be4030831f016e02cc0c8868109e2137a387c06100c6362c06e8db11b1e065c3878dac9b6302cc01181e29b0311040318ad710ca10dc26084d303f221a422a8874912f054c03080631b160df42128d811b6210a41c58db3112e36a26d6c03d02fe040a44bc0fb016e02cc44b86c29b13009c00c84b906cd360603081591b3d1d966da837f1b5910662f98ed682a71d9420c806102a635c46cf489580c601841bf8d8882a7106444a81531b013666322843e8ecb0e341c38419112a39d40a98e04883322540ac841884ab09543b283c08d471a8c1f54d8d86fa20fa6bfc5bd0a6535a6031861b0c1e10fa20cc89500c235a420c8d7f070e37fa6c1c61f0c2610fa6bbc62f0c9d22566bb82bf112a0e1c1c88e06912b018444a8d829aef35dc1c383911cf936161c3838500c236e26bbc0611b3e0e146d04d758b661a021e0c0b5014a0aa219ec0b700c2009c81b83c1067934062548d009ae30dfc6ce466b8c9e19ac3ce4d6986fa1b0a66ecdb1144f0e3474a48a187223a7a44bcad709c522561c28d84910f1cac7c68ef11f2a002c093488389f6167c28c48738c36183c21d46b389f2145a2a7c26d0d65152e2a7860f0a95211e0308d9f1d3a0df4740883f804e006411448378c561a223f2c1591b611f8624b84de8fbf11641b3434f816e009c1a747db86760ea2397c19719b91b0e013801906cd0dce25a8680869f16ac1dd41f98fbe07e41b9865b069e1f6c237837d016a02940328061004e00643618d9f1c923a741b5855f0fca0aa439746c386fa01840138019070e0dfc3618d9c8fb70df432d8061004e0064237846510f61f842ac855f0fb51f863f08837016a0294030889705520a346cc83871cc91f6e44a836b06e21f3674e8d9e8f1f01846d24015802a001c3c747cb80c601846c64373869e35dc3ef80b701661194270434f83f21f7c1798d6f06e635c41a7437388ee1f7a0fcc2f10fbe11bc34781f90cbe220c747434f88ee1fe20ffc5b10a5507e60fc814f0fbd07e63ef847703f21f7c2208027003207fc6c0836b0aaa157c232837307c20d3c439437390f622541b88dfe869f225c4508887095a0fc47958f03197107fe0fc87df088220f441c8465095a3c8441d41f99aea00e40de87df08ee032c2208057004e006475081ff0ab215541b58e9d0f9620f441c806b0f9a1f6c423883f095a1ab407e85a309d635a43af87f9144e07e41a7801683ff1f7c6ba80391d42018c23284770196015c7568e7f1c3e0e1c06e87cb00d620ec42086ab06e615f40ff8d690ff13ab605b80b309c13a863ef8465016e02cc03284e11c9d35d63ef80b7016601842328d749b0336041c3838d1c0936060308d8306fe360274ec387071a39d26dec5a30ce935de03088719d420e1c6de480380c236dc1c38e9c8fbf35dc3ef47e58ac6157c3ed83e10fc910461f884108fbf1f7c1798e888fbf1f7475982f10d1e198431f861319de35a478a8ead0fbe200c22188709d67018c03082f302ba044476f4d698c860b9c6b44ead80ca35dc7274e01851a0ca21c1c337070521c643881fd0ffd200e40181fd1129220e05b80b30c8213823efc883100207f43ef4d77816e02cc03184e109be19041ff843a9aeb13846d14d739d4214bc7544d71862a20b269acd350c26053c78e4d6f80ca018c16b4d6d849e0a8a6b5c4b70d0135a6032806305620b726b3c5030a991cbe0308d9f042e39922cbc6390b2e3caa34dc6b10e560e1c39742038d36080a1c0c33707020dd26b2c0ab015217726b1c341077135860f0820c8bff120c0b545fb8bf619ec2ff4d5f831a329a2c4c3db0b12)) (q (ReplayFast.packedGroup 6 0x389605584e29c330d445dc465b9c32196c712502d897a1072815c44b18791eae31187aaa04f191431087e18a1a1f82812cf890069407e01981f49e573cac28c501d889611445264d038b3e340a7bec4010a1a3df2760c6a90ca9340e3278ec11a05146e23b851aa037021481d50198dca33227a7c68b0c860b9c7a7501780a2074280ac28d0bcd118623086629f5313147d4501389f6160279fc1fd0a69102601984089e7b3cf479f4efd8c4a3bf2360c6c10a3d358613e8d60a02302ac270500f88023b32806c3dd09b5402e1468a1498df16942de8c6ea0130a2c144899aa0070bbc7e34fff8ac63f927fec2890bcd3fee20086209ff316ec7d14ff79ea21c9a7fac2e71e511d4e3a984889fcb11dc17a8ee49fc3131c7504b038d1e110c2278b0317a125ae146896a9fbf0b84027819292e30a344b84fdd86c214aa7ecc2ed0cc52f363198bcc9faf0a2c2f34ad18c162b427e9c3d907753c162818f0492fb16c44be4fcb9e0a3f0e13e820c8e3b07647db457d8afa1c741aa4f6f9ede3f0a7e4c5a113d13f165fe85a114753af61f98ebc85c31bfc0c9413382660b827e1cbf7094e2fd2155c503055539fe60b85a1147d33de1f98cf69a9f30842d08a4098df0a247d14c5385120922622cae3089e2aaa5c5cb8b08aa2d8a560cac108a62a8261dcc3b1a9e39fc6224c3b98763f0c6374c3b9876314c2268bbc9f87111c2298bc898df2f842228c6e988b31142248bc49f670f647d94d698166137c6b44fbf8b7619aa7dec6311f711dd604087749f7702f405582a69f73129c5584fb784e608d27d9c34107753ec62dd88369f333e642d0859d14913eb661b85a114953eae25e811308da108a7d4c4c717213e9e2d88b4a9f4733047ea4fa1898e112c3354ee388ee3b8a38ac71506513cb627c8cc90ece1ae43de869f0f4a3a8446a84271e593e667cc8c349f3b12bc4914f9b86820efa7ccc5a5148d3e5e2538c169f2712bc2538944830712bc0c14f91889611545e74ee1898a3b827c5cc1b094e30925cfcadb062a2e7a7c4c6470a1e18827c3c4cf098a31ba7c2cb7b094e2de27c1c4a7115923fe47e84a711fd31a62678c689f033b043274f7f8b62140c2a9852a9efb19143104f7b924e12bc6124f7788da10727bacc1d095e247a7b8cb7b095e23da7a3c4b507f2015402884209b5b16c47a34d338b6636b2661c59f1986353268cc5a70c151dbe1f883511a6634643b74f3b9e763e927b7c4a9095a30427b6c3db0bed3da626386889ecf1a7c3ce4f6189f218b47614dff89fa17046ff4f5b9ffe18027aac64705b92cee3138b3a9e9f156432f4f4b8c5a194204dc04d01353d1e345855f0bed3d162a9854b0bf6211c7f84f41888e11446344f3d8b3e3cf279dc0bd01563cea2bfc4fd0b8215fa79fcc290b4e291a79ec5a114853cee1518f0a9e733ce448b84af17ed3ce625684b112393cd602680949e573b0432a4f218b3e247a78dc55b0a953c2e1ed85fc9e1332342218c729e0b19142a34675898e19d2781c44712713bfe2238c6a9dfb13ec2cf81dd83ba146277cc63f0aa13bd632285509de70214758841b083a0d0408680348f331e642754ee1898e318a76fc455089a31aa424c003109120b6001882c8f5718bc3d54edd805e00c411d80bd20413b4605c80bb1da11c5e38b864e9db306bc05f4ed78c8a10d268ec4fd0c5a40f468e46c18d821dba76ac349068214aa768c23b00664082765cea100af015c3e14ec7880600d2762c45108a62f72759c45108a62f7a756c3db0bb13a562aa85031d293a8631985bd0d113a5631f854697d716ec2e08bea9d0b11dc1cd4c918b7617046484e7f889611545dd4e7587e6351a702c3f31a8e18ac7024e5b8806188270fc12d087d381e066808699ab33546d0475d8ea61d72702cf0b0ca1331e2cf8cc69bff0dc4299458589fa17042c24dbb86262d026dcc4c709d536d61898b569b670d4477e4db190ca2fba6d7c44f08862f3a6d6c29f0f952a5e3058a969b3f0ba416b46738b4619ca6cec4fb1b21366e315880c9b2b113c2288bf09b2318ac761477d84f617ea2c1c77d0b0520e600188389b1f11246204d8984f617e26bfc1df04f208ea6a7c44f08a2110c5e94d458b3a167c4ab47ab88961eaa12ac3d304a923563198d7e8d37032c34d45ff8c6a235214ac0cb0529066e0cd85fe9a67167c6a74d1b818e022a66fc1a719bd12361fa848c8917129c2454d138d2218023b6c0c70ed90ebe1e683ae8df709ac37d4d0d8972343241fc055107d1f261e287c88d8706ac36141538356054a688c2f51a6534262ce8d44997312b465c4b0388ca2c0a377c0c30ddd341e3468edc8c1b01e403e8d131a2201ec6848ffb1a0e40e468d86150c1a36223dac5ad0f69078629e81e088bb1a3422e4d8d8222352a250c2790941005629780149b170f7413d80be9b1314bc2a888588fe736243f885ad0fe536262da85af113936160eb820c9b03118c21b4d7b8b4e32f26bac275042532c61c48e54944f075c10842038c3e0b7200ac01504052256254889491433a1c749857b1cb9225e44b88a10b4630a2450cc35112f16742cf8c2a912b12c448d487b89721072434c5a31992146427d8c2e89e30e1c27848658b7a16ec5f448478c8e140c2a346eb908e1bac6dc4847870e22823c6c78d0bcd1bd606786f4907f) (ReplayFast.packedGroup 6 0x41323c3c6ff08420ff476646ff86b60fec21043b1905a000c18a8d8d0ff10d0e2d08b2684ff171c251425f8b422e020ddc6451cb504460de908f0dfe19e454b8d27037607b40f981bd208a0ec408882b5057a1dd413f8192822304442d881bb06861bfc33c8ca9152e349c0f981ed037a41141d88e7f0eea064c13f8efb01de14ac43990571ce237cc74f89751cc23a9c7168ea31d36097c02f83cd033e1e1a13fc1a304fe130433585b70bf50ec62d88b430a0e39d20ddc1110dfe19e40dd81bd0aa6349c3ba8193034636340f681f3152a130483b827f006241a47b78d0f171d09fe0f18ecd080a41020ddc5531a4e2a5c33c86ff0b6207cc0f68e7f1cea009c0188a670c320af415d8681032617b436181a320ea078c23c83b1037609fa533c6ff0cf2349c0de81f303da39d41a38031004e14840428553152e16c46548a670cd20ec434085ed19fa130454a900f208533f624e816d1cfe33f4054907c99fb12740b68d5294cf299c7d280bb07b233f273ac3bf07763aec7764d73810a422a693c5050b62349c5a1906c9aa706ec05f4d278a0a16c433c86670d0217b425180830f6a1bfc0f68233016a02f469383b9006204440d74d279d7641fc7664cfda0ea078c67e4ca982b23f1a4bace711be6090473f8e6084ff349c1ff8ca912ea05b4513827f017d2da618a831313c52a5e33c81bd0dfe16c454b8d491cea01a434085f516d217c47a24b699aca3d5c6b98d69068601a47ad8d490caa18ac3cf879d0eaa1ef45b480310a0e078c82084c109c2354c54a4d738222064a5b4c1f303da3b341b390690a56137c5b44d69814602bc1514b6983da339406b81f31d9a35a4085847903261bac0af8d8d16d20c4c75e904896d335cc5b44e758b6239d474c4f5b814a02d41514ebb821605bc0c94e998776141c5a14e758b6217d434086691f49352605e908892eb25d46a44a978cf22a5a702c27304ee128a59cccd309452a5e28286670b621a042fa85f1131b2d0c3da498984e608ca33cc4bd097619e40de8b388cf319e40de908e8cf319f42d88989212219f425284b7097619e44c485b11b1a2a5a4c4c4bb0cf206f425b867d0b620a047838f5b0aa6363454a907b208d19e625d84bd096e19e433e81bd0b62141474c908d20da17f41d18085077216dc0138e750caa1ea43648ebb00ae0c4c70282b1201e3f9c4c4898c9ceb19543cf87551ce942462a98600a0f341e45c24e7596f62de473a8b7496732e2c59c83151b1a2a72847cd8d153141de4168003062a1fe27abc0b91ead411e5c29077208e3fb40fe831b15fd35966b2875aa11302ac1514d1b807e346a73fc1d904712a5e84486550f4a1af42fe85b70cd62e3c3158623098a39fc51f8a97060e29e45a3898b169213f479f508d8b62172478587b49a1f188c2628e7f163e28fc1838d0e9d33334c2d8850520da128c2f78b429b6f36dc3b68e98a1170d0401a4b8f9a9e422c5904b0f971e2c3c2298b30971f11445c7508b8c46343c1838a40a1132cac18d8abca10f037409350858c32400a81bd03700d1412e1a383b8958312f408f84210846187c0ac82c094cf17b48258a66953b2b0422a8a9ca01f354c838900ea107368473382171c9938960538e249313131c7f38988a10310b439746ff809a07c437f4e1f888210dc61d4d698c1e186c70f8d689c0b28245038e0514053af618a868714f229d475e8a7aa0db14142d8906d0f69354e1588d52a0ff0edc3da507d817e09fc6c68a26a0f71a1c75d507986262caa83bca8d098a2a3a75dc62b1faa3aec8244d699dda35a401a5069896e41a283ace890d0e3a32834c40702de41a4839cfd308fd41a625b9041093a0eec0b78eeca0973c2c7d24a9d953a2a842288aaaa08f2674262899a9caf3b345808e569f53191c4cc86209533411c54c4e5782160b02577c31b15dd35ce7d48b6d1ae6395a128c98304a12d462d8823920d21ed259ccb8b06262ce48258b50971f11545844b39971e0c4c59c50718c92396a836c49f03b241a624f85cb0465419e0858034a0cb28c42288a2ca0c70c4c5004b0185660ad401a4a9596022a5282fc6231a1d266615b899894cf17b40348680947328e4533844f14b541761ff904093330ae401a498993120c4c4cc4983862a0c6c4c1505984fa083a82bc4d9096e11fc0b684e107ba17ea148ce3f1cbe394c1488e2295332c1418d8a9898cf131c6334d5d82860b5a580c66b0626357254ac66b152a0c6c5804a95952a17045494b019602170457f50559b4a39ac829c2171ca14146324840305721882824d0490d11413625e8eb1006a043420e47b789761eda825c44f163106be0c981af03c5412618a831314f6131453c4f2f8c923cba4bac97508f13cde1898f36988b31145624ba388a229d25c5cb8b16e62e3c2278ba297172e2c229845116d131b62298b0a97bf3144636844517bd064634b81910d012a26544831b15e9411e18a8abca08b000c4168313102103ae07580ed0c4140be315902ea087069c2704ed983763b62820c4b708f940fe17682d8a07709dc154503987c22ec202bc057106d40d625d879686db0064013806106da0e72819d03308a6111c5e75033978211346204b8796c611345c350318b76330432a47538ea6178a817c6350c6e2b3a798c63f0d1a11c47984cbf8c6a133c1fa8cbf0d11))) (q (q (ReplayFast.packedGroup 6 0x2c4219cc3c506720eaa103c52d04f2371403d82751b8e09f46eb805b04ba02f405c80cd0796179436590010d3a3d8c2e2857b0d0e373c6e984e308f6125c6e08cb7060205aa008c19d00b60b240068f951f5e3ed40088206801b002c006871a9c0f179470350c7884a10b43c150c58a823752671c42719c5430e03d82691f2943060a08dc8a17f0f1c6e64af7868a2bda2ecc3dd0bb142e605480ab0bb5338e0a18dd08f0704dc6df46d9865637220adc387070a056c6bc4683a17a370c0eb80cd0db21cec3c18f8d0d060f5402f838707da42e42968ce91b8a338c0ce8dbf04220b446e450b9870e0f5437b904f06f242e46e784c920ee374a6b6c2731ad942f600a90bb9af209be0aa8dc882b737440ad8dc8802b03341378217070e005283bc3c721761e0c7c68377066e41dc6e550bb84ca179406683c70b8a15c485e83771f1a1cfc1f684e50d8642ea85ec3351fa541de83b8497217706646e050b9801e09942f280cd078e017c043453f99d2371229dc53f0a7536ae1bf83871b552a4e5498a9106362bf2549c31514fb0c4c53e4a7f95260c5453f50b796d2279418d89fc97472a6485b831314f60c545d150b79512114485aca8f06362bea098c13102b933ce0618cf287af032c1c883ed07ae01aa859c63f1a3b171c68e50b1996a221c857c01306e942b66ba81df04fd29ee189831514f542ae5b0831314e20c5457850a9862626125e6c635179929fe1898a7e891f123c83b487d89622fea409c313102521ae04280830e45219e433844708a221f2433c867089621aa656c3f1088e104a42ac69119591fde25c84670fed214642a84a710a121ee233887a836301fc04181b088c30bcc23050a78cd212cc34050a58b5e1cda851c6130c3a151a850c4b308fd345605880af010a020c68a43a5816202bc2ec83a50bb93e062dd8e5a9a9b3e046a6509f895e12b449748ff91fe12bc2558b969f2f3e5c6104f93810602143944c7d9f26253c2558c7ca13b0c3c257860a89a7168c2f3445b88b6134c27a509b839211e2773c4971dcd33162d18cc489130bec244482390463d5a84cc19d210d425e27c8cf89113032c01d40418082222284acc450bed424e2d790918a16128a79fc63b1e7d32ae1098d750bf11ee676a83ba8e270b9c655470b8f721c2a111c3070445007e00f8712953b2a7401a4c4587ba311252cc967051a2962792c6491e490dce3348372a11f131441b40cf8086033a846d037068201a2845c053083509fe285827e81db03a4076849ca11312f42104e378b8e1e2257fc07b00f238da549caff06362a4a00ac3d5002941fe061806ca0fb09ec11d4dbb8c4e12c43054b959b762e52392c5d90e4a176a070c0e1024d41ee0f28232a0ef0f646b1507188f605d2837c64d0add418619d83cd06ed415e01b806a8d0b1a1435f41df83be09e4106504d83a2412615882e300a20b02823c27720c210f279dc5ad1e7516fe2df84cb0d11084e13e8212a08b0f141f444618c821182820cb01006a041c1604ec187e2111c76047bb85621eea809c11908da107a7fdc11f1e513fce31685c10d110d2630d849d08fe0d247e94fef87b20ee2785c11f15ad34f62de8cbd0ed22d3e3c58d3c95bb2d3c18d8adc9a3b142c2a44d099e1617241ef458183ee0b62299c403087512061718f28879f07c443f432389560756184860a838316ec315862309fa3f5402b8fa31cb61e7c3d281a1051a0a141478f490d7a070468485810a6614d41e7805f067607f436581d502ee347424083a883ab0bf40ea83231fdd35ce02a8d728f770b943dd4e75888e39d432a4f778a5e3a027b9c1a302e53dbe066906e87030f4c1c04f5b878e10ac1c04f57879a0cec1ba40ef81de054a367c0390d9d04a60cf81289e77141425147e5896a1f92791c2c91c991fd618987f49df70e8c1ef483b800620ea6cfc06500c6367a3e7c4af0f9d3b160b08ff29d7b12f40898f769d7711b456b487990a6131c26288789d730d744be4ea7895a11443cc4ea388da395a354c6a90c9d3a662d98693053e17e273ac79f0e8a1042738c7c11cc31da46644e5b851216947d14e5786ba328244cc35d1a5521d6212804110ea110c44c4183861a060a20cc63308311a6e1e3869a84ff16ac13f4e2d8b3e404a6a6c59f1a99328625a8ca09be7190c75c4dbd8c4a36f26a9c05b1ee51d061278740910f016c443403b871a00ec035472f80f21cba693c0471e4534663128d189a1f118c1d04cfd8c4a182a14ec29d053202fa654c7690a3d320609b82b50581319e234887a988b09dc66d4b8f895e13aa5c3cec5178211546274b6f817202ec2ec4b0f894612842a84a9d933241c254bc6110c2603e2067c0cf012d2a56283835b0a55299e5b685c116dd25d6324843a920f187430782da907b191c2a6482d953a3112088c1f102211efe7c38c6719011ede200834a8f0f19247fd467983e6395a1b1c5270695092615889068223044422086790b62092408f87bf083a185c3db83631092000c41e844b10751dd641c800308a220f2124c111037a09240df8b8b1b1a0c546224249837e04440de8b8b06262c3a111c22304910ec65c3844708a62d92088c3b10b62044434881bd0f6e19a479d85b100d21eda1d8c1110b62199c3db4111822206f41d883638cf2047c3ba87870dfe0d8c0f68e5702b2) (ReplayFast.packedGroup 6 0x3600380a904de35e410b820d1b85002e005800d1b8500ee2778200801b003403c8dc100fa373c03d8dc5000e02ac6658dd519d2372429e8647059e188424c904a801b43046df819d000e0304054826f1af201647ca8f8d001a372c6708dcd0a5a0042006c007014a028c0068ccb1b920b3c16981d715ed002e16190c11b7e067400380c104de35e402c854f042e37546e3800580161b7c6a986ab000a1b72005c007218236fc060826f1af201ec0058dc5024a20fc7788dcb0d6200ea003cdcd00b601b46e1826104de35e410b90cf058a00540038387078e375c0378dc5010609ec05f80631b7e06743e380591ed501be0368dc300f60f1c1378d79070e016c1308217219e016486b8f6a80db016c867826f1af201640068ccb00ca01bc057825d04fa09e46eb8dc500f60f2c2f28dcd070e37540eb868300da14b42a185c50d0e15ec6e48dd31b9e039483b8f8f1b9501b61378d7900b6433c037825d04fa375c13c8dc51b9a0f2c03d8dc902b201b2072c2bb15ed01be6ea805b04de35e41628ccb1b9a0f1c670852d0a82150c29e8dd704ca17946e486831b0a0b442e282cf1b7e15c43438621033a374c14a8dcf07b2125480d405b9b8e056c6e6806f058a03946e7805b1b8a020c1d685311b86018c6df826f1af20674136829480b73734037826f1af203946e7805b02ee370a02dc21f1b9a01bc1378d7901ca373c8278727035a056c6ea82c503c2016c29884331bae0204135857b075e370414a8163105105de13390d7052903966e683c704de35e41c390bb02b601bc6ea8059001a0b1404285311b8605dc36c819f1b8a03946e48dd721aa430c7c68fb506f21bec21282c305921e0a0cfc2c507820eb20bbc15b058a02142988dc31b9a01bc6ea85ef1b9205dc14f829b004a006403181f51b7e0b247a282e3100d05de6ea85ef1bae17cc2fa8ccb0d0209bc6bc8d6d1b8a40a46e983c7217601bc24783831b95056e6e6806f1baa09bc6bc80bd0db203941548dd70bbe056c6e783d91ba640a46b68dc482b709bc6bc83872176413c7c6873f208904a66728ff10aa64132072c5ef207501be0378dc31baa04a42f780e4825301bc6e18dd502521d3c07241299b9a01bc6e1823d0a5a14bc1e388db1bae04a41278dc48253374c85d826f1af2016403d8267039e06842e98fcf0ae2089a072cdd70a5e3732037c52d19c900461e3837f0e09001e6e68dc304c2017c85d83c30156003416290bd1bae0f6c1ee8dcf1ba601f419d815b00223f3c36f8f951e9a1aac7c68dd506ea431c21382c31ba2001c1cc8d788023067c6df826f19c635e40088f568013372416182d1001236fa036cdd10712289c1688dbf08560674858405b84fa15046ad400d806237340368dc1001a0f0c1e983cd0252374a006c05b21763734137815b1af20034008d0070d6a01ba006cdcd02b600446eb800d1ba603941ee806d1b8200c47ab81298252373a02dc0111bae016c6e1800d1ba6008c014826f188a35e410b8dc6802303948608dbf00b6370c85d82711b9a14bc00840e59b9a43046df871b1b91016e103800d1ba609e46e2827d1bae01ec13882751b8e433c8608dbf00b606743658177042202f406d82c501ca32d2108c06d1b82373423d8497075e373a103c06d1b8203dc018801d004600a40178ccb041a083c7d4853d1ba908061ec8ee683370f64094c4970771003685d8dcd01b643046df819b02523de40068dc3033e10b402d82711f5e430c6e28279040243320cdc00d1b860b0c8608dbf033e13040368dc101ee00bc108820d1b32081a006d0c11b7e0b246e6819b1bae14bc8608dbf033e10b413880db217600347d7419b8336371c8608dbf033e3734216827101b609dc85d8cb5040300bc03d807d21a237120cdd0c11b7e067c6e6842d04e2036c867853f1bae32d4017807b00fa37146e7827b047505ae1e9908080db01b46e190c11b7e065c03c8dcd04e2036c85d83c70592354a036c02f00da05ac86783e31b8d05ae0af806d033600bc37b816a833737348608023005200bc16283c307aa0f4c6eb8dd304fa085405f82b901f2101c2018e2480db42ec2968dd50a7a15040368dcd1bae0f540b5d0c11b7e01e40cb80db04e2354a036cdcd1bae0f548608dbf032e01e402d827101b600c401782c5058632dc6e390cf041a077c80086cb017a37147b19007060205ac23d8cbb2042373c19d819b06f603946e9400780da001c1004cb784ea00bc65b46f78586084229fd0bd1b9909c629f82711bad14fe865825d005e4312004c19d00b642ec00490d90d561abc7af86d3024a004c6e683c70dee430c296853ea1b342ec36ec06b070e3732004c19d0012001409286dd19ca401c29686f71b99435e6e490d5833a05046df502983420f54135807b21ae40a429790d4a05301ec13583d500be42ec36590070dbe1aac1c39028a1af017c85d86cb200e1b7c35583870a5a40a681486f69f1f0dfc7c748db8a5a236c86acce51b85236e296852f11b6375a443c88706e90b161628dcca177032c85d50cb84da370a162c2c5034a36fa399c37f0e650b161e390cb1b8609bc0d181a71af237046e980cb085a0b12869c69907cd43466e7823b8b1a08ea867c0c9217543363438dd6a18b431410750cb817243266a58d84996f0b0c106471b885605646e8469d8626)) (q (ReplayFast.packedGroup 6 0x187c1628e131c46349c70e4405880a00d2124c34704910e5e1cb8d1e9427245c4938919112a284a6bbc44708a2272a6aec1551ec9354e732842b1c2526964f089730516269268fc14b1a3e354a6adc03d02fe022a6a9c14b1a96052c51381551a77428c1604d278bca318268fc27d21910fb61e585e507d934260a58d4a98f30ac416d45d18a0a17442df4c619d6a325c63c844318c134062d78513045e128a67bc17f04091e4649284af184503e620380f88ef31ccc3c8877899cf020c6c54ce395422b7c1b88ac899bb114c2288a3080b7016c039443987fe10e266bce931eee394226acc010962249a1dac3b509a9332e1878a0299830f2c70344d58966135424d4089807a031412080df02fe022265dc0d11e69074e3c681d31ead32de61685a7149532d62f78f3a996706ac7ac4bd597aa1e7a64fc4511a01327606a809e99370f6c1dc4c878b3e366a629c5a3164517462e8878883d707ac7ee4205840a0c4c18d88cc97ab1d146804bc7964212bc4714b69963611445904b0b97fa16745ff4ae78c3a0ae47ee4549936e168c4dd426d95ce167c576426984da09a472041e58c3a184c30c861f03ca35fc83e854888fb11f423f442f87ea133c2174af786262c2a545cab1022f0c545bc41098212045c01a4a638b4a3f5a2fac6330be90b1632282c494c318d47b442238b42088a52fc3cb1edd27ee2d58d088fb700bc4fd478d879a1f6a38dc46d0f190ebe347871a85db1a4c1d7423b85da08ea399c3c70e650846322821084a7094c78f4a598ab242ca52bc0c320ad295601b907e8703109c1c047ad896a1eb23b1c5ad0ec5293e2d58e36835306a47a14a4d83f2217a517c0611a4d28b60ac8d5c9427189c68f49fb803a41a24f9c4bd1de527b62548cf693d70adc7c44971978e131c5ea496981a21e4a070c19701c1259e1a0836892c709ec2c6879a8407184410148df8b9a3d1246dc8db070a36aa46dccdd07160e446d447738b661dca29bc63d06e213e40fe85368afb13e4280857c91673c046bb483f8c7e3a546b3827d1b0920a63178ea6900f157469b47c787f23af23c6c11706be107a3c1c1110ad51d1e31387468ebb0d5c20d4753895605843a9473199821942396c4671cad1c8e1a68d2a8e3718fc78647058b7a13e479f46fb8aba3b8a37bc66907f23d1c38841258d26049236ec5a518a51b662ce90308d63397c6f782411cd91a163428c9d0b82327a342c5bb0b7a326a341c2e52082198e08a8f288beb13f469d42678512099a2f5c6250c4e2efa2dfc49f07be09ec2ed454fa12a180229cc2b1201d0cfe2a7833f0a7217ac22185f50b7e28bc2b18a5e8b7f17d478885bf0f7619ac2b1831513e517d617985f5088233bc34786630b7d19ae18a89e68cc71eec5b445f58b46110c517855d14c216f42f38e610f1516fe50a855d0b7e288a2f5c5390a9e110451685630aba294c52a86330b7a39c47b48ea1149a13042628641149e0ffc21a45398a7211442f589eb0636280a2f5c5390f76407229cca5b0886298c3dd85eb13f50cfe2a7833f08a2110c29c8a630bea1eec4fd45f5867e153c29c84510bd70c6c50945c5855e40f229cc4410a7218fc2ae8f0f142a0a344b145398886110429c8a2f14c2158c52f8969051a286c17589ed03fa106229ccf110a7225c451145398b7e0a344b185630a7225ba2dfcf11142a158c51085399ce213a4750433f8502153c2ef8a2d12ce2964147828514320cfc2b1855d14a629547888a4d1ce23f8219fc54f0b8a296c52a862d0ca21e7438387bd0f4a1af480e844b12ce1eec4f581fd0bd616dc29c85350c120cfc166819d0b7e221a2f5ca5512ce0b0c0fe8a2705de32ca2e2c54f145a296c80e855714a6168c2e2813313d618c4682879f0f3a1da43de85eb1dea13dc28c45eb8b6e13a434445c58a9e28b42ab8a530b46296c80e86450a8214f4529904d05de27ac31881771d862c3c27d8a568a9f113c272845506fa28e42248a4d1e2228641898a0286a70f1c1f4403f807e0d4c342808a88cb11946774547889635da29fc2430e4514c615886208a5f1a4c130450d8be217ac34042138a82084a24cc499116a0c14459449986160c1c46f4495861e0c24509447d82e605e40d5847c80a7014c396448f8b7638b2219c0df0d9d0f8e028804d03250f06158824920490ebe2d9837282eb03a40ba430181d205e2169c407080a3b32168c69104c10b3e58090370c410b16231843a852b15442db866a84f33cdc545427589d61d742434271a0723062137c3db1ac509ae017801d03e9099e2d285bd0f1a35ea130c667190d08ee23b86430cc5089e34985b3053e180210ac5cb0e610846286854682670ac409942079cba0c0471e41e185620b8c1998ce705b1073e186830511d1067e04283d919ad05de33d833282c7184430f82da82b741642514125853e0cca085c35d083e186c4be40e58b6e3cea05fc55b1d3101be308811f21120d3428f406d86163462006c01d02160b82005c61d0c1e0b62004c3c903421b7a003c5d30bb60f6c24f4005800a432c002826f1af2098c6e380091fe1001685f90c11b7e001c060826f1af201640ce800b1b8e01b46e182c9000a3752005c00b04de35e40378217001a075c6e1406f800e03041378d79218236fc0ce806d0a9e370a036c00b03ae001c02dc0a90419) (ReplayFast.packedGroup 6 0x18fc33044178d2217f214cc4b909e909d627f857c84a704646a141938c5e18c44004177860e0c2446440f581ea1b1c78a82b50c3e136c08c82ef02ee108402a80350dfe1dea0bbc17701ea05e422c844102323c5430f8c670a8a184c688861d0c320bbc79484db0cfe129425e84b5082e14ac0fa802109b2064c79e902f04a633ac3df8e8e84a70c1c184831b1161064e38d83b907b602f411984a282ef03d40bc845908da110408c8f150c3e319c2a286131a220ad430e82ef1e52136c0c9857304a60e8c6b98421094a12d40e2874f0aa240bc18d817719c60a6426282750f320fd45674299a05e2b6c5638271898e1e62129c4db02320bbc7948f150c3e184c688817908da064c2b986c7056a1874129856f0ad617bc2a842538a4e0d2c766419382f60ccc21086930a4e15ba0bbd02f157a195455887a70d8a1e743a68aeb085e2b2207acf15056a0bbc0f8817908da15143098d110df203d466981bd1ee6081a07ac2ef1e2a187c309861d1a2205e423686c7023207c437c80f51d323ca42a68a27056a136c0f784590882319c2a281bd193a41540bd8177028a0d346b983df08fa064c44b84d904a626f207ac1c5053204641778f291e2a187c3098d1102f211b436381f10df20ad426d81ef006a11642208c67013e03d2129c9b71dd6185c1848871115e246c26188aa83273e2c63e8f75136a3ef468140f58a9a289c30f861d0c26049439285d301760f741ed85af0e821eb41a5849f02f6415407a834d04a6064c4de865504e21e7c3368ca91ee909c63158271139627644ea8f2d13ad09c63cc84c504e10a6608c86c709b607bc17780a9053209ec397817704b605140de87928a9b187430986190c3e15346b090a28df304942b746c782320bbc79487fc8bcb15bc2a6417982320bbc79483cb0ffa05e21e5c0610df105e608c8f150c3e107c02a841d05de3c5c15a8ad702f215143098d1109b60f2c01a835b0bca1b1a3b2c0550ef51cbe13b817a8e370f7c24f827b20f51b1e33e856f0666334c10346178a3e3bac35c83090f4a341446745e580aa04940fa454583923c5430f85451642184c6888b2b0232108425a84a5083e11642208b1d163e130c45944f189e21d922a2cf150c26344459582ef0232136c7948f150c3e186430982b50ffa01542f28357160e2c84177811909b63ca478a861f0c32184c15a87fd00aa15142f2834103e20d3422a8a730c622c8c327879f0ed23314661851d16522c9c27c8a4f1649151608c805505de3ca43fe8f150c260ad430c861f09b6151430b85e5806a000c2f2461786b62c8a2f2c035145e018c408846d02b9151626d805520b5150e4f1830f11950f2e38d904106ae0f2a26dc2b31e2911ae2b1835d08d6197433d867d194510ee25e842287d7183c308846b0f65042e236810a87ab0c6c4f84073a03a29742238a50808b011403943c598763a2a1dec6c704450e5e64b8eb318a1022641683151715016e0eb80470112016c03980a919c20e5c63c43999d360dfc74f408d811a0faa1cbc0470112075c26d805a8113052c044400fa162003c443417581023afc12a8174858b0e5c1cd8151011109e61ea837884b3192421d88730c2e187c091408981123422108c287051a29b2106c6250c4e31620fbc3c507ce02367f1808c8323119c0b5c4b908450516758842082471e1c54e408982aa0222078c07902d5022602380f10aae0b0430f81d703a215040448123072e07dc03886fb07320ef46a581df1fe2083484980b9017a09741629013028a096c0c881c9037a13843c2821120ea31842f286871cd1064630c81910de908467418e6d1d1a38fc1e380cd08561cba0c8c1bf0321051611e81230b3605dc12c81451526084413c85e5153218ac76184fb17522d741888aec84f3354c7334211972a09e42f28a991fda260a0a2ce831d1a39ec6f7842b0ef103c60eb8cf68113075c02380610112151409d81450a860b0407882b1041a1ff482080b904fa084409b454582961514684cd4b144d1516044854502aa052c69d454584fa151419a8d8499ef0b046a58fc3214531e632383348a87289c26dc13b1a9502260448d09144d0dde04282490d050226044813f05ca150c63c433585ca31e2044c14b011109563348d788113018402381d7072e155c10680af079604fc12e80b903a215040ef90931fe214f42ae852d0112136c6ae807107320df4023806116020aec19a8255037e2e8c70e425583961e14272825506ed136e26081d7041a02f405c80af1fe20bbc160904102f606f430f8785069612747d243778d0e385a12ac0cd06ee38a47178e0d04aa389a044c061008e075c1cb820d015e0f2c09f8d27017a02e47f885410aba01c41de839901120bbc19982c102f61a540de84e10c3e1e1424e84da87973ac4809408980c2011c2ab81d10a82077c849853d072e02240aa81d7041a02f405782c12082187c7d2834a8113362c27281d7041a02f405c80af008e077c7f8813f0a8214f42a1852d06fa01843348d1f080a188416782bb0f0a0cd437a80891bb2382467b8df681130ddc6fc8ddd1c1a02247084377819a0f2c1f6873f1f1a0ddc70d4d8b83ae083405c80711a3e072a6bcc621080b101c2024d27858a100476344db89b638ac70a8d271c61347e0238ff1027e15042ae8071077a0e640aa8d5d037e))))) (q (q (q (q (ReplayFast.packedGroup 6 0x2ab425888d0977f26c425888a8976f19146b34bb5954e16844f3425b81a2096a5d8c4bd023e1bfc20e83fd065d28de51b830f12292eb64438ad6945728ac2d08bb69753039451985a117c9249649284ab18312e562558ab094430c3c5104b8b8956304a541c9f9060e2a0a51aca3517de168451b4a358b3a169451a4b3189622492587c30f061a2582580c2ef0c2d2bb6184830711452b9e226845318790a6e3498333036a0a6a20ac52308292b6e07389069593085c20d4a9d8b4a291254dc5b50f2d260e4c18c1e949b085c5264a6d80621a0a52ec1ed03e6085c80941eb8b6a07aa426cd7710990e5e22a8396949b04246334a2f89563052504c6670a0a41424fec451088e30120adcce902b51df611a82730ef927ce1ae8faa93b317246b142e985d204be09782d693872cb42258b30925b3c0c4964415882a18824decf3504b526660f686828a131424084499186160c344604983895a2fea41dc59f185d20ae2368ad71056328224cc49910760c2418789fc92eb00cc01081f492e331a463d49098fca0f6444348cba09a22ce09c82d691573e445ee488787f212d443cc47d01d211fa150c2a10c0121d6053901090e316ac2e385f690bf19a41fc8620873f085c33c42c5858a0e7a429d02b189921364df844b1385212e1858a089093405c16048419796111c5df483b861a126241cd08b083920c61718ffa9053131c4144259826a0962415c3570211207625884a91281082e105883c903712b45fc43c1880a0f02198c3311a951ffe1868dba8803100437c419383261ffc485480f8f3224220fcc1f91759200633484b30f2d1ffe0c984af17791fe61838d188feb0edc1ef47e192e213142678bc88a97077c2a547dd95360c6c58347cf82fe1db23dfc62519f11ece5da81fd134d1e56257880c8ecf0b943ca46a18ece1a8471647af842e10723ccc4ab17611e5608c8f288eef10843bac3fd07f607bc0f480348ee302a476d476188d2072a392c2bb0ec905161528e6a8007000c0a2471b8006339a12cc00304b105d6001817484ab000c12a440580061012091c00302450dde001837681eb000c07a4109800604220f5c00303d51c660018ae68d07000c341454f8006153a29fc0030a7d0b4e00182d2833f000c0cf46fd80061f8237cc003204d0b3e00182ce8783000c1e0421580060852343c0031ae519e60018fa88ca7000c3d7429d80060a7230bc003208118160018c448a8b000c76c4539800619e221fc0030a7110260018b008797000c4cc43bd800627ca1b0c00306c10eb600183ac86db000c66d434f80061e520d9c00303650a6e001829a867b000c774433180061bf2197c0031d99090e0018ece806b000c01a421780063ac20fcc4b11211064e25884ad121d046e3bb849a81cb169c2cf8a34816f142c58740b591060ef43b840b3805e1022052c307101901965e28e1917cd018e001824280c3087c072404182322b5a013c5ab0bf90096001811b20cd000e00187b303f2214c263861700063c44426402388e60e72001c0030fb90066349836e8007006442487b30046006430b806300c2214c001842510ea11e42a388390f3e12b41f88745082603ec177815c8007006441d80230032185c001802510a61dd430b82ef0ca61e9435e879f0e8a18c441c84ad004e104c1f7860700821304753404180060194031843f0c8a21040fe8f3f0d0e393a013c83901f63a9c260880f0581008e00c86170006008c012cd9f0ff1008e30b831b0a89006630b8d9f0046118c3d98853004a006440e40258046118c3d98853004a00662638018804b0c6c400401980460d3c2208019094a1ecc45988528047185c17786f90f66008c020871b069e1ecc30b82ef0df2008c42984511095008e30b8d9f10be185c17783cb01f6018c37c8019094a1ecc42980231b02130427587610f42194c30287fe8047064c03280631cfa393470e8799059210b440040198fea1be43d9802701661efc02088530c2e02dc03280610046006401280a506620cbc2709055016a07d429387cf073a053c16081730c3e127443c84eb0ec21e8432a8a4c816b019430b80a5065e018c16b80270f661efc02081f1016602dc270885300461f3c1b6814f058205cc30f849d10f220c452640a58c2e0bbc40d833d00ca018400c80250d02029482a852503ea08f438c837d00ca33cc6f382171bbd029605a80a51056095c0a78725054d20c60c987989037009c3d9881b0f7e02dc05980610046053c0ac82c102e6187c270849d10f2368a415c617067a02d40528019065a0cc412b82a71a2e1dea40dc7b3004e0104030861705de3682020c8750081009e03180271b01203e0318d82804f009c38dc61700ca018c17482030e35009e3d980b70166137c1ff87bf004611f4013880f0c2e0cf4196480f8f66214c30b806500c2118c1779083069e114440d831b0ffd0d3e415880e804f185c05a80a50cf60d3c01382a705de0cca013c0b7004e16bc1dd482d81f61202415c31b105520462d784a28feb0bbc30b47bf837a185a3d9c1c90c2d134e14684d28f5b12cc1684779896a26423a6c6911a2d1b1e2d786808c2f1b1c17286168e5f0274035472580c20e842b0836c8e37018c23189748df311b408c83ca8d8f35bc30bc831062a1fd22becf231c3915ce08f8d232111136e2588e74885f) (ReplayFast.packedGroup 6 0xbbc1b180ff036a053c19987850582050c0e286130cbe15a40f882a704ba0f841f288651c4638fc74180f11d2103fe17780ff0d1e0bbc32f856902ae149c2eb863d8f9a3a746b845d795520c6c58b43638d1e0bbc0da814f09c20b0405880bd0c26197c1b185688b2f237448a893f12b623cc49a82af07e213f4313859686c70bbc0a781c50582067c30f861d056a0d8c197426d92ae24fc49a8c510edd05e65c0826d02f10bde13b85d684db18f413682f70d8118f607a826d05ee317c63b84430c790bde07a8f1103920bdc6498c750886317217bcfe50ac63c4407a82f70b46210c64442f79fca158c17786fb0d1e0bdc6478d3d19110bde177844101ea1f6c7878fe50ac61bec78888430c4a0bdc2cc86e510d1210e62a844318e11b063dd86c084db09b461b46c195de2d7a136c2ef1fca11dc37d856303920bbc3478f27144e393407a87db05de1a3c3308613058235447938f110272387416482f715962b84136867482f32e0407a81790b52317c6ca863d839232522d4c0f51e22072423ac475179e2f042218bdc88eb11d46d7844518d511d66c78c4e82f330dc07ec0fd08de05e207ec2ef01fa0ab669a8ee481ff184c0a782c081fb0bbc07e83af1e1e174c3098e8d058215a4293814b19aa36c207ecf1108ea1f6c07e80ff17ba2f3c5e08bef17ca168c13a80fb1fea2c5418d8aa684eb0fc4218874681ff03f423a87db1e2230d41f08c6b189e32242d183510d8236ca07ec4750fb63c441778555172a16a44898bcf1782210c4228aa717d226b431383f10c7a07f40a782c1162a0ab429381f1144e0c247238a351bf63b2407f80fd04e92e560a784808b5311d461a83e11841145e31385a90d720d4428b860716750e5e759839717852e367b386509713300c255891896a72e342238b92962322dc2558a3e94e72c7c25588e2925f2de425588f691f323e42558b88903b207462384ab125d24ee61e84b11275223e67f87d50956223a3b2cb11167e37fc5a9447f87f21d941a0847e926712ac48e48af915e12ac4e846ff8dfe2f2c55c46ff8dfe29cc5e581bf178a1bfc0df8bcb12662334634493383e224ca539c9330dfe2f2c0df8c4d03e2094c7e48b951b3524ce5e58ab51266253e27d866d1b211bfe5e58a73176e12945568c45129e214408986fe976f2edc5398bcb03e231a67e48d9a976f2edc5394c4d83e223325dbcbcb03e229ba539cbcb12662ab46228f1902262abc317894f15ae1de4220834d1a9a2ad24a7cfb9156523365db88cc9267253c5e589331b35253e5e58a87060a29ca499c59f15691f6e49984ad0962253a37fc6ff0fb5215e041807f10ad287e2588c4c8f0b1e14634475d8aae1d724f2c9e508a2212e50f8305109522ee186830b1946111c45d4a138cda284a428ccff10a134ee63d84ab12952f2e18a8bca965b2c242268b2c97e72fdc2258bf29a4f310c2268bc295cf032c035484195ce2102626c4a911f90d5e3b48882832306440f48356943f313450f47e5995a2dda3b2c3f920e61f922eac669096617522b9c7650a7315cc685835b0a7117d60fe85f49a4715840884765823e1d942b94d1f87c2290266ec30506162802665ca1719830c1c5794ca3861a0c2c45c4b95972a23425dbc30d061622c25d8c5a121392b96651891a94a3031c6ad43ed819a0fb2094c29f025107062ce81c09473155c7824a1b8aae2eda50ccd0b176120ae67f882a87d7158c1f5420d8c460832132c265198120fe2aa883e925b24b451c426d84da168c2ce8ae4925b419466e845514a124a64968451089624a2478c8f10612332a478c8e5060e22e2462c8c5061e0c1c4784a03861222c2462ca0f061223124f2c9e514320c1c57a49e586160c1450148cd919a0c3c4f248fb94360c3c47d4a2594320c3c47c49059a3e289418789049a3f0c2c18688c49a1b3434579830911ed344618a8a749a1b0c3418288e29a1316cc42a4d038c8a18742a84909910e0eec05d8ca7121133e65498cf78b4e42da2c9c3571a190e5e3268396881b188c27d8cc3081a164a5d2cba518ae1ffc4ab4933989e12bc4994ce7988a0c547b84ce3894e12bc4a048d391a612c425488d691a72afc25588d2982f16ec5a7487b924612ac60b435f9f3a30821abc35f06ae042410b887a95db2bb4452830f12bd336e66d88ed061e282a66dc30706122302508ccdb11da0c3457e48c7942223cc18388c694230c241878a1099b70c1418489008ea716ec53043f587ea133c3a94ca99716247a509c895142612ac5fa4c97992e22a2651c4a71239325e25589b290fb21f44904c7d924612c45fe4a138ce2284a598cb3117fd314663e8935095e314263ec4ad096225423aec5031f962eda236c21708da1074236875d021125c67708970988311442258c409447288c6754be797ce2fe2511c6310c5a2ada429cf4110a528862d08c2e8567187415982b513230d844be481b90363072477c99114422402461c8ef11860c2450648ef861e0c1c47748a3961e229c18588a29207288c461830b1205288e186830f14452b0e56f8451158531a665382c0989b0c1c57d47db8fb60cba556cab3095a2ab2012c02508120b02537ca6f06160c144f14a6f94de0c1c4f24c4591a212bc5594c1596ea12c447b4c05936a12bc4544be78962247a5e5c31b15e52f2608c8eba978b)) (q (ReplayFast.packedGroup 6 0x4c609884352106137c49683b717720e5e1cb8f81170d0af631e89a6832715bc1b28192848704a40f082ef0ada289c82a8257134d0786094800f020e045415e87fd0c8a1bf437c81bb0486075c2f241298d26003c094864903c104a61d781290d260bbc07a800f0766135c1d643b387660b0430f861310110ece09c814f086d0ebe17787fd05350eb625f8d170f621f741b285f309e10e1e18d898486d7199c28581bb8376100401a4347871a0e1c737419d8ad60672196c9b507c226ea007c1bd01ea003a195c5c70a9609fa16ec5c7016d0b26327879d0f7a0c6c41b8b150b762c5a156c97915562aa44f38f81154d084e0ef82131e750a061408d9284ef13c40dac1b51d2509a66728332836b2fac6d8414d881205320c9c2770fb905ce347842e80cf1364134400f993a003a015ce7d06fe39da007c067032605cc083811505de003c2d581c5036a0494156821500563e4c0fa42ad8446020c40180631319064e0078067055a0bbc34981c5036a426c0c98051020e0ccc17785ab053e17bc111808303b2200c1d6861707661ed2156c2ef0d2616ac0e281b50592053c330860f1a5a0ab2164c5ab09023c743fe861d055b08542518cd30f950a76401822285030e1c7244007800e128a134c7e11d1108de13d823280cf019c0bd85968447128c22f808500c5067627887dc82f70bc4156406785de067484d856f0a4e07cc0f881ed001e3e4c2b6817b036a072430b8193187603ec15e82230942420c79c80668447199c3948f3b068e14ea0cec17b05e21a3c199417b801e0364669819d02f615ba0cec1f1033905ee06c832b036a05ec0a783af065a15a40cec74f1e7505ee2408f1d1fe218740bd874f1e763be42b4417b8b5e07c43a084a30ad202142e7829c80cf236c0ce400f993a019c007817b02e70bbc16086130d4a05ca0bdc2ef001e07140a781b50f0205ea007cc9d001d064e79483c4801f019c007812985de34a2007c00f05de04a40b9cf29039211e40da83c4825304e4033829f02e604a400782ef0392053c61d819305ae15f455589e7119e2a8454f8bb5061e1eaa0cec9ab13523b044d7417380ce0a7c02880b505de18f205ac52705b9003e03382ef1a52072400787db0b52019c2af82ef053e02d478e88c50e4a18f45e785eb17ba2ea433a40b580ce0a7c0e4800f0fb616a42af80fb00a20b7405a8bcf17822f745d48274816b053c46d400f80ce0bbc34981730666110478786131e3a014417786931e4e03c42af855905020a7c7e882dd100604e43fe829b11b602d43d9844111b60f0c6ef8e0f1b26392413480c308560674007417380ce157c177869302e63c9c78780f10c263c74028817905ba04e4199828111b615f405a417985de04920b9c06705de1a4c19980670ab2157c0bc82ef029e1dec0268f1d0e4a186432b81730d2603c413581c9050217cc3d881431ee6088c31e80b5046e0b2432d8d871bb61f3c70542379c8e377c6c987cf1c6502d64f38aa3016a29c2111c4a50c7a17ac5d48223177a2eec47886748447088c1f88bae8447104c5e687490d7208dc35e88830eca088c519417985de0494033cc9d00cd03f68198c7718be11145f840678392019c0bc80fd08ea15ea0bcc0fd02f20bbc2b68363036a0dac1e2cc8102b90dae07e81790ade149c03387db01f6236c5e78bc11d822fc20bcc067064a19340bc432d85de3b941d781f10ad103f607e909a85bb407c1b540fd8882019c07e42d386120fd20b9c2ef09020ac4826813d05b903c67f8833280cf327407883e500ce05ca0bdc1c9078905ce0e482ef0891019e1f2855503e20bbc078864d0a4e06d40e48c3b00ce05ec79c8f990c5633ac0f981ed03e20bbc46d8a371f7e13043f08cf50c2e0b4c01881730939019e1f280f10c9a072461d80670aaa149429381f105020cb4252862b11b628d467586d9146d165e0e48479187615ee1778e8a8aab072417783e501e241bc224c64d07890f96078864d21350dc64f089af07c2276a1b1c481027231e219fc24f0e390c7e32382d885ff1a1c1a081ed06d5001601c803700090a9e7548e630af63a92148c2ff06fe0c7a13bcda5071a39e2136cc73099e320a12bcda5070e3a020a6c109058103fe34f874281e3072417780f1187611e461c80ff17a62f842dd84c71d1a3a245b783dd09c103fe7558c3881e30bbc34780f11e1e0ebc30985d30582052c07f8c911d1a35646d38bdf0b3a05340c98bdb121e34f460b8bd90c1607c41878a30829b0e2474140ff85de1a3c0788f0f0c260b0407d83af0ba63b9407f859d07c2064c4328e8d1ab215a40f8833f029a0a042f3878b1762182c48685ff121503fe1778f0f0c260b040a583af1dca03fc5e18beb16063a3207fc2ef01fe3354293856881ff113c2248c4281e32e54220868f05de03c407f8d370aaa351412b826d12960d5c60b426d8d1e0bbc1f088cf121a242c47085eb122218dc1f884fb0b8a305a12bc26d122903fe07882ef0ba603fc487894d127232441b88e8281ff174c07884410d1e0bbc0da83330286334c7f8878501fe16ec14840ff927e131c2cb40f18d1e0bbc0788d37036a053c19982c1038a1e1430f86190c3a3fc477c82771d5a17643a783d104ae12fc19640f18d1e0bbc2e980f1192206d40a783331c063f443c28def02fe38fa078c5d30d1e) (ReplayFast.packedGroup 6 0x19c4337891d03aa2c8205fc58703d221e405f84d7094a11ac79c885106be14bc3158791198a0d3411f827710c902fe2c385150b3e02fc4dc88970c562ae4113865110761e940fe84f90d7a14d42db8d32817f003c2c38549017e20222a4c515144e168c2c3864d0a920bbc0928c310ace34e42f245498a2a161c0bc85488b0f21e43728587093233dc67384d68dcb145479e835f1086135a1afcd9d06bd161e07a85150b0e21e44438f3909ae1b941838309116d221e007819d0d26156c438458781ea21e47ea85870f3d08fe11f8778844f003c2ad8226817f171c05f45cd8b9a3c6a43cc1c901412196468831b11c5213649081d51649210e31588431d860c3c27d8a46908b2f5432a482b87f227ac41548438c56331c4914819947612c445b424387f2090a23fc4b508fd17462d685d088b71a4422d446b894e24ca1f5c3eb08d505d630f81748e33168c69e45d1817a174215bc2b70e3120262f285a306362ca226bc4d71019161e3b48587130629143fc8b248b0f35ec2c346f98df226da24dc081010a126a22dc4b308b50aa606c82a88feb2cb42238c6c8fdf19a467f83f90cf104d609a82da8f171e2c2238b0a83ef031c0fb47db8b4a285a3e7c5b71df51f361af892303aa2c9a3dbcedf1155097e12f8a168f6714142d6849f13b23cea3c5c78b0b3a302a3c5cb0b088e30323c2cf81177d1e062ce8ff88ef72eb456b8ca1068224220d7c4bd003a04740d7476fa1423ecc24e42098382230a003c209000d1d263a48aba8ecb26a422689be8e9316944f447438b4a2902046c0c701191d060db81c704291cde096864a82bb05740d28136852b193414a43ad875a42aa398c681037e1a5a392c691214d1ba6481890503821ba238ec5a713d11be62d389648def03d45f346e594020c3c47146d996461b0618d8ab48d730d0c50042dd8b560b72352c98919691a860e48f388d0f075448c465b863627a232bc19d1b35194e79d87b5046602f46b145398a72280220ac87d177e2cc40e08c7c83c7105437b416f82de06bc02681e2842308444d2464592c216844d141778b5e05da1a4c67d069106c605180af055206c230ec5b10ac2344a1fbc45907ed08461088bab0422187208ac107022a00d231bc5a504970a24125457b8b4a15ea170c6a1110505be1f182e0801b12dc0b7800c8a73169459444158a72286456082bb0829112682f84491019150e2a18307140518761448a288c3307f45a34603850e1c5a2f9c9270956306a2f5c2bb2105164e2c98c248b8b171456245e79e1231622e2c5c5159d17962d18aba8bb7168c594414d83de07a40a645d99dfe313a2ebc1ed0b5117162218ae28aab15544dd45bf909a276c4e78443138d16a632989908b2f1bfc54c45938886303a2c3c9e9063628022bec21718cd0a76135829c8af70a24398454b8a96292a2b7cce31a7515562d28964809f06bc0278fde865b40642cc4065865a0192210c34b00690da630d851106d210822a5c5a5187114fe0758034802b37d46f48d7d1be200546f1434586b60422081c345020514ee10a84a2869710141a5412f825e138a278c035076e14fa26dc2230106018c3fa8034878b043c0908035068a0f1211fc23f021110662c084188767349c223845317a10b2632682c90766111c47d44d78c06077224ac4f90a6911f61ee85be88df121c75783f31879117e4e1844708a22cf2224c62d0c622b0a027c04f03c510f657d84ad15e910d653d90b4885f169c520441d8b4e285a200cbf10b822fb21fac625212d0f9643e85bd16610a561028397052a136c54c40ed81da3f4c43c43d182420ab20e2c51303890f160908ac881432f2c05041c580c60714041822283c706bc04b80a703c50dc63348d6a856b0ad41b88c98838b174c031858b0b0e02bc0e243c399ba332a11cc58d04710ece45d830b061a23221ccc39907160e1474b434b876e0d2a1b8c5a318710cb6196837118b10ebe50f88f8875b2a64229839795120c4c688438790321fba1b8c35118590cb61a88c0085ff3aac5dc42f788de107433e86608593328c51242bd893a0f4433f8f6d07750ad62d18c2c855b085c2c94295955e0c545bb4277895e30420eec62503b9090e01884b5076e11f211fc3b7110d084e43388771136110c44541e19a2a048a0e2c51104463bb42ed41b5847e390a0cec19d0b4a168c521419d9856169c524400f993a003a0c9c1e903de0092007c1bd03920bbc112800e82ef1cdc1b5413182ee125447a41298a4e15aa007c1290f76003a094c00f1e2204c409482ef01ea07140f082c1056a334c6ba856d033a07cc0f88fbb036a0bfc39482f70326269c4508be91a722a9a0dacfbb0ada1d8c278843d0369078609881c5025203d417780510ada041c0ce81f11f7610f40f082ff0f6a064c0da41e1833a15b43b18276833b0d940ce41c5826204a417781e10582153417782c1001e3fc42b781f11a0607143a7413182520bbc098856d144e415419689a6832715b412b413185de090c16080f50252003c0c981f103e6153405a813104260ecc26082950c7a2ee415e82ad0c620b2215ec39712590a5614a838712f10a565768f991e72236c220905f06e104c600782ef04860b0430e812901ea187c309819303e607c43fe84090a9a02d43db8d0307b60af431e813108820ecc26082951771))) (q (q (ReplayFast.packedGroup 6 0x19fc16a811d03920b0409c86910c0209f416b86910c02159454c411d8d220b540468613056204741998a9885ab09bc14cc5ef074109be046814b193a055479482c10392184c28d8a98816b1a4414c837d016a327416e40b586fa1a4414c8c9d03e207cc05a86ea811b1a4414c808d06fa327416e86eb03e207cc1be80b5816a236a046c1c90d2213d425d808d0cfe180413782d504b609f4252849905ee0d2479e8d9a8693188c2b08fd51456202a17bc2e50e82002c43542d5810607643a0907c84df12ec05f87dd0c3a2a4a046c69109ea12ec65d85df09ca17bc06c826f001e32743ad823d0fba0b946f68da51d1e00dc1e4808c84df03642f7869109ea12ec65d84b309ca07243ad823d073609bc1d0815502960b5216ec37d06ca236a13ec54104fa338216acccd1d0e07dc6f6415f8232057c17b42cf8d1a3ada159c5a51ff90a8e09e908284e718fc2b44233801e2dc41898b1681cb09cc072800f0d3a2daa072c2330ba616dc0b7863509f209fc02b8fa11d86133c072859f17ae17545ee427f801e02ea119c56b04660b947494273801e2db41898b12846705bc31a84010ca21e7c3b4823317c6220c5f44233801e299c2e08313162905be57b816e843f0b9c28586670c8e3ca4680880900a214fa0b7c00f16c9057e30f8f1c8283299414389d281772dcc1898b18803302142d88ed500320efc1dc8763017a02ac05d83db0f6620ec2fd824f0d260a8a00cc5b11daa006404289988033050400c80a0800b001403541418b623b5466986690282124c2868f3b07761a0434981f11a9105060a085b11daa186c2828fd306920af20a0c1410be216c476a83db077621c41b98b430cd2143424881ff00aa02140af802f059e0acc0b781df822a2a5a0b7c0e705820b54179873682bf021419741418b623b540ff8cd3010a17dc0a08f3b0cfa1a4c05e80ab07b211fc24e8b43080e07ac15141418776141459c40e38b621a442fb83db0b1207fc3928d62816f164c600401f803e3634013404f897a2b5c816843b07fa013a048c5ed0bd1009e2c386fe803f007c3e680270a16191c3338530804f191c285886b0b8e0fe416e850b0cce3404048839e803f0cac28a850b149e171c13f81df0ab6007c4358159023e12f42b981ef06d1007e25e85510c2220e420d801f0779008e2a28561100601540238022802b005410f8027100609cc2ad8565037e39fc0a084b71e8e0f8c297815f1b1a2a4c54c862b01c627940b780b70e160c0a0b7c62b0c1202dc76182af0e39038e54c80e3016e1824157871d1e55038e32a879f016e1c240718302828339fc2d580271006014400e81d90466334c0b7827b0cfa17f2071c31b14dd02de05b8af319f2038c40d8f611305038e0718a0b1ec22832071c30b1746288a05bcb05062a2a12013c0150ac2076466980e30bf5005673f8273004e00542e38782802b009c0888015037e39fc2d58027100601540238f4719a612843e58d8d0fba02dc7e38141088233e421a8a93072e12b41a883c30cbd05061d685eb04a102de0ac88da802b009c0888803009a015401381bf1cfe04444018051008e16ac139817d0ad625d405b850b149e3fbc00783b91a9227ec33e8d8d028205640ef84370846236c61d87e11b6e005205bc8030ad601441608613016d15163488728885f10bc60e427383b21df42a285cb04e617ea2a2c1d90efa1ca434980831e0e17ec2e485448e5307641198cd31cfe172c2d585f8804f1ca4007868b03b235b41198e7f0b96009a394c0a9199d0cb62d1832c87bf018c1ef45d18e52174466747c5895a131c2218a610f8a1b14275423f8f3e1e743aa87bd047d001e674800702b50dfe00790a913290d4e1bf835283b71b4c7af842d07a642bc11440b38166076a3edc4af1b790aa670282a8864f0c9c0b147d59a3e29223dfc1190fed162e440886f113e3b04284c7d50962223c43743cb9e5201440f683cb087d0a2e145828714d10a2e4b7828b13b9141e3df8f288797141c09ac649079604d401a425b84b626f225cc7ab0bc23e82234c7db17050d6e25c8469149a085c1ad841a8473199c2d69034821716c42b08eb902162a5428440e381c6162c11c8b5090cb16942de8864910f158c11d486599da3ff2426c1d702b51f3e0eb87ce8d0b174c3428e7290870494826483b8b5608542fb482b8c8e09fc2508d1c8f7f190c3458661027a0cd23bcc2eb0ecb11dc007465f9676181c3df411d8d16159432f410d8ef20474086806308411b1e31285a30d8d145e2d185168d8f18e42de84c715a10bfe17f8c3888d727f45f9427795ca11ac13b44538eca111c22989aa8a7716ac29d43c18cd20f02153c4d9054d06be33386c6812302440d748098cce16bc12487888f9f416467285fc8f9b199c1248a4e8f2335fc16c46e58cd220aa354d093093e173c82543698b660da413085ed1a020f7c4b380028bcb187c091447d88fa0f7a2eccc410bb1161e0de80be8a932d641838a6a8a3b1d042fe435f8b4e07721a5c0cd1da508fe84787cf1a8d089e1a6851c830322bc2578f82817f02840c080bf0cde21e4312862b1faa3b0c3cf84fb0f99060607a862510f202fc7ea879f0b0e19bc3158ec3044e19c47b0884d214a1da428f834d0eaa181c27b81ef03d20bbc30b834b10ca075458d8b69163e1aa40c089ec844f) (ReplayFast.packedGroup 6 0x82009c0051c8e008400986ab1112012a009c425000a01547234005804200046fd80a31bbe01247248013018e05fc71981571b260a0400286ab0286383c0ed803b1c9d00860618ddf008a010c00880950042393c7268e49000237ec0558e3301be030c6ef817d0182028c72340458042393c1d1804480430f640008dfb015638cc06f80c31bbe393400880d51c8e013404c8097019e05f40108d930e1a10cc1dc86cd013a11ec38f404d8186377c02680d51c8e0f640008dfb015638cc06f80c31bbe3934008809502fa1c34366816901ae3e9423d8167013a065c3678e0f01b304fc6c940d78ae205f47198011033e08b41158e4081ab030c0518dde815703547278497035602ac0be8f588157393406a8e4f07b2125c6b18e47000237ec06b8e0f01ba1c343668f5f0155035e06a81a91c9d03560618ddf0316030c6ef83a30dea01166c980cb0089030e0008dfb018638cc0bf801281870e8c06b80d51c9e125c6c98e4d1c920e241ec80c3002605f40778eef01b2383a06bce4d1c920e147248e4d000237ec00980c702fa05fc719813f1c1e03643618e4f09d2035a06cc4e501ae393c24b815300623fba06bc3c703b61c0206acd93018601167268e4b000237ec6c98039072213a41e4806b07ae1aac7af80d701aa011206bcf5f1c960f6c7248e53084e16f413c40d59ac611ec6c98e4d072200046fd803900d61aac3ac84e90792392421381a109a1011672383811c9100fe411806a80270114009801109ba3942009c0011bf600f4723876d1a36364c35d86d100260e2c01f40139c8e346c35d86d10eda364c0008dfb007a004c01fce4d020200046fd80dd028d004e68d86bb0da2031c207870d002600fa022c0011bf600f46c982810089028e0088793010a0d040c981e68093028c0248d9308b20352024c4250682392402480c7000237ec01e806b078e1aac7af83750026029c34d8ef101c208a4719819b1c9d03561a080d480930d04724837d070a0a0472680490fbd0356024836681830e047fb870c816b035c1b7404b82ae364a01bc3851c99000672480c11c9a00dc008838500021cfc357804b1bbe295c05a40019c9203047268385078e052c6c9800109ca032c1f340c182a2364c7248281078e030472380cb006e000427280110f26377c52b80d1a1a61ad2060c00109ca030201bc037031e377a01bc14b02fa062471983ed1b26030c02c807701aa00dc06840d59b261aac1408a5681a3065c36981690dbe15dc18c8164808b295c061876a800304e47078037029e3934000842b1c9100067248001032e1dfc7194001829e3934022837d00020344355814b15ce364a068cf5f0da60dd400981268183222435a8699037102d60a58d9281573d6c72440a387263942022c14f023201147268c3b001e04cc0444045816a391c00880ab0146011426c847b1b26222435586d70f92392c1ec9042814702d472384250182028a055c64d0022393c0688641015601146c940ab9c9e39342748e4d084a02d4723838f08ae04e43a88e0f08721b4c05540d19c9a02d4723814b0272364c707838f085205ba05ac119016a3942060c011008902ae0708fdb1c65029e0a18e0e8147364c44486ab00ab3d7c3998e48806f0f1c7244011802203446ef4011806e391c05180ab01b202a41b68e4501aa364c0088e4d077e295c67986ab0d6a08f412086d70d32390416f879b1ca615c42c683391c9500de05180ab01b202a41b68e4501aa364c1df8cf3047a0904720805507c5004606a80d11bbe392406c83bf0156029c6c984ef1ca2004472381491c96337c26f842508f6074a008c0a3015602a41b68e45078e00dc22084c1077e030419b81f714aa091435d86bf1f1a1c8434c873300220d5452f83e90c7212544758cc8848b028c05580a906da391406086ef05120d4c39f8f8d19be109439941f7806e1ab435a8f9f0cee1a64377808b06aa0fa41f382450fb505261a0814881b307dc72480d91c9d0526293839319e103661d68e4b014e02a4055834f1bbe01dc06a8d9300b2036472283bf029208f41208e4112c6394c26682648293029c05480ab069e377c06a8d93006e016406c8e4509d239341e483bf01821bbc35d86bf1f1a1abc34c83bd14aa0fa42ef82850292132439983791c8e14b429383930ad10eb606c8e45014e02a4055834f1bbe03546c983c9077e0cec1d686ef0d761adc7c686d71eae130c1d443ad877e0304054823d048239043cd857107561cd436b86af0e76295414483e883ef393c0688ddf01aa03641d681f71c950eb606a8d9301b239141d683c9077e03041f3873d1f3e1bbc11e824107750fb609c8e0e875b394c1d680d91c890eb61df83ed0e7e1abc06a83ac87c7200c2938e50877b414c52a41f79b2600dc72283bf015207dc11e824107790efe06a8280828f051c70743bd999e39021ddc9631c810eb652b8d928353125c0d4439f8c4a168c2f143698d16349217ac2f5037a3ce21b2c4e71f610cce1788807001d0bd617a8d8d1e710bde321903e85eb2ab418d831508790b767688f3285ab12f408f8776853315843d9876284ff35fc137c48105c622ca08ec2f50df502d62938364811b1a4405a811d011a3c9c3ee408d811a047405a827e823b09bc14c811d011a1a4427a867f0c0215940e482e515310476046869109ea)) (q (ReplayFast.packedGroup 6 0x7f4613409785e61bea026c04d02ba057c04b831b023a2adc23b82ea812f05740af804d062602845bf855d04750136184816502ce05a40af8c33009a025c600404d861212bc2638635088605fc3e086890bc201320bfc7451b7610442cd872282d30c240b28313001e2e120b3c30902ca12bc2ef84e5185a0ad431286c706360b4c6198abd1836013460086e505fd059625784b8812f057c18484af1d4605940b08ec5197e1d5c2dd87a10a8e30cc04b8c3682cb12e460d415f861212bc2de8fe10d8e1f043e187550f423b142a387c502be306c6168ea31801057e2de84af06121b1c7f087c10f8a1d54762815f02ca0c4c5ba415f82be05961f58bc91825057e7ff8bf882bb0f84189800f16c1054e68582d4829f18a413982ce81873d3c06141498c4a1c0a0a3c28d0f01050e3178270827f18c42bd41378cd20b72097c86b0a7504b6287820a8257214417a41278b3a305a090c3dd025d045633381e081db00c4076410f89661dba082c66903c504060f985d681f3142c0e240e3889605ba055cecb01561e5407140ef85ce141a071c1a10792098c1a540e18aa60caa06fccad17ed0366328879f0f4a1b8c35380d78dce018453140d586b234aa05ec0bd0771034e2d58111002a0dc414c40d189020b8c067c84311650316513804681871a2c2ac85ab0b8e296485685f881830bcc0af40ab8b7a3e8a053c10f0242175a051c8310b0d02762828eb8812f0d7404b4099846e194a04bc5570ec5025618986b8811f157c691405d80ba02c4271405d9c4a0cf202cc08f00b2025402e82e50b2d017604780970b62154c348805d09e613b404685fd19ca016404a90790dfe22cc794408f811e025a045c5a11b35017604b8561001e07c404b80951a4601742a986910b6217f402c808b0ac2327429381ed03e60d6c24c809905221d3204ccd230ac202645dc405d812e158464e855300b21a442ef84e5067e17bc67280d300ba345a04cc1f90691017633480691ea60b2c149829720d60e9c18e807b018e017435140978b621a4404b84f30d02038c03440978b621a4404b84ed0a9e18042fb808500d2143204bc5b10d2202342fb40958b62157c04b852b00b21a446d68099012a0e942a7808c813301a41ed908c812f157c34886150c1e197404ac4f31f4d023e2b0800e811702bc05885dc80e3003c5b08313160d01ae50a831313fd01662d881f11f2641b407181ed0d4a1a4428e405583b208d47db8d88809b110c3138674809706440f483d080930fcc11f404783fa0002022c6431fb1010e3168b8d0a6900fe3458cee807b156c1d0403b851a168c67e86f10b02086201bca270001008627c835e802f066486140059a1e016c010801706b20014197402182661ff200bc46307350016230805b143600142918529002e008401b8395025a36042998613007611f42e9815519ad00ee0968031005200bc1ec8d63033600ea01bc047072a00dc0188029005e30cc37f812d1b0214cc23e819b0c260f646b1803b822a03e201bc029005e0962010c04700230bbc0084017806200a40178047160200141ca8403006200a40178461025a01c47928d810a66165c0ef81ab033608543da4005800a011c008c031005200bc30b400588c61d8c201805b143611840968f2510e607fc0f882ef054a1bfc10886848003005c0088e49000a392c0008dfb027e364c1408039019600fa00bce4900423934008813f1b260e240008dfb0072069421280051c960f34065803b00d6110c3568f51002e04dc06d8104802f39240108e4d0022005c01e813f1b260e240008dfb0072032c03586ab0d5a3e7c36b84271c9e10940218e47025600dc00881a51c92001472580011bf6294471990710f1900f672480211c9a00440028e4b079a13941c280d9007700046fd803901960344035403792d2377a010c1430021005e0088143002e10940008037003a00840ae4037884a00440d28021026e00bc0148031004900860008f28802f04fc008ce491c1e0084008842b02ae3932008c0011bf6383c06e80051c96392419d83cd00be01f402286d5035a3e7c3c683ab08f615c40088e4f090638cc01b817d0316377c01e808b018a023c00b8e45047a07341108fb71c8100de0d18f58802339240028e4b06760f34707803b06f6011436a81ad075613f43c6847b0db606547cf8f631eae00440d380490e3639040258037009a32cc719404d864a16dc0028e4b1a4212142bc863b058e1652025c1a700221c6c72080011bf603740be804b0e9638ca025c17d000237ec040818b0c0a377c722803d018a022a024ce49000a392c19d83cd1c1e00ec1bd80450daa06b41d585c11ca500de0d38011039613bc01b40459c1e000484c8dfa807700046fd872b1de24262010ce0f1c92001472580011bf6364c01c803b050200847ab403b9b26383c7248425085a10ac7278e4d050213bc0d380011bf600e40028e4b1c920cec1e680cb00d61aac35a8f5f0dae1a64830878d075600ec1f44043834e001472583cd1112032c35586b507061b5c34c83390f92411401dc5b908f6403472940218e56401c77886b50e5e421a009c55906d100167248021014e0f1c010801300860014723803b1b26222435586d30d5e032c02c80110452393c2778201033e38cc12e8079032e3e52021c0011bf60374053403b82ae) (ReplayFast.packedGroup 6 0x191c321812900b6095a0c2d091186503fe29b80ff1b65030606081191949007600e801082ff04040f98010828305045ce40e983fa03a20bad00912d628720b9c477008d05ae0f7821682d307f409bc2f3006d04d6177803681d30a247f58d0481a30bc4199803680fb218c1ae8a5c80430c3c010407b8996170c02b4079895e1334275407582d601d203bc59d0c1501d603a8fd502d101d641981690f3e04d403a885d01d201dc068858680ef003c7a486e100fa01ec412831b100a0b8c03b889d04fe161472e855b10b101de24080fb0d2601e403b85ab0a5e1eb41b98371094a224c3dd886d0fa60614218887e81d31e7c3aa816901d204dc2c38172826f01e403b807b05c6120413f8de51c6a063418040e982d201e403e852f026e2094410858709164124171848101d22c8209bc16901a2161c18d880481d301e403d84bb060204944018e3480eb1e7c09b800f209207c424081ed10ba01d434985a90ac203a43948afe826f07c43848817026e0c6c3f4413780f201ec1838303055e1fea09ac833026a05a42c3813702e7201418d8824826f07c43f6879f0dc605ca09ac8330f3e1da409a85a302fe04dc03a807900fa01dc82482e3056212040f48cbd0a32216427b86470c42060471c8deb031a05d209bc667026d060632380eb049200d20bfc51500f201dc03d904905c612044018de51c6a357c0c686ec826b1e7c371813503e21fb40b9c07700f616940bf824d060e1f5a09ac6e300ee01ec3f1863702e62274333848101f60ac4171904900ea1fc43f981e903020f3c0918511026906063aa874500f201f4246888d1002224c65c80f510d905fe03b807b049505ce0b4807d00f6160c7ea41718c4a19ca0b4c169106605ae1898816826f01f403b807b0cd218340b58cd1026e33620b5cfc10c1904de76e813682d321840b3c765008d057e19a813f827a3ca2082ccfb010902be2c380a080df01bc07a813e80df01bc057813f047a04147c2857302b23c2a082c06f0b4e2bcc1838d9a80df0c4c057862b0ca21e7c3b4813f0b4e01bc185880d047a0c540828b21094e363453c40af8b4e18ac11e8499101a02bc47b8313178d04fe09f8587090203ec0af82f5015e169c3158fd51b363b0c3cf83070c0e1d1422f84131b1a23920afc23d0a2a057c09f816585620b8c8268f2e827f04fc1858cc082bf04fc18583070b0e2bca0a3c5a71b3504fe31582f50b4e2032057c17d061e169c11e851509ae0bd407a830f0b4e02fc26b8f6112ea3f5425782f50b4e1e7c3d487690d92146427b813f1fce23fc0578ba0827f0bd40c089d7015f3d1c3f740858106021405780b10e71046e3b38f1900e62a62019c0330b5e144c11780e2821f16cc14f825a81fb1a4c3b940e38946326c24f407f80fe020c04082071a5e1faa023c2f10d1e19940238565001d011e0e4813f021e1a3c08d87190cca003c2b1817305d6289c67780e3008e2732071c13f021e1a3c08d87190cca003c2b1817305d6289c07180f5028e03f402389c4828f011c4ea413f821e1a3c08d87190cca003c2b182eb1569046e07a811b01c604fc0e48c22827f03f45ff411b821e1a3c0b98cef05d62b3451380471375044e3058b4e821f072434786610c260b04087811302322fda089c1130d1e19940078565021e198430981730236316c6578931009a2cd208dc68f0cc2184c7894113821e1a3c0b98cef01ea30fa087c68f02e633bc604817301c603f40e48c1e81fb32e43a2875f095a110c6dc40e38d1e19843098fcc81172cfc1898b9280e702fc549402981c600a42238bfd00e600a43178cc680e700a4223802717f100a66058155180e009e039802700b21e2c01481f103920b246cd4073837e009e071808b0c9a17644338c3b0b7e03f437f802710a607c40f9807300223e040808c6081fb36347ea89290f3e0c3c3b48073110607c4429408b8052022c0f880e30bb2321c429408b81c600a42ec808b00e5038e08c80f51a961bfa020cd8d0dfd00a60718029005f36340e186fe805300a4017864d142500be020802901c61104017862f10f6330c1a6811902d500be014802f129e01060148b890052038c223844d008212ac5fa87990f7e2e2a020c917101e1efc654402f927a12ac632402988821934014802f008203f2017c66d1b3a00a4071800f0226114c1d88841028e01641d9402981c6094c01480e30cd2043c63e8be700b22cc42dd811b1faa00bc02b87a510fa109c35e84fd11a9046e02c8b31094a1bfc5e28a9b027e2efa017c503094a191c02b84c10936046c017801d057209520aacfd506ae1e7a014c4410ef600a449d810f8cda367463e402988821dec071866900b2043c0aa8029003a00c4203815f177e31f42dd84150a0634ac33c85b5178a04fe09f881882bf24fc2588c4282ab038c02c84410ef6213c08dc11b0aae105208dcb3118fa046c2818414821f038c02c84410ef6129463e8b310a4e148c2dd810f109e046e0f587851031043e2938529080e043c0b880570982046c3dc83db0742055474940e381c609dc17a811388820102071c2f508823c2c07182f502260bd44f98fab1f2e18ac1a68cc31839044e2538455089605bc3e38c0281c709dc17a84a508821edc089842302be1154071415f8c560d3466182f50882286460e415d86fe08cc144900a823b)))) (q (q (q (ReplayFast.packedGroup 6 0x7c45a280c7019307c406440cb9952366a02dc1f100b6032605f8ad306362d1202dc1f10c463f543cf805b168a25042b781d5018f0c4c0568b9880b71d9c0648fd50f3e02dc17a814905ea02dc6a580fb1822246c7ea87a90d921e7c370804506fa18ac1898183030e207c4c58b2f06523a9c0cc80c70506016a064c0b70ece0bd46cd80ad16f102ee00780450176266c18a897e817707c47ea87a90d92045c5468fe713dd02e65ce831515b10276282805912fa040404e834d04ee2fd473a8c0314122a2a05bc1cf01960c244c58af9016e2d343bc80d10666186453c40b781960c240648b45039e2be405d80b9017e02dc5a485af0169032e05d81cf019219c433787d111fa250406589490c5602fc7ea82b1090241243cf80fb03d21da47618f61110613dc4a1894506d6191c33389370c423b040b5892a819722b43bc80d10666235c0fe8942819307c405dc0b9117a0c2450340b9860e0c3c47440b79faa1e7c3b48883168a07c450340ad816e07c405640b78b3602d608282e3090241240928363016a001c45940b595b6018a056c27f021e225a054cc130b4e28fa044c2c3017e0b0c549407d8c4a189c4ef89c700fa011203dc8530bcd01e670086c902e1016e265805a80c3003c02286fe80bf098c066805a80bb112c0a140578566018436e402783e20114007832b004d014e23580b6808712ac305403998a62d52013c0390cfa016400c8111004e16c428a85df0c56289c021805700ba193c3d486c900be3f9c013862b0cd6014c0ac800080bf015c013862b00b200642d880390cfa010c02e8a27022214542ef805f1cb219ac029c64f0f521b243d386c50dfe15c418a88cd13e227d4458807900f607ec029405f8c56193c3d486c91fcd01760f981ed004e1ff42208089152a04243d740578086009c0584043932e2d840138a2700b23f543d286f300ae2e8454781fd043632c4021405796fe009c22a8a870087009c5138d3903fa056472c4039815202b42d885f70b6e02d40138cab132e009c543862b16fe3d2c69c81fd00ae1e7415f80431fda39546cb8dfd03420c84383860909fe140402f83d30072032416680dd00b902a605685b1015217dc2db802701620c54013862b0032044402c88cd01722a944fa8adf08aa180a05cc0270ae2016402b8ab300323d2c3d486c9062e0684088807b01723f9c4f340b9919a14542ef820500a711546988fe70e2e164406687e700a502c618a897a815b009c00c8a98815300640138596803300642af817a803303bc05481f10d16157c2d8883f195600646b282f319ae29fa00cc55f003207c483640ab803241b2054c55f0d160dba04fc0ad01621382049c9bd03d241f2043c2691165020617380450aba39aa03fc5a31ec101d602282e5002d00ae1be802a80d70b8c0924067992e3e0443d406580ea02aa004c0750011017603a8f5c80b701d4043405380ea1b2a00bc0530a06155c41e8e8100ba0b142ab805b1b4a14a400b8e8707b61ee200bc0cb078e155c002805f06fa14b4830833b0e4e1cac7c681ad1de2019415b81e50102397400b8e3c80cb0d742ab8d570a06191c1558065020611ec1d440658586036c07980f71c4215d471e405d8aae140c0968d570c8e16b47c98763056e0d8407582c080a7155c423404585ca198c02e81d7004e09f4015804506fe003c029856d0ad633941078ce9022207c429285210152128c05d80931faa1ea4364806b013e1ac2029c6470562017402d82250056009c0eb80530a7a188410b825505621eec022802b001e0b0407d806706260192033cb7316ce0ec44228b6280cb2c645868b090fea2112029c00f00a5017609982b1004e011402e831f03190176794802b02de011408c8c3b05ea2ee40a18bb2808b0ac432182d9008a016c112802704fa07a415882c100a207c4321802b001e017433d867d1dee1a2c32c8857078a15a429e821f024609540c0879100ce13643f0870f08e9017632182b105b6190c09f8660808b011432182b110920b62022c02b001e0114029c813105d0116015800f0e2605741528d410796003c38982a500560574013864300560ac40f981ed0a4209546f984d90fc239a2013c2e505620b0408380510ece01740158027046602e40228d8d06fe003c6ab8c9d1d163694029823d03d20194735828d105e2dcc37e8123076101967e88cf31bd9017601380b9008a0b94015837f0562003c3dd8c9d00a607bc0f882c101ca041c0d880630b5e2134154905480a70a940ae8e6a804f00ac01387bb02de02e402282e50ece3a2c61d80590d2206dc07285ab0f5a3a0402e84271d1d009e3b382e505620b0432380b9008a355c745802703d207c41bb8053149e39e43dd802900c9009e05c82e51d16355c15882c1020e01443b380450c8e00ac158800f05b220ac0e880bb0b62140c013852b1efa01fa05cc0b905ca057a05cca2d0056192432386430c1e363417282b1001e33946748ce1015202e43b084790582329c0a8812f00b203920a8c37f046639ac103828d15e1027e7f38a6680570b940c5863d03160ac402d809f00563ca409d81511eaa0e640c6c56b00b215b204fc2b105ed00ae04f805b026621d4158818b058204ec0a881191c3e00aa0c5c18d031501fe293807f065d063617282b102720b0203fcd6900fd062e17282d7066a) (ReplayFast.packedGroup 6 0x1bc491891d05a21294036408786262c9a037c4b100db0c4c7ea879f0e8a352c3dd80fb195a2c7202fc30d0f521b243d386c508a22e3c19483c90342017a027c06b0087010c2c3851509020b8c465404380da010c272806f140201b402184e50626013a036cd8d015d013e0378a16808f014468580468087021c027805100da119c04c809b1faa1e7c3b486230a3e0d3465080430021026e2d390630839026647b80898626238a036c06d013222d460a8088813301b445b8fd50f521b247f38fd50f3e22945df87f880db3f543d486c90f3e026404d8fe7177e01b204dd06301332dd42588a170113013c0a3408780de2902040cbc900a1013e0278d8d0931013e53782c3015d011e233804e806f1eec03c8037039201ca01bc079006e02fc55a80f5011100de03c80bf15ba01e402384630102021c1778099017e00dc18d8b32806f18c475384c1006e13140084037817e0ffc76b8037023a26da04cc0bf1569021e05f80891521020605f8325011229f203cc1bd1b1a02bc549404d96ae01343dd8078809b36d45d3809915d21204171804d04da00445ab8d8d12b20c040b08e3b03921362026c09b009a0264574404d9b6a2e9c24082e3013a013434a8086809b36d45d3848105c631cc040804d12b102766da8ba720920b8c24082b10102256444f809d100212cc18f81d7209a10141e085af01d902766da8ba705c61204639804d96ae323402680cf1931026e04c87bb15d1026618d8b56812f0b0c0628c32810302045ab404f823e40b43ba804e8103363403cc31b15d101de2b886230b3a3f543cf879d0f7a2c8c1b2831300ee075417d82f916fa247c171848104fe062471a40718ece315a034c05d1845018646d839d00e1016e4f98051808a004a013c61b0bc900862d685050041004e02380610a0a199c3fe864d0026009c293805101c207cc0f6821700e2046420f83f70c96188415d81570c7901460238027001e01c4034805100b607c450b405b8c5619443d286f303e20a944cb828900b501a60f882a50c5626ec32887a50de62e0c02d828700f1016e29383470439009e023806103e2003c013862b0ca21ea4364805b00d22e0c7f38079862a27e2034c071008e003c0308013004e1d8c3fe805b03e207cc0f6862b0ca20d1403480d90afa1f52034c7a50d4e1e7c3718069142d016e0f8862b1376016c4cb89bb0c560364188895e80b725dc06c895c8027011c03081f1001e3f543cf87a50dc61a9c02d8013132e285c5c180698786015a009c071001e011c0f8805b1faa1e9437980610c9a04440708027013630545138129150e265c50b849916fe366c0fe8fed0026086a02dc0471faa1ea436481f101620c547f389e880a33f543d286a70f3e1b8c02381f100c20c544f480d71575011e057803f801e2a4a008c011018d00ee34980d2802b14142d680e3002a333c05e85d08043038c04c8231199d00460de8010803316dc2de81848027091c1c68de08023004c00881730022030405b803b00a2004400980211e62006401f82f5022e25fc4f78a8d050e346438a403f807e2b4a010c051003202ec02d8047007601a45cd83af00422872034c05b00a2011c01d831513de2b54469802080b7030400840518076004400c80ef05ce0a940548d410182190c7fa80510f7602cc0fa40478076004400c88ad128223f445e8287062a235c07782a5128e099c04089428077006401d8c12807f0ccc05c403b802202dc01f805b008e09dc034877905ce190c60c82b10c4a26cc01d832d173501a64d9809d007e016c023806904ee02dc1cf869f0022004c0b98a8d0e0a2e6a034c0970021011e008801308e21a3479380471515016e00880130aca016c1798d0680b70044345805b00d2098202dc0110026016c034c0c1097d016e2d98565169601a47cd8e84807f0044009863f0aba3cc401f87a30b66030c25f8b4b00d23fa47d2403f8022004c7988277066602dc4d98b7900f23062008c0111835004e008805b00e2006405b80c105e6032422080cd088a113c01f801318c6117463d403f939211744e8401385e6011406d8013007e302409b81fd158d036e038835105e6053c17a8c7f0b463baa066c2f301820114066807081930bcc060804500e20324066c0cd0c7e004c1678c4b07c22fda066c9c1157e05a462440c99366003c02280c911fa0c5446b40c980e20324179800f016e12c406d8315019a11945c880ff173618fc0098af9059e2e740268b9681b7011455840cd8d16145c5ce40c9801e011400c80bb95a602e618a8b98815305d40a04097937632140b48ad8803307c40088c1b015200640b98097110e02e204bc0a907d602ec05b80c9143a266c5ba862710ca025c5cd40c981520c4c18a888714f102ee44a8bf48153003c5bc8045013b0c54811405b808a003c5cf40198022006460d401180222254539831317ea03d44974011802202dc6cd401180b602740088b1e813b30642d28a3e8023016c05480bb00b602a40f9838703da16a4008805b01520e1c04e831304bd016e064805b015a031e58f831316f1016e05b8d9b094a031c7ea879f0ed2016c06682d101a3220c43d40cd816e366c06380cd124a01fc5178942819b032405b8d9b018e3f543cf87690562011402d864d03de07a4441887b0b5e02140bb82ad1425031e0f880b70196)) (q (ReplayFast.packedGroup 6 0x242d8869300a20ac417184810ac2005c0028d5704d200a434082e91d16400c00e8ca7027a040410184bf005a027c15e4003805e0024001859b006607b40f980511b3604ac013403380820022001c00903e2000c25280331b3601060f883c28067025412f4003808200240f681f303e2014401780330006126402881ed03e21bfc6cd838714da0402001c12b000500ce32686971f321a04334849904ee366a017c00900b20054315802f0066072437f80471f32012c40680750dd1012e58880671249011e0e48033005e002400a80510e5a1bfc315805900ea00fc7cc86e9101900fe40c83e51cb62cc2019c1f1001300fc019800900f2020400f8f3d019500fe019800900f2007c07a88ee8067002403c801f19b6011c019800900f200540278d9b002a01e40048033008e012c00f881d096225544608f81007e255a027c04b003e294c62a8d9b1f02207401f8c5680970bd400f8cdb1b35011e0048f3c807f116c0284033801201e400f8cdb1e7a00a482f801f17cd00ae02580508013002400f8c28804b007c59140098012072400f80251645002600f8c1d001201e401586ff021e401413d8d328057002401587bb00d63f543d386c5003e022c2578826805700242d98fd50f4a1af403c8015003e00ac01f86ff11b21a4c14f85f512a6156c74c82a1012500ae03c8f21003e01e400488ed0056366c0358a108057007c84f856f06260bb44804009803e0024019807700f200240198fd50f3e007c023840b0056225c5d2402b803e255c2578fd50f3e188c056802a808f007c0388032805707545aa4009803e322c56e8fd50f3a1ef47d880150f020a1400f8891051e002439d83c900560f9a019c01f0db1009600f831316f90056012801503e2016c57680510066139402d8c0503e2366c1c3810b0aa9005600a8025803e26da00ac987008e22a40f88015060e259200ac1ed03e607c4028803309ca0bd40278d9b070e0404018800d004a0054189825f06360b8c7e489b8809f07c401984e505ea15546cd4047803e05f40238aed061207c44c74047930e05f401984e505ea007c4d88451008e417c189899f0df202b418d8980808f011c4dd89b1062600cc22884e505ea417c02881f103e615840f683870b5202ac00e8644808f00cc00f85df008e27140f8862b0aaa1e52023c03308a2177c27282f520be007c4db81f10aa9010e37f808f015500ce02182510086014400e804703e207cc0f687fd0b5226ec0e4896d0b4a03d417a80331b35011e00f81c913a9010e021848101f603d47ea879f0e8a1eec0e489cb05ea037a021c2e51b1a01441be801f0086267c3ec899d114e07c400b862b00b22c3c4b089a1137616940324043803e010c189898e8087363402881f1114626d43df80590aaa2efc6cd400385ea029c1ae800280670c1c5904027894a11b417a401f803e03d4013401f803e168c0218047017e34347ea879f09ae1da428c888309ee00cc43480d110b6191c0374033803e168c7ea879f0ed2146427b8027008616bc02783fb07f2038c019808302d5013e02185af0cce007c2d180471faa1e7c3b4851f069a343426b84a50bbe009c20d86810c9a013c34b4047804e3f54023879f0ed2009c25e80430c9a007c2ef8697035e220c0438b80803f01b4013804300be3c6403f85b3003e022441a8b7716fe3f543cf879d0ed21ef404c885516f6131c7d08ff30b6e2e04680809b021a0d34359866d00b9026e5bd8f8500b902663338669170200442678ff28113421407e407f804e017c03680a31705017e02f80be80db0c4c0368667004e010c5948d09004e14543268043064a046c58e8b291faa1e9c362879f0ed22c84263844b171e238c00f8b2509f2089c0a9406d82aa021a02fc767004d013e2338050804f02bc044804f00da009c02f82b1008616bc0428b2900fe2c9428585db1faa1e7c57987ff11c6199c3d286a70eaa02640088033095207bc4c381bb09a62c742db84cf1df63aba04ccb2900fe2c94285804315e6176c2d780851faa1e94353864d06e21a5c04d83b5013216dc408822d0365026e28586670c8e1884579816d0f1e1e242db8099a02a261a044c04f0a2a225c7ea879f0ed2009c28c84fb164d01b67ea879f0ed201b40138883164d01b60e4805f009e009c2ed8fd50f3e1da402186670b5e022428c86070e8a2da44168412804f010c03686670b5e009c044805f1faa1e7c3a280430c4612046c687bb01f602b46568686811312943cb82f4804f013c03680430b5e021402f8027095200441898b8300fe2dfc323850b00df0ac40f481ef04a9009e18986671faa1e7c3aa8043170601fc0a48b7f0c8e142c15881ef0c420fbc0f48027080a2ddc00884cf091101b602f804f1faa1e7c7a487a10a2a188c44b806d00de02242cc830517060be424740899faa1e7c315879d1e9210341898b8305fa123a037c313170101b6027805f02aa120407d804303d241241588515112e3f543cf87690a3213dc3a28623186a216c03f8c2f0c8e09540088c9f064630840e1892280bf013c5ff8b1b00fe2fec189836316e9013e027805f16ea0c4c58d405f9b1a177c036806f011201441be8fd500be0c4c40a406f80da12b40278fd50f3e1d14037406d809e3f543cf8d8d0e8a01b460a806f9a961eec07d87e480db3f543cf87691106) (ReplayFast.packedGroup 6 0x19340008003001a00ec003801b001200541838a75166e03a459a400b8026006c0008003001a08e41838b2108a2193401d8fd50f4e1b142e88f9315d6002c008401b9402001c32d40138002000c006823905ea19340008003001a00ec003801d1b350036000800d0976000c00380430b5a199c3268730801b193400380010086000c7ea879f0d2e16b41b8801100b60bd4282800d00920e5a006c0070c46212c00e860a80170edc006832e800f3634000c00300260024000800b0b5a14140f8800704de1264010800300263e4c0f981ed00a2006c15681f10016002400a803f1b35008623483130a71006e00480030002002c00985ad0a0a001c137801b002607b40f980031f263f543cf80510c460084013860a8043004c0f884988037002c00180131f26199c0008505087e07c47ea879d0f7a1e94353879f0dc619b400d80691819006e33780090006005454e80570e863f8451e40138016009400a80011faa1ea4364801b003e000c01081ef0b5e215c333864d0d2e1a040f480090ace014401584b505ca1eec6a5810700f603e426d8421000e411c009402b8ece12fa012c0250036002c004864d0ace007c0008fd50f3e014400186231422182c2cd819d0072021401587bb05ca11cc745831316a5009600d800b001219342b38051003e2f9c2848b7d004a00ac14582bf0289006e00f8fd50f42000c311801b0b3616bc66d86f70b31006e00f8001000641240058fd50f42188c042801b033a09ac4ba8cdb1006018c2cc80e310023dd200dc003016a0002005c00105ca006c016800900a2000c2d586910f9e07a400082b103de002c08a8f290baa16ac23981070062105c127822280630484046402d803600040f781f1000616ac7ea879f0eaa199c00f864d1eea00b400882e50ece1eec6a58107097e25c426c80fb08de3a3c2c583a301220f7a016c00105ca006c001802d048633fc0a6402d8036000479481e9056207bc0f880030b5600243338015003e193401a802d006214443c384f102b601ec12782d702760a8a01ac0011e5203ec0f481ef03e2007c3268037120e039c01a87bb0b1500de0008009000634541984021803e00da00dcfd50f521b2400a801f0036008401bca431fce2df2010c00100a200dc001401b8036000c2d5800100a2199c82487b1094a008401bcf93006707b40118682804300047ea879f0006007c3118cdb053a182c2db87bb085e3e840104023806204044ba401b800616ac00080510cce01644ba87ad0046038c30d860f0a261c4400d86828053232c240401d8e920c6c29c400181420bbc00a800300a2002401481f1014200cc01781f3003a07b42828f9306c216b421080f5007e0044513800103fa1d240e48449006e0c3c4f44037802a3d2c00180370092254463788be806f24d463788b8803b00740504033814200a40018f9300a205fc0198029001218ac001801518622484328830f0f3e1e9437186a700ad00ce01481f100122912017c561015500a6014801f0012005408e8073001204d2014c01f156900965f38ca908ce2b5a010c01f180d002600f800900421b040124021856200a40048021005e06740198037003e36344778f75180e1eac60e403780660024014802f033a008400f8d8d01ea1a8466d885320bd00ce0e48009005e007c014819d0006142c3238fd50f3e188c6c688ef0066217c5f3860a8067007c4778ca90cad00be01480031056156c02840298006142c32386670c4216bc01986a9005e1e242e7822d214a00a417281c7064d00be001866703d20dda014c0030b5e008428586470cce18841f78fd5001200bc17a80290067142c32386670c42101c85281e903de0f02014c79d0f7a1e7c3aa801f002225c424383a300521e22017d0a50a16191c33387750c4100a62db88368043002401b40139d160e5482a4009800616b402881f101aa34ac01081f100a2000c0f98f930b5a03540f68035001a102403a836b1a560d3444c801d0529000e00180f5001207c40148003002606f44624029801200cc020802f002618ac0288047005219443cf874505ea417c2cd86b91f8a34ac1a6831b08222b2a023c75d03ae286a009c013002a3e045008fd50f3a1ef400a8f81005e01040198009063627c402881ed0ea61d7451e4013806600bc17a80131b361ae418d8fc880270104019802f0012011c5908013166e01440f688290eba2d02009c009005e2c847ea879f008200cc17a80030c4616c400986930aa63dfc46f8055069a1ee4025837111e239d40f6875d11ce2ec4502404b9faa1e743de8011098a423c2db8a39054d011e01983070cb50106019802f05ea002400a8a270082004c0f885611cfe011c7ea879f0f4a1e747a486bd0f7a012c027805d0b42112418385c10afe3fcc2fa908f1f420e8c2608a770a864174008405d85ea01741a18a81089207f40da8fec80bb0c6c55c404f809e27dc18d8a0e809f3f543d286bd0cb617d44f1404b948a0bd45108449060e2c92023c62b1642353c05283d480830bd43118fd50f3e010430581f11faa1e9435e8047009607046378a4680972a0c025831b16b9012e2fa8a82808f15240238b5b06362a0a023cf81148901060f88f9880673634001805100120b8c00b81f1005e00cc7ea879f05ea005431180411f32182a020c8c50412231a019c003005e))) (q (q (ReplayFast.packedGroup 4 0x1a4c078800500aa16fc000c0010b9a0a6a014c06502f200a4032800f02f2001424080fb0066008401880370426017c01a400580ca003c01e8561000900f6032817902ca06f4023804d001e0bd4010803d0092014427c81dc807b01940078179037a0b0402384630296013417a8065001e008401e806100b60142024c55b0a9901061778064805f4124017403f83920192017c2b103d20daa010c021007e0104025802f001e0192010c00d062601240bc8020809307c40244065801a0c4c0104011893a0042021c40b0085018e2d7810480bf12b413a404f8c4a0cb2021c2f5095220040084039809e010c129803880bb1e24028405b869a0fd202cc31b001900060008096809b00040264057800201f200cc0010031015600085c480a30004619404f800217ca025c0010a95012600082b4808f0004098404380021352020c001196d00fe0008fac807700047c3403980023dea01bc001113500d6000888a8063000443b402d80022b3a015c0011801009e0008abc804b0004607402180022e1200fc001187100760008c24803700044ed40158002296a009c00115c500360008b2a801700044c940098002273a003c00112e5000e61b8001800607c403c80008007000c003801f156a000c000801f06360c540de8afc8007000402d800b0026) (ReplayFast.packedGroup 3 0x10c002800b0392008400e802500a60fc42ff87468017019403181f1009a0ac417180010c9200bc20c8050801300040f8804d0b760b8400482f5001a0be477e40098002019400381f1009a220c3b482e30d2a049a002c6670b7a001400c80510b1e0602003c059004d00162db85bd00b9000600f8041007e0194007817900521ff4011800103da07cc30b4001803e010401f8031000a0bd403281790042083400080070036002433a83070015000600f8041007e00a40028001005a00cc009400180ca1a4c01480f10ffa00040074033803e0194020803f0062083417a8179004219d40de80468063019400780290ffa)) (q (ReplayFast.packedGroup 2 0x19400782e3001a005c02885bd0c660ac424080030012011c002802115a2044c260867d0d2a04e43bf888502c6002a006c0650006001c00482b105c600040028047009a013c028904d063d002e01d8010801306f40324005807201940e182f4800700ac0008065000e120407d81e92092002400180630b5e) (q (ReplayFast.packedGroup 1 0x1dc4670400390f237cc000c06501ea019400780030002177c00382e3001a005c02885bd000a189c02b8d591aaa005485c874f051234fa002c001000e) (ReplayFast.packedGroup 0 0x82f30002059c00080a1008a1bec00080a10562190c00182d91b1a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok28094 : (runProg 6 (evenMask 217) (s28094,get4 s28094 0) p28094).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H4_R1_H1_R1_H2_R1_H1_R1_H2_R1.H3 := by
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
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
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
  have Z447 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z458 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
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
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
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
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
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
  have Z658 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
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
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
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
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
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
  have Z1030 := (m.upC 20 0 [21, 16, 52] (by decide))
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
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1092 := (m.upC 21 0 [23, 5, 53] (by decide))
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
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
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
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1359 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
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
  have Z1448 := (m.upC 28 0 [29, 30, 24] (by decide))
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
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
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
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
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
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1908 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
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
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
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
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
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
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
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
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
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
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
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
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2456 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2484 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2490 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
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
  have Z2638 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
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
  have Z2745 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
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
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2833 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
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
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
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
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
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
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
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
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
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
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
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
  have Z3903 := (m.poolC true [19] [2, 4] 1 0 (by decide))
  have Z3915 := (m.poolC true [26] [2, 4] 1 0 (by decide))
  have Z3927 := (m.poolC true [35] [2, 4] 1 0 (by decide))
  have Z4074 := (m.poolC true [13, 35] [2] 1 0 (by decide))
  have Z4078 := (m.poolC true [13, 37] [2] 1 0 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4099 := (m.poolC true [13, 49] [4] 0 0 (by decide))
  have Z4100 := (m.poolC true [13, 49] [4] 0 1 (by decide))
  have Z4135 := (m.poolC true [19, 28] [4] 0 0 (by decide))
  have Z4137 := (m.poolC true [19, 31] [2] 0 0 (by decide))
  have Z4142 := (m.poolC true [19, 35] [2] 1 0 (by decide))
  have Z4146 := (m.poolC true [19, 37] [2] 1 0 (by decide))
  have Z4154 := (m.poolC true [19, 42] [2] 1 0 (by decide))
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
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4347 := (m.poolC true [26, 49] [4] 0 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4353 := (m.poolC true [26, 52] [2] 0 0 (by decide))
  have Z4355 := (m.poolC true [26, 52] [4] 0 0 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4374 := (m.poolC true [28, 35] [2] 1 0 (by decide))
  have Z4376 := (m.poolC true [28, 35] [4] 0 1 (by decide))
  have Z4377 := (m.poolC true [28, 37] [2] 0 0 (by decide))
  have Z4379 := (m.poolC true [28, 37] [4] 0 0 (by decide))
  have Z4380 := (m.poolC true [28, 37] [4] 0 1 (by decide))
  have Z4382 := (m.poolC true [28, 41] [2] 1 0 (by decide))
  have Z4386 := (m.poolC true [28, 42] [2] 1 0 (by decide))
  have Z4389 := (m.poolC true [28, 44] [2] 0 0 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4405 := (m.poolC true [28, 52] [2] 0 0 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4414 := (m.poolC true [28, 59] [2] 1 0 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4424 := (m.poolC true [31, 35] [4] 0 1 (by decide))
  have Z4426 := (m.poolC true [31, 37] [2] 1 0 (by decide))
  have Z4427 := (m.poolC true [31, 37] [4] 0 0 (by decide))
  have Z4428 := (m.poolC true [31, 37] [4] 0 1 (by decide))
  have Z4442 := (m.poolC true [31, 47] [2] 1 0 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4497 := (m.poolC true [35, 52] [2] 0 0 (by decide))
  have Z4499 := (m.poolC true [35, 52] [4] 0 0 (by decide))
  have Z4502 := (m.poolC true [35, 55] [2] 1 0 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4514 := (m.poolC true [37, 41] [2] 1 0 (by decide))
  have Z4518 := (m.poolC true [37, 42] [2] 1 0 (by decide))
  have Z4520 := (m.poolC true [37, 42] [4] 0 1 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4526 := (m.poolC true [37, 47] [2] 1 0 (by decide))
  have Z4528 := (m.poolC true [37, 47] [4] 0 1 (by decide))
  have Z4532 := (m.poolC true [37, 49] [4] 0 1 (by decide))
  have Z4535 := (m.poolC true [37, 50] [4] 0 0 (by decide))
  have Z4540 := (m.poolC true [37, 52] [4] 0 1 (by decide))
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
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4578 := (m.poolC true [41, 55] [2] 1 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4596 := (m.poolC true [42, 47] [4] 0 1 (by decide))
  have Z4599 := (m.poolC true [42, 49] [4] 0 0 (by decide))
  have Z4600 := (m.poolC true [42, 49] [4] 0 1 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4603 := (m.poolC true [42, 50] [4] 0 0 (by decide))
  have Z4610 := (m.poolC true [42, 55] [2] 1 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4616 := (m.poolC true [42, 59] [4] 0 1 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4628 := (m.poolC true [44, 49] [4] 0 1 (by decide))
  have Z4649 := (m.poolC true [47, 49] [2] 0 0 (by decide))
  have Z4651 := (m.poolC true [47, 49] [4] 0 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4662 := (m.poolC true [47, 55] [2] 1 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4698 := (m.poolC true [50, 55] [2] 1 0 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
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
  have Z4957 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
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
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [13, 42, 52] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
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
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [19, 26, 44] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [19, 28, 42] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [19, 28, 49] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [19, 28, 52] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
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
  have Z5134 := (m.poolC true [19, 35, 52] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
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
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [19, 42, 49] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [21, 26, 50] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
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
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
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
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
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
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 52] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 52, 55] [] 0 0 (by decide))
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
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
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
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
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
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 52, 55] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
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
  have Z5675 := (m.poolC true [35, 42, 50] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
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
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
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
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 52, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 52] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 52, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5890 := (m.poolC false [12] [57, 60] 0 1 (by decide))
  have Z5906 := (m.poolC false [20] [57, 60] 0 1 (by decide))
  have Z5914 := (m.poolC false [27] [57, 60] 0 1 (by decide))
  have Z5922 := (m.poolC false [33] [57, 60] 0 1 (by decide))
  have Z5930 := (m.poolC false [36] [57, 60] 0 1 (by decide))
  have Z5942 := (m.poolC false [46] [57, 60] 0 1 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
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
  have Z6120 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6128 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6144 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 36] [60] 0 1 (by decide))
  have Z6160 := (m.poolC false [9, 46] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6196 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6228 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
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
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6409 := (m.poolC false [18, 27] [57] 0 0 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6436 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6456 := (m.poolC false [20, 27] [60] 0 1 (by decide))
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
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6544 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6548 := (m.poolC false [27, 36] [60] 0 1 (by decide))
  have Z6553 := (m.poolC false [27, 43] [57] 0 0 (by decide))
  have Z6560 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6561 := (m.poolC false [27, 51] [57] 0 0 (by decide))
  have Z6564 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6565 := (m.poolC false [27, 54] [57] 0 0 (by decide))
  have Z6568 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6616 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [33, 46] [60] 0 1 (by decide))
  have Z6628 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6640 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6648 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [36, 51] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [43, 46] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [46, 51] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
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
  have Z6893 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 10, 54] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 54] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 43, 54] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 10, 54] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [10, 12, 23] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [10, 12, 54] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 20, 54] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 23, 54] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [10, 33, 54] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 54] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [10, 46, 54] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [12, 20, 51] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 27, 54] [] 0 0 (by decide))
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
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [20, 27, 46] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [20, 27, 54] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [20, 46, 51] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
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
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [36, 46, 51] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  intro h28 h31 h38 h40 h52 h63 h64 h76 h80 h82 h84 h90 h93 h94 h99 h102 h104 h127
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u31 := posOk (f:=f) (i:=31) ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mpr h31)
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u40 := posOk (f:=f) (i:=40) ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mpr h40)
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
  have u99 := negOk (f:=f) (i:=99) (fun eq => h99 ((cell (p:=z) (x:=34) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u12 := (R u76 Z546 76)
  have u16 := (R u80 Z758 80)
  have u18 := (R u82 Z864 82)
  have u26 := (R u90 Z1288 90)
  have u95 := (R u31 Z1553 31)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u122 := (R u126 (R u121 (R u90 Z2998 90) 121) 126)
  have u61 := (R u63 (R u62 (R u57 Z3125 57) 62) 63)
  have good : Claims4 f s28094 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z4334,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z938,(R (R (R Z5224 u38 38) u93 93) u102 102),Z938,Z938⟩,⟨(R u121 Z2123 121),(R (R Z5715 u38 38) u102 102),(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R Z2930 u104 104),(R (R Z7135 u28 28) u52 52),(R Z2930 u104 104),(R Z2930 u104 104)⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),Z4600,(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨Z1182,(R Z5427 u93 93),Z1182,Z1182⟩,⟨Z2306,Z5821,Z2306,Z2306⟩,⟨(R u126 (R (R Z3210 u94 94) u122 122) 126),(R (R (R Z7752 u28 28) u52 52) u99 99),(R u126 (R (R Z3210 u94 94) u122 122) 126),(R u126 (R (R Z3210 u94 94) u122 122) 126)⟩⟩,⟨⟨(R (R Z461 u12 12) u26 26),Z4985,(R (R Z461 u12 12) u26 26),(R (R Z461 u12 12) u26 26)⟩,⟨(R u31 Z1461 31),(R Z5517 u93 93),(R u31 Z1461 31),(R u31 Z1461 31)⟩,⟨(R u57 Z2522 57),Z6224,(R u57 Z2522 57),(R u57 Z2522 57)⟩,Z3534⟩,⟨⟨Z658,(R Z5096 u84 84),Z658,Z658⟩,⟨Z1820,(R (R Z5604 u38 38) u102 102),Z1820,Z1820⟩,⟨(R Z2741 u61 61),Z6740,(R Z2741 u61 61),(R Z2741 u61 61)⟩,Z3818⟩⟩,⟨⟨⟨(R u65 Z23 65),(R Z4391 u93 93),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1030,Z5241,Z1030,Z1030⟩,⟨(R Z2187 u122 122),(R (R Z5734 u38 38) u102 102),(R Z2187 u122 122),(R Z2187 u122 122)⟩,⟨(R (R u121 Z2964 121) u122 122),(R (R Z7255 u28 28) u52 52),(R (R u121 Z2964 121) u122 122),(R (R u121 Z2964 121) u122 122)⟩⟩,⟨⟨(R u7 Z317 7),Z4698,(R u7 Z317 7),(R u7 Z317 7)⟩,⟨Z1228,Z5447,Z1228,Z1228⟩,⟨Z2346,Z5890,Z2346,Z2346⟩,⟨Z3324,(R (R Z7830 u52 52) u99 99),Z3324,Z3324⟩⟩,⟨⟨(R u90 Z486 90),(R (R Z5007 u38 38) u102 102),(R u90 Z486 90),(R u90 Z486 90)⟩,⟨(R u63 (R u31 Z1571 31) 63),(R (R (R Z5535 u38 38) u93 93) u102 102),(R u63 (R u31 Z1571 31) 63),(R u63 (R u31 Z1571 31) 63)⟩,⟨(R u82 Z2590 82),(R Z6409 u28 28),(R u82 Z2590 82),(R u82 Z2590 82)⟩,Z3635⟩,⟨⟨(R u31 (R u7 Z725 7) 31),(R Z5122 u84 84),(R u31 (R u7 Z725 7) 31),(R u31 (R u7 Z725 7) 31)⟩,⟨(R (R Z1869 u99 99) u104 104),Z5633,(R (R Z1869 u99 99) u104 104),(R (R Z1869 u99 99) u104 104)⟩,⟨(R u62 Z2781 62),(R Z6844 u28 28),(R u62 Z2781 62),(R u62 Z2781 62)⟩,Z3860⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4494,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1079,(R (R Z5261 u38 38) u102 102),Z1079,Z1079⟩,⟨Z2242,Z5757,Z2242,Z2242⟩,⟨(R u121 Z3047 121),(R Z7568 u28 28),(R u121 Z3047 121),(R u121 Z3047 121)⟩⟩,⟨⟨Z334,Z4931,Z334,Z334⟩,⟨(R (R (R u90 Z1337 90) u94 94) u122 122),Z5466,(R (R (R u90 Z1337 90) u94 94) u122 122),(R (R (R u90 Z1337 90) u94 94) u122 122)⟩,⟨Z2401,Z6008,Z2401,Z2401⟩,Z3382⟩,⟨⟨(R u80 (R u76 Z578 76) 80),Z5030,(R u80 (R u76 Z578 76) 80),(R u80 (R u76 Z578 76) 80)⟩,⟨(R u65 Z1692 65),(R Z5556 u93 93),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2646,(R Z6496 u28 28),Z2646,Z2646⟩,Z3696⟩,⟨⟨(R u80 Z799 80),(R Z5149 u84 84),(R u80 Z799 80),(R u80 Z799 80)⟩,⟨Z1923,Z5668,Z1923,Z1923⟩,⟨(R u63 Z2836 63),Z6885,(R u63 Z2836 63),(R u63 Z2836 63)⟩,Z3882⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R (R Z4547 u38 38) u102 102),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R u7 Z1135 7),Z5280,(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z2276,Z5786,Z2276,Z2276⟩,⟨(R Z3120 u122 122),(R Z7683 u52 52),(R Z3120 u122 122),(R Z3120 u122 122)⟩⟩,⟨⟨(R u1 Z398 1),(R Z4967 u93 93),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R Z1393 u95 95),Z5490,(R Z1393 u95 95),(R Z1393 u95 95)⟩,⟨(R Z2452 u127 127),Z6104,(R Z2452 u127 127),(R Z2452 u127 127)⟩,Z3443⟩,⟨⟨Z609,(R Z5060 u84 84),Z609,Z609⟩,⟨Z1754,(R (R Z5587 u38 38) u102 102),Z1754,Z1754⟩,⟨Z2704,Z6628,Z2704,Z2704⟩,Z3760⟩,⟨⟨(R u65 Z851 65),(R Z5190 u84 84),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u40 Z2047 40),Z5691,(R u40 Z2047 40),(R u40 Z2047 40)⟩,⟨(R u40 Z2881 40),Z6963,(R u40 Z2881 40),(R u40 Z2881 40)⟩,(R Z4162 u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z4353,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z954,(R Z5228 u93 93),Z954,Z954⟩,⟨Z2131,(R (R Z5720 u38 38) u102 102),Z2131,Z2131⟩,⟨(R u57 Z2946 57),Z7177,(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨Z268,Z4614,Z268,Z268⟩,⟨Z1195,Z5433,Z1195,Z1195⟩,⟨(R Z2318 u61 61),Z5839,(R Z2318 u61 61),(R Z2318 u61 61)⟩,⟨(R (R u63 (R Z3232 u61 61) 63) u64 64),(R Z7763 u28 28),(R (R u63 (R Z3232 u61 61) 63) u64 64),(R (R u63 (R Z3232 u61 61) 63) u64 64)⟩⟩,⟨⟨(R u76 Z470 76),(R (R Z4991 u38 38) u102 102),(R u76 Z470 76),(R u76 Z470 76)⟩,⟨(R u62 Z1510 62),(R Z5522 u93 93),(R u62 Z1510 62),(R u62 Z1510 62)⟩,⟨(R u121 Z2542 121),Z6248,(R u121 Z2542 121),(R u121 Z2542 121)⟩,Z3591⟩,⟨⟨(R u80 Z679 80),(R (R Z5106 u84 84) u93 93),(R u80 Z679 80),(R u80 Z679 80)⟩,⟨Z1827,Z5609,Z1827,Z1827⟩,⟨Z2757,Z6756,Z2757,Z2757⟩,Z3825⟩⟩,⟨⟨⟨(R u65 Z28 65),(R Z4408 u93 93),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1047,Z5245,Z1047,Z1047⟩,⟨Z2196,(R (R Z5739 u38 38) u102 102),Z2196,Z2196⟩,⟨Z3018,(R Z7277 u99 99),Z3018,Z3018⟩⟩,⟨⟨(R u71 Z321 71),(R (R (R Z4910 u38 38) u84 84) u102 102),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R Z1233 u84 84),Z5451,(R Z1233 u84 84),(R Z1233 u84 84)⟩,⟨(R u62 Z2354 62),Z5930,(R u62 Z2354 62),(R u62 Z2354 62)⟩,⟨Z3337,(R Z7852 u52 52),Z3337,Z3337⟩⟩,⟨⟨Z519,Z5012,Z519,Z519⟩,⟨(R (R (R Z1632 u16 16) u28 28) u64 64),(R (R (R Z5539 u38 38) u93 93) u102 102),(R (R (R Z1632 u16 16) u28 28) u64 64),(R (R (R Z1632 u16 16) u28 28) u64 64)⟩,⟨(R u82 Z2605 82),Z6436,(R u82 Z2605 82),(R u82 Z2605 82)⟩,Z3645⟩,⟨⟨(R u71 Z742 71),(R Z5128 u84 84),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R Z1893 u38 38),Z5647,(R Z1893 u38 38),(R Z1893 u38 38)⟩,⟨(R Z2795 u38 38),(R Z6856 u99 99),(R Z2795 u38 38),(R Z2795 u38 38)⟩,Z3864⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4506,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R Z1098 u18 18),(R (R Z5265 u38 38) u102 102),(R Z1098 u18 18),(R Z1098 u18 18)⟩,⟨Z2247,Z5763,Z2247,Z2247⟩,⟨(R u121 Z3060 121),(R (R Z7590 u28 28) u99 99),(R u121 Z3060 121),(R u121 Z3060 121)⟩⟩,⟨⟨(R u7 Z340 7),Z4935,(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R u31 Z1358 31),Z5474,(R u31 Z1358 31),(R u31 Z1358 31)⟩,⟨Z2408,Z6028,Z2408,Z2408⟩,Z3388⟩,⟨⟨(R u76 Z582 76),Z5034,(R u76 Z582 76),(R u76 Z582 76)⟩,⟨(R u65 Z1704 65),(R Z5562 u93 93),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2661,(R Z6528 u52 52),Z2661,Z2661⟩,Z3712⟩,⟨⟨(R u80 (R u76 Z803 76) 80),(R Z5157 u84 84),(R u80 (R u76 Z803 76) 80),(R u80 (R u76 Z803 76) 80)⟩,⟨(R u40 (R u7 Z1986 7) 40),Z5673,(R u40 (R u7 Z1986 7) 40),(R u40 (R u7 Z1986 7) 40)⟩,⟨Z2854,(R Z6891 u28 28),Z2854,Z2854⟩,Z3915⟩⟩,⟨⟨⟨(R Z162 u12 12),Z4562,(R Z162 u12 12),(R Z162 u12 12)⟩,⟨(R u31 (R u7 Z1143 7) 31),Z5300,(R u31 (R u7 Z1143 7) 31),(R u31 (R u7 Z1143 7) 31)⟩,⟨(R u76 Z2281 76),Z5796,(R u76 Z2281 76),(R u76 Z2281 76)⟩,⟨(R u126 (R u121 Z3156 121) 126),(R Z7694 u28 28),(R u126 (R u121 Z3156 121) 126),(R u126 (R u121 Z3156 121) 126)⟩⟩,⟨⟨(R u65 Z418 65),(R Z4971 u93 93),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u76 Z1426 76),Z5497,(R u76 Z1426 76),(R u76 Z1426 76)⟩,⟨(R u40 Z2459 40),Z6128,(R u40 Z2459 40),(R u40 Z2459 40)⟩,Z3500⟩,⟨⟨Z623,(R Z5064 u84 84),Z623,Z623⟩,⟨(R Z1761 u102 102),Z5591,(R Z1761 u102 102),(R Z1761 u102 102)⟩,⟨(R Z2715 u84 84),(R (R Z6648 u52 52) u99 99),(R Z2715 u84 84),(R Z2715 u84 84)⟩,Z3776⟩,⟨⟨(R u90 (R u82 Z895 82) 90),(R (R Z5211 u38 38) u102 102),(R u90 (R u82 Z895 82) 90),(R u90 (R u82 Z895 82) 90)⟩,⟨(R u40 (R Z2053 u38 38) 40),Z5698,(R u40 (R Z2053 u38 38) 40),(R u40 (R Z2053 u38 38) 40)⟩,⟨Z2905,Z6988,Z2905,Z2905⟩,Z4195⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R Z4374 u93 93),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R Z967 u84 84),(R Z5232 u93 93),(R Z967 u84 84),(R Z967 u84 84)⟩,⟨Z2157,(R (R Z5725 u38 38) u102 102),Z2157,Z2157⟩,⟨(R u121 Z2956 121),Z7237,(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨Z290,Z4649,Z290,Z290⟩,⟨Z1203,Z5437,Z1203,Z1203⟩,⟨Z2326,Z5844,Z2326,Z2326⟩,⟨(R u126 Z3304 126),(R Z7767 u28 28),(R u126 Z3304 126),(R u126 Z3304 126)⟩⟩,⟨⟨(R u90 (R u76 Z478 76) 90),Z4996,(R u90 (R u76 Z478 76) 90),(R u90 (R u76 Z478 76) 90)⟩,⟨(R u31 Z1554 31),(R Z5526 u93 93),(R u31 Z1554 31),(R u31 Z1554 31)⟩,⟨(R u121 Z2550 121),(R Z6268 u99 99),(R u121 Z2550 121),(R u121 Z2550 121)⟩,Z3611⟩,⟨⟨(R u80 Z693 80),(R (R Z5111 u84 84) u93 93),(R u80 Z693 80),(R u80 Z693 80)⟩,⟨(R u40 Z1836 40),Z5617,(R u40 Z1836 40),(R u40 Z1836 40)⟩,⟨Z2766,Z6775,Z2766,Z2766⟩,Z3830⟩⟩,⟨⟨⟨(R u65 Z32 65),(R (R Z4426 u38 38) u102 102),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1062,Z5251,Z1062,Z1062⟩,⟨Z2212,(R (R Z5744 u38 38) u102 102),Z2212,Z2212⟩,⟨(R u57 Z3022 57),Z7291,(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨(R u71 Z326 71),Z4922,(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R u121 (R u90 Z1265 90) 121),(R (R Z5456 u38 38) u102 102),(R u121 (R u90 Z1265 90) 121),(R u121 (R u90 Z1265 90) 121)⟩,⟨(R u62 Z2367 62),Z5964,(R u62 Z2367 62),(R u62 Z2367 62)⟩,Z3355⟩,⟨⟨(R u76 Z526 76),Z5016,(R u76 Z526 76),(R u76 Z526 76)⟩,⟨(R u80 Z1652 80),(R Z5544 u93 93),(R u80 Z1652 80),(R u80 Z1652 80)⟩,⟨Z2633,(R Z6456 u28 28),Z2633,Z2633⟩,Z3661⟩,⟨⟨(R u80 Z787 80),(R (R (R Z5138 u38 38) u84 84) u102 102),(R u80 Z787 80),(R u80 Z787 80)⟩,⟨Z1908,(R (R Z5655 u38 38) u102 102),Z1908,Z1908⟩,⟨(R u126 Z2809 126),(R Z6865 u99 99),(R u126 Z2809 126),(R u126 Z2809 126)⟩,Z3874⟩⟩,⟨⟨⟨(R u82 (R u65 Z69 65) 82),(R (R Z4524 u38 38) u102 102),(R u82 (R u65 Z69 65) 82),(R u82 (R u65 Z69 65) 82)⟩,⟨Z1105,Z5270,Z1105,Z1105⟩,⟨Z2254,Z5771,Z2254,Z2254⟩,⟨(R (R (R Z3093 u28 28) u52 52) u64 64),(R (R Z7595 u28 28) u52 52),(R (R (R Z3093 u28 28) u52 52) u64 64),(R (R (R Z3093 u28 28) u52 52) u64 64)⟩⟩,⟨⟨(R u80 (R u71 Z362 71) 80),(R (R Z4955 u38 38) u102 102),(R u80 (R u71 Z362 71) 80),(R u80 (R u71 Z362 71) 80)⟩,⟨Z1375,Z5481,Z1375,Z1375⟩,⟨Z2423,Z6056,Z2423,Z2423⟩,Z3415⟩,⟨⟨(R u76 Z587 76),Z5039,(R u76 Z587 76),(R u76 Z587 76)⟩,⟨Z1726,(R Z5570 u93 93),Z1726,Z1726⟩,⟨(R Z2665 u99 99),(R Z6553 u28 28),(R Z2665 u99 99),(R Z2665 u99 99)⟩,Z3725⟩,⟨⟨(R u1 Z825 1),(R Z5165 u84 84),(R u1 Z825 1),(R u1 Z825 1)⟩,⟨(R u7 Z1993 7),Z5677,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨Z2864,Z6897,Z2864,Z2864⟩,Z4092⟩⟩,⟨⟨⟨(R u76 Z185 76),Z4570,(R u76 Z185 76),(R u76 Z185 76)⟩,⟨(R u31 (R u7 Z1149 7) 31),(R Z5419 u93 93),(R u31 (R u7 Z1149 7) 31),(R u31 (R u7 Z1149 7) 31)⟩,⟨Z2285,Z5803,Z2285,Z2285⟩,⟨(R u62 Z3193 62),(R Z7728 u52 52),(R u62 Z3193 62),(R u62 Z3193 62)⟩⟩,⟨⟨(R u65 Z427 65),(R Z4975 u93 93),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u90 Z1433 90),(R Z5509 u93 93),(R u90 Z1433 90),(R u90 Z1433 90)⟩,⟨(R u80 Z2490 80),Z6168,(R u80 Z2490 80),(R u80 Z2490 80)⟩,Z3509⟩,⟨⟨Z638,(R Z5068 u84 84),Z638,Z638⟩,⟨Z1773,Z5595,Z1773,Z1773⟩,⟨Z2719,Z6672,Z2719,Z2719⟩,Z3783⟩,⟨⟨(R u90 (R u82 Z908 82) 90),Z5215,(R u90 (R u82 Z908 82) 90),(R u90 (R u82 Z908 82) 90)⟩,⟨(R u57 Z2086 57),Z5703,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨Z2913,(R Z7018 u99 99),Z2913,Z2913⟩,Z4231⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R (R (R Z4380 u38 38) u93 93) u102 102),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R (R (R Z992 u18 18) u28 28) u52 52),Z5237,(R (R (R Z992 u18 18) u28 28) u52 52),(R (R (R Z992 u18 18) u28 28) u52 52)⟩,⟨Z2177,(R (R Z5729 u38 38) u102 102),Z2177,Z2177⟩,⟨(R u121 Z2960 121),(R Z7249 u28 28),(R u121 Z2960 121),(R u121 Z2960 121)⟩⟩,⟨⟨(R Z297 u102 102),Z4666,(R Z297 u102 102),(R Z297 u102 102)⟩,⟨Z1210,Z5441,Z1210,Z1210⟩,⟨Z2339,Z5860,Z2339,Z2339⟩,⟨Z3317,Z7812,Z3317,Z3317⟩⟩,⟨⟨(R u90 (R u76 Z482 76) 90),(R (R Z5003 u38 38) u102 102),(R u90 (R u76 Z482 76) 90),(R u90 (R u76 Z482 76) 90)⟩,⟨(R u31 Z1564 31),(R Z5530 u93 93),(R u31 Z1564 31),(R u31 Z1564 31)⟩,⟨(R (R Z2582 u18 18) u52 52),(R Z6288 u52 52),(R (R Z2582 u18 18) u52 52),(R (R Z2582 u18 18) u52 52)⟩,Z3619⟩,⟨⟨(R u31 (R u7 Z719 7) 31),(R Z5118 u84 84),(R u31 (R u7 Z719 7) 31),(R u31 (R u7 Z719 7) 31)⟩,⟨Z1864,Z5626,Z1864,Z1864⟩,⟨Z2771,(R Z6829 u28 28),Z2771,Z2771⟩,Z3840⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4474,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R Z1074 u93 93),Z5256,(R Z1074 u93 93),(R Z1074 u93 93)⟩,⟨Z2238,(R (R Z5750 u38 38) u102 102),Z2238,Z2238⟩,⟨(R u57 Z3032 57),(R Z7356 u28 28),(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨(R u71 Z330 71),Z4927,(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R u121 Z1277 121),(R (R Z5460 u38 38) u102 102),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R u126 Z2386 126),Z5988,(R u126 Z2386 126),(R u126 Z2386 126)⟩,Z3373⟩,⟨⟨(R u80 (R u76 Z573 76) 80),Z5022,(R u80 (R u76 Z573 76) 80),(R u80 (R u76 Z573 76) 80)⟩,⟨(R u1 Z1666 1),(R Z5549 u93 93),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R Z2638 u52 52),Z6484,(R Z2638 u52 52),(R Z2638 u52 52)⟩,Z3670⟩,⟨⟨(R u80 Z794 80),(R (R (R Z5144 u38 38) u84 84) u102 102),(R u80 Z794 80),(R u80 Z794 80)⟩,⟨(R Z1919 u102 102),(R (R Z5661 u38 38) u102 102),(R Z1919 u102 102),(R Z1919 u102 102)⟩,⟨Z2826,(R Z6879 u52 52),Z2826,Z2826⟩,Z3878⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R (R Z4535 u38 38) u102 102),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R u82 Z1121 82),Z5274,(R u82 Z1121 82),(R u82 Z1121 82)⟩,⟨(R u76 Z2272 76),Z5777,(R u76 Z2272 76),(R u76 Z2272 76)⟩,⟨Z3114,(R Z7628 u52 52),Z3114,Z3114⟩⟩,⟨⟨(R u80 (R u71 Z368 71) 80),Z4960,(R u80 (R u71 Z368 71) 80),(R u80 (R u71 Z368 71) 80)⟩,⟨(R Z1389 u95 95),Z5485,(R Z1389 u95 95),(R Z1389 u95 95)⟩,⟨(R Z2448 u127 127),Z6080,(R Z2448 u127 127),(R Z2448 u127 127)⟩,Z3427⟩,⟨⟨(R u80 (R u76 Z591 76) 80),Z5045,(R u80 (R u76 Z591 76) 80),(R u80 (R u76 Z591 76) 80)⟩,⟨Z1741,(R Z5577 u93 93),Z1741,Z1741⟩,⟨Z2697,(R Z6565 u28 28),Z2697,Z2697⟩,Z3750⟩,⟨⟨(R u82 (R u65 Z843 65) 82),(R Z5175 u84 84),(R u82 (R u65 Z843 65) 82),(R u82 (R u65 Z843 65) 82)⟩,⟨(R u71 Z2018 71),Z5687,(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R Z2875 u127 127),Z6906,(R Z2875 u127 127),(R Z2875 u127 127)⟩,(R Z4137 u84 84)⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),Z4590,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u71 Z1167 71),(R Z5423 u93 93),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨Z2289,Z5814,Z2289,Z2289⟩,⟨(R u126 Z3198 126),(R (R Z7746 u28 28) u52 52),(R u126 Z3198 126),(R u126 Z3198 126)⟩⟩,⟨⟨Z436,Z4981,Z436,Z436⟩,⟨(R u31 Z1449 31),(R Z5513 u93 93),(R u31 Z1449 31),(R u31 Z1449 31)⟩,⟨(R u57 Z2509 57),Z6192,(R u57 Z2509 57),(R u57 Z2509 57)⟩,Z3522⟩,⟨⟨(R Z650 u93 93),(R Z5090 u84 84),(R Z650 u93 93),(R Z650 u93 93)⟩,⟨Z1790,(R (R Z5600 u38 38) u102 102),Z1790,Z1790⟩,⟨Z2731,Z6713,Z2731,Z2731⟩,Z3801⟩,⟨⟨Z919,Z5219,Z919,Z919⟩,⟨(R u121 Z2115 121),(R (R Z5711 u38 38) u102 102),(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨Z2926,Z7052,Z2926,Z2926⟩,Z4322⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z4342,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z940,(R Z5225 u93 93),Z940,Z940⟩,⟨(R u121 Z2125 121),(R (R Z5717 u38 38) u102 102),(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u57 Z2939 57),(R Z7136 u28 28),(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),Z4602,(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨Z1187,(R Z5428 u93 93),Z1187,Z1187⟩,⟨Z2310,Z5826,Z2310,Z2310⟩,⟨(R u63 (R u31 Z3229 31) 63),(R (R Z7753 u28 28) u99 99),(R u63 (R u31 Z3229 31) 63),(R u63 (R u31 Z3229 31) 63)⟩⟩,⟨⟨(R Z462 u12 12),Z4986,(R Z462 u12 12),(R Z462 u12 12)⟩,⟨(R Z1472 u61 61),(R Z5518 u93 93),(R Z1472 u61 61),(R Z1472 u61 61)⟩,⟨(R u121 Z2535 121),(R Z6228 u52 52),(R u121 Z2535 121),(R u121 Z2535 121)⟩,Z3545⟩,⟨⟨(R Z675 u16 16),(R (R Z5102 u84 84) u93 93),(R Z675 u16 16),(R Z675 u16 16)⟩,⟨Z1822,(R (R Z5605 u38 38) u102 102),Z1822,Z1822⟩,⟨(R Z2743 u61 61),(R Z6741 u99 99),(R Z2743 u61 61),(R Z2743 u61 61)⟩,Z3821⟩⟩,⟨⟨⟨(R u65 Z25 65),(R Z4392 u93 93),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1032,Z5242,Z1032,Z1032⟩,⟨(R Z2188 u122 122),(R (R Z5735 u38 38) u102 102),(R Z2188 u122 122),(R Z2188 u122 122)⟩,⟨(R u62 (R u57 Z2966 57) 62),(R Z7256 u28 28),(R u62 (R u57 Z2966 57) 62),(R u62 (R u57 Z2966 57) 62)⟩⟩,⟨⟨(R u71 Z318 71),(R Z4904 u84 84),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R Z1229 u84 84),Z5448,(R Z1229 u84 84),(R Z1229 u84 84)⟩,⟨Z2347,Z5906,Z2347,Z2347⟩,⟨Z3326,(R Z7838 u52 52),Z3326,Z3326⟩⟩,⟨⟨Z493,(R (R Z5008 u38 38) u102 102),Z493,Z493⟩,⟨(R u31 Z1574 31),(R (R (R Z5536 u38 38) u93 93) u102 102),(R u31 Z1574 31),(R u31 Z1574 31)⟩,⟨(R u82 Z2596 82),(R Z6412 u28 28),(R u82 Z2596 82),(R u82 Z2596 82)⟩,Z3641⟩,⟨⟨(R u80 (R u71 Z733 71) 80),(R Z5123 u84 84),(R u80 (R u71 Z733 71) 80),(R u80 (R u71 Z733 71) 80)⟩,⟨Z1871,Z5636,Z1871,Z1871⟩,⟨(R u62 Z2783 62),(R Z6845 u28 28),(R u62 Z2783 62),(R u62 Z2783 62)⟩,Z3861⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4497,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1080,(R (R Z5262 u38 38) u102 102),Z1080,Z1080⟩,⟨Z2243,Z5758,Z2243,Z2243⟩,⟨(R u121 Z3048 121),(R Z7576 u52 52),(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨(R u7 Z335 7),Z4932,(R u7 Z335 7),(R u7 Z335 7)⟩,⟨Z1341,Z5468,Z1341,Z1341⟩,⟨Z2402,Z6016,Z2402,Z2402⟩,Z3384⟩,⟨⟨(R u80 (R u76 Z579 76) 80),Z5031,(R u80 (R u76 Z579 76) 80),(R u80 (R u76 Z579 76) 80)⟩,⟨(R u65 Z1694 65),(R Z5559 u93 93),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2648,(R Z6508 u99 99),Z2648,Z2648⟩,Z3707⟩,⟨⟨(R u80 Z800 80),(R Z5150 u84 84),(R u80 Z800 80),(R u80 Z800 80)⟩,⟨Z1977,Z5669,Z1977,Z1977⟩,⟨(R u63 Z2842 63),Z6888,(R u63 Z2842 63),(R u63 Z2842 63)⟩,Z3883⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R (R Z4548 u38 38) u102 102),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R u31 (R u7 Z1137 7) 31),Z5283,(R u31 (R u7 Z1137 7) 31),(R u31 (R u7 Z1137 7) 31)⟩,⟨(R u76 Z2277 76),Z5790,(R u76 Z2277 76),(R u76 Z2277 76)⟩,⟨(R Z3121 u122 122),(R Z7685 u52 52),(R Z3121 u122 122),(R Z3121 u122 122)⟩⟩,⟨⟨(R u1 Z404 1),(R (R (R Z4968 u38 38) u93 93) u102 102),(R u1 Z404 1),(R u1 Z404 1)⟩,⟨(R u90 Z1421 90),Z5492,(R u90 Z1421 90),(R u90 Z1421 90)⟩,⟨(R Z2453 u127 127),Z6108,(R Z2453 u127 127),(R Z2453 u127 127)⟩,Z3445⟩,⟨⟨Z615,(R Z5061 u84 84),Z615,Z615⟩,⟨Z1758,Z5588,Z1758,Z1758⟩,⟨Z2706,(R Z6632 u99 99),Z2706,Z2706⟩,Z3762⟩,⟨⟨(R u65 Z853 65),(R Z5208 u93 93),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R u40 Z2048 40),Z5693,(R u40 Z2048 40),(R u40 Z2048 40)⟩,⟨Z2882,Z6967,Z2882,Z2882⟩,(R Z4167 u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z4355,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z958,(R Z5229 u93 93),Z958,Z958⟩,⟨Z2136,(R (R Z5721 u38 38) u102 102),Z2136,Z2136⟩,⟨(R (R u57 Z2948 57) u61 61),(R Z7178 u28 28),(R (R u57 Z2948 57) u61 61),(R (R u57 Z2948 57) u61 61)⟩⟩,⟨⟨(R Z269 u38 38),Z4616,(R Z269 u38 38),(R Z269 u38 38)⟩,⟨Z1197,Z5434,Z1197,Z1197⟩,⟨(R Z2319 u61 61),Z5840,(R Z2319 u61 61),(R Z2319 u61 61)⟩,⟨(R u126 Z3301 126),(R (R Z7764 u28 28) u52 52),(R u126 Z3301 126),(R u126 Z3301 126)⟩⟩,⟨⟨(R u90 Z472 90),Z4992,(R u90 Z472 90),(R u90 Z472 90)⟩,⟨(R u62 Z1515 62),(R Z5523 u93 93),(R u62 Z1515 62),(R u62 Z1515 62)⟩,⟨(R u121 Z2544 121),Z6252,(R u121 Z2544 121),(R u121 Z2544 121)⟩,Z3593⟩,⟨⟨(R u80 Z680 80),(R (R Z5107 u84 84) u93 93),(R u80 Z680 80),(R u80 Z680 80)⟩,⟨(R u40 Z1829 40),Z5610,(R u40 Z1829 40),(R u40 Z1829 40)⟩,⟨Z2758,(R Z6757 u99 99),Z2758,Z2758⟩,Z3827⟩⟩,⟨⟨⟨(R u65 Z29 65),(R Z4414 u93 93),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1049,(R (R Z5247 u38 38) u102 102),Z1049,Z1049⟩,⟨Z2198,(R (R Z5740 u38 38) u102 102),Z2198,Z2198⟩,⟨(R u63 (R u57 Z3019 57) 63),Z7287,(R u63 (R u57 Z3019 57) 63),(R u63 (R u57 Z3019 57) 63)⟩⟩,⟨⟨(R u71 Z322 71),(R Z4912 u84 84),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R Z1234 u84 84),Z5452,(R Z1234 u84 84),(R Z1234 u84 84)⟩,⟨(R u62 Z2358 62),Z5942,(R u62 Z2358 62),(R u62 Z2358 62)⟩,Z3351⟩,⟨⟨(R u76 Z522 76),Z5013,(R u76 Z522 76),(R u76 Z522 76)⟩,⟨(R u80 Z1649 80),(R (R (R Z5540 u38 38) u93 93) u102 102),(R u80 Z1649 80),(R u80 Z1649 80)⟩,⟨(R Z2607 u122 122),Z6440,(R Z2607 u122 122),(R Z2607 u122 122)⟩,Z3647⟩,⟨⟨(R u71 Z746 71),(R Z5129 u84 84),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R Z1894 u38 38),Z5650,(R Z1894 u38 38),(R Z1894 u38 38)⟩,⟨(R u126 Z2800 126),Z6859,(R u126 Z2800 126),(R u126 Z2800 126)⟩,Z3866⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R Z4514 u38 38) u102 102),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R Z1099 u18 18),(R (R Z5266 u38 38) u102 102),(R Z1099 u18 18),(R Z1099 u18 18)⟩,⟨Z2248,Z5765,Z2248,Z2248⟩,⟨(R Z3069 u127 127),(R Z7591 u28 28),(R Z3069 u127 127),(R Z3069 u127 127)⟩⟩,⟨⟨(R u40 (R u7 Z341 7) 40),(R Z4952 u93 93),(R u40 (R u7 Z341 7) 40),(R u40 (R u7 Z341 7) 40)⟩,⟨(R u31 Z1359 31),Z5477,(R u31 Z1359 31),(R u31 Z1359 31)⟩,⟨(R u63 Z2409 63),Z6032,(R u63 Z2409 63),(R u63 Z2409 63)⟩,Z3390⟩,⟨⟨(R u80 (R u76 Z583 76) 80),Z5036,(R u80 (R u76 Z583 76) 80),(R u80 (R u76 Z583 76) 80)⟩,⟨(R Z1706 u99 99),(R Z5563 u93 93),(R Z1706 u99 99),(R Z1706 u99 99)⟩,⟨(R Z2662 u99 99),Z6532,(R Z2662 u99 99),(R Z2662 u99 99)⟩,Z3713⟩,⟨⟨(R u80 Z808 80),(R Z5158 u84 84),(R u80 Z808 80),(R u80 Z808 80)⟩,⟨(R u40 (R u7 Z1987 7) 40),Z5674,(R u40 (R u7 Z1987 7) 40),(R u40 (R u7 Z1987 7) 40)⟩,⟨Z2855,Z6893,Z2855,Z2855⟩,Z3927⟩⟩,⟨⟨⟨(R Z163 u12 12),Z4564,(R Z163 u12 12),(R Z163 u12 12)⟩,⟨(R u7 Z1145 7),Z5303,(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨Z2282,Z5798,Z2282,Z2282⟩,⟨(R u62 Z3190 62),(R (R Z7695 u28 28) u52 52),(R u62 Z3190 62),(R u62 Z3190 62)⟩⟩,⟨⟨(R u65 Z421 65),(R Z4972 u93 93),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1427,Z5499,Z1427,Z1427⟩,⟨(R (R Z2477 u16 16) u64 64),(R Z6144 u99 99),(R (R Z2477 u16 16) u64 64),(R (R Z2477 u16 16) u64 64)⟩,Z3501⟩,⟨⟨Z625,(R Z5065 u84 84),Z625,Z625⟩,⟨Z1762,Z5592,Z1762,Z1762⟩,⟨(R Z2716 u84 84),(R Z6652 u99 99),(R Z2716 u84 84),(R Z2716 u84 84)⟩,Z3778⟩,⟨⟨(R u82 Z897 82),Z5212,(R u82 Z897 82),(R u82 Z897 82)⟩,⟨(R u40 (R Z2054 u38 38) 40),Z5699,(R u40 (R Z2054 u38 38) 40),(R u40 (R Z2054 u38 38) 40)⟩,⟨Z2908,(R Z6995 u28 28),Z2908,Z2908⟩,(R Z4200 u93 93)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R Z4376 u93 93),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R Z968 u84 84),(R Z5233 u93 93),(R Z968 u84 84),(R Z968 u84 84)⟩,⟨Z2159,(R (R Z5726 u38 38) u102 102),Z2159,Z2159⟩,⟨(R u121 Z2957 121),(R Z7238 u28 28),(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨Z294,Z4651,Z294,Z294⟩,⟨Z1205,Z5438,Z1205,Z1205⟩,⟨Z2330,Z5847,Z2330,Z2330⟩,⟨(R u126 Z3305 126),(R (R Z7768 u28 28) u52 52),(R u126 Z3305 126),(R u126 Z3305 126)⟩⟩,⟨⟨(R u76 Z479 76),Z4998,(R u76 Z479 76),(R u76 Z479 76)⟩,⟨(R u63 (R u31 Z1557 31) 63),(R Z5527 u93 93),(R u63 (R u31 Z1557 31) 63),(R u63 (R u31 Z1557 31) 63)⟩,⟨(R u121 Z2551 121),Z6272,(R u121 Z2551 121),(R u121 Z2551 121)⟩,Z3613⟩,⟨⟨(R Z703 u94 94),(R (R Z5113 u84 84) u93 93),(R Z703 u94 94),(R Z703 u94 94)⟩,⟨Z1858,Z5619,Z1858,Z1858⟩,⟨Z2767,(R Z6808 u28 28),Z2767,Z2767⟩,Z3833⟩⟩,⟨⟨⟨(R u65 Z33 65),(R (R Z4427 u38 38) u102 102),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R Z1070 u93 93),Z5252,(R Z1070 u93 93),(R Z1070 u93 93)⟩,⟨Z2222,(R (R Z5745 u38 38) u102 102),Z2222,Z2222⟩,⟨(R u63 (R u57 Z3029 57) 63),(R Z7322 u28 28),(R u63 (R u57 Z3029 57) 63),(R u63 (R u57 Z3029 57) 63)⟩⟩,⟨⟨(R u71 Z327 71),(R Z4923 u93 93),(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R u121 (R u90 Z1270 90) 121),(R (R Z5457 u38 38) u102 102),(R u121 (R u90 Z1270 90) 121),(R u121 (R u90 Z1270 90) 121)⟩,⟨(R u126 Z2377 126),Z5968,(R u126 Z2377 126),(R u126 Z2377 126)⟩,Z3357⟩,⟨⟨(R u76 Z529 76),Z5017,(R u76 Z529 76),(R u76 Z529 76)⟩,⟨(R (R Z1654 u94 94) u95 95),(R Z5545 u93 93),(R (R Z1654 u94 94) u95 95),(R (R Z1654 u94 94) u95 95)⟩,⟨(R Z2634 u52 52),(R Z6468 u99 99),(R Z2634 u52 52),(R Z2634 u52 52)⟩,Z3663⟩,⟨⟨(R u80 Z788 80),(R (R (R Z5140 u38 38) u84 84) u102 102),(R u80 Z788 80),(R u80 Z788 80)⟩,⟨Z1909,(R (R Z5656 u38 38) u102 102),Z1909,Z1909⟩,⟨(R u126 Z2813 126),(R Z6866 u99 99),(R u126 Z2813 126),(R u126 Z2813 126)⟩,Z3875⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R Z4526 u38 38) u102 102),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u82 Z1108 82),Z5271,(R u82 Z1108 82),(R u82 Z1108 82)⟩,⟨Z2256,Z5772,Z2256,Z2256⟩,⟨(R (R Z3094 u28 28) u64 64),(R Z7596 u28 28),(R (R Z3094 u28 28) u64 64),(R (R Z3094 u28 28) u64 64)⟩⟩,⟨⟨(R u71 Z363 71),Z4956,(R u71 Z363 71),(R u71 Z363 71)⟩,⟨Z1376,Z5482,Z1376,Z1376⟩,⟨Z2428,Z6060,Z2428,Z2428⟩,Z3422⟩,⟨⟨(R u76 Z588 76),Z5042,(R u76 Z588 76),(R u76 Z588 76)⟩,⟨(R Z1734 u38 38),(R Z5572 u93 93),(R Z1734 u38 38),(R Z1734 u38 38)⟩,⟨Z2693,(R Z6560 u28 28),Z2693,Z2693⟩,Z3733⟩,⟨⟨(R u1 Z827 1),(R Z5169 u84 84),(R u1 Z827 1),(R u1 Z827 1)⟩,⟨(R u7 Z1995 7),Z5678,(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R Z2872 u127 127),Z6898,(R Z2872 u127 127),(R Z2872 u127 127)⟩,Z4099⟩⟩,⟨⟨⟨(R Z190 u84 84),Z4578,(R Z190 u84 84),(R Z190 u84 84)⟩,⟨(R u71 Z1158 71),(R (R (R Z5420 u38 38) u93 93) u102 102),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R u76 Z2286 76),Z5805,(R u76 Z2286 76),(R u76 Z2286 76)⟩,⟨(R (R u62 (R Z3194 u61 61) 62) u64 64),(R Z7732 u52 52),(R (R u62 (R Z3194 u61 61) 62) u64 64),(R (R u62 (R Z3194 u61 61) 62) u64 64)⟩⟩,⟨⟨(R u65 Z428 65),(R Z4976 u93 93),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u90 (R u76 Z1436 76) 90),(R (R (R Z5510 u38 38) u93 93) u102 102),(R u90 (R u76 Z1436 76) 90),(R u90 (R u76 Z1436 76) 90)⟩,⟨(R u80 Z2493 80),Z6172,(R u80 Z2493 80),(R u80 Z2493 80)⟩,Z3512⟩,⟨⟨(R Z646 u93 93),(R Z5071 u84 84),(R Z646 u93 93),(R Z646 u93 93)⟩,⟨Z1779,Z5596,Z1779,Z1779⟩,⟨Z2722,Z6692,Z2722,Z2722⟩,Z3784⟩,⟨⟨(R u90 (R u82 Z910 82) 90),Z5216,(R u90 (R u82 Z910 82) 90),(R u90 (R u82 Z910 82) 90)⟩,⟨(R u57 Z2089 57),(R (R Z5708 u38 38) u102 102),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨Z2917,(R Z7032 u52 52),Z2917,Z2917⟩,Z4239⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z4382 u93 93),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R (R (R Z994 u18 18) u28 28) u52 52),Z5238,(R (R (R Z994 u18 18) u28 28) u52 52),(R (R (R Z994 u18 18) u28 28) u52 52)⟩,⟨(R Z2183 u122 122),(R (R Z5730 u38 38) u102 102),(R Z2183 u122 122),(R Z2183 u122 122)⟩,⟨(R u121 Z2961 121),(R (R Z7250 u28 28) u99 99),(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R Z298 u102 102),Z4668,(R Z298 u102 102),(R Z298 u102 102)⟩,⟨Z1217,(R (R Z5443 u38 38) u102 102),Z1217,Z1217⟩,⟨Z2342,Z5864,Z2342,Z2342⟩,⟨Z3318,(R Z7813 u52 52),Z3318,Z3318⟩⟩,⟨⟨(R u90 Z483 90),(R (R Z5004 u38 38) u102 102),(R u90 Z483 90),(R u90 Z483 90)⟩,⟨(R u63 (R u31 Z1566 31) 63),(R (R (R Z5532 u38 38) u93 93) u102 102),(R u63 (R u31 Z1566 31) 63),(R u63 (R u31 Z1566 31) 63)⟩,⟨(R (R Z2583 u18 18) u52 52),Z6292,(R (R Z2583 u18 18) u52 52),(R (R Z2583 u18 18) u52 52)⟩,Z3620⟩,⟨⟨(R u7 Z720 7),(R Z5119 u84 84),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R (R Z1865 u99 99) u104 104),Z5627,(R (R Z1865 u99 99) u104 104),(R (R Z1865 u99 99) u104 104)⟩,⟨Z2772,Z6835,Z2772,Z2772⟩,Z3854⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4478,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R Z1075 u93 93),(R (R Z5258 u38 38) u102 102),(R Z1075 u93 93),(R Z1075 u93 93)⟩,⟨(R Z2239 u99 99),Z5754,(R Z2239 u99 99),(R Z2239 u99 99)⟩,⟨(R u57 Z3033 57),(R Z7359 u28 28),(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨(R u71 Z331 71),Z4928,(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R u90 (R u82 Z1316 82) 90),(R (R Z5461 u38 38) u102 102),(R u90 (R u82 Z1316 82) 90),(R u90 (R u82 Z1316 82) 90)⟩,⟨(R u126 Z2390 126),(R Z5992 u28 28),(R u126 Z2390 126),(R u126 Z2390 126)⟩,Z3375⟩,⟨⟨(R u76 Z574 76),Z5023,(R u76 Z574 76),(R u76 Z574 76)⟩,⟨(R u1 Z1672 1),(R Z5551 u93 93),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2640,(R Z6488 u52 52),Z2640,Z2640⟩,Z3689⟩,⟨⟨(R u80 (R u76 Z795 76) 80),(R (R (R Z5145 u38 38) u84 84) u102 102),(R u80 (R u76 Z795 76) 80),(R u80 (R u76 Z795 76) 80)⟩,⟨(R Z1920 u102 102),Z5663,(R Z1920 u102 102),(R Z1920 u102 102)⟩,⟨(R u63 Z2827 63),Z6880,(R u63 Z2827 63),(R u63 Z2827 63)⟩,Z3879⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R (R Z4540 u38 38) u102 102),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R Z1126 u94 94),Z5275,(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨Z2273,Z5780,Z2273,Z2273⟩,⟨Z3117,(R Z7649 u28 28),Z3117,Z3117⟩⟩,⟨⟨Z387,Z4961,Z387,Z387⟩,⟨(R Z1390 u95 95),Z5486,(R Z1390 u95 95),(R Z1390 u95 95)⟩,⟨Z2449,Z6088,Z2449,Z2449⟩,Z3428⟩,⟨⟨(R u76 Z592 76),Z5048,(R u76 Z592 76),(R u76 Z592 76)⟩,⟨Z1746,(R Z5578 u93 93),Z1746,Z1746⟩,⟨Z2698,(R Z6568 u28 28),Z2698,Z2698⟩,Z3756⟩,⟨⟨(R u82 (R u65 Z845 65) 82),(R Z5176 u84 84),(R u82 (R u65 Z845 65) 82),(R u82 (R u65 Z845 65) 82)⟩,⟨(R u71 Z2019 71),Z5688,(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R Z2876 u127 127),(R Z6907 u28 28),(R Z2876 u127 127),(R Z2876 u127 127)⟩,(R Z4142 u84 84)⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),Z4594,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u71 Z1171 71),(R Z5424 u93 93),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨Z2295,Z5817,Z2295,Z2295⟩,⟨(R u126 Z3201 126),(R Z7747 u28 28),(R u126 Z3201 126),(R u126 Z3201 126)⟩⟩,⟨⟨Z440,Z4982,Z440,Z440⟩,⟨(R u31 Z1450 31),(R Z5514 u93 93),(R u31 Z1450 31),(R u31 Z1450 31)⟩,⟨(R u57 Z2512 57),(R Z6196 u28 28),(R u57 Z2512 57),(R u57 Z2512 57)⟩,Z3524⟩,⟨⟨(R Z651 u93 93),(R (R (R Z5091 u38 38) u84 84) u102 102),(R Z651 u93 93),(R Z651 u93 93)⟩,⟨Z1791,(R (R Z5601 u38 38) u102 102),Z1791,Z1791⟩,⟨Z2735,(R Z6724 u99 99),Z2735,Z2735⟩,Z3803⟩,⟨⟨Z924,Z5220,Z924,Z924⟩,⟨(R u121 Z2117 121),(R (R Z5712 u38 38) u102 102),(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R Z2927 u104 104),(R Z7097 u28 28),(R Z2927 u104 104),(R Z2927 u104 104)⟩,(R (R Z4327 u38 38) u102 102)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z4347,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z942,(R Z5226 u93 93),Z942,Z942⟩,⟨(R u121 Z2126 121),(R (R Z5718 u38 38) u102 102),(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u57 Z2940 57),(R Z7145 u99 99),(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),Z4603,(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨Z1189,(R Z5429 u93 93),Z1189,Z1189⟩,⟨Z2313,Z5829,Z2313,Z2313⟩,⟨(R u63 (R u31 Z3230 31) 63),(R Z7756 u28 28),(R u63 (R u31 Z3230 31) 63),(R u63 (R u31 Z3230 31) 63)⟩⟩,⟨⟨(R (R Z464 u12 12) u26 26),Z4987,(R (R Z464 u12 12) u26 26),(R (R Z464 u12 12) u26 26)⟩,⟨(R u62 Z1504 62),(R Z5519 u93 93),(R u62 Z1504 62),(R u62 Z1504 62)⟩,⟨(R u121 Z2538 121),Z6232,(R u121 Z2538 121),(R u121 Z2538 121)⟩,Z3550⟩,⟨⟨Z677,(R (R Z5103 u84 84) u93 93),Z677,Z677⟩,⟨(R u40 Z1823 40),(R (R Z5606 u38 38) u102 102),(R u40 Z1823 40),(R u40 Z1823 40)⟩,⟨(R Z2745 u61 61),Z6744,(R Z2745 u61 61),(R Z2745 u61 61)⟩,Z3823⟩⟩,⟨⟨⟨(R u65 Z26 65),(R Z4399 u93 93),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1044,Z5243,Z1044,Z1044⟩,⟨Z2189,(R (R Z5736 u38 38) u102 102),Z2189,Z2189⟩,⟨(R u62 (R u57 Z2970 57) 62),(R Z7270 u52 52),(R u62 (R u57 Z2970 57) 62),(R u62 (R u57 Z2970 57) 62)⟩⟩,⟨⟨(R u71 Z319 71),(R (R Z4907 u84 84) u93 93),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R Z1230 u84 84),Z5449,(R Z1230 u84 84),(R Z1230 u84 84)⟩,⟨Z2348,(R Z5914 u28 28),Z2348,Z2348⟩,⟨Z3328,(R Z7840 u52 52),Z3328,Z3328⟩⟩,⟨⟨(R Z514 u12 12),(R (R Z5009 u38 38) u102 102),(R Z514 u12 12),(R Z514 u12 12)⟩,⟨Z1606,(R (R (R Z5537 u38 38) u93 93) u102 102),Z1606,Z1606⟩,⟨(R u82 Z2599 82),(R Z6424 u99 99),(R u82 Z2599 82),(R u82 Z2599 82)⟩,Z3642⟩,⟨⟨(R u80 (R u71 Z736 71) 80),(R Z5125 u84 84),(R u80 (R u71 Z736 71) 80),(R u80 (R u71 Z736 71) 80)⟩,⟨Z1885,Z5640,Z1885,Z1885⟩,⟨(R u62 Z2787 62),(R (R Z6846 u28 28) u52 52),(R u62 Z2787 62),(R u62 Z2787 62)⟩,Z3862⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4499,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1090,(R (R Z5263 u38 38) u102 102),Z1090,Z1090⟩,⟨Z2244,Z5759,Z2244,Z2244⟩,⟨(R u121 Z3058 121),(R Z7578 u28 28),(R u121 Z3058 121),(R u121 Z3058 121)⟩⟩,⟨⟨(R u7 Z337 7),Z4933,(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R u31 Z1352 31),Z5471,(R u31 Z1352 31),(R u31 Z1352 31)⟩,⟨(R u63 Z2404 63),Z6020,(R u63 Z2404 63),(R u63 Z2404 63)⟩,Z3385⟩,⟨⟨(R u76 Z580 76),Z5032,(R u76 Z580 76),(R u76 Z580 76)⟩,⟨(R u65 Z1695 65),(R Z5560 u93 93),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨Z2657,Z6512,Z2657,Z2657⟩,Z3708⟩,⟨⟨(R u80 (R u76 Z801 76) 80),(R Z5151 u84 84),(R u80 (R u76 Z801 76) 80),(R u80 (R u76 Z801 76) 80)⟩,⟨(R u40 (R u7 Z1981 7) 40),Z5670,(R u40 (R u7 Z1981 7) 40),(R u40 (R u7 Z1981 7) 40)⟩,⟨Z2848,Z6889,Z2848,Z2848⟩,Z3885⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z4554,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R u7 Z1139 7),Z5289,(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u76 Z2278 76),Z5792,(R u76 Z2278 76),(R u76 Z2278 76)⟩,⟨(R Z3123 u122 122),(R (R Z7690 u28 28) u99 99),(R Z3123 u122 122),(R Z3123 u122 122)⟩⟩,⟨⟨(R u1 Z405 1),(R Z4969 u93 93),(R u1 Z405 1),(R u1 Z405 1)⟩,⟨(R u90 (R u76 Z1423 76) 90),Z5495,(R u90 (R u76 Z1423 76) 90),(R u90 (R u76 Z1423 76) 90)⟩,⟨Z2454,Z6120,Z2454,Z2454⟩,Z3452⟩,⟨⟨Z620,(R (R (R Z5062 u38 38) u84 84) u102 102),Z620,Z620⟩,⟨(R Z1759 u102 102),Z5589,(R Z1759 u102 102),(R Z1759 u102 102)⟩,⟨Z2709,(R Z6640 u99 99),Z2709,Z2709⟩,Z3763⟩,⟨⟨(R u65 Z854 65),Z5209,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R u40 Z2050 40),Z5694,(R u40 Z2050 40),(R u40 Z2050 40)⟩,⟨(R u40 Z2888 40),(R Z6972 u28 28),(R u40 Z2888 40),(R u40 Z2888 40)⟩,(R Z4178 u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z4356,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R Z964 u84 84),(R Z5230 u93 93),(R Z964 u84 84),(R Z964 u84 84)⟩,⟨Z2141,(R (R Z5722 u38 38) u102 102),Z2141,Z2141⟩,⟨(R u121 Z2954 121),Z7187,(R u121 Z2954 121),(R u121 Z2954 121)⟩⟩,⟨⟨(R Z270 u38 38),Z4627,(R Z270 u38 38),(R Z270 u38 38)⟩,⟨Z1200,Z5435,Z1200,Z1200⟩,⟨(R Z2321 u61 61),Z5841,(R Z2321 u61 61),(R Z2321 u61 61)⟩,⟨(R u126 Z3302 126),(R Z7765 u28 28),(R u126 Z3302 126),(R u126 Z3302 126)⟩⟩,⟨⟨Z473,Z4993,Z473,Z473⟩,⟨(R u62 Z1516 62),(R Z5524 u93 93),(R u62 Z1516 62),(R u62 Z1516 62)⟩,⟨(R u121 Z2547 121),(R Z6256 u28 28),(R u121 Z2547 121),(R u121 Z2547 121)⟩,Z3609⟩,⟨⟨Z683,(R (R Z5108 u84 84) u93 93),Z683,Z683⟩,⟨(R u40 Z1831 40),Z5611,(R u40 Z1831 40),(R u40 Z1831 40)⟩,⟨Z2761,(R Z6762 u52 52),Z2761,Z2761⟩,Z3828⟩⟩,⟨⟨⟨(R u65 Z30 65),Z4422,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1053,Z5248,Z1053,Z1053⟩,⟨Z2207,(R (R Z5741 u38 38) u102 102),Z2207,Z2207⟩,⟨(R u57 Z3020 57),(R Z7288 u52 52),(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R u71 Z324 71),(R Z4913 u84 84),(R u71 Z324 71),(R u71 Z324 71)⟩,⟨Z1235,(R (R Z5454 u38 38) u102 102),Z1235,Z1235⟩,⟨(R u62 Z2360 62),Z5956,(R u62 Z2360 62),(R u62 Z2360 62)⟩,Z3352⟩,⟨⟨(R u76 Z523 76),Z5014,(R u76 Z523 76),(R u76 Z523 76)⟩,⟨Z1650,(R Z5542 u93 93),Z1650,Z1650⟩,⟨Z2613,Z6448,Z2613,Z2613⟩,Z3649⟩,⟨⟨(R u71 Z749 71),(R Z5134 u84 84),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨(R Z1895 u38 38),(R (R Z5653 u38 38) u102 102),(R Z1895 u38 38),(R Z1895 u38 38)⟩,⟨(R u126 Z2803 126),(R Z6861 u52 52),(R u126 Z2803 126),(R u126 Z2803 126)⟩,Z3868⟩⟩,⟨⟨⟨(R u82 (R u65 Z67 65) 82),(R (R Z4518 u38 38) u102 102),(R u82 (R u65 Z67 65) 82),(R u82 (R u65 Z67 65) 82)⟩,⟨(R Z1101 u18 18),Z5268,(R Z1101 u18 18),(R Z1101 u18 18)⟩,⟨Z2250,Z5768,Z2250,Z2250⟩,⟨Z3071,(R Z7593 u28 28),Z3071,Z3071⟩⟩,⟨⟨(R u40 (R u7 Z344 7) 40),Z4953,(R u40 (R u7 Z344 7) 40),(R u40 (R u7 Z344 7) 40)⟩,⟨(R Z1365 u28 28),Z5478,(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨(R u63 Z2411 63),Z6036,(R u63 Z2411 63),(R u63 Z2411 63)⟩,Z3412⟩,⟨⟨(R u80 (R u76 Z584 76) 80),Z5037,(R u80 (R u76 Z584 76) 80),(R u80 (R u76 Z584 76) 80)⟩,⟨Z1712,(R Z5564 u93 93),Z1712,Z1712⟩,⟨(R Z2663 u99 99),(R (R Z6544 u28 28) u99 99),(R Z2663 u99 99),(R Z2663 u99 99)⟩,Z3716⟩,⟨⟨Z811,(R Z5159 u84 84),Z811,Z811⟩,⟨(R u7 Z1990 7),Z5675,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨Z2857,(R Z6894 u99 99),Z2857,Z2857⟩,Z4074⟩⟩,⟨⟨⟨Z164,Z4567,Z164,Z164⟩,⟨(R u31 (R u7 Z1146 7) 31),Z5310,(R u31 (R u7 Z1146 7) 31),(R u31 (R u7 Z1146 7) 31)⟩,⟨(R u76 Z2283 76),Z5799,(R u76 Z2283 76),(R u76 Z2283 76)⟩,⟨(R u62 Z3191 62),(R Z7696 u28 28),(R u62 Z3191 62),(R u62 Z3191 62)⟩⟩,⟨⟨(R u65 Z422 65),(R Z4973 u93 93),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u76 Z1430 76),Z5503,(R u76 Z1430 76),(R u76 Z1430 76)⟩,⟨(R u80 Z2484 80),Z6148,(R u80 Z2484 80),(R u80 Z2484 80)⟩,Z3503⟩,⟨⟨Z629,(R Z5066 u84 84),Z629,Z629⟩,⟨(R Z1763 u102 102),Z5593,(R Z1763 u102 102),(R Z1763 u102 102)⟩,⟨(R Z2717 u84 84),Z6664,(R Z2717 u84 84),(R Z2717 u84 84)⟩,Z3780⟩,⟨⟨(R u90 (R u82 Z899 82) 90),Z5213,(R u90 (R u82 Z899 82) 90),(R u90 (R u82 Z899 82) 90)⟩,⟨(R u40 Z2055 40),Z5700,(R u40 Z2055 40),(R u40 Z2055 40)⟩,⟨Z2909,(R (R Z6999 u28 28) u52 52),Z2909,Z2909⟩,(R (R Z4211 u38 38) u102 102)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R (R (R Z4377 u38 38) u93 93) u102 102),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z969,Z5235,Z969,Z969⟩,⟨Z2164,(R (R Z5727 u38 38) u102 102),Z2164,Z2164⟩,⟨(R u121 Z2958 121),Z7245,(R u121 Z2958 121),(R u121 Z2958 121)⟩⟩,⟨⟨(R Z295 u102 102),Z4654,(R Z295 u102 102),(R Z295 u102 102)⟩,⟨Z1206,Z5439,Z1206,Z1206⟩,⟨Z2332,Z5848,Z2332,Z2332⟩,⟨(R u126 Z3306 126),(R Z7799 u99 99),(R u126 Z3306 126),(R u126 Z3306 126)⟩⟩,⟨⟨(R u90 (R u76 Z480 76) 90),Z4999,(R u90 (R u76 Z480 76) 90),(R u90 (R u76 Z480 76) 90)⟩,⟨(R u63 (R u31 Z1560 31) 63),(R Z5528 u93 93),(R u63 (R u31 Z1560 31) 63),(R u63 (R u31 Z1560 31) 63)⟩,⟨Z2560,Z6280,Z2560,Z2560⟩,Z3615⟩,⟨⟨Z705,(R Z5115 u84 84),Z705,Z705⟩,⟨Z1859,Z5622,Z1859,Z1859⟩,⟨Z2769,Z6814,Z2769,Z2769⟩,Z3835⟩⟩,⟨⟨⟨(R u65 Z34 65),(R (R Z4428 u38 38) u102 102),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1072,Z5254,Z1072,Z1072⟩,⟨(R Z2236 u99 99),(R (R Z5747 u38 38) u102 102),(R Z2236 u99 99),(R Z2236 u99 99)⟩,⟨(R u63 (R u57 Z3030 57) 63),(R Z7333 u28 28),(R u63 (R u57 Z3030 57) 63),(R u63 (R u57 Z3030 57) 63)⟩⟩,⟨⟨(R u71 Z328 71),Z4924,(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R u121 (R u90 Z1271 90) 121),(R (R Z5458 u38 38) u102 102),(R u121 (R u90 Z1271 90) 121),(R u121 (R u90 Z1271 90) 121)⟩,⟨(R u126 Z2380 126),Z5980,(R u126 Z2380 126),(R u126 Z2380 126)⟩,Z3359⟩,⟨⟨Z535,Z5018,Z535,Z535⟩,⟨Z1659,(R Z5546 u93 93),Z1659,Z1659⟩,⟨(R Z2635 u52 52),Z6472,(R Z2635 u52 52),(R Z2635 u52 52)⟩,Z3665⟩,⟨⟨(R u80 (R u76 Z790 76) 80),(R (R (R Z5141 u38 38) u84 84) u102 102),(R u80 (R u76 Z790 76) 80),(R u80 (R u76 Z790 76) 80)⟩,⟨Z1911,(R (R Z5658 u38 38) u102 102),Z1911,Z1911⟩,⟨(R u126 Z2816 126),(R (R Z6867 u52 52) u99 99),(R u126 Z2816 126),(R u126 Z2816 126)⟩,Z3876⟩⟩,⟨⟨⟨(R u82 (R u65 Z71 65) 82),(R (R Z4528 u38 38) u102 102),(R u82 (R u65 Z71 65) 82),(R u82 (R u65 Z71 65) 82)⟩,⟨(R u82 Z1114 82),Z5272,(R u82 Z1114 82),(R u82 Z1114 82)⟩,⟨Z2259,Z5775,Z2259,Z2259⟩,⟨(R (R (R Z3097 u28 28) u52 52) u64 64),(R (R Z7616 u52 52) u99 99),(R (R (R Z3097 u28 28) u52 52) u64 64),(R (R (R Z3097 u28 28) u52 52) u64 64)⟩⟩,⟨⟨(R u80 (R u71 Z365 71) 80),Z4957,(R u80 (R u71 Z365 71) 80),(R u80 (R u71 Z365 71) 80)⟩,⟨Z1377,Z5483,Z1377,Z1377⟩,⟨Z2429,Z6072,Z2429,Z2429⟩,Z3424⟩,⟨⟨(R u80 (R u76 Z589 76) 80),Z5043,(R u80 (R u76 Z589 76) 80),(R u80 (R u76 Z589 76) 80)⟩,⟨(R Z1735 u38 38),(R Z5574 u93 93),(R Z1735 u38 38),(R Z1735 u38 38)⟩,⟨Z2694,(R (R Z6561 u28 28) u52 52),Z2694,Z2694⟩,Z3735⟩,⟨⟨(R u1 Z828 1),(R Z5172 u84 84),(R u1 Z828 1),(R u1 Z828 1)⟩,⟨(R u7 Z1996 7),Z5680,(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R Z2873 u127 127),(R Z6899 u52 52),(R Z2873 u127 127),(R Z2873 u127 127)⟩,Z4100⟩⟩,⟨⟨⟨Z194,Z4582,Z194,Z194⟩,⟨(R u71 Z1161 71),(R Z5421 u93 93),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R u76 Z2287 76),Z5811,(R u76 Z2287 76),(R u76 Z2287 76)⟩,⟨(R u126 Z3195 126),(R (R Z7741 u28 28) u99 99),(R u126 Z3195 126),(R u126 Z3195 126)⟩⟩,⟨⟨(R u65 Z430 65),(R Z4977 u93 93),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u76 Z1439 76),(R Z5511 u93 93),(R u76 Z1439 76),(R u76 Z1439 76)⟩,⟨(R Z2501 u104 104),Z6184,(R Z2501 u104 104),(R Z2501 u104 104)⟩,Z3517⟩,⟨⟨Z647,(R (R Z5088 u84 84) u93 93),Z647,Z647⟩,⟨Z1787,(R (R Z5598 u38 38) u102 102),Z1787,Z1787⟩,⟨Z2723,(R Z6704 u52 52),Z2723,Z2723⟩,Z3786⟩,⟨⟨(R (R u82 Z913 82) u84 84),Z5217,(R (R u82 Z913 82) u84 84),(R (R u82 Z913 82) u84 84)⟩,⟨(R u57 Z2095 57),(R (R Z5709 u38 38) u102 102),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨Z2922,Z7033,Z2922,Z2922⟩,(R Z4314 u93 93)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z4386 u93 93),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R (R (R Z996 u18 18) u28 28) u52 52),Z5239,(R (R (R Z996 u18 18) u28 28) u52 52),(R (R (R Z996 u18 18) u28 28) u52 52)⟩,⟨(R Z2185 u122 122),(R (R Z5732 u38 38) u102 102),(R Z2185 u122 122),(R Z2185 u122 122)⟩,⟨(R u121 Z2962 121),(R Z7253 u28 28),(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R u7 Z304 7),Z4679,(R u7 Z304 7),(R u7 Z304 7)⟩,⟨Z1222,Z5444,Z1222,Z1222⟩,⟨Z2344,Z5866,Z2344,Z2344⟩,⟨Z3319,(R Z7827 u99 99),Z3319,Z3319⟩⟩,⟨⟨Z484,(R (R Z5005 u38 38) u102 102),Z484,Z484⟩,⟨(R u63 (R u31 Z1568 31) 63),(R (R (R Z5533 u38 38) u93 93) u102 102),(R u63 (R u31 Z1568 31) 63),(R u63 (R u31 Z1568 31) 63)⟩,⟨(R (R Z2584 u18 18) u52 52),Z6404,(R (R Z2584 u18 18) u52 52),(R (R Z2584 u18 18) u52 52)⟩,Z3632⟩,⟨⟨(R u31 (R u7 Z722 7) 31),(R Z5120 u84 84),(R u31 (R u7 Z722 7) 31),(R u31 (R u7 Z722 7) 31)⟩,⟨(R (R Z1866 u99 99) u104 104),Z5629,(R (R Z1866 u99 99) u104 104),(R (R Z1866 u99 99) u104 104)⟩,⟨(R u62 Z2774 62),(R Z6840 u28 28),(R u62 Z2774 62),(R u62 Z2774 62)⟩,Z3858⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4486,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1076,(R (R Z5259 u38 38) u102 102),Z1076,Z1076⟩,⟨(R Z2240 u99 99),Z5755,(R Z2240 u99 99),(R Z2240 u99 99)⟩,⟨(R u57 Z3034 57),(R (R Z7360 u28 28) u52 52),(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨(R u71 Z332 71),Z4929,(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R u90 (R u82 Z1322 82) 90),(R (R Z5462 u38 38) u102 102),(R u90 (R u82 Z1322 82) 90),(R u90 (R u82 Z1322 82) 90)⟩,⟨(R u126 Z2393 126),Z6000,(R u126 Z2393 126),(R u126 Z2393 126)⟩,Z3378⟩,⟨⟨(R u76 Z576 76),Z5025,(R u76 Z576 76),(R u76 Z576 76)⟩,⟨(R u1 Z1674 1),(R Z5552 u93 93),(R u1 Z1674 1),(R u1 Z1674 1)⟩,⟨Z2643,Z6492,Z2643,Z2643⟩,Z3690⟩,⟨⟨(R u80 (R u76 Z796 76) 80),(R (R (R Z5146 u38 38) u84 84) u102 102),(R u80 (R u76 Z796 76) 80),(R u80 (R u76 Z796 76) 80)⟩,⟨(R Z1921 u102 102),Z5665,(R Z1921 u102 102),(R Z1921 u102 102)⟩,⟨(R u63 Z2830 63),(R Z6881 u52 52),(R u63 Z2830 63),(R u63 Z2830 63)⟩,Z3880⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R (R Z4543 u38 38) u102 102),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z1129,Z5278,Z1129,Z1129⟩,⟨Z2274,Z5783,Z2274,Z2274⟩,⟨(R Z3118 u122 122),(R (R Z7650 u28 28) u52 52),(R Z3118 u122 122),(R Z3118 u122 122)⟩⟩,⟨⟨(R u1 Z389 1),Z4963,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1391,Z5488,Z1391,Z1391⟩,⟨(R Z2450 u127 127),Z6092,(R Z2450 u127 127),(R Z2450 u127 127)⟩,Z3430⟩,⟨⟨(R u76 Z596 76),(R Z5058 u84 84),(R u76 Z596 76),(R u76 Z596 76)⟩,⟨Z1752,(R Z5581 u93 93),Z1752,Z1752⟩,⟨Z2700,Z6616,Z2700,Z2700⟩,Z3758⟩,⟨⟨(R u82 (R u65 Z847 65) 82),(R Z5180 u84 84),(R u82 (R u65 Z847 65) 82),(R u82 (R u65 Z847 65) 82)⟩,⟨(R u71 Z2023 71),Z5689,(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R Z2877 u127 127),Z6916,(R Z2877 u127 127),(R Z2877 u127 127)⟩,(R (R (R Z4146 u38 38) u84 84) u102 102)⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),Z4596,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u71 Z1174 71),(R Z5425 u93 93),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨Z2297,Z5819,Z2297,Z2297⟩,⟨(R u126 Z3202 126),(R (R Z7750 u28 28) u99 99),(R u126 Z3202 126),(R u126 Z3202 126)⟩⟩,⟨⟨Z447,Z4983,Z447,Z447⟩,⟨(R u31 Z1458 31),(R Z5515 u93 93),(R u31 Z1458 31),(R u31 Z1458 31)⟩,⟨(R u57 Z2518 57),(R Z6208 u99 99),(R u57 Z2518 57),(R u57 Z2518 57)⟩,Z3528⟩,⟨⟨Z652,(R Z5093 u84 84),Z652,Z652⟩,⟨Z1818,(R (R Z5602 u38 38) u102 102),Z1818,Z1818⟩,⟨Z2738,Z6727,Z2738,Z2738⟩,Z3805⟩,⟨⟨Z926,(R Z5222 u93 93),Z926,Z926⟩,⟨(R u121 Z2119 121),(R (R Z5713 u38 38) u102 102),(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R Z2928 u104 104),(R Z7105 u52 52),(R Z2928 u104 104),(R Z2928 u104 104)⟩,(R (R Z4328 u38 38) u102 102)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z4350,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z943,(R Z5227 u93 93),Z943,Z943⟩,⟨(R u121 Z2128 121),(R (R Z5719 u38 38) u102 102),(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u57 Z2945 57),(R Z7154 u99 99),(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨Z247,Z4610,Z247,Z247⟩,⟨Z1193,(R (R Z5432 u38 38) u102 102),Z1193,Z1193⟩,⟨(R Z2316 u61 61),Z5832,(R Z2316 u61 61),(R Z2316 u61 61)⟩,⟨(R u63 (R u31 Z3231 31) 63),(R (R Z7757 u28 28) u52 52),(R u63 (R u31 Z3231 31) 63),(R u63 (R u31 Z3231 31) 63)⟩⟩,⟨⟨(R u90 (R u76 Z469 76) 90),Z4988,(R u90 (R u76 Z469 76) 90),(R u90 (R u76 Z469 76) 90)⟩,⟨(R u62 Z1509 62),(R (R (R Z5521 u38 38) u93 93) u102 102),(R u62 Z1509 62),(R u62 Z1509 62)⟩,⟨(R u121 Z2541 121),Z6244,(R u121 Z2541 121),(R u121 Z2541 121)⟩,Z3572⟩,⟨⟨(R Z678 u16 16),(R (R (R (R Z5104 u38 38) u84 84) u93 93) u102 102),(R Z678 u16 16),(R Z678 u16 16)⟩,⟨(R u40 Z1825 40),Z5608,(R u40 Z1825 40),(R u40 Z1825 40)⟩,⟨Z2746,(R Z6754 u28 28),Z2746,Z2746⟩,Z3824⟩⟩,⟨⟨⟨(R u65 Z27 65),(R Z4405 u93 93),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1046,Z5244,Z1046,Z1046⟩,⟨Z2194,(R (R Z5738 u38 38) u102 102),Z2194,Z2194⟩,⟨(R u62 (R u57 Z2971 57) 62),Z7271,(R u62 (R u57 Z2971 57) 62),(R u62 (R u57 Z2971 57) 62)⟩⟩,⟨⟨(R u71 Z320 71),(R Z4908 u84 84),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R Z1231 u84 84),Z5450,(R Z1231 u84 84),(R Z1231 u84 84)⟩,⟨(R u62 Z2351 62),Z5922,(R u62 Z2351 62),(R u62 Z2351 62)⟩,⟨Z3335,(R Z7849 u52 52),Z3335,Z3335⟩⟩,⟨⟨(R Z515 u12 12),(R (R Z5010 u38 38) u102 102),(R Z515 u12 12),(R Z515 u12 12)⟩,⟨(R u31 Z1608 31),(R (R (R Z5538 u38 38) u93 93) u102 102),(R u31 Z1608 31),(R u31 Z1608 31)⟩,⟨(R u82 Z2602 82),Z6428,(R u82 Z2602 82),(R u82 Z2602 82)⟩,Z3644⟩,⟨⟨(R u80 (R u71 Z740 71) 80),(R (R (R Z5127 u38 38) u84 84) u102 102),(R u80 (R u71 Z740 71) 80),(R u80 (R u71 Z740 71) 80)⟩,⟨Z1888,Z5641,Z1888,Z1888⟩,⟨(R u62 Z2790 62),(R Z6847 u28 28),(R u62 Z2790 62),(R u62 Z2790 62)⟩,Z3863⟩⟩,⟨⟨⟨(R u82 (R u65 Z64 65) 82),Z4502,(R u82 (R u65 Z64 65) 82),(R u82 (R u65 Z64 65) 82)⟩,⟨Z1092,(R (R Z5264 u38 38) u102 102),Z1092,Z1092⟩,⟨Z2245,Z5762,Z2245,Z2245⟩,⟨(R u121 Z3059 121),(R Z7589 u28 28),(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨(R u40 (R u7 Z338 7) 40),Z4934,(R u40 (R u7 Z338 7) 40),(R u40 (R u7 Z338 7) 40)⟩,⟨(R u31 Z1353 31),Z5473,(R u31 Z1353 31),(R u31 Z1353 31)⟩,⟨(R u63 Z2407 63),(R Z6024 u52 52),(R u63 Z2407 63),(R u63 Z2407 63)⟩,Z3386⟩,⟨⟨(R u76 Z581 76),Z5033,(R u76 Z581 76),(R u76 Z581 76)⟩,⟨(R u65 Z1703 65),(R Z5561 u93 93),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R Z2660 u99 99),Z6524,(R Z2660 u99 99),(R Z2660 u99 99)⟩,Z3710⟩,⟨⟨(R u80 (R u76 Z802 76) 80),(R Z5155 u84 84),(R u80 (R u76 Z802 76) 80),(R u80 (R u76 Z802 76) 80)⟩,⟨(R u40 (R u7 Z1984 7) 40),Z5672,(R u40 (R u7 Z1984 7) 40),(R u40 (R u7 Z1984 7) 40)⟩,⟨Z2852,Z6890,Z2852,Z2852⟩,(R Z3903 u84 84)⟩⟩,⟨⟨⟨Z141,Z4556,Z141,Z141⟩,⟨(R u7 Z1141 7),Z5296,(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z2279,Z5794,Z2279,Z2279⟩,⟨(R u126 (R u121 Z3155 121) 126),(R Z7693 u28 28),(R u126 (R u121 Z3155 121) 126),(R u126 (R u121 Z3155 121) 126)⟩⟩,⟨⟨(R u65 Z415 65),(R Z4970 u93 93),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u90 Z1424 90),Z5496,(R u90 Z1424 90),(R u90 Z1424 90)⟩,⟨(R u40 Z2456 40),Z6124,(R u40 Z2456 40),(R u40 Z2456 40)⟩,Z3498⟩,⟨⟨Z621,(R Z5063 u84 84),Z621,Z621⟩,⟨(R Z1760 u102 102),Z5590,(R Z1760 u102 102),(R Z1760 u102 102)⟩,⟨(R Z2714 u84 84),(R Z6644 u99 99),(R Z2714 u84 84),(R Z2714 u84 84)⟩,Z3775⟩,⟨⟨(R u65 Z856 65),Z5210,(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R u40 (R Z2052 u38 38) 40),Z5696,(R u40 (R Z2052 u38 38) 40),(R u40 (R Z2052 u38 38) 40)⟩,⟨(R (R Z2900 u52 52) u64 64),(R Z6982 u28 28),(R (R Z2900 u52 52) u64 64),(R (R Z2900 u52 52) u64 64)⟩,Z4193⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z4362,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R Z966 u84 84),(R Z5231 u93 93),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨Z2151,(R (R Z5723 u38 38) u102 102),Z2151,Z2151⟩,⟨(R u121 Z2955 121),(R Z7217 u28 28),(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R Z272 u38 38),Z4628,(R Z272 u38 38),(R Z272 u38 38)⟩,⟨Z1201,Z5436,Z1201,Z1201⟩,⟨Z2323,Z5843,Z2323,Z2323⟩,⟨(R u126 Z3303 126),(R (R Z7766 u28 28) u52 52),(R u126 Z3303 126),(R u126 Z3303 126)⟩⟩,⟨⟨(R u90 Z476 90),Z4995,(R u90 Z476 90),(R u90 Z476 90)⟩,⟨(R u62 Z1520 62),(R Z5525 u93 93),(R u62 Z1520 62),(R u62 Z1520 62)⟩,⟨(R u121 Z2548 121),Z6264,(R u121 Z2548 121),(R u121 Z2548 121)⟩,Z3610⟩,⟨⟨(R u80 Z689 80),(R (R Z5109 u84 84) u93 93),(R u80 Z689 80),(R u80 Z689 80)⟩,⟨Z1833,Z5615,Z1833,Z1833⟩,⟨Z2764,(R Z6772 u99 99),Z2764,Z2764⟩,Z3829⟩⟩,⟨⟨⟨(R u65 Z31 65),Z4424,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1056,Z5249,Z1056,Z1056⟩,⟨Z2210,(R (R Z5743 u38 38) u102 102),Z2210,Z2210⟩,⟨(R u57 Z3021 57),Z7289,(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨(R u71 Z325 71),(R Z4914 u84 84),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R u57 Z1248 57),(R (R Z5455 u38 38) u102 102),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R u62 Z2364 62),Z5960,(R u62 Z2364 62),(R u62 Z2364 62)⟩,Z3353⟩,⟨⟨(R u76 Z525 76),Z5015,(R u76 Z525 76),(R u76 Z525 76)⟩,⟨(R u80 Z1651 80),(R Z5543 u93 93),(R u80 Z1651 80),(R u80 Z1651 80)⟩,⟨Z2632,Z6452,Z2632,Z2632⟩,Z3651⟩,⟨⟨(R u80 (R u76 Z785 76) 80),(R Z5136 u84 84),(R u80 (R u76 Z785 76) 80),(R u80 (R u76 Z785 76) 80)⟩,⟨Z1897,(R (R Z5654 u38 38) u102 102),Z1897,Z1897⟩,⟨(R u126 Z2807 126),(R Z6863 u99 99),(R u126 Z2807 126),(R u126 Z2807 126)⟩,Z3873⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R Z4520 u38 38) u102 102),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u82 Z1103 82),Z5269,(R u82 Z1103 82),(R u82 Z1103 82)⟩,⟨Z2253,Z5770,Z2253,Z2253⟩,⟨(R (R Z3092 u52 52) u64 64),(R Z7594 u28 28),(R (R Z3092 u52 52) u64 64),(R (R Z3092 u52 52) u64 64)⟩⟩,⟨⟨(R u71 Z361 71),Z4954,(R u71 Z361 71),(R u71 Z361 71)⟩,⟨Z1369,Z5479,Z1369,Z1369⟩,⟨(R u63 Z2413 63),Z6052,(R u63 Z2413 63),(R u63 Z2413 63)⟩,Z3413⟩,⟨⟨(R u80 (R u76 Z585 76) 80),Z5038,(R u80 (R u76 Z585 76) 80),(R u80 (R u76 Z585 76) 80)⟩,⟨Z1720,(R Z5566 u93 93),Z1720,Z1720⟩,⟨(R Z2664 u99 99),(R Z6548 u28 28),(R Z2664 u99 99),(R Z2664 u99 99)⟩,Z3722⟩,⟨⟨(R u1 Z823 1),(R Z5163 u84 84),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R u7 Z1992 7),Z5676,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨Z2863,Z6895,Z2863,Z2863⟩,(R (R Z4078 u38 38) u102 102)⟩⟩,⟨⟨⟨(R Z166 u12 12),Z4568,(R Z166 u12 12),(R Z166 u12 12)⟩,⟨(R u7 Z1148 7),(R Z5418 u93 93),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u76 Z2284 76),Z5800,(R u76 Z2284 76),(R u76 Z2284 76)⟩,⟨(R u62 Z3192 62),(R Z7705 u99 99),(R u62 Z3192 62),(R u62 Z3192 62)⟩⟩,⟨⟨(R u65 Z424 65),(R Z4974 u93 93),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u90 (R u76 Z1432 76) 90),Z5504,(R u90 (R u76 Z1432 76) 90),(R u90 (R u76 Z1432 76) 90)⟩,⟨(R u80 Z2487 80),Z6160,(R u80 Z2487 80),(R u80 Z2487 80)⟩,Z3505⟩,⟨⟨Z632,(R Z5067 u84 84),Z632,Z632⟩,⟨(R Z1764 u102 102),Z5594,(R Z1764 u102 102),(R Z1764 u102 102)⟩,⟨(R Z2718 u84 84),(R Z6668 u52 52),(R Z2718 u84 84),(R Z2718 u84 84)⟩,Z3782⟩,⟨⟨(R u90 (R u82 Z907 82) 90),Z5214,(R u90 (R u82 Z907 82) 90),(R u90 (R u82 Z907 82) 90)⟩,⟨Z2083,Z5702,Z2083,Z2083⟩,⟨Z2911,(R Z7000 u28 28),Z2911,Z2911⟩,(R (R Z4212 u38 38) u102 102)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R (R (R Z4379 u38 38) u93 93) u102 102),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z976,(R (R Z5236 u38 38) u102 102),Z976,Z976⟩,⟨Z2173,(R (R Z5728 u38 38) u102 102),Z2173,Z2173⟩,⟨(R u121 Z2959 121),Z7247,(R u121 Z2959 121),(R u121 Z2959 121)⟩⟩,⟨⟨(R Z296 u102 102),Z4662,(R Z296 u102 102),(R Z296 u102 102)⟩,⟨Z1207,Z5440,Z1207,Z1207⟩,⟨Z2336,Z5850,Z2336,Z2336⟩,⟨(R Z3315 u127 127),(R (R Z7801 u52 52) u99 99),(R Z3315 u127 127),(R Z3315 u127 127)⟩⟩,⟨⟨(R u76 Z481 76),(R (R Z5002 u38 38) u102 102),(R u76 Z481 76),(R u76 Z481 76)⟩,⟨(R u63 (R u31 Z1562 31) 63),(R Z5529 u93 93),(R u63 (R u31 Z1562 31) 63),(R u63 (R u31 Z1562 31) 63)⟩,⟨(R Z2581 u52 52),Z6284,(R Z2581 u52 52),(R Z2581 u52 52)⟩,Z3616⟩,⟨⟨(R u7 Z716 7),(R (R (R Z5116 u38 38) u84 84) u102 102),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1860,Z5625,Z1860,Z1860⟩,⟨Z2770,(R Z6816 u52 52),Z2770,Z2770⟩,Z3839⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4442,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R Z1073 u93 93),Z5255,(R Z1073 u93 93),(R Z1073 u93 93)⟩,⟨(R Z2237 u99 99),(R (R Z5748 u38 38) u102 102),(R Z2237 u99 99),(R Z2237 u99 99)⟩,⟨(R u63 (R u57 Z3031 57) 63),(R Z7341 u52 52),(R u63 (R u57 Z3031 57) 63),(R u63 (R u57 Z3031 57) 63)⟩⟩,⟨⟨(R u71 Z329 71),(R (R Z4926 u38 38) u102 102),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R u121 Z1276 121),(R (R Z5459 u38 38) u102 102),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R u126 Z2384 126),Z5984,(R u126 Z2384 126),(R u126 Z2384 126)⟩,Z3372⟩,⟨⟨Z545,Z5021,Z545,Z545⟩,⟨(R u1 Z1663 1),(R Z5548 u93 93),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R Z2637 u52 52),Z6480,(R Z2637 u52 52),(R Z2637 u52 52)⟩,Z3668⟩,⟨⟨(R u80 (R u76 Z791 76) 80),(R (R (R Z5142 u38 38) u84 84) u102 102),(R u80 (R u76 Z791 76) 80),(R u80 (R u76 Z791 76) 80)⟩,⟨Z1914,(R (R Z5659 u38 38) u102 102),Z1914,Z1914⟩,⟨Z2825,Z6878,Z2825,Z2825⟩,Z3877⟩⟩,⟨⟨⟨Z88,(R (R Z4532 u38 38) u102 102),Z88,Z88⟩,⟨(R u82 Z1115 82),Z5273,(R u82 Z1115 82),(R u82 Z1115 82)⟩,⟨(R Z2267 u12 12),Z5776,(R Z2267 u12 12),(R Z2267 u12 12)⟩,⟨Z3105,Z7627,Z3105,Z3105⟩⟩,⟨⟨(R u71 Z366 71),Z4958,(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R Z1388 u95 95),Z5484,(R Z1388 u95 95),(R Z1388 u95 95)⟩,⟨Z2438,(R Z6076 u99 99),Z2438,Z2438⟩,Z3425⟩,⟨⟨(R u80 (R u76 Z590 76) 80),Z5044,(R u80 (R u76 Z590 76) 80),(R u80 (R u76 Z590 76) 80)⟩,⟨Z1740,(R Z5575 u93 93),Z1740,Z1740⟩,⟨Z2695,(R (R Z6564 u28 28) u52 52),Z2695,Z2695⟩,Z3737⟩,⟨⟨(R u82 (R u65 Z840 65) 82),(R Z5173 u84 84),(R u82 (R u65 Z840 65) 82),(R u82 (R u65 Z840 65) 82)⟩,⟨(R u7 Z1997 7),Z5683,(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨Z2874,Z6900,Z2874,Z2874⟩,(R (R Z4135 u84 84) u93 93)⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z4584,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u71 Z1165 71),(R Z5422 u93 93),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R u76 Z2288 76),Z5812,(R u76 Z2288 76),(R u76 Z2288 76)⟩,⟨(R u126 Z3197 126),(R Z7744 u28 28),(R u126 Z3197 126),(R u126 Z3197 126)⟩⟩,⟨⟨(R u65 Z431 65),(R (R Z4980 u38 38) u102 102),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u31 Z1448 31),(R Z5512 u93 93),(R u31 Z1448 31),(R u31 Z1448 31)⟩,⟨Z2507,Z6188,Z2507,Z2507⟩,Z3519⟩,⟨⟨(R Z649 u93 93),(R Z5089 u84 84),(R Z649 u93 93),(R Z649 u93 93)⟩,⟨Z1788,(R (R Z5599 u38 38) u102 102),Z1788,Z1788⟩,⟨Z2729,Z6708,Z2729,Z2729⟩,Z3789⟩,⟨⟨Z917,Z5218,Z917,Z917⟩,⟨(R u121 Z2112 121),(R (R Z5710 u38 38) u102 102),(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨(R Z2925 u104 104),Z7042,(R Z2925 u104 104),(R Z2925 u104 104)⟩,Z4319⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z4389 u93 93),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1023,Z5240,Z1023,Z1023⟩,⟨(R Z2186 u122 122),(R (R Z5733 u38 38) u102 102),(R Z2186 u122 122),(R Z2186 u122 122)⟩,⟨(R u121 Z2963 121),(R Z7254 u28 28),(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R u7 Z315 7),Z4688,(R u7 Z315 7),(R u7 Z315 7)⟩,⟨Z1223,Z5445,Z1223,Z1223⟩,⟨Z2345,Z5869,Z2345,Z2345⟩,⟨Z3322,(R (R Z7828 u52 52) u99 99),Z3322,Z3322⟩⟩,⟨⟨(R u90 Z485 90),(R (R Z5006 u38 38) u102 102),(R u90 Z485 90),(R u90 Z485 90)⟩,⟨(R u63 (R u31 Z1569 31) 63),(R (R (R Z5534 u38 38) u93 93) u102 102),(R u63 (R u31 Z1569 31) 63),(R u63 (R u31 Z1569 31) 63)⟩,⟨(R (R Z2586 u18 18) u52 52),Z6408,(R (R Z2586 u18 18) u52 52),(R (R Z2586 u18 18) u52 52)⟩,Z3633⟩,⟨⟨(R u7 Z723 7),(R Z5121 u84 84),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R (R Z1867 u99 99) u104 104),Z5630,(R (R Z1867 u99 99) u104 104),(R (R Z1867 u99 99) u104 104)⟩,⟨(R u62 Z2777 62),(R (R Z6841 u28 28) u99 99),(R u62 Z2777 62),(R u62 Z2777 62)⟩,Z3859⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4490,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1078,(R (R Z5260 u38 38) u102 102),Z1078,Z1078⟩,⟨(R Z2241 u99 99),Z5756,(R Z2241 u99 99),(R Z2241 u99 99)⟩,⟨(R u121 Z3046 121),(R Z7361 u28 28),(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨(R u71 Z333 71),Z4930,(R u71 Z333 71),(R u71 Z333 71)⟩,⟨(R u90 (R u82 Z1328 82) 90),Z5465,(R u90 (R u82 Z1328 82) 90),(R u90 (R u82 Z1328 82) 90)⟩,⟨(R Z2396 u102 102),(R Z6004 u99 99),(R Z2396 u102 102),(R Z2396 u102 102)⟩,Z3380⟩,⟨⟨(R u80 (R u76 Z577 76) 80),Z5026,(R u80 (R u76 Z577 76) 80),(R u80 (R u76 Z577 76) 80)⟩,⟨(R u1 Z1675 1),(R Z5553 u93 93),(R u1 Z1675 1),(R u1 Z1675 1)⟩,⟨Z2644,(R Z6493 u28 28),Z2644,Z2644⟩,Z3691⟩,⟨⟨(R u80 (R u76 Z797 76) 80),(R Z5148 u84 84),(R u80 (R u76 Z797 76) 80),(R u80 (R u76 Z797 76) 80)⟩,⟨(R Z1922 u102 102),Z5666,(R Z1922 u102 102),(R Z1922 u102 102)⟩,⟨(R u63 Z2833 63),Z6884,(R u63 Z2833 63),(R u63 Z2833 63)⟩,Z3881⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R (R Z4546 u38 38) u102 102),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R u7 Z1132 7),Z5279,(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u76 Z2275 76),Z5784,(R u76 Z2275 76),(R u76 Z2275 76)⟩,⟨(R Z3119 u122 122),(R Z7651 u28 28),(R Z3119 u122 122),(R Z3119 u122 122)⟩⟩,⟨⟨(R u1 Z392 1),(R Z4966 u93 93),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R Z1392 u95 95),Z5489,(R Z1392 u95 95),(R Z1392 u95 95)⟩,⟨(R Z2451 u127 127),Z6100,(R Z2451 u127 127),(R Z2451 u127 127)⟩,Z3441⟩,⟨⟨Z599,(R (R Z5059 u84 84) u93 93),Z599,Z599⟩,⟨Z1753,(R Z5582 u93 93),Z1753,Z1753⟩,⟨Z2703,Z6620,Z2703,Z2703⟩,Z3759⟩,⟨⟨(R u65 Z849 65),(R Z5181 u84 84),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R (R Z2024 u99 99) u104 104),Z5690,(R (R Z2024 u99 99) u104 104),(R (R Z2024 u99 99) u104 104)⟩,⟨Z2878,(R Z6961 u28 28),Z2878,Z2878⟩,(R Z4154 u84 84)⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),Z4599,(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R Z1177 u95 95),(R Z5426 u93 93),(R Z1177 u95 95),(R Z1177 u95 95)⟩,⟨Z2304,Z5820,Z2304,Z2304⟩,⟨(R u126 Z3207 126),(R (R Z7751 u28 28) u99 99),(R u126 Z3207 126),(R u126 Z3207 126)⟩⟩,⟨⟨Z458,Z4984,Z458,Z458⟩,⟨(R u31 Z1459 31),(R Z5516 u93 93),(R u31 Z1459 31),(R u31 Z1459 31)⟩,⟨(R u57 Z2521 57),Z6212,(R u57 Z2521 57),(R u57 Z2521 57)⟩,Z3531⟩,⟨⟨Z657,(R Z5094 u84 84),Z657,Z657⟩,⟨(R u40 Z1819 40),(R (R Z5603 u38 38) u102 102),(R u40 Z1819 40),(R u40 Z1819 40)⟩,⟨(R Z2740 u61 61),(R Z6738 u28 28),(R Z2740 u61 61),(R Z2740 u61 61)⟩,Z3817⟩,⟨⟨Z932,(R Z5223 u93 93),Z932,Z932⟩,⟨(R u121 Z2121 121),(R (R Z5714 u38 38) u102 102),(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨(R Z2929 u104 104),(R (R Z7130 u28 28) u99 99),(R Z2929 u104 104),(R Z2929 u104 104)⟩,Z4330⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p28094 ok28094)
