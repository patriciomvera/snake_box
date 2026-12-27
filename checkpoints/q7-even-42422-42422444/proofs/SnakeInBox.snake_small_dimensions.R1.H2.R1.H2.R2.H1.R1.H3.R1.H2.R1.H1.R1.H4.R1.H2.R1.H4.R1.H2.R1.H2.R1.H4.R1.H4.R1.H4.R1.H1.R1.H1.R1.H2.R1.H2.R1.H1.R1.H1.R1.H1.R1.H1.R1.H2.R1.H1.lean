import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1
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
private def s36023 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3424633) (lf 96766418878476) (lf 90117)) (node (lf 15235080355) (lf 1116976278525018136) (lf 15235080355) (lf 15235080355)) (node (lf 44535388921925) (lf 1117019159478976552) (lf 44535388921925) (lf 44535388921925)) (node (lf 136905372803273) (lf 9150539929242110165056) (lf 136905372803273) (lf 136905372803273))) (node (node (lf 1400971) (lf 123154362794024) (lf 8191246163922941165590) (lf 1400971)) (node (lf 26941055115281) (lf 8486484142194890063896) (lf 26941055115281) (lf 26941055115281)) (node (lf 132506252353743) (lf 1053958868151468076) (lf 132506252353743) (lf 132506252353743)) (node (lf 132507057856721) (lf 7896161338824648720460) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 46731190542357) (lf 1026922976333217799) (lf 107763951239216) (lf 46731190542357)) (node (lf 106115691405495) (lf 7527136358968959959068) (lf 106115691405495) (lf 106115691405495)) (node (lf 1558297154224209946) (lf 7896125297933001785398) (lf 1558297154224209946) (lf 1558297154224209946)) (node (lf 3178773) (lf 8855464093750886432854) (lf 3178773) (lf 3178773))) (node (node (lf 1946329101) (lf 1117010364392734806) (lf 1946329101) (lf 1946329101)) (node (lf 8412634141899923931268) (lf 1035927976698888232) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 1859683) (lf 8265060181606887161914) (lf 1859683) (lf 1859683)) (node (lf 3375445) (lf 7305631303900850290696) (lf 3375445) (lf 3375445)))) (node (node (node (lf 1335435) (lf 702645114081869848) (lf 765696601867108372) (lf 1335435)) (node (lf 1035923583015338118) (lf 7822257240352062128152) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 130305886871693) (lf 1116992771199516716) (lf 130305886871693) (lf 130305886871693)) (node (lf 131407411962027) (lf 8855446067257749012544) (lf 131407411962027) (lf 131407411962027))) (node (node (lf 81605370723245044590002182) (lf 109960491499564) (lf 1044923084815204378) (lf 81605370723245044590002182)) (node (lf 1499191) (lf 85764860084252) (lf 1499191) (lf 1499191)) (node (lf 8855446076609772716176) (lf 1026943867054456876) (lf 8855446076609772716176) (lf 8855446076609772716176)) (node (lf 1859795) (lf 8634058123372137234508) (lf 1859795) (lf 1859795))) (node (node (lf 118208171532435) (lf 954868679756480523) (lf 15570812990) (lf 118208171532435)) (node (lf 12953575585) (lf 9150485866255372320796) (lf 12953575585) (lf 12953575585)) (node (lf 15101305051) (lf 8043744286519220420662) (lf 15101305051) (lf 15101305051)) (node (lf 3211553) (lf 9150666044325327929434) (lf 3211553) (lf 3211553))) (node (node (lf 6375596059) (lf 1080989264223535204) (lf 6375596059) (lf 6375596059)) (node (lf 127007486189767) (lf 900825483422728232) (lf 127007486189767) (lf 127007486189767)) (node (lf 15504007331) (lf 9150548933142830039098) (lf 15504007331) (lf 15504007331)) (node (lf 3539291) (lf 1044931879700398088) (lf 3539291) (lf 3539291)))) (node (node (node (lf 1155205) (lf 1026904286984699928) (lf 11811553300) (lf 1155205)) (node (lf 837765199679471754) (lf 8633941001194523066392) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 6375989323) (lf 963875879145439276) (lf 6375989323) (lf 6375989323)) (node (lf 62129856929895) (lf 8412634141893413404744) (lf 62129856929895) (lf 62129856929895))) (node (node (lf 1187857) (lf 128649974349835) (lf 1044931881311010848) (lf 1187857)) (node (lf 16711688375) (lf 918820090991181852) (lf 16711688375) (lf 16711688375)) (node (lf 14698569875) (lf 7379535399074901999670) (lf 14698569875) (lf 14698569875)) (node (lf 16040845503) (lf 8486466160781729382484) (lf 16040845503) (lf 16040845503))) (node (node (lf 1261025489527685128) (lf 1008916276754251848) (lf 15570878534) (lf 1261025489527685128)) (node (lf 15235342531) (lf 8855419025868775440412) (lf 15235342531) (lf 15235342531)) (node (lf 53332690001951) (lf 8855464076158700388406) (lf 53332690001951) (lf 53332690001951)) (node (lf 3277107) (lf 630578715964833800) (lf 3277107) (lf 3277107))) (node (node (lf 53328528777241) (lf 7379400274593406222360) (lf 53328528777241) (lf 53328528777241)) (node (lf 114912455614661) (lf 954875276826345512) (lf 114912455614661) (lf 114912455614661)) (node (lf 1062977070778040516) (lf 8634112156672061128762) (lf 1062977070778040516) (lf 1062977070778040516)) (node (lf 3359079) (lf 130851011411976) (lf 3359079) (lf 3359079)))) (node (node (node (lf 79791760605864921497911300) (lf 1026906486007955484) (lf 1044923084546768918) (lf 79791760605864921497911300)) (node (lf 4228243495) (lf 8633995044390051610648) (lf 4228243495) (lf 4228243495)) (node (lf 1712209) (lf 1080973869248479276) (lf 1712209) (lf 1712209)) (node (lf 16040943791) (lf 8412697192288196706376) (lf 16040943791) (lf 16040943791))) (node (node (lf 11879456905) (lf 1035927976698888203) (lf 108862791794726) (lf 11879456905)) (node (lf 104466155389082) (lf 8412535038512355262492) (lf 104466155389082) (lf 104466155389082)) (node (lf 12618104422856248672278) (lf 8265006136212335362102) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 3547567) (lf 8634112170965712289876) (lf 3547567) (lf 3547567))) (node (node (lf 120409073885339) (lf 1053954472319729740) (lf 120409073885339) (lf 120409073885339)) (node (lf 125907571876035) (lf 109955994976296) (lf 125907571876035) (lf 125907571876035)) (node (lf 8265145767599913156766) (lf 8633941019886220738618) (lf 8265145767599913156766) (lf 8265145767599913156766)) (node (lf 3195205) (lf 1071931485487005704) (lf 3195205) (lf 3195205))) (node (node (lf 123708011454621) (lf 1008889885857480728) (lf 123708011454621) (lf 123708011454621)) (node (lf 58829979623499) (lf 981902372551442472) (lf 58829979623499) (lf 58829979623499)) (node (lf 131407143526599) (lf 7822338327135587500096) (lf 131407143526599) (lf 131407143526599)) (node (lf 3375473) (lf 7010456379322219577356) (lf 3375473) (lf 3375473))))) (node (node (node (node (lf 286739) (lf 3539321) (lf 1044942875085275148) (lf 286739)) (node (lf 15302148228) (lf 7527091320773662916632) (lf 15302148228) (lf 15302148228)) (node (lf 1495239061920104516) (lf 837769590141796396) (lf 1495239061920104516) (lf 1495239061920104516)) (node (lf 1117020816129425608) (lf 8634040102376557953088) (lf 1117020816129425608) (lf 1117020816129425608))) (node (node (lf 80999653353768227677749252) (lf 128651921014824) (lf 114359276273686) (lf 80999653353768227677749252)) (node (lf 62126769446953) (lf 8486511163792654336024) (lf 62126769446953) (lf 62126769446953)) (node (lf 132506252353741) (lf 1008923970718318636) (lf 132506252353741) (lf 132506252353741)) (node (lf 1085498367919587536) (lf 8634031101774372962380) (lf 1085498367919587536) (lf 1085498367919587536))) (node (node (lf 10182981044251920580612) (lf 1116994971229945914) (lf 111062486171696) (lf 10182981044251920580612)) (node (lf 12953575599) (lf 8265006121918684200988) (lf 12953575599) (lf 12953575599)) (node (lf 122610379350219) (lf 8486421108292781178934) (lf 122610379350219) (lf 122610379350219)) (node (lf 3211543) (lf 9150621006130030886998) (lf 3211543) (lf 3211543))) (node (node (lf 121506840682637) (lf 1117012563415990362) (lf 121506840682637) (lf 121506840682637)) (node (lf 1630279) (lf 864793387331960872) (lf 1630279) (lf 1630279)) (node (lf 6778806307) (lf 8855355991966666555450) (lf 6778806307) (lf 6778806307)) (node (lf 3490133) (lf 8781370829800298774536) (lf 3490133) (lf 3490133)))) (node (node (node (lf 1597603) (lf 819738704393715736) (lf 936833390257324052) (lf 1597603)) (node (lf 26940786663433) (lf 8486340027006813945880) (lf 26940786663433) (lf 26940786663433)) (node (lf 121510062301325) (lf 954865381221548076) (lf 121510062301325) (lf 121510062301325)) (node (lf 1071986469458690218) (lf 8855464081656258527296) (lf 1071986469458690218) (lf 1071986469458690218))) (node (node (lf 1433745) (lf 116557561364524) (lf 1044942876024799258) (lf 1433745)) (node (lf 11437512784544503578662) (lf 918820090991149084) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 5704933443) (lf 1117015860944044076) (lf 5704933443) (lf 5704933443)) (node (lf 8121147447) (lf 8486529206778466173004) (lf 8121147447) (lf 8121147447))) (node (node (lf 7895918115861830975622) (lf 1008911878707740736) (lf 1044946177378304068) (lf 7895918115861830975622)) (node (lf 1597507) (lf 8486421093999130017820) (lf 1597507) (lf 1597507)) (node (lf 15101305045) (lf 8634040096878999814198) (lf 15101305045) (lf 15101305045)) (node (lf 3211559) (lf 8855473106447699329120) (lf 3211559) (lf 3211559))) (node (node (lf 10805829783) (lf 1080990363466727526) (lf 10805829783) (lf 10805829783)) (node (lf 8486430125394151096454) (lf 981890277923356712) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 1876069) (lf 8634058113476532584506) (lf 1876069) (lf 1876069)) (node (lf 3408225) (lf 7674728314962298044424) (lf 3408225) (lf 3408225)))) (node (node (node (lf 73735) (lf 85770966990876) (lf 936856480001851412) (lf 73735)) (node (lf 8633913991695749628042) (lf 7896107267041817853976) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 7449862223) (lf 1035933474257109036) (lf 7449862223) (lf 7449862223)) (node (lf 110620845065368920025317422) (lf 9150503904843137646664) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 5435957261) (lf 136348770959404) (lf 107762877497376) (lf 5435957261)) (node (lf 2039961) (lf 1008892084880769052) (lf 2039961) (lf 2039961)) (node (lf 186922681647124) (lf 8043618185729653817398) (lf 186922681647124) (lf 186922681647124)) (node (lf 15973728446) (lf 8265123246295321624660) (lf 15973728446) (lf 15973728446))) (node (node (lf 10805780617) (lf 1035937872303685643) (lf 1071984268219891786) (lf 10805780617)) (node (lf 1613893) (lf 8855446047466539712540) (lf 1613893) (lf 1613893)) (node (lf 123710025195679) (lf 9150620988537844842550) (lf 123710025195679) (lf 123710025195679)) (node (lf 3522871) (lf 7231754255613330292744) (lf 3522871) (lf 3522871))) (node (node (lf 87045020344130017658339344) (lf 8043483061248158040088) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (node (lf 128107132035269) (lf 1026932871938015272) (lf 128107132035269) (lf 128107132035269)) (node (lf 65428391780423) (lf 9150639005135377612858) (lf 65428391780423) (lf 65428391780423)) (node (lf 3539303) (lf 882782497342128140) (lf 3539303) (lf 3539303)))) (node (node (node (lf 684626317392527492) (lf 1080949681804935196) (lf 91269531746326) (lf 684626317392527492)) (node (lf 12819243183) (lf 8412670144302153367576) (lf 12819243183) (lf 12819243183)) (node (lf 53331750395977) (lf 981896874993221676) (lf 53331750395977) (lf 53331750395977)) (node (lf 1974385) (lf 8486511190180933402696) (lf 1974385) (lf 1974385))) (node (node (lf 14027202705) (lf 1053942377691824182) (lf 114360350015526) (lf 14027202705)) (node (lf 483373) (lf 9150404801462079504412) (lf 483373) (lf 483373)) (node (lf 118211661586583) (lf 8855301946572114755638) (lf 118211661586583) (lf 118211661586583)) (node (lf 3293449) (lf 9150639019429028773972) (lf 3293449) (lf 3293449))) (node (node (lf 8043492070650799079562) (lf 1035944471588290644) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 117111747322053) (lf 119852807585832) (lf 117111747322053) (lf 117111747322053)) (node (lf 193520556818464) (lf 7822320309438543102010) (lf 193520556818464) (lf 193520556818464)) (node (lf 3293511) (lf 6272568599774962565128) (lf 3293511) (lf 3293511))) (node (node (lf 7084274890716363292816) (lf 819738698689380376) (lf 7084274890716363292816) (lf 7084274890716363292816)) (node (lf 129206509478091) (lf 1026940568519524392) (lf 129206509478091) (lf 129206509478091)) (node (lf 1044962122311188646) (lf 8412634137495366893632) (lf 1044962122311188646) (lf 1044962122311188646)) (node (lf 3482023) (lf 84671790792716) (lf 3482023) (lf 3482023))))) (node (node (node (node (lf 1138821) (lf 3383707) (lf 1044949472155140108) (lf 1138821)) (node (lf 30239724216359) (lf 8412535036313332006936) (lf 30239724216359) (lf 30239724216359)) (node (lf 114912724082885) (lf 954863182198259756) (lf 114912724082885) (lf 114912724082885)) (node (lf 61030076604459) (lf 8412697187890150195264) (lf 61030076604459) (lf 61030076604459))) (node (node (lf 112709673787525) (lf 100059182366727) (lf 6125039693076896153626) (lf 112709673787525)) (node (lf 132504104607889) (lf 8486529178191163850776) (lf 132504104607889) (lf 132504104607889)) (node (lf 123709085524113) (lf 1080981565829988396) (lf 123709085524113) (lf 123709085524113)) (node (lf 1085497268139327664) (lf 8412679180088710447180) (lf 1085497268139327664) (lf 1085497268139327664))) (node (node (lf 47832447000599) (lf 900825483422728203) (lf 15570698288) (lf 47832447000599)) (node (lf 12819325087) (lf 8855301932278463594524) (lf 12819325087) (lf 12819325087)) (node (lf 122610245066907) (lf 7896161326730020814902) (lf 122610245066907) (lf 122610245066907)) (node (lf 3326231) (lf 8412724223781565628506) (lf 3326231) (lf 3326231))) (node (node (lf 120956816408716) (lf 1053965467167572064) (lf 120956816408716) (lf 120956816408716)) (node (lf 56630687899719) (lf 963872580610506792) (lf 56630687899719) (lf 56630687899719)) (node (lf 7181459523) (lf 8265096210403906191418) (lf 7181459523) (lf 7181459523)) (node (lf 3473751) (lf 7453232278088559411208) (lf 3473751) (lf 3473751)))) (node (node (node (lf 1409359877) (lf 900803497418096664) (lf 882793492458504212) (lf 1409359877)) (node (lf 162730942472200) (lf 7379562404179991855128) (lf 162730942472200) (lf 162730942472200)) (node (lf 8117504253868195217548) (lf 1026922976333217836) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 16175177963) (lf 9150620994035402981440) (lf 16175177963) (lf 16175177963))) (node (node (lf 1695883) (lf 123154362794028) (lf 7305658338692754096160) (lf 1695883)) (node (lf 12819292327) (lf 1026906483658653724) (lf 12819292327) (lf 12819292327)) (node (lf 14430150867) (lf 1117018059967332396) (lf 14430150867) (lf 14430150867)) (node (lf 2039929) (lf 8634112166567665778764) (lf 2039929) (lf 2039929))) (node (node (lf 1253401) (lf 1053947874981527616) (lf 15570862148) (lf 1253401)) (node (lf 5033746499) (lf 7896161312436369653788) (lf 5033746499) (lf 5033746499)) (node (lf 14832803997) (lf 8634058111277509328950) (lf 14832803997) (lf 14832803997)) (node (lf 3408169) (lf 8855473108646722584676) (lf 3408169) (lf 3408169))) (node (node (lf 12819095707) (lf 1117021359509012586) (lf 12819095707) (lf 12819095707)) (node (lf 1646665) (lf 1053947873035026472) (lf 1646665) (lf 1646665)) (node (lf 23891583044) (lf 8486511182484352008250) (lf 23891583044) (lf 23891583044)) (node (lf 3514795) (lf 1044943974328483848) (lf 3514795) (lf 3514795)))) (node (node (node (lf 1122439) (lf 837755301926486044) (lf 13959299092) (lf 1122439)) (node (lf 3288702989) (lf 8486403077401597247512) (lf 3288702989) (lf 3288702989)) (node (lf 16040730831) (lf 918844280247222316) (lf 16040730831) (lf 16040730831)) (node (lf 16175194347) (lf 8412670170690432434248) (lf 16175194347) (lf 16175194347))) (node (node (lf 3288604689) (lf 900819990092513334) (lf 122056528871456) (lf 3288604689)) (node (lf 3959840795) (lf 1080949679992438812) (lf 3959840795) (lf 3959840795)) (node (lf 120960574963908) (lf 8633913996089433210934) (lf 120960574963908) (lf 120960574963908)) (node (lf 3195139) (lf 9150566961834990714964) (lf 3195139) (lf 3195139))) (node (node (lf 50031738740763) (lf 1117002667811340360) (lf 15571075166) (lf 50031738740763)) (node (lf 46734412161093) (lf 8855473069064303984668) (lf 46734412161093) (lf 46734412161093)) (node (lf 15101321423) (lf 7379562422871689527354) (lf 15101321423) (lf 15101321423)) (node (lf 3277119) (lf 693629111150739464) (lf 3277119) (lf 3277119))) (node (node (lf 106113677910173) (lf 8855139800492854706200) (lf 106113677910173) (lf 106113677910173)) (node (lf 1044949476249747652) (lf 1117004865827602472) (lf 1044949476249747652) (lf 1044949476249747652)) (node (lf 13208400242012121219110) (lf 7896107289032050409536) (lf 13208400242012121219110) (lf 13208400242012121219110)) (node (lf 3457387) (lf 9395404812) (lf 3457387) (lf 3457387)))) (node (node (node (lf 900803498022609030) (lf 105557411561479) (lf 96767089967126) (lf 900803498022609030)) (node (lf 16040452267) (lf 9150539907251877609496) (lf 16040452267) (lf 16040452267)) (node (lf 62128917192777) (lf 1053954470104891436) (lf 62128917192777) (lf 62128917192777)) (node (lf 1657386792661942320) (lf 8634103157169387765832) (lf 1657386792661942320) (lf 1657386792661942320))) (node (node (lf 1812111379) (lf 864793392365174842) (lf 96768432144426) (lf 1812111379)) (node (lf 368669) (lf 7822257242551085383708) (lf 368669) (lf 368669)) (node (lf 118211594469526) (lf 8043681236124437119030) (lf 118211594469526) (lf 118211594469526)) (node (lf 3260685) (lf 8855419057754612645974) (lf 3260685) (lf 3260685))) (node (node (lf 1286173) (lf 1117009264881107028) (lf 1286173) (lf 1286173)) (node (lf 117111478853765) (lf 128649974349864) (lf 117111478853765) (lf 117111478853765)) (node (lf 123710025212065) (lf 8412616119798322495546) (lf 123710025212065) (lf 123710025212065)) (node (lf 3457353) (lf 82472499068936) (lf 3457353) (lf 3457353))) (node (node (lf 8265006124671624741008) (lf 918817891967926296) (lf 8265006124671624741008) (lf 8265006124671624741008)) (node (lf 129206509461699) (lf 1026943867054456872) (lf 129206509461699) (lf 129206509461699)) (node (lf 136904835916005) (lf 9150503900445091135552) (lf 136904835916005) (lf 136904835916005)) (node (lf 3391859) (lf 7231844329804901122060) (lf 3391859) (lf 3391859))))) (node (node (node (node (lf 1204359) (lf 100064618266635) (lf 747680004065902612) (lf 1204359)) (node (lf 88858040197222780681601030) (lf 9150404799263056248856) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 121509793849541) (lf 1026920777309929516) (lf 121509793849541) (lf 121509793849541)) (node (lf 1630361895557480490) (lf 9150566950839874437184) (lf 1630361895557480490) (lf 1630361895557480490))) (node (node (lf 7526974222789667537028) (lf 105557411594247) (lf 7305631313796454940698) (lf 7526974222789667537028)) (node (lf 1080969475564880016) (lf 8855473066865280729112) (lf 1080969475564880016) (lf 1080969475564880016)) (node (lf 8265082710607389065360) (lf 1035947767908483116) (lf 8265082710607389065360) (lf 8265082710607389065360)) (node (lf 811091) (lf 9150548943038434689100) (lf 811091) (lf 811091))) (node (node (lf 84023517438318590189256710) (lf 918839882200645643) (lf 1044942878440718398) (lf 84023517438318590189256710)) (node (lf 1581121) (lf 7896107269240841109532) (lf 1581121) (lf 1581121)) (node (lf 999920078253867162) (lf 8486457137089800208438) (lf 999920078253867162) (lf 999920078253867162)) (node (lf 3244315) (lf 9150612001129799385178) (lf 3244315) (lf 3244315))) (node (node (lf 4228128799) (lf 1035953265466703883) (lf 4228128799) (lf 4228128799)) (node (lf 98531217785703672605851654) (lf 1035930175722176552) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 15369789635) (lf 8855392020763685584954) (lf 15369789635) (lf 15369789635)) (node (lf 3391835) (lf 93467615510536) (lf 3391835) (lf 3391835)))) (node (node (node (lf 4630683653) (lf 963853892201398296) (lf 127554086502420) (lf 4630683653)) (node (lf 90068884478223274941366282) (lf 8043645190834743672856) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 5436465227) (lf 1116994970222805036) (lf 5436465227) (lf 5436465227)) (node (lf 16175177933) (lf 7822338331533634011208) (lf 16175177933) (lf 16175177933))) (node (node (lf 1433759) (lf 126450682658823) (lf 93469226123296) (lf 1433759)) (node (lf 1581239) (lf 819740897712635932) (lf 1581239) (lf 1581239)) (node (lf 14698602707) (lf 1080992560946429996) (lf 14698602707) (lf 14698602707)) (node (lf 3080313) (lf 9150639015030982262860) (lf 3080313) (lf 3080313))) (node (node (lf 18143619751945) (lf 1116998269764829248) (lf 1044946177512521798) (lf 18143619751945)) (node (lf 14161584323) (lf 9150539909450900865052) (lf 14161584323) (lf 14161584323)) (node (lf 53332690034775) (lf 8855446061760190873654) (lf 53332690034775) (lf 53332690034775)) (node (lf 3195179) (lf 9150666049822886068324) (lf 3195179) (lf 3195179))) (node (node (lf 14966841503) (lf 702645107706527768) (lf 14966841503) (lf 14966841503)) (node (lf 44535120437257) (lf 954873077803057192) (lf 44535120437257) (lf 44535120437257)) (node (lf 130307766132933) (lf 8486529196882861523002) (lf 130307766132933) (lf 130307766132933)) (node (lf 3424613) (lf 8191291192222633558024) (lf 3424613) (lf 3424613)))) (node (node (node (lf 1122313) (lf 954848891969896476) (lf 7305604289999667413014) (lf 1122313)) (node (lf 7449485359) (lf 7822338305145354944536) (lf 7449485359) (lf 7449485359)) (node (lf 14966972615) (lf 1008916274136809516) (lf 14966972615) (lf 14966972615)) (node (lf 16175194319) (lf 9150539933640156676168) (lf 16175194319) (lf 16175194319))) (node (node (lf 10805715085) (lf 981884783385329718) (lf 96768163708966) (lf 10805715085)) (node (lf 11584834533905444192282) (lf 7379517370382741323804) (lf 11584834533905444192282) (lf 11584834533905444192282)) (node (lf 14765695172) (lf 7527136373262611120182) (lf 14765695172) (lf 14765695172)) (node (lf 3326211) (lf 9150593983432754987092) (lf 3326211) (lf 3326211))) (node (node (lf 102815008792731) (lf 1026932871938015243) (lf 102815008792731) (lf 102815008792731)) (node (lf 46734412128261) (lf 9150666010240467468316) (lf 46734412128261) (lf 46734412128261)) (node (lf 14967070927) (lf 8043645209526441345082) (lf 14967070927) (lf 14967070927)) (node (lf 3506497) (lf 882780298318872584) (lf 3506497) (lf 3506497))) (node (node (lf 88521223381137) (lf 864774695634141208) (lf 88521223381137) (lf 88521223381137)) (node (lf 1044949476249747592) (lf 1026937269984591912) (lf 1044949476249747592) (lf 1044949476249747592)) (node (lf 128108608643239) (lf 8486403099391829803072) (lf 128108608643239) (lf 128108608643239)) (node (lf 3244399) (lf 7674521151578461880332) (lf 3244399) (lf 3244399)))) (node (node (node (lf 352267) (lf 112159246352424) (lf 7453367393773962166294) (lf 352267)) (node (lf 8781505959783715651750) (lf 8855401009271242670104) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 123709085573325) (lf 981901273039798316) (lf 123709085573325) (lf 123709085573325)) (node (lf 132507192107185) (lf 8855473093253559795784) (lf 132507192107185) (lf 132507192107185))) (node (node (lf 14161207443) (lf 963872583899070522) (lf 1044946175633473578) (lf 14161207443)) (node (lf 35738356244527) (lf 8633913981795782049820) (lf 35738356244527) (lf 35738356244527)) (node (lf 52232909840411) (lf 8633977046484216512566) (lf 52232909840411) (lf 52232909840411)) (node (lf 3244303) (lf 8855446079352376918102) (lf 3244303) (lf 3244303))) (node (node (lf 15944730714125) (lf 1035945568885194763) (lf 15944730714125) (lf 15944730714125)) (node (lf 125907840311429) (lf 918834384642424872) (lf 125907840311429) (lf 125907840311429)) (node (lf 123709958095008) (lf 9150485882748046737466) (lf 123709958095008) (lf 123709958095008)) (node (lf 3342667) (lf 5903651732698609958920) (lf 3342667) (lf 3342667))) (node (node (lf 1368227) (lf 1026904284635430936) (lf 1368227) (lf 1368227)) (node (lf 8634058124478226456714) (lf 1053967664244621352) (lf 8634058124478226456714) (lf 8634058124478226456714)) (node (lf 136904835915977) (lf 8412670166292385923136) (lf 136904835915977) (lf 136904835915977)) (node (lf 3539315) (lf 7453232280287582666764) (lf 3539315) (lf 3539315)))))) (node (node (node (node (node (lf 155653) (lf 3449251) (lf 7453340366678639755276) (lf 155653)) (node (lf 15235113123) (lf 6863008534118911098904) (lf 15235113123) (lf 15235113123)) (node (lf 44535388921869) (lf 1080992560946429992) (lf 44535388921869) (lf 44535388921869)) (node (lf 9150666052579048063176) (lf 8043744292016778559552) (lf 9150666052579048063176) (lf 9150666052579048063176))) (node (node (lf 1663115) (lf 125353386082344) (lf 1044943975268007958) (lf 1663115)) (node (lf 62125695672361) (lf 8855419023669752184856) (lf 62125695672361) (lf 62125695672361)) (node (lf 123709085556937) (lf 1080980466318344236) (lf 123709085556937) (lf 123709085556937)) (node (lf 132507057856689) (lf 8043735291414593568844) (lf 132507057856689) (lf 132507057856689))) (node (node (lf 46730922074117) (lf 1026922976333217803) (lf 108863462883376) (lf 46730922074117)) (node (lf 106115691405471) (lf 7822284264148849655836) (lf 106115691405471) (lf 106115691405471)) (node (lf 1558295504352788506) (lf 8043699250522946633782) (lf 1558295504352788506) (lf 1558295504352788506)) (node (lf 3195157) (lf 9150611998930776129622) (lf 3195157) (lf 3195157))) (node (node (lf 88521223397517) (lf 1008926172358901850) (lf 88521223397517) (lf 88521223397517)) (node (lf 8412670170696942895236) (lf 1053942375476805672) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 6913040483) (lf 8412634134196832010298) (lf 6913040483) (lf 6913040483)) (node (lf 3391829) (lf 7453205256490795139080) (lf 3391829) (lf 3391829)))) (node (node (node (lf 1597579) (lf 83571943735320) (lf 855768595756695572) (lf 1597579)) (node (lf 1035927981061849222) (lf 8043618169236979400728) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 121510062301381) (lf 864793387331960876) (lf 121510062301381) (lf 121510062301381)) (node (lf 131407411765419) (lf 9150593972437638709312) (lf 131407411765419) (lf 131407411765419))) (node (node (lf 1187979) (lf 112159246352428) (lf 1044926383350136858) (lf 1187979)) (node (lf 30239992635415) (lf 837755296490520604) (lf 30239992635415) (lf 30239992635415)) (node (lf 1728595) (lf 1035951066443415596) (lf 1728595) (lf 1728595)) (node (lf 1851602) (lf 8486511192379956658252) (lf 1851602) (lf 1851602))) (node (node (lf 118209782145171) (lf 963875882433953856) (lf 108864805060676) (lf 118209782145171)) (node (lf 106115691323553) (lf 7822338307344378200092) (lf 106115691323553) (lf 106115691323553)) (node (lf 14832853205) (lf 8265105215404137693238) (lf 14832853205) (lf 14832853205)) (node (lf 3244321) (lf 8486529217773582450784) (lf 3244321) (lf 3244321))) (node (node (lf 4228112407) (lf 1117018060974129252) (lf 4228112407) (lf 4228112407)) (node (lf 127008023060679) (lf 918839882200645672) (lf 127008023060679) (lf 127008023060679)) (node (lf 15772442819) (lf 8265123232001670463546) (lf 15772442819) (lf 15772442819)) (node (lf 3318163) (lf 104462731952136) (lf 3318163) (lf 3318163)))) (node (node (node (lf 13221601413) (lf 1035911486239457304) (lf 127555160375316) (lf 13221601413)) (node (lf 1053937981793255562) (lf 8855301930079440338968) (lf 1053937981793255562) (lf 1053937981793255562)) (node (lf 7449731147) (lf 981890277923356716) (lf 7449731147) (lf 7449731147)) (node (lf 62129856929871) (lf 8486421118188385828936) (lf 62129856929871) (lf 62129856929871))) (node (node (lf 1140957193) (lf 128652189450284) (lf 7305766425083811184672) (lf 1140957193)) (node (lf 16711606425) (lf 954848888547016732) (lf 16711606425) (lf 16711606425)) (node (lf 8043744303020015894674) (lf 7527109351664846848054) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 1949918) (lf 8634040113371674230868) (lf 1949918) (lf 1949918))) (node (node (lf 1261025489527668744) (lf 1026930675263766600) (lf 130855172161606) (lf 1261025489527668744)) (node (lf 14161633475) (lf 9150566931048665137180) (lf 14161633475) (lf 14161633475)) (node (lf 105784551419033653416149022) (lf 9150611981338590085174) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (node (lf 3359031) (lf 5682227753418909384712) (lf 3359031) (lf 3359031))) (node (node (lf 53330676293661) (lf 7526974227183351070744) (lf 53330676293661) (lf 53330676293661)) (node (lf 128106595147973) (lf 963882476215304232) (lf 128106595147973) (lf 128106595147973)) (node (lf 1892455) (lf 8855473085556978401338) (lf 1892455) (lf 1892455)) (node (lf 3408231) (lf 1071984263790706696) (lf 3408231) (lf 3408231)))) (node (node (node (lf 84122371432581) (lf 1035913685262712860) (lf 6494001593950499291158) (lf 84122371432581)) (node (lf 7449468967) (lf 8855355973274968883224) (lf 7449468967) (lf 7449468967)) (node (lf 53331750412361) (lf 1117002666804314156) (lf 53331750412361) (lf 53331750412361)) (node (lf 16040911055) (lf 8486484168583169130568) (lf 16040911055) (lf 16040911055))) (node (node (lf 14026940553) (lf 1053942375476805639) (lf 1044943976341749798) (lf 14026940553)) (node (lf 12550750362) (lf 8486322014807327686684) (lf 12550750362) (lf 12550750362)) (node (lf 12618104419007622332438) (lf 8412580088802280210486) (lf 12618104419007622332438) (lf 12618104419007622332438)) (node (lf 3178761) (lf 8855473099850629562452) (lf 3178761) (lf 3178761))) (node (node (lf 102815008776339) (lf 1080976069815566412) (lf 102815008776339) (lf 102815008776339)) (node (lf 117111747289283) (lf 112155286667304) (lf 117111747289283) (lf 117111747289283)) (node (lf 1843297) (lf 8855301948771138011194) (lf 1843297) (lf 1843297)) (node (lf 3162439) (lf 5682272789415183171592) (lf 3162439) (lf 3162439))) (node (node (lf 123705863905425) (lf 1026904284635398168) (lf 123705863905425) (lf 123705863905425)) (node (lf 58829979607107) (lf 1026938369496236072) (lf 58829979607107) (lf 58829979607107)) (node (lf 131407143297191) (lf 7896125303430559924288) (lf 131407143297191) (lf 131407143297191)) (node (lf 3408241) (lf 7231817308207136849932) (lf 3408241) (lf 3408241))))) (node (node (node (node (lf 548899) (lf 3187075) (lf 108861046964236) (lf 548899)) (node (lf 1368103) (lf 7822239225953552613400) (lf 1368103) (lf 1368103)) (node (lf 1495239061920104460) (lf 864791188308672556) (lf 1495239061920104460) (lf 1495239061920104460)) (node (lf 1117024664621465800) (lf 8855401031261475225664) (lf 1117024664621465800) (lf 1117024664621465800))) (node (node (lf 81000833945388945089052676) (lf 131950455947304) (lf 122055857782806) (lf 81000833945388945089052676)) (node (lf 62125695639569) (lf 8634085116382599184408) (lf 62125695639569) (lf 62125695639569)) (node (lf 123709085556881) (lf 1026938369496236076) (lf 123709085556881) (lf 123709085556881)) (node (lf 1085498367919587504) (lf 8855392030659290234956) (lf 1085498367919587504) (lf 1085498367919587504))) (node (node (lf 10182981046451145187332) (lf 1116994971498381370) (lf 114361021104176) (lf 10182981046451145187332)) (node (lf 12953575583) (lf 8412580074508629049372) (lf 12953575583) (lf 12953575583)) (node (lf 122610379350171) (lf 8633995060882726027318) (lf 122610379350171) (lf 122610379350171)) (node (lf 3227927) (lf 8855491115348650704982) (lf 3227927) (lf 3227927))) (node (node (lf 87971467575436) (lf 1026943869403299936) (lf 87971467575436) (lf 87971467575436)) (node (lf 47833655337027) (lf 900822184887795752) (lf 47833655337027) (lf 47833655337027)) (node (lf 7181492323) (lf 9150503897146556252218) (lf 7181492323) (lf 7181492323)) (node (lf 3539285) (lf 6272640657369000624136) (lf 3539285) (lf 3539285)))) (node (node (node (lf 7158066364012550996100) (lf 837753102634795032) (lf 10334978068) (lf 7158066364012550996100)) (node (lf 162730942472230) (lf 8633913979596758794264) (lf 162730942472230) (lf 162730942472230)) (node (lf 130306155323533) (lf 963872580610506796) (lf 130306155323533) (lf 130306155323533)) (node (lf 1071986469458493610) (lf 9150611986836148224064) (lf 1071986469458493610) (lf 1071986469458493610))) (node (node (lf 1695889) (lf 117656804573228) (lf 108861986488346) (lf 1695889)) (node (lf 11437512784544503578646) (lf 954848888546983964) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 5704933395) (lf 1035953265466703916) (lf 5704933395) (lf 5704933395)) (node (lf 7986798679) (lf 8634103159368411021388) (lf 7986798679) (lf 7986798679))) (node (node (lf 7896026202252887867526) (lf 1026926277217255488) (lf 114362363281476) (lf 7896026202252887867526)) (node (lf 4765294659) (lf 8633995046589074866204) (lf 4765294659) (lf 4765294659)) (node (lf 15101305037) (lf 8855401025763917086774) (lf 15101305037) (lf 15101305037)) (node (lf 3260711) (lf 9150639026026098540640) (lf 3260711) (lf 3260711))) (node (node (lf 12819112095) (lf 1080990361923141643) (lf 12819112095) (lf 12819112095)) (node (lf 8486466154191170060422) (lf 1008911876090232872) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 195719848542276) (lf 8855419042361449857082) (lf 195719848542276) (lf 195719848542276)) (node (lf 3440993) (lf 107761266884616) (lf 3440993) (lf 3440993)))) (node (node (node (lf 188423) (lf 85771235459100) (lf 13153894420) (lf 188423)) (node (lf 3288703019) (lf 8043681219631762702360) (lf 3288703019) (lf 3288703019)) (node (lf 14027448523) (lf 1053947873035026476) (lf 14027448523) (lf 14027448523)) (node (lf 13503521126143398363182) (lf 7896161336625625464904) (lf 13503521126143398363182) (lf 13503521126143398363182))) (node (node (lf 2214731785) (lf 837769595309211702) (lf 108862389141536) (lf 2214731785)) (node (lf 136352328237208) (lf 1026906483658686492) (lf 136352328237208) (lf 136352328237208)) (node (lf 1531270608053633044) (lf 8264979114614571089974) (lf 1531270608053633044) (lf 1531270608053633044)) (node (lf 15973728446) (lf 8412697198885266473044) (lf 15973728446) (lf 15973728446))) (node (node (lf 87971199107208) (lf 1053952273028038728) (lf 122059750096976) (lf 87971199107208)) (node (lf 46734143692867) (lf 9150593952646429409308) (lf 46734143692867) (lf 46734143692867)) (node (lf 123710025162959) (lf 8855491097756464660534) (lf 123710025162959) (lf 123710025162959)) (node (lf 3506491) (lf 7453115184498247565320) (lf 3506491) (lf 3506491))) (node (node (lf 87046200935750735069642768) (lf 8264843990133075312664) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (node (lf 114912455598217) (lf 1035940071326973992) (lf 114912455598217) (lf 114912455598217)) (node (lf 61029808136231) (lf 9150666026733141884986) (lf 61029808136231) (lf 61029808136231)) (node (lf 3359083) (lf 891789696731086860) (lf 3359083) (lf 3359083)))) (node (node (node (lf 7379382255801213173892) (lf 1116978478555529244) (lf 1044926383081701398) (lf 7379382255801213173892)) (node (lf 16040468655) (lf 8486457120597125791768) (lf 16040468655) (lf 16040468655)) (node (lf 62127843418185) (lf 1008918473160097836) (lf 62127843418185) (lf 62127843418185)) (node (lf 62129856716849) (lf 8855446071655795523656) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 7674638256168252833928) (lf 1080963975187660854) (lf 1044949473899970598) (lf 7674638256168252833928)) (node (lf 483357) (lf 7084387479601361141788) (lf 483357) (lf 483357)) (node (lf 122609976533143) (lf 7527172402059630149686) (lf 122609976533143) (lf 122609976533143)) (node (lf 3178765) (lf 9150666041026793046100) (lf 3178765) (lf 3178765))) (node (node (lf 8043618172539944263818) (lf 1035944469373550603) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 125907840344261) (lf 123151745122344) (lf 125907840344261) (lf 125907840344261)) (node (lf 1585320401457250336) (lf 7896107285733515526202) (lf 1585320401457250336) (lf 1585320401457250336)) (node (lf 3342663) (lf 6493929528659879837704) (lf 3342663) (lf 3342663))) (node (node (lf 8264866511433774596240) (lf 837753097467297816) (lf 8264866511433774596240) (lf 8264866511433774596240)) (node (lf 120410282221763) (lf 1053962166686400552) (lf 120410282221763) (lf 120410282221763)) (node (lf 1071984270166769830) (lf 8486421113790339317824) (lf 1071984270166769830) (lf 1071984270166769830)) (node (lf 3506545) (lf 8191048000041778364428) (lf 3506545) (lf 3506545))))) (node (node (node (node (lf 1204357) (lf 83571943604235) (lf 122055186694156) (lf 1204357)) (node (lf 56628540153895) (lf 8486322012608304431128) (lf 56628540153895) (lf 56628540153895)) (node (lf 121510062301387) (lf 963870381587218476) (lf 121510062301387) (lf 121510062301387)) (node (lf 1630363545429098570) (lf 8486484164185122619456) (lf 1630363545429098570) (lf 1630363545429098570))) (node (node (lf 112710479126669) (lf 100064618266668) (lf 6272613645666841002010) (lf 112710479126669)) (node (lf 105564995960976) (lf 8634103130781108699160) (lf 105564995960976) (lf 105564995960976)) (node (lf 132505178546321) (lf 1117010363385823276) (lf 132505178546321) (lf 132505178546321)) (node (lf 974947) (lf 8486466156383682871372) (lf 974947) (lf 974947))) (node (node (lf 47832446984211) (lf 900825487919087680) (lf 130853695766576) (lf 47832446984211)) (node (lf 12819292335) (lf 9150449837458353291292) (lf 12819292335) (lf 12819292335)) (node (lf 122610245001371) (lf 8043735279319965663286) (lf 122610245001371) (lf 122610245001371)) (node (lf 3424537) (lf 9150593986731289870426) (lf 3424537) (lf 3424537))) (node (node (lf 120957017759884) (lf 1080987064931844192) (lf 120957017759884) (lf 120957017759884)) (node (lf 56630687883331) (lf 981886979388424232) (lf 56630687883331) (lf 56630687883331)) (node (lf 7181459491) (lf 8412670162993851039802) (lf 7181459491) (lf 7181459491)) (node (lf 3490135) (lf 7674593206973476683784) (lf 3490135) (lf 3490135)))) (node (node (node (lf 4630585349) (lf 918817895927611416) (lf 891800691847462932) (lf 4630585349)) (node (lf 1400875) (lf 7527136356769936703512) (lf 1400875) (lf 1400875)) (node (lf 8707800064226900869260) (lf 1035930175722176556) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 15906726117) (lf 8855491103254022799424) (lf 15906726117) (lf 15906726117))) (node (node (lf 1302663) (lf 123154631229484) (lf 7453232291282698944544) (lf 1302663)) (node (lf 12819292311) (lf 1035913683047612444) (lf 12819292311) (lf 12819292311)) (node (lf 14698586323) (lf 1053968763756265516) (lf 14698586323) (lf 14698586323)) (node (lf 25233924214) (lf 8855473095452583051340) (lf 25233924214) (lf 25233924214))) (node (node (lf 18143619768341) (lf 1053947875249963072) (lf 130855037943876) (lf 18143619768341)) (node (lf 6644359235) (lf 8265096193911231774748) (lf 6644359235) (lf 6644359235)) (node (lf 14832738461) (lf 8855419040162426601526) (lf 14832738461) (lf 14832738461)) (node (lf 3424553) (lf 9150621013826612281444) (lf 3424553) (lf 3424553))) (node (node (lf 14966579355) (lf 1117021359777448042) (lf 14966579355) (lf 14966579355)) (node (lf 44535120453701) (lf 1080969471201902632) (lf 44535120453701) (lf 44535120453701)) (node (lf 15638241507) (lf 8634085135074296856634) (lf 15638241507) (lf 15638241507)) (node (lf 3539297) (lf 7674755336560062316552) (lf 3539297) (lf 3539297)))) (node (node (node (lf 1237127) (lf 864776899690758172) (lf 14898937876) (lf 1237127)) (node (lf 3288719403) (lf 8633977029991542095896) (lf 3288719403) (lf 3288719403)) (node (lf 13893198023) (lf 954873077803057196) (lf 13893198023) (lf 13893198023)) (node (lf 132507192090831) (lf 8486457146985404858440) (lf 132507192090831) (lf 132507192090831))) (node (node (lf 5436088337) (lf 918834388602028086) (lf 15570567200) (lf 5436088337)) (node (lf 3959775259) (lf 1116978477548273692) (lf 3959775259) (lf 3959775259)) (node (lf 14765695186) (lf 8855274924974350483510) (lf 14765695186) (lf 14765695186)) (node (lf 3227907) (lf 8412724220483030745172) (lf 3227907) (lf 3227907))) (node (node (lf 50031738707987) (lf 963882479503720524) (lf 15973810286) (lf 50031738707987)) (node (lf 55530505183301) (lf 9150620974244193681436) (lf 55530505183301) (lf 55530505183301)) (node (lf 15101321375) (lf 7527136375461634375738) (lf 15101321375) (lf 15101321375)) (node (lf 3309887) (lf 720650709317615624) (lf 3309887) (lf 3309887))) (node (node (lf 123705863954589) (lf 9150287705672744402968) (lf 123705863954589) (lf 123705863954589)) (node (lf 936859236700815496) (lf 963886874261880872) (lf 936859236700815496) (lf 936859236700815496)) (node (lf 13208400238163494748198) (lf 8043681241621995257920) (lf 13208400238163494748198) (lf 13208400238163494748198)) (node (lf 3506539) (lf 5682272791614206427148) (lf 3506539) (lf 3506539)))) (node (node (node (lf 1138699) (lf 105562176487464) (lf 1044931880639922198) (lf 1138699)) (node (lf 12819226791) (lf 8265105198911463276568) (lf 12819226791) (lf 12819226791)) (node (lf 53331750363153) (lf 1080976068271767596) (lf 53331750363153) (lf 53331750363153)) (node (lf 202317723467824) (lf 8855464086054305038408) (lf 202317723467824) (lf 202317723467824))) (node (node (lf 1812127763) (lf 918836587893719098) (lf 1044942877098541098) (lf 1812127763)) (node (lf 1423172670513840156) (lf 8043618171436002656284) (lf 1423172670513840156) (lf 1423172670513840156)) (node (lf 122060220711062) (lf 8265042165009354391606) (lf 122060220711062) (lf 122060220711062)) (node (lf 3293453) (lf 9150566962934502342742) (lf 3293453) (lf 3293453))) (node (node (lf 18143888236565) (lf 1008923973335646294) (lf 18143888236565) (lf 18143888236565)) (node (lf 125907571875973) (lf 131948911886376) (lf 125907571875973) (lf 125907571875973)) (node (lf 123710025113761) (lf 8486403096093294919738) (lf 123710025113761) (lf 123710025113761)) (node (lf 3490121) (lf 8191029983444245594120) (lf 3490121) (lf 3490121))) (node (node (lf 8265006124671490523280) (lf 954846689523761176) (lf 8265006124671490523280) (lf 8265006124671490523280)) (node (lf 129207314768067) (lf 1080987063388209192) (lf 129207314768067) (lf 129207314768067)) (node (lf 128108608659657) (lf 7896161332227578953792) (lf 128108608659657) (lf 128108608659657)) (node (lf 3424627) (lf 7305631306099873546252) (lf 3424627) (lf 3424627))))) (node (node (node (node (lf 1335431) (lf 117656804573195) (lf 10066509844) (lf 1335431)) (node (lf 88859811084653856798556166) (lf 7084387477402337886232) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 130305886871749) (lf 1035927976698888236) (lf 130305886871749) (lf 130305886871749)) (node (lf 131407546245323) (lf 8412724209487914467392) (lf 131407546245323) (lf 131407546245323))) (node (node (lf 918813498284261508) (lf 105557411594251) (lf 7674566195271317061658) (lf 918813498284261508)) (node (lf 131954281685136) (lf 9150620972045170425880) (lf 131954281685136) (lf 131954281685136)) (node (lf 8855378520966094717072) (lf 1053962166686400556) (lf 8855378520966094717072) (lf 8855378520966094717072)) (node (lf 811059) (lf 8265123241897275113548) (lf 811059) (lf 811059))) (node (node (lf 84023517546408279781031942) (lf 918839886428602432) (lf 108864402407486) (lf 84023517546408279781031942)) (node (lf 4362477601) (lf 8412616103305648078876) (lf 4362477601) (lf 4362477601)) (node (lf 999920078253801626) (lf 8634031089679745056822) (lf 999920078253801626) (lf 999920078253801626)) (node (lf 3277083) (lf 8855473103149164445786) (lf 3277083) (lf 3277083))) (node (node (lf 6375612447) (lf 1080989262411497479) (lf 6375612447) (lf 6375612447)) (node (lf 98531217821735768159698950) (lf 1053944574500093992) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 15369789603) (lf 9150539925943575281722) (lf 15369789603) (lf 15369789603)) (node (lf 3440987) (lf 7674638242969750470664) (lf 3440987) (lf 3440987)))) (node (node (node (lf 9463472261) (lf 981868290710913048) (lf 11140382740) (lf 9463472261)) (node (lf 129204361715875) (lf 8265006119719660945432) (lf 129204361715875) (lf 129204361715875)) (node (lf 5436465223) (lf 900825483422728236) (lf 5436465223) (lf 5436465223)) (node (lf 15906676941) (lf 7896125307828606435400) (lf 15906676941) (lf 15906676941))) (node (node (lf 1695903) (lf 126450682658827) (lf 7305703374689027883040) (lf 1695903)) (node (lf 1499289) (lf 837755296490553372) (lf 1499289) (lf 1499289)) (node (lf 14430134467) (lf 1117021358502264876) (lf 14430134467) (lf 14430134467)) (node (lf 2040040) (lf 9150666036628746534988) (lf 2040040) (lf 2040040))) (node (node (lf 10330320810210796666888) (lf 918844284206678088) (lf 114362497499206) (lf 10330320810210796666888)) (node (lf 15235326147) (lf 8855401011470265925660) (lf 15235326147) (lf 15235326147)) (node (lf 53332690034767) (lf 9150593966940080570422) (lf 53332690034767) (lf 53332690034767)) (node (lf 3309867) (lf 9150639029324633423974) (lf 3309867) (lf 3309867))) (node (node (lf 1318945) (lf 6715317487938654404632) (lf 1318945) (lf 1318945)) (node (lf 1477224663142154308) (lf 1026930672914726952) (lf 1477224663142154308) (lf 1477224663142154308)) (node (lf 15906709733) (lf 8634103149472806371386) (lf 15906709733) (lf 15906709733)) (node (lf 3457381) (lf 1044949471886704648) (lf 3457381) (lf 3457381)))) (node (node (node (lf 40134926082057) (lf 963856091224653852) (lf 7305631311597431685142) (lf 40134926082057)) (node (lf 3154468903) (lf 8265060162915189489688) (lf 3154468903) (lf 3154468903)) (node (lf 16040714439) (lf 1026930672914726956) (lf 16040714439) (lf 16040714439)) (node (lf 16175194287) (lf 8265105225299742343240) (lf 16175194287) (lf 16175194287))) (node (node (lf 11879456909) (lf 1008906381149601846) (lf 1044931881713664038) (lf 11879456909)) (node (lf 105015911211163) (lf 7527091322972686172188) (lf 105015911211163) (lf 105015911211163)) (node (lf 1761367) (lf 7822284278442500816950) (lf 1761367) (lf 1761367)) (node (lf 3350935) (lf 8486529211176512684116) (lf 3350935) (lf 3350935))) (node (node (lf 120407194837147) (lf 1035940073541779532) (lf 120407194837147) (lf 120407194837147)) (node (lf 55531042021381) (lf 100059182366760) (lf 55531042021381) (lf 55531042021381)) (node (lf 14967070879) (lf 8265006138411358617658) (lf 14967070879) (lf 14967070879)) (node (lf 3522881) (lf 891787497707831304) (lf 3522881) (lf 3522881))) (node (node (lf 123705863938201) (lf 900803493189976088) (lf 123705863938201) (lf 123705863938201)) (node (lf 1044949476249731208) (lf 1053958868151468072) (lf 1044949476249731208) (lf 1044949476249731208)) (node (lf 131407277777095) (lf 8633977051981774651456) (lf 131407277777095) (lf 131407277777095)) (node (lf 3285391) (lf 82472767504396) (lf 3285391) (lf 3285391)))) (node (node (node (lf 614411) (lf 116557292929064) (lf 7674728322658879438870) (lf 614411)) (node (lf 1450033) (lf 9150548914451132366872) (lf 1450033) (lf 1450033)) (node (lf 132505178595533) (lf 1008922871206674476) (lf 132505178595533) (lf 132505178595533)) (node (lf 132507192074449) (lf 9150620998433449492552) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 14161240211) (lf 981886982677020730) (lf 1044949474168406058) (lf 14161240211)) (node (lf 34638576148527) (lf 8855274910680699322396) (lf 34638576148527) (lf 34638576148527)) (node (lf 50033349713947) (lf 8855337975369133785142) (lf 50033349713947) (lf 50033349713947)) (node (lf 3260687) (lf 9150593984532266614870) (lf 3260687) (lf 3260687))) (node (node (lf 1946378261) (lf 1053959969609433174) (lf 1946378261) (lf 1946378261)) (node (lf 125908377182341) (lf 954863182198259752) (lf 125908377182341) (lf 125908377182341)) (node (lf 1013431976714698912) (lf 7822338323837052616762) (lf 1013431976714698912) (lf 1013431976714698912)) (node (lf 3391821) (lf 84671522357256) (lf 3391821) (lf 3391821))) (node (node (lf 1400995) (lf 1035911484024389656) (lf 1400995) (lf 1400995)) (node (lf 8634058123378647646346) (lf 1080989262411497512) (lf 8634058123378647646346) (lf 8634058123378647646346)) (node (lf 136905372803301) (lf 8486457142587358347328) (lf 136905372803301) (lf 136905372803301)) (node (lf 3252619) (lf 1044926382410612748) (lf 3252619) (lf 3252619)))))) (node (node (node (node (node (lf 286725) (lf 3473785) (lf 7305793435686459179020) (lf 286725)) (node (lf 1876131) (lf 7084369463003828371480) (lf 1876131) (lf 1876131)) (node (lf 42336231399437) (lf 1117021358502264872) (lf 42336231399437) (lf 42336231399437)) (node (lf 1117024664621465828) (lf 8265105220901695832128) (lf 1117024664621465828) (lf 1117024664621465828))) (node (node (lf 1155085) (lf 125351036780555) (lf 7674755344256643710998) (lf 1155085)) (node (lf 62126769446957) (lf 9150566928849641881624) (lf 62126769446957) (lf 62126769446957)) (node (lf 132505178579145) (lf 1117009263874179116) (lf 132505178579145) (lf 132505178579145)) (node (lf 132507057660081) (lf 8412670172889455689804) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 10182728842672787832836) (lf 1035930175722176523) (lf 1044943977012838448) (lf 10182728842672787832836)) (node (lf 12953575611) (lf 7896071240443822080028) (lf 12953575611) (lf 12953575611)) (node (lf 12765570287405265141786) (lf 8265060179407863906358) (lf 12765570287405265141786) (lf 12765570287405265141786)) (node (lf 3227925) (lf 8634112172065223917654) (lf 3227925) (lf 3227925))) (node (node (lf 121506840682651) (lf 1035947767908483083) (lf 121506840682651) (lf 121506840682651)) (node (lf 8412670172895966150788) (lf 1080963973643681832) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 7181475939) (lf 8486421110491804434490) (lf 7181475939) (lf 7181475939)) (node (lf 3424597) (lf 87970057289736) (lf 3424597) (lf 3424597)))) (node (node (node (lf 1335443) (lf 83571943768088) (lf 882790193923571732) (lf 1335443)) (node (lf 1035927981531652230) (lf 8264979098121896673304) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 130306155323589) (lf 900822184887795756) (lf 130306155323589) (lf 130306155323589)) (node (lf 129207851638955) (lf 8486529200181396406336) (lf 129207851638955) (lf 129207851638955))) (node (node (lf 1187975) (lf 112159514787884) (lf 7305793443383040573466) (lf 1187975)) (node (lf 34638307581975) (lf 864776894657396764) (lf 34638307581975) (lf 34638307581975)) (node (lf 5839167571) (lf 1053965465221333036) (lf 5839167571) (lf 5839167571)) (node (lf 8121147495) (lf 8634085144969901506636) (lf 8121147495) (lf 8121147495))) (node (node (lf 118209782210711) (lf 981890280943468608) (lf 1044943978355015748) (lf 118209782210711)) (node (lf 12953460897) (lf 8043699236229295472668) (lf 12953460897) (lf 12953460897)) (node (lf 14832853197) (lf 8412679167994082541622) (lf 14832853197) (lf 14832853197)) (node (lf 3277089) (lf 8634103170363527299168) (lf 3277089) (lf 3277089))) (node (node (lf 6375596055) (lf 1053968765702455398) (lf 6375596055) (lf 6375596055)) (node (lf 127008023109831) (lf 954868679756480552) (lf 127008023109831) (lf 127008023109831)) (node (lf 15772442787) (lf 8412697184591615311930) (lf 15772442787) (lf 15772442787)) (node (lf 3342687) (lf 1044939576281907208) (lf 3342687) (lf 3342687)))) (node (node (node (lf 1613957) (lf 1080947482513244184) (lf 12751192084) (lf 1613957)) (node (lf 1053944579064422538) (lf 7527172385566955733016) (lf 1053944579064422538) (lf 1053944579064422538)) (node (lf 6375989319) (lf 1008911876090232876) (lf 6375989319) (lf 6375989319)) (node (lf 62129856929839) (lf 8633995070778330677320) (lf 62129856929839) (lf 62129856929839))) (node (node (lf 2214731789) (lf 131950455947308) (lf 104464342564896) (lf 2214731789)) (node (lf 1581209) (lf 963856087935975452) (lf 1581209) (lf 1581209)) (node (lf 1744981) (lf 7822257256844736544822) (lf 1744981) (lf 1744981)) (node (lf 1949886) (lf 8855401042256591503444) (lf 1949886) (lf 1949886))) (node (node (lf 10805780631) (lf 1026930675532202056) (lf 1044949476315889738) (lf 10805780631)) (node (lf 15235375299) (lf 8412724189696705167388) (lf 15235375299) (lf 15235375299)) (node (lf 123710025195735) (lf 8634112154473037873206) (lf 123710025195735) (lf 123710025195735)) (node (lf 3408183) (lf 5903588682303826657288) (lf 3408183) (lf 3408183))) (node (node (lf 53328528744465) (lf 7822122132363240767512) (lf 53328528744465) (lf 53328528744465)) (node (lf 128107132035271) (lf 981896874993221672) (lf 128107132035271) (lf 128107132035271)) (node (lf 61029808365639) (lf 9150620990736868098106) (lf 61029808365639) (lf 61029808365639)) (node (lf 3424615) (lf 765688905285664780) (lf 3424615) (lf 3424615)))) (node (node (node (lf 110510650499205) (lf 1035913683047514123) (lf 7453232285785140805654) (lf 110510650499205)) (node (lf 11879702699) (lf 9150503878454858579992) (lf 11879702699) (lf 11879702699)) (node (lf 62127843434569) (lf 954875276826345516) (lf 62127843434569) (lf 62127843434569)) (node (lf 16040911023) (lf 9150566955237920948296) (lf 16040911023) (lf 16040911023))) (node (node (lf 11879587985) (lf 1053942377423388726) (lf 111061815083046) (lf 11879587985)) (node (lf 104466155389082) (lf 8633895967397272535068) (lf 104466155389082) (lf 104466155389082)) (node (lf 122609976631495) (lf 8486367065097252634678) (lf 122609976631495) (lf 122609976631495)) (node (lf 3211529) (lf 9150621005030519259220) (lf 3211529) (lf 3211529))) (node (node (lf 120409073868947) (lf 1117004866834595916) (lf 120409073868947) (lf 120409073868947)) (node (lf 125907840311491) (lf 116553870049320) (lf 125907840311491) (lf 125907840311491)) (node (lf 53332689952801) (lf 9150449853951027707962) (lf 53332689952801) (lf 53332689952801)) (node (lf 3211591) (lf 5903633718300100444168) (lf 3211591) (lf 3211591))) (node (node (lf 123708011454617) (lf 1080947480969150488) (lf 123708011454617) (lf 123708011454617)) (node (lf 99739700883462732043010058) (lf 1080981565829988392) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 1071984270166999238) (lf 8043699256020504772672) (lf 1071984270166999238) (lf 1071984270166999238)) (node (lf 3441009) (lf 7305604284502109274124) (lf 3441009) (lf 3441009))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3219847) (lf 1044943974596919308) (lf 77978150488493595035746308)) (node (lf 30239321546787) (lf 7896026202248525037592) (lf 30239321546787) (lf 30239321546787)) (node (lf 1495237412451287052) (lf 900819985864507436) (lf 1495237412451287052) (lf 1495237412451287052)) (node (lf 1117024664621449416) (lf 9150548936441364922432) (lf 1117024664621449416) (lf 1117024664621449416))) (node (node (lf 81000834017446539126980612) (lf 131950724382760) (lf 15570485270) (lf 81000834017446539126980612)) (node (lf 91882494649641645491159056) (lf 8855446045267516456984) (lf 91882494649641645491159056) (lf 91882494649641645491159056)) (node (lf 132505178579089) (lf 1035945568885194796) (lf 132505178579089) (lf 132505178579089)) (node (lf 1085498367919390896) (lf 9150539935839179931724) (lf 1085498367919390896) (lf 1085498367919390896))) (node (node (lf 1237015) (lf 900825483422728199) (lf 1044949474571059248) (lf 1237015)) (node (lf 12819325111) (lf 8486367050803601473564) (lf 12819325111) (lf 12819325111)) (node (lf 121510733373595) (lf 8855355989767643299894) (lf 121510733373595) (lf 121510733373595)) (node (lf 3277079) (lf 9150639020528540401750) (lf 3277079) (lf 3277079))) (node (node (lf 120957017759898) (lf 1035951068658057312) (lf 120957017759898) (lf 120957017759898)) (node (lf 47834058006599) (lf 918836583665713192) (lf 47834058006599) (lf 47834058006599)) (node (lf 6913024067) (lf 7896161328929044070458) (lf 6913024067) (lf 6913024067)) (node (lf 3359063) (lf 6494001586253917896712) (lf 3359063) (lf 3359063)))) (node (node (node (lf 1089541) (lf 837753102903230488) (lf 765699900402040852) (lf 1089541)) (node (lf 162730472685576) (lf 8855274908481676066840) (lf 162730472685576) (lf 162730472685576)) (node (lf 130305886822541) (lf 981886979388424236) (lf 130305886822541) (lf 130305886822541)) (node (lf 1062978719843958954) (lf 8634112159970596012096) (lf 1062978719843958954) (lf 1062978719843958954))) (node (node (lf 1302667) (lf 119855827861548) (lf 1044949473094664218) (lf 1302667)) (node (lf 11437512780695877238806) (lf 981870486713860124) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 6107619411) (lf 1053967664244621356) (lf 6107619411) (lf 6107619411)) (node (lf 7986798647) (lf 8855464088253328293964) (lf 7986798647) (lf 7986798647))) (node (node (lf 7896026205551489900678) (lf 1035933476472012864) (lf 1044949475913236548) (lf 7896026205551489900678)) (node (lf 5033730115) (lf 8855355975473992138780) (lf 5033730115) (lf 5033730115)) (node (lf 15101304989) (lf 9150548930943806783542) (lf 15101304989) (lf 15101304989)) (node (lf 3309863) (lf 9150666047623862812768) (lf 3309863) (lf 3309863))) (node (node (lf 14966595743) (lf 1117019160485757030) (lf 14966595743) (lf 14966595743)) (node (lf 8486466157489772093574) (lf 1026926274868150312) (lf 8486466157489772093574) (lf 8486466157489772093574)) (node (lf 23891583074) (lf 9150566947541339553850) (lf 23891583074) (lf 23891583074)) (node (lf 3473761) (lf 1044942874816839688) (lf 3473761) (lf 3473761)))) (node (node (node (lf 319495) (lf 819740903148535836) (lf 13288128532) (lf 319495)) (node (lf 26941055131661) (lf 8265042148516679974936) (lf 26941055131661) (lf 26941055131661)) (node (lf 14027448519) (lf 1080969471201902636) (lf 14027448519) (lf 14027448519)) (node (lf 13503516619794991923246) (lf 8043735289215570313288) (lf 13503516619794991923246) (lf 13503516619794991923246))) (node (node (lf 3288473609) (lf 837769595577647158) (lf 111061412429856) (lf 3288473609)) (node (lf 1531963) (lf 1035913683047645212) (lf 1531963) (lf 1531963)) (node (lf 186922681532436) (lf 8412553067204515938358) (lf 186922681532436) (lf 186922681532436)) (node (lf 3162371) (lf 8486484175180238897236) (lf 3162371) (lf 3162371))) (node (node (lf 1269787) (lf 1080973870792310856) (lf 15570960464) (lf 1269787)) (node (lf 46734412128323) (lf 8855464061865049227292) (lf 46734412128323) (lf 46734412128323)) (node (lf 15101321431) (lf 9150639002936354357302) (lf 15101321431) (lf 15101321431)) (node (lf 3522875) (lf 7674476113383164837896) (lf 3522875) (lf 3522875))) (node (node (lf 87046201075363972785569808) (lf 8412417942723020161048) (lf 87046201075363972785569808) (lf 87046201075363972785569808)) (node (lf 128106595131529) (lf 1053954470104891432) (lf 128106595131529) (lf 128106595131529)) (node (lf 65427854647335) (lf 7527172407557188288576) (lf 65427854647335) (lf 65427854647335)) (node (lf 3391851) (lf 909804095509004300) (lf 3391851) (lf 3391851)))) (node (node (node (lf 900799099506311300) (lf 9060057128) (lf 93468555034646) (lf 900799099506311300)) (node (lf 11745452199) (lf 8634031073187070640152) (lf 11745452199) (lf 11745452199)) (node (lf 44535388905489) (lf 1026932871938015276) (lf 44535388905489) (lf 44535388905489)) (node (lf 202317723713616) (lf 9150593976835685220424) (lf 202317723713616) (lf 202317723713616))) (node (node (lf 1204243) (lf 1080963973643681803) (lf 122056931524646) (lf 1204243)) (node (lf 532525) (lf 7379535384781250838556) (lf 532525) (lf 532525)) (node (lf 122060220809414) (lf 7822320307239519846454) (lf 122060220809414) (lf 122060220809414)) (node (lf 3195149) (lf 8412697199984778100822) (lf 3195149) (lf 3195149))) (node (node (lf 8043618171440365453450) (lf 1053958870097805396) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 112713432342661) (lf 125351036813352) (lf 112713432342661) (lf 112713432342661)) (node (lf 193520556703776) (lf 8043681238323460374586) (lf 193520556703776) (lf 193520556703776)) (node (lf 3408201) (lf 7305586267904576503816) (lf 3408201) (lf 3408201))) (node (node (lf 8265006124671624773784) (lf 864774695634173976) (lf 8265006124671624773784) (lf 8265006124671624773784)) (node (lf 129206375243971) (lf 1080983764853276712) (lf 129206375243971) (lf 129206375243971)) (node (lf 1071983720075411622) (lf 8633995066380284166208) (lf 1071983720075411622) (lf 1071983720075411622)) (node (lf 3539313) (lf 6272613637970259607564) (lf 3539313) (lf 3539313))))) (node (node (node (node (lf 1335429) (lf 85770966892555) (lf 15570403340) (lf 1335429)) (node (lf 30239724199971) (lf 8633895965198249279512) (lf 30239724199971) (lf 30239724199971)) (node (lf 130306155323595) (lf 981884780365135916) (lf 130306155323595) (lf 130306155323595)) (node (lf 1630363545429098538) (lf 8634058116775067467840) (lf 1630363545429098538) (lf 1630363545429098538))) (node (node (lf 112710479093893) (lf 100064886702124) (lf 7010483408616565243930) (lf 112710479093893)) (node (lf 131954281685166) (lf 8855464059666025971736) (lf 131954281685166) (lf 131954281685166)) (node (lf 132506252353681) (lf 1008926169741606956) (lf 132506252353681) (lf 132506252353681)) (node (lf 974931) (lf 8634040108973627719756) (lf 974931) (lf 974931))) (node (node (lf 47832447049751) (lf 918839882200645639) (lf 7305793463174249873470) (lf 47832447049751)) (node (lf 12819292319) (lf 7527172387765978988572) (lf 12819292319) (lf 12819292319)) (node (lf 120410684874907) (lf 8265096208204882935862) (lf 120410684874907) (lf 120410684874907)) (node (lf 3522841) (lf 8486529214475047567450) (lf 3522841) (lf 3522841))) (node (node (lf 2214846491) (lf 1117015861950873696) (lf 2214846491) (lf 2214846491)) (node (lf 56630687948871) (lf 1008908577555300392) (lf 56630687948871) (lf 56630687948871)) (node (lf 15504023779) (lf 8486457139288823463994) (lf 15504023779) (lf 15504023779)) (node (lf 3539287) (lf 91268592222216) (lf 3539287) (lf 3539287)))) (node (node (node (lf 1409392645) (lf 954846692946640920) (lf 936836688792256532) (lf 1409392645)) (node (lf 58827831877675) (lf 7822284261949826400280) (lf 58827831877675) (lf 58827831877675)) (node (lf 8707854107422429315212) (lf 1053944574500093996) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 15906726093) (lf 9150639008433912496192) (lf 15906726093) (lf 15906726093))) (node (node (lf 1433735) (lf 125353386082348) (lf 91270202834976) (lf 1433735)) (node (lf 12282290327) (lf 1080949679992406044) (lf 12282290327) (lf 12282290327)) (node (lf 14295916739) (lf 1080990361923141676) (lf 14295916739) (lf 14295916739)) (node (lf 25233924214) (lf 9150621000632472748108) (lf 25233924214) (lf 25233924214))) (node (node (lf 13745439023113) (lf 1080969472745799744) (lf 1044957172494745668) (lf 13745439023113)) (node (lf 13356277955) (lf 8486457122796149047324) (lf 13356277955) (lf 13356277955)) (node (lf 8265136760400524181660) (lf 8412724203990356328502) (lf 8265136760400524181660) (lf 8265136760400524181660)) (node (lf 3457321) (lf 8855491123045232099428) (lf 3457321) (lf 3457321))) (node (node (lf 12819095703) (lf 1117024658043895920) (lf 12819095703) (lf 12819095703)) (node (lf 40136939708425) (lf 1116998268757737512) (lf 40136939708425) (lf 40136939708425)) (node (lf 15906676963) (lf 8855446063959214129210) (lf 15906676963) (lf 15906676963)) (node (lf 3375461) (lf 111059801817096) (lf 3375461) (lf 3375461)))) (node (node (node (lf 1368199) (lf 900805696441352220) (lf 1900564) (lf 1368199)) (node (lf 3288719399) (lf 8855337958876459368472) (lf 3288719399) (lf 3288719399)) (node (lf 14966972619) (lf 963880277192015916) (lf 14966972619) (lf 14966972619)) (node (lf 132507192090799) (lf 8634031099575349706824) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 5436219409) (lf 954863185621057590) (lf 130852622024736) (lf 5436219409)) (node (lf 34638576050203) (lf 6863008536317934354460) (lf 34638576050203) (lf 34638576050203)) (node (lf 14295908548) (lf 9150422830154240180278) (lf 14295908548) (lf 14295908548)) (node (lf 3260675) (lf 8486511196778003169364) (lf 3260675) (lf 3260675))) (node (node (lf 85231410240267290920763402) (lf 1008918475777507404) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 55531042054213) (lf 8855491083462813499420) (lf 55531042054213) (lf 55531042054213)) (node (lf 14967070935) (lf 7822284280641524072506) (lf 14967070935) (lf 14967070935)) (node (lf 3350935) (lf 747672307484491784) (lf 3350935) (lf 3350935))) (node (node (lf 123705863954585) (lf 83565836828696) (lf 123705863954585) (lf 123705863954585)) (node (lf 8560226109437932765320) (lf 981901273039798312) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 131407277777123) (lf 8265042170506912530496) (lf 131407277777123) (lf 131407277777123)) (node (lf 3539307) (lf 7231799293808627335180) (lf 3539307) (lf 3539307)))) (node (node (node (lf 106507) (lf 105557411561483) (lf 104463671476246) (lf 106507)) (node (lf 16040452263) (lf 8412679151501408124952) (lf 16040452263) (lf 16040452263)) (node (lf 62128917192721) (lf 1117004865827602476) (lf 62128917192721) (lf 62128917192721)) (node (lf 132507192107241) (lf 9150611991234194735176) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 5570224147) (lf 954865384644313146) (lf 108863060230186) (lf 5570224147)) (node (lf 1564735) (lf 8412553052910864777244) (lf 1564735) (lf 1564735)) (node (lf 999917328870719638) (lf 8412616117599299239990) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 3162383) (lf 8412724221582542372950) (lf 3162383) (lf 3162383))) (node (node (lf 18143888236557) (lf 1026938371845161046) (lf 18143888236557) (lf 18143888236557)) (node (lf 125908377247941) (lf 136347495268392) (lf 125908377247941) (lf 125908377247941)) (node (lf 123709890896033) (lf 8633977048683239768122) (lf 123709890896033) (lf 123709890896033)) (node (lf 3195211) (lf 1044917586049024008) (lf 3195211) (lf 3195211))) (node (node (lf 1335331) (lf 981868287690637336) (lf 1335331) (lf 1335331)) (node (lf 8043708269824413548682) (lf 1117015860944044072) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 136905372803303) (lf 8043735284817523802176) (lf 136905372803303) (lf 136905372803303)) (node (lf 3473779) (lf 7674566187574735667212) (lf 3473779) (lf 3473779))))) (node (node (node (node (lf 1597575) (lf 126452897726475) (lf 127553415331860) (lf 1597575)) (node (lf 88859811120685952352403462) (lf 7379535382582227583000) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 112713566560397) (lf 1053942375476805676) (lf 112713566560397) (lf 112713566560397)) (node (lf 131407546245291) (lf 8486511185782886891584) (lf 131407546245291) (lf 131407546245291))) (node (node (lf 918820095555379338) (lf 105562444922924) (lf 87971265249306) (lf 918820095555379338)) (node (lf 3959873587) (lf 9150638986443679940632) (lf 3959873587) (lf 3959873587)) (node (lf 8855446076609906966672) (lf 1080983764853276716) (lf 8855446076609906966672) (lf 8855446076609906966672)) (node (lf 679987) (lf 8412697194487219961932) (lf 679987) (lf 679987))) (node (node (lf 118207768879251) (lf 954868679756480519) (lf 1044943977952362558) (lf 118207768879251)) (node (lf 1441187619047604256) (lf 8486403079600620503068) (lf 1441187619047604256) (lf 1441187619047604256)) (node (lf 990912328639266970) (lf 8855392018564662329398) (lf 990912328639266970) (lf 990912328639266970)) (node (lf 3293467) (lf 9150621008329054142554) (lf 3293467) (lf 3293467))) (node (node (lf 2080595991) (lf 1080989263955099748) (lf 2080595991) (lf 2080595991)) (node (lf 127007083520195) (lf 1080966172666970152) (lf 127007083520195) (lf 127007083520195)) (node (lf 15772475619) (lf 8412679170193105797178) (lf 15772475619) (lf 15772475619)) (node (lf 3473755) (lf 96766150443016) (lf 3473755) (lf 3473755)))) (node (node (node (lf 1122437) (lf 1008889888475185176) (lf 127554489204756) (lf 1122437)) (node (lf 129205167055019) (lf 8412580072309605793816) (lf 129205167055019) (lf 129205167055019)) (node (lf 7449747535) (lf 918839882200645676) (lf 7449747535) (lf 7449747535)) (node (lf 1080994218402152652) (lf 8043699260418551283784) (lf 1080994218402152652) (lf 1080994218402152652))) (node (node (lf 1695919) (lf 128649974349831) (lf 7453277327278972731424) (lf 1695919)) (node (lf 2039991) (lf 864776894657429532) (lf 2039991) (lf 2039991)) (node (lf 14430134419) (lf 1117024657037197356) (lf 14430134419) (lf 14430134419)) (node (lf 1941725) (lf 8265105231896812109908) (lf 1941725) (lf 1941725))) (node (node (lf 1261025489527685140) (lf 963880280480464968) (lf 1044949476047454278) (lf 1261025489527685140)) (node (lf 13624729795) (lf 9150548916650155622428) (lf 13624729795) (lf 13624729795)) (node (lf 53332690034719) (lf 8486529194683838267446) (lf 53332690034719) (lf 53332690034719)) (node (lf 3326251) (lf 9150666050922397696102) (lf 3326251) (lf 3326251))) (node (node (lf 53328528793625) (lf 6862891440528599253016) (lf 53328528793625) (lf 53328528793625)) (node (lf 1477224663142154248) (lf 1080973869248479272) (lf 1477224663142154248) (lf 1477224663142154248)) (node (lf 15638241477) (lf 8855464078357723643962) (lf 15638241477) (lf 15638241477)) (node (lf 3506533) (lf 122054918258696) (lf 3506533) (lf 3506533)))) (node (node (node (lf 79790579942186610048679940) (lf 981870489734168604) (lf 87970996813846) (lf 79790579942186610048679940)) (node (lf 4228243499) (lf 8412634115505134338072) (lf 4228243499) (lf 4228243499)) (node (lf 16040845519) (lf 1035937872303685676) (lf 16040845519) (lf 16040845519)) (node (lf 16040943847) (lf 8412679177889687191624) (lf 16040943847) (lf 16040943847))) (node (node (lf 14026940557) (lf 1026920779659116598) (lf 8781442903887011250214) (lf 14026940557)) (node (lf 12752216234) (lf 7822239228152575868956) (lf 12752216234) (lf 12752216234)) (node (lf 52232641372183) (lf 7896071254737473241142) (lf 52232641372183) (lf 52232641372183)) (node (lf 3482023) (lf 8855464092651374805076) (lf 3482023) (lf 3482023))) (node (node (lf 102814874558611) (lf 1035940071326973963) (lf 102814874558611) (lf 102814874558611)) (node (lf 97926681079912863791333380) (lf 102258474057768) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 14967038159) (lf 8412580091001303466042) (lf 14967038159) (lf 14967038159)) (node (lf 3547567) (lf 9126969352) (lf 3547567) (lf 3547567))) (node (node (lf 106113677893777) (lf 918817891967893528) (lf 106113677893777) (lf 106113677893777)) (node (lf 1663051) (lf 1080980466318344232) (lf 1663051) (lf 1663051)) (node (lf 131407277777063) (lf 8855337980866691924032) (lf 131407277777063) (lf 131407277777063)) (node (lf 3309935) (lf 6125012663782550487052) (lf 3309935) (lf 3309935)))) (node (node (node (lf 1155211) (lf 117656804573224) (lf 107762206408726) (lf 1155211)) (node (lf 62125695688745) (lf 8265123213309972791320) (lf 62125695688745) (lf 62125695688745)) (node (lf 123709085573321) (lf 1026937269984591916) (lf 123709085573321) (lf 123709085573321)) (node (lf 132507192074417) (lf 9150639012831959007304) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 115459056910483) (lf 1008908580172857402) (lf 15570649130) (lf 115459056910483)) (node (lf 11732417495893667069982) (lf 9150422815860589019164) (lf 11732417495893667069982) (lf 11732417495893667069982)) (node (lf 1558297154224275530) (lf 9150485880549023481910) (lf 1558297154224275530) (lf 1558297154224275530)) (node (lf 3293455) (lf 8486529212276024311894) (lf 3293455) (lf 3293455))) (node (node (lf 18143888187405) (lf 1080981567373705302) (lf 18143888187405) (lf 18143888187405)) (node (lf 8412670172896167502018) (lf 963870381587218472) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 123709957996704) (lf 7896125300132025040954) (lf 123709957996704) (lf 123709957996704)) (node (lf 3457357) (lf 6272613635771236352008) (lf 3457357) (lf 3457357))) (node (node (lf 1859747) (lf 1053925882802307096) (lf 1859747) (lf 1859747)) (node (lf 8634058124478159274122) (lf 1117018059967332392) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 132506789388489) (lf 8634031095177303195712) (lf 132506789388489) (lf 132506789388489)) (node (lf 3375481) (lf 7453250294686092181516) (lf 3375481) (lf 3375481)))))) (node (node (node (node (node (lf 548869) (lf 3506553) (lf 107761535320076) (lf 548869)) (node (lf 1876101) (lf 7379517368183718068248) (lf 1876101) (lf 1876101)) (node (lf 44535388872717) (lf 1117024657037197352) (lf 44535388872717) (lf 44535388872717)) (node (lf 1080992019110461640) (lf 8412679173491640680512) (lf 1080992019110461640) (lf 1080992019110461640))) (node (node (lf 42334217805837) (lf 126452897726504) (lf 111060741341206) (lf 42334217805837)) (node (lf 62125695672337) (lf 8412724187497681911832) (lf 62125695672337) (lf 62125695672337)) (node (lf 114912724066449) (lf 981902372551442476) (lf 114912724066449) (lf 114912724066449)) (node (lf 132506789224625) (lf 8486457149184428113996) (lf 132506789224625) (lf 132506789224625))) (node (node (lf 83418980732527781374738436) (lf 1053944576715079738) (lf 7674755358550294872112) (lf 83418980732527781374738436)) (node (lf 12953575607) (lf 8043645193033766928412) (lf 12953575607) (lf 12953575607)) (node (lf 122610379350227) (lf 8412634131997808754742) (lf 122610379350227) (lf 122610379350227)) (node (lf 3162391) (lf 8855473100950141190230) (lf 3162391) (lf 3162391))) (node (node (lf 121506572230797) (lf 1080983766396960858) (lf 121506572230797) (lf 121506572230797)) (node (lf 8412670172896167501956) (lf 1116992771199516712) (lf 8412670172896167501956) (lf 8412670172896167501956)) (node (lf 6778806339) (lf 8633995063081749282874) (lf 6778806339) (lf 6778806339)) (node (lf 3473749) (lf 1044923083607244808) (lf 3473749) (lf 3473749)))) (node (node (node (lf 1597587) (lf 819738704125280280) (lf 891797393312530452) (lf 1597587)) (node (lf 8486322024707295297670) (lf 8412553050711841521688) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 114912724033677) (lf 918836583665713196) (lf 114912724033677) (lf 114912724033677)) (node (lf 1071986469458690250) (lf 8634103152771341254720) (lf 1071986469458690250) (lf 1071986469458690250))) (node (node (lf 1302673) (lf 116557292929068) (lf 107762474844186) (lf 1302673)) (node (lf 11437260579116744491030) (lf 900805692213231644) (lf 11437260579116744491030) (lf 11437260579116744491030)) (node (lf 6107603027) (lf 1080987063388209196) (lf 6107603027) (lf 6107603027)) (node (lf 8121147479) (lf 9150593979034708475980) (lf 8121147479) (lf 8121147479))) (node (node (lf 6715326495144419672198) (lf 981890281211904064) (lf 7674755369545411149892) (lf 6715326495144419672198)) (node (lf 106115624206496) (lf 8412634117704157593628) (lf 106115624206496) (lf 106115624206496)) (node (lf 14832853149) (lf 8486466144289054965814) (lf 14832853149) (lf 14832853149)) (node (lf 3162407) (lf 8855464099248444571744) (lf 3162407) (lf 3162407))) (node (node (lf 10805829787) (lf 1053968763756265483) (lf 10805829787) (lf 10805829787)) (node (lf 7896134315035445444742) (lf 963875879145439272) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 8634112179769926238370) (lf 8486484160886587736122) (lf 8634112179769926238370) (lf 8634112179769926238370)) (node (lf 3375457) (lf 7453367386077380771848) (lf 3375457) (lf 3375457)))) (node (node (node (lf 1105927) (lf 1116976279532273688) (lf 909834881834975252) (lf 1105927)) (node (lf 1053944578863022218) (lf 7822320290746845429784) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 7449731143) (lf 1026926274868150316) (lf 7449731143) (lf 7449731143)) (node (lf 62129856897071) (lf 8855355999663247949896) (lf 62129856897071) (lf 62129856897071))) (node (node (lf 3288473613) (lf 136348502523948) (lf 1044939577892519968) (lf 3288473613)) (node (lf 2040001) (lf 981870486713892892) (lf 2040001) (lf 2040001)) (node (lf 186922681647172) (lf 7896044233139708969014) (lf 186922681647172) (lf 186922681647172)) (node (lf 1818814) (lf 9150548947436481200212) (lf 1818814) (lf 1818814))) (node (node (lf 10268893321) (lf 1035937874518523976) (lf 15570911306) (lf 10268893321)) (node (lf 8338874188302428700867) (lf 8634085118581622439964) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 15101321435) (lf 8855473083357955145782) (lf 15101321435) (lf 15101321435)) (node (lf 3424567) (lf 6124949611188743929864) (lf 3424567) (lf 3424567))) (node (node (lf 53330676293657) (lf 7895909108658213191704) (lf 53330676293657) (lf 53330676293657)) (node (lf 128106595147913) (lf 1008918473160097832) (lf 128106595147913) (lf 128106595147913)) (node (lf 56631493189671) (lf 8855491099955487916090) (lf 56631493189671) (lf 56631493189671)) (node (lf 3457383) (lf 855760899175251980) (lf 3457383) (lf 3457383)))) (node (node (node (lf 110511187435657) (lf 1080949681536499740) (lf 7674593214670058078230) (lf 110511187435657)) (node (lf 11879702695) (lf 8265096191712208519192) (lf 11879702695) (lf 11879702695)) (node (lf 62128917192783) (lf 963882476215304236) (lf 62128917192783) (lf 62128917192783)) (node (lf 8855513644349823500462) (lf 8412724213885960978504) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 14027071633) (lf 1053942375476805643) (lf 1044946175365038118) (lf 14027071633)) (node (lf 532539) (lf 8855256896282189807644) (lf 532539) (lf 532539)) (node (lf 122609976631447) (lf 8633941017687197483062) (lf 122609976631447) (lf 122609976631447)) (node (lf 3227913) (lf 8855491114249139077204) (lf 3227913) (lf 3227913))) (node (node (lf 6862900449933387776138) (lf 963886877550231636) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 125908377182403) (lf 117653515894824) (lf 125908377182403) (lf 125908377182403)) (node (lf 193520556818512) (lf 7527172404258653405242) (lf 193520556818512) (lf 193520556818512)) (node (lf 3227975) (lf 6124994647185017716744) (lf 3227975) (lf 3227975))) (node (node (lf 123708011454609) (lf 1116976278524985368) (lf 123708011454609) (lf 123708011454609)) (node (lf 99740291179273090748661770) (lf 1117010363385823272) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 1071984270166999206) (lf 8265060184905422045248) (lf 1071984270166999206) (lf 1071984270166999206)) (node (lf 3457393) (lf 7674539165976971395084) (lf 3457393) (lf 3457393))))) (node (node (node (node (lf 1106053) (lf 3416479) (lf 114358605185036) (lf 1106053)) (node (lf 56627600613411) (lf 8264961083723387158552) (lf 56627600613411) (lf 56627600613411)) (node (lf 1495239061920055308) (lf 918834384642424876) (lf 1495239061920055308) (lf 1495239061920055308)) (node (lf 1925227) (lf 8265123235300205346880) (lf 1925227) (lf 1925227))) (node (node (lf 81000834017453136398098442) (lf 136348502523944) (lf 130851950936086) (lf 81000834017453136398098442)) (node (lf 132504104607919) (lf 9150593950447406153752) (lf 132504104607919) (lf 132504104607919)) (node (lf 132506252353737) (lf 1053959967663112236) (lf 132506252353737) (lf 132506252353737)) (node (lf 1085498367650955440) (lf 8043744298613848326220) (lf 1085498367650955440) (lf 1085498367650955440))) (node (node (lf 47830836387863) (lf 900825487650652224) (lf 122057602613296) (lf 47830836387863)) (node (lf 12819325103) (lf 8633941003393546321948) (lf 12819325103) (lf 12819325103)) (node (lf 122610245066955) (lf 9150503894947532996662) (lf 122610245066955) (lf 122610245066955)) (node (lf 3293463) (lf 9150666042126304673878) (lf 3293463) (lf 3293463))) (node (node (lf 990879889489084556) (lf 1035951066443415563) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 56630151028807) (lf 954865381221548072) (lf 56630151028807) (lf 56630151028807)) (node (lf 6913024035) (lf 8043735281518988918842) (lf 6913024035) (lf 6913024035)) (node (lf 3424599) (lf 7231871349203642138632) (lf 3424599) (lf 3424599)))) (node (node (node (lf 872488965) (lf 864774700399067160) (lf 855771894291628052) (lf 872488965)) (node (lf 1333091880732508168) (lf 9150422813661565763608) (lf 1333091880732508168) (lf 1333091880732508168)) (node (lf 8707854109071898132676) (lf 1008908577555300396) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 1071985919098699946) (lf 8855473088855513284672) (lf 1071985919098699946) (lf 1071985919098699946))) (node (node (lf 1433739) (lf 119856096297004) (lf 15570518042) (lf 1433739)) (node (lf 11437512784544503480342) (lf 1008892084880736284) (lf 11437512784544503480342) (lf 11437512784544503480342)) (node (lf 5839151123) (lf 1080989262411497516) (lf 5839151123) (lf 5839151123)) (node (lf 7986667575) (lf 9150611993433217990732) (lf 7986667575) (lf 7986667575))) (node (node (lf 7896026205551422750854) (lf 1035933474257109003) (lf 122058944790596) (lf 7896026205551422750854)) (node (lf 6644342851) (lf 9150503880653881835548) (lf 6644342851) (lf 6644342851)) (node (lf 14832804045) (lf 8412697182392592056374) (lf 14832804045) (lf 14832804045)) (node (lf 3326247) (lf 8634112179761805312100) (lf 3326247) (lf 3326247))) (node (node (lf 10671579287) (lf 1080992562489983082) (lf 10671579287) (lf 10671579287)) (node (lf 8486466157489704943750) (lf 1035933474257109032) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 195719848542276) (lf 8412724206189379584058) (lf 195719848542276) (lf 195719848542276)) (node (lf 3490145) (lf 108860778528776) (lf 3490145) (lf 3490145)))) (node (node (node (lf 581639) (lf 837755301658050588) (lf 936859778536783892) (lf 581639)) (node (lf 3020251149) (lf 8412616101106624823320) (lf 3020251149) (lf 3020251149)) (node (lf 14966989007) (lf 1116998268757737516) (lf 14966989007) (lf 14966989007)) (node (lf 132507192090855) (lf 8265096218100487585864) (lf 132507192090855) (lf 132507192090855))) (node (node (lf 5435957257) (lf 864791193073483830) (lf 114359947362336) (lf 5435957257)) (node (lf 4228341787) (lf 1053928081825562652) (lf 4228341787) (lf 4228341787)) (node (lf 121510330785989) (lf 8486340043499488362550) (lf 121510330785989) (lf 121510330785989)) (node (lf 3187075) (lf 8855419056655101018196) (lf 3187075) (lf 3187075))) (node (node (lf 50031738724379) (lf 1080973871060746312) (lf 1071984268622544976) (lf 50031738724379)) (node (lf 55531042021443) (lf 9150611967044938924060) (lf 55531042021443) (lf 55531042021443)) (node (lf 123710025162911) (lf 9150666024534118629430) (lf 123710025162911) (lf 123710025162911)) (node (lf 3195197) (lf 76974940848136) (lf 3195197) (lf 3195197))) (node (node (lf 88521357631641) (lf 8633778871607937433624) (lf 88521357631641) (lf 88521357631641)) (node (lf 128107132035209) (lf 1080976068271767592) (lf 128107132035209) (lf 128107132035209)) (node (lf 13208400242012121219142) (lf 7822320312737077985344) (lf 13208400242012121219142) (lf 13208400242012121219142)) (node (lf 3441003) (lf 936825693675880460) (lf 3441003) (lf 3441003)))) (node (node (node (lf 900803497552822404) (lf 100064618266664) (lf 7305703369191469744150) (lf 900803497552822404)) (node (lf 12819226795) (lf 8855392002071987912728) (lf 12819226795) (lf 12819226795)) (node (lf 62128917192781) (lf 1035940071326973996) (lf 62128917192781) (lf 62128917192781)) (node (lf 202317723713584) (lf 8486529204579442917448) (lf 202317723713584) (lf 202317723713584))) (node (node (lf 1543675923) (lf 1116992772206690358) (lf 15570616358) (lf 1543675923)) (node (lf 532509) (lf 7527109337371195686940) (lf 532509) (lf 532509)) (node (lf 122060220809366) (lf 7896107283534492270646) (lf 122060220809366) (lf 122060220809366)) (node (lf 3244301) (lf 8486484176279750525014) (lf 3244301) (lf 3244301))) (node (node (lf 8043618172539877081226) (lf 1080980467862077524) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 125908377215173) (lf 126450682658856) (lf 125908377215173) (lf 125908377215173)) (node (lf 123710025212113) (lf 8265042167208377647162) (lf 123710025212113) (lf 123710025212113)) (node (lf 3424585) (lf 7453160220494521352200) (lf 3424585) (lf 3424585))) (node (node (lf 8265006124671624773776) (lf 900803493190008856) (lf 8265006124671624773776) (lf 8265006124671624773776)) (node (lf 129207314784459) (lf 1117012562409111592) (lf 129207314784459) (lf 129207314784459)) (node (lf 132506789404901) (lf 8855355995265201438784) (lf 132506789404901) (lf 132506789404901)) (node (lf 3359091) (lf 7010483400919983849484) (lf 3359091) (lf 3359091))))) (node (node (node (node (lf 1597573) (lf 9060024331) (lf 693636807732150292) (lf 1597573)) (node (lf 56628540137507) (lf 8855256894083166552088) (lf 56628540137507) (lf 56628540137507)) (node (lf 114912724082829) (lf 1008906378532012076) (lf 114912724082829) (lf 114912724082829)) (node (lf 1630363545428901930) (lf 8855419045659984740416) (lf 1630363545428901930) (lf 1630363545428901930))) (node (node (lf 702640716170477700) (lf 102263909990444) (lf 7231844337501482516506) (lf 702640716170477700)) (node (lf 131953275027600) (lf 9150611964845915668504) (lf 131953275027600) (lf 131953275027600)) (node (lf 8855446076609906966728) (lf 1026940568519524396) (lf 8855446076609906966728) (lf 8855446076609906966728)) (node (lf 974899) (lf 8855401037858544992332) (lf 974899) (lf 974899))) (node (node (lf 84022336846697872777953286) (lf 918839886160166976) (lf 107764890763326) (lf 84022336846697872777953286)) (node (lf 7084410014100092207262) (lf 7822320292945868685340) (lf 7084410014100092207262) (lf 7084410014100092207262)) (node (lf 999920078253867210) (lf 8412670160794827784246) (lf 999920078253867210) (lf 999920078253867210)) (node (lf 3162395) (lf 8855464095949909688410) (lf 3162395) (lf 3162395))) (node (node (lf 2214846487) (lf 1035953267681312868) (lf 2214846487) (lf 2214846487)) (node (lf 98530627489893313900199942) (lf 1026922976333217832) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 15772459235) (lf 8634031091878768312378) (lf 15772459235) (lf 15772459235)) (node (lf 3359067) (lf 8781397851398063046664) (lf 3359067) (lf 3359067)))) (node (node (node (lf 4630618117) (lf 954846689523597323) (lf 10737680404) (lf 4630618117)) (node (lf 90067113590792198824411146) (lf 7896071238244798824472) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 8707854109071898083468) (lf 1080966172666970156) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 16175177957) (lf 9150666030031676768320) (lf 16175177957) (lf 16175177957))) (node (node (lf 1695879) (lf 125351036813323) (lf 1044926383752790048) (lf 1695879)) (node (lf 104465886920854) (lf 1116978477548240924) (lf 104465886920854) (lf 104465886920854)) (node (lf 14295916691) (lf 1117019159478976556) (lf 14295916691) (lf 14295916691)) (node (lf 25233924214) (lf 8855491109851092566092) (lf 25233924214) (lf 25233924214))) (node (node (lf 18143619768329) (lf 1080969473014235200) (lf 1071984267817238596) (lf 18143619768329)) (node (lf 13624713411) (lf 8855392004271011168284) (lf 13624713411) (lf 13624713411)) (node (lf 1826911) (lf 8486511180285328752694) (lf 1826911) (lf 1826911)) (node (lf 3522857) (lf 9150639028225121796196) (lf 3522857) (lf 3522857))) (node (node (lf 14966579351) (lf 702645107438092312) (lf 14966579351) (lf 14966579351)) (node (lf 44535120453641) (lf 918844280247222312) (lf 44535120453641) (lf 44535120453641)) (node (lf 15369789637) (lf 9150593969139103825978) (lf 15369789637) (lf 15369789637)) (node (lf 3391845) (lf 114358336749576) (lf 3391845) (lf 3391845)))) (node (node (node (lf 1630343) (lf 918820094950866972) (lf 5903651740395191353366) (lf 1630343)) (node (lf 4228259887) (lf 9150485864056349065240) (lf 4228259887) (lf 4228259887)) (node (lf 16040714443) (lf 981894675969933356) (lf 16040714443) (lf 16040714443)) (node (lf 16175194343) (lf 8855392028460266979400) (lf 16175194343) (lf 16175194343))) (node (node (lf 9731940489) (lf 963870384875814966) (lf 7674638259462424887334) (lf 9731940489)) (node (lf 32439015923739) (lf 7084369465202851627036) (lf 32439015923739) (lf 32439015923739)) (node (lf 120960574963908) (lf 7379562420672666271798) (lf 120960574963908) (lf 120960574963908)) (node (lf 3318163) (lf 8634085149367948017748) (lf 3318163) (lf 3318163))) (node (node (lf 87421711769747) (lf 1026932871938015239) (lf 87421711769747) (lf 87421711769747)) (node (lf 55531042086981) (lf 9150638988642703196188) (lf 55531042086981) (lf 55531042086981)) (node (lf 122610245099679) (lf 7896071256936496496698) (lf 122610245099679) (lf 122610245099679)) (node (lf 3408193) (lf 792708304429285384) (lf 3408193) (lf 3408193))) (node (node (lf 123708011454623) (lf 837753097467265048) (lf 123708011454623) (lf 123708011454623)) (node (lf 1044945627757707400) (lf 1008922871206674472) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 128108608643271) (lf 8412616123096857378880) (lf 128108608643271) (lf 128108608643271)) (node (lf 3162479) (lf 7453160222693544607756) (lf 3162479) (lf 3162479)))) (node (node (node (lf 221195) (lf 109960223064104) (lf 7305793441184017317910) (lf 221195)) (node (lf 16040583343) (lf 8486466127796380549144) (lf 16040583343) (lf 16040583343)) (node (lf 114912858317001) (lf 963886874261880876) (lf 114912858317001) (lf 114912858317001)) (node (lf 132507192107217) (lf 8634112164368642523208) (lf 132507192107217) (lf 132507192107217))) (node (node (lf 10403111059) (lf 954865384912748602) (lf 111062083518506) (lf 10403111059)) (node (lf 35738356244535) (lf 8486340029205837201436) (lf 35738356244535) (lf 35738356244535)) (node (lf 1794139) (lf 8486403093894271664182) (lf 1794139) (lf 1794139)) (node (lf 3211535) (lf 8634085150467459645526) (lf 3211535) (lf 3211535))) (node (node (lf 2214830107) (lf 1035945571099918422) (lf 2214830107) (lf 2214830107)) (node (lf 117111747289221) (lf 837769590141796392) (lf 117111747289221) (lf 117111747289221)) (node (lf 123709958095056) (lf 8855337977568157040698) (lf 123709958095056) (lf 123709958095056)) (node (lf 3244363) (lf 8781325793804024987656) (lf 3244363) (lf 3244363))) (node (node (lf 2886000675) (lf 1008889885857513496) (lf 2886000675) (lf 2886000675)) (node (lf 8634004080183119200394) (lf 1035953265466703912) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 132506789404873) (lf 8265096213702441074752) (lf 132506789404873) (lf 132506789404873)) (node (lf 3506547) (lf 87970325725196) (lf 3506547) (lf 3506547))))) (node (node (node (node (lf 1204363) (lf 702645113813434392) (lf 747682203089190932) (lf 1204363)) (node (lf 819750800901554310) (lf 7527109335172172431384) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 121509793849485) (lf 1080963973643681836) (lf 121509793849485) (lf 121509793849485)) (node (lf 131407411962059) (lf 8634085138372831739968) (lf 131407411962059) (lf 131407411962059))) (node (node (lf 918820095354028164) (lf 109960223064108) (lf 8191075029336124031002) (lf 918820095354028164)) (node (lf 11289668611578869858322) (lf 9150666008041444212760) (lf 11289668611578869858322) (lf 11289668611578869858322)) (node (lf 8855446076609906933904) (lf 1117012562409111596) (lf 8855446076609906933904) (lf 8855446076609906933904)) (node (lf 1666396739890462770) (lf 8486484170782192386124) (lf 1666396739890462770) (lf 1666396739890462770))) (node (node (lf 100615985488019) (lf 954868683179196480) (lf 1044949475510583358) (lf 100615985488019)) (node (lf 12953575601) (lf 8633977032190565351452) (lf 12953575601) (lf 12953575601)) (node (lf 999919527894007962) (lf 9150539923744552026166) (lf 999919527894007962) (lf 999919527894007962)) (node (lf 3178785) (lf 9150639022727563657306) (lf 3178785) (lf 3178785))) (node (node (lf 4228112411) (lf 1080989262411497483) (lf 4228112411) (lf 4228112411)) (node (lf 118211393167559) (lf 1116994970222805032) (lf 118211393167559) (lf 118211393167559)) (node (lf 15504007363) (lf 8855401027962940342330) (lf 15504007363) (lf 15504007363)) (node (lf 3490139) (lf 8191147077034557440008) (lf 3490139) (lf 3490139)))) (node (node (node (lf 13221568645) (lf 1008889888743620632) (lf 11408850964) (lf 13221568645)) (node (lf 129205167022243) (lf 8486367048604578218008) (lf 129205167022243) (lf 129205167022243)) (node (lf 5302214727) (lf 954868679756480556) (lf 5302214727) (lf 5302214727)) (node (lf 1957999) (lf 8265060189303468556360) (lf 1957999) (lf 1957999))) (node (node (lf 7600842271574581133446) (lf 128651921014828) (lf 96767761055776) (lf 7600842271574581133446)) (node (lf 12953510041) (lf 900805692213264412) (lf 12953510041) (lf 12953510041)) (node (lf 14698569923) (lf 7084387493895012302902) (lf 14698569923) (lf 14698569923)) (node (lf 1933532) (lf 8412679184486756958292) (lf 1933532) (lf 1933532))) (node (node (lf 1261021641035644936) (lf 981894678989979720) (lf 122059079008326) (lf 1261021641035644936)) (node (lf 14161600707) (lf 8412697168098940895260) (lf 14161600707) (lf 14161600707)) (node (lf 53332690001999) (lf 8634103147273783115830) (lf 53332690001999) (lf 53332690001999)) (node (lf 3244337) (lf 9150666053121420951658) (lf 3244337) (lf 3244337))) (node (node (lf 35736342732825) (lf 7084252369413516525592) (lf 35736342732825) (lf 35736342732825)) (node (lf 1477224663142137864) (lf 1117002666804314152) (lf 1477224663142137864) (lf 1477224663142137864)) (node (lf 15906676933) (lf 9150611983537613340730) (lf 15906676933) (lf 15906676933)) (node (lf 3539301) (lf 15570370568) (lf 3539301) (lf 3539301)))) (node (node (node (lf 79791760533807327459983364) (lf 1008892087498440732) (lf 8191075027137100775446) (lf 79791760533807327459983364)) (node (lf 7449468971) (lf 8486421091800106762264) (lf 7449468971) (lf 7449468971)) (node (lf 8781650092566125297862) (lf 1053952271081603116) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 16040943823) (lf 9150548940839411433544) (lf 16040943823) (lf 16040943823))) (node (node (lf 10805715081) (lf 1035927978913873974) (lf 107763280150566) (lf 10805715081)) (node (lf 12752216218) (lf 7896026204447548293148) (lf 12752216218) (lf 12752216218)) (node (lf 12618104422856248672326) (lf 8043645207327418089526) (lf 12618104422856248672326) (lf 12618104422856248672326)) (node (lf 3514795) (lf 9150611997831264501844) (lf 3514795) (lf 3514795))) (node (node (lf 120407060603027) (lf 1053954470104891403) (lf 120407060603027) (lf 120407060603027)) (node (lf 112713432342723) (lf 105557411594280) (lf 112713432342723) (lf 112713432342723)) (node (lf 14967038111) (lf 8486367067296275890234) (lf 14967038111) (lf 14967038111)) (node (lf 3178821) (lf 127552475791368) (lf 3178821) (lf 3178821))) (node (node (lf 123705863938193) (lf 954846689523728408) (lf 123705863938193) (lf 123705863938193)) (node (lf 50033081294923) (lf 1117009263874179112) (lf 50033081294923) (lf 50033081294923)) (node (lf 128108608413863) (lf 9150485886046581620800) (lf 128108608413863) (lf 128108608413863)) (node (lf 3342703) (lf 6272586616372495335436) (lf 3342703) (lf 3342703)))) (node (node (node (lf 1269899) (lf 119855827861544) (lf 108861718052886) (lf 1269899)) (node (lf 35737416605737) (lf 8412697165899917639704) (lf 35737416605737) (lf 35737416605737)) (node (lf 132505178595529) (lf 1035944469373550636) (lf 132505178595529) (lf 132505178595529)) (node (lf 132507191877809) (lf 9150666034429723279432) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 46730922074131) (lf 1008908580441292858) (lf 104465416306736) (lf 46730922074131)) (node (lf 11732412989545260630046) (lf 7379562406379015110684) (lf 11732412989545260630046) (lf 11732412989545260630046)) (node (lf 1558297154224275482) (lf 7822338321638029361206) (lf 1558297154224275482) (lf 1558297154224275482)) (node (lf 3326223) (lf 8634103164865969160278) (lf 3326223) (lf 3326223))) (node (node (lf 2214830101) (lf 1080981567642140758) (lf 2214830101) (lf 2214830101)) (node (lf 7822338331541218279556) (lf 1026920777309929512) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 123709823778976) (lf 8043699252721969889338) (lf 123709823778976) (lf 123709823778976)) (node (lf 3490125) (lf 6493974564656153624584) (lf 3490125) (lf 3490125))) (node (node (lf 11476983971) (lf 1080947480969183256) (lf 11476983971) (lf 11476983971)) (node (lf 1679437) (lf 1080990361923141672) (lf 1679437) (lf 1679437)) (node (lf 136904835899593) (lf 8855392024062220468288) (lf 136904835899593) (lf 136904835899593)) (node (lf 3408249) (lf 7305703363693911605260) (lf 3408249) (lf 3408249)))))))
set_option maxRecDepth 524288 in
private def p36023 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x204124424181020902121c081048509160408244a2fb02048be42478102091a1d4c0570751049e0298126825b014c096412f80a604ba035c05100d501c60288070813301f404c409780fa025a04ec07d013904ae029812a8253014c094406d80a201b28b6c07f22d905a603f816882cf01fc0b3416d80fe05b21d5c05707550eb602b83ac874f015c1d351a3867a468a8c9c03d2325089e02a8226a52309dc922528f8e460722946c63b0d7d4a2e02981a9028a049a933d26700b949ae2d1802a8e7303349358738a513033439c519b885646323a9c6bf0c760822387c57323350bfe387875305fd0ebe02b83aea443194436447538f461d4a3bcc7550ef146de01e91b68e2f202c38b46f384aa031c910824d0de54a1e0778133022d4a1603f81b324f94a0e0fc8208a5030e8c278517f810245fa93fc051007a01b237dc4590bd9028637d80a0a32f00f48cb527d81d249ee22780bea4f303740c952778ec61b8a3bac765101a1dd291fc08104ca02fa1fcc08307f148f6050923d02310ff604183fc8237067c03b811a84330a9410c411b81e60a9408d52238872012419883b707311bfe37f80a08deb1bd405047f1a446086a396c80f0fe21a7a379c0890de61cb2917c68705311cfe373873e8fcf04dc065822904aa0862374c0b901661f9a10cc0490dd21e8c39682190012001491746e980921ba4387923e8ea31f6c3a852758d0e0a5a91bc70b0e311b4600680a1246e1b4239dc7a30e7549ce33e91908ed71d543b552718cfa0a6237bc6f7014149be1358688a4db00c402480cb02e6017c935c703020949a61b09182a4cf48940e4523b83f248ea932c6e70ddd08de16a8236a4c712b429c84fea4a3015492852619e2a0f84754525f80f208da92ec22b0e6a201292dc73b0de71e8c379472780fa036c393525983ca15fa92bc267043d1cd63f48734a4ab0b1450a5253894e483236fc6df0f11494613387e68f33203c3cc524f8c7e179a926c3c50935200640188008dfb1bf40504783901e1e0a925c46f1b0d49260f08326a48f009400982088e071c0c40686e4a48b114405f524180a606d41598126a44b1c8c373c7fb0dcd1ce602682290e71046e02580a1247a046a39cc03100b91bb640686ec8e531a7c91287b48e4f010404b46db80f201340fb924104721ca436bc80d0e711b3e3b580a10db61bfa003c7270e5a1b3c36b86e30ed2001a37cc6f90141001e0038060a48702841cc86f90ecf1fec3b3524183ee086a91fc05d0006045a386c70d01411c2e3fd870aa47b1c2c3fd86f88e1b1bec3868116800f001c1cc470790161c1a90fc0a1243e1b8a91dc27300aa0ac410f471b8fb61c6a91cc19d022d01a602880688ec7202c3b15237901a1bda38fc71f039548d606892338392028490f871e82d701fc0b55231814e0a4a917c11700ba48b6383880b0dc548ae0e49229820a1c84913c80d0e05489640887eea343020c8d047cd901e1f32911c72d01421b5c37e416f80fe05ba910c1f7043105be07b816ea43f202c37a521d80aa09cc3f3c1f9043d01be028806e8dbb1b743f343cb807e0f2a90dc07f02dd486632b86c4a42f11c48e2521586d21d2629784d08dc31b843a4420184021a8a8e7c533239d484e0889211842641a2907c5f90d75483626486b78f121adc36fc6df100d482e0e08568a4131a9435952078d560e4426f5205a34a00aa901c569094a48063d58785099147fe1448caea3fb07ec8fdc041041147e625884d28e8720443a151f7842643a28fac40122b147ce25891f18a62134a8f7c5250d7d47b608882aa8fe71fcc34f51eb891a1a323c2c8030f0947a62a891d6a3cf016c7b8474b8f3e1ec43a551e58f021e5e4088796a3c717d435d51e181ca0a4a8efc6010d75477627f869f0f36200c3f951db89be47663c0878d90221e328ead1d50d45475e148828f017d475601280270b4d474e299809303be063a8e8c20304e2090a8e7c1dd0126063a8e6c6af022213828e5c26f048147261368242a38f18d429283ef085d471635985670943200440187aa892f125c05584a0a387129426351c18026009c1bf51bf83f60b8a8dec2df05c646ee04081fb04de090a8dcc30505bd46de02880e100d1463e19e918ea36b020c229833d07f946ce05380ab09e215828d8c459036e13ac2b051af815602ec0f551ad89e24662386c7db0e1946ae1d491a98bae1a8a8d3c0b1016e00aa8d2c1fd0d45468e02b8453074d468622a83fca33f18e4657519d8d4213ba8cdc44f233306b42b0519781be01440a4806883e7029405981ee83db07cc05381eca32b113c24f519380a20384036519181ca0c9414c518f8106114c1fa518d8aea1afa8c5c56f0d7d46260d681eb0ae21afa8c2c083066e46128c3c44d00ae0f0419a83a88797014407183cb00d94616208844b07e9460e10382050055460629986bea2ff09c4122517d83fe09028bdc3e10c2d1ad635a85ad22f31ffc3dbc80f0f6d45de29586bea2eb0f84281517381f606328b8c47d092202fa8b7c6a70d6d45b607d8168a2d71a842f485e504ea087a8b4c6a90d6d459e8b382e705de2bea8b3cb1105d6358a8b2cdff22c70bb4641516185de0bc4626515f96220bb4568515d896a12dc015515b850a19ca113c1ff04da089a8acc539095a13f28abc2130455455623584711d4d) (ReplayFast.packedGroup 6 0x15344c28979095a14123eac2770ccd1e8616c898f0a0e1d344c285470f42146c36386c304ee1f540d8827705b2263c40e807300f601d403c865f017e1afc30e8ffd01ba4c3c2bd47a185b2263c2a387a092bb18cc35f49498cce09dc36347d58cce1f4e22885768f431b1c361827708ae199c30d86be8e9b0b644c7850700ee01ec98885010a0625ac29b84a3095a25e42768577230e1342283c07700f614842948985262225aa16cd31d0d7e01dc03d80790a0e1f543e9874d0f3e1e844c285010a064c4429b869d12d61b1c29882f510ca0b6417793288f43149c99b45079292269c03b807b00f2185c30c863f0b021a6c36186c50a6e0bd428389850a021e843a682d9120a0c1449782ed1175141e28386a292934c7435f931d00ee01ec03a899910ca14c42938533267225ac4c2895d13564c44328879d0efa102c206846108d20d5c4a44999a66a0bbc49749498d1225242fe8998a66b4cd448283050d8a19444d59339266f4cdc432533980ee01ec29885270a6625ac4c2895d26224cac3be879ca66f0bc445d533585d222ea98ed31d135618c445d82e905da24144979333860a4cc636282dd265f09c4996c1fb04854c7698e9324a65701ec03a931aa64b01ec03c9325133218cc45d89a70c2e18fc36282e905da4ca64828305125d4c9699289a7264f22ec17482ed120a24bc18286c50c3a0b72992c07b00f24c4a98ec66900f601d43e9877f263a18d445d82e905da24144979323860a1b1c36282dd04e2117433353218d664c7e40087cea63b257498dc46f08154c6693193178f36238640086b28e9701dc03d80790d861b1429b85470a9a0bd41838305130a25e44708905095a0a7416c874b0a094c562278495017d4c4e2c28618a623129c281530f80fa036405f530d8a4a1472985c5d10f8e1d02984c1c90e420222960c0e725811d963768764a4ef0e6493b8048a4f706b4073927aa60f167431353058a5a064a981d10326030ed488052ff84d20c7c91752fd84d619fc2288666a5f701fc2a88547017e00640b452f9835e03dc0b352f78a2245b297ac129057604ba979c1a3054a045a978c4b90a42151428b408d819200dc203808ca55f18cc95752ef82ce05ac07d8516a4d70a5c05e849a8b4b169493545e18bc21a8a976c67f05314bae2d386a2a5d314c435f52e78a66026a972c54d0aed0d061a0833f0d454b8e19d837e8313062435f52e1889a0ea296fc7c50f3613f296ec6590d854b6e02b80bea45f03a491752d988b20eba96bc57303e14b562a686c6a5a706dc09352d18c6a18b2967c63523014b3632f86c2a597165c2e052c98c6218ae328862aa58f10a435f52c58d0a1afa961c0bd09314b062b981eea57f06e418b52bd8a5e1afa401c6390d7d1c660aa88030e314aee13481b924f94ae631c9180a56f12c490a52b586560e5a959c653017d4a460da805325211c863768720a5630cec1c152af8b2e18b2383c70702091fde068817d006a1fda956c7970f4e159a955c52f09a51fde12687f6a55311341d352a7889a12623f3c0d90fcd4a9634086bea5470cd41bf52a180520e0294fd1a504111c1e38387008e3f1bd438f5229a452072a94ec335075d4a6e22d833507514a6601e8068a52f0c5c13b86c28fe30acc3f8529586560e62943c44d075d49b62478690a357116c05f519b890a1a428b0c33507860e0a8afc6350d7d204631d9180901f16f41c147938f261d3a406c79709f91c5e07981950dde1bac378870b0e2e1c9408b815503920a841668319062d202e04486ef10071c1408247fb866a0e023fcc0dd084e026a3fbc08924b608e23fac0e703d51fce29581ee86770cec19c86a28fe304b417187ef862e09dc3f4c54d0d851d4607384988e570d4426342fd8e561d4417e47e7893e466c24d46f380ea1bca3efc04d0fe11f7602b91aa800f013c003423780f208da08dc26102351f6e078926c8db7065c943425b832e1f9a030c25b0db50126024806080bb012402e405f8092017a0aac07702a9023603a808c847301e411c4399809e0e62044c07501110f9e03d83e6872f013c1cb439b809e0e6a10ec04d0439086e026821a8233012c08c41178096045a1f2c07b07c9022e03a808a811f01d404747d7a2c2457a3e2c8030fe51ee640187c48f1f200c3c7476f90061dba3a3c8030e8d1cce40187328e27200c38947b190061ee23bdc80f0ef51b4e3fd86d28e0b1fec38246f590161bd2366c80b0d991d7640587d68eb71d743ad474d8eba1d3239bc75d0e6d1c563ae87148f5f1ec43d7479f8f621e7a3c9c7b10f251e263d887888eff1ec43bf47738f621dca3e8c7e90fa11f1e3f487c68efb1fa43be47718fd21dc23ddc7e90f751b6640886d88f9720443e547c190221f023aac7550fbd1e963aa87a48f471e8c3ee429f8fb60a7a392c7db0e490bce40682f28ec320343b0469f8ff21a7a3a7c7f70d3d1d063fa869e8db31fbc34f42f38e9e0bca14fc741053d003636c800c8dab1b5400646d38da60032366c6cd0019499e0248195019a04e4114803102e6499a91cc0f3009648e2949c0d7007601a292bc05524ad474604091d0a39302048e451cb8102472a8cfc63b233d0fd604183f4813f01f404f409b80fa026a10fc055043d0fde04183f687f7020c1fd422380aa088a110c0550441089602a82248493)) (q (ReplayFast.packedGroup 6 0x796029805103ca052a9fbc9e9010e26ea9fac7ff0f6e16aa8eec29d029e47729f9c5850b163aa29f8c6c50cea1aea9f7c6570d854fb625886a2a50f0f5c94383daa7d712d41c053e986aa4dda9f3c52d0af54f9618386c6a7c70d4c2d553e183564d829efc355264d4f7635e818ca0f7165483d53db8b0616ac204877f8efe1ef299ac5c1008a4cd29ecc6410b16184a9ebc36106e600aa9eac043013d4f4e3df873704554f462d693cf8f621f929e6c36f07ad4f2e3c0878d09c14f26080934ca0f717cc2e04fd98cce1b0a7ead07b1fb210047ea507b8806101483d53ab8cf6127a84ac4830afd400e29b863f0d9118ae318862a9fa70d5c2d54fc786ae3f163a788c98f12131a461c6370d7d22ce1f09158915f0d5c26348a98ffe1ae2452c59d0cba18ba44bc63f112b0bd43624851858e23244288897112a0bac4254895912a1aa447d93c1116622a435987ff100e1e0c3cc87af275606ec190856d202e020c03e85330a4e425445288af1186129c8ba84c7059e400a47fc63f0d8923de7e28fc705aa3f4a479c585119b1aa435a4897912e214616388c9204602bc01082e9119a087c42888fb11fe45a49e087ff11e623da9e0c07d00fe14c40c848fb80fa01fc9e048f38f06020c03e807f22d2201c3d7935d11f6129c263818b032206ec19085330ada23cc200840720063f5c1528ff8a6bb01f403f935c90a30bc44284fed8a423fb29e3c52923f14f1632586fd8f461bf27e9c07d00fe3f4c7e3502d82224086080901a9fdb020c03f85470a353f1604090211f8a05d40bc902c9f8b408403e80811f8a05cc7f653c3829e424a9e0c52d03c2063a9dfc569277b14dc363509581060044040802121294eee1f08612a7730f8427e53b78a72422a8f6d045054a40ea485c6af23d92326464890aa3b31abc088810109c2476426448c985d2232282bc4a70991405e03e807f03213f7625691749fa73f74152901720ae05f47e953a78a6e13fa848c5fb0d75407e2ea86a29fbb01f403f9091203e05f47ee50938426428a810c07d010201fc7ef909302fa4082811d023274e0bac174884aa76b4da435953a5810601fc9d2462b810602043155095a55e0822817c5850b593f8640086b89f8f01f403f8fc71fc13fbe17a86c69f8f3f1c81781791fdd3f867f09094a7670a7435482ab0d661b8440453b18a9a15e29d7c08300fe12e428e53a7803e4e9a9d6c07d00fe14b40ed818ea75701f403f818aa047007c8118851274f01f403f928b03153f9e0be81731fcd4e8e328868ca047007c0568127028a04bc05782c5062e23c49d381c327453f86811817d1fc13f1e0b981751f8d4e9e03e93a7206e4ea60bc8ff6a74f01fc84e53a58972155428f53a3a5aa23fa9d0c26d03fe08829cfc04301354e765ec8bc106a62ee29cdc4590fb94e6610186a2a72f1a8c10182e2a72b456429c93938f321ea42b4539183f208829c7c0e909394e3606380d11e894e2e274833f075d400e200840720054e260729387835602fa9c2c45b07594e0e132938183f609029bfc0df25314df62c286b4a6f716c49bcd1790d654dae029936a925f12e449753778b0a16ba9bac04525614dce9b080bf26e301fc1714fc9880610047e453698cde4d9636e8804a5b74da49b281ab03e207a429682e300fe057494592daa6df18bc31a83f4a6db1de400652db861e1534361857709e6114496d5369835607c40f4852d01021534361857725224da49b5c05709e54da60d581f126c2153427982af88b61b0a153c2a70d2e0aba92dc24d24b54d9e1dc907ca46f03c409a9236a4b7022492d925ea6cb06ac18b87ef015207c2079c19d01e605529b1c26905254d86040826f017d4d7e139821ea6bb149c0c8535b88564cda9acc54d09dd48f6025923ca46f06740aa923702310bf6022802a84bb167c351421d84ba07dc15282fd04394d5e0d780f7025d4d5622c83aca6a70b6c8e5429b81b6026a14ac29b01520a529a8c30105b94d3e2c185aca69b1294264534b8f821ed29a4c5830f6e16b29a3c52d0af14d1629486bea68714a426853418972146290ac4b324294cfe31886bea67b11ac895533b8f621f3a1c3c6370d210df61be8017070d4ce636e8672a66f037404d5335866e0dfa994c5230966134a993c7830f6e16ac34c84c6a64b12cc26b531d8bfa17028c3c37509ad3fae1b789ab896213524d3c36f09b12666247857e86731a842e0804506720dfa4c7c5970c4d261629283ef0a2d25e6293892f82c21462432c4a10d6520763ff86b28f43166c2cc802a8e9b12cc28b474b8d261aca282c63f0d850b6629086be80e70b6435f80730f3a1f4499242d98a0a0b644c7852d10ca0b644c782ef0e9624ba282c2d9131e141429693368a0b01cc3ce87d10c7e14144d393270d7d141e295915e8a0b01ec03c861680e701dc03d874d094601cc281898480e71e8416c898f0a0a1d3436186510cb2196c3638507103a01cc03b807b00ea01e425f84b909820ebc4bc89990a360fdc244857b03564c3c05f8feb1fca078c26e81291fa5266626086c30cb2196c36385150362241405f8167092a0b6c2bd930f1ff9241632d8659017e074c24a857a9177196c05f41d383be074c05f474d85b2263c28285070e9a261445d851905d20bc4482816110c925ae40091688a0b01dc03d85370a8e) (q (ReplayFast.packedGroup 6 0x21048a085bd2245461e258852f230d3dce42290d51086195c7b950d58b0616ba7b9c05700aa17b42c085aa9e870fbc313498788c612ae02880571f5d118e231847102260edc1d98f43136a1ae43ff88070f061ebc86a927712de470c26684c70ad212ac25484a7130e3dcc09993c510893dce4be805300a215547b953c582620ec40cb81190e221dac1cd85c30c1549de86a811308e23d0c234896307660edc1d880511f560dd430650d5876e43460288fbe9e870edc0288f431f7d3d4e00e800f0c7218dc1c04f4387660edc0288f431f553d4619883e49e8b02cc00c918102d13d0e00e800f0762203c1d890d1016e02cc89f83931e86158210bc05500a23e540238fc1042e098c9e24f438a461afa7a0cf431ea63d040ba8f509e873d0c7a281791ef13d0e0be81731e85434600e800f0c7216e41c050c58c7218c41fb496992d2236a005c6af094a4f2c26540058016001493b49af8c7218d44d7508b8c6e17023b0c03300be0d743b086e492d311c447542c1858221ea40bc6e30ec60e5a1cac7650115044e163908b0592044c23080b50166029402b805300a207c415e8817104621bc43b8395283e0f64300905d21a20a6444582a5217e19ac86286c121a9205e15e80b3059202940f889692116014c35d94151062506440b5415816a029402986010bf20a64a0a8395045241c409b90bea82b029405a829900aa20bca0a9423108925a684582c9016a02cc052805500a23e5435d82c703e23e14a0c86010bf20a647ce82bd282a506c4b4941ea1170b2408982c7057a02cc05281f100aa014c02894291ee23e547c2908b284d50a602b8055076e50a48709427a84e478ca0a513f80ae01447de83b7227d50a602b8053076e41fc09b90caa84f20f42388844a8470a2486c49a98bf20f624b4c9a9051224b2089c2c90225085e02b80511f82172c7d74113858e044c4b48055057a508c10b90e921de20bc02a8823016a48bc86c827f1049085e41180b5014a505411491e30532444410b910aa847209c02b805500a601447b88fb71f2a0a94a0a8fa3042e1b042f5496981660b1c05281f100a601444b48f711f0a422e0998f5c92d302cc05281f100a625a409b8139203525a60298817a0ba04d481b439580aa014c0288f9520d204dc85a439380ae014c25884f0858325a410988d4842f02dc05291e30bf2127a089c2c700a6422c8a58fb90166029408981f121a204dc02a90ed016a509c411411380ae44fc02a90ed00a6422c8a582c11f7202d402382c3284e205c43781150226508c36186bb25da17e41e4910f110e44bc12a80cd042e0e541c980330da1508e02b913f0582508c8f188770722221aa13c22922a248bc887542591b626341098880a82b208ca0a8826a4e314bc8af4fb980a23ef2160c05521da014c02b84f310fa1b1c1608fb90d761b0c05a80a5045249c48874fb980a6015c279831f10fa3e7e114910e85831aec36386c300a6015c27980511f72086c33d92ff0bf225f47cf887d12ee0a2410989230582235aa11c0b7014a127c8a55421816e029424f86390931506ea0d8213283f22040e38872a83b149c0b0818ca837236c0e388cea03b04dc09c901ca833250441881c7121d431e15290c6a82f015c02a86570bd550561098842a827108c35f54118d7e14c4299837ea5db02d405292ec8de31bc47c3540f860a0c9aa06c5270d7d502e02a8053061a0adaa04c84310620e4441c5407904621f4088886ea77708a441153ab80ae015492dc5950bd1086e05b80a52755001e003821a9a8f0b7c124497f8a4e064a3efc03b01ae01aa39ec017003a008c014915d09a91cee22d83a88e3b167431746f1a18208a485b4237866e0fd20aac51124350226100821e80130b54126808902aa000c004872e81131c7438d873b0de208dc00280888e5f094c92d46fd86420b72324c4bb050f0d14351428181ae01b211cc04f0b96018603d861103ee08e43ef821b00c21cbc14387550c9108e614082390e7a1b5c3aa86f705161922140c28305021bf432449378d5225fc96a854d126e351c9dd93fb9ac64fe61768c36a77725fc35492d5126e15346a3830d22cf33a41768c1e9a8f4f941828cd2926f25fc96a86a9059a0bac49b852d15ce0c1c8b3493785d60b9c49b82e9059a25fc2a687e925aa1a9435493bb189a09dc9f2830b1a8e23ac3319406a7770b9c4bf92d50d524eec68683071bdd4eee354897f25aa0b9c9e393f905d624dc3f482770a9a1a9434a869327761f3c3c2857903564ff439593faa7fb15dc9b59170926f24dc47d8868a7f733ec1838ddca7f334741838dfea7771fa431f854d27f24fec9f293bb27f9501e2958317017e50160f3848b0af5500e0738578a7ff037498253fd9a8e19746a54f0b88ae187c1a283f692ff1a9c3548d2b12fe3bc42a386c727ca0c347858e0a92ff1a9c3548d2b27fa382c4bf830d1e170b9c6cf4e9783a64f9a4bfc6a70d2a1aa435293fd1c163c1c36386c50aa6154431f86650cba0b9c6cf8f0b09ee25fc4be82dd05be08cc0a693ff1d2e45d48bd94018fa21e729ffc243017e00940b481d301264c129fec2b91a554fee96a87e90c7e38bc674865d061a38cc6b18615046a31329fcc7e90c7e4b549fd83071c5e385c32e92f127f238ca9fdc7e90c7e351c699865d25e2352c9fcc3dd0c25) (ReplayFast.packedGroup 6 0x7c423980470e1a06944c382bb11b511ce02a80511f2a02d412a82631f3a49cc7e0446d80a211cc23680c912aa3d3c3f986e68e23014405980a50a8607bc38580551f2a011c17a8261054a068c4b4870d08e611b440a89548e1701d403b8f4f03063dea2a1c05500a23e54023832506423e747d1825501aa0a940d1870d10260afc40c44458dde0d2c87a83b1088a150c162870a8a870d2c05290f50dde11141d880b709321fcc7f244ab8f5e1d62222c0ef016602940288019001e158c2b9936b1f7a069422284dd095620e438881db0f4a216c2a184f702d23dec0bc84f91e9e3ed420b80988ddf01441a590f5076202cc052813102663e143778fab07663edc7df89af03e207a42ba857309b24dac7de84dd12ce0d441aa8953102225d24d7c70b201a4632385c0b70166029424c9421289d1bbe02890f502663e1409880551f2a0ec405980a5003a003c3778fb70e1607ac0f883211f460a94a088969876201540298f53056e25a2385c34b076243d402881331f0a1bbc868801d001e006ca1e86bf0b721d4c1c046efa8864634a2180b7014a1baea098498842b00d403a80ef032e022c06286ef0dd61c2c36986f5042a045a40dd443016e029421384990dcb50f435f44ab834a137408c434b869612ac02b89af2206206c87a86e50955041e052801d001e02641bf8171020d1b9602b86e522811c8e00e800f08224614994837e8dcb1c8c077813500620ec4a168109a5121b94913880f098a042240dc05722820d2c25580571e8a26bc02b83b1016e02d4052801b26063fcc2ba84d9200a5154340849b0c7618d4121881b116a229c1aa91229037015c40d900aa01b0b1ca195005a31a3fce4d783b128423fcc1908057076202dc05980a50d7e463424c853303d604c498180cd00ae0154029907f21c2446c10cc22904aa08627f9c3b1016e02948c68815093126be4d780b528b23fca7ffd125077244f24d7c057135e450419280b5245e0ec402b801d001e4f2c7a2d123077244ea4d7c325102b1afc3f9c0b3014a14cc3f9434b8956015c1a58815217626bc02b805320b6015485880b5014a0a4c16282b9063e209c15290c2902b12ac1a5805700aa42c411489af00a2014c0a58822820f1314083434b8696118c255945f21ea04e406580310e4603bc0cb922888c7158c231472380ae014c83f434b8696015c89d47178a620dfa373c42d0d7d1b6e9448255243d0d2e1a5819700a6015c0cd9081032a416425590f50272014436d918b0ade517c0a594550326207a36dc05300ae0ec405b80a50932508424f90831e8a4a921a5c4ab21ea04e40658031076202dc05980a500ae00643918499093e0ffca1692c724ca14bc2998525084605a44ce881510b21c5c1a586db0dde022c80686871ffe08a442446db8272032c018805700a6011c373805d25121b6c841868720dd1b6e38580ef0db608343694717816a02cc02b8053200a41dc852808b01de1c5c37791150e164bca932c3ff00ae4a94962813900624034882808b24ca4a22963c0b7014a0ec4a1092c709311c8e25590f528c21c8ca3186e700ae01548708139251250ec05a80a500ae122421382972605518e25590f50272014c028930528be052c40f54618ac612ac87a81390196072ca2fd0f528be05f402b900aa8bf05c4052800f012d118e2b28462811705f4062808aa87b007400785292879517632e85eca8b712c426b54598d064642a2bc07504aa031c37f5455885650eaa29c05700aa17a2a28d3650cd9513e8c081eaa86702dc05286812865513640286b8a82b505435f541f8cfa3eca36fc6df0d714f1602b80530d4213d287ad3c507620074007941f0a5614a41bf90f4a8531b7c263541fa83e4f141d880b7014a126421190f580ae01447ae904d076a412a40dc24d21e9000e2228047034a137440d80cd0452095437a923d0dc6000c02e53c580a23d74a0f83b1278a0ed4a22904aa83f015ca0f942920994346a2490d0a8970ed48985449876e4532a23c0b5014a49d489854458d7e510e05b80a5084a3d4c24d5441884a1afaa1fc91f050a25ba10cc1a3043150f6295837ea877003c99b54398cba1b127d9c0b5014a0a627a6cfb3080a3d32a1bc16105bd50d600e800f070618ec1bf5433893618ec3065431803a003c1c1928d06fd50be1c8839312e550ae1da83b7076202dc0528055226244ac86f849f0d0e50ac980542d80ae0154870542b84522202a14c3b720a1509e35994238db21ff2a0fc0511eb9506e0dd814aa8331a842785415816a02943418296a26744ac10d9132a1330ec405b80a5229a505c24f4ff380ae45027f2d4210d7d3dce29791f8901f0074007880e933b267484c81791fe526760be81731fc9118e7b980b70166261c89f8561076211c4234846300ae45041dc9123282a14940899419133a1afaa0cc0b7016615842928962a82b007400793cb8b7a0e024b1c6bf0c7618dc4b14f739ee6261c231805700a64f2c09a907ea797118c9e2c057209949de09b901a935f015c029905b026a40ca4cec639135e26d44ce91ad8b0a4fd435c4f73930e0ee423183b100ae00740078f73235a49dc1c19122a35b02dc02b805300a212c489f814b265246b293bd2770772015c891527780ae16f48a04f458a4a3d127b9c3b908c611c40898057108e1ae43ff87b71ee6)))) (q (q (ReplayFast.packedGroup 6 0x6cc0aa428180760a027f9c1b325ed3fa631091d09fcb09b48be4fb982c2146a7a9c45d1e8b09c405f4eb588de159a4d7c1e127cd150e0b08542930f17c435d496983f2087a4b3c7b10b59258e349861892a70c14362481b860e1b1240cc26704491cc6116934f0f6e1cc240ac013004e0e0c7b9838090270c940f7480f83f2088a3d2c34125c11d669b786288e7319cc9b286b8800b0334002472586424b6a003c0dd0139001600280068e4712e42aa84ec8e3715549a0471786ae4dda388c4a509c5085610a93a921391c3629484d28e172a54531835714dd1c261db8ffe8e073efca2491408ddf0d5c1aa8bb68dd73b941ab8eb48dcf16c4372d3cf0cdd055607d81548db72b0456583571585192e2de856b83f608222a1c4b30a3111ce2d0802a88db176c39d446383fe4722222c0fb0a2a486a1f6c0f724810e3631a85a307da189a085c381070a0ec4262805f0e06042a1c5c07100de02ac00b83a686971a942c18261a7ea1aca10dc0a5001e4b9c04b4001816e029402983b10696000410d83b5076e41f484494430dd600041a590f50762014c10d83b520fa01441db908910363f6c130814b20ba05f409c9305103d09861d8821b00a60edc84483b520fa510c8c6421b80a601447b842178a66064a0e5c63b22ed045e25384c6808f129c0234109818a4c22083c4292549011e3c184c68007130c3514001a1ea03bc1a583b100aa014c028800100620ed41db8135020e000c86890e9225650f4023814b0e16042488540478762041c1a58001076e0ed4001912b287a434487a80b50afe011c373910a808f015487481352775000e08390f5000204d41a5805300a2000c0a581170396011c2a68838808f43d400081350696014402980030296204c1da8055008e0e3410b90df288e432498080cb032e1b6a10bc34b020e43d4000813500a2014c001814b022e072c1d89443231508560be81731fd1072e1d8834b076a44bca2186e4822f14dc26e936b1071000e08b81070ae64dac87a8001026a0d2c1da805521be44bca2380032601045e083857507625112083d0f5000204d41a58107022e14dc26e936b014220e208bc34b020e0ec400083b521ea04d41db803101de02cc052805500a6014408988470296045c86890e9225608540f781cb02e2505439c910a842b01548748325221608a444741cb8166029400e800f03de1fcc38b411782260ec41da80b7014a1264a1086bf00aa1fcc2118321057e437c88b82a511dd041e1d8834b000202dc05281170932127c083942b08464a941a5810700020ec405b80a5022e1264a158423093e19a41ff83b7003a003c84c898d285e258c1c14107876202dc052811709320ffc1a5800121ea04d41db8055008e1ae440387af020e512c87787231036451c80a843f066208542b64107816e02941d88117093e19a487a8001026a0d2c1db83b500aa1a1c083930121be44cc9448255088e172c371875d0c95041e1a580010d72201c3d783b1016e029408b849907fe43d409a83b701660154023881b0846203c99491f90ac2041c1c584dd071a43b480982150ad5045e000834b076e0ed41d890d12256045c1c9880e822f0d2c00083b7076a44ac86883b1016e02cc08384dd22961584994880e820f43d4000813506960edc029805112e620e435c814b100e06ec079c7af0ad903562a684f281430b244c04001a1ea03bc1a583b100a6014437780011f0a052c0cb80a108760e3421f8fb7107204647da83930e121c8c41a86ed1f560d4401c88330116105c7a740a18dde014487a80530002052c4098f8500aa3e541a583b101aa0a947d180f301423efa079c05100a6052c7c2834b07623edc1d984631f5620f4a1e857e8143065c02a80511f2a03bc05b80a5008e4bfc7ce825501a2028491e872509ba3ee4079849f043619a410b40f3816a02cc05280510ac6072c0b8817325f63dea06ac813032e014407780b5014a011c06a870d01a603447db8f9d24ea3efa06ac05500a23e5412a826104c63e747d18fc1063e4bb4a0f90d080031bbc1a590f50762014422290d11f6e0ecc21d8fab08e603cca1e846d01aa00040d185431f4500060778051008e045c386870900ea01ec00092271e9e3ed420e810681ab014405a80d50dce3e722a1c54301e601442228fb7016600640d2819d227e3deca0585472435150e23683b100a20d2c2228fb707663eac079943d0dde10ec05a80b3014a209c40c81db0e2215dc97d8f9d0d823dec0ce854288db0ec4028834b088a3edc1d98fab01e650f421d80551f2a02d405980a5054a3e8c2bb86c108da4bec7bd80770e2206742a18f9c8e230ec4028834b088a3edc1d98fab01e650f4868870b816a1b9ea2c86be8a8701447e080d50cd6085a236c6ef00a211147db834b00aa3e541528fa301e60ec41d98fab287a15dc2a686c100ae076ca0486bf0bda50d408ac6a109a503ce1a5844521a211cc87a80ef0dde01447db843b0a860ecc7d580b7016a02cc052804703de05c438587111f4611b437382a1062e0b3408a80a1247a1c6c26d84dd1f7203cc8cc81611ef50456059805121ea03bc377834b088a3edc21d83b31f56150c37380a503de0ec40d2819d022a261c7bd8973030a47cca1846e78696111486880511f6e0ecc7d590f501de1bbc21d854308da02cc05281ef0e16) (ReplayFast.packedGroup 6 0x1b52a9ac001129954ce75994e11cf14d969b28672aa630534a6a552f8d4612f425d9182aa5b31a41768de4aa570a141418ba8aa5332741768e16aa4f38841768ca6a55b4ab427e55259c6e0bb465e52699276081c2cd91bd24d24c72a91c45507f149a60ae9268aa430a0c339551f89461a8aa8ec6b90e721ffc40287830e6a045c1dc8230aa3712ec351551988de545e1418738aa2b37d41768c78aa27081c49d84c7069217049c6859aaa23387c1768ca4aa1f1e5c27f550d8c6e0ce435185992305542e70182ed190d527e237949eaa131e6c3c28116aa0f1ebc3f5550588de11a46ee550385122d92a80c46f08d2395a7f7c5371fdd53fe0218190a9fb12b429c91cca9f70f848ba85010d32529629b944285870c34a42948d285a1b141618fe9294953e63e087e0a9eb0a14a7a54f783f217a2a7ac283175553ce22a83f6a9e30d448e154ef8b2a53a298ec637263953b632c847f0d1153ae13a821e8d9b1b343af835c92c70f848ba879b0f3a23843e88962a9d30e8c2f254e7a77a13faa72c5370d85102e3bd87cd0816093c30c54e1894e5382a71c4a7181a3074a70c35108d20f84263877d88121df43c354df8d521ade35b8116a9bb0d4408b42bfa92205640ae82bea9b7129c27f493f9d4e24fc78991751e5553660c6819101b2026a9a8c4a722e90afe9a88463290a4f9440d82bf297e15742738271222e199aa5fc30d285a1b1432c8fe90ac2529627386a2a853374c1a88de4a22f1654351459b8b361664a64492f8aaa24ba34ed4290d711a5e34e8697222d508ea1192089a331aa43528d18929746d4276493f9e26129c76c4831800220c249ed14d21a615948a8493b80fe0084a414543a936150c1bd836f06ce0dd42989017040a52fca6481bb000224ec4a58941127e47e41f093951279150e29884b30a86058428e84552949535e182923d0d8a1174a578560a9ab498c29c92aca9a70fe4a30c45528c153462c586410c291e9e2b387a70a01533ea5a82df299b06ac0c654cb8a6e48f2170c07f01020b82a64c02b298f0574a4154c5a9220574a48948502b204a2a61c0ab0ac1530664f9263192552fe80b8193031a4e7c0ae80a5005552f60ec819301ae052a9ecca4314824f6451f54bb8d6652e635486a719b9063e0f8818ea96f02f40558296a71346d41fc938909e952d60c6819101b207c2a59d17524c63a62a58c265048552be0d99492a95b09c43624d238d4e1aa46915485861a521415b54ab817a1582a54c63f0f9a45eaa53c2dd1fd21a8aa52c37529470cdc1fb54a18a724ab48ac549f88d23182a4ecc6905062f12a4dc53109b10c060ee8326857f0c0415b82bf025152660a69174a92f17a42f3949588b60e9aa49c1b905bd49d631d927485870b7416f846302b205741615491861a0b7aa47c233291b0c3416e478f8f361e3c8e6548b8f1e1e6aa44c12709e90b0e15b82c30251521e2d086a2a90b118c16e548385c60b7c1378242a90318e495e547f88d2159aa3ec6370b2a17bc2e0547b8a4612cc02284d6a8f312b463b54778c7e09ec3465475a6f24dda464c8c926ed51ce252947186aa4fa4464c8c90f791e8e2528ef28ed31e8c3b4546f843e17b2a36c35706aa3912a35c355098d51a60228382a8cf0d5c993546581b2025aa31c48f0d1d518622b86c2a8bf08cc9895435a86a1ef2a2cc7cf0f621c5aa2bc3110d8d51563e087fca89f160c35286b4a4df49bc34845158a2a1a8aa25c0b903d151263c587150285511e088878b0e2a04f2a22c3a309d91dfe24285f70d111036206877f0b5d510e361863f0c2550f6020809ea8770d0c143409981ba0262a1ac789099950ce17a86c8a393112c8e4509988d24262a18c44b07ed50be1ab834aa85b0c34363542b867a114c1fb542187a200fc1ec541f894e12947765415894e4bfaa08c001128150260e181bf150d42968528b0aa7eb070c4e753db90ca15a29e5c52f06ee135a9ddc7cf27531ec49bb495180022542487c001121d4e36000894aa71302ec093536f88e219b29a3c487017d4cee25d802aa643073c05f5309868a0ff2980c4610cd94bfe2c586a5284d4bee2ca85eca5ef132c976c7890f79092622b827104914b9e1a283370b814b6e0a793108493092401483fca58f1a9499093d8a5831a84276527586d641ea939c1af01ee05a2932c0e7093d48f618286c6a45f18647f087ce8c9319241fe52298f9a1f8c336522781d20a6290fc02b23cb12f435151d9894e4c448f284c68f4f1e5c3d351d18202494a8e4c4570d19466e1d18722a2fb4d3c6d8514b8ada128625086b88b9f0e442e7513f8f8a1f3c30c51338bda179c2fc83a6a25f1184346511b890615da88bc6b7098d44560228436a1eb121c1b68436a1a312142fe836b07a9430e0d380bea1774cec2d650b186aa4dea852c1c114794276138868e90ab000442a50538d4e2382129d03720a21594829423984a608e2004c25700111bce02686f28e5f031c397509986a64f6a10ec1a30439420e0d992fa8fef094c3fb481381ca204a388c6a70e211c262308708a1030134a2b5077a8964502837c1db268d416e1349388a0b312948ec501381d249d2806c63923351f6e09c87da9f73149c7dc45438a46150a325c0450c95022e01a808aa00b03349c6492f8a4e24ba7ffc1ad2581263e319898e82ab)) (q (ReplayFast.packedGroup 6 0x166e5d388bf05da24c2205c20f0a861a5ca8a88ad0816150c63283e1190a46f40a6859b0bde17f435c8c7f18a61ffc2c584690f9a184c4b187a68b3724ec1038543114e166c31b9269266a451a205c543272a22b42a182ed1c020f8470985ef0bfa1ae46fd8dcf0ffe162c234840a9c2724ec103891f2a9122b62a18ba7114e224e176891e8d2f083c2a1889329c61a5c45682ed18d122b6107820712760bb44568c9f0b36384c2fe86b918ae1ffc1a887832a3e131a709c93b040e22b42cd820f0a8654ea34ec4a50d391a5e2a1820f1126538c103893b1c3224942cd954b0bde17f435c8e1328521ffc2c586a50d2e547c396554b8a8624ec49282072a93166ca9dc63724d2545e19c86a2aa1b0e448a054e3974e523e45688a385da2492449c20f237a05740a682071276224c848948f05da31d4451859b23061ae43ff879924c6546c633548fa37a05740a68207127637c448b859b23061ae43ff879924c6546c6f14d2b8b36083c31b85c106921a725d4c27f22ad2e9e2fd91bd02ba24ec934950c9127083c8de814d174e083c8de814d21224d443cd8801175249a4463940b22d2224a5d4d3510f362004a708c6322d224fca4794e2974f4d443cd880129c242441768ba724d2502c467916912712e9e35c8dde92c718fca72420fa666083a14fc46b2a2d083e14f9511053e150ca9e829f2a860a7ca9d8ba7041d0a7e999829e927f129c4b1429f841e0a7c15f893f189631c42378fe116e124fe1768ded2a322ec214fc20f053e24fca96846f1752310c7f08b6897530bb4a8c8ba8927f0a7c1078543127e34acaa3cc65272b0bb46f04d2b8a8611bc6958c3f16ca3f8614487389a570bb4a8c8ba4927f083c49f8ba71276081c451859b0d721ffc3cc91bd029a54bc9318c66974f46f40a693511fc21e6a49fc20f127e081c49d82ed122e166c5d38cd9057634aa5d3c93b040e245c2cd86a911c21e6c8de952f029a498c6f1493f87c2083c14f846f29424b1c176893b237a54640ae8baf174e21cc8c185952a350a7ea94854322ca24fc14f8c72927f083c1f0893f2a8e4e544ff55478576551c60f53959276081c462859b189a071c9ca952f192124fe49f820f05da290c15d8ce92a8f46f4354814d2a8b23843cd9350927f083c3588207127604c417689350b3624fc695d485298a1a8c273942c927f04c4165420f8a86083c69591b9060a0b1c0a682dd1e563c4c753893f04661e743e888ff22f534ae10795412a2234acaa1cc9505da383aaa0cca92a7f0bb47114d2ba9a634aaa9ecc7b05da37da695cd2b2a7731aca93c2ed1bcd34ae1f09527052a34ac6228b6b05120ca424b8c5908d6441a695c3e12a4e0a54a7a82ed1a560ec42358497220d34ae1948dd4841f083c1828d2b05b954ae2b086c89a57081430bd4ad0485083e10786170dab327c1768e188c2f54b4164861714720bb44fa4617aa5211bc30b8c431a562da230bc2c92a5211bc14a82072a560bb419486168ce303e409546179752125c03786171ba5083e10786d5060a0b1c6028f3f19763ae4141846f0d8a48f431f85370ce2541ea8385668dab1b54a9cccbb2a6f0bb471a46d5840e0b2436a82bea96732041768dfc8dab1b5423790bd98e23e6e1768dec8dab1b544fe82ed14811b5614a86d518962dc4695c1c7051215b43d687b30dba1d6c476c671112e0c7236ac2ed17620a0c1948bb1092e01bc6ed861780b63e6a15fccb905da38ca107c2071276150c10782bf058a46e4182814d05ba08cc23182c70c2e1b547468a6512ca343c253859b11da34ac35186c5247a09c422e84e50cce17cc2f44d2b9d3252cc29c878e91db29945e8849700de3924238805b1f6d1b568dc814d07c211bca6587a68c2f3aec1f086171dd650049a8461791fe185a107c543041e34ac4768c85187e3194a6982c907c227cc14a8b65038e0a2485e86d52a67039c0f880bb093923b6695854311da4ce416482ed146923b6695820f040e150c476933985da3802476d4d3052a0ca47238131092e01bc36a88ed1781391e1428283174934ae1078d2b1c8e54cc6278c7508de2dd48de8289267154ce16489f129c20ca44f74e479a56083c72395332a6b0bb46f8553388de0bb45da91bd05064ce60a6935126721e72723d4d306520a5416484971c8e0bb45194e47a9c21b541428a309a57083c103893b1a56391c63a88c707c211bc2cd94a12a5e324a723ce472a4b0bb45da4e47840e24ec14182ed052a37c449c83e108de166ca508e0d0d4612ec1fd91089a57081ca698d2b1c8e2d8ca70832916c1391e19482950262125c0378e4718a230f402d847105123e6a723d4e10daa0a2461d4d2b852a534c10383290262125c03788ed1a560bb45d14d2ba9c20bb45d048ed85061b541768dcd00b611c47cd46d587c211bc883420f8a86459410782c92a49083ea92820f18e653841948c60841f083c194c5ff0d750a7e1768dee841f261c14f820f14aa5384531429f977a53845e7420f840e01bc16184a72a66083c31f86c30d8a14dc1878225053e13f41f08e471a1a016c1098f94853f1e643d482ed0ace54146f7420f8b16083c3e7861305da0f846f7420f8586129c103893b059a1e1482b810301fe0814a9a859b29921a8c19484bb041e1aac3568d2a841f1ee43e285d1009a083c109829f11da) (q (ReplayFast.packedGroup 6 0x1dcc70a4477aac218e429986bb0bf246ac055847703e2554ca9d49f58592061c29989f4aaa3162c35686412a27084c2e8548b817a522aa87c6c5291f117436351b582b201fc2999347236a4dcaa45c30f0ac21b1a8d5c5611fb11e761b4949a890f54b449d82c9030e460431c82c3008e1e74aa3816102b2121c8d592b7220d46ae0a691ab06d229a468b8ecb0f1e3afa9d4d48b09c146aeaa8955b235611dc9078666890f0b0caa38159059205740938161029a1e74a96893b030e460431c8487256e1aec2fc8649116a545433386c30a6e044c9a380bf291e0d241e1937723661ed4251950e890f551c0ac8161029a1e74a96893b0592061c243836906920b2416195152a26557493193a90f3555761768c76890f121caa8c6c30ac211dc22c84552aa1121eaad91ab090e55749a385390225540e1769503063946d60498430916b15741cf84f28f3b54b449d82c9030e0b0c0239547029a05840ae8159024e1e748da955f116a54ecab0d55b0d8611542b048b5916a4d1aaafc3492aaa129426387810f2e498c51955559c0e0bb4645553ba3561b0c2b084592aa146d60a686bb146622d49a38649291e0d241e184f30a6e1dca324d1b50c92157427948b592560bb445a548f8a6646ac21886c3012614dc2ae8113017d1e76161954702b20b240ae812702c21314a96893b030e460431c80472a765554361879d2ab655748d5835f06da130c8d2948f00555576a479346aab7115ca1d83fca68f11dc9a3479d8c7e16140a6879d0a72121caad83dd23560d2425388c8aab74c44aacd4010c25121e23b8487017e22ac1768922a35714cc21880932aa2015c8d5479d894e13fc3ce87d10c260f7425384ff0f321ea426285330ee6159c1a484610862025410491a52aaf00a42615555830e460431c82c9127654b4aa3816102b20b0c0ae81272a7614cc2b080ab08ee116422a81f12aa2554e2168192aaa314cc218929307a554ee35d85f92a761aec29985370aba044c32480bf0126121c2188349078613c425188c8aa8f0b2484cd099030d54ee36184f32a630e7c333552d861e1b1413882dcaa130b2484cc533299d061e16381868ee75424a6d4187859242640c38772a7b337e49ec8e108ee7011c85e8a32830f42641648773030e54c46fe93d91c29061e3b990990592061ca969531a17a542aa96d46d1bb629046f68bb108d2016c99395218eda0efa3b9d099008e0b240c38773217a553ca8a53d98a4627d60b094ce8ee74264164818713ea1dca51cc2ed18ad27d651c835726ee1ef43d782ed27b251c423484a30ada159c0e3853712f227d29eccc57217b058429394ce947354b40b0948305c64e6425194712a411dce84c82c9030e42f41ab93770f7a1dcc3c487af27b251c423484cd094615b42b383bf0a6e04e44bc8a38a7b3374c0b085270e3623242528dd0a17b34aca965099808e061c84c93d9217a54c4176954f190154c61648ddb1bfa11a429891f3299e54c470453d9a7b242e485e545f81be01c28ecc1111915449e1f08357022e47643c3814d0fa2517c171509989ee534c0c380472a76553caa383e12132441e63e82ed1bf1426688391e3224e0bb4629909918fd449e6e790991bf5441e1be8497052a5404893910706a64e7472b82891b9d553e29884d92a93011419d8380aa775524a9d94e12a9b375caa5c2ed18b5552625394710f0a549aa9dcde905da31b2a93cdcd2a430bb46284187808e477c0c3551f8a7215a2a89ccdb146a37cc3c7c4ad0f1d53eea4182e3004a1f823c7c5390f1e498a9f9c5850b5a498c3cb87b4a2cb0d041d747e18052130c9cc41878c7a1afc2988527237a053416381872a8e5454a5993f30fc21aec2fc916508de19b433986411c8e31fa9f9c7970f9653ea0c3c63d0d7e0b1c2938187217a4fcc2cd550b85da326a9f9d0b927b332b4866c2ed1c4d42e61ab8ff7822e3e6e97685b0830f18f435f91bd058e0b0c0ae82c902b2049c29381872a5254b42378a3306ae1e1499384a3094a1ea4351950b0ace14dc8ce4a33992e0bb4708478586ae23220c3c6bb094e18f435f91bd0586185c16e921d058e05741648159024e061c0c2814d0a4e534c0b882cd0bf228cc8ba83e10f361e743d887850fa21c5c82b8f9b27b20bb44fc4f9ba10e04cc8664a33852a4fcc5198f9b0206544c0e390bf217242d47fb81f70e5d544e14a8c3d19b237bc5d18deb0506538e10990d88c2f0b6c0fd8616a4d309c41214a33a4d228ca7cdcfd1206e41047cd81c7049a30f29cac66d2633258c2b34f9b89921e1c3c187d10f52185431f86c30a6e15a47cd81c724d30bb44f84f9b9bde19046f54e1386924c72700c1bb0ad1011e0238d2b82c246f25d3c46f2a4122b63538c12808f204402345438d4e4c62107c0bb0931011e102840b008e54442a182050816011ca9e820f040a102c0239543237a053484888ad18d632a49a8879b100224fc8b48233291a305a456d52726a21e6c40082ed1c4624fc8b48233291a3382205c3050c2e0b72023c5430816011ca59469785da3202023c40b008e166e64d82ed1c29011e205820f0a86166c34b84a7041e31c465d88ad0bfa1ae40238c5e915b24ec10388bf1a551a5e2058f9b0a86083c205859b094e0bb471a86970bfa1ae46ed80478ffe0d440234697926218dc93486df2a25) (ReplayFast.packedGroup 6 0xbb4186830f062224ec4978e1519ce24c425386a90d6623848de87ff0f3642e40a687b7264e4f7c27f93111bda4d3c1a48ddb0a6e0f749a38e2d19cb0e8c8da845f8cc6117a30cc93b0f4e18fc32082ed0c32129c893947111920d248de937d205e053435487b5119e335c6728cd90f2e0e8c9a384ff262214dc1ee845f2369186617688f319bd0db6998892f01e60db465d8c9f0c3232f495c8bb1a24e31d230cc0f3125e0db464f8cbb189e19a414a8b75237a0a249f986e5029a0b6c988861121e110362ae86c286db03cca9b82ed125e386420687a7094e51c46ef8939279e24ec31f86411c620e8c5da8283205e1ed43df87b70f2e1cdc3f1822b0ce6082c230846f0bda37c435085a10b3e14cc23b802b029a02541b68bb1262110362c28e191c6e4ae46f883e106ae51642068618a98f4ccca6353bba7761752a63d4c72966381670286b8aa231e643e684ff20061752a87c8f31821531e20580f3125e3b4477494c70fd746e4182923d029a1b1416e85370c7e529c11984a30baa500427f47e1a94e1b12205c7eb237205740b0830505ba1f8420554c189261a3a8bcc6590ac138168bc902e8fd71faca608e052a220aeca8755118fd6530470294c52a1f348ca84c2ed26fa3292702ce1f1c0a540e353937ca9eb1edc81754c18fd652ee07995409c6b1e343fe47eb9a5603cca8182bb237a053471a94bb29ea46f40a691690ffe1edc17694c10a861faaa60d02f193538d671a93f305da53029f9c79b0f620bb48178cba9c6b386470693f31c69540e07994c5059553d6a7a854305da304aa7ac2ed182952eea5d87ff0f6e53d42a1902f1c1153d68178e14a9af1abc9e854d585da27caa63d33919094f460889162a753196c8eb8301017d458e9d484fea1bb1efc39b9156901b20343da40f3858e03ca85dc0472175379e1768e1a81e703cc0238de72177386c1768ca09bcf0b1c6f380f32a21379e86e9163217647cc16380f31bcd1036127840ca1bb03cc8b190bb0a66200c16491f3058e0b0caa1952d279e54f484c84a727a23114653947118b21aeca8485f9052a2dac0ac822519460a240938641042622d433390dc8dcb0a24372902ea7a303cc8b190bb0a66200c8f982c72a8654f41768e210f4e18fc3618537094e40bc3da879709fe0534a8450bba2c6535c85d53cf804a531a9c9c79909fd42ee0799163217614c42998de6a17742ec9e786bf05864d5c0798047272618f48ef954ea7270b24401829527a2311460b8c89194e27dc5b5811127254f461768ce11c0a388451d94f527a1522e363945faa1e15829e7d16301e64f3c6f3d53d1bce32548938c6a9bcf0bb470791271bcd516e0f893d9812a085a9e7c0f322c642ec0ac948b059255849e753d1822241c29e7d53d27b20bb464a84a727a2325425388b1279d4f66a9e8e0f094e4f4470784a712524f3e9e7834911914f46a9e88c906aa31641768dd4a79f01fc9a3953aa1774f3c29890baa79f458ca7d539788b21b0a9cac16108ed458e1639162a7270a2483851638a4e058485dc2c9299d426667082ed182d391e0a6818c8f4f40bc9e787a697630f742184b618b061cb251cc53128b527d6144866e8f4f1614337824b217617523b9d39329b5185609a90708bab161430a4477a72e520a079c2c7059203ca15fc11100b605042b681878e2a1eca079c0f313ea11dc0c391810c7214cc161804723e6533c0a685d5057e54a41768c9113fe1e3c60f42bf857e552c23882ed192e535464542bf8ee611c417687a7057e53543f5d02f191d1e9e2388c9b057e40ba3b9c2ed18aa315c9f98c5e8bab061c29980f3299e05348f989f5230218e402385d51c5238cc70b93f31c15185e9e786728bab061c29980f3299e05640a682c32a5a25a48f984c513ea11dc8c080470baa375c9ec8e0708e253522eac6390a661aec30384d309b21a8425a8349085a16c40c987b50f6e07c43cb87e3015644cc31f866d08e2374c9318dd0857f1ef43db87af0fc64e52079c9f50ee611dc0c391810c72011c07985d52a520afc253864928e2185a324c2ed18c1185e1768cae8bab061c8c08639052a1dcc23b804705da17545b68c5b13f2016c14481c71f3a517c85f45d588ee061c8c08639008e0b0c84c8773052a03cc35d860702ba056409382ed0c9211c49ef86170f520b742b385d529c919262998a39094e317c60689ef16c2071c1449071119242fc0888349030607c40738c550c9210c2079c773030e460431c916308ee061c8c086390ee652cc84c814d0fd61b1436182f505b614dc14a951501e6259c23885670f4e1ecc308875b21e20c6ca8147eb88ee1dcc31f80f392ce11c4176866d13e61fac0e380f292cf0bb4629477388ee011c0c391810c721dcc4b38a411c4e38cc5d88ddb06aa4f7c02d84712a41259e23b8047030e460431c8773058642640ae8159024e053472386bb0c0e185c16e85d50d8614dc4b384710ace1ea43cc93df29b628ca4b3cdd31bae536c2c289670f35175636085db0baa13cc35184c3235700a400b82089c8f38a46ee8e17094e51c23b9cdcf1bf237fc61f8dfd08e2161472393d10ce5121e27285ec88ef121c0c391810c720b0c164952d127627d4aa3814d02ba0564093879d296611dc35d85f9116a192433386c50d8614dc08991b5069246ac3b9950aa357))))) (q (q (q (ReplayFast.packedGroup 6 0x11c70a8ce71262238625386a911c21e6c8de814d274e27ca449c7e10b4224ec023889311e63054253947126fa303435390f11825224e3f080471126011c49b937c91271e9c31f87e905da52e49be47eb894e129470145a1a9661f842d0950f0fc3011c18692d50fd5168602387e10f4e18fc3f485a08fc30bb46ff45a1808e24ec9e794fb1bce1f8418786a314da1e9c31f86c30aa24c244498f13146616841a48d1928e926a61ab89a8a7130c1419386790d894ce62a693eea667076c9d8506f8a9a41bc96a53318a8e25e22e7c6410b9d4cbe18292d4a1e314b42a68a6d21e24ff28dac63d0d7d0b0e8da82c2a6230784296857ea36b011c8b1c54d25aa50b4837c52d20de15e40ef87249d870564a494e09894a391ca6b4c87808e31de29686be97631ca49a74a6d8622056416f49f3a1e20f8c70493e693530d54724496d861e228e32d86c48587011c49d852d13520b0c0f091b9060a0c9c0ac82dd04ca090c00d86bf0c7a19e48eb86d58aa21b22161c9a90daa0b0c4518c85176232ea451c6d513520b0ca9b86d513520b0c99c91272a690b0e023852d0d7e18f48ef82c31a5653ec9ab8159029a24ec45190cd12da22fc60e8c8f0592241435789fd0a6e4f424b6d0cd06fa0b0c69594d312da449ca388c5092db304463b8c5318ca0b241a983e113e6044483c48a39a5653ec0ac814d1276228c4b684a7095a3b0a4b6c0470a5a1afc31e91df058625b4a368f9b098d25b6761896d1a36241416486af0a6e4f4453648a39146129c25682ed1be5228e023852d0d7e18f48ef8d2b29f605640a682c31276228c89382ed28e23732451c8a30a6e224c48248a385da336c6f982c90d5e458c0888a348dab26a469586d51a56228c64d8c79190e31a4883c4a50f09228e69588a31a5653ec0ac80470a5a1afc31e893b120a154435d93f1254a0c3c0e9857e920b14b448286c2a1e30c3c16e82710d91433625394788b43011c0ac83e30b42532404a90cd0aa2074c10b50cd8d864f9c33181d2935334ac02393cf127626a4718ce3123713bde25384ad1d8d26a60238d2b279e24eca7d8de713523bdc85dc93905da231a77bc04712764f3c69594fb1bce1f8418787eb1dee1a8c0ac8f1303fa5322789c33b068a28ca77bc095042e38260ed82ca93531a8c0238e090036007402880570b4e26a4719c001113e0bb448749a9890626a2718cde7060a1f82715c6410f4d38260ac8d2b1276011ca9691a50412005c0228a3328c20ff26f3c1590986007419d83432a5a28ce29683e30862060c04993e70aa202fa1f1c48b08f202fa023c0f3008e0f8c65093331bcd0f8e99983e28fd70aeca6243e39c120f8c3f580f3008e46f40a691f31465383e0428192946728cc2a195549c130f8c25993948fd703cc3f5459baa464e22280c61328021402239c6a306db167c23940f381e6166c704836d0a6247e426c8ef706921a9c9bd4e0981e60f8c298858523f2166c9998e0f0576348c35a4d218a6e1b2266ec36309ad03ce2cd80f319524ccca9f493f869213622cdc3e3266624fc8de814d0b36150c70782bb23e6337464788f31825337666e82ed1c1133762c288cd05da337247fc8ff0595166e49f91bd02c2383c15d859b23e64df435386a91a41383e47f80f3059524fe999893e99cb0c140fd82dc927f03cca9c858501e646f40b0814d0a62011c2d687b50f2e1b54931893f0962135c022929e927f38341768c9291ff14c48fc94c48ec314dc1ee84fc88eb12ec12e43e386da0f8c99990ba87c74ccc47f836d008e441c1f18047195a1d84a48948d057605340b081590466325c49f847518d91d866568c1922d21ffc3cc8d2b192e129c8de814d22ea536c6368537257232bc3b08c47183245a4404875b05ea2db41448fe10aca0c721f1c8ff008e0db48838047219a0bb4079804707c65244a4682bb029a05840ac82331c2224fc6f4847583f6090c10480a928b50f8e67186a91a56384425388e10f3646f40a693510a0637a41f192b908ea38a23b0c2dd265e1b2a23acce30d52129c47087e50d661ffc40287830e6a131c1658131175a0a0c339951d046211d43b048ff86da1fae999804701e6102e65882ed1c550db699994c70fd60db4205892f11fe329464a84a71c1e305c1869491291a05341198ce49c1f1fac1b688ff188a1aa4a8448ffa98e1fac205836d11fe0bb416e823305be05344978e1f1c1e129c672d511115123fe18682ed1c3e23cc67047eb881624bc1b680f31e563c4c3f594ba86db102c1b694c68f634bb408b46b78cae4fbc34592bb0d110db6999836c8c331e5ca6d436d86da186435b892f0f62381464d46b785da0db430c88ff05be056416e892f19ca1adc71994bf2909339647f82dd046624bc3d88e1725721b146f2863f06ae4eea47fc2ed0f6224bc47f8e148f630b7c0a682dd03f6090c13886cb0a6e536c3cd87b111c21a4c2d648ff91fe1e9a30cc619061a0c3c188893b125e381464d8c1d117e129c354916911c21ffc8de879b0f6e4f7c99390b9269e053498884ff18be0d246388cb307ba14dc9a38ce49c5b1eeca264619861a24bc30c8e2d05da1ade70a8e3319ce4ae43548ded06ae1ada716c2ed0c320c344978cdf224e4df43548ce92572336266fccdf1c2e1aa495c86b31bca519c3ff4619861a0c3c188892f0c32) (ReplayFast.packedGroup 6 0x486429b85471a8a0eb46988391095a432c83f84df026e1e443b883bc8fb31254a9a87d311d22394a9e8ce7262a45ba3b3c6c30ade171695286ba821f54d42e286c50d86154c3ec8a1502621fa43618553025a54d41ff87d30ece043a3ecc8e911ca12448b8953d2aba339a3b3c5c31a5233e424d83ad0722038c8658faf026e41fa087c6c3142a04c43f48553025a0ffca9a854707f234c447488e50d8a4aec69488e711c635149078cf909362e0c06080e300b6479c7e08f9d1f6a043c12c83df0dfe1d563aa864c8b8b352c3f48d292a6a0ffc2308a1511ce238c6a686a70d661ffc40287fd0f321b743c6866d0ce6096436286c30a6e151c2a98d31095a137c27084ff09fa10fc198810f0b8a19343ec87550ece1bfc1cc80c10762126a2e2c78d09be23a447292070b8a33e436c917105a20c3c6684a15aa7e54d450a8e350592353292ac6650d8938d6a9f925519ce5374aa1853725aa34a42a38d31095a38d46a586a708c22e0c1449365a6ca1aca71ad2d51a52123c90c8cf91a8a481c71a9208aa87495467387d32a85537692a8ce70fa65374aa1d5430af1558613b92910cce0e8c27954dda4aa339cab088e911ca154c05f830f2ac94c563ff878329ba4c542bc54dd8a4214a469894dd1a354c5647488e50aa64c544b6956585ce3342ab0ca152a7e12546a58461059235347f08b82aabf4bf436455358aa254d2aaad3ef0cae48642f792bb0d15551e35b9218aa8714b4ab0553f8fa615fc50a82c52a854e4e0d582770aee039c92247d38fa654fc57247d3a7261b1c36182772a8e23a447287d303a554fe9c986c703561b0c13b953f2a8e23a44729555142a078c3e980beaaab05c4098955503d154fe9c9953f0d8d4e4e9c98ce705da30729c9d55f1a9a153469485471a6212b42a885530a6e23a447281e703c202fc572952d22de33443ff814f2725557eaaf9563858e339aaafd55f2ac30bbc572555f8aa223a447281d32abb0b9ca968cd0aaab039c2bb555383ce54f245dc6591175551e2b886c72a7e550e2968ae52a830bbc673553f83c22b9418282eb19a154f61858309017d54ee18486c504d64922a9cc1e7064d54de2a3857aaa6b11443615529807e01baa90c6292a3b3f942f6418f80fe01f40c7443580fa020c21a5077a0ee3efaa8ac0d7013500260638008aa230784982550f88961262a85c4b3096e486aa84c1a7243553ee015815d05bd53ce0aa84d2a9671954a59868ca9af01b40a554c986ce12d426b54c78c9e18a20c7c0a3015a063aa2cc08328b1531605180af052552fe1fb859926693c4e0af8f12a97712e43515485817a5212a59c26504d618a2a4cc2650481083e053820ea92706bc0945231817248c2a42c0ab052551e60fd8246a8db0c8416f545b835e03dc09350ed8362486a7cfcfbd1f3e43b2872d0e51f6a08a48845459866e00aa93bd421206e49dc7ae544d97ae084c76a411981de0462a10d2671ee204e482e5267826604d47c250a7a192437c7d591012096499c853541586860fd299dc053036a03e499d812ea80311641d4425ba1a63efc888908d04b643ba9efc5970c6e263c31681fb27bd0fce1f9898e9def149c260815f1dee53cc28e4ef78a4e43c428c83f702be469a3d1cef70f463b429fec15b0a314f3e8e483f8a0eb1a449e7868aa08b41d482253f38c6e091c9ef898ea7e303e435153e7853a50529efc62d0caa09023fcc0430ff14f4625c90f0a79f114424c53bb889e12629d3c00110ed088613a822080c3098c0305395838e4e22893d12729694e26234856c839f056c0e7818c82af055c0c553218a624574269530983b615f283ad075026a3e8a8f4c0ab017607c28dac1d92641449e0d6818ca1e3149c28b4fdd83e2062a7dcd2b90d7e149c1fa4e3188d238c2789c4c10a3138c61a8912a9c2b003c00e805100ae0e141e9497992f23ee46fec4bf07ed37b6007801d00a2015c1c283d69bcf4cb416e4d2b89e24b4c2764ce59ba2335c0888a3099bf0f64a10806899b716149f14be1a6ae0632519c001113d27ce0b0851c927715dc2bf855103a524de19a83aa91ff120424a9372917f161430942c3808e14b416181e103260104672820891270c1416e42c3858622fc44948e1891e0f6245fc047257214b4aa791df1332076c47f4893858624ec023852d0d7e18f426c889306ee10942a8857f2a5a082400d81d29127136421285768d2f078429693890d7d168625384a51de10b0e16186970b411f862528be08d2f011c47d81e10a5a29b418282dd064e0a3c9628243135e006c8f445a19a560b0c023852d0d7e18f49e7804711f64cbc71842c38b420b0c69587e1257222fc34b88932a160bb463889371839224e95c8893224e0bb44798c0e91274ae41768c69182a0d5c4494697808e1f84695893b0d2e4ae447082ed0b0a319460883e122d21ffc3db87990f9a4f8c9898c53046643c417190cd293123864798d12917f011c95c87e11a5624ec45f88e11c2a37b4673893786ae537a470c7e11a56238495c87e1224e23cc66c48e18cd2337a45fd2b91bea37f46f08cdb0d5220741f085850f6e1e643e693e32626373c11990f105c637cc0a68fdc91271aa4a3a45a18586011c2968d2b236a224c2d089370fc229b449d86b1008e0bb464d88bf11c2307249bc8930fc229b42d0893b0d62)) (q (ReplayFast.packedGroup 6 0x1a22a49c65d0d85185e30b85b0a91f157c363545988ba115498354518cba179aa12c4b928290eee1dd876d022d137e10984dea0bf06740ca81a120bd3d960ce81951ec9504636192bb0d89500e353853923894f46290852d02d100ee01d9514a773010499b480d894e16141ab85ab07c220329bcd37927d1476e8e184a523b5452625693b88a2b145417148e38b3a238a89cc53109ad0fae3279306868f0fac1a350e7a91e199a84bc44d075940aea9e86c6a04f14bc26c4ff1a80615da7f1d0e72272172c8a44fcb9f9605e40b98ff09f973f8c0be9096839b07347e547219fa240ac0ba9036839b40cc0ba9026811703140be808b0e42073237ac22920d10e3e027838f0de94da60118380a64b4e64120423788aa08da02fc197026e017a98ad39923954c36358860c87330cc421f839899df1aa43538ceea4bf029c05d849aa47f03e409752298896528a8f6c01323d9489691f82dca40f06dc09652059d32044468751ed804e0e020ffc1ff04da087a8e4d4b50352063207bc0f72925446e06f81f080d704b409580a7002601aa889c453067a0eba84ad095038e070c4e35095946e07045824449889210f42b349938c66264a7c3c04b009a0ab21f7c3ef2619146629085470a313c4e13a82249c6b06d40964d4b891e0f6a6a2c7150f1534c622a83f49a5316742f344d1a2ba1342673d1c90ca6189a5c1c4bd09e1178e2f183d6942b48a4309494ba342252a4fac04528b11bb62aa93d08daf014c16f80f70055001612a800487cb08f402341838306069c0b38019261d023e198843f009e01ec0ce86ff0dee1de436b86ed07ca497c0a7808e93e718e414a439789ca4e62100c2010445091621f8331072d080e12282410406189a4cac1a9028a07aa4c9c5970c512646328868a931b1944314476d8f061db24c5c5370ad1260e02b805320ba1374865497386421b1a4aad1c311fa15b24a0c05700a613cc46b44af81de12bc27040f581ea03bc26448eb91d611bc46944df853a0aa20e4c4a509bd017e06581c9244a017a494c72d0e8a0ab247ec34908c20f4a46dc3b52259233602b8053116312e42aa84f4910304d40998f8690bf4d2c2e9469b91021a6c42f89950002477c4a0485f919a263400089410d36217c2fe944f1315217e466898d0d4a207446d869b0f6e00044a088cd131a02dc052805700aa014400e800f11624d3c4c5863721a2255404d82b9284a3fec043885f0d7e149c4c183f521ce0f844c88651131d236e49482ed1161233634d8001128222562fb94168d371a6c44a86bb1329225647e88db0002250434d8993119a262c44a863f00ae014435486b3100a1b74336846107aa0d249bd48fd9326225431f82bd13e6265234dc69b112a18fc4c98001128217e44ca88fd13e6236a47ec69b000225042fc8995119a262c44a86a90d661ffc3db88fc92a71aa49bd48fda05e19744c848cd8d3623342f99410919b4eac34dc69b132a00044a088cd0652262a466c98d0d36265444a82bd11b61ab4a12863f0b06174441ed3490f851a6e4c9898d112a18fc35286b3100a1b7434d89f512511a6e44a898d0d4a1acc40287c70c7e1ffc15c94250ba21ff43a188db0d360aa415686990f322334162883c919b0bd446d811112e61b1c29b8555130613fc0a682df059e23f244acd29142a23344c686a50d661ff43a1881b11b6509444a82a9053a254c47e48cd8002250402a80570bd617cc4c58a150bda206c2c088cd11b5285602a805719ce4bec4c585eb132600044a085f9132a2e0c50a88da9a532654a72811299cf264c494898d014a02d414c828900aa436414480572206172c8894b83932624a414480a5016a0a642d486b100aa0a845c1899119ce509430290da99cf015c02a859d0bd92e0e3548929000225047f0846100ae0144a3a8ae586920f4a50aca152816206c47e82e71251285631f89f391d20ae449448e98d720a249b448e786de41ea472c52b2235238e31894c68fe314ac84a47d98a4e27ca124c62304911f4e2938f128f23148c992410b8062042a3b8c13523d910ce0da87f0886310cc35e84308ecf0ee4019805e8e5700f490243bd8a4254da087c10f142a1f4c2bf857d0a4214a429685370a9a34c468d8ae51a5212b408084c90f021e5c27f814d029e33448dc9540821f1cac673955d021e342c47288e907c6154c3958ce7077a1b1a395ca15021e342c2418cf90e5634a42458479026223a4472953d0d8a1b1c2a980bf0cca35141d68b8300e20e4402d8fae8e57043c685852b0fa64ec2087c461142a04c44749535021e4b542a687e904ee1dc467c87671a96199c3958d4d0d76176c27984ed097a4902395c7e90c7e19b43f187e50f06200435993c70d2a1cac68d476791d254d408787e925aa239424a953d0f2222ea1dec3112ac9043ea9a8d29021e123c67c83bd0cf6195c6a283ad2a19043e0878d4b08c218fc47187671a9a1f646a2945124111f6633287d891c754d41ff8a150262126c05380e3025a1f4c93b8a148fb354d447488e5092245c42a986c72a7a1e46188956519cd1dc6248848f25aa1534ab04767891e54d4907810f0cce5574ab143bd821e1fa469487d3142a1d9c6a686a7077a154c2bc85210a5214b46988d1b23a22b921deccf90fa62854a9a87e91a521d9c6a686a708c204c409687d90d92) (q (ReplayFast.packedGroup 6 0x206aac9d2970d8d56468c783d32b1f112c1fa4817878a4a9a024c0490876205aac6c0410321562e0548316ab1308d4a68454b8a9615f422684f2ab0f0d041d55585898212fc8c14f438c6a3d0aaa3c5f52a8d560e01e806eab0306e490c557f88de19b2abed3d10d7d51de109876728ee08aaabdc63922ed55e632886c4a4bb1acc144925ca567195495940158b3a005c00a85ed043e07fc05e8758aaef0e8c92d557583c615f2432d2ad0ace1a544324629997a32a42378c74844308843145573a7fa0ee47d74a25aaaa289405f556b80aa55aaab8c369204d55be1b784d50d424c72ab6c63f132522be25288ae87970f2c8db8690a70f004ca6c53378c6a011a928c277270d1be606886f8882f105c99b80172861099e133925105720a4aab5c1f905f955a61328296aacf09941494049876e012237cc2590df14a5621d83b32529557619a955caacb126c295849e84d703a413552458c421a8a135c26b24894ad61d992b4aac7167431185e6aac3116c1d74439836a04ba196c439065a0f9a221c341075101862218060a453014407080be85fb0cec17e41b7836e04a2038c3cf00e10126067804888231044914439b8b960cac223839aaabb0f0c2365559817e22ec96e844f0d194ff69fe8fab076e44aa9fec3b3076a3eda827d20928aa160c2e9504988321afa7e7c52727f93f267e490489f9b3f3482784051f9d3f3620384011f991bae3758f32aaab154496e4385808a0e12aa1c1a9034e03f2694c64f1a51550617181b105b954fe0ea857ca18f15d43a8504383aa15e2285c1b30a1605aa7d6c0dd08524eea4f0cfad13c13f7e83090c7216d3eb67d681c703822a927d6cbab037e2aba4f0c9e113b2070c4db4933a0863d7c114903c924f0bb41778abe92370b1c6e7406d876e0ecc7d6403f807e01b2483d33506f90f061e080238c6e165432b80230bc90f062ca86570782179244ec52d03b62662390c721113923c6237856c886b18ec21a4853894e0404264472190a624cc493891b11e208d4041807d010201fc0438ffd1fbe0f840a78906842b085439044358a5e0dd421a55378a52269aa9ac3e12ab213f21e0c0a328fa18dc344868b07824a9c21192c48eff18e43bf40238162008c32b87e90d12123c1d3471d8106020438e551580fa01fc0c580ad01460b240f8852d202d07be47081ee933b4dc442841cd933a07327cbc0af015a214418b4f8b9f1618447cb537181024dc28d6c59d2359544e1c283d4aa1b12e428f55038c761702a72c08101064abaa6ec5550d85531e06682292512095439f828c8f930a9c37087c8a5cf07842bc47638e5216aa3afc7630ebd4a862ae92dc944b12545124e2d828a13ba51dc4930d21035e06e80d707b128960f1857e93970e94279450187c2140241fc5e70bda0e8c30647678d5a544a3aecf1310321a2a39cd46125ce0fda371c1ad247916b67f994a6853f1974314420b83721582079c20b150e1ce432e8a8b0b0a18fc2d6875d14ce0a7c54689e101e60b1c51d82890cde1f8c3db85ab05de0d5c4e5918114b516b63718a0f053e2a341058a8713c2170c2d6475d8dc6283c4f0829f151a082c54385c30eba16b654786a913ee0a0c8b4937d0ffe1edc2d6475d81e64ba44e582c705de28ea371c20b150e278415e82b9151e28ec702829f151a0a241058a870b8638b42d6c5b10b5a1a4c35988050e6a1b74118822b0cde19cc067876704c610f4371875d0c991f2e28f92f909e903ce1058a870f9618d44fb883f144a03cc17889ca907f0ba44fb47cb853e082c41f87cb2541510e2ed86c28f971f2c9078a8e8f97082c5438a5b107e299c1ab87cb14e61a9c927d32710391f2e92787cb151629f62ce86a28f97493c1058a8714b620fc53383570d7a4ddc3da87cb14fa1b0c23a944294fb14dc2aa880d14f9510e3078a5b04162a1c31f8663117e0fdc1f08a7d0aaa145a99ec58507c24ddc40687b50a6e1f2ca2152a1950e296c5338357151a293424b837d2679493e251820b150e296c41f8a6706ae493c4648a8aa49f197439cc6c513ee1ce41748a248e730c1439c483f907e0a7c10584b309621a84927865d0c79493e36286c3037248ec37d8560a35b19742f2483f8d7a134a3a4c01525411a66306912c853f082c543883f0d360a7c350869906921d24aa386bd0c72296c1ab84d714cd1d2634c8349053e1a841058a870bee29341a9835514b61d245334699853e1674545820b150e4ddc3dd880523c61ae4547429f853e478c547429f84162a1c34c86390c62296c545829f0d3218c4545865704162a1c2fb85e50746540c539469984162a1c32b869b107e551c2fb8e0515160fac1ee898d27de14dc8d68a0f03fe1aa42f686b30d6a468c3ff86990aaa1e6427e8a7ca35b48644c6826f07d61a6c41f95470bee195c9f7830d2a4209041cb91a2853f29341a991ac8417278414f820b0d762a3a105c69b107e528c546829f0b2a1ae440287350dba531c115866f0416493a39cc2ed14750a7e34d883f29462a344f094c70be22a3c34d883f29462a342f986b9100a1b74526829f14b611ac339429f8be22a3c4f0869b107e528c54685f3053e293435c88050e6a1ffc3c191ef0d7e29f42978a67022e08c41dc8738a2030ee488054c7850627da14fca4d0c7627dc14f8a5aa947195c2f786372aaa) (ReplayFast.packedGroup 6 0x243c02b8051119a24949b5854d0d360e4c48f86b90ffe201c3c187af022e23f42b347c98bd2044c3e48923119f15349b547c9921e483c496805500a60af416488cf242620ba2f4c90f0bd224e443987c9065224aa3e4c931125a160c29b85e912724dac49186c30c7e1b1c17a82bd0592233c41781110ece084c3e44931921e17a490789388bd3261449686b50bd224c235ac05700aa1674a2e45e9930a24b448785e90be624ac29b85850d6a423a2f4c985125a14dc02b805524b617a44958581278a248c35ac6a70d6957462e5907e930b258c4c25143924602cc2b180a503e220bc0298051123e50849a649858a6e2614847d36b124526162e1908f0d4a1acc40286dd0ffe1e0c29b898522861a6a4c2c669016a02dc33385372afe14e448b8925130a12cc48f91c306924c048e3508f8a6e015c02984f3211e248a2c6c58d2ba1423e02b8053211d450e02b890f00a613cc49186a50d66201436e87ff0f060144336846107a615dc1a485292386247a847d14309ba423aaf6c90f091e014430090609f7712cc8b648d78d4e1aa446b48db85d20bac569406d80da3eec46d913cab370ba41758abe8e130114104406d8e1201b47d854f998624a561788af495ab30241788ad4a4fb03eca6c5243aaa253e433744658c86119433650c392da1b14344868b0d860c4493e509fab3654f43625035808e0c34abc4ff59fea05e40ba90349feb3f440b98ff49ffb01fc8614e178a4214a4261445388a650948d1475f8316011c90d43b3a26245041d9914c86bb385c71085391c150cae203803707660cac94a875f06b9143e287845528293ab616e921a80f73cd47808f1722923ab203cc27f051232f203ac07900ea01ec7fe508585120a14550505f8a521362027c04f088e490a7ebc4ad1be93f5635184c1898212fc015425d86860972377cfd50dde3f5c2039084834b04340cb905f034a427aaf5c07900f643da5dacc0716ea0a145da5227a44e02f43ba41458a4212e42a2814509dd57a62bf81ad0aed579e2c586412a694e4e36393930af13de624a868c9ecb3e843358fba9ec73d947bc81971ec544ee0b28765898203f2046d13b0eca02327a9c0811ea500161db8004a9a3029c05d849ea63f1a94a3a506ba4124c7ca684ff19fe24672025c04b009a41aaaf2c4b909dd48e61788c28901700d4063824d01e205e4405470781de1c1c91c46cf832a1b3a4bfc97f0315578e0c581930a4e43b24bfc97f02dd1dd6074849e848b10fc3ba8244abc30d5ca1a8fd2abbf51642b055dd8c160faaaedc1b302d556ee2378672aa2b1974983546b8356523a9b4c01126d11b7e36f946aa967162c3b354ad8356564a1cac22907295146350812301f93fc6a009418828b15e40a281a91fe1418602b83d9121d00260bc80089fe33fc40f4857880e3038c038504f8d4a413a81cd03911024182a02d1d502cd387e2448690968f12e42aa871b25f213ba545d1ed09ad29065208e1f168e06fc54553fd951a290c0e189d09e173c2c28b52d78ca25372157c55d055d3ea632e87588a3b3ea428e52cb8b3a56ea95ad2cf008d0f062f783c09ea30b1ca8a40238bde008a77bc1ad25ad339e3188ce68d6f009477b42c38b520b0a0cfc6b7243100260cf8008887f10fc7a8432d88020cb28d0c4912ae944ee21d92b49f5b15bc7d64d298bea34a266ec52f19b943162ce9450931b18c44c64fb98a5650123a6c5230e990fae31992ca835f18c41f5416f835e05ba395c0510e5510ce8628fb887db0fb42194ef780263bda35bd4170d6d43d618494ac8473111c11c4061809a01827a2c6312965073e29381ce8123024487a445b8c4e18b422d8f44883b14ac2bf433780860cdc20e83808a27144c8d05123a7fa44ec89155d98a5215da9fac52b0c76120c1b5842e8e0b160c3824a41948207040e38b0e94834fd4520524f86ae493a9f1c4a124151d2ea3f87a90f561edc400874b27c5384e25186a11c26131a8a5c31b2295575e2308672abab1b74abf52ed8b0622bc9768fd2ab970bdcae555d3820240daae8c5830b1e1b32a98c6c7288a13b41849530ab9f1ab426f55cd852228eaab9c2f509bd28ee31b85fd14754a3e2ac92dc8e0b55cc8e144af82ee547a069c4a50d4e1acc9ed87ff0ffa201c3c1878d0f5e4d348e184e1095e159c01c8197026604140698705251d4a761ed929d07b1572e14e890aab93129c72384feab8f040490652e78a5a4b9aae2c5830ecd55ce97685aaa27755cc89d55c3896651ec94f55c18a8e1b0aadfcff1093615daaded5bd017e156c81555bd8ab24b322abc5571f9d56ee32e8fe50c5d56e6293816129b156dea1286a2ab6b0dac98e55b381ca07c2aaec72329ba55743c855b1842656be08882acab5b165c35155ab896a12dc8c155a98f321ea40bf8568ab4f41e456955a5853a1cb2ad1c55509722612ad0c7e50f721d9aacfd1d7064d567633c86be8d3f160c355869eab3754f4a4788ba9e271774789539d8aa22bae33186c295772bac55e82e715752bae17682e915d5488e17882ef188941e617882eb18713ea60b3816d0366145a7d3cfa908063e9a377cfd520f10e56377939d17910326064802f072a488aaccc341074d565e13992bea89702a4a25539da73a1bbc1a88bba8ddf1bbc9ce409d81b2027221bc4370a4a0ff421855958ca2)))) (q (q (ReplayFast.packedGroup 6 0x1b1c4c4946d0a6e05343b9482b9056242417488c69057028400781bb098a0c8434d86c7104b14dc439400f81420b1405a80a500ae014400e800f0d7e1bd44128297258a230c31c86832a252096050940f10560ba441242fba67e011a108c29d04220bec15444c5898a123c46585290a56245a42cc85905d623d2465c4c5001e006c4618208898b028415c84c51196213439680a10a5a029400786bf0c76026ca8848cb924613140b880a1016a029417588cb247a420c8dc492b8d4a4742421c2eb1195131605082c5098a233c4228847107245a435487ff100a1ff436e87431262151c41d84ad126a18fc49c88430d8a028417a8305125524e6050805700aa17b43628581060a569441549358d524ed4141882492632114361863f01421b1c19093010af924b6175882a9257137c4154505908a14dc41282830a0a4ed2262c8ab098a028409880a500ae014437a81e10ae646241ec83d3069216e4467898112a625d2462cf71054a3e8a455c0a100a6014449544c585420284973936b1156260408888c50a5215e4192805300a213147b848aba6d602840298051115624ae0888f71098a0c9493b48ab92fa22ac8b488050dba1184282866c915702844d7885b05e222aa492c1012031248e15c80a0921f160402b8055119a4f144c48537094e0f84a9a863f1fc51f264b891c3022e1f244c048fd8a6a1afa462c86b11de25c44538877108d229e16280a090ef014c81646158a424cfa2e3c5372415028643b80b500a60144007801b1c6649dc8f085c7014208222e3c05300a23e74130c615208102862e3826104fe0a2405085fd11891bd6029805124ed131602a80530dea41c2050c8770b8e02d4052805500a20a4c49988a7014a02d42e3829301420004130828904fe227c26288c491c3014c028813302723dd2050c8770b8e028413080b3014a0154028869b03e2071c37848a780a601447d0813520e521de050826105da2092431c09b031521869e4884c90af221c2f988768fe71ad444445c790da0bb413044c580ae014447042c18a6e4daa0f9c05700aa014cae8906882271a9408940a1857602820f7c28922ad044e32093b4814338cc08980a10e5a131435485c703de0dbc0f9882e83df098402b805510f625bc0f7925d276a0b0431f85f30bd5171e130956f05da229a262c72d0142131416485fd0b8e25c2262c0a1098a1cb408985c70be617fc43089ac8e5b003c00d820883e7526c82f81f28b8f015c02893cc898b0b244b844ab8a723ad20f7d43f114d02860f780a1113a028408984ab0d52131402b805300a2003c00d869b0d66201c3d7820921a2052c0dd856d08c2245a050c2610142171c445827f1189171e1308285051221b2255c2c901420984447827f118d028605082c9022607bc85d84c50d5220bc0dd81db0d361acc40387af0ada118495c8916814302840f78113016a029414c826100ae01540298051029606ec0ed869b2206436483884dd054a15a4255831c8143098402b805500a6171c0509419059226d439689ad28a617b42f9863f111e268c37286b513611cb62e382c91246044a2e3c1130d5207bc2e3897d0fe61cb44bb47f382261aa435988050dba1fcc4ba95d700ae01441ec85bd07a51fce02b8051069623f49b2472d80ae015402886b512f64d949da84610c7e0f4c97d834928ea25d22e3c6a900ae014c02884f3121e14dc0298051130a1a6a0f7c11300ae014c02887f30d5207bc42b885b09e614dc466854d10ba1a6ca6f88fd238907be3f9811322d21ffc25289250d5207bc7d9826100ae0154029910321b241c415282a309ba43fc396910f05de16042e386c10bda218a492c26103de215c424828910cd1fce0f781130fe621861648861124702d40528055111e0a64a714861936a0984144888e8fe71fcc16489ac8fe71fcc2fc886b10af0bbc13047f3898a015c02883d91256120c9d58dec83df0b2442b89250226248c42b86a900ae014c02881ef0bfa17dc4cb895b090a0f4c1a49475029626943f9933e83df02cc052805700a601440f7814a90af248c130805700a20bbc42b82c921a21214435886115ca0d2a495c1f3105d249644a89ac92470ffc262805300a2245c24781f30295247e10990b4922f015c02883d90bfa3852089c11304c20bbc426411382260144029890f83b6052a089c113105f0144029814a82271a6c0dd882f128214dc08988ef10e712842b4482f83761a6c41782c911dd20be02b805122de1ffc40387830f5e547c46c932912aa23523e4c8cd131117a635493b484c3243c2f4893504c2477c49c4261921e17a449a8895125a48243ff87b704c217f49a7892a84c3243c2f48935112a24b4130869b2412201c3d787ff0f06015c029805120c20f5c2308349069624ac1b7891f2386384c2b389230a6e13ba130c90f0bd224d444a892d00a2123c83085fd1256160caf689390d4a015c1e9834904c117a643987c9016a19a405282990bd201540288f9e8f931f2449c893112461a9c35987fd0f1a1ffc3c187b70bd2243c48b8547124a20bc48f905f2a6e0d242d8892a905f12b4353805700a6014490691c309c20d241e985730296499c41749178f9224c42f480b701661a6c2b0893912461a9c35988070f5e3ad448b87ff0f06243c0298051242a450c4c2d41b27b524c63e489390bd2) (q (ReplayFast.packedGroup 6 0xba462846b5a62a1ad23b4cd6d05d2315a396cd690deb0ba462946b58d7e1a6e30e86c48c9b1da432645cf8b061d8a2dccd710b4b0ba462d44f9a26a44a427c90a88a8708fc16e43efa8f612cc0b083ef2b710f6629083d8898b39644d48e74895f021c52244a1800216921ecc0010a8e3fb49c995c087271554af242c1861e086e33086c483e7168c69841e5a76a1acc13d8807064e1ebc70040b78c62264205ac63523dd02ce4c59220814b18c434640a1aa12064a046c6070d75015e15881fe80ab09bc996898f0ad5014e26e808c80a34fc4094401d8b3a006ea8e862e80333e9c7a4400181420b1c000400f8b16173a000c001274e003c000888f0032028400d82b9058a21bc41191690ffe201c3c187af0d36118405b80a500ae01441eb8349003a21ec1b78369110612741a59417110d00760298051099a15b40dd9420803711841e4869b01420ae425786b3100e1ebc00d879110fe500c2b382c110f9006e05082b9095e1acc40387af0ffe1e0c34d82c51046014c028887b043621f4a03856d269a04e47b8400f8002223c050801908c2006c00783b1091e120c1e481e5111621e415c84af0d661ffc40286dd0cda18fc00e887b28ce220c42b81f30fd2501a00ec63f0002015c02a934307261a84a0385ed03e6221a00dd3a70036233c43e401b83ca120c43c846100ae01448b787ff0ef60f5c1a4801b1092103c043886c8037208c050805300a2078493b401980ae014400783d9098a0284250800f0762000405b80b50166007400c801b0a86220c42b85fd039621e42dc93d10a4221fc1fa86b5255e46e412046b59116222434ec3e1258d16e602b80510d7e16e41e945438002003c250869d0142150c15c84af28ea1fca34ec001110e0d2c2a1c05700a22b92262c8a70002003c250805700a20f4c262887b0692086c34e887c8437086c43d44c586920dbc441839310fa1a9c8b794750ffe22243db90d50d6a221a10dc21b094e233443f421b84361a6a257c6a910dd086e46689230d7221bc411887f0ffe1aa492981010f061e6442484c7043614dc27e94db27b647140a681bb0802063429988788437028446680b300321b1c91e83212436578c10d818c89430004447400fa74e00060078951001e0004250869b098a215429684af0d7d1316178889e89431284007800112461bd446844af8002003c49188d10d52015c02a8a33095e25348b48283100a4ed43e3863f0e5a18cc9c6955125f6251a257c0010c6e18c44a188f3271907960f280a08943229c418800f898a1a6c00788a709421dcc8b788070f5e1f2441285310a46207c41d84af0a85209645387c90ee61284262869b22de1ffc3c186a7001e02dc052805700a220d48e1834907a60f5c23091c5280614dc41d86c30a4a20923e4c7730942131434d8923114e45bc40387af0ffe1e0c00787c9104e22ac46c88d50a4e2182413c69b01660294298852303d621740e0898324151f268b788070f5e1ff43c680a1063214e4256920b239a034c426853111a91dce25084db1246229c00784c50d3602dc0598053108e23bc0888773131215849db4773908e148c293897110ee21aa250c4a113021f24435877310551f262508981072625c44668989094e131434d892311de003c35e853312ca1f243c387810f061b743cb87430f52209c44a89ad10661ab429b882e9067028427e856707c226c4abc8651063e44ba417c0a1247a1b1cab98908904f259434d884f13691f262508965114e211c262869b13020e4c4b888cd1312248c477800f0d7a02dc052805500a601443e4905706920d5c4d1907b135a084c413849d136a11bc7c9813520cd209e05b801d119a0fd44b2839312e217f498e83eb121e26c2250c923114e003c262869b00ae014c02884a11072209c1c988cd0d5220d441d91690ffe1e0c08b8349105e14cc419885906ae21144208e130bfa13d41ea853708c24712417c81f0ee624b2250c00f098a028405b80b31086128429883930ac2216c91e82eb11f11286421800f105e14cc262869b12461bd446a88d90942231c29b8873014248f436380190436578a463c8d30ace15a4475889511be1a94927925311ba17f447046f5a2d2201c3d786f510e702840dd856910cf14dc4b94859900e1ebc40286dd109f3ad44b1957e905f131445380b3014a20ba421c8a7001e131405980a50a4e20be0f586f4904b19ec24e45e9894a5692282d3290ac1003e00784d9001e1314050834906de4ca48fc82b9058a141405980b70ac2028436383210de91416423884111ae4dea007c0a5098a02cc0078505114e07aa282c4c50bd21a6c02b805300a220bc93b8847106a20e4353869d06920f5c1e98461254a14148e245e9a6d6028415c8537001e13140508773058a233434d80b3014a07ac2f482f5104a24b440f4825904a219c354916910b21ff49ed87430382213c42e829d24a604cc1554825908621322f4c0a10d8a18fc193827b2b3a17a443393e3104a2132433c86b10570bac48448258d524f8c9da88668bd3211c41385e910891dce0598019119a05a48dc80a0801f131434d80a1001e06ec4158773281648f441288ee8ee720ac05084c5016e02cc3b9830510e650dc2b04873a47a02823b9c82b001e06ec262869b0ee645a440387af01420c149df4773814206ec4b88305119a) (ReplayFast.packedGroup 6 0x14942a38fed05ae3ee434c847920551a662a3857685af0b5c0f2425f8d6a1a6472b8e391cb21cb472782b919da1aa412f469986fa1cb424b8761098b392473f84c51cda11bc34c47618d260794174875d8fe6314235ac1e50d6a1a4c0f282e70e8337343f98dde8e5b0f6400e46938b4a0792326c001273a40aa12fc8590d6507960f282c704bd18661ab93270f521f8c42741e5803a079430c85018c7247ba0f2cd791ae200746bb825f0c321404660830727ca206c29b85470aaa18fc6b78d6b0d4e0792280c0b50a0118666b88d791ad21fcc6b344fb8b3a548214fc635053d0e5e0499510803b007416383de82ef14e41cb905724061e040bb8618872f05ecad494da803b1cb41ef801d0b7213ec1cb861385d2318a1cbc01d07be16e427d82e918ae007415c84a705d2184c60686a918be16141cb4613894e0bac31a918115b21aa435987ff0f3256942c18b1d2a2a1d84a4944fb9af235b425382b9198213ec280c8f31ae913ee15c8cc10d5218d48c0917715da35bc90686b302fe1ffc9ed87b70a6e524c9a78d7282a300e40a843df85ae097e6a882ed1849007612f82c70039080e32886312af21b0c10181f2803b00746b382e71b99080e13782030ed24c5200ec01d0d6a35a200ec25f003a0f7c27d85010e8202341738dda8a0335b40468d7489f71944abc86c3037207cc13782bd062d0f7e2808d7083e74b240f9898c84bf1dcc00e84fb04be184c1ef865727de486440d83090c561934726881f1cc9193637a875d0cae206c04686928c5718c42ce81af28b2463c3e883f487bf184c1ef86130c561bd4326875d811a39f2326c4a70f0a50bc73b462b800218ac326875d095a392c950909f0522182405b475dab2a33b414e8e591ca6160c68c8bb08c9b56541ab84a70c9a39ec67e8583053a1ab43b1464dab2a50bc3268cf68c2739847288e75094e1d7473883e10c2639bc32b93ef103614dc67a84fd12d61e6a309c4a71cea162c35286130c7e206c1cb8cf48c270f84a9a86130a6e1f3c9f287c5053a33d23aec6512b2a1d742ce93ef035e4864698918f06121f46014946e8ebb39bcaca8cf50c6218245dd875d0f3f084c877425f89f6097c3a0c2e71ba5097e27d801d0e82097c35a879f27de14dc173880d1bb51e7e1ab82e71bbe376c98f8dd884bf13ec12f86b585ce373a12fc01d04be1d0435a82e709f51d3e00086310ca21a2405b862b0d864aecabc474189f614061738dd689f700746b88d791ada35a4253835709f635d43c28d6889f735b46b481170f12201c9048d7304bf16740d781538ed21a8a00ec153003a359c17382c71b99007600e815304be13ec28045c9894a2322280c2e7058e374a27dc15309f61404046801d0b92097a280c01d02a6097c17382c71bb513ee00e85a504bf35d46b8825f1ad1054e00e81531c7a39246b38e451c723904253858505ce373415c8ceb0d520e5ead2881c850f0a7497f4153803a0a1c6b48e4d1caa394472c82e71b9e16141758b17057233b414e86a902a612b472585010c7e0e5c27d45019cae393472a83e10d861fa4a9184971c9e11bc306914489f70f8472b8a150a021184a808537135e393a1cbcdcf057233b41f082d3262625ac3e741538b0a0f843a0874f0fa21e7c98982d322e905460a881530da10a1e00e8287072e13ec73282e71ba60ae440fc64d19e113ee00e8287072e0b9c27d8357267a39f415c869399f21936354924e89f7129c3c28dda872f398473882e71bae39cc73a82b919ea1aa4aa282b919ea1aa41758b1b07c2129c0a682d3072e399c23792ad0d6614dc3ff94a90d850e5e29681e103190a1e6ba8d7104bf35b4046c4a70f09007600e825f011a524c2ce81550d45097e40f84fb0c9a1bd42dc835704be398c73d87b11fa61a4c927425f86ae43543dd88050f624824732401d84be1a841438769104a524c32e92cb2872229400e91cb06820e5c22c9132904b02341434823804a555a143c287103f18341cc47f3a8ce22a21ccd1ad218a463c965428784be128c1438e491ace39041cc8e42850f193414386f48ed3505428792cc850f097c32684a306fa180c17487690b7231741ab828721511da61738dd70d6b377ca178dd88c9b35c43f98d6884bf29f412f45c985ce246a12fc08d14fa097c27dce3d1c92359c71c8e411c86129c1ccc5830d4a0b9c6e692090ffe569415c8cea84bf180c12f83991ad2394472982e71b9e13ec8c78e531cae0bac58b852d092e393c23790ad227a0b4c16790fb223e188c183914f044e172c87544fb9cb239342c186a51cae0bac58b852d092e393c2379145215a13ec16894228733180c1be86b506ae42a41cc864d094e0d5c2e446b59ae239bc7398e7505d62c6c2968e6710b24822326ce7f285e39e22e4c7f3029e17241438b1d0a5a125c734846f22590a1e2c190d5050e1ed22e4c3570b920b9c6ec45c9a1aa0b9c3dd8ddf100a4822143c2d1059e1b6488c86a50d5a0c1c67e425f84be518414383f48b03118429b89ae89f318348d643df9c9a0e66732942f1cc5097e35a88a5011a097a16bc2e905ce30ea12fc6b50ee622941be87690c0616e4396860f094e0d5c87984f9215244a41ef87f305aa0b5c88c86c10c5e44dc2c085a304be1d8ca0091250b9219341cc47f39af250bc6b947c98a9a4e4c3f447739ace))) (q (ReplayFast.packedGroup 6 0x1b2240ec327016e07ac054932c8fa3007402a878100bd131614884c48f031d7434b830505be1b540eb8553064e15f433f86c88dab491c0b44697860a1a5cabc80468a374a8444444d1860a0b84193830103a221ac36244c5905e21ac36a40e1860a517c91e405f80be134400e8055060a4ad4070405f80be007402a8145860a038691e86c5060a16b416f405f80aa0b14268837d003a015418284c5028a48f4362948f125e14dc28d8171003a015418283190572224c16f88cf28b618340ee830101c244c484690d31f7e0d6c02f451b9ce6399c7208e6108de129c95691c507c21a9473894391cdd051626884c5028a007402a83050572224c16f80f70c1a07fc89087f3211a146c8774145803a015418282b905be03dc0a2474183ce15fa268c01d00aa0c1415c82c511260b7ca2d84d10e8245dc31a84630c1a43bc890908d054a2b641788c0c8ebb151c91e474180aa0074997830505720b1416f945b028a224c1be860d03fe44c48779121211a0d5c28dc2a519d513460f0852d25ce503c2bf82651061051672e8cf5149e0444306908c80af14b428d4055828a007402b878100aa375c30192b50e821344a0647419b9a0d5c7fb8dd28deb4d3c13f90dc89a318c402341f3a69e2c7202ac781003a20743c080570dea0074268860325424dc4164892f008e40d432886312af2168c361889f086650040f986270d4234ac009805489a31e0437a805709a2180c1be801d0f360b243e8812d05da1d02268c7810dea015c73384d11636070c3ae44d19776397400e879b12da0b243e88a4f025a33d408891e31cde0894908400180021342467c0011ea523360008ffc919700047ea44c180021302464c0012185231e000939288b7000422d48bb800256aa455c0012b7922a60009584914f000474b436d80020db2239c00108e5227e0009546912b0004acf488f80022892445c00125652226000909e85fb000417e4887800227d2135c00104d5220e000925090ff0004aac47a180021e8243ec001243d21ee000922490f3000481548778002528a439c001282121be000953c90db0004aa9486b800222ea430c00129f5217600091b490b70004a97485980024c8242bc00112090f8e00083e290ab000447f484d80024ea2424c001268d211e00093d6908b00049f0484380024d82420c00126e520ee000905a9073000498741d38002074a41ac00124f520ce00092ba90630004942482f8002475a415c001230502fe00080be904f00048b8402b800200aa412c00122b9207e000916a8deb00743c086f5103b4ad430146f58dea206e1768c628deb1bd4aa547d1861a50b4a1b91790d891f262c195e08f03015c00e87d11bae1f2457f957b122637341ab881b14621f146e884790e0a1e046ec87970cae4fbc90c896d2b8214dc1868dd3229218ac6ed481b9b9a0d5c08084cd0f0e1eec40d8dd1267243546ec481b8e0a37649f792190a6e0c3482c8cd68f8b00043e2480d861a4b523e8c057003a552c30187c98a5a4cfc16147c58a9a4b543f4831111761254aba44cb80024a842a692d512da0c4447f957526e50b5e3d788f080af015c0a2c9671b9d015e3018057028a37746eb801d1baa4ad430c8dcc828b015c16b8dd712260b2451887c515fe04040a283571b9a14ac8bb86490c6a37446ed934d0f0e1eec81741459f362bfc080934d0996374425381451ba51f1600e8dd722c613e46e88dcd06ae3e6c45747ad851256ea3cdc311295e1b1a3aec2c9163607b4ae98a4e8c9300043e440578c06192416b801d0eba4ad43cd837d2a5a0b2453680470f5a24bc2d186bb0c0e524c32e859d1a621b14351862f09ca015c2f645a38b46546a3d6c2bd025a1eb471f8e3b19d629145db8111038e0a2483891e120b91eb61ab861920fa396c526811119e51e6e00e92b51ce6399c720846f0592293c0e388f10f5a1ecc36e875b17760a24476475d8eba0b5a34dc30d0d3652323aec2bd003a29b416482ed2a9613e41be9163025a1d066288c55181a27bc1ab811120f90b5e301875d05ae007495a874105af007416b84f90f350b5e16b87e90a9a4b9422895be8f37000416b854d0fd225149c942d785ae180a3b9d51f20a61eaa16bc2d70ebb14cc296874085af180c16b8741256a00723a0d54d098a1bd43a044c5892e0df426246f585da1d7216bc2d70c07249c57f82f118750b5eaa6801d09f20b5a28dc001127513e696782c285af553435f863d05ae4e74acc84f885af0df4301952706ae44c212fd42b07ee13d40138126803b0b5c163801c83cb151c28c8dfd0a35007600e825f0a0207922d2c26f2af107960f286f50b4a566c0f247638c1254542ce8761a34617b22d2c25f003a1cb42d286ed28561c8a2d2c01d04be0b5c39681e50b4a0ba46318c5118be315415c83570b0a12943538c0d053a3f12396c527267d1ad600085270a8e3fb44d786bf0d0a1254240953d24911a662c186ab17611a4e1598e3484bf0b5c163825e8acf4bbc28d44799b9a22bc6e8425f83ca184c12f869303ca007423c82d70d3214dc2aa82e90dea316415c8cef05d21acc3ff8807264e1ebc1a4856708c2471c6068c5f18aa16142f44699a7ca0ba437a86990d52303234cc2e90d661ffc3e68525181a02d462f85852b4a128c252851718aa0f74a6e863f117d11e6000801d04be) (q (ReplayFast.packedGroup 6 0x265e290899694fb14c4a6484d3096e20aa527d2a90bd528ce1788c46944b289417393f8944b31341748d6293eb18ec8f749b5983e0ba466949b1a6221fe4a8849ad85e20bbc5af430381720c0c6f349a985d60ba455049a585ce0bb461849a38baa52ac363448b891615f24cbc6a10a8e3c2cae04991a236262e01d81929313558496c86c2930b0d94a81498393264abc32f83f491bf0c34a4693a111bd2606020819292fb17543628275056d25ee033814a91470c4c4514051823e01422a4c5490af508869d0822092ef4a4c9bf818a92eb02ac94e49738486099484e497198860bc4583496f86de526a4b5c24304ca02a483a49679056166442d49658b323fc24adc48d08f602fa172d48d08c60b92468c31511a1255617682ef1595254e4e68a5d010e27e24a8d3d500760f6a4a6cc4705d235724a3cc4905d2357a4a2d2611e5d243e55d890f05d60bc4611494388a219fc24988cd064d13d625884f492830744293815b0319155e25c8556927f07740c6493ba37a011c7dd44b389661a8a49cc47f092602fa49ad247098524c61768c2e925b03dc16f49238e06007248dc6bd0ade1a2248bc74905f9244e19a949486ef14bc412837709b100fe01f814a921f0bbc55d49098d7a1a2a482c3a10bd523be22695988e83209c3a080be9107078c44142e5861a50b415b855301ee04a417280251a8d23b629680570af2154c41348df85be03dc15b476582be1d9246bc6650cc602fa3ddc4bb08e51d860e088f08ebb0d5ca3a46e38c72387a35ac4890839184e9a084b9098b516c27742fb83fe179a140c52b24bd08ce29681db260a0634140816f0295089e3b09306803b235c163801c83e743749a7401d8c26235c0f98305003a13148dc823318c6520472482fb1642021c73692191cf60b1415c889314ae516c67e8227177e18240e082131fbe02747fd469b852247aa309c61304671ad40f988d7003a08cc182921911261a6c371947b0ad51b8ea278e628d37007446b82c503e60ae411984c505f60c1416f814d112607fca2d9481243213dc36a80bb291e52bc46f922107f20bc434d46b583e6235c00e8233098a0bec47744c5a9020c1417085290eba46e435a84c5249245b454581688d6b0c142a986e30d925674193469b962a2c7456c8b1f1632270455383e10222084c832423383e608cc34d801d0f76566a119c69b11da08ca34dc69b2b361ad247cc235227d1ad634d823384662bb234dc01d03e6235c294957b0d6a078434d818d096e2382447c52911f2223a47fc04510490bee29882fa911f25b444748f98aa6410a47ad3ef2b02577a46bc8d702e2180a476c1f30f76007246bc8d703e600743dd8aff05da2afa3ddc531267e1afc02386390f75235e30181f3003a55ec46b478f829e1e3a0f9c8ed058e07ca26fc58307df1ab426f41f391da0fbc0a281f2912f0b7c36385ad0d89175687386c483e707cc175823385e230920f9c3ef11ea2c8447682b915b21aa435987ff0f6e1f3444b8305112608cc0f986c50c7e19742ea8b1e912f0fbcacd8aec89bf137c44b876691eb0fbc477cb1b05e2316a476c3ef0c0521ee2918b46903b1974365448b815602ec0f443ef87de207400e88ed281e0c1429888ef256a4b9c2bf8ec30aa2122c43d48ef803a0fbc40e88ed281e14c426c80438326010c14d48eda65214c40f081d123f20382444c55d017d1d36298932909a612dc05044dd82aa1d32122c4dd0489006600c8f4d0802101c7a5481d803a222440e474d8e9a1b1a183c3071f2e21ba475c55311a92386876921b11a3154c3634889911247c2450c55d15d5222629886bf096612dc050842d293502860508190903b1eec00e461b8dda186ca6e47bb8a624ca426984d9096e12d41c087bb0086028240dd0ed291e486a3a6c74d21d91a6ea889139273e02a405380ab111116e632f881c87df007429885b91036228495a91f9092e0fbc6ea8dcd2a0a0b2434d8ce50a622344844469b861a29b4a1b948a87df16e440d801d25d2228495a863d0d3614c48fc82c907de533c0a682ed11bf31544f78c5718b21e3c60648a1803a16e445088df1bad228600e85b91142237e27c88d691b3405c05f81d324f2015a450c01d1142154c2dc894511b254b446ec3e300ad206e00e881b1bae23746ef481b803a552c40d88dd8d721ffc3db8531127e16c246cc01d11af526c386804527d52286298869705da22823c0c31324a916e62dc801d0a620af435f88d705921e04a7991268f031e0436348d78a621c34a4d84b5008a0e04212842d2bb205540c847bba9fe0e022dcc01d29360d242dc85b10f76201435c881b1bbd235633386ca91a703dc8e446138c2635e2468d45b23911e063c09296918f014415b48898a62405c8f881d32a16063240ec8a703a64ffc05f47818362533234bc8c70d85015605d8666803b0154163801c80bf154c262953910d5007600e805500be1a5c00e80550f02017e02a82c500aa007440e923d0a6e017c9978e4f1cb2291c9f186b9162e201c95a87af1111207602a82c500be207472548899c9e395c02a801d1c72532c75a481d80be291c00e8055060a183415c82df19da04443e8d45b2119017e00e805500be1f4434bc697060a486444982c50c12207405c94af24424cb240ec30505be224c170881d052220bc43586d50ab2) (ReplayFast.packedGroup 6 0x39440988047186e0f7c23284710cda19cc4ef856d0c8a03441418899113639c2042ce5102621aa404286b3100a1b7440387af1cee0d6448887ff0ef614fc6e88de308d24e24a7083510376380c20785271c1d14fe35988070f5e201436e87ff0f0605c48e180d30a7214fca14852711862434a788919122a37bc9b784710ce619142b680d11ce124460b88df3124224746e78b1f1bc214cc46189111bfd2c7e6e7891d124205c4234938928fe500c2a0853f1bea149c4618dff2afe39ec339435986b229f6023896f963e31121acce7706b249d435486b3100a1f1c023894713be554495c8c3686b339dc354808514fa011c4b780471aa6277c35987ff0f0605c48e180d306920d6429b85410a72310c9ae8c40988735641748c429883081c35988070f5e1ffc3bd81711ca204c435b88a90f4243c498e83dd186e23c498d9519021129f60238d5488f31e0c23c8df91c0e375ca788de888f31e0c3db8a7d0d2a11e253ecde119b6373a4b7cd5705d23102459cde328ce37ca042c8770d521acc3ff87992652526c1a494751166021470d48b38f3a25bc6f48e1b1c0e22cc70840859ca214c473b88c3010a0dd453e40858d521acc40387af100a1b743ff877b02e204c448680851232378c48a8def1223119423892170cda19cc2b685411cf5021629893892a0a06ec0c98085081e0d2453e490d921a24446ee8dcd2a0a23c4abf8eb50ce6066c2248e7b8c8a48d273bc8f3097d39d617782ed137139ce0e58b00837f06fc5a44a89951211bc52f4e718ada47140cd92329cdf09fc6484e698be608146af4b89850631024efcb5f05d22e224eec9df249e2772733ce8508de3b4a732cb8f249e2e32731caa505e22d7a730c58b04260e442e94e5d85ce0bb45ae4e5b853a56c272bc2e713ad395629988c29ca748740ff82dc9ca31ac41654e4f8d5235549278e449c9b011c6254e4b9b76493c6c34e49808e1aa45128d55128e162c32092c720d619bc1ee824b0dda308c62184a72b49391617382ed184d354e61e82e91aa5390629686489c7b192405887d49c671904abf48898abe2222151c4a50d520a8a70fc1111c25385617782ed23862b126a3c12b025a4d5c71a80250172351a561c2ed05ce30aa388c2ef05da2b0a151c58b25fe0e442e982a30e21384e846812d00d606a4700d0551f7e04e48694863825a4d5c05381a910c537f625292fe9bdb0bbc1768ab899f3297474894fd1d392d2658881c716912d165a29409214a386a453cfed114d1526290854892cb16544b2469b8c721a6a183c305060d29f69e08cf890ef4f0453e454f8a9e54fa1e0c3c110ed008e011887699bb039c77b46b7804e1ada4c2c59913091b5e25a8cdc80930edc02440c988060322170c2e10dad22eea7288ba801f1aac0074b45961627340e38b449bcf379c17592389bcf2bc41748ac2959f2b3c17882e915f12b3e61a82eb159d1a569bc869528e127ae17682e713d535566b08c3f05d235526b0c2ed05ce30a24decd6105de0b9c4de4ddf937e0bc44f64ad795ae0bc46054b09a4462c22582cc4105e22c126b0c9bf05d6286a625cddf18960ba46b04ddf85da0b9c61a45c9961e1724a5c924f1bb730fc1788b028b9316a417682ef158a1b6c2e48ac2961f2b0458082f118792b0617682ef15811c6e38d8c4b05e22c3a38dc2ed05de2b3a262c52509721554262871a9bb344747d283b5223137561d184b11a55374e09a908c88e74ebc25c84729af3024c10b4d77895a56923edd0af20aa434c3ed8fbe90830c4418788409aeb3f5c6f94d73a95a1b1a1b8c371104a1c326b8cb7705d22d6a6b7c9d716ee2e4ca7e8b90935326a455182f116b935b6362855d10dd35ae35e927d0d4535a62538fc4959753e417482eb1595359e4fc82e9144d358e25295a50ffd30de0238a2492f3415c77644bf808e25321afc35f15f60ba4568435f85d60bc461b43478b3e0e741af84bf068d07969ce854712f207940ad95929abf55dca7594ee9abb076c29693b09ab714b40ed87f12a2235460c693571a4f00ec0a54cf9917644e267bc2cb1362417a67ac19123d22332453c547273a1b0c33288a6903f03ec415833f80520cfc40f4cf3825612dc3864b7d8d522df2678c54d25aa0c842be4ced9fe61a8a672c1e724aa02fa66bc6650bcd1b362c985910d99317e23e8c5f0fa93306aaf8326997f11f4248886f0c9a154c92a882698c7168426347d5a5aa1f543f44c5f89220e8c96a854d0fd24a442794c5b86e2136262cc2df05ba05641f280be836b06d43634c578d521a9469e4163897a04840b180fc8cb311fc32c868e8cf30c2c0e893dd03660c9c33c86c8928f251c17682e7186510de31b848506d656d480687270b3210da4d2c82f0d1d25364d2894c98ab155c2aa959298a70c44a47405f8d82017a545c6a515153146423931c989b50ac20883d6946725545198b0a959b313456682eb1865313617882e915ed30ee4d68aa517770bb45504bb1968e2b341768b0c968f0bbc1788c48963f0ba46ad4b1d9b0636748a48da48fa7155c25c87d329112c6e01384bb1a552c660dc81b509e52bb60ab882a95d72bac17682e718112bae65f82e9181515260eb854895cb4fdc5044ad986122afe49c831f0d1d2aeea7b881e92a30e842b04007800e254247cc29d11f12a2e35386a91a4d)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x151610382050a7f1654232d1e50f7621f220bc4cb0466001c01f86a90d6620143e387351cc64dc431d83c118a625b45d8895b0ee508ce265803f000e3944299853f08ca076c982818d082e05bc119854b27ea120c1fe854f004e486a232c007007e3dcc265853f1caa1aa435987ff100a1b74128846524ea392229fc1cb008d132e29f803f000e14cc80b86491ced03c695c803f800e1aa47288131007e4f1c6ae84cb0a8a1c4435982ef05ce2b0417687ff158e1e0c3cc80f08e3317cc6af45459ca2001c01f8d5d278e1aa46ed8b0f0eba244451944cb87b200fa20bd2f10a8a105c98444438a9a132c056953f091e110a265c54d0996564a221d55526724b542a687c5252e110c58c44bfa5e2151425c942b09d909464b782e7126100fe00386a9007e45a43ff82510f321e0c728813105de0b9c1768ac1121e212c25f8711249e03c45198ac70972081c35ad1bd02ca1e8435144bf896226ac9be840f1465094601f80071ca2011c8f986b523e605c48b487ff0f321e0c354813105ce0bb47228d61185e03c40428c2d144a149c46141a1871213fa078c4a720ae045c9a883e109fa00e407881a10e3100fe003803f04a212fc488c6a9161e376c35987ff0f32243c9b88207237a05349a8897102ca20ac3d0951a897f00fc00384b11356103e2db86a284a31aa4023800723e600fc4ef86b3100a1f1c3ff87830ef635546a984bf186e55444a38e6907be11941a8846b188a103c1289364897f47cc6aa84bf07be230c1a88527022e310a25fce690bfa251c109880f21dd0c6e6f081171bc900fe47984bf1465001e48c8911063600fc003895503961c44177893b0fae0a548429111022617cc5d849559232244418d803f000e2664abd871112771aa435987ff0f060bb41778ac1124e53c45624919922222cc0034911863624440e5831b1ca2076c296818d12224ae49ec8007007e246435486b30ffe53d44a64919858650740ae82090052130c35486b3100a1f1c1768b6d195e5544a438caa92230c6c728860383b614b40c693571a4e4c1218dc603121e001c18d860311664dc435480070d6620143e387ff0f320bbc1768ac9158a081c10291bd154205349318ac70a4a1c844618bb12aa21f5a459c8f312a91dce2c594768e43165446546039cee001c18d80470d521acc40287c705ce0bb472e8c2f257230dc7f0955108e230cc2e4d27518490c6e18d890f000e00fc2e4831b0d521acc3ff87990f064dc417782ed0e222b045648ac51c2a53c41a48603040e2a848de814d24c62b1c0b287a1263a1adc568431b808e172401f800705ce0bb47228e5d158630bc18d8c370d6f11bc7f0431b85da0b9c02386a90d6630bc6aa87ff0f06470c1a488050e6a51f446189470a4e455c616831b0ee5172601f80070d6a17244aa46b5808e393c25f46959b22148e9278d80868b1adc26087d911960d14015403f800e394429186952ae214a426c83750d520d24a3a89550a52076c5f0803e8d2b1aa429484d9069251d434a852909b216fc35f469592aa14a40ed8d51032510d621a852f06ea081410380008a47001c35486b30ffe1e6434a887705de0bb4487884b158a2b248de814d26ae498c56385232276244234ac0071cee38144aa447983b61ad2151cb31166a0e4458b408588de008e8a59364800f1aa404288b30d2a008c15186b30ffe1e0c0038b0508f2376c30182f129e2072c61e44798d661ffc3c18b0315fe53c47394181923211e2003c6a90d6620143e387ff0f061c84582891924ea17cc0038ddb269a060480a49198fae26b4aa88b468e432c4455284790be62af414a828322210a8e99485290e1a532426c84b706ea1c844154023927622cc34a8999010a008c58286a90d661ff43c688050f8e246430182a31761266631b848f0bfa49b49379231298a52149148023253924ee34a8637268a22ca48ad11307a51fae3f58d748e434dc439048b39166021435486b30ffe20143fe87990f8e1e3434a8915160a376c4878b090c064dc41518bb1040e165410291bd1196053493189709233373c6fd8e61174924563cc8b05121e2c249b891bd029a498c4b8852302ca2446a64882a91671a5404288b312222c1435486b3100e1ebc40287c70ffe1e0c3eb8ddb16124d347319551176249d4587951911e205fc55e49118d521acc3ff8783160a17f431b8ddb121e470c9b88349040e4c748de87a102ca230ca76890d886e14d2459c695010a0dbc26a873d096e20ac48780ad12751a56042853f91e628ca27fc213209d11e65528b112aa22c320f2c985105500fe29681db293652f401f4085810a39440f284278a5a076c0c9818d26ae052c0e5803a86b314b40ed89a7031a526c9ab837b297a535a0f2c6a90d661ff43c688050f8e1ffc3cc87b7010a39449d6852d03b6109c27f818d03ca11e400e93d90d2a381c4a682a3283a0574712820906da00a400141e5810a14b472881db0d521acc3ff84ff031a20143e389990fe2394404287b70f32109c1ac814d0f3214b425294f51c522eb46f4955122ea38940f28e1089ff394404286a90d661ffc3db8799084e37e41618d54884f14b40ed91f12652128c0c9818d293605341a493771c2245d427f8de90a6e109c98443599166381a042ca7d06b239dc35480850a66230c232c6b3100e1ebc40286dd02e2) (ReplayFast.packedGroup 6 0x1ac430582c5040a10a419091af0e431b1c390919888531eac21483268f1f270417889ee8853003c98686b10c1616f42dd87ab0852081c2b68595058a0814349923b0d7e46ec93b88930f1e025c055959922461f12214c2b9001e0b14a68812d24ee10a419347c593820bac50e421d9f323e547b8821d1f451eee98182290f67437c1da90e08853125c35f91bb13ea10a444994d108c205ac0798215138e500c4e447ab801e4c3410385bb0b7a15b415c86b10c161654102872724ae1afc3c3878f919614d421891a32ab617b20f5c0a9017207aa15fc497057e07923c3c60d20260e4405e81cb0ee91df6018802f1fa11dce7cc8fc10c223ed23b7cf8b1f211db680883b9201100ce01990068ebb0c7c364456d85722672282c6a115750e46074926a86573d947e142c388b215da0ebc6c30d8a0c2c0eb42bf814602c424f41d788b214120bbd0770e06125c21292bc827733343d38c08801f0b1409d82c7001e397c5908e5914ae040415c814319fa044480d4143825a38d405c80a703ae0a5c193413f8222350a035cec70222347a007c13f02760b1c15c800f0b864e741ec838b00d60afc0a181cb0722384c2b6811102ed050e1618143211901ae30685a903960fe403583910ada0cac0bbcb3d17ce05dc74c432b82220caa2b6cae9170e05dc687438b9c6a481c363432ba10e0eec8f387df2a520e2c0388fdb20fa41fc195908887772f441f08bee872329ec5328a8508d60d44a7883e10ef901ae5388ec717be347c7468ed100b604441f0908700d63ed2007c60b0ada08140e5822307b20afc1c890ef1c26003c6968f0904262f9a007c111001e2ba21c8ca7b15362994542839108d60d441dd456d8c160afc1618e13028715b459e81431e0515b6252811128e2350a161ca7b28e62a5a15fca711d8e387c68f413f858e2a7c5ac8f0f1dd604049e4878b0e2a0ae46a78c070222016c09f400fa7921e1c3e3800f1a122e040bbc05b0585050e0808355286a4fa209dc2b9058e04ec72f8b211cb239b452b8cfd03824f24080944682770b1c3ae82b90eda04ec193827b02ee050c16382b9057e2a3c5a58bf50e264f24080805b0f161c5409f42bf88e24ef420b4177967229c476c81c1057d04ee15c82c70eba1db40dd91af064a499415f814302ee2a3c5a58bf50e264f24080805b1a8a04ea0bbc4a528e211c42b6910b0f521e0ca788177156e0a0c44b95a682ef05dc9e48a85152e27d453242bf94e23b647638d1f17be11c415f476d8eba1a4c182876d0ede050e53d8efb167a050c5f3476f8ede2d2c4e98ae9156e11c4088908923ce01c4709476f8ede2a3c38990208edf1dbc0a182eb173d1dbe1758a2e8edb2ce41758d9a8ebb301c73f8f2d153e2d647878eeb00b60704080944927911c6e0d686c68e272a3c0888d3a8b9301148b0454f9e523be41c88e6a882f541c33941418e3605041dfc2c5058e2d5c20b84cb0572153ca2d91b9077d153e5ab84b109e20e8c99183be89970b1416382b9082e26cc2a784cb1e55153e163854f1dd1171e08083a309e613c429b84a32402482a2a7c2c5058e2a745ab81c10202105c2a7810d027a40dc38a83210f66171c363454f96ae0bac6e4923d23724c8c7f9928089bb039c24e44cb8fd2153496a8c5f2a620c2c2be84bd024e22d44364427a73a32fc2bf95e90642339220bc2c5058e301454e8f0d057235340888b571e7e105c774842719e655c42658f3b042641a440c9071050632ea265c9b3268a000431e4427858a0b1c54e8b571e1a0ae46a68417084e3ba220bd0590a6e105a23cc86d0afd109e16282c70572109c6a6400186de081c47386bd0001109e5ab8427028a3722213ca9d1e563c343c793291e3d105e91e83bf85d637220a0c71b058a1c6c1638a9d16ae39f415c8c0500b60504ac18fbe828335346028e7d153a3cfc30684171dd2050479585bb2689050602d8471038215b43d587130ede05041df8111069226ac786441780b60b0c75c863b028645dc79542c388d60b0a0c3d1af24c9050e23881c100b604042b6818702850d66ad0957e85870d4408083bf0eda133212cc4b709b903c64978c54800f001c1198e5104b235740784259800e08cc12c80f1084e394212cc00704b2338c1768c1884b3001c11982c315d503c60788007046737b456b419b95b62b843f98adc81e3001c0238aea807f331466687f31985001e003871b01e200fc0e58e51033603c20c0d3c706b10006102800081e303c4003871a81e3001c726403f800e1c6c01f8007030200fc1738007058603c20cdcd5d0c0506061768cac81e30bb461a403f800e389c38d82c3000e312a011c46f2afe23c475a8673089209640cd9234800f1aa4003803f03021acc40286dd004608cc29580f105de105c8ad846125c903c6003818101e200fc01182330a560bbc4348648882f212c3244233804600fc26580f103021aa43eb82ef210a044c9b282ed17622b2493a8471124d008e7288007007e14cc999803f099603c40c08047186e1aa435988050f8e0b9c17682511cba008caa884710b92251a078c0f1000e00fc0c082331caa4dc431c83c118a654b44ad86a90d6620143e3873505de2ec43b98bba8467060401f8e51046603c6078890e846722cc23c8046830308cc48782330996001c20b93710d521acc40287c70302)) (q (ReplayFast.packedGroup 6 0x25a42ce827503d618bc28391a306fa41da3b6c9d705d626da19bc1ad058e003c15c82c5066e0814397949923960c9a397c3eb0c66165c9579049120d0cde00e8fbf21a6415448c867702fa405402091fd066e1b7e36f92d1013d1b7e2ce92b101150cde8d1833720ed19de4e689d31376271435490b0835b003c33b82c70c1a182c1028321035a49541204683a55e264c1a1901e8cef003c33b82c70c1a182c1028327239606b233bc00f27060b1c306860b035b19744c94033a58a00cc0d690768bd7495c9af832680c301845b8858b16dd067e93b87aa820f116496e406196ea2d9c5ae8b5b16ca2a2c6b186b280a71a1c03089e904262752007c2c52b06003c0838053064a067c347838723560b0ea4a8922833f15b40838053058a003c0cf82c30c6e081c84582670d42550c3d042c3858a014c083800f033e06b410ed077003906b6954844d075a51f48d5419f808a4ac431b88c304ce4634211820e812f52549c2833528f9014e08382c5001e067c02986bd0c6e18e48d5837d06460e9c16191ae80a7067c00782c7043a041c34685eb0c12081402992690df9014e007819f043a1a342f59385058a0b1c30485bd224616cc10382b91e2615b408394790cee029c0d481ad012e014c3c74677801e1a349c282c5040a1afc09686770d06232c29a468383ce21aa33bd123058a072c8f791af03d646643c7883900a7014c1308b8b05d62a9a029cfb71f3a3eac7b88f4f1f323ebc0298fbc84c317bc11482608bdf40ec09a90688bd7003c0cf821d0d1a17bc2ed901f248e46ac26191ef003a0df4891419f820e0c84162800f0d0219ec073819e8647448c00e4267a31a1fd210ec107058a003c14883230d0619f40cfd1890d91041e162800f020e0874193869324ee067c1c3868f23565254342419f801e0b14083821d064e1a4c93b819f212e1e3c83b80452562230c3c7861120ed067e10e83270ada041c91d819f04cd100e82a90fd21a63efc80a90ef222207dc0be877d0e5d099e00786bf118619dc8d58a4e833f003c35e819e843b041c16282c70572003c18c8291063e1c9c1478267265a0b742018013002e0114103812b003a49dc83b91a307564aa41d384310b8602ec10e81670eda08544a98ae513a623cc4e74403820e0b1415c86df0806003c08382c50bd61ecc31b8689270a1a16381878e8bd7003c18f921888070c7c007829104ce041c16282b90d0a19fc96285eb0806462c3644403a12e19fc18f8291080641dc3c786df9c26043493b440388464eec36441078dbe0c9c182810680bb1df41bf825500b90dfe880910a820f003c36f8327058a0b1c91d869324ee46ec18c81070026005c0228041040e182400e85c300c2448c8d183a7086202ec0b387aa80c319a433d92a525520dfc146802f1f0a3e747b88f991f823ed40cb8060820f003c16282c70dbe0c9c34992770806041c3b986090c6e1a349c291230f1d1dce20185ef0f8a007404b809f2246176c34d4107801e0b1436f832724761a4c93b84030cd20c6404c878f020e17bc84b828d005e3e147ce8fab1ee23d3c7ae90050072065c0be80ef2455041e00782c501324a9433d86df064e48ec3499277080646ec3348319041246ac0fa92a906fe0a340178f851f3a3d3c7cc87730fee3d7204cc10701311b7e16282c70572003c18f8727051e19f4343932d05ba1f5c0098017008a081c0958609003a49dc89185d7074e1b7c35147d78fae49dc90386c88faf100c3e2878f22464d5436447c5880617bc00e8209248e448cacc91a50dbf02ec2518167042a274c4e286df13991ece958873f81160072308c42325c517ae33f88ef0bd5158e209950e899b13347ca403388460df2017d30304aa01740178032899b437c1dc90e88853101459544038b7a4ac2029c24d00a50dfe2099430851b1ecc7ca41a59f2a43841db90e880bb0334114828d0e7e01720a1c2c52b05003e0078145159d030e48c9054801f0b14ac1800e811744c47df90770772425c8a6400f8116212c16284291f7e081c2db85bf0572003c0e5814323820dfc04f8907211a415419a90150efa451c09a80c308064154077831924be46348c5957d21a6069410a922a801f003c162884b011616fc35f82b9040e0d2410284291f7e244487e88930ac61ae43ff84cd0f06379c48c91c31491158e2578985084610643819147292a1842257c37f092e0cd4381408b90960b142148fbf0632081c15c87c50ac6072c0a1809f202a022c82a891913de12bc4e047c590960ae4162820508523efc3eb8911112641543e28919826a384a201d14d0e06100c522491183fe351c12191bb21de423413281eb22420a9412d46118c22454a045d1311f7e41dc1dc91a3229a451c22684050936039c82a90d324ee022a459c01d1f7e44c483b83b9229a46ac954486984524442425c429003a4dd43ebcfbf226241dc1dc88ef229919361dc92a9229913363ff8783099a379a214c56d001e4c34358860b0b7610a435f87d703ce15c432647d78852003c98685bb0d620b1435f81cb040e027c15c81430b7a182c93b87d70afa05149ce850b2b32085489189c08faf003c35882c5057210a40a19277261a16ec35f85210396081c04f85bd06321e1c92f8327247646ec3d5889302d51eae10a90a7138227141a889c28853003c98682070ada) (q (ReplayFast.packedGroup 6 0x74022853306c6134c42c86a103f2525c49b81768187003c04b84cf10ee00bc0838045058a16fc63b84af0572030c2b144cf81fa0df49b4874911fe134a15fcf9d22160edc88141d78a86011a083c02f0c1a16f404bc2b9012e003c408800f012e041c16282bf005e075c988869283af125c0eb92e6857f00bc007828f20ee4aa401389852772544415f4107858a0ae400780971022133c017860b0ada003c0839311012e081c10288630ac649dc19086c50cc61c822b1ca4514aa295c52689db2a3227ba267c02f020e182c1bad12306cf176c9cb9598820f025c007802f06ce4b9c22781cb020d0d9e007802f092e14cc946809684e34c442159510812f025c45941d7889e041e24d80dd2a21025e306802f805e025c19a9495272e0e9a07ec5310a660df204bc02f012e230c07e86fd09a503f6461802f10060df204bc00f058a14c4017853323820df415c812b0a5a149c35e85bd0e9e321c04b927706ce1c0c3fc820f0ebd025e29685330d7a0c94138402f805e025c46188b2812f00bc46192a52356041c00e402f801e14b429985310d7a075ca3e8207005e0fac8458339008e1664ac382b910a20b14415907710c6014e07e8367030a49da017c00f03ae17ec15c899d040e0814a3e85330d7a0b144318053005e025c84b93550eba1a32029c52d0a6205c418c805306ea0c9418f867d24ee1b245238a57149a292429b80d286eb1af4268868d06ce49dc0e881dd10d5014e293867b0d0e13441b3805324ed0d9e4f782e9143900bea3e880f0a66149c891867b0d0e4ee4268802f00a70c8438786c8805f448c343867b051a19a418c9277064e578c01791cb004e3e647a78f9d13260934029427183ba41d20ebc1d70d7a46ac13841d7801e149c29882c70c12075c00e91230bae1a8c1a0893483af003c29682c70c12149c35e81d70a6614b41078527248e4ee43af8219864248620ebc8f50c11003e16295830e5e01141ba800f03ae134c25a948111860e020ebc00f0e5e075c1ba82b9058a1af4297954906ce158c10c800f0e5e133c16282b906ea075c99485290a5e552435e83670ada20ac102820f025a03f40b5874f12d6224a10fc5eb03d6087a3b1c8811ee91cbe0eb83750572003c39e84d509b21a8435e908b0ac6141439f4563a552525434442fb8c9e0bec47141d78ada003c2b181d68dfb12d402286dfa9020e022b1c2050b7a158a0ebc00f06ea075ca40954883af003c163860903ae136233bcacf26fa2b2a0ebc00f0a5213541ba86a12432195c0eb923b0bd919363a589d2820f448c08383a686eb0dd4326820500391936007837500520b1c10281fd03f2183432687490a5e525c49b94410e0519361638375040a18340148611a26241dc3268fbe86f721bc660437586f60074007856d0c220dec02288250cee0ae416283750e1a1a4e24b80c3229a1a1652a8a4508de29321bdc00f0c2219dc2b6837b008a209438684d30a5e1fec0bb46838c5e18f21bdc611001e0dec2b6882506ea19dc15c82c50e1a125c06180c7229919de16385bd0c1918462b6800f0c22069c0098017040e135481384d91c2e125c325c28f003918462b682c7001e18342b1c207034d14361db900a818f031c546846b14b5101e8d19385131d0b0e0ff8f1313250a3e8988fbf07724532138c27105861a22138d2a90439069e41284d4818f11a42388a6281333eac7a784071f6d003e0a1800e8067455475d8eeb1c623cb2007c099001e031c99f863100660c9448486910ca6193c84b90c708460fac10e403381320b1400780c7267e18c40198909064e1a4432786932476425c93b81a720ee276c7df886921dd069e02286108067026400780c7051e0c7c32886310d1200cc16f8831244100ce9c089930066007204cc0c7001e026416383250ca24cfc318868d01ce46340d38563131e182204cc0c7001e1944162800f018e0b1c13883270d2649dc91d933f0c620c640d6868d03f6143410385bd131e4d4c04c84130f551436318876284e30b1400780c7058e0ae499f867d0d0e0c7c0d693830c9609d416f9277029a09c44c783dd234614348918a4b14ae291c253850319de4c5a138d2190c1106b647189930c11069e318864f035e158c34640d182fe26da063c00f035a4dc40688271058a0ae472982750dfa51b41908325018e0fac0d391a3126e263c40f85e0834f06b413880d1058a003c15c8e5304ea1bf41908325018e18cca3681a704ce0866381878f0187030c7df40c7a3fa43bc7df908d20aa405488891211232031c10c427181a206b400782c505720b1c13a92770f1e09c48d1867707d6244c4c746778cee434c82a817d202a01048fe86de84e306b406882c504ea49dca07831f05ba55a4074868481a306b40688321112d03460078271058e182c19b81ad058a09d493b80d10f1d0cde8d185db131d03460d682c504ea0b1c15c8e5304e216ec2de800f22461e1c06842758d2624b2068d123058e182c162831901a20c9c35f82db255e1a0c28684132b1d034693b90a701a21eec1da89b7219642ac0b9904c81a349dc7b18f711eba3e747c28f7b01de00e40688173245509c6163860c835b003c0d68337058a09d410285970c661cbc120827103d6189c283933484eb06b41628337064a0ae4007801d1f7e444482a89190eda08a4877880f03fe) (ReplayFast.packedGroup 6 0x3c95286090cf6149c0d78121102e175c06e91e50ebd04861908005058a0ae4007921d0bda5064960945b1f5a062a075c497000a0b1415c800f089603ac090833d075250ac471862505f5048600782b9058a001424b821d01d7112ca1292a50a4e0fd48c780271a5500be2cd802707f50016002831f064a15b416282b9001e00bc0758121030e09ac1ca81e5130a18ec0e589f506f2081435f853f06061c0c0b183350fb5058e25e82dd02c60b84a5884f32366233c4c74395824203ac00780451ee64ac21c1c56d023509ae20d9048830f1094a09412181d600bc002831f0ada003c0c381e5130a27d41f59503097a1c9c4b2894b024210c413586c4830f00bc3258005005e0874226831f001e061c96292d50ee9061e226800501d215b4007851b2ac903ae2b6800f01d606a40c34335a8b6142c2794303866a4a6c1d48689296d06a62db885a830f001418f800f25aa00bc0c3828f001e15b41628005064a0b1c08d84f4830f003c2b6802f01d60814103853f07d600140c3839125fa230c8458481123616641d492c081d755240754187800a03a4007856d0a36125a08dc2910a3503ae017864b005e001418f800f01d2087496a92a6805f15b4007819f005d034662e8213181903365938b2b165e23cc56d409787763012024c78310a500be002831f058e182490c860c800b03ac017856d058a0b1c15c800f09b6025c0668207040a461c4c281cb0a7e1d4c0f591af043e0ea406881870e063efc888905521de45048a68031045210ec00280490b9a2efc5dc89db154e12a4ae340d1870e256c211883503524674a8140cd819a025c075802f058a003c7b9801d0706061c9ba828e819b025c19080eb005e15b416282b9001e136c37186390d221afc0f591af091a104c4b48835132a23347df9111224243bc8a39151211a42bc06684410235025e075856d058a0ae40078097040e081429f880f1f7e444482a90d321de04e411480d0812f025c1934219a03a40e204bd247058a003c15c921d01d6136c92092771f7e444482a90ef21a642349448197012d03ae007856d01d6067e2d9885a81d70b1c306860904320b1c306802f058a18e435f8609001e0c9c075868d0852176c36084bd248213ca075c2c70c1a00bc2b680eb001d046638192a3051d01762cb863308b5002688890af21fa448482a8009202900be017805d0706003a04bd22d02310176007802f19e200bc02e800f040e15b4102853f012e0c0c0cf87e908a21f52181d3c70801025e007856d00ba081c102809f0a7e00bc163860b012e182c0cfc4950a350176162802f064e491c920943d00ba0ae490e800f278e0c6425f819f237a0c0c36a419f86fa43b40cf41758b3a119202ec05d001e00bc15c8327243a0b1492391ab248205d20bbc9e313ba279a0bac54b218a0ea406a405d805e003c16381770c1900be2b682c50572003c1ca805d02ea111c19081eb235e1d440178207040a0e1c29f840e805f46bc3a881eb005e114a223c2c7058a05d402e83950572003c18c8447101e11ac10384cd092e13d4257828e89eb38042b144cd8c6e0e1c46183270d16114429a86c1297e543418292f9072511ae22990d31f7e415488890ef0cd204e4a6344478ada003c2a282c502ea01741ca82b9088d114e24b8098888f50f4923837d06320c9c90e91bb248249dc3d581b102ce0b34201440f8cce1b120bac00f096211ac20789ab001d01761ca82c5001e05d40f591af0ea2114c02e85b30b76027622386be80bb114c16282c705721834017c66906fa25a41908319248e46ac04e928b07ee017400e84cd005e08a41bf4453801e12c422984d38b661a8a229c00f09620b1c304860d23f210a635e901f0d1905d62b682c7001e05d410382050b6610a4232860b1186111ea5d8534885305d42d993ed001d05d616282b9001e0c64193817506fa487492391ab248249dca1e87ab036205a425c95e5273634aa0bac56d02ea08e68f6891682eb003c25882b9058e1834193921d0c120e5416284db06321e4426b86bd279e4fb480f85d70d1a083c2298013005a01049208169237613d429b93bb003a03040ba82390852016c4e680f30c9a270a214c4d3156d08e67b1844704723e3c7c88f470ede10a211cc64f01de08e4099922a84733dfc7c08f831f1208e47be464f9eda3dac7b78f7704723da2269cab1155e1d2c554445389624a7a0bac1cd1e820ed47e58fd109a605d48124395858a193c1ca91af0ea21a4c200809986fa192a02ecf9501323d744628adb1412040467f402f805e1334229805d0ee204d42a18b7888a702644628b78872b193c15c800f0d260e54200c20725c60faa1cac37d0802203c8778fbf22220e5489844018b3a1a8c17d8505092e13942299147226224f48a6828f080238fa349c64f0ada0b1c0078693040e08142cb863308ca182c35f92d70a691a4e304860d035e167467395b68c9f003c25895ad08d5150e7e68fc9208d111e7ab8fd11eaa3d847ac8f5b088e0e6c3b5908089a740c41da903288d7003c234d54913550316062922a87070c8496a43638c62193c3464177a6721822083c027070503ae246851a8187030c2348471179d030e5f9846b178d025e075851a801f050c163800e805f42249b38f70801f025c00789b10ada003c0618107012e00bc40880452562)))) (q (q (ReplayFast.packedGroup 6 0x1cac1e944a9840609e223dcb3f249e2c9220fc2cb000a57341038637118617f403494ed083e11ec486441f8596001431b85fd29da123c94e4413982a084c64c416b834e0b2c3be875901320b2c54581d7000a081c254863b0d7e0d7c3c38a8b0d66201436e87ff0f320dac957899307ba444c209841f0c7e0f4c8cb8069014e05ac10a876f15922b148ac8ac6895314d44ae84a88efb069c3be8605248e46ac3c782ca830f04040c3464f8c9e2a5a3c7c4c3000a469417e872b250d1df60d381cb0efa12a404c4771817202ec18588ea89532a2c35987ff0ffa1e0c3cc87430f0e12a43b88acf15060f8453147718ee21e3c4298b5507c22cb23c7cee707c23a2a3c3ca8b0d66201436e87c70ffe1e0c56789a91bce2b34aa886410ede27a455c885318291df616581cb040a1db433093810eeb260ca1d92ae8ee7084c0888924895312a45378a83145a4b6c4e844a995161dc42548ec510a62cea254c4ad0952140c0a78ab515ce396c5a847719de23b3c9e48b408edf19bc14189a88edb18cc4c993812706472c05486c923120c9a3b5c09904f32a2c33b41a784f20b2c0028205040e0dbc0d340559c6a481c02a476381564a6213cc27901311d7619091990d8d1d6687a938088f7165c101847b131a3d149c047539db20d5c75346138a4e184a3a5c0ad1c81188e3118b1305d635923a4c4a50b0a3f12397c6c52b2e179a390c4c921891c4e6a08a9502223c02388c7131df5177e6108c930bbe28022d2d4790b4a152e328854b2af1058e0b18eba8e1f46647ec403386fa007424b80328e1718b43138661270106de0db86c68e0b20a441088f710591c0ea1587d28dfb54b413880be8ddf00741d490768dc7007424b83a907651a4e25e91d48d0b0d5c35685831ad1193e50c8a2f053a193a2d7c5af26ee160c79d464f9432299454d8a7b14e21ab4326c583094a3f1a02ac12d0d9202e402a413f827e3c0a0d9d2d3036518be18b85d48c470bbc1738afc8c3f31d465b8c850f9232c22efd4fd1951175e87681550d95086e12091cb0435173e8e58fe90d8917363b4862e84934c5412486c48b3712f427381b3a4821b1a0d8c16b036206cc36345998a6633d410b456d8ab63f3a1f8c3f10cbe189a2b1c6c50a974afc36140c7818e1a12001c33b0005151635987ff0f061edc9be934f1e0a3ac44578ee0843b0f5c10e45098a121b0a244c311108511ee328848908f655e410586c28a871584910453fa69a25e2286cd310d8513d67598f07115e3b8a268c4a1005650ec313862d0cc20902267c4cf0d4a251a267c6b30ffe1edc4a6934f128d133625383570b9d132632e94932b2e1b1225fcd8f249e35fa0dac555072606d4ac944af8b060e42254cd990772132224ed24f15de571c50f449b8b06569224ac94d1aaa1fcc1ca448da3b23062235c21913f10e462539426867b0cf4627833d0721116e05c82432a81114e1ab92f71fa5111e35987ff14664d245d840198a86006409a86ee888336b46cd8e091b41103e1758b4e87732bec6cc810114590cd619a8a9e843308643b18f5e86a7432486783b91f0900ce019835322551036207840c801f003c7a7443babd207a42bf44298682469c8b244238142026c053921a881f0ba41768d64881b30e41738c4e880328946258641128d0eee071849c874b1f7c38143959c8a354a123c623048d0e461778ad2870752bca9f435386a63b7c1a883551d5d0d4e1a983551d190dfe6df837985d232c21b1ca33161e1fcc3888dda867b0bc41768b12866b353c0888f0e864739d46ef431f9dce381476e43038e1629e454c8a6f0e0a2a5217dca7b14e22a5c54d92ed14c90a3e8b283d284f32a2c0eb42718cbe1032135c55529ba1304a86861f0d4507966318c8283af1acc3ff87b715964d3c56641af9b760ba465641a99dba415c78b41879d763ce479e87c91dd5058e1ab8eea82870e842ce875882372d641758dca800b050c00240fd94420704578409991b641e457e400f8a1a403a004c37f1f3900160048005001e010e1389176801f002400288110086001400791f326e9010e1638009000a14cc401860d2302007414790770856113493282168013003c2b680430352003c2b680050012046c1c89311001e0b1c2b6800500120c94021811b063e026407e86bd0326260414d40fd840e081414d853f12fe182c4b285c08133081c02381d702ea5772021c009064a001404c80fd00850266002800901320c9429681218afe15e407492c5089e126a04cc009058e003c0028a39070618342294009801202642b681a9001d03ae82a8dd31f7d0026002800901d64c42004c005013204842b682c5058e0ae40078497040e081429f860b051e0fac2b184f5008e091c19081dd20aa3efc04d81350fa20022090c56d001e134428d81dd10b616cc4b28387277225fa04cc005099e0262075d3b92a210266002800f23e603ac04c800f000a0b1c07593110ada1824306836302420c0419381d10646177c1d285db017e3164a3c827882430b1c30680eb0c120d8c007800526220c8419185db0d1a1af402392471302063423990ec81d7003c002856d1c8200142b682c70572003c0758301064e4a9c9dd92c109e64a2c012801308ca0074304907681d7003c00291f305720c6419080eb243a11aa075c32101d6125c1078005058e) (q (ReplayFast.packedGroup 6 0x40f384c9006e243c428809f043e2b3c127830b1596379c1af87f305e214941ce86c30a6e23cc259937c873b18fc36087a70ace0f7445f87cf100245a445686b2849f2b3c36392550d8a11742ad863f0d721ffc40287cd0dba379c565835f0fe64c9c45f866f0cda0bc41a483dd04f611842188839064d087e2ca8207033b081446541098d4e2df204fc5a5121e0b144878005006e49d4103809f099217cc2ca81b103ce51e44288319040a43f4857901520aa087c01a81790bce496c331839d00561a8c07c875d211a434c0ce824f026604220f3c09903ce16962648acb159e4df435386a9198e0bac56f42f1819a0bc41758c2683cf00dc9ce890f10a200142f985a50c7e19942f582c50d8e0e2c2a980bf03ce0d7c193827b24524ed410c86a70d5228322f5c5a5000a32fc9ce86c110da15f22d2c0050be616549ce86c50bce21b410285ea8993243c0028001006e167432e94930d8a06e41848029003615847a19381114a143c35144279326263c2f981ff2ac5006e32e859d003500a632e86c5292616744288005273a21b42a3823b00520e742f585ec866f17dca31423b8b3a3ea410d823b264a00942614143866e1832000c099006e109c003800510a2000409dd2190cae17dc1858ad8800300dc0a18427000e001442882c5000204ec31f86c30a6e115433b84b38d4e348c50693e315bd04ee22a813b08f30bac1748ab88277334c09d8cd088ab1aa433b4427806e050c2ce865d084e001436186c5061612cc2b0801b8742115400d4427806e109c2d288e2884f00dc32e859d099217b439087f70c1a0e741e183a10f223ea40fd821a828714a40a18007000a214421341438b3a1974a4986c50aa61fdc23c872f062e050c2fb826f035911e632e871d0d8a14a49ce8005197e11e20a1d4930aa61974ae086c50b3a1cbc26483170c1a17b4137839d02851fde319898f09f6239c8d147e19a7e346c3f98d0a8fbf16142c58bf68faf392c6cb47d5853a084c2c5930b2b4a19043a2833505591f4e8b494552aa11f465ce8b9517362e647198b8c8f93129c3f047c59b4237246df8d9b220e362a311c0070c450d666e28dc91b6e372c6c5858306b11ee6413857e8f672dec3f98b788f57289ca338a1e8f2735ec6cc8d9101fa23c23c7c53901a51df63be8a708f0f0bac5a9477d8b7e3b947638bdf00d61a7c10987718dc20ab23b7c2eb15b918562538b6089eb1e0c27a8ecf0c2a3b123b6c7ff0f6e4d3c6ca476b999a33149278cc28ec70bac57447618f2653f2355ccc919a6331c661867d88de500a32cca231afe2bcc3b08daa8c2b160c6bb45d19b4a3674a7e8a268b7f16fc69686ab1a9116fe35686af1e11105620d9113082a0f422d7cc8518ea308465b8c9319760d5c35687488a33308465b86ad0a3115ee5cf82eb156d152610283f68a870fd44c7452183760c846908568883327dc6518c89182e396c61742739032089413984188a2f145c2d7451d84260f840438ff88a33308465b8c392b4a1f0caa84517a69e1baa254cc21196e32a42548c7486b319041ac450b8506190433787e30fca1f343dc95892aa23352284d5191b0d112e3d088ca888f2f7c5e88c0117fa4bb45f344379516111a20fc60b052a2ed4888441195420ba4551440597e22f1c9278bd687ef1e8462843bf85120a0c61143bb971a2e5c5c78b9925da2e421d7c00708190c963a195ce85b3158436140e98ca202dc3449485246203a49b1854284f318dc2fe94ed086d00de01b82c5121d07ae1418e36832f34cc64e8ba91e3505ae144910c82cf16f426a4155829246341e940c585064ed201bc1a702d60b2c0029329006e03148d581970a020e140aa911328620fdc3b183d282ab4ca40d382cb000a03148d5838502aa4a1c8db803d0cb201a41d7849307a10556a1e9329034e0b2c00282d9032e031492383bb02aa09e45978b4f16ae2cf48838b3882ab059c28e86c50d860c840aa821482cf1af40f582150a16059c18586c883d70c9419081eb0d1a20d436443bba3560e14a1e9247000a19ecab0867d07a6465c01e832704120c2c0b391a5042a128c13c8b2f169e2d5c3c28b3885b3151c290848f0af615240f3832110d61b220cbc615267e19440cb85092591065e9c0938306121062062c0052b9a081410389f5115218dc46185fd00d253b4437929d018a313408980b90ab61b244a1851e822721ac4178908818b19443b64037834e05ac1659329000a0c64089924723561814095908d20aa00dc05a876a806f03bca1e8385202a4a1c8988037232e434c099819702fa0312089c1a702d60b2c00289f511520b641de811322260efc28c83d107ae112c1dd43bf86c216f420883f70156337a089c41f034e05ac165932913ea22a416c83bd022600141df8055287a145c28c9131211a40548a38405240914660d3816b040e08142d988ca8a2f299454f89e71536286454784a98c82162c1ac441f834e05ac10382050b6e232a089ca8b0d661ffc40287830f8e379c1af8acd159e26a4320858b0ba2084c089828313d2304c9e48ab8883307ac19343bd840e08142cb88ca85b327d400285470a420b6428c85170b7616fc31991130ee2059c0139431077a4dfc1ea41a790a20b2a0b5c1a702d6026416580051516107c92391ab09861d6425488030cee121496491130832) (ReplayFast.packedGroup 6 0x1c00082cb0a0e180c96a874b0fdd0006000802f058a06d431180490a9655e404e826f11c500be0248001254200bc25c8555274a4b5c9f786c7010e001428d850106165734a02825f2a19021e00081b5005f000402492a1005e4fbc32b855f034e021c002851b105e17dca6040878002012401793ef0abe486418b826f11c6188a017c10d10a20434002802f0092000428d95cd0522124c0a080870d3618fc04c814f0f0e103c2c1826a829f37145cf8cd51b7e20f4ae240998132053c56582e91bce11e45678ac70d520a7424e414f85d60262066cc571da63c8c7888d351e4a162c14e8390813326a40c386b9100a1f1c04c8e05252902666048c332b8a30c2043c09900920434000851b0522001424981412b9a00bc04380cd1bce1fcc565408780920434000851b052200142498141005e0e74ae6827325420fe41758087007e1aa46f38acb249e0bc20a0c63127450436311809d809218c42a595790ca2080c134826f132602dc34684850c1100be00081a710f6012400092a1005e4fbc32b855f0596001441785f7121247e2017c049000212c4100809d000a132495b8203021a0e240178098827b1ab4109885f269d021e6c58dc5173e335457e8dad1b92021c61c402f89624f1c01782eb082211e456584ff159904363498d2a805f00bc57b8af515f21a949be402f805e043409e93e30a6e11e456589a9159a0684276413d944e280c4798a2a821b36c45ca8d811b46332c6178db3010f021c1f08213287a3fe204ec0492902012410186228093243c162809908f2043414e86a90002243c0028049013a4adc262927502820ba41758de715962b3c24e8ac6821b0004487800500920e8c0eb809d256e13140a78a2f15fa36dc6cd8dad03820404429878b0e2a04f408685c6829f000448780050092027493a814108aa11e20a0c3a30cba18d427d411b86124952024c90f058a012207ec06707a50126487800110a20e74139809d055e06c400292b70092046c35c87ff0ffa1e0c3a181e70282181407e8b51156a12cc57340fd8f060bac0f34049921e0004428839d04e6027415781b1000a4adc024860508f603f40bd82eb029e2b84a278ae2829f1aa414e835f0d721ff43a184b3159901264878001000a027495b82af029e066c02442afab460aba24ec585072111ee23d8787081e160c24e82eb16862adc57484a70d5a56943a284b2893b2ce468f8bdf27863b4223dcdc5173e335457e8d9b145e084c080903c8773415c08b8391007203fc2c6435f95622acc2578aac82f7346435987fd0ede1d0c1758aab09662cd207ec27301fa09cc35c817b0ffe2bdc9a48af482f70d7c35c87ff100a1e0c3e3817b1406214c664417b8f0606c435483b908f6474482b8a2902f6424a23dca231b46369c9f1858312c61d9a1dccb9323a2275a1afcc57144e47446d240fd971e36545788d91144203f4662821327c6219c85b4141921e000404e89f5029e05041af41e79b5636641dc90568283001495b81e70093050402487870c82162c135c2eb16862adc5748b39094e0a743568213261501266e28b9f19aa2bf46cd8dad145e554402487c283cf001495b819b83362b3c17482eb13522ae43e98acc8337061c23c8acd0fa626a20c3ca2b1b52365c6e0892b15f1053e487800110a2027e2cb885a813b243c0028001029e027c8cd811b121e000404f809d030e00140a783a303ae0b140cd88a116360fd412781e70995093e2ce865d259620fa0f3c2eb16862ce41278b4e83372bf46db8d9b1b1636fc51781c128ce1ea4478409f921e02740c382c5013e0e4c1758b2d166e1fcc5a6409f8002243c0a780050746066c282809f0aaa51120cdc001029e027c25c901f29b9027e0c38001121e00140a783a303ae027404f819b0d521acc3ff8805100e0ba417587830dba1ebc0f3847b0db6045a04fc0050746075c01f809f22d2201c3d7826a86b31b1c96084f306164794093426b8d521e4c24e8523094e19620ebc54d073a408c27941878002243c0a78005013a0b149238dd4829f027448781d7029e0b141358eeb16b2061c54f426b921e0004428839d013a18140a782c504e6075c2bd835904d61e1c3b1829d0d5a0bac5a18b39169e1334597414f83ae02743028001096221ec10081b1029e3cf47908d4f1b962d649e18c06829f243c000887b03ae12c410082c5013a21441ce8605029e0d643b187870c0a1e7a1accdc519aa2bf46db8d8b1b7e28bc10981c108de0d6487590b704e213720a7c1b1173e2adc5e88bf517de279c0e0846f029e4284856946b0fe90e4e6c48dbd0fe63662135c555055e1b1c185839325f2049c012801304d5075e04e84790d52075a2b3c64107c211bc50a44b38426573c16790a2813b027404c409798022e1c5cf8c0517be2fbc04b8b750d5a162c25388f8813b243c0008005040a1c641af8001121e12cc264809d13522b3456787d308f311e456a445799a2332c6618e33199d0abe25c855529ba1b1c13b8667055e115c3e5409d8c66165c04e44c99fd60012259d2d51f2e0e7696a830b0fd209dc002882719e10b0e1418c4e849f0234597419b85d6066a0f3cb23109e2cca0a1c65d02860b0c97d413b9b1a1fcc6be409f9b5e333457a8d83144e45a40e082d7100d00de2c28d76800300dc487800510a204ec04c890f058a))) (q (ReplayFast.packedGroup 6 0x26bc2a980290c7a195c2fb89a4810f0004017814f02f6021c06d800511f63904545852d18ee0784125889d091e19e499f89af0a6e154444a82f50d661ffc3fe87b70f321d0c0a8825f2b9209bc0878d2f0e2e340a137c29d2b9e0aac54081111ddd097e17481a7182105460a895c917d62f1438b8be884970004017814f02f6021c47d8e410c0a14b40f09511031a00ec0b782c504320c0a124ca8b1dba13d468e40db800a23ec7208a8b0a5a036c247933f135e1f5c35985370ffe1edc3cc902f1639036e6de8d9f1b1236649768dc2810f053c3348605005e000447d8e41151605ec06d808705d23064608924f181d021e54591690ffe0ba40d3824918de31b40438c68849314b40f087f32a22063401d816f058a11aa0d3cc7d18f231fc866849a826f0ba45b68b63249e2d9206dc8fb1c822a2c3b588fb1c820eec8b487ff0f06036c6188c27185222bc61540db91f63904545852d03c20a0c06293650c7e11844d79259240e15442a99511252654ec11280bf01b6436c83990c10656084c09b8a2882f70b1467b414f805e0014000814f0b2a17cc103887710a2044c1cc82c50d460cfc0ab81a10c7e05ec35c87ff0ffa1e643e6878d034e0ba46418c73193a32e41249350834f36ac6698db5145a53f442d8d9e82f700bc002814f0b2a17cc000820710a21a8c19f8157034218fc1cc83fb09460b14a3c817b034e092c35c880505d21b7460b957f181d092e35184a30d5245a406287ff100a1ff43cc87cd0dba1e34125957f18d227c4a7e885b18cd092e6528c9518d645d4124c2d322f5069e0d38ccb1986546460441a78d5245a40628805185e575461341a18d8653a436285e5037225420bdc17b03421aa46b841a18d661ffc174879916c62da45b8917507c20b4c87c417b96ba2e545cd8b77171a2e4c354846f07c24d9412590f882af1a8c43b8c77073a35ac261415197a62f6c5e0914917a9053e0bd814f000200bc4288877063205c40a8811302ae06841748cb483430ba44da8cb919064f9c64e415790a2044c0b8831902a206846e14113800a573446186370bfa53b410381130a92026c0e8815683431a946e38d891b5636642c583e1094e1acc3ff87990f9a529427e4151834e066c0d0807305d232cc63f8c6f1172306c64c8ca307c21aa414e9169094e11bc43287ff0ffa483436c93650a761dec3cc85910b2609f4145840902a24d420d0c2e90492097c60b8c1d181e068460a425f8d4a0a748b482130fa61ffc40287fd100e326c65288c1117a31c43c186dd0e861ebc82b82ad11e204cc011424999021f4c608419b83360ba45ad8b6516d24f9c5b841a7834e09bc12f87d304920a0c61a425f9992330c34e8cd084931a943e99365249636ca0c3c1871b29069e5cd8b99171a2e545c981a18b16159a0bdc14f000200bc43b800502f6068412f8249034e0ba460f8cb5050e32720d3c1a104be0ba40d38c6f181e31a4143d1690ffe1ff43cc874304e60b3cae741a785d2183c0d380731172306c64c8ca30d5245a42379365238a201413e828b0a7a14ec36e86ff0eaa55fa0d3c287034e305a143d1690ffe20143fe88070f321b743a187af2b9e0bd41678273192a55fc8018eb484e718cc2cb84a70a060f743854249800200bc002814f10ee05ec12f824905d2320a124c2e918f631946089169100a1b74abf863f1326263c3b4824884bf0684002817b10a2097c6e1826f9b6209ae61995191b09097e002817b0b2e05c442d831903ce097c6d58d9f0f1e36d212fd209100a1b743ac89930c7e19bc3368283185e11bc61341e7985235ec6cc95191b2106860f3819b03ce00140bd826904be0682134c2e916e5097e17481a716d5079e002817b17322e345ca8b9d034f11bc90488050dba19b43ac956c83030ba45b58b670cfa2da20bdc5fd0e9d053e000802f10a20e740f38005029e31dc3198a8b0c6e05ec0d381810402097c1748c1a84bf075c35c87ff0ffa1e643a1829d05d227ec6378c99191a242c167935084030ba465941d785d231fa0c0c18103ae043c1008c0f1a1a190406242018b16080460f8d33046a0f849174201a58e0ba41f08c1483af084c0eb87d30b420a1a0c0c18119fe3a2c3e98e8883cf356c00241d7853a45a43fe82e90e86323c15681111ab627f20c0c18105d230420c0c1b50fa6162c7628ecf0302320a0dac2e91901069e428839d18ee18cc31b817b034e36146618d870fa636220d3c851073a31dc319863702f62a2c29681e1034e37046d38d95199e45a43ff87990369069e63b86370c66061c0d3810f19921a7466941a798ee18cc31b81a6836b391c9a841a78a5a1acc3ff8799034e1f4c6d59351040e0534a6c41a78f3214b40f08c351b8e36a414193650b0257220c3cd971b321f4c662417b82f6066c0c381a185d22d8a0cdc2e916dd061e54581871ae21f2414e82e925fe2dc20c3cbdb16ca2dec5ea8bd30b1606061f084ad11f105ee5cd8b99171a2e7434e8b92829f060467b410d9b16366c6d68dbf011a372204ecb77172e1aa4732402f805e000495c8203075d00be2068001000e4b3c01740999bfe3884705835d01a5021e14e8614805f0004165802f026205c404389df04a20e5451286b92a322014403889b11321b743d78022810f00bc72e8251072a1adc5124049985a35fca8c8da2805f) (q (ReplayFast.packedGroup 6 0x21c024802f029e00040668037021e01ec35486b9037a1ffc14e813b28ce3a6c24e8ea48277381476b407b914200141d886b90ffe201440387830dba1ebc0bb86a900f604ec0b781a71b06256474e895714ba3aac14e8103a4a6045c1c8810301fe1b320d3c6b9100a1b7440387af02761aa43fe87430ffe1e643c1884f0726267c54a8f17133606a479a89a1053a08442538117020603fc1f08391069a13f42c982ce82df2fec4278bc882773b744278e84821f00bc00283a31142093c58d83f480f736bc1748ca0806f021c000802f029e0124066800502e2006c35c87ff00f600dca7a87e0806f1ae440387af0ffa1e343a188050dba1ffc18c81710d5200dc134829d1f0e043c3f9813b26fa3a5209dc7f302e253d406985391d41043e18c810f0556213c74094fd1d05043e7628a6f29fa3b3a01bc6a9037a00dca3394f51d4900de75e8ec9006e3b5a03dc00500361ae440387af0ffa1e3440286dd0ffe1e6418c8177030202cc12f807b05ea4ecc389884f19f101ee36386c50a6e18fc069807b2afe3a42066c00523e64ba431e801b8cba524c362801b041502ce35480f31dea36bc78886b3022212b43fe93b30f1a0bd49de84e08093053c024813b040602cc01f87e11c0a033207acc110fe6303a066cc571a2e34bc69e8d070d66129c3ff92ff0f320b449a840b3800200bc09d88510166146c148830105ea02a4112820303ba4a840a782c5021e012435480cd0d661ffc3db80f502de1aa435987fd0e860a74ae782e918fe1fcc74f849d1d6105be81787d681eb1aa435987fd0e861ffc3cc878307f205bc14e95cf276608447c382a900e63b6c78a89451e5e03d410684a70722415c08b84fd0b2200e4167416f944e36e46c18da51b2636ec109905707c20a9c09990b2819b0004017813b10a202cc28d829106020bd4101814f021e012404380cd0d521acc0de8249064a1ff2066c0cd1b5d02ce000802f029e04ec0878049010e2a2c18c8171016600fc0b781a705d230443f982ea834f349468b878f1a5d05be1698d3481672a2c16286b3100e1ebc3fe878d0e861ffc18c817102de02cc13482e9055e069a134c4bf04d21eac3f994fd1af909a66c694fd144102ce3c18181053a097c29f941f04fa569453a8efd0b16084cae78eff055a0bd409980b284bf29a476594fd1d7d05be0b781bd053a0a1a0b7c18102a30a7412f410f829e012408786a9013a0a7409d820302a20ba41348b6482a32f645f48bf90fbe0e4209dc049005e021c0a7800102e204ec162816f02a21ae440288070dba1ebc0bb828b05e60c0c3f986a51a110c0e927944f1a110bce68e884f19fd0a2e69b86a505a505de6a08d35109e341a0a8c2c50d52214400283b10d661ffc40287fd100e1edc3c187990f8e1b743a187af02ee054414e82111f0e137c03982490516493c52f8e9f0722415c08b84a70b0a16242c3810301fe3ac436982710eee0bc616791c5065a13f2167c5370a7a14ec43c80c10da10a2e771884f1d0d092676a924f1d4505461c981bd109e05420dec6a90d2905de40387af0ffa1d0c40286dd0ffe1e0c354831902ee0a747c381bd04920a2c42781a9152a3cc410995cf055a0bd409993be85173aa44ac8e9d07722972124cedd1db63a14ae78fef1d6906f63fe87430ffe1e647698f111e46129cae782f5059e539a0bbc393144e36e46c18901120636bca8c957f11e20bcc2248647038a06f437b416f813a043c14e86a90d661ff43a18f870d6610140bb816f049209a69278bcb095e2f12124c8070f5e201436e8bdd109e2f020b7c6b3100e1ebc40286dd0ffe1e0c4428bd917f62fdc5e48be9072255fc23788f120ae045c197858f08924d940de86f9020603fc369413b805e0b140b7814f0092021c017800102e22a2c35988070f5e1ff43a187ff0f060c6409d826905160b4c124924f05d734043c78d02849309246898cff0cfa3442169cd15249e3412145ca8b0d661ffc3c187fd0e86201c3d78269100a1b7414e8287055e0a2c12442af853a493c1578e93095e3a3a157c4a501a6569429c85831d3d0a2e3a18f8705560a2ca278ec0855720dc0118a5885171e343a1811129fa0ab41098ecc850f0a1c9278ea3095e3a6a143ca671d7a5134ad74269951609a46a08d351a5e341c33e8d2484d30a7412f82691dba09f4780426984be09a429f827d14ea3a4477e88f1042604cc156427d81a614e478a95b114fd09a67338ecb28063afa12fcef51e4656c4543424b992e53f4645413b95161acc3fe878d063200fc0c084bf02761db43c78522830317446d7416f951601240a781370775043e3d98b7e8093021c0a7802f000214c497480490cf2491c050921b01b70104a6c40498a6247e416283190c0a2a2c02486b30ffe1ff43db87430f1a036c08782e90832307c64e89ff29fa3242087cdbd269e370a06dc2691739012654586b30ffe20143fe88070ef61b743a1878d0f5e012406d82e9083205bc6078891021d05be14e8f87021e31a463394fd13e1043e0b8932b004623c40dd8193031a00ec0b7821881b70ba40c08b6280932a2c35988070f5e1ff43c687ff0f6e036c024825f021e092c355425f985e309c2558c2a8497043ca8c85d102a34d3c6c2410fa2fa36ba06dcd6f1729021e0a7802f000a000463b88fb1c8205ec0438cbf273a) (ReplayFast.packedGroup 6 0x32e46418dfd1921013e0248a8b0d66201c3d787fd0f1a1d0c40286dd0ffe0ba40468097009e306c7198c0e809f0ba454587d3042201cc0eb89fb18de3234abf8eb511e2044425284e30a820714ad28333009d025e5458c1d13fa080472d8c8e811b2a2c20c405f95161acc3fe8743100a1b743e3818700be334c6e18db51b3e28b46e38061842652cc06981110c7e14dca1982a680bf115c02f80610fa609aa030c5091869017e0a78db080932a2c35988050dba00bc3e840438dda1554381402f85d2018200dc3d9001b00bc162800d005e0014000801b257214cc408915f10a2017c024804301661e8c1bf8097021a16141748c211952327c5008c93053a0232059c11b114202cc4448878816707746bc40979b9628bc5cf8db71b3636b461c8dc9205e0a0c3d387bd0f7e18fc3c487af0e6e1b0c82b82310a6e04e42b44049823600dc9ce85530091017e0068001005e006c299915f25722044059809700be03fc0868585021e05bc7908d4f1e7a0334817416f8b0a0ba464f84a70a31043e5ba8c071c563002086c2e9197503fe1748c8480bf2e7c02f8c38812f2ff47998cb11e6e142c79c408d8d5e1d82014cdcb1b1636dc6cd86191b7d006e006802f000203fc00d8029012e31d46428c9f1976023465840978052006c000802f01fe003404b40cd8d5a0a742538728812f0ba40864029801a006c000802f0052214407f80050226025c2ca86a3094603343148c751952327c65d83e1255a528429b8c9307460d62066c001005e2144002800d005203fc00d8113012e17cc2ca81a12ab651e40668f3f1d76372c790823507c243da066c02f001a00a4000885101fe006c08980970b2a0ba46c58db71b5a372423783e12942216c6d04097812e03160628cbd095232ea062c2e900bf372c6e2850b1b91006e1018001005e00a407f800d000a017c00d80cc80bf00bc002816f0be60034062805f018a0034014802f10a2040c2cb829d021e327c65b82130d5a216c5008c930bbe04443b8879482df0fac1b087591305043e17480c5801a00a4000802f01fe040c0b88dcb1b16371466a8db71b3636b461c8283042611bc06284170ce6136c29b87e30fca1b1c3c187990e661d1c17a905704e608bc91b82a6819b033402f816e8037043c00d40cd82de0a74066837905d231d46428685196d05be6c58d9b1b5a42e46df4157a6ae4e1c0954103973e0ba45ba40ff8a6221dc92380a101fe029c90d893e81ff010404d40cd85d2327a062cdcb1b1636dc6d68c391b42021e23782830a72105a014c00d0052335402fc2e9184100a6000802f000a00dc2a985510a6e003447d8e4102f61e8c63b852d03c2021c066829d0052230c44a863100be20bc06282f5066e16fc3be85170f6a1e5c3a195c904dd00a6000800d005e0784296800511f639040bd80370a6e03340438c77005218f407f85950be6081c351833f02ad03fe14e87a30b7e03fc081816f02ee162cad292df0f860f84aa88eba82ef3c247048a9a82df2a747048f0c820716fc78e87d51e3d03fe7688eeb1dca3a34af38ee880530004006802f03c214b400288fb1c8205ec01b8537019a0a743d18c770c6600a4062877d0c9e1e8c07f90b91c123a6207fcef30d323c72066c441145d031654b8f191dbe3824781408797be279c5f78e0917cd00de47d81e1135e32fc248848f08fa0dec18392490d92198414b400d805e0b1400080370a66457c043800d0d721ffc3db80c505d253d460e40c5a05e3342021c001016600ba006c087005e000401b853322be4ae44288043019a05bc08180c51c0a0a7435481b50d660ba43ff87fd194a326c4fe88c1117a1e0c3cc87430f1a4c9c253905707220844a7e835b069e03fc2c48c8f001a22843bc82f0818b040c3548e051b2e36cc5158da91b8e30d4359925305060314402863f0e6a1b0c118853702724f6a081c6a902060a740bb858505d22d941c88b6882ef0ba45b84103a6fa2e6a066c087000200bc01b92b90a66457c05980cd02061ae43ff88050ffa1edc3e3874309be40bc100414f8fa636ca081c6b90ffe1edc702934f1b8103360cd8b9d17322d747158b9a81671e740024043805e00040218036810f000401b8811010e33341748c18810f00bc00080370a66457c40892b910a246041ff800507621aa4043814f02de1ae43ff87fd0f061d0c05980cd1ace06bc0bb829d05d23e1c45b8c97020631f20bbc6b90ffe1e646de8da51b2630c4062863f0d8635b429b81dd2b9102ce35c87fd0f1a06040598d6705d2092a0b7d181102214cc00291f306d2491c26b80a1084209640c683210eba198c362414f835e033409d87d3233e0ba46de413b99560ba46dc40cd972e0ba45b6408783c21fc2024c397017d00de01780050092046c162803710a2486432b85f706162afa03dc041053500de0438001005e053c02480cd006e043c03d813b1c0a1f8209dc13b029e012401b810f0d521acc3fe87430ffe00bc0438001019a01ec450816f0fe64c9c1ad834f02ee069c14e82111f0e38143f986b30ffe1e6475b8ea112c2257c5309253094e0e4407f8589059e00348e284fd0ef2119c1f341a7a6fa1f5a0bbd37d179905be0b78e051d1105be35486b3100e1ebc40286dd109e0c7a09dc14f009200dc087802f010e0004066807b027634543f98d048277))))) (q (q (q (ReplayFast.packedGroup 6 0x46ec99680bd0cb654aa049c6512af2263c18883e905b10056000801500be18148d5856b008a00f4030d2870e7d0056033800b0b2e0054a81860b00020b2c2cb82070d4601848b68ff328ad01869b882e305be08f4188884900c2009c049898f07d2444c07e884080c30814214882b00c20e32049d56100c303f400d40158016000400a82951ca60b2c1b585bd0126107c877911100c201e40f54093a6e20d9441580ed06d624dc2de83490b2e081410381311ca62a2c35990ef20aa450488887ff04aa1e0c04983110d4645b425190af098e0a8c0bc8173202a51948694093859a0b84890908d054a068c17f92f2802b00040059371086a017c0fd856b06ee4f2a005c00b000200541e0921927de195c4b6805f0c5646ea00ac0011ca601cc92391ab00be07ec2b5806d218a0054306406d80da520a00ac59d0cba1a8c00a84c3231e316c35e951480e700047298595040a1a8c025865d218a109c0a1406d88b61b52030ccb704263082005c33d18760004005800715164cfc030853500da09ec35988050e6a01ca030c00b000e18c400093710596223c3288a8b18761acc402873500c21a3413d8073845608cc1098bb080c318c4074865100e655e4188823d00c10236269838680e7264c02f406d8ca218c405b868d1ef21204247856f035a1224910406b8d1a521416c4061a6e224e430488bb02cd002e030800b00cf001c19e4061886e0cf202fc2e32a821b52014c06d07aa0072005c00b005218cc47e400b8b2e002a02ac28924ba0bb40b5910504620edc0684029805218cc2cb85c1059600049b893452b5a0ce43b480032a5a189c07d865f05be220c18886c100a900a600086050b66081435180290097116c8b691bc805300049b88605040e08142d986a300be20942de85bb0c160b2c47e80290096052a02fd35726760b7a02ed25d05da104c866850280ab209c2be404b80ce0f3c1c1857d003615444c9823d017d00a60ea81e302aa463c02e400d8b2e19440a9898e801722ec351400180520034000800b0aaa184a005c029001500ce92393d9042e00b41b6928301260e8466b80be805b491c9ec821706da4a0c04988d70bd9002e016800100160034165885113ea491c0028347023600cc2b691a50e56013c42482fd07b500ce08d80330cc6012c3638879064235e2027c3470ada469439591a910920bf41e9404b8ab614448e780be809342348a09147048a4542019c6c30d8a156428891cf060d00b60168029858a00a41d7402d8052000400592b9001a0b2c02a9479101e4ae44fa8605009646ac00283b10a4e1afc1ff84f720aa105487e90ef211a451caf581f701de012496c91410066013c0168511253d013e8e781910856337a024d1510d8655841229140807f4694975403386624db421f4029801602d4006400b80520034000800b058a03c2014c00b058a0ebc000800d0a4e002c99f8073005200cc2ce81cf26ba00bc09794bd00361a8c01f8043ab1a536201fc5110d8500ce30282950066444440790ef04523efc0a4898a8067111c02f8048805300040068029005f149c0af938680530004006852700164d740e7812f297a006c1f9882a8037198432f80be80170034000801b00161554a4980428017006c0068001005e002c1658527000a1afc4288941023618f449c86570bee4a3c4d2400b805e0004006852702ae006c99f859d0cba570438e9329007e00cc165811b0d86013c45585370bce17b40ee8389078e00a41bc80ff0016343c69d86191a9d002e07f800b00c20ba430c8c7480c33c3c0b186af23b5002e54787111df61d4ca10800a807f003400d865d2b82000401793290b3a149c99f8171092a0c643618537007e013c2f6838900c20ba407a8c1880c31aa435988050ffa201c36e878d0f5e0ba403081c91922319c4278c8880c3320c63d884f18c9017e0848136809f1974361811b2596143c044403f8092013c0f3803f0d5206f492780d31af901265c78b970fe62e32017c00d00360b2c10388510b2a067200dc001001a00bc024805f0036010c99487c50c9e01846878d1f1a8635348838d2c80c316fc14e80611e763ccc3758f090e923b92030c29d0b7e084c030858b00d60ba42d7406b9dbe3c0c09f84a51251018675c8f371e1a1934774401b809200bc000800d0a4e1afc00d872d0c3618140ab932900520bec846920506f21c4419a806b28ce1ea417488f10266187a02fc02f0205012601782cb0002003429386bf10a2006c0898633018a040a017c2cb0002003418c801b02e2012402f872d008601cc017806115161acc3ff8545151606bc09d82e90b1631f464585e91831018654586b30ffa1d0c40287c70ffe1edc01f87d7205e364c5138d9d1b7201846d7402f805e0272039d3290019017e02482cb0002003429386bf0036181431e861b02ae4ca48468a8b00e6023404b860515161acc3ff8073100e1ebc3fe8743100a1f1c3db805f05d203341a580b3181e0d5c60840cd9516075c9278c6e8167571410995cf0c7e43bc17a852110320c9a04bcd6705d2123202fca8b00be4d3c124408d8d661ffc01f81e70f56013c088924f1af901ce54581370139017e0a88d34809f36f46c18daf2a3230c2024c0010596214400d8877001a149c35f86330086044c00283b1063205c4024805f009e26d4174829d196a) (ReplayFast.packedGroup 6 0x19a01dc03d007502163b492ae80f3524c28788a480db0c5408f82b680d704a44248313056d019e00e860d0c21018e02a8561052602c443f406186760e1202ac0a7298500eeac1801b80d202ac071801a8047000415c890e803745941e840078002001c46f830d292203dc15b8463002b1674676881c800f3f9400080070d4207ec9c091cb0172231a003c6a32732173a000c00100760b741878007002a006c83791f3125e29b49b880470b46027c01186a104e226347d480bf10ba181495a8769070a18b435e94bd032613a40a380d700a9008e0009371000e005400d906f008e027c2d1803b05ba0c3c171815d058a394c49782cd0d464694011872b09420bf403080412516085c13883f525920a54302840280bb4ad424b403b802a0004003801b20de0f940fd93710076011c35084bb097a027c43e82fd23fa00f403084e725160172030c14b03b2217444492a1116a272c030405d83160b6c363403ba6e21a8c7f487e907ca011c2cb91fd006e07644448e2c806f062c16d86c48037001c000801514da4dc41658005073a224c8dc8305247a43d495a81fb02ba1b142ae888905fa213418094a7271e48a427283d2802b00dc16280670002005416e830f05c600dc162800726e20b342d1801b09720594ad180890d46008c2cb872b287a4b5c2aa84b9052a1814277928b0805006e9b8809f00bd0056000803b12da4cb400080070076314c9b8896d254202fc0ff8037002a08fcabc86510c622324361809f248e082417e8063003616742438022803719443618631003618244098833029613ac1e9403b800e000401d82db00ba12e42aa851f0d46189423b405d807646ec01d805d0d8207fc003800126e2027c035859d107d01ae00080070b4608fc9b8803b061e01744448037058a005404f924704120bf403180610c0a0f6c1eb8fff2362052a030c60b00a9017601d91bb03fe001c0009371047e01742ce865d02ea081c41f405d8002001c2d1823f007600dc9b8805d0d4212f443e82070c0a0bf401e805507b60f5c1cf938b1082039c0a54055803a015483b405d80024dc400380370076168c16d86a309de13b42cb811d2516051c30284a1008a01541d887da80ab4b84325403b912e000201bc001028a0b2a00ac00700024dc41ce83d9002a110c16540158002001c96a83110a9a0054171916d24e613ba00ac001000e4b541889371073a153416d82cb002a468437e91bc802b001c0009371073a1fa47f486a32a36005432e8066802b001c00093710c9214ac35e93c70a9a4b543f4860b0e760ce4279801d070a0ecc83b80e32521001e0008007002a0c14a1b8a6d01c200040038015060a29b4449800526e214b401b92490aa209943a0401580020514003c00126e2001c00a81610a4e0b8c8df958d1196130499887d90c4a4ad41a2401580ce001c05a833d007600541b1403b800e0054ae1401b8ca202dc34689390c1100560009371000e22a410386b500024dc41de8006801b17f449c929c801701e471b80790585001e003800d0002002c00a804714da4dc431886512af203a447a830f0c1224e403540158002001c00592b5000e0004165800b14da0034923812f008e46ac729801509860e14011929f007a006a011c59d0cba43148d485ec803718140304015a48e29b49b88531002a15ac250801b1a4e064a00dc1d9003617348f84015808a526a003c00b001a005400084f90a0e001c205400d8002002c01192b90c6e0034643402380162044000800b1ca60054023803b00461dd201dc5970c661974213822680470054011803b00aa37c471b8c4f1c1a38640438e2280ab0054011803b00f20bb46548c93193e18a429c8417197900eea928b748047002c0b88001059604c49b88205040e216400a8a8b00da0a5402a80011516005435988070f5e201436e87ff0f06002c0b882cb02624dc4102820710b2011c319859700da1fac04c805d007617041a4831b098e248448e80231bed017614a860b0b8244441a48283098e30fa02ac00115161acc40287350ffe1e0c02385970c6604c4103817126e2015401d85c106920d8443082f505da079492e82891fc2013411880cf00b900ee1f280470b2e18cc1038a6d26e216f404282db011a00ec0a4818a811b02340a5818b247e10e404d9245004e02ac2a1408d8b2e18cc0ec885d00360fc4ac8898e810b29b49b882df10c24d5c1f8885d12f602fa02eca8b0d66201439a87ff0f321e0c176805d032e32446538c7303ca47d4a01405d95161acc404875b05da1ffc3cc925d11d20a247f08263082618fc18e843d219a263c1ee805d09fa01dc0ca85650e3d01565458497080e182c02a9111228245342a7827f293e31ca036c6b3100e1ebc40286dd010a21c4036408585da2d8c5b9808516d501b65d18bb3175621d401140158016180c165400b801600049b88e53002a01b4abd83c127de195ca40896d0f36158422c877f12b602ac2f6801d24fe167ca34912280db0054036800a80e7198c482406d8002394c039805f248e46ac0fd806d0c6a167432e86a3044e55c426140158016000400a808d2af618e49b8805f03f647f42b5806d008a00f4abc80e9047a0c44304895b122a10c2046c00100160054abd82cb26e20814049948308b609e40259273012e0b74187895b011a47848c9814a812f)) (q (ReplayFast.packedGroup 6 0x14cc4698765043e46ac028800b05623f94941956b01261b2c03c958d012a4f642898cdd0861002e0008007057600dc95c80030086005415c800d0a66234c3b2821f2356014414a82a1056e0c5418994b500d600b40278511088a002ca2183d2805b4e040b8803300e6060c80a8fbf20aa43f48779111006a08a4379400b86920a542e181710b9200b422f818300a6002c884910320023e74064910a80a71ae43ff87b70b622532028d46900cd000e00082b9000e00dc29980150576234c00192470142021c020831500934a0c15b4003800e000415d8015006e14cc15c88d3257200340b882a110ee445c31d92752b06000c01380fb22e606448f487e704760ff421785bd0121000e93a863b10ee14cc15d80871056000ca68825d085d00de0008007057600dc0218015001a0ae4293818f043e0142021c8772b8500de0008007006e0aec00a807f057202b40214037809200dc011c00d002612f4011403780020ae40248007006e259c028c495081900a680f85e10051012600082b9002a003400382bb0092228c90c93ef062a015403181f10d7a4f7490d80130136064a024c00105720054006800705760144009802301f6014c4bb804880a71b0c3628055062a026c7ee4049801a000415c8007248e004c01180fb01f200dc00a8171054201242f980908093009c8e08497292a0122028c0010572001c15d8037002a003402891ab070a130c033929f0e56010402986c30d8a015418a81f12bc5014e80f85e107ad0146003800105720aec05b86bd002a00dc006882b000641ec1a09583092e012689183de806f14c400dc877248e02da00ac00d00020aec3c08015061a2034362865d05c9005600a800d273a00043c088d1000e006c923803700fe486c1f188a6806f14b4ac691d30412008405f401b98ee14b405991ab248e02c431e93ef2672151c26188e12b1a4a7a00ac00d000e31dc29682070b2a072c6b58205006d003600080070576005400688df101a011a006c05300020ae4003800d257201443028533002a0aec8d59247007e006c02484b9010e02e405d83150abe2352024c4c3009202e405d83150ab62352024c4c309ee14cca5a81290a2211141ff897d0d860c4c333956101561144024859919be0e9200dd2472b860284020928300da02e405d801a80db542ca5a4053800e003495c8533002a38f40008051002a0034923800711a214cc80b92b9057604a44be831311b901460068811000d006e18a8667056e175c8e4400d801a491c00d404380fa028c7ee401b800e006c298800d00020ae400a91ab007e128c62583951aaa1e144a6401b801a000415c8007002a006c04b82bb0d7e010c05b91ab02b64a3cae1803f070a264428884b90d86459433a821c801b000400d88a327220aec046801f00da00348f28123254216cc2db80bf00a2560c8db8a3a80a3259401dc93907b5003600080070576006c31b8877002a025c028803b011a230c29382b91146018c36392dd05664594006403b879600ea006c01f0c6e00348e0833920ee014a028c0070002005400d80970576023415c86371186149c45193910b7a16cc2fe80512b06561c06282b6811b001c00d88c30a4e000415c8015012e0aec04680ad019d023600082b9003618dc00a80071186149c1028207012e228c9c882bb05fa0fdc4b395832b0e0234062c31500c61b0c04e83de812f14b446888c32356491c01f852d202e010c05b851110ad024682a8fbf215e423407580310e0d021e90d94b48037000415c80c500020ae40488015000e0a8406686bd0a4e034c00f801b23ca514409185b3030a25f418982b1233a1b04444808701c6025a043c29504b5006e0008015019a021c00385270122268c0008007057621dc04880cd0a4e1af406980d7004e005415c82070626034406d85b3003600ec24b811907bd036e0008007040e0aec35185c101f6182c0c5929301364ee4055828e81af001c00082b910ee081c00a82bb0b7a16dc97186a323ca014407d897d062603440c5929301364ee44ba40d38002005404380070572081410382bb019e1e844b382fd25ea10a42e0897d0c160c4c068875f25264ee41e940d1a3d21c3a067c07d014607c43af40cd800e08141038043006e03ec35185b50d7d025e61b839504a21004237914e8123081400382070a5a31dc2da8d6b006f02dc80b844a802b000400382bb002a4dc4186949114da523446f823f057255e40ae93a1101a168c17e896710c218148fe803d006e47a40c281f1019a1bbc99b8090806f52341868037012e529a066d1e903e21b8c07383da802b0004003801505720316267840c816f010c05080410845005605982bb040e0814319859729ca0ae400a88cb04421a8c01380f9056e03ec10d8315296a14cc4c140b398ee141c319924711a214b480b804311c2151cae086610b7102c6923852d2b86028447080da813f189c35183430a19002e0058bb4813b41dc33d912280f3167414f80788047445c94f40158c660052003c0010576001a001c5b700050056a7284d0800f000401180072922523418681fb013a0adc9d0826d002a090a04ed49124e61554a164099a52601c421840978b360ada049c5dd0bc501e62ce80790d4502360db82b68037006c94340078002001ca468022811349dc4de408781720c542ea4067ab06) (q (ReplayFast.packedGroup 6 0x18dc04081fb26a61a24329869100f620ec0c5408b89ca1f72043c04728f1004600080110c6e17ec00b92b9190e4ba42cb9516802f07ec120938328f21954318868a802315ac020808b011e0044054932d27020504072808680230af40ff8005002e07ec040956700220904a3c86550149004615e8047059218c469480110d1a194c39d888b16323162047c52d267e51e4a96932c811715ac045808f0a5a1712047c2bd03fe004c0fd808f048251e405e863123021262047c2bd008e4ae41648d29254e4eec1078011024e13ca045c56b008202a4073932d2702021e0c582db2af101ce05480a7062d018e2fd801c80bb208c8d2405380a601744f6405f83561c6a02ec28904fe27fa02ac05505120a0c61f4055990609fc6ff4053850609fc521404f86822622025c3d30aee11648b24049a12a29ca010c005059600444c380050596003c00880210a623d4435f91f1022a526c99484b5096e01141c0956b0ad6109421681930322028495a82dd2bb2077c02480871199008600282cb26ea1aec00282cb002217d4ac1800f1ea2012c00e83672246008402e404b8bea560c002801d06ce448c010849729a214cc8c0842b2b2633740c9402198ee14b404a930513024d6a007c00505961aecac18005059600442f8800f03da008400e804b24ee04ac3388013004e013a025d329000a07b42f8958323c6012c022833b0702013c95e92710d4212dc941856b085a109402f816d06ce17b4039863f139a26fc4e889cf0dca26da025d1e3204e125c1ba4021800a003c0f682cb002217c4ac191e3003a008493b812b025a19c406494d12352448a010c00503da17c4ac191e3235651a407983672246033c23089e1168a4ff40318052801f001416580110be2560c8f1805526521c3482f8cf3096a14a435080450d7e00841c0842d084a106c1ff95d9083a10ecaf49283041215ac7f98087003a512c06081f500be566418b804b0166003c15f81a504523d747bd880b1f31012e822800f057e095c037824d0096439402d8faf1ef6023c7b8406fa07e3e6409a906c80db02c45c48e0a80ab001416580110be20e2c1ec805503621e6c36a4055a73a56641ec85f1003a560c0029247235651a42619123203e4a7c361804119ba02ea025c09b16b5008600289f30242512c8c84011800a0b2c0258f51009602b49b88005015e0c5c00f812b002201bc0108223014607a493b87048097012c04b80552572553c036403f898600fa036c09700aa4ae4025837d2b06031c036808b01a2034c33d940d01ad015604b804b00aa520411c80552652025ca40958300961cf482f83ab003a0274036405580964dd402a82752b06203c04b804b000a03340f69277003a01b404590970cf61a1c14680cf13c22d143dd8fab1f5e3f041aa85cb14d5033e86490cb076a3e1202ac097009601549ba948104710156ac18005012e012c06794812652417c00e805500d9033eac180050596025c02580cd003a01b404592a50cf61b0c362844f0372158429280ce819b560c00280970096007406880cc81b719fc4394055841e0154ac9409d813a035e361805580aa4eea069cc7701a301b4340808a819f1aec1be80cf254a01b2067c37d0a6a561c9479123013a083c24c958b0d8903360679123013a0332067d355075a425c24540cda3161b0a05cc6210b4d0236ad980b9011903260098106818f012c00e40c5a8760fd204bc04b0c0e001435d82ca811b039414c4085a3d2499203cc0a9258501b6ac391228097025c00282cb0d7617ec1c59587009620441039583040a16cc2dd88cb0d4631dc24b912300f2011c3b4806d2a4e49dc0c4801880f30814ac186bb0bf6203c0028085011a49dc8f4919900f1023624b80c7011a281c8fb8a508097025c00282cb0716560c025809383da49dc191406da2460242025c207040a1aec2d986a3104a16ec35f88cb2b06203cac3800522ee50f4036879b009645b43b48093231a02ee93b821513720bb44df4093a246024c048ca3105da27ba036c207040a2094ac186bb0bf6203cac38005010a0244ac9856f224601b2042c21b0109025e0028097059502de048862e8167275417689d881630a24737409b96be0bdc5ae40978b7a1aea04accdd0aea1a5a036c06d287a534c0498a0713b629445228a4b13de270428e8a52812700646758bb7162a38e472187731c7501ce7a08073076e0732048c0bb0aa601e2046ce5713b1021e22e86fa80ff0bbc51e407d80fa09fc8ff407d96da0a145fd407992921b0a039cff521363fd47f3902880db265c46540679272019a035d17f0c42091c9f940678c62222c34440638b52007414484710c2e0d54a6a405393da28d4141805186aa185a027d2ab07021352024c0bd04ee0e9c2f640438a66025488a40378b0604f2019c2bd000100b6164800080530b1c00040238a5a236200ac0ad15d900369a78b2880170dcc1b08860800f0f242bb40038d6200060008007001a0054001830d2872011a001c0150002001c15d80370a66000c15c818e8007000c011800d000211d415c8007006e14cc00a82bb12ce002c25c94bb0dda15542ab8473290e1cac443919d27b20acc0f886cb01ce00a2005c0a1010e010418a81250091000e0008037000e0aec001929326fe085a001c001000e0aec01b92b90006010c00a82b9001a) (ReplayFast.packedGroup 6 0x6cca2d8025003e004c25e881523ca05d404d91a9203e4b045208f9522463ebc7e091951f563dec026839b0c8a190c06080770d9d00ee00082c703da003c4f080d30076018e00086bb0be20af4010958324ee06cc25e88152352033a01dc00f00020b1c0f682bd00421aec00286070073560c2d9927710b6007c0d9403181e2206a005c18d00be52d2002c063015e020495c8001057a0b24010906f2542126406e8751041e02b4078800b000a46ac923843325921d7a002c081001600047a88063015e4ae415e82c9004241bc950849901ba1d440c986bd113e062ca2d807912d2030406d80ad01e201acac1809102e217ec10385c100721ce43d0804700ea03b40398219000a003c0298dd90de224cc01d819900620414915870105ee0be41c78a1280c7000416480af00d6560c048912300c5024604880008103000404080918676477c022909101750206000808123be000416482bd28b6008403588b103621e6c5c181688103000415e82c9010225b43cd937105be02bc010806b012221544ad80b1254a26ac39185348123000415e82c926e202bc010806b2b06448c04f86ba811f027451a4081800202b4487406b80020af4164802125420d048f183a880a311c40284053800227ac1638a1a808314a41b884d8806715343f482bd019a0202014c27f011d00160028090802b3edc844813520a1001e19485292652526c62d91f10d760104a6c80150ad6491c3508601000e056475686bf0d821a0a007c001058e02ca001c02917e6014c5d980bf00d6000c55a81c3017a27940f6800f0186574c5ee400f806602f400180bf001d030e25892ab0186125c8674003817e000c60380c723e6019a063c003180e031c16489e4818f02fc035802917e62f740298bb300660b9c5ce92b5179e4e541a887a90f06470c08b8be501e22fb205fc02900a62ecc0198b850006301c05f80d7018e4ad472e40c780a6038c5d940bf8052000c6038053017a2ecc5f989e5038e00cc5c2838b17ca04441738b9d017e1e6c194905d0d7607b48f481f1223617e495a916501ce01841e940bf80a62ecc0198b85017a27940148bf317ca0b9c5ce879b02220e2c0e3905d23d24ca42b093b717d902f600182c9180d014e00182c7180d00ce00182bd180d00a600080bf005a00cc5c2888d00522ecc05e8053001e14ac4468029176600cc5c2802d13ca02f45f28053156a239490787f1090614dc2a981e920b2037c5ee8369009502fe1ec8bed111a00a45d98033170a00b44f280bd17ca12b43578053156a2f3c063920f06522ffc5fd858301c22f7429486970a6e15442a991dd173a54b43dc8827017e037c025834906e216ac01287b502d21e5c1719149047e300a063c02d00662e144468029176602f4029800e817b4b543f486bb017a153406b80c701010266226924c806b00bc04c4031806200d202bc5ad2bb5014e014888d00662e141ec8bed000239045f284ad01d6076c02980e9241e1aec2ff86e1012a2ffc5fd869f00ae0a74a968b9c81d703ac3cc8033170a22340008e4117ca1abc1ec8bed095a14b4077920f0d761a5c2ff87f111da2ffc29b8bfb179e160c8a495a518060b045ce40ef806600044468e4100a503ae3a280e9911a00a401980011c822f945c2852d17660b2402989e50d2e572c2a98551173a54b40e987b881c30d5c253888d1fa6114c3de81010f122ad48e1852d0c922f9206bd1df06320a8435d82c901ae2fb41948bfb241e2ffc2c18bcf01c22f748f980e385de2ad2070cfd306ae1ec206bc9e507b21554078955d0e462fcc0f68ab517ba0f14080825281a7001455382ef1741027e0cf801c8073165c328809e806b00d401c8f4881a357149a590d4819b032435d86c32b2615e433d8280819315cc6b940c7818e490407c802708da13b2063c4f30bb61e9205ec52b0c9102ee36f94688117022c36140b18d760002057d1df000102b68ef8004814b19041449242813b299c0e189c4813707e415a89690dd2203c05785d908ca48fc3514097850607ca047d3d3269d006e00d93fc810315dc296857d057a00b435d800f010213b427984bd2515018e03186ba810f43a488582291f6d02061a0846c80fb283c504846f142d01ee66e927680d700044a7801d00d6165415e885b00a501ae73c8bbd057a33ec4078213000a37745de8c61052a09fc86c4067857a014e1648020808701f47148bad0506311a020c237230a15da01dd1051f6208a4871402f879a54a200dcb49038206fc710401780a602ca00ac5312652006a008c04506de15aa005c1fb0022002c31c8485008615acada85fd0b2e25ca005c01100161804000400b801615ac01e80450022352c005856b0082005c0fd8011010e0f9401791df002900be3188081005e062c9a98159112a24e43298688805f07440ee8066802b002c00b8015005e15ac01e804500220aec8f4803b09260f6a01dc081108a3162017c01707ca002c2b58041007a01140088081005d005600b83e5001615ac020803d008a00440408015005f062c0ac803a802b0b2c42e847f07b5002e31b8c77002217f40fd8081010e0fac1b0806b2772124c23f802f07ca002c49c8845002900be0358011010207ec2fe808707d6211c9ef802f230901ae00885fd010e0fac0fd808100f6002c9c1806b0d1d01ee04380110bfa)))) (q (q (ReplayFast.packedGroup 6 0x54b4011402b8afe465c025401b8002000c01686bb058e4f1c82f806706d20f24003843a802b0a2413f8cb518e6160c229401380020af4001802d101e3c4c90787e90041000e00082c9000500461418c3c80171b1c362805705bd000e005801100020af435d80130bf2203c19482c7000a0a5492381b3002a000c018801b050600d401b846f174e1f8c3f287b70e664d3c1158231042600ac508403785da37a404b8cd8806b000c00280010d760af41638013065217e440780110016491c0d980150062006c14a803505da37aa01ac28308de2e9c3f28733046200ac1768a3e80570164015910a8037001400086bb057a0b1c00983290bf2203c008800b248e06cc00a80030062006c1768bae8037001400086bb057a0b1c00983290bf2203c008800b248e06cc00a80030062006c01a934f05da2eb201ac7b70fc60bb4add8ba280370054001800b0002004c19482c7000a010c00d934f08de1ef43db87af0fc64c64abf40318062003c5b18b6d16be2dbc0e3934f05ae1ef2018c03118da010c6558c1922ae56ec39b87ec806300c46378c4908de0a2430b83571762526c63f4031a69e1efc3db87370fc600d4109822b0062005a01acc0f0f5a302a018c5ef0459000e00082bd00260ca492381b30016001400886bb0bf20b1c0018031196a307c4ff8caf0b064d3c10986ad0f6a1efc3e087372b8a174c116863f07120164361807b07a500c61768e2919d238bc5218213006e1cc41c4805907a600aea999276802b00040098329000a1aec2fc82c7057a014400a8f27194e3ca469c86f51c41005600082c700a200ac14180148057000435d82c700260ca42fc800500a20af414a880f005600c465181f3182d00c600082c7057a00c41768e1c80634d3c3df87370456084c024402b9a6a538c791401b96c60a145d1401585123112005c00100260ca415e804d002a002c00d4029a17e41c409990408037000400980110d7600d4a30801b0bf20ca416382bd007a01a405480a7000a08242b581fd00ba145405a862e8017000435d82bd0016005400983c7006a020c16384f3163613c45c18ff3007a00ac00fd1bf121d006e3c886d70a5e457c1fe401580020b1c049800b8022000400982c7230214cc95a800b0036085c94980148037000435d80130bf20b1c02f81f1015200e200ac001058e0af435d85f90652085c21583d3248e00c402740118026000435d83c9005e0d2415e85f9101e0ca41638005003e0e2c00d802924ee017c04681f123d202a406c8039002a00440018047217a1584361863f00a638bc1768cb480a703448b3401180020af416386bb002617e400f801b005e0e2c014927700be07c405480d900720ca400880478e9a0182008c001057a0b1c35d80130bf2007c00d802f071600a493b805f23d207c405480050652203c1e4808d007200541a490bd00c2158400885b10d860b8c3da87b70c7e05343cb87e300a655fc02386e700da2f0a029d09900a2034470e82ed194501465d582ed16d501261768ce0808f498cabf949d0dcd005600a804680734b3c01c404780063c047988d410222084c2f78f66802b00545f18ef51dfa34947038e9104260a2423790d6802b011c7918ea908de0052023c04717e234d470d811104260a248314047802a11bc5e48d071bd2098410982891f1900a600d8001057a004c35d83c90bf2203c19482c7001e00a40238a871522284451e8213014a2a4c9678a5d08de43a2023c02900360d24023800f00021aec00985f9058e28fc14480491512185a024c0010d76004c2fc82c7256a251a023c001058e0af40238a0505da27a2023c029069243543da87c10e86160c007801b0026000435d83c9057a17e4407800504260fbc02984f9008e43a2014c00f00021aec15e80130bf20ca41638005142e290c54a8a99042600a44ff401b80020af400f838b0d76004c01785f9101e0ca4163800503da49dc007801b00a2012450b891f15310146548891f1421012600d80010d7600bc15e801f07160b1c0f69277001e004c1e483490bf200142d887bd0f7e1e2439b90cf008e55c402491c314d6282c0f78a34809329dc50681ef146d006e000833b008a1aec01782bd003e0e2c16381ed24ee003c00983c9069217e44078329000a006c5a280490b621ef43c480512ae2011c0438fb720a21c9c065810b02fa403a028c001058e470c04740478b621efc39b8a8900fa084c068866b0455007e000801306521aec1e18723003e011c0008723057a1e6c9b8804d170605a48df82fc809b491c0d940478002004c194924700021aec00983c306520b1c391801f03da0af401781b30111007e8f98061230214cc95a842d248e0282009c001057a1aec00280210026011c00f8606808f000415e8021002647ccac182c70d7600142f888a1003a4dd401d9123092e02146bc849e807711d445085db011500e600082c7057a0014023862e803f000435d85b31ea2216a009c001057a008416386bb000a07b40098607007200041638322802700ec00082c7057a008435d80050be2228400e801301e607b40109583009a4dd400f8353244e127c05489691f0a42fc11490b4803f007c00d404d9ee611a200fcb4526ea023c02883550512412c0bf89be8027000435d85f1003a00ec16381ed057a008426d800500b6560c03192770036) (q (ReplayFast.packedGroup 4 0xe041c2803507921c3400d95e9096e3eec051801f05f9009e037826105aa3dea00ec2611f390026000802d058e0c8c0118001000600b435d83d9006202ac062800d00124a4c06c9276801b01c40739276801300e417a8031014600f40018001005a1aec82f800f00460b1c1ec8005004e00a493b8019037603945808b27063a00243ab801d0f6e17e40064029a32e46dc0144027806e009a01ec001005a1aec15e83290b66216c0104037807a0a2401b403d96822cb485c8b368073000c000802d0d76417c0078023058e0af41ec80050d8e1b1496a863f00ce0ca42fc804f00560f4c2b891b70052009c01b8289165a2d4459b8ae706ae034201bcb01160642e45834027969a0a2458540258a9a017410440238002000c01686bb058e0af41c581b301f24b543f48025004e1a8c80f83ed0b6602e2007c003005a003c01880a9000202ac0538023058e30ea01ac5290a560e12018c001000600b435d82bd07b200c435e852d0a5200d4033838b00ba0ca42fc8709009e4a6493b83d300be099a01ac003006214ac000802d0d760af4002854d25aa1c942be8071013249dc27680f9036500c60008003005a0af401892d50e4a4ec2018c01b0002000c01686bb0d7e16ec16382bd07b2019c1c5805d0bf21c24015807108fa49dc02f80c903d2) (ReplayFast.packedGroup 3 0x2400286070036002c00f80150022465c03280250af90046007802300021aec00980110039005605380a30e1a01047dd91be802300c40118001000600b435d927701b20014051803d0c0e0f6405580c5001a003c163806107a600640279359094601540218101002a00446f7401fa36e20ec93b401b800a0004001802d0d7600c4051803d0c0e0f64011800d0152002416382bd036201cc05b92d5009e007c14a801a803f0f4c94991970429006e001803100020b1c15e80730152158c051803d001e008c01686bb00260014017833b070a411400e93450c3a009c1df93fa8013000400186bb058e00242de80450676))) (q (ReplayFast.packedGroup 2 0x34005802d000200441948009058e004c007934f00fd003e0078001005a0b1c15e87bf0e6e08ac10982ef1409004e1778a3e802300340008003005a1aec16382bd000a0084019860726e200f2006c0230002000c01686bb057a483c010803b01a9002e000800307b200c405580a3007a00b435d8023001a) (q (ReplayFast.packedGroup 1 0x46ac2a6803e800b0004001802d00220ca400682c7057a0f64002906f0a5a3d44003806100ba00ac8fd809526090016000802d001a0b1c002800b002e) (ReplayFast.packedGroup 0 0x800307b200340088329000a55c44728507248e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok36023 : (runProg 6 (evenMask 217) (s36023,get4 s36023 0) p36023).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.H1 := by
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
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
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
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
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
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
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
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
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
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z444 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z455 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z466 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z532 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z568 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z578 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z655 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z658 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z664 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z669 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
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
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z921 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z928 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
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
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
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
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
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
  have Z1714 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1717 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1739 := (m.upC 33 1 [32, 35, 37] (by decide))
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
  have Z1765 := (m.sepC 34 (by decide))
  have Z1767 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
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
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2043 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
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
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2322 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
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
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2484 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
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
  have Z2521 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2522 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2524 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2525 := (m.upC 48 0 [52, 56, 16] (by decide))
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
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2590 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2593 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2605 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2625 := (m.upC 50 0 [48, 54, 34] (by decide))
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
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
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
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2748 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2749 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2757 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2758 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2764 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2771 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2800 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2803 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2806 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2809 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2812 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2815 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2821 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2828 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2829 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2832 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2853 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2854 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2856 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2859 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2860 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2862 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2865 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2866 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2868 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2869 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2907 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2908 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2910 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2916 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2917 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2920 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2923 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2925 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2929 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2930 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2946 := (m.upC 56 0 [48, 24] (by decide))
  have Z2947 := (m.upC 56 0 [40, 24] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2961 := (m.upC 56 1 [48, 40] (by decide))
  have Z2964 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3032 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3034 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3190 := (m.upC 61 0 [57, 29] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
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
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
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
  have Z3761 := (m.bitC 47 3 (by decide))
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
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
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
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3895 := (m.poolC true [11] [2, 4] 1 0 (by decide))
  have Z3899 := (m.poolC true [13] [2, 4] 1 0 (by decide))
  have Z3903 := (m.poolC true [19] [2, 4] 1 0 (by decide))
  have Z3915 := (m.poolC true [26] [2, 4] 1 0 (by decide))
  have Z3939 := (m.poolC true [42] [2, 4] 1 0 (by decide))
  have Z3955 := (m.poolC true [50] [2, 4] 1 0 (by decide))
  have Z3974 := (m.poolC true [11, 13] [2] 1 0 (by decide))
  have Z3976 := (m.poolC true [11, 13] [4] 0 1 (by decide))
  have Z3978 := (m.poolC true [11, 19] [2] 1 0 (by decide))
  have Z3982 := (m.poolC true [11, 21] [2] 1 0 (by decide))
  have Z3990 := (m.poolC true [11, 26] [2] 1 0 (by decide))
  have Z3992 := (m.poolC true [11, 26] [4] 0 1 (by decide))
  have Z3994 := (m.poolC true [11, 28] [2] 1 0 (by decide))
  have Z3996 := (m.poolC true [11, 28] [4] 0 1 (by decide))
  have Z3998 := (m.poolC true [11, 31] [2] 1 0 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4006 := (m.poolC true [11, 37] [2] 1 0 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4011 := (m.poolC true [11, 41] [4] 0 0 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4018 := (m.poolC true [11, 44] [2] 1 0 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4024 := (m.poolC true [11, 47] [4] 0 1 (by decide))
  have Z4026 := (m.poolC true [11, 49] [2] 1 0 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4038 := (m.poolC true [11, 55] [2] 1 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4050 := (m.poolC true [13, 19] [2] 1 0 (by decide))
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4062 := (m.poolC true [13, 26] [2] 1 0 (by decide))
  have Z4066 := (m.poolC true [13, 28] [2] 1 0 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4072 := (m.poolC true [13, 31] [4] 0 1 (by decide))
  have Z4074 := (m.poolC true [13, 35] [2] 1 0 (by decide))
  have Z4078 := (m.poolC true [13, 37] [2] 1 0 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4086 := (m.poolC true [13, 42] [2] 1 0 (by decide))
  have Z4090 := (m.poolC true [13, 44] [2] 1 0 (by decide))
  have Z4094 := (m.poolC true [13, 47] [2] 1 0 (by decide))
  have Z4098 := (m.poolC true [13, 49] [2] 1 0 (by decide))
  have Z4102 := (m.poolC true [13, 50] [2] 1 0 (by decide))
  have Z4103 := (m.poolC true [13, 50] [4] 0 0 (by decide))
  have Z4110 := (m.poolC true [13, 55] [2] 1 0 (by decide))
  have Z4112 := (m.poolC true [13, 55] [4] 0 1 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4122 := (m.poolC true [19, 21] [2] 1 0 (by decide))
  have Z4130 := (m.poolC true [19, 26] [2] 1 0 (by decide))
  have Z4137 := (m.poolC true [19, 31] [2] 0 0 (by decide))
  have Z4138 := (m.poolC true [19, 31] [2] 1 0 (by decide))
  have Z4139 := (m.poolC true [19, 31] [4] 0 0 (by decide))
  have Z4142 := (m.poolC true [19, 35] [2] 1 0 (by decide))
  have Z4146 := (m.poolC true [19, 37] [2] 1 0 (by decide))
  have Z4150 := (m.poolC true [19, 41] [2] 1 0 (by decide))
  have Z4154 := (m.poolC true [19, 42] [2] 1 0 (by decide))
  have Z4158 := (m.poolC true [19, 44] [2] 1 0 (by decide))
  have Z4162 := (m.poolC true [19, 47] [2] 1 0 (by decide))
  have Z4166 := (m.poolC true [19, 49] [2] 1 0 (by decide))
  have Z4167 := (m.poolC true [19, 49] [4] 0 0 (by decide))
  have Z4170 := (m.poolC true [19, 50] [2] 1 0 (by decide))
  have Z4174 := (m.poolC true [19, 52] [2] 1 0 (by decide))
  have Z4178 := (m.poolC true [19, 55] [2] 1 0 (by decide))
  have Z4180 := (m.poolC true [19, 55] [4] 0 1 (by decide))
  have Z4182 := (m.poolC true [19, 59] [2] 1 0 (by decide))
  have Z4193 := (m.poolC true [21, 26] [2] 0 0 (by decide))
  have Z4194 := (m.poolC true [21, 26] [2] 1 0 (by decide))
  have Z4196 := (m.poolC true [21, 26] [4] 0 1 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4201 := (m.poolC true [21, 31] [2] 0 0 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4204 := (m.poolC true [21, 31] [4] 0 1 (by decide))
  have Z4206 := (m.poolC true [21, 35] [2] 1 0 (by decide))
  have Z4208 := (m.poolC true [21, 35] [4] 0 1 (by decide))
  have Z4210 := (m.poolC true [21, 37] [2] 1 0 (by decide))
  have Z4212 := (m.poolC true [21, 37] [4] 0 1 (by decide))
  have Z4214 := (m.poolC true [21, 41] [2] 1 0 (by decide))
  have Z4216 := (m.poolC true [21, 41] [4] 0 1 (by decide))
  have Z4218 := (m.poolC true [21, 42] [2] 1 0 (by decide))
  have Z4222 := (m.poolC true [21, 44] [2] 1 0 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4226 := (m.poolC true [21, 47] [2] 1 0 (by decide))
  have Z4228 := (m.poolC true [21, 47] [4] 0 1 (by decide))
  have Z4230 := (m.poolC true [21, 49] [2] 1 0 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4233 := (m.poolC true [21, 50] [2] 0 0 (by decide))
  have Z4235 := (m.poolC true [21, 50] [4] 0 0 (by decide))
  have Z4237 := (m.poolC true [21, 52] [2] 0 0 (by decide))
  have Z4238 := (m.poolC true [21, 52] [2] 1 0 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4242 := (m.poolC true [21, 55] [2] 1 0 (by decide))
  have Z4246 := (m.poolC true [21, 59] [2] 1 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4314 := (m.poolC true [26, 28] [2] 1 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4318 := (m.poolC true [26, 31] [2] 1 0 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4326 := (m.poolC true [26, 37] [2] 1 0 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4338 := (m.poolC true [26, 44] [2] 1 0 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4346 := (m.poolC true [26, 49] [2] 1 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4351 := (m.poolC true [26, 50] [4] 0 0 (by decide))
  have Z4353 := (m.poolC true [26, 52] [2] 0 0 (by decide))
  have Z4354 := (m.poolC true [26, 52] [2] 1 0 (by decide))
  have Z4355 := (m.poolC true [26, 52] [4] 0 0 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4358 := (m.poolC true [26, 55] [2] 1 0 (by decide))
  have Z4359 := (m.poolC true [26, 55] [4] 0 0 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4372 := (m.poolC true [28, 31] [4] 0 1 (by decide))
  have Z4380 := (m.poolC true [28, 37] [4] 0 1 (by decide))
  have Z4382 := (m.poolC true [28, 41] [2] 1 0 (by decide))
  have Z4384 := (m.poolC true [28, 41] [4] 0 1 (by decide))
  have Z4386 := (m.poolC true [28, 42] [2] 1 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4394 := (m.poolC true [28, 47] [2] 1 0 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4397 := (m.poolC true [28, 49] [2] 0 0 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4403 := (m.poolC true [28, 50] [4] 0 0 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4414 := (m.poolC true [28, 59] [2] 1 0 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4421 := (m.poolC true [31, 35] [2] 0 0 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4423 := (m.poolC true [31, 35] [4] 0 0 (by decide))
  have Z4424 := (m.poolC true [31, 35] [4] 0 1 (by decide))
  have Z4425 := (m.poolC true [31, 37] [2] 0 0 (by decide))
  have Z4426 := (m.poolC true [31, 37] [2] 1 0 (by decide))
  have Z4427 := (m.poolC true [31, 37] [4] 0 0 (by decide))
  have Z4428 := (m.poolC true [31, 37] [4] 0 1 (by decide))
  have Z4429 := (m.poolC true [31, 41] [2] 0 0 (by decide))
  have Z4430 := (m.poolC true [31, 41] [2] 1 0 (by decide))
  have Z4431 := (m.poolC true [31, 41] [4] 0 0 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4438 := (m.poolC true [31, 44] [2] 1 0 (by decide))
  have Z4440 := (m.poolC true [31, 44] [4] 0 1 (by decide))
  have Z4442 := (m.poolC true [31, 47] [2] 1 0 (by decide))
  have Z4446 := (m.poolC true [31, 49] [2] 1 0 (by decide))
  have Z4450 := (m.poolC true [31, 50] [2] 1 0 (by decide))
  have Z4451 := (m.poolC true [31, 50] [4] 0 0 (by decide))
  have Z4454 := (m.poolC true [31, 52] [2] 1 0 (by decide))
  have Z4456 := (m.poolC true [31, 52] [4] 0 1 (by decide))
  have Z4458 := (m.poolC true [31, 55] [2] 1 0 (by decide))
  have Z4460 := (m.poolC true [31, 55] [4] 0 1 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4470 := (m.poolC true [35, 37] [2] 1 0 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4482 := (m.poolC true [35, 44] [2] 1 0 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4492 := (m.poolC true [35, 49] [4] 0 1 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4495 := (m.poolC true [35, 50] [4] 0 0 (by decide))
  have Z4498 := (m.poolC true [35, 52] [2] 1 0 (by decide))
  have Z4502 := (m.poolC true [35, 55] [2] 1 0 (by decide))
  have Z4504 := (m.poolC true [35, 55] [4] 0 1 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4518 := (m.poolC true [37, 42] [2] 1 0 (by decide))
  have Z4526 := (m.poolC true [37, 47] [2] 1 0 (by decide))
  have Z4529 := (m.poolC true [37, 49] [2] 0 0 (by decide))
  have Z4531 := (m.poolC true [37, 49] [4] 0 0 (by decide))
  have Z4534 := (m.poolC true [37, 50] [2] 1 0 (by decide))
  have Z4535 := (m.poolC true [37, 50] [4] 0 0 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4540 := (m.poolC true [37, 52] [4] 0 1 (by decide))
  have Z4542 := (m.poolC true [37, 55] [2] 1 0 (by decide))
  have Z4546 := (m.poolC true [37, 59] [2] 1 0 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4571 := (m.poolC true [41, 50] [4] 0 0 (by decide))
  have Z4574 := (m.poolC true [41, 52] [2] 1 0 (by decide))
  have Z4578 := (m.poolC true [41, 55] [2] 1 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4598 := (m.poolC true [42, 49] [2] 1 0 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4603 := (m.poolC true [42, 50] [4] 0 0 (by decide))
  have Z4606 := (m.poolC true [42, 52] [2] 1 0 (by decide))
  have Z4610 := (m.poolC true [42, 55] [2] 1 0 (by decide))
  have Z4612 := (m.poolC true [42, 55] [4] 0 1 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4622 := (m.poolC true [44, 47] [2] 1 0 (by decide))
  have Z4631 := (m.poolC true [44, 50] [4] 0 0 (by decide))
  have Z4638 := (m.poolC true [44, 55] [2] 1 0 (by decide))
  have Z4642 := (m.poolC true [44, 59] [2] 1 0 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4655 := (m.poolC true [47, 50] [4] 0 0 (by decide))
  have Z4658 := (m.poolC true [47, 52] [2] 1 0 (by decide))
  have Z4662 := (m.poolC true [47, 55] [2] 1 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4674 := (m.poolC true [49, 50] [2] 1 0 (by decide))
  have Z4675 := (m.poolC true [49, 50] [4] 0 0 (by decide))
  have Z4681 := (m.poolC true [49, 55] [2] 0 0 (by decide))
  have Z4682 := (m.poolC true [49, 55] [2] 1 0 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4684 := (m.poolC true [49, 55] [4] 0 1 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4694 := (m.poolC true [50, 52] [2] 1 0 (by decide))
  have Z4695 := (m.poolC true [50, 52] [4] 0 0 (by decide))
  have Z4698 := (m.poolC true [50, 55] [2] 1 0 (by decide))
  have Z4699 := (m.poolC true [50, 55] [4] 0 0 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4710 := (m.poolC true [52, 55] [2] 1 0 (by decide))
  have Z4714 := (m.poolC true [52, 59] [2] 1 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4722 := (m.poolC true [55, 59] [2] 1 0 (by decide))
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
  have Z4747 := (m.poolC true [11, 13, 52] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [11, 19, 49] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [11, 21, 50] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [11, 21, 52] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [11, 26, 50] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [11, 26, 52] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [11, 28, 49] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [11, 28, 50] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [11, 28, 52] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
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
  have Z4835 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [11, 35, 50] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [11, 35, 52] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [11, 37, 50] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [11, 37, 52] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [11, 42, 50] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [11, 44, 50] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [11, 47, 52] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [11, 49, 52] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [11, 50, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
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
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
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
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [13, 35, 52] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [13, 52, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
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
  have Z5070 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [19, 26, 50] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [19, 26, 52] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [19, 28, 42] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [19, 28, 49] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [19, 28, 50] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [19, 28, 52] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [19, 31, 50] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [19, 31, 52] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [19, 37, 50] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [19, 37, 52] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [19, 41, 52] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [19, 42, 49] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [19, 44, 49] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [19, 44, 52] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [19, 49, 52] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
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
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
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
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [21, 42, 52] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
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
  have Z5440 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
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
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 52] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 52, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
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
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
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
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 52, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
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
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 52] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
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
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [35, 44, 50] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [37, 42, 52] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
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
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 52] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 52] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 52, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 52] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 36] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 23, 46] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 20, 43] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 36, 43] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [12, 18, 51] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [12, 33, 43] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [12, 34, 43] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 36] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 20, 43] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 23, 36] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 36, 43] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 23, 54] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 36, 43] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [20, 34, 43] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [20, 36, 43] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [23, 36, 43] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [36, 51, 54] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  intro h28 h30 h44 h46 h52 h54 h61 h64 h74 h84 h86 h89 h90 h94 h108 h123 h127 h128
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := posOk (f:=f) (i:=30) ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mpr h30)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := negOk (f:=f) (i:=54) (fun eq => h54 ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u89 := negOk (f:=f) (i:=89) (fun eq => h89 ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u26 := (R u90 Z1288 90)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u58 := (R u62 (R u30 Z3190 30) 62)
  have u63 := (R u127 Z3211 127)
  have u122 := (R u126 (R u121 (R u90 Z2998 90) 121) 126)
  have u125 := (R u127 (R u126 (R u121 Z3151 121) 126) 127)
  have u92 := (R (R (R u90 (R (R Z1337 u74 74) u89 89) 90) u94 94) u122 122)
  have u82 := (R (R (R u90 (R (R Z1339 u74 74) u89 89) 90) u94 94) u122 122)
  have u18 := (R u82 Z864 82)
  have good : Claims4 f s36023 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3860,(R (R Z6988 u44 44) u108 108),(R u1 Z4 1)⟩,⟨(R u65 Z853 65),(R Z4782 u86 86),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1925,(R Z5185 u84 84),Z1925,Z1925⟩,⟨Z2709,Z5615,Z2709,Z2709⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),(R Z4162 u84 84),Z7275,(R u71 (R u65 Z232 65) 71)⟩,⟨Z1194,Z4878,Z1194,Z1194⟩,⟨Z2064,(R Z5273 u86 86),Z2064,Z2064⟩,⟨Z2916,Z5708,Z2916,Z2916⟩⟩,⟨⟨Z453,Z4397,(R (R Z7708 u44 44) u108 108),Z453⟩,⟨Z1580,Z4980,Z1580,Z1580⟩,⟨(R (R Z2319 u46 46) u61 61),Z5455,(R (R Z2319 u46 46) u61 61),(R (R Z2319 u46 46) u61 61)⟩,⟨Z3412,Z5804,Z3412,Z3412⟩⟩,⟨⟨(R u30 Z669 30),Z4614,(R u30 Z669 30),(R u30 Z669 30)⟩,⟨Z1761,(R Z5097 u84 84),Z1761,Z1761⟩,⟨Z2507,Z5535,Z2507,Z2507⟩,⟨Z3707,Z6786,Z3707,Z3707⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3976,(R Z7056 u74 74),(R u65 Z29 65)⟩,⟨(R Z966 u84 84),Z4816,(R Z966 u84 84),(R Z966 u84 84)⟩,⟨Z1960,(R Z5220 u86 86),Z1960,Z1960⟩,⟨Z2758,Z5635,Z2758,Z2758⟩⟩,⟨⟨(R u7 Z317 7),(R Z4208 u86 86),(R Z7305 u52 52),(R u7 Z317 7)⟩,⟨Z1341,(R (R Z4904 u84 84) u86 86),Z1341,Z1341⟩,⟨Z2082,(R Z5292 u86 86),Z2082,Z2082⟩,⟨(R u121 Z2961 121),Z5728,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨Z532,Z4431,(R (R (R Z7792 u44 44) u52 52) u108 108),Z532⟩,⟨(R u92 Z1638 92),Z5000,(R u92 Z1638 92),(R u92 Z1638 92)⟩,⟨(R u126 Z2377 126),Z5473,(R u126 Z2377 126),(R u126 Z2377 126)⟩,⟨Z3470,Z5835,Z3470,Z3470⟩⟩,⟨⟨(R u7 Z720 7),Z4684,(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1797,(R Z5115 u84 84),Z1797,Z1797⟩,⟨(R u121 Z2548 121),Z5557,(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3741,(R Z6837 u52 52),Z3741,Z3741⟩⟩⟩,⟨⟨⟨(R u82 (R u65 Z67 65) 82),Z4026,(R (R (R Z7124 u44 44) u74 74) u108 108),(R u82 (R u65 Z67 65) 82)⟩,⟨(R Z1070 u86 86),Z4834,(R Z1070 u86 86),(R Z1070 u86 86)⟩,⟨(R u7 Z1992 7),(R Z5238 u86 86),(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨Z2826,Z5657,Z2826,Z2826⟩⟩,⟨⟨Z334,(R Z4239 u86 86),(R Z7442 u52 52),Z334⟩,⟨(R u92 Z1427 92),(R Z4926 u86 86),(R u92 Z1427 92),(R u92 Z1427 92)⟩,⟨(R u121 Z2128 121),Z5419,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u127 Z3257 127),Z5756,(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨(R (R Z571 u28 28) u44 44),Z4486,(R (R (R Z7828 u44 44) u52 52) u108 108),(R (R Z571 u28 28) u44 44)⟩,⟨(R u65 Z1701 65),Z5033,(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨Z2408,Z5496,Z2408,Z2408⟩,⟨Z3559,(R Z6713 u74 74),Z3559,Z3559⟩⟩,⟨⟨Z771,Z4739,Z771,Z771⟩,⟨Z1845,(R Z5138 u84 84),Z1845,Z1845⟩,⟨(R Z2607 u122 122),Z5577,(R Z2607 u122 122),(R Z2607 u122 122)⟩,⟨Z3784,(R (R Z6880 u44 44) u108 108),Z3784,Z3784⟩⟩⟩,⟨⟨⟨Z164,Z4098,(R Z7200 u52 52),Z164⟩,⟨(R u7 Z1146 7),Z4855,(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z2030,(R Z5255 u86 86),Z2030,Z2030⟩,⟨(R u127 Z2866 127),Z5681,(R u127 Z2866 127),(R u127 Z2866 127)⟩⟩,⟨⟨(R u71 Z366 71),Z4351,(R (R Z7614 u44 44) u108 108),(R u71 Z366 71)⟩,⟨(R (R Z1497 u94 94) u125 125),Z4960,(R (R Z1497 u94 94) u125 125),(R (R Z1497 u94 94) u125 125)⟩,⟨(R Z2212 u44 44),Z5436,(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨Z3339,Z5779,Z3339,Z3339⟩⟩,⟨⟨Z635,Z4540,Z635,Z635⟩,⟨Z1741,(R (R Z5061 u84 84) u86 86),Z1741,Z1741⟩,⟨Z2449,Z5517,Z2449,Z2449⟩,⟨Z3633,(R Z6747 u74 74),Z3633,Z3633⟩⟩,⟨⟨Z800,(R Z4761 u84 84),Z800,Z800⟩,⟨Z1879,(R Z5157 u84 84),Z1879,Z1879⟩,⟨Z2651,Z5598,Z2651,Z2651⟩,⟨Z3826,Z6923,Z3826,Z3826⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3864,(R Z7014 u52 52),(R u1 Z15 1)⟩,⟨(R (R (R u82 Z913 82) u84 84) u86 86),Z4802,(R (R (R u82 Z913 82) u84 84) u86 86),(R (R (R u82 Z913 82) u84 84) u86 86)⟩,⟨(R (R Z1945 u46 46) u54 54),(R Z5208 u86 86),(R (R Z1945 u46 46) u54 54),(R (R Z1945 u46 46) u54 54)⟩,⟨(R Z2716 u84 84),Z5621,(R Z2716 u84 84),(R Z2716 u84 84)⟩⟩,⟨⟨Z268,(R Z4174 u84 84),(R (R Z7283 u44 44) u108 108),Z268⟩,⟨Z1200,Z4884,Z1200,Z1200⟩,⟨Z2070,(R Z5278 u86 86),Z2070,Z2070⟩,⟨(R Z2925 u128 128),Z5713,(R Z2925 u128 128),(R Z2925 u128 128)⟩⟩,⟨⟨(R Z464 u26 26),Z4414,(R (R Z7719 u44 44) u108 108),(R Z464 u26 26)⟩,⟨(R u127 Z1588 127),Z4984,(R u127 Z1588 127),(R u127 Z1588 127)⟩,⟨Z2323,Z5459,Z2323,Z2323⟩,⟨Z3424,Z5809,Z3424,Z3424⟩⟩,⟨⟨Z693,Z4642,Z693,Z693⟩,⟨Z1765,(R Z5102 u84 84),Z1765,Z1765⟩,⟨(R u57 Z2516 57),Z5539,(R u57 Z2516 57),(R u57 Z2516 57)⟩,⟨Z3713,Z6792,Z3713,Z3713⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3992,(R Z7063 u74 74),(R u65 Z33 65)⟩,⟨Z976,Z4821,Z976,Z976⟩,⟨Z1965,(R Z5225 u86 86),Z1965,Z1965⟩,⟨(R Z2767 u125 125),Z5640,(R Z2767 u125 125),(R Z2767 u125 125)⟩⟩,⟨⟨(R u71 Z321 71),(R Z4216 u86 86),(R Z7375 u52 52),(R u71 Z321 71)⟩,⟨(R Z1363 u28 28),(R Z4910 u84 84),(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨(R u57 Z2091 57),(R Z5296 u86 86),(R u57 Z2091 57),(R u57 Z2091 57)⟩,⟨(R u57 Z3022 57),Z5738,(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨Z541,Z4442,(R Z7806 u52 52),Z541⟩,⟨Z1659,Z5007,Z1659,Z1659⟩,⟨(R u126 Z2386 126),Z5477,(R u126 Z2386 126),(R u126 Z2386 126)⟩,⟨Z3500,Z5844,Z3500,Z3500⟩⟩,⟨⟨(R u71 Z736 71),Z4698,(R u71 Z736 71),(R u71 Z736 71)⟩,⟨Z1814,(R Z5119 u84 84),Z1814,Z1814⟩,⟨Z2560,Z5562,Z2560,Z2560⟩,⟨Z3759,Z6858,Z3759,Z3759⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R Z4050 u84 84),(R Z7147 u74 74),(R u7 (R u1 Z89 1) 7)⟩,⟨Z1075,Z4840,Z1075,Z1075⟩,⟨(R u7 Z1997 7),(R Z5242 u86 86),(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨Z2848,Z5661,Z2848,Z2848⟩⟩,⟨⟨(R u7 Z338 7),(R Z4248 u86 86),(R (R Z7464 u44 44) u108 108),(R u7 Z338 7)⟩,⟨(R u92 (R u90 Z1436 90) 92),(R Z4930 u86 86),(R u92 (R u90 Z1436 90) 92),(R u92 (R u90 Z1436 90) 92)⟩,⟨(R (R (R Z2159 u44 44) u46 46) u58 58),Z5423,(R (R (R Z2159 u44 44) u46 46) u58 58),(R (R (R Z2159 u44 44) u46 46) u58 58)⟩,⟨(R (R u127 (R Z3261 u125 125) 127) u128 128),Z5761,(R (R u127 (R Z3261 u125 125) 127) u128 128),(R (R u127 (R Z3261 u125 125) 127) u128 128)⟩⟩,⟨⟨(R u92 Z589 92),Z4495,(R Z7842 u52 52),(R u92 Z589 92)⟩,⟨Z1712,Z5039,Z1712,Z1712⟩,⟨Z2431,Z5501,Z2431,Z2431⟩,⟨Z3579,Z6723,Z3579,Z3579⟩⟩,⟨⟨Z779,Z4743,Z779,Z779⟩,⟨Z1856,(R Z5142 u84 84),Z1856,Z1856⟩,⟨Z2630,Z5582,Z2630,Z2630⟩,⟨Z3792,(R Z6893 u74 74),Z3792,Z3792⟩⟩⟩,⟨⟨⟨(R Z188 u84 84),Z4112,(R (R Z7223 u44 44) u108 108),(R Z188 u84 84)⟩,⟨(R u71 Z1163 71),Z4862,(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨Z2041,(R Z5260 u86 86),Z2041,Z2041⟩,⟨Z2878,Z5688,Z2878,Z2878⟩⟩,⟨⟨(R u71 Z370 71),Z4356,(R (R Z7623 u44 44) u108 108),(R u71 Z370 71)⟩,⟨(R u62 (R u30 Z1509 30) 62),Z4964,(R u62 (R u30 Z1509 30) 62),(R u62 (R u30 Z1509 30) 62)⟩,⟨Z2230,Z5440,Z2230,Z2230⟩,⟨Z3357,Z5784,Z3357,Z3357⟩⟩,⟨⟨Z647,Z4570,Z647,Z647⟩,⟨Z1749,(R (R Z5065 u84 84) u86 86),Z1749,Z1749⟩,⟨(R (R (R Z2477 u44 44) u46 46) u64 64),Z5522,(R (R (R Z2477 u44 44) u46 46) u64 64),(R (R (R Z2477 u44 44) u46 46) u64 64)⟩,⟨Z3649,Z6752,Z3649,Z3649⟩⟩,⟨⟨Z805,(R Z4769 u86 86),Z805,Z805⟩,⟨Z1900,(R Z5166 u84 84),Z1900,Z1900⟩,⟨(R Z2663 u123 123),Z5602,(R Z2663 u123 123),(R Z2663 u123 123)⟩,⟨Z3830,(R (R Z6928 u44 44) u108 108),Z3830,Z3830⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3881,(R Z7029 u52 52),(R u65 Z20 65)⟩,⟨Z922,Z4807,Z922,Z922⟩,⟨Z1951,(R Z5212 u86 86),Z1951,Z1951⟩,⟨Z2735,Z5626,Z2735,Z2735⟩⟩,⟨⟨Z286,(R Z4193 u86 86),Z7294,Z286⟩,⟨Z1228,Z4889,Z1228,Z1228⟩,⟨Z2074,(R Z5282 u86 86),Z2074,Z2074⟩,⟨(R Z2930 u128 128),Z5719,(R Z2930 u128 128),(R Z2930 u128 128)⟩⟩,⟨⟨Z503,Z4423,(R (R (R Z7728 u44 44) u52 52) u108 108),Z503⟩,⟨(R u127 Z1595 127),Z4988,(R u127 Z1595 127),(R u127 Z1595 127)⟩,⟨Z2334,Z5464,Z2334,Z2334⟩,⟨Z3430,Z5817,Z3430,Z3430⟩⟩,⟨⟨(R (R Z703 u74 74) u94 94),Z4658,(R (R Z703 u74 74) u94 94),(R (R Z703 u74 74) u94 94)⟩,⟨Z1773,(R Z5106 u84 84),Z1773,Z1773⟩,⟨(R u57 Z2524 57),Z5544,(R u57 Z2524 57),(R u57 Z2524 57)⟩,⟨Z3721,Z6812,Z3721,Z3721⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4002,(R Z7074 u74 74),(R u1 Z37 1)⟩,⟨(R (R (R Z996 u18 18) u28 28) u52 52),Z4826,(R (R (R Z996 u18 18) u28 28) u52 52),(R (R (R Z996 u18 18) u28 28) u52 52)⟩,⟨Z1972,(R Z5229 u86 86),Z1972,Z1972⟩,⟨(R u126 Z2800 126),Z5645,(R u126 Z2800 126),(R u126 Z2800 126)⟩⟩,⟨⟨(R u71 Z326 71),(R Z4226 u86 86),Z7416,(R u71 Z326 71)⟩,⟨(R u92 Z1372 92),(R Z4915 u84 84),(R u92 Z1372 92),(R u92 Z1372 92)⟩,⟨(R u121 Z2112 121),(R Z5301 u86 86),(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨Z3071,Z5743,Z3071,Z3071⟩⟩,⟨⟨Z546,Z4454,(R (R (R Z7813 u44 44) u52 52) u108 108),Z546⟩,⟨(R u1 Z1672 1),Z5012,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R u126 Z2393 126),Z5484,(R u126 Z2393 126),(R u126 Z2393 126)⟩,⟨Z3509,Z5854,Z3509,Z3509⟩⟩,⟨⟨(R u71 Z745 71),Z4714,(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1818,(R Z5123 u84 84),Z1818,Z1818⟩,⟨(R (R (R (R Z2586 u18 18) u52 52) u54 54) u58 58),Z5567,(R (R (R (R Z2586 u18 18) u52 52) u54 54) u58 58),(R (R (R (R Z2586 u18 18) u52 52) u54 54) u58 58)⟩,⟨Z3763,(R Z6867 u52 52),Z3763,Z3763⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z4068,(R (R (R Z7163 u44 44) u74 74) u108 108),(R u71 (R u65 Z115 65) 71)⟩,⟨(R u30 Z1090 30),Z4844,(R u30 Z1090 30),(R u30 Z1090 30)⟩,⟨(R u71 Z2013 71),(R Z5247 u86 86),(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨(R u127 Z2853 127),Z5666,(R u127 Z2853 127),(R u127 Z2853 127)⟩⟩,⟨⟨(R u7 Z342 7),Z4322,(R (R Z7483 u44 44) u108 108),(R u7 Z342 7)⟩,⟨(R u30 Z1453 30),(R Z4934 u86 86),(R u30 Z1453 30),(R u30 Z1453 30)⟩,⟨(R (R Z2183 u108 108) u122 122),Z5427,(R (R Z2183 u108 108) u122 122),(R (R Z2183 u108 108) u122 122)⟩,⟨Z3319,Z5766,Z3319,Z3319⟩⟩,⟨⟨Z615,Z4506,(R (R (R Z7849 u44 44) u52 52) u108 108),Z615⟩,⟨Z1723,Z5048,Z1723,Z1723⟩,⟨(R u127 Z2435 127),Z5509,(R u127 Z2435 127),(R u127 Z2435 127)⟩,⟨Z3610,(R Z6732 u74 74),Z3610,Z3610⟩⟩,⟨⟨Z787,Z4748,Z787,Z787⟩,⟨(R Z1865 u108 108),(R Z5146 u84 84),(R Z1865 u108 108),(R Z1865 u108 108)⟩,⟨(R Z2635 u52 52),Z5589,(R Z2635 u52 52),(R Z2635 u52 52)⟩,⟨Z3806,(R (R (R Z6897 u44 44) u74 74) u108 108),Z3806,Z3806⟩⟩⟩,⟨⟨⟨(R Z192 u84 84),(R Z4137 u84 84),(R (R Z7244 u44 44) u108 108),(R Z192 u84 84)⟩,⟨(R u71 Z1171 71),Z4866,(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨Z2047,(R Z5264 u86 86),Z2047,Z2047⟩,⟨(R (R Z2902 u54 54) u64 64),Z5694,(R (R Z2902 u54 54) u64 64),(R (R Z2902 u54 54) u64 64)⟩⟩,⟨⟨(R u1 Z392 1),Z4372,(R (R Z7639 u44 44) u108 108),(R u1 Z392 1)⟩,⟨(R u62 (R u30 Z1520 30) 62),Z4969,(R u62 (R u30 Z1520 30) 62),(R u62 (R u30 Z1520 30) 62)⟩,⟨(R (R Z2239 u108 108) u123 123),Z5446,(R (R Z2239 u108 108) u123 123),(R (R Z2239 u108 108) u123 123)⟩,⟨Z3376,Z5793,Z3376,Z3376⟩⟩,⟨⟨Z652,Z4582,Z652,Z652⟩,⟨Z1753,(R (R Z5069 u84 84) u86 86),Z1753,Z1753⟩,⟨Z2484,Z5526,Z2484,Z2484⟩,⟨Z3656,(R (R Z6760 u44 44) u108 108),Z3656,Z3656⟩⟩,⟨⟨Z809,(R Z4773 u86 86),Z809,Z809⟩,⟨Z1909,(R Z5172 u84 84),Z1909,Z1909⟩,⟨Z2694,Z5606,Z2694,Z2694⟩,⟨Z3835,Z6938,Z3835,Z3835⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3915,(R Z7040 u74 74),(R u65 Z25 65)⟩,⟨Z938,Z4811,Z938,Z938⟩,⟨Z1955,(R Z5216 u86 86),Z1955,Z1955⟩,⟨(R (R Z2744 u54 54) u61 61),Z5630,(R (R Z2744 u54 54) u61 61),(R (R Z2744 u54 54) u61 61)⟩⟩,⟨⟨Z295,(R Z4201 u86 86),Z7300,Z295⟩,⟨(R Z1233 u84 84),Z4895,(R Z1233 u84 84),(R Z1233 u84 84)⟩,⟨Z2078,(R Z5287 u86 86),Z2078,Z2078⟩,⟨(R u57 Z2945 57),Z5723,(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨Z515,Z4427,(R Z7774 u52 52),Z515⟩,⟨Z1606,Z4993,Z1606,Z1606⟩,⟨(R Z2344 u125 125),Z5468,(R Z2344 u125 125),(R Z2344 u125 125)⟩,⟨Z3445,Z5826,Z3445,Z3445⟩⟩,⟨⟨(R u7 Z713 7),Z4675,(R u7 Z713 7),(R u7 Z713 7)⟩,⟨Z1788,(R Z5110 u84 84),Z1788,Z1788⟩,⟨(R u121 Z2541 121),Z5548,(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3735,(R (R Z6825 u44 44) u108 108),Z3735,Z3735⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4014,(R (R Z7080 u52 52) u74 74),(R u1 Z44 1)⟩,⟨Z1046,Z4830,Z1046,Z1046⟩,⟨(R u7 Z1981 7),(R Z5233 u86 86),(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R u126 Z2812 126),Z5653,(R u126 Z2812 126),(R u126 Z2812 126)⟩⟩,⟨⟨(R u71 Z330 71),(R Z4233 u86 86),(R (R Z7430 u44 44) u108 108),(R u71 Z330 71)⟩,⟨(R u92 (R u90 Z1421 90) 92),(R Z4922 u86 86),(R u92 (R u90 Z1421 90) 92),(R u92 (R u90 Z1421 90) 92)⟩,⟨(R u121 Z2121 121),(R Z5307 u86 86),(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨(R (R (R (R (R Z3097 u28 28) u44 44) u52 52) u58 58) u64 64),Z5748,(R (R (R (R (R Z3097 u28 28) u44 44) u52 52) u58 58) u64 64),(R (R (R (R (R Z3097 u28 28) u44 44) u52 52) u58 58) u64 64)⟩⟩,⟨⟨Z557,Z4462,(R Z7821 u52 52),Z557⟩,⟨(R u65 Z1694 65),Z5019,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2402,Z5491,Z2402,Z2402⟩,⟨Z3519,Z5860,Z3519,Z3519⟩⟩,⟨⟨(R u71 Z751 71),(R Z4734 u86 86),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1831,(R Z5128 u84 84),Z1831,Z1831⟩,⟨Z2598,Z5572,Z2598,Z2598⟩,⟨Z3778,Z6875,Z3778,Z3778⟩⟩⟩,⟨⟨⟨Z141,Z4082,Z7181,Z141⟩,⟨(R u7 Z1139 7),Z4849,(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u71 Z2021 71),(R Z5251 u86 86),(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R u127 Z2859 127),Z5670,(R u127 Z2859 127),(R u127 Z2859 127)⟩⟩,⟨⟨(R u71 Z362 71),Z4338,(R (R Z7584 u44 44) u108 108),(R u71 Z362 71)⟩,⟨(R Z1473 u61 61),Z4954,(R Z1473 u61 61),(R Z1473 u61 61)⟩,⟨(R (R (R Z2188 u74 74) u108 108) u122 122),Z5432,(R (R (R Z2188 u74 74) u108 108) u122 122),(R (R (R Z2188 u74 74) u108 108) u122 122)⟩,⟨Z3327,Z5772,Z3327,Z3327⟩⟩,⟨⟨Z628,Z4531,Z628,Z628⟩,⟨Z1730,Z5054,Z1730,Z1730⟩,⟨(R u127 Z2441 127),Z5513,(R u127 Z2441 127),(R u127 Z2441 127)⟩,⟨Z3618,(R Z6740 u74 74),Z3618,Z3618⟩⟩,⟨⟨Z795,(R Z4755 u84 84),Z795,Z795⟩,⟨(R Z1869 u108 108),(R Z5151 u84 84),(R Z1869 u108 108),(R Z1869 u108 108)⟩,⟨Z2643,Z5593,Z2643,Z2643⟩,⟨Z3821,Z6912,Z3821,Z3821⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),(R Z4146 u84 84),Z7266,(R u7 (R u1 Z206 1) 7)⟩,⟨Z1177,Z4873,Z1177,Z1177⟩,⟨Z2058,(R Z5269 u86 86),Z2058,Z2058⟩,⟨Z2908,Z5699,Z2908,Z2908⟩⟩,⟨⟨(R u65 Z428 65),Z4386,(R Z7676 u52 52),(R u65 Z428 65)⟩,⟨Z1555,Z4975,Z1555,Z1555⟩,⟨Z2310,Z5450,Z2310,Z2310⟩,⟨Z3385,Z5799,Z3385,Z3385⟩⟩,⟨⟨Z657,Z4603,Z657,Z657⟩,⟨Z1757,(R Z5091 u84 84),Z1757,Z1757⟩,⟨(R (R Z2503 u108 108) u128 128),Z5530,(R (R Z2503 u108 108) u128 128),(R (R Z2503 u108 108) u128 128)⟩,⟨Z3670,Z6764,Z3670,Z3670⟩⟩,⟨⟨(R u82 (R u65 Z840 65) 82),(R Z4778 u86 86),(R u82 (R u65 Z840 65) 82),(R u82 (R u65 Z840 65) 82)⟩,⟨Z1921,(R Z5179 u84 84),Z1921,Z1921⟩,⟨Z2700,Z5611,Z2700,Z2700⟩,⟨Z3841,Z6965,Z3841,Z3841⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3861,Z7003,(R u1 Z5 1)⟩,⟨(R u65 Z856 65),Z4799,(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1928,(R Z5187 u84 84),Z1928,Z1928⟩,⟨Z2713,Z5617,Z2713,Z2713⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),(R Z4166 u84 84),(R Z7276 u52 52),(R u71 (R u65 Z233 65) 71)⟩,⟨Z1195,Z4880,Z1195,Z1195⟩,⟨Z2067,(R Z5274 u86 86),Z2067,Z2067⟩,⟨Z2917,Z5709,Z2917,Z2917⟩⟩,⟨⟨Z455,Z4399,(R (R Z7714 u44 44) u108 108),Z455⟩,⟨Z1582,Z4981,Z1582,Z1582⟩,⟨(R (R Z2320 u46 46) u61 61),Z5456,(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,⟨Z3413,Z5805,Z3413,Z3413⟩⟩,⟨⟨Z680,Z4622,Z680,Z680⟩,⟨Z1762,(R Z5098 u84 84),Z1762,Z1762⟩,⟨(R u57 Z2509 57),Z5536,(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3708,Z6787,Z3708,Z3708⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),(R Z3978 u84 84),(R Z7059 u74 74),(R u65 Z30 65)⟩,⟨(R Z967 u84 84),Z4818,(R Z967 u84 84),(R Z967 u84 84)⟩,⟨Z1961,(R Z5222 u86 86),Z1961,Z1961⟩,⟨Z2761,Z5636,Z2761,Z2761⟩⟩,⟨⟨(R u71 Z318 71),(R Z4210 u86 86),(R Z7330 u52 52),(R u71 Z318 71)⟩,⟨Z1355,(R Z4907 u84 84),Z1355,Z1355⟩,⟨Z2083,(R Z5293 u86 86),Z2083,Z2083⟩,⟨(R (R (R (R u121 (R Z2964 u89 89) 121) u122 122) u123 123) u125 125),Z5733,(R (R (R (R u121 (R Z2964 u89 89) 121) u122 122) u123 123) u125 125),(R (R (R (R u121 (R Z2964 u89 89) 121) u122 122) u123 123) u125 125)⟩⟩,⟨⟨Z535,Z4434,(R (R Z7799 u44 44) u108 108),Z535⟩,⟨Z1640,Z5002,Z1640,Z1640⟩,⟨(R u126 Z2380 126),Z5474,(R u126 Z2380 126),(R u126 Z2380 126)⟩,⟨Z3471,Z5838,Z3471,Z3471⟩⟩,⟨⟨(R u7 Z722 7),Z4686,(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1799,(R Z5116 u84 84),Z1799,Z1799⟩,⟨(R u121 Z2550 121),Z5559,(R u121 Z2550 121),(R u121 Z2550 121)⟩,⟨Z3756,(R (R Z6852 u44 44) u108 108),Z3756,Z3756⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4030,(R (R Z7126 u52 52) u74 74),(R u65 Z68 65)⟩,⟨(R Z1072 u86 86),Z4835,(R Z1072 u86 86),(R Z1072 u86 86)⟩,⟨(R u7 Z1993 7),(R Z5239 u86 86),(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨Z2828,Z5658,Z2828,Z2828⟩⟩,⟨⟨(R u7 Z335 7),(R Z4240 u86 86),Z7454,(R u7 Z335 7)⟩,⟨(R u92 Z1430 92),(R Z4927 u86 86),(R u92 Z1430 92),(R u92 Z1430 92)⟩,⟨Z2131,Z5420,Z2131,Z2131⟩,⟨(R (R u127 (R (R Z3258 u123 123) u125 125) 127) u128 128),Z5757,(R (R u127 (R (R Z3258 u123 123) u125 125) 127) u128 128),(R (R u127 (R (R Z3258 u123 123) u125 125) 127) u128 128)⟩⟩,⟨⟨(R (R Z572 u28 28) u44 44),Z4490,(R (R Z7829 u44 44) u108 108),(R (R Z572 u28 28) u44 44)⟩,⟨(R u65 Z1703 65),Z5034,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2423,Z5497,Z2423,Z2423⟩,⟨Z3572,Z6715,Z3572,Z3572⟩⟩,⟨⟨Z774,Z4740,Z774,Z774⟩,⟨Z1847,(R Z5139 u84 84),Z1847,Z1847⟩,⟨Z2613,Z5578,Z2613,Z2613⟩,⟨Z3786,(R Z6883 u52 52),Z3786,Z3786⟩⟩⟩,⟨⟨⟨Z178,Z4102,Z7216,Z178⟩,⟨(R u7 Z1148 7),Z4856,(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z2035,(R Z5256 u86 86),Z2035,Z2035⟩,⟨(R u127 Z2868 127),Z5682,(R u127 Z2868 127),(R u127 Z2868 127)⟩⟩,⟨⟨(R u71 Z367 71),Z4353,(R Z7616 u52 52),(R u71 Z367 71)⟩,⟨(R (R (R Z1498 u89 89) u94 94) u125 125),Z4961,(R (R (R Z1498 u89 89) u94 94) u125 125),(R (R (R Z1498 u89 89) u94 94) u125 125)⟩,⟨(R Z2213 u44 44),Z5437,(R Z2213 u44 44),(R Z2213 u44 44)⟩,⟨Z3351,Z5780,Z3351,Z3351⟩⟩,⟨⟨Z637,Z4542,Z637,Z637⟩,⟨Z1743,(R (R Z5062 u84 84) u86 86),Z1743,Z1743⟩,⟨Z2454,Z5518,Z2454,Z2454⟩,⟨Z3642,Z6748,Z3642,Z3642⟩⟩,⟨⟨Z802,(R Z4762 u84 84),Z802,Z802⟩,⟨Z1888,(R Z5159 u84 84),Z1888,Z1888⟩,⟨Z2658,Z5599,Z2658,Z2658⟩,⟨Z3827,Z6924,Z3827,Z3827⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3866,(R (R Z7018 u44 44) u108 108),(R u1 Z17 1)⟩,⟨Z917,Z4803,Z917,Z917⟩,⟨(R (R Z1948 u46 46) u54 54),(R Z5209 u86 86),(R (R Z1948 u46 46) u54 54),(R (R Z1948 u46 46) u54 54)⟩,⟨(R Z2717 u84 84),Z5622,(R Z2717 u84 84),(R Z2717 u84 84)⟩⟩,⟨⟨Z269,(R Z4178 u84 84),(R (R Z7287 u44 44) u108 108),Z269⟩,⟨Z1201,Z4885,Z1201,Z1201⟩,⟨Z2071,(R Z5279 u86 86),Z2071,Z2071⟩,⟨(R Z2926 u128 128),Z5714,(R Z2926 u128 128),(R Z2926 u128 128)⟩⟩,⟨⟨(R Z466 u26 26),Z4416,(R (R Z7723 u44 44) u108 108),(R Z466 u26 26)⟩,⟨(R u127 Z1589 127),Z4985,(R u127 Z1589 127),(R u127 Z1589 127)⟩,⟨Z2325,Z5460,Z2325,Z2325⟩,⟨Z3425,Z5811,Z3425,Z3425⟩⟩,⟨⟨(R (R Z699 u74 74) u94 94),Z4650,(R (R Z699 u74 74) u94 94),(R (R Z699 u74 74) u94 94)⟩,⟨Z1767,(R Z5103 u84 84),Z1767,Z1767⟩,⟨(R u57 Z2518 57),Z5540,(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3715,Z6806,Z3715,Z3715⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3994,(R (R (R Z7064 u44 44) u74 74) u108 108),(R u65 Z34 65)⟩,⟨(R (R (R Z992 u18 18) u28 28) u52 52),Z4822,(R (R (R Z992 u18 18) u28 28) u52 52),(R (R (R Z992 u18 18) u28 28) u52 52)⟩,⟨Z1966,(R Z5226 u86 86),Z1966,Z1966⟩,⟨(R Z2769 u125 125),Z5641,(R Z2769 u125 125),(R Z2769 u125 125)⟩⟩,⟨⟨(R u71 Z322 71),(R Z4218 u86 86),(R (R Z7379 u44 44) u108 108),(R u71 Z322 71)⟩,⟨(R Z1364 u28 28),(R Z4911 u84 84),(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨(R u57 Z2093 57),(R Z5298 u86 86),(R u57 Z2093 57),(R u57 Z2093 57)⟩,⟨(R u57 Z3032 57),Z5739,(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨Z543,Z4446,(R (R Z7808 u44 44) u108 108),Z543⟩,⟨(R u1 Z1663 1),Z5008,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u126 Z2388 126),Z5478,(R u126 Z2388 126),(R u126 Z2388 126)⟩,⟨Z3503,Z5848,Z3503,Z3503⟩⟩,⟨⟨(R u71 Z739 71),Z4699,(R u71 Z739 71),(R u71 Z739 71)⟩,⟨Z1815,(R Z5120 u84 84),Z1815,Z1815⟩,⟨(R (R (R Z2581 u52 52) u54 54) u58 58),Z5563,(R (R (R Z2581 u52 52) u54 54) u58 58),(R (R (R Z2581 u52 52) u54 54) u58 58)⟩,⟨Z3760,(R (R Z6859 u44 44) u108 108),Z3760,Z3760⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z4056 u86 86),(R (R (R Z7148 u44 44) u74 74) u108 108),(R u7 (R u1 Z99 1) 7)⟩,⟨(R u30 Z1078 30),Z4841,(R u30 Z1078 30),(R u30 Z1078 30)⟩,⟨(R u71 Z2007 71),(R Z5243 u86 86),(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨(R Z2850 u63 63),Z5663,(R Z2850 u63 63),(R Z2850 u63 63)⟩⟩,⟨⟨(R u7 Z339 7),Z4314,(R (R Z7470 u44 44) u108 108),(R u7 Z339 7)⟩,⟨(R u92 (R Z1445 u84 84) 92),(R Z4931 u86 86),(R u92 (R Z1445 u84 84) 92),(R u92 (R Z1445 u84 84) 92)⟩,⟨(R (R Z2161 u46 46) u58 58),Z5424,(R (R Z2161 u46 46) u58 58),(R (R Z2161 u46 46) u58 58)⟩,⟨(R u127 (R (R Z3263 u123 123) u125 125) 127),Z5762,(R u127 (R (R Z3263 u123 123) u125 125) 127),(R u127 (R (R Z3263 u123 123) u125 125) 127)⟩⟩,⟨⟨(R (R Z594 u74 74) u108 108),Z4498,(R (R Z7843 u44 44) u108 108),(R (R Z594 u74 74) u108 108)⟩,⟨Z1714,Z5040,Z1714,Z1714⟩,⟨Z2432,Z5503,Z2432,Z2432⟩,⟨Z3595,Z6725,Z3595,Z3595⟩⟩,⟨⟨Z780,Z4744,Z780,Z780⟩,⟨Z1857,(R Z5143 u84 84),Z1857,Z1857⟩,⟨Z2632,Z5584,Z2632,Z2632⟩,⟨Z3801,(R Z6894 u74 74),Z3801,Z3801⟩⟩⟩,⟨⟨⟨Z189,Z4114,(R Z7225 u52 52),Z189⟩,⟨(R u71 Z1165 71),Z4863,(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨Z2042,(R Z5261 u86 86),Z2042,Z2042⟩,⟨Z2888,Z5690,Z2888,Z2888⟩⟩,⟨⟨Z386,Z4358,(R Z7625 u52 52),Z386⟩,⟨(R u62 (R u30 Z1510 30) 62),Z4966,(R u62 (R u30 Z1510 30) 62),(R u62 (R u30 Z1510 30) 62)⟩,⟨Z2233,Z5443,Z2233,Z2233⟩,⟨Z3372,Z5786,Z3372,Z3372⟩⟩,⟨⟨Z649,Z4571,Z649,Z649⟩,⟨Z1750,(R (R Z5066 u84 84) u86 86),Z1750,Z1750⟩,⟨(R (R Z2479 u44 44) u64 64),Z5523,(R (R Z2479 u44 44) u64 64),(R (R Z2479 u44 44) u64 64)⟩,⟨Z3651,Z6753,Z3651,Z3651⟩⟩,⟨⟨Z806,(R Z4770 u86 86),Z806,Z806⟩,⟨Z1902,(R Z5168 u84 84),Z1902,Z1902⟩,⟨(R Z2664 u123 123),Z5603,(R Z2664 u123 123),(R Z2664 u123 123)⟩,⟨Z3831,Z6929,Z3831,Z3831⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3895,(R (R Z7031 u44 44) u108 108),(R u65 Z21 65)⟩,⟨Z926,Z4808,Z926,Z926⟩,⟨Z1952,(R Z5213 u86 86),Z1952,Z1952⟩,⟨(R (R Z2740 u54 54) u61 61),Z5627,(R (R Z2740 u54 54) u61 61),(R (R Z2740 u54 54) u61 61)⟩⟩,⟨⟨Z288,(R Z4194 u86 86),Z7295,Z288⟩,⟨(R (R Z1229 u84 84) u86 86),Z4890,(R (R Z1229 u84 84) u86 86),(R (R Z1229 u84 84) u86 86)⟩,⟨Z2075,(R Z5283 u86 86),Z2075,Z2075⟩,⟨(R u57 Z2939 57),Z5720,(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨Z509,Z4424,(R (R Z7729 u44 44) u108 108),Z509⟩,⟨(R u127 Z1597 127),Z4989,(R u127 Z1597 127),(R u127 Z1597 127)⟩,⟨Z2336,Z5465,Z2336,Z2336⟩,⟨Z3434,Z5821,Z3434,Z3434⟩⟩,⟨⟨(R (R Z704 u74 74) u94 94),Z4662,(R (R Z704 u74 74) u94 94),(R (R Z704 u74 74) u94 94)⟩,⟨Z1779,(R Z5107 u84 84),Z1779,Z1779⟩,⟨(R u57 Z2525 57),Z5545,(R u57 Z2525 57),(R u57 Z2525 57)⟩,⟨Z3722,Z6813,Z3722,Z3722⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4006,(R Z7075 u74 74),(R u1 Z39 1)⟩,⟨Z1023,Z4827,Z1023,Z1023⟩,⟨Z1973,(R Z5230 u86 86),Z1973,Z1973⟩,⟨(R u126 Z2803 126),Z5647,(R u126 Z2803 126),(R u126 Z2803 126)⟩⟩,⟨⟨(R u71 Z327 71),(R Z4228 u86 86),Z7417,(R u71 Z327 71)⟩,⟨(R u92 Z1373 92),(R Z4916 u84 84),(R u92 Z1373 92),(R u92 Z1373 92)⟩,⟨(R u121 Z2115 121),(R Z5303 u86 86),(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨(R (R (R (R Z3092 u44 44) u52 52) u58 58) u64 64),Z5744,(R (R (R (R Z3092 u44 44) u52 52) u58 58) u64 64),(R (R (R (R Z3092 u44 44) u52 52) u58 58) u64 64)⟩⟩,⟨⟨Z547,Z4456,(R (R Z7814 u44 44) u108 108),Z547⟩,⟨(R u1 Z1675 1),Z5014,(R u1 Z1675 1),(R u1 Z1675 1)⟩,⟨(R u126 Z2394 126),Z5485,(R u126 Z2394 126),(R u126 Z2394 126)⟩,⟨Z3510,Z5855,Z3510,Z3510⟩⟩,⟨⟨(R u71 Z746 71),Z4716,(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1819,(R Z5124 u84 84),Z1819,Z1819⟩,⟨(R u82 Z2590 82),Z5568,(R u82 Z2590 82),(R u82 Z2590 82)⟩,⟨Z3764,Z6869,Z3764,Z3764⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z4072,(R (R (R Z7167 u44 44) u74 74) u108 108),(R u71 (R u65 Z125 65) 71)⟩,⟨(R u7 Z1132 7),Z4845,(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u71 Z2016 71),(R Z5248 u86 86),(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨Z2854,Z5667,Z2854,Z2854⟩⟩,⟨⟨(R u7 Z343 7),Z4326,(R (R (R Z7484 u44 44) u52 52) u108 108),(R u7 Z343 7)⟩,⟨(R u30 Z1455 30),(R Z4935 u86 86),(R u30 Z1455 30),(R u30 Z1455 30)⟩,⟨(R (R (R Z2185 u74 74) u108 108) u122 122),Z5428,(R (R (R Z2185 u74 74) u108 108) u122 122),(R (R (R Z2185 u74 74) u108 108) u122 122)⟩,⟨Z3321,Z5768,Z3321,Z3321⟩⟩,⟨⟨Z618,Z4518,(R (R (R Z7851 u44 44) u52 52) u108 108),Z618⟩,⟨Z1724,Z5049,Z1724,Z1724⟩,⟨(R u127 Z2437 127),Z5510,(R u127 Z2437 127),(R u127 Z2437 127)⟩,⟨Z3611,(R Z6733 u74 74),Z3611,Z3611⟩⟩,⟨⟨Z788,Z4749,Z788,Z788⟩,⟨(R Z1866 u108 108),(R Z5148 u84 84),(R Z1866 u108 108),(R Z1866 u108 108)⟩,⟨(R Z2637 u52 52),Z5590,(R Z2637 u52 52),(R Z2637 u52 52)⟩,⟨Z3808,Z6901,Z3808,Z3808⟩⟩⟩,⟨⟨⟨Z194,(R Z4138 u84 84),(R Z7246 u52 52),Z194⟩,⟨(R u71 Z1172 71),Z4869,(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨Z2048,(R Z5265 u86 86),Z2048,Z2048⟩,⟨(R (R (R Z2904 u52 52) u54 54) u64 64),Z5695,(R (R (R Z2904 u52 52) u54 54) u64 64),(R (R (R Z2904 u52 52) u54 54) u64 64)⟩⟩,⟨⟨(R u1 Z398 1),Z4380,(R Z7665 u52 52),(R u1 Z398 1)⟩,⟨(R u30 (R Z1521 u26 26) 30),Z4971,(R u30 (R Z1521 u26 26) 30),(R u30 (R Z1521 u26 26) 30)⟩,⟨(R (R Z2240 u108 108) u123 123),Z5447,(R (R Z2240 u108 108) u123 123),(R (R Z2240 u108 108) u123 123)⟩,⟨Z3378,Z5794,Z3378,Z3378⟩⟩,⟨⟨Z653,Z4594,Z653,Z653⟩,⟨Z1754,(R (R Z5070 u84 84) u86 86),Z1754,Z1754⟩,⟨Z2489,Z5527,Z2489,Z2489⟩,⟨Z3658,Z6761,Z3658,Z3658⟩⟩,⟨⟨Z810,(R Z4774 u86 86),Z810,Z810⟩,⟨Z1914,(R Z5175 u84 84),Z1914,Z1914⟩,⟨Z2695,Z5608,Z2695,Z2695⟩,⟨Z3837,Z6939,Z3837,Z3837⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3939,(R (R (R Z7049 u44 44) u74 74) u108 108),(R u65 Z26 65)⟩,⟨Z940,Z4813,Z940,Z940⟩,⟨Z1956,(R Z5217 u86 86),Z1956,Z1956⟩,⟨Z2748,Z5632,Z2748,Z2748⟩⟩,⟨⟨(R Z296 u86 86),(R Z4203 u86 86),Z7302,(R Z296 u86 86)⟩,⟨(R (R Z1234 u84 84) u86 86),Z4896,(R (R Z1234 u84 84) u86 86),(R (R Z1234 u84 84) u86 86)⟩,⟨Z2079,(R Z5288 u86 86),Z2079,Z2079⟩,⟨(R u57 Z2946 57),Z5725,(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨Z519,Z4428,(R (R Z7778 u44 44) u108 108),Z519⟩,⟨(R u30 Z1620 30),Z4996,(R u30 Z1620 30),(R u30 Z1620 30)⟩,⟨(R Z2345 u125 125),Z5469,(R Z2345 u125 125),(R Z2345 u125 125)⟩,⟨Z3446,Z5829,Z3446,Z3446⟩⟩,⟨⟨(R u7 Z714 7),Z4681,(R u7 Z714 7),(R u7 Z714 7)⟩,⟨Z1791,(R Z5111 u84 84),Z1791,Z1791⟩,⟨(R u121 Z2542 121),Z5549,(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3737,Z6834,Z3737,Z3737⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4018,(R (R (R Z7103 u44 44) u74 74) u108 108),(R u65 Z62 65)⟩,⟨Z1062,Z4831,Z1062,Z1062⟩,⟨(R u7 Z1984 7),(R Z5235 u86 86),(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R u126 Z2815 126),Z5654,(R u126 Z2815 126),(R u126 Z2815 126)⟩⟩,⟨⟨(R u71 Z331 71),(R Z4235 u86 86),Z7437,(R u71 Z331 71)⟩,⟨(R u92 (R u90 Z1423 90) 92),(R Z4923 u86 86),(R u92 (R u90 Z1423 90) 92),(R u92 (R u90 Z1423 90) 92)⟩,⟨(R u121 Z2123 121),(R Z5308 u86 86),(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R (R (R (R Z3118 u108 108) u122 122) u123 123) u128 128),Z5750,(R (R (R (R Z3118 u108 108) u122 122) u123 123) u128 128),(R (R (R (R Z3118 u108 108) u122 122) u123 123) u128 128)⟩⟩,⟨⟨(R Z568 u44 44),Z4470,(R (R Z7823 u44 44) u108 108),(R Z568 u44 44)⟩,⟨(R u65 Z1695 65),Z5026,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨Z2403,Z5492,Z2403,Z2403⟩,⟨Z3524,Z5864,Z3524,Z3524⟩⟩,⟨⟨Z758,Z4736,Z758,Z758⟩,⟨(R (R Z1839 u44 44) u52 52),(R Z5132 u84 84),(R (R Z1839 u44 44) u52 52),(R (R Z1839 u44 44) u52 52)⟩,⟨(R u82 Z2599 82),Z5573,(R u82 Z2599 82),(R u82 Z2599 82)⟩,⟨Z3780,(R Z6876 u52 52),Z3780,Z3780⟩⟩⟩,⟨⟨⟨Z161,Z4086,Z7195,Z161⟩,⟨(R u7 Z1141 7),Z4852,(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u71 Z2022 71),(R Z5252 u86 86),(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R u127 Z2860 127),Z5673,(R u127 Z2860 127),(R u127 Z2860 127)⟩⟩,⟨⟨(R u71 Z363 71),Z4342,(R Z7586 u52 52),(R u71 Z363 71)⟩,⟨Z1487,Z4955,Z1487,Z1487⟩,⟨Z2189,Z5433,Z2189,Z2189⟩,⟨Z3328,Z5774,Z3328,Z3328⟩⟩,⟨⟨Z629,Z4534,Z629,Z629⟩,⟨Z1732,(R (R Z5058 u84 84) u86 86),Z1732,Z1732⟩,⟨(R u127 Z2443 127),Z5514,(R u127 Z2443 127),(R u127 Z2443 127)⟩,⟨Z3619,(R Z6741 u74 74),Z3619,Z3619⟩⟩,⟨⟨Z797,(R Z4756 u84 84),Z797,Z797⟩,⟨(R Z1870 u108 108),(R Z5153 u84 84),(R Z1870 u108 108),(R Z1870 u108 108)⟩,⟨Z2645,Z5594,Z2645,Z2645⟩,⟨Z3823,(R (R Z6913 u44 44) u108 108),Z3823,Z3823⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),(R Z4150 u84 84),Z7267,(R u7 (R u1 Z207 1) 7)⟩,⟨Z1182,Z4874,Z1182,Z1182⟩,⟨Z2059,(R Z5270 u86 86),Z2059,Z2059⟩,⟨Z2910,Z5700,Z2910,Z2910⟩⟩,⟨⟨(R u65 Z431 65),Z4392,(R Z7680 u52 52),(R u65 Z431 65)⟩,⟨Z1564,Z4976,Z1564,Z1564⟩,⟨Z2313,Z5451,Z2313,Z2313⟩,⟨Z3386,Z5800,Z3386,Z3386⟩⟩,⟨⟨(R u30 Z658 30),Z4606,(R u30 Z658 30),(R u30 Z658 30)⟩,⟨Z1758,(R Z5092 u84 84),Z1758,Z1758⟩,⟨(R Z2504 u128 128),Z5532,(R Z2504 u128 128),(R Z2504 u128 128)⟩,⟨Z3672,(R (R Z6775 u44 44) u108 108),Z3672,Z3672⟩⟩,⟨⟨(R u82 (R u65 Z843 65) 82),(R Z4779 u86 86),(R u82 (R u65 Z843 65) 82),(R u82 (R u65 Z843 65) 82)⟩,⟨Z1922,(R Z5180 u84 84),Z1922,Z1922⟩,⟨Z2703,Z5612,Z2703,Z2703⟩,⟨Z3854,(R Z6969 u52 52),Z3854,Z3854⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3862,Z7009,(R u1 Z6 1)⟩,⟨(R u90 (R u82 Z899 82) 90),Z4800,(R u90 (R u82 Z899 82) 90),(R u90 (R u82 Z899 82) 90)⟩,⟨Z1931,(R Z5188 u84 84),Z1931,Z1931⟩,⟨(R Z2714 u84 84),Z5618,(R Z2714 u84 84),(R Z2714 u84 84)⟩⟩,⟨⟨Z247,(R Z4167 u84 84),Z7278,Z247⟩,⟨Z1197,Z4881,Z1197,Z1197⟩,⟨Z2068,(R Z5275 u86 86),Z2068,Z2068⟩,⟨Z2920,Z5711,Z2920,Z2920⟩⟩,⟨⟨(R Z461 u26 26),Z4403,(R Z7716 u52 52),(R Z461 u26 26)⟩,⟨(R u127 Z1583 127),Z4982,(R u127 Z1583 127),(R u127 Z1583 127)⟩,⟨(R Z2321 u61 61),Z5457,(R Z2321 u61 61),(R Z2321 u61 61)⟩,⟨Z3415,Z5807,Z3415,Z3415⟩⟩,⟨⟨Z682,Z4631,Z682,Z682⟩,⟨Z1763,(R Z5099 u84 84),Z1763,Z1763⟩,⟨(R u57 Z2512 57),Z5537,(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3710,(R (R Z6789 u44 44) u108 108),Z3710,Z3710⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z3982 u86 86),(R Z7060 u74 74),(R u65 Z31 65)⟩,⟨(R Z968 u84 84),Z4819,(R Z968 u84 84),(R Z968 u84 84)⟩,⟨Z1962,(R Z5223 u86 86),Z1962,Z1962⟩,⟨Z2764,Z5638,Z2764,Z2764⟩⟩,⟨⟨(R u71 Z319 71),(R Z4212 u86 86),Z7370,(R u71 Z319 71)⟩,⟨Z1358,(R Z4908 u84 84),Z1358,Z1358⟩,⟨(R u57 Z2086 57),(R Z5294 u86 86),(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u57 Z3020 57),Z5734,(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨Z538,Z4438,(R Z7801 u52 52),Z538⟩,⟨(R u92 Z1649 92),Z5004,(R u92 Z1649 92),(R u92 Z1649 92)⟩,⟨(R u126 Z2382 126),Z5475,(R u126 Z2382 126),(R u126 Z2382 126)⟩,⟨Z3472,Z5839,Z3472,Z3472⟩⟩,⟨⟨(R u7 Z723 7),Z4694,(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1808,(R Z5117 u84 84),Z1808,Z1808⟩,⟨(R u121 Z2551 121),Z5560,(R u121 Z2551 121),(R u121 Z2551 121)⟩,⟨Z3757,(R Z6854 u52 52),Z3757,Z3757⟩⟩⟩,⟨⟨⟨(R u82 (R u65 Z71 65) 82),Z4038,(R (R (R Z7141 u44 44) u74 74) u108 108),(R u82 (R u65 Z71 65) 82)⟩,⟨(R Z1073 u86 86),Z4838,(R Z1073 u86 86),(R Z1073 u86 86)⟩,⟨(R u7 Z1995 7),(R Z5240 u86 86),(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨Z2829,Z5659,Z2829,Z2829⟩⟩,⟨⟨(R u7 Z336 7),(R Z4242 u86 86),(R (R Z7457 u44 44) u108 108),(R u7 Z336 7)⟩,⟨(R u92 (R u90 Z1432 90) 92),(R Z4928 u86 86),(R u92 (R u90 Z1432 90) 92),(R u92 (R u90 Z1432 90) 92)⟩,⟨Z2136,Z5421,Z2136,Z2136⟩,⟨(R (R u127 (R (R Z3259 u123 123) u125 125) 127) u128 128),Z5758,(R (R u127 (R (R Z3259 u123 123) u125 125) 127) u128 128),(R (R u127 (R (R Z3259 u123 123) u125 125) 127) u128 128)⟩⟩,⟨⟨(R u92 Z578 92),Z4492,(R Z7835 u52 52),(R u92 Z578 92)⟩,⟨(R u65 Z1704 65),Z5036,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2428,Z5499,Z2428,Z2428⟩,⟨Z3574,Z6716,Z3574,Z3574⟩⟩,⟨⟨Z776,Z4741,Z776,Z776⟩,⟨Z1850,(R Z5140 u84 84),Z1850,Z1850⟩,⟨Z2625,Z5579,Z2625,Z2625⟩,⟨Z3787,(R Z6889 u74 74),Z3787,Z3787⟩⟩⟩,⟨⟨⟨Z180,Z4103,Z7221,Z180⟩,⟨(R u71 Z1158 71),Z4857,(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨Z2036,(R Z5258 u86 86),Z2036,Z2036⟩,⟨(R u127 Z2869 127),Z5685,(R u127 Z2869 127),(R u127 Z2869 127)⟩⟩,⟨⟨(R u71 Z368 71),Z4354,(R (R Z7619 u44 44) u108 108),(R u71 Z368 71)⟩,⟨(R (R Z1499 u89 89) u125 125),Z4962,(R (R Z1499 u89 89) u125 125),(R (R Z1499 u89 89) u125 125)⟩,⟨Z2226,Z5438,Z2226,Z2226⟩,⟨Z3352,Z5781,Z3352,Z3352⟩⟩,⟨⟨Z644,Z4546,Z644,Z644⟩,⟨Z1744,(R (R Z5063 u84 84) u86 86),Z1744,Z1744⟩,⟨Z2463,Z5519,Z2463,Z2463⟩,⟨Z3644,Z6749,Z3644,Z3644⟩⟩,⟨⟨Z803,(R Z4765 u84 84),Z803,Z803⟩,⟨Z1893,(R Z5162 u84 84),Z1893,Z1893⟩,⟨(R Z2660 u123 123),Z5600,(R Z2660 u123 123),(R Z2660 u123 123)⟩,⟨Z3828,Z6925,Z3828,Z3828⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3868,(R Z7020 u52 52),(R u1 Z18 1)⟩,⟨Z919,Z4804,Z919,Z919⟩,⟨(R (R Z1949 u46 46) u54 54),(R Z5210 u86 86),(R (R Z1949 u46 46) u54 54),(R (R Z1949 u46 46) u54 54)⟩,⟨(R Z2718 u84 84),Z5623,(R Z2718 u84 84),(R Z2718 u84 84)⟩⟩,⟨⟨Z270,(R Z4180 u84 84),(R (R (R Z7288 u44 44) u52 52) u108 108),Z270⟩,⟨Z1207,Z4886,Z1207,Z1207⟩,⟨Z2072,(R Z5280 u86 86),Z2072,Z2072⟩,⟨(R Z2928 u128 128),Z5715,(R Z2928 u128 128),(R Z2928 u128 128)⟩⟩,⟨⟨Z493,Z4421,(R Z7725 u52 52),Z493⟩,⟨(R u127 Z1592 127),Z4986,(R u127 Z1592 127),(R u127 Z1592 127)⟩,⟨Z2330,Z5461,Z2330,Z2330⟩,⟨Z3427,Z5812,Z3427,Z3427⟩⟩,⟨⟨(R (R Z701 u74 74) u94 94),Z4654,(R (R Z701 u74 74) u94 94),(R (R Z701 u74 74) u94 94)⟩,⟨Z1770,(R Z5104 u84 84),Z1770,Z1770⟩,⟨(R u57 Z2521 57),Z5542,(R u57 Z2521 57),(R u57 Z2521 57)⟩,⟨Z3716,Z6807,Z3716,Z3716⟩⟩⟩,⟨⟨⟨Z35,Z3996,(R Z7070 u74 74),Z35⟩,⟨(R (R (R Z994 u18 18) u28 28) u52 52),Z4823,(R (R (R Z994 u18 18) u28 28) u52 52),(R (R (R Z994 u18 18) u28 28) u52 52)⟩,⟨Z1969,(R Z5227 u86 86),Z1969,Z1969⟩,⟨(R Z2770 u125 125),Z5643,(R Z2770 u125 125),(R Z2770 u125 125)⟩⟩,⟨⟨(R u71 Z324 71),(R Z4222 u86 86),(R Z7390 u52 52),(R u71 Z324 71)⟩,⟨(R Z1365 u28 28),(R Z4913 u84 84),(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨(R u57 Z2095 57),(R Z5299 u86 86),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u57 Z3033 57),Z5740,(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨Z544,Z4450,(R Z7810 u52 52),Z544⟩,⟨(R u1 Z1666 1),Z5009,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R u126 Z2390 126),Z5479,(R u126 Z2390 126),(R u126 Z2390 126)⟩,⟨Z3505,Z5850,Z3505,Z3505⟩⟩,⟨⟨(R u71 Z740 71),Z4702,(R u71 Z740 71),(R u71 Z740 71)⟩,⟨Z1816,(R Z5121 u84 84),Z1816,Z1816⟩,⟨(R (R (R (R Z2582 u18 18) u52 52) u54 54) u58 58),Z5564,(R (R (R (R Z2582 u18 18) u52 52) u54 54) u58 58),(R (R (R (R Z2582 u18 18) u52 52) u54 54) u58 58)⟩,⟨Z3761,(R Z6861 u52 52),Z3761,Z3761⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4062,(R (R (R Z7154 u44 44) u74 74) u108 108),(R u7 (R u1 Z100 1) 7)⟩,⟨Z1079,Z4842,Z1079,Z1079⟩,⟨(R u71 Z2010 71),(R Z5244 u86 86),(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨(R Z2851 u63 63),Z5664,(R Z2851 u63 63),(R Z2851 u63 63)⟩⟩,⟨⟨(R u7 Z340 7),Z4316,(R (R Z7475 u44 44) u108 108),(R u7 Z340 7)⟩,⟨Z1447,(R Z4932 u86 86),Z1447,Z1447⟩,⟨(R (R (R Z2162 u44 44) u46 46) u58 58),Z5425,(R (R (R Z2162 u44 44) u46 46) u58 58),(R (R (R Z2162 u44 44) u46 46) u58 58)⟩,⟨Z3317,Z5763,Z3317,Z3317⟩⟩,⟨⟨Z599,Z4502,(R (R (R Z7844 u44 44) u52 52) u108 108),Z599⟩,⟨Z1717,Z5044,Z1717,Z1717⟩,⟨(R u127 Z2433 127),Z5504,(R u127 Z2433 127),(R u127 Z2433 127)⟩,⟨Z3596,Z6726,Z3596,Z3596⟩⟩,⟨⟨Z784,Z4745,Z784,Z784⟩,⟨Z1860,(R Z5144 u84 84),Z1860,Z1860⟩,⟨Z2633,Z5587,Z2633,Z2633⟩,⟨Z3803,(R Z6895 u74 74),Z3803,Z3803⟩⟩⟩,⟨⟨⟨(R Z190 u84 84),(R (R Z4122 u84 84) u86 86),(R (R Z7234 u44 44) u108 108),(R Z190 u84 84)⟩,⟨(R u71 Z1167 71),Z4864,(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨Z2043,(R Z5262 u86 86),Z2043,Z2043⟩,⟨(R (R (R Z2899 u52 52) u54 54) u64 64),Z5691,(R (R (R Z2899 u52 52) u54 54) u64 64),(R (R (R Z2899 u52 52) u54 54) u64 64)⟩⟩,⟨⟨Z387,Z4359,(R (R Z7627 u44 44) u108 108),Z387⟩,⟨(R u62 (R u30 Z1515 30) 62),Z4967,(R u62 (R u30 Z1515 30) 62),(R u62 (R u30 Z1515 30) 62)⟩,⟨(R (R Z2236 u108 108) u123 123),Z5444,(R (R Z2236 u108 108) u123 123),(R (R Z2236 u108 108) u123 123)⟩,⟨Z3373,Z5790,Z3373,Z3373⟩⟩,⟨⟨Z650,Z4574,Z650,Z650⟩,⟨Z1751,(R (R Z5067 u84 84) u86 86),Z1751,Z1751⟩,⟨(R (R (R Z2480 u44 44) u46 46) u64 64),Z5524,(R (R (R Z2480 u44 44) u46 46) u64 64),(R (R (R Z2480 u44 44) u46 46) u64 64)⟩,⟨Z3653,Z6757,Z3653,Z3653⟩⟩,⟨⟨Z807,(R Z4771 u86 86),Z807,Z807⟩,⟨Z1903,(R Z5169 u84 84),Z1903,Z1903⟩,⟨(R Z2665 u123 123),Z5604,(R Z2665 u123 123),(R Z2665 u123 123)⟩,⟨Z3832,Z6934,Z3832,Z3832⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3899,(R (R (R Z7032 u44 44) u52 52) u108 108),(R u65 Z22 65)⟩,⟨Z928,Z4809,Z928,Z928⟩,⟨Z1953,(R Z5214 u86 86),Z1953,Z1953⟩,⟨(R (R Z2741 u54 54) u61 61),Z5628,(R (R Z2741 u54 54) u61 61),(R (R Z2741 u54 54) u61 61)⟩⟩,⟨⟨Z291,(R Z4196 u86 86),Z7298,Z291⟩,⟨(R (R Z1230 u84 84) u86 86),Z4891,(R (R Z1230 u84 84) u86 86),(R (R Z1230 u84 84) u86 86)⟩,⟨Z2076,(R Z5285 u86 86),Z2076,Z2076⟩,⟨(R u57 Z2940 57),Z5721,(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨Z512,Z4425,Z7769,Z512⟩,⟨(R u127 Z1598 127),Z4991,(R u127 Z1598 127),(R u127 Z1598 127)⟩,⟨Z2339,Z5466,Z2339,Z2339⟩,⟨Z3439,Z5823,Z3439,Z3439⟩⟩,⟨⟨(R u7 Z707 7),Z4666,(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1782,(R Z5108 u84 84),Z1782,Z1782⟩,⟨(R u121 Z2535 121),Z5546,(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3724,(R (R Z6814 u44 44) u108 108),Z3724,Z3724⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4010,(R Z7077 u74 74),(R u1 Z40 1)⟩,⟨Z1032,Z4828,Z1032,Z1032⟩,⟨Z1975,(R Z5231 u86 86),Z1975,Z1975⟩,⟨(R u126 Z2806 126),Z5648,(R u126 Z2806 126),(R u126 Z2806 126)⟩⟩,⟨⟨(R u71 Z328 71),(R Z4230 u86 86),(R (R Z7419 u44 44) u108 108),(R u71 Z328 71)⟩,⟨(R u92 Z1375 92),(R Z4918 u84 84),(R u92 Z1375 92),(R u92 Z1375 92)⟩,⟨(R u121 Z2117 121),(R Z5304 u86 86),(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64),Z5745,(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64),(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64)⟩⟩,⟨⟨Z548,Z4458,(R Z7815 u52 52),Z548⟩,⟨(R u65 Z1689 65),Z5016,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2396,Z5488,Z2396,Z2396⟩,⟨Z3512,Z5857,Z3512,Z3512⟩⟩,⟨⟨(R u71 Z748 71),Z4722,(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1822,(R Z5125 u84 84),Z1822,Z1822⟩,⟨(R u82 Z2593 82),Z5569,(R u82 Z2593 82),(R u82 Z2593 82)⟩,⟨Z3775,(R (R Z6870 u44 44) u108 108),Z3775,Z3775⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z4074,(R (R (R (R Z7168 u44 44) u52 52) u74 74) u108 108),(R u71 (R u65 Z126 65) 71)⟩,⟨(R u7 Z1135 7),Z4846,(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u71 Z2018 71),(R Z5249 u86 86),(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨Z2855,Z5668,Z2855,Z2855⟩⟩,⟨⟨(R u7 Z344 7),Z4330,(R (R Z7485 u44 44) u108 108),(R u7 Z344 7)⟩,⟨Z1461,Z4952,Z1461,Z1461⟩,⟨(R (R (R Z2186 u74 74) u108 108) u122 122),Z5429,(R (R (R Z2186 u74 74) u108 108) u122 122),(R (R (R Z2186 u74 74) u108 108) u122 122)⟩,⟨Z3323,Z5769,Z3323,Z3323⟩⟩,⟨⟨Z620,Z4526,Z620,Z620⟩,⟨Z1726,Z5051,Z1726,Z1726⟩,⟨(R u127 Z2439 127),Z5511,(R u127 Z2439 127),(R u127 Z2439 127)⟩,⟨Z3613,(R Z6735 u74 74),Z3613,Z3613⟩⟩,⟨⟨Z791,(R (R Z4751 u84 84) u86 86),Z791,Z791⟩,⟨Z1867,(R Z5149 u84 84),Z1867,Z1867⟩,⟨Z2640,Z5591,Z2640,Z2640⟩,⟨Z3809,Z6909,Z3809,Z3809⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R Z4139 u84 84),(R (R Z7261 u44 44) u108 108),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u71 Z1174 71),Z4870,(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨Z2050,(R Z5266 u86 86),Z2050,Z2050⟩,⟨Z2905,Z5696,Z2905,Z2905⟩⟩,⟨⟨(R u1 Z402 1),Z4382,(R (R Z7669 u44 44) u108 108),(R u1 Z402 1)⟩,⟨Z1553,Z4973,Z1553,Z1553⟩,⟨(R Z2241 u123 123),Z5448,(R Z2241 u123 123),(R Z2241 u123 123)⟩,⟨Z3382,Z5796,Z3382,Z3382⟩⟩,⟨⟨Z654,Z4598,Z654,Z654⟩,⟨Z1755,(R (R Z5071 u84 84) u86 86),Z1755,Z1755⟩,⟨Z2495,Z5528,Z2495,Z2495⟩,⟨Z3663,(R Z6762 u52 52),Z3663,Z3663⟩⟩,⟨⟨Z811,(R Z4776 u86 86),Z811,Z811⟩,⟨Z1919,(R Z5176 u84 84),Z1919,Z1919⟩,⟨Z2697,Z5609,Z2697,Z2697⟩,⟨Z3839,Z6941,Z3839,Z3839⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3955,(R (R Z7051 u52 52) u74 74),(R u65 Z27 65)⟩,⟨Z943,Z4814,Z943,Z943⟩,⟨Z1957,(R Z5218 u86 86),Z1957,Z1957⟩,⟨Z2749,Z5633,Z2749,Z2749⟩⟩,⟨⟨(R Z297 u86 86),(R Z4204 u86 86),(R (R Z7303 u44 44) u108 108),(R Z297 u86 86)⟩,⟨(R u57 Z1248 57),Z4899,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2080,(R Z5289 u86 86),Z2080,Z2080⟩,⟨(R u57 Z2947 57),Z5726,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨Z523,Z4429,(R Z7780 u52 52),Z523⟩,⟨(R (R Z1631 u28 28) u64 64),Z4997,(R (R Z1631 u28 28) u64 64),(R (R Z1631 u28 28) u64 64)⟩,⟨(R Z2346 u125 125),Z5470,(R Z2346 u125 125),(R Z2346 u125 125)⟩,⟨Z3447,Z5830,Z3447,Z3447⟩⟩,⟨⟨(R u7 Z716 7),Z4682,(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1794,(R Z5112 u84 84),Z1794,Z1794⟩,⟨(R u121 Z2544 121),Z5553,(R u121 Z2544 121),(R u121 Z2544 121)⟩,⟨Z3738,(R (R Z6835 u44 44) u108 108),Z3738,Z3738⟩⟩⟩,⟨⟨⟨(R u82 (R u65 Z64 65) 82),Z4022,(R (R Z7105 u52 52) u74 74),(R u82 (R u65 Z64 65) 82)⟩,⟨Z1064,Z4832,Z1064,Z1064⟩,⟨(R u7 Z1987 7),(R Z5236 u86 86),(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R Z2821 u86 86),Z5655,(R Z2821 u86 86),(R Z2821 u86 86)⟩⟩,⟨⟨(R u71 Z332 71),(R Z4237 u86 86),Z7438,(R u71 Z332 71)⟩,⟨(R u92 (R u90 Z1424 90) 92),(R Z4924 u86 86),(R u92 (R u90 Z1424 90) 92),(R u92 (R u90 Z1424 90) 92)⟩,⟨(R u121 Z2125 121),(R Z5310 u86 86),(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u126 Z3207 126),Z5754,(R u126 Z3207 126),(R u126 Z3207 126)⟩⟩,⟨⟨(R (R Z569 u28 28) u44 44),Z4478,(R Z7825 u52 52),(R (R Z569 u28 28) u44 44)⟩,⟨(R u65 Z1698 65),Z5027,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2405,Z5494,Z2405,Z2405⟩,⟨Z3525,Z5866,Z3525,Z3525⟩⟩,⟨⟨Z765,Z4737,Z765,Z765⟩,⟨(R (R Z1843 u44 44) u52 52),(R Z5135 u84 84),(R (R Z1843 u44 44) u52 52),(R (R Z1843 u44 44) u52 52)⟩,⟨(R u82 Z2602 82),Z5574,(R u82 Z2602 82),(R u82 Z2602 82)⟩,⟨Z3782,(R (R Z6878 u44 44) u108 108),Z3782,Z3782⟩⟩⟩,⟨⟨⟨Z162,Z4090,(R (R Z7198 u44 44) u108 108),Z162⟩,⟨(R u7 Z1143 7),Z4853,(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R u71 Z2023 71),(R Z5253 u86 86),(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R u127 Z2862 127),Z5674,(R u127 Z2862 127),(R u127 Z2862 127)⟩⟩,⟨⟨(R u71 Z364 71),Z4346,Z7587,(R u71 Z364 71)⟩,⟨(R (R (R Z1495 u89 89) u94 94) u125 125),Z4956,(R (R (R Z1495 u89 89) u94 94) u125 125),(R (R (R Z1495 u89 89) u94 94) u125 125)⟩,⟨Z2207,Z5434,Z2207,Z2207⟩,⟨Z3335,Z5776,Z3335,Z3335⟩⟩,⟨⟨Z631,Z4535,Z631,Z631⟩,⟨Z1735,(R (R Z5059 u84 84) u86 86),Z1735,Z1735⟩,⟨(R u127 Z2444 127),Z5515,(R u127 Z2444 127),(R u127 Z2444 127)⟩,⟨Z3620,(R (R (R Z6744 u44 44) u74 74) u108 108),Z3620,Z3620⟩⟩,⟨⟨Z798,(R Z4757 u84 84),Z798,Z798⟩,⟨Z1871,(R Z5154 u84 84),Z1871,Z1871⟩,⟨Z2646,Z5595,Z2646,Z2646⟩,⟨Z3824,Z6919,Z3824,Z3824⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),(R Z4154 u84 84),(R (R Z7268 u44 44) u108 108),(R u71 (R u65 Z221 65) 71)⟩,⟨Z1189,Z4876,Z1189,Z1189⟩,⟨Z2061,(R Z5271 u86 86),Z2061,Z2061⟩,⟨Z2911,Z5703,Z2911,Z2911⟩⟩,⟨⟨(R (R Z436 u74 74) u89 89),Z4394,(R (R (R Z7683 u44 44) u52 52) u108 108),(R (R Z436 u74 74) u89 89)⟩,⟨(R Z1578 u63 63),Z4977,(R Z1578 u63 63),(R Z1578 u63 63)⟩,⟨(R (R Z2316 u46 46) u61 61),Z5452,(R (R Z2316 u46 46) u61 61),(R (R Z2316 u46 46) u61 61)⟩,⟨Z3388,Z5802,Z3388,Z3388⟩⟩,⟨⟨Z663,Z4610,Z663,Z663⟩,⟨Z1759,(R Z5093 u84 84),Z1759,Z1759⟩,⟨(R (R Z2505 u108 108) u128 128),Z5533,(R (R Z2505 u108 108) u128 128),(R (R Z2505 u108 108) u128 128)⟩,⟨Z3675,Z6781,Z3675,Z3675⟩⟩,⟨⟨(R u82 (R u65 Z847 65) 82),(R Z4780 u86 86),(R u82 (R u65 Z847 65) 82),(R u82 (R u65 Z847 65) 82)⟩,⟨Z1923,(R Z5181 u84 84),Z1923,Z1923⟩,⟨Z2704,Z5613,Z2704,Z2704⟩,⟨Z3858,Z6976,Z3858,Z3858⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3863,(R (R Z7012 u44 44) u108 108),(R u1 Z7 1)⟩,⟨(R u90 (R u82 Z910 82) 90),Z4801,(R u90 (R u82 Z910 82) 90),(R u90 (R u82 Z910 82) 90)⟩,⟨Z1937,(R Z5190 u84 84),Z1937,Z1937⟩,⟨(R Z2715 u84 84),Z5619,(R Z2715 u84 84),(R Z2715 u84 84)⟩⟩,⟨⟨Z267,(R Z4170 u84 84),(R (R Z7279 u44 44) u108 108),Z267⟩,⟨Z1198,Z4883,Z1198,Z1198⟩,⟨Z2069,(R Z5277 u86 86),Z2069,Z2069⟩,⟨Z2923,Z5712,Z2923,Z2923⟩⟩,⟨⟨Z462,Z4408,Z7718,Z462⟩,⟨(R u127 Z1586 127),Z4983,(R u127 Z1586 127),(R u127 Z1586 127)⟩,⟨Z2322,Z5458,Z2322,Z2322⟩,⟨Z3422,Z5808,Z3422,Z3422⟩⟩,⟨⟨Z687,Z4638,Z687,Z687⟩,⟨Z1764,(R Z5100 u84 84),Z1764,Z1764⟩,⟨(R u57 Z2515 57),Z5538,(R u57 Z2515 57),(R u57 Z2515 57)⟩,⟨Z3712,(R Z6791 u52 52),Z3712,Z3712⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3990,(R Z7061 u74 74),(R u65 Z32 65)⟩,⟨Z969,Z4820,Z969,Z969⟩,⟨Z1963,(R Z5224 u86 86),Z1963,Z1963⟩,⟨(R Z2766 u125 125),Z5639,(R Z2766 u125 125),(R Z2766 u125 125)⟩⟩,⟨⟨(R u71 Z320 71),(R Z4214 u86 86),(R (R Z7373 u44 44) u108 108),(R u71 Z320 71)⟩,⟨(R Z1362 u28 28),(R Z4909 u84 84),(R Z1362 u28 28),(R Z1362 u28 28)⟩,⟨(R u57 Z2089 57),(R Z5295 u86 86),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u57 Z3021 57),Z5736,(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨Z540,Z4440,Z7803,Z540⟩,⟨(R (R Z1656 u94 94) u128 128),Z5006,(R (R Z1656 u94 94) u128 128),(R (R Z1656 u94 94) u128 128)⟩,⟨(R u126 Z2384 126),Z5476,(R u126 Z2384 126),(R u126 Z2384 126)⟩,⟨Z3498,Z5840,Z3498,Z3498⟩⟩,⟨⟨(R u71 Z733 71),Z4695,(R u71 Z733 71),(R u71 Z733 71)⟩,⟨Z1813,(R Z5118 u84 84),Z1813,Z1813⟩,⟨Z2556,Z5561,Z2556,Z2556⟩,⟨Z3758,Z6857,Z3758,Z3758⟩⟩⟩,⟨⟨⟨Z88,Z4042,(R Z7146 u74 74),Z88⟩,⟨(R Z1074 u86 86),Z4839,(R Z1074 u86 86),(R Z1074 u86 86)⟩,⟨(R u7 Z1996 7),(R Z5241 u86 86),(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨Z2832,Z5660,Z2832,Z2832⟩⟩,⟨⟨(R u7 Z337 7),(R Z4246 u86 86),(R Z7459 u52 52),(R u7 Z337 7)⟩,⟨(R u92 (R u90 Z1433 90) 92),(R Z4929 u86 86),(R u92 (R u90 Z1433 90) 92),(R u92 (R u90 Z1433 90) 92)⟩,⟨(R (R (R Z2157 u44 44) u46 46) u58 58),Z5422,(R (R (R Z2157 u44 44) u46 46) u58 58),(R (R (R Z2157 u44 44) u46 46) u58 58)⟩,⟨(R (R u127 (R (R Z3260 u123 123) u125 125) 127) u128 128),Z5759,(R (R u127 (R (R Z3260 u123 123) u125 125) 127) u128 128),(R (R u127 (R (R Z3260 u123 123) u125 125) 127) u128 128)⟩⟩,⟨⟨(R u92 Z580 92),Z4494,(R (R (R Z7838 u44 44) u52 52) u108 108),(R u92 Z580 92)⟩,⟨Z1706,Z5038,Z1706,Z1706⟩,⟨(R u127 Z2430 127),Z5500,(R u127 Z2430 127),(R u127 Z2430 127)⟩,⟨Z3575,Z6718,Z3575,Z3575⟩⟩,⟨⟨Z777,Z4742,Z777,Z777⟩,⟨Z1854,(R Z5141 u84 84),Z1854,Z1854⟩,⟨Z2629,Z5581,Z2629,Z2629⟩,⟨Z3789,(R Z6892 u74 74),Z3789,Z3789⟩⟩⟩,⟨⟨⟨Z185,Z4110,Z7222,Z185⟩,⟨(R u71 Z1161 71),Z4861,(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨Z2038,(R Z5259 u86 86),Z2038,Z2038⟩,⟨Z2874,Z5687,Z2874,Z2874⟩⟩,⟨⟨(R u71 Z369 71),Z4355,(R Z7621 u52 52),(R u71 Z369 71)⟩,⟨(R u62 (R u30 Z1504 30) 62),Z4963,(R u62 (R u30 Z1504 30) 62),(R u62 (R u30 Z1504 30) 62)⟩,⟨Z2228,Z5439,Z2228,Z2228⟩,⟨Z3353,Z5783,Z3353,Z3353⟩⟩,⟨⟨Z646,Z4554,Z646,Z646⟩,⟨Z1746,(R (R Z5064 u84 84) u86 86),Z1746,Z1746⟩,⟨(R (R (R Z2475 u44 44) u46 46) u64 64),Z5521,(R (R (R Z2475 u44 44) u46 46) u64 64),(R (R (R Z2475 u44 44) u46 46) u64 64)⟩,⟨Z3645,Z6751,Z3645,Z3645⟩⟩,⟨⟨Z804,(R Z4766 u84 84),Z804,Z804⟩,⟨Z1894,(R Z5163 u84 84),Z1894,Z1894⟩,⟨(R Z2661 u123 123),Z5601,(R Z2661 u123 123),(R Z2661 u123 123)⟩,⟨Z3829,Z6927,Z3829,Z3829⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3875,(R (R Z7027 u44 44) u108 108),(R u65 Z19 65)⟩,⟨Z921,Z4806,Z921,Z921⟩,⟨(R (R Z1950 u46 46) u54 54),(R Z5211 u86 86),(R (R Z1950 u46 46) u54 54),(R (R Z1950 u46 46) u54 54)⟩,⟨Z2719,Z5625,Z2719,Z2719⟩⟩,⟨⟨Z271,(R Z4182 u84 84),(R (R Z7289 u44 44) u108 108),Z271⟩,⟨Z1217,Z4887,Z1217,Z1217⟩,⟨Z2073,(R Z5281 u86 86),Z2073,Z2073⟩,⟨(R Z2929 u128 128),Z5717,(R Z2929 u128 128),(R Z2929 u128 128)⟩⟩,⟨⟨Z500,Z4422,(R (R Z7727 u44 44) u108 108),Z500⟩,⟨(R u127 Z1594 127),Z4987,(R u127 Z1594 127),(R u127 Z1594 127)⟩,⟨Z2332,Z5462,Z2332,Z2332⟩,⟨Z3428,Z5814,Z3428,Z3428⟩⟩,⟨⟨(R Z702 u94 94),Z4655,(R Z702 u94 94),(R Z702 u94 94)⟩,⟨Z1771,(R Z5105 u84 84),Z1771,Z1771⟩,⟨(R u57 Z2522 57),Z5543,(R u57 Z2522 57),(R u57 Z2522 57)⟩,⟨Z3719,Z6810,Z3719,Z3719⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3998,(R Z7073 u74 74),(R u1 Z36 1)⟩,⟨(R (R Z995 u28 28) u52 52),Z4824,(R (R Z995 u28 28) u52 52),(R (R Z995 u28 28) u52 52)⟩,⟨Z1971,(R Z5228 u86 86),Z1971,Z1971⟩,⟨(R Z2771 u125 125),Z5644,(R Z2771 u125 125),(R Z2771 u125 125)⟩⟩,⟨⟨(R u71 Z325 71),(R Z4224 u86 86),(R (R (R Z7393 u44 44) u52 52) u108 108),(R u71 Z325 71)⟩,⟨(R Z1366 u28 28),(R Z4914 u84 84),(R Z1366 u28 28),(R Z1366 u28 28)⟩,⟨(R u57 Z2099 57),(R Z5300 u86 86),(R u57 Z2099 57),(R u57 Z2099 57)⟩,⟨(R u57 Z3034 57),Z5741,(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨Z545,Z4451,(R (R Z7812 u44 44) u108 108),Z545⟩,⟨(R u1 Z1669 1),Z5010,(R u1 Z1669 1),(R u1 Z1669 1)⟩,⟨(R u126 Z2391 126),Z5482,(R u126 Z2391 126),(R u126 Z2391 126)⟩,⟨Z3506,Z5853,Z3506,Z3506⟩⟩,⟨⟨(R u71 Z742 71),Z4710,(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1817,(R Z5122 u84 84),Z1817,Z1817⟩,⟨(R (R (R Z2585 u18 18) u54 54) u58 58),Z5566,(R (R (R Z2585 u18 18) u54 54) u58 58),(R (R (R Z2585 u18 18) u54 54) u58 58)⟩,⟨Z3762,(R (R Z6865 u44 44) u108 108),Z3762,Z3762⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4066,(R Z7158 u74 74),(R u7 (R u1 Z101 1) 7)⟩,⟨(R u30 Z1084 30),Z4843,(R u30 Z1084 30),(R u30 Z1084 30)⟩,⟨(R u71 Z2012 71),(R Z5245 u86 86),(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨Z2852,Z5665,Z2852,Z2852⟩⟩,⟨⟨(R u7 Z341 7),Z4318,(R (R Z7479 u44 44) u108 108),(R u7 Z341 7)⟩,⟨(R u30 Z1450 30),(R Z4933 u86 86),(R u30 Z1450 30),(R u30 Z1450 30)⟩,⟨Z2167,Z5426,Z2167,Z2167⟩,⟨Z3318,Z5765,Z3318,Z3318⟩⟩,⟨⟨Z609,Z4504,(R Z7848 u52 52),Z609⟩,⟨Z1720,Z5045,Z1720,Z1720⟩,⟨Z2434,Z5506,Z2434,Z2434⟩,⟨Z3599,(R (R Z6727 u44 44) u108 108),Z3599,Z3599⟩⟩,⟨⟨Z785,Z4747,Z785,Z785⟩,⟨Z1863,(R Z5145 u84 84),Z1863,Z1863⟩,⟨(R Z2634 u52 52),Z5588,(R Z2634 u52 52),(R Z2634 u52 52)⟩,⟨Z3805,(R Z6896 u74 74),Z3805,Z3805⟩⟩⟩,⟨⟨⟨(R Z191 u84 84),(R Z4130 u84 84),Z7241,(R Z191 u84 84)⟩,⟨(R u71 Z1169 71),Z4865,(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨Z2044,(R Z5263 u86 86),Z2044,Z2044⟩,⟨(R (R (R Z2900 u52 52) u54 54) u64 64),Z5693,(R (R (R Z2900 u52 52) u54 54) u64 64),(R (R (R Z2900 u52 52) u54 54) u64 64)⟩⟩,⟨⟨(R u1 Z389 1),Z4362,(R (R (R Z7628 u44 44) u52 52) u108 108),(R u1 Z389 1)⟩,⟨(R u62 (R u30 Z1516 30) 62),Z4968,(R u62 (R u30 Z1516 30) 62),(R u62 (R u30 Z1516 30) 62)⟩,⟨(R (R Z2238 u108 108) u123 123),Z5445,(R (R Z2238 u108 108) u123 123),(R (R Z2238 u108 108) u123 123)⟩,⟨Z3375,Z5791,Z3375,Z3375⟩⟩,⟨⟨Z651,Z4578,Z651,Z651⟩,⟨Z1752,(R (R Z5068 u84 84) u86 86),Z1752,Z1752⟩,⟨Z2482,Z5525,Z2482,Z2482⟩,⟨Z3654,Z6758,Z3654,Z3654⟩⟩,⟨⟨Z808,(R Z4772 u86 86),Z808,Z808⟩,⟨Z1905,(R Z5170 u84 84),Z1905,Z1905⟩,⟨Z2693,Z5605,Z2693,Z2693⟩,⟨Z3833,Z6937,Z3833,Z3833⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z3903 u84 84),(R Z7037 u74 74),(R u65 Z23 65)⟩,⟨Z932,Z4810,Z932,Z932⟩,⟨Z1954,(R Z5215 u86 86),Z1954,Z1954⟩,⟨(R (R Z2743 u54 54) u61 61),Z5629,(R (R Z2743 u54 54) u61 61),(R (R Z2743 u54 54) u61 61)⟩⟩,⟨⟨(R Z294 u86 86),(R Z4200 u86 86),Z7299,(R Z294 u86 86)⟩,⟨(R (R Z1231 u84 84) u86 86),Z4892,(R (R Z1231 u84 84) u86 86),(R (R Z1231 u84 84) u86 86)⟩,⟨Z2077,(R Z5286 u86 86),Z2077,Z2077⟩,⟨(R u57 Z2941 57),Z5722,(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨Z514,Z4426,(R (R Z7772 u44 44) u108 108),Z514⟩,⟨Z1600,Z4992,Z1600,Z1600⟩,⟨(R Z2342 u125 125),Z5467,(R Z2342 u125 125),(R Z2342 u125 125)⟩,⟨Z3441,Z5825,Z3441,Z3441⟩⟩,⟨⟨(R u7 Z710 7),Z4674,(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1787,(R Z5109 u84 84),Z1787,Z1787⟩,⟨(R u121 Z2538 121),Z5547,(R u121 Z2538 121),(R u121 Z2538 121)⟩,⟨Z3733,Z6817,Z3733,Z3733⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4011,(R (R (R Z7078 u44 44) u74 74) u108 108),(R u1 Z42 1)⟩,⟨Z1044,Z4829,Z1044,Z1044⟩,⟨Z1976,(R Z5232 u86 86),Z1976,Z1976⟩,⟨(R u126 Z2809 126),Z5650,(R u126 Z2809 126),(R u126 Z2809 126)⟩⟩,⟨⟨(R u71 Z329 71),(R Z4231 u86 86),(R Z7421 u52 52),(R u71 Z329 71)⟩,⟨(R (R Z1393 u89 89) u123 123),(R Z4919 u84 84),(R (R Z1393 u89 89) u123 123),(R (R Z1393 u89 89) u123 123)⟩,⟨(R u121 Z2119 121),(R Z5305 u86 86),(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R (R (R (R Z3094 u28 28) u44 44) u58 58) u64 64),Z5747,(R (R (R (R Z3094 u28 28) u44 44) u58 58) u64 64),(R (R (R (R Z3094 u28 28) u44 44) u58 58) u64 64)⟩⟩,⟨⟨Z551,Z4460,(R Z7817 u52 52),Z551⟩,⟨(R u65 Z1692 65),Z5018,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2401,Z5489,Z2401,Z2401⟩,⟨Z3515,Z5858,Z3515,Z3515⟩⟩,⟨⟨(R u71 Z749 71),(R Z4733 u84 84),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1825,(R Z5127 u84 84),Z1825,Z1825⟩,⟨(R u82 Z2596 82),Z5570,(R u82 Z2596 82),(R u82 Z2596 82)⟩,⟨Z3776,(R (R Z6874 u44 44) u108 108),Z3776,Z3776⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z4078,Z7173,(R u71 (R u65 Z127 65) 71)⟩,⟨(R u7 Z1137 7),Z4847,(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u71 Z2019 71),(R Z5250 u86 86),(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u127 Z2856 127),Z5669,(R u127 Z2856 127),(R u127 Z2856 127)⟩⟩,⟨⟨(R u71 Z361 71),Z4334,Z7583,(R u71 Z361 71)⟩,⟨Z1464,Z4953,Z1464,Z1464⟩,⟨(R (R Z2187 u74 74) u122 122),Z5431,(R (R Z2187 u74 74) u122 122),(R (R Z2187 u74 74) u122 122)⟩,⟨Z3326,Z5770,Z3326,Z3326⟩⟩,⟨⟨Z626,Z4529,Z626,Z626⟩,⟨Z1729,Z5052,Z1729,Z1729⟩,⟨Z2440,Z5512,Z2440,Z2440⟩,⟨Z3615,(R Z6737 u74 74),Z3615,Z3615⟩⟩,⟨⟨Z794,(R Z4754 u84 84),Z794,Z794⟩,⟨(R Z1868 u108 108),(R Z5150 u84 84),(R Z1868 u108 108),(R Z1868 u108 108)⟩,⟨Z2642,Z5592,Z2642,Z2642⟩,⟨Z3818,Z6911,Z3818,Z3818⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R Z4142 u84 84),Z7265,(R u7 (R u1 Z205 1) 7)⟩,⟨(R u71 Z1175 71),Z4871,(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨Z2057,(R Z5268 u86 86),Z2057,Z2057⟩,⟨Z2907,Z5698,Z2907,Z2907⟩⟩,⟨⟨(R u65 Z424 65),Z4384,(R (R Z7674 u44 44) u108 108),(R u65 Z424 65)⟩,⟨Z1554,Z4974,Z1554,Z1554⟩,⟨Z2295,Z5449,Z2295,Z2295⟩,⟨Z3384,Z5798,Z3384,Z3384⟩⟩,⟨⟨(R u30 Z655 30),Z4602,(R u30 Z655 30),(R u30 Z655 30)⟩,⟨Z1756,(R Z5088 u84 84),Z1756,Z1756⟩,⟨(R (R Z2501 u108 108) u128 128),Z5529,(R (R Z2501 u108 108) u128 128),(R (R Z2501 u108 108) u128 128)⟩,⟨Z3665,Z6763,Z3665,Z3665⟩⟩,⟨⟨(R u1 Z823 1),(R Z4777 u86 86),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1920,(R Z5178 u84 84),Z1920,Z1920⟩,⟨Z2698,Z5610,Z2698,Z2698⟩,⟨Z3840,(R (R Z6942 u44 44) u108 108),Z3840,Z3840⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3974,(R Z7055 u74 74),(R u65 Z28 65)⟩,⟨(R Z964 u84 84),Z4815,(R Z964 u84 84),(R Z964 u84 84)⟩,⟨Z1959,(R Z5219 u86 86),Z1959,Z1959⟩,⟨Z2757,Z5634,Z2757,Z2757⟩⟩,⟨⟨(R Z298 u86 86),(R Z4206 u86 86),Z7304,(R Z298 u86 86)⟩,⟨(R Z1256 u26 26),Z4901,(R Z1256 u26 26),(R Z1256 u26 26)⟩,⟨Z2081,(R Z5290 u86 86),Z2081,Z2081⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),Z5727,(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩⟩,⟨⟨Z531,Z4430,(R Z7789 u52 52),Z531⟩,⟨(R u92 Z1637 92),Z4998,(R u92 Z1637 92),(R u92 Z1637 92)⟩,⟨(R Z2347 u125 125),Z5471,(R Z2347 u125 125),(R Z2347 u125 125)⟩,⟨Z3469,Z5833,Z3469,Z3469⟩⟩,⟨⟨(R u7 Z719 7),Z4683,(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1796,(R Z5113 u84 84),Z1796,Z1796⟩,⟨(R u121 Z2547 121),Z5556,(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3739,Z6836,Z3739,Z3739⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4024,(R (R (R Z7114 u44 44) u74 74) u108 108),(R u65 Z65 65)⟩,⟨Z1067,Z4833,Z1067,Z1067⟩,⟨(R u7 Z1990 7),(R Z5237 u86 86),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨Z2825,Z5656,Z2825,Z2825⟩⟩,⟨⟨(R u71 Z333 71),(R Z4238 u86 86),(R (R Z7440 u44 44) u108 108),(R u71 Z333 71)⟩,⟨(R u92 Z1426 92),(R Z4925 u86 86),(R u92 Z1426 92),(R u92 Z1426 92)⟩,⟨(R u121 Z2126 121),Z5418,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R (R u126 (R (R (R Z3210 u94 94) u122 122) u125 125) 126) u128 128),Z5755,(R (R u126 (R (R (R Z3210 u94 94) u122 122) u125 125) 126) u128 128),(R (R u126 (R (R (R Z3210 u94 94) u122 122) u125 125) 126) u128 128)⟩⟩,⟨⟨(R (R Z570 u28 28) u44 44),Z4482,(R (R Z7827 u44 44) u108 108),(R (R Z570 u28 28) u44 44)⟩,⟨(R u65 Z1700 65),Z5030,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2406,Z5495,Z2406,Z2406⟩,⟨Z3547,Z5869,Z3547,Z3547⟩⟩,⟨⟨Z770,Z4738,Z770,Z770⟩,⟨(R (R Z1844 u44 44) u52 52),(R Z5136 u84 84),(R (R Z1844 u44 44) u52 52),(R (R Z1844 u44 44) u52 52)⟩,⟨(R u82 Z2605 82),Z5575,(R u82 Z2605 82),(R u82 Z2605 82)⟩,⟨Z3783,(R (R (R Z6879 u44 44) u52 52) u108 108),Z3783,Z3783⟩⟩⟩,⟨⟨⟨Z163,Z4094,Z7199,Z163⟩,⟨(R u7 Z1145 7),Z4854,(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨Z2024,(R Z5254 u86 86),Z2024,Z2024⟩,⟨(R u127 Z2865 127),Z5678,(R u127 Z2865 127),(R u127 Z2865 127)⟩⟩,⟨⟨(R u71 Z365 71),Z4350,(R (R Z7608 u44 44) u108 108),(R u71 Z365 71)⟩,⟨(R (R (R Z1496 u89 89) u94 94) u125 125),Z4957,(R (R (R Z1496 u89 89) u94 94) u125 125),(R (R (R Z1496 u89 89) u94 94) u125 125)⟩,⟨(R Z2210 u44 44),Z5435,(R Z2210 u44 44),(R Z2210 u44 44)⟩,⟨Z3337,Z5777,Z3337,Z3337⟩⟩,⟨⟨Z632,Z4539,Z632,Z632⟩,⟨Z1739,(R (R Z5060 u84 84) u86 86),Z1739,Z1739⟩,⟨(R u127 Z2446 127),Z5516,(R u127 Z2446 127),(R u127 Z2446 127)⟩,⟨Z3632,(R (R Z6746 u52 52) u74 74),Z3632,Z3632⟩⟩,⟨⟨Z799,(R Z4758 u84 84),Z799,Z799⟩,⟨Z1873,(R Z5155 u84 84),Z1873,Z1873⟩,⟨Z2649,Z5596,Z2649,Z2649⟩,⟨Z3825,Z6920,Z3825,Z3825⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),(R Z4158 u84 84),(R (R Z7274 u44 44) u108 108),(R u71 (R u65 Z231 65) 71)⟩,⟨Z1193,Z4877,Z1193,Z1193⟩,⟨Z2062,(R Z5272 u86 86),Z2062,Z2062⟩,⟨Z2914,Z5705,Z2914,Z2914⟩⟩,⟨⟨Z444,Z4396,(R (R Z7701 u44 44) u108 108),Z444⟩,⟨(R Z1579 u63 63),Z4979,(R Z1579 u63 63),(R Z1579 u63 63)⟩,⟨(R (R Z2318 u46 46) u61 61),Z5454,(R (R Z2318 u46 46) u61 61),(R (R Z2318 u46 46) u61 61)⟩,⟨Z3390,Z5803,Z3390,Z3390⟩⟩,⟨⟨(R u30 Z664 30),Z4612,(R u30 Z664 30),(R u30 Z664 30)⟩,⟨Z1760,(R Z5096 u84 84),Z1760,Z1760⟩,⟨(R (R Z2506 u108 108) u128 128),Z5534,(R (R Z2506 u108 108) u128 128),(R (R Z2506 u108 108) u128 128)⟩,⟨Z3677,Z6782,Z3677,Z3677⟩⟩,⟨⟨(R u65 Z849 65),(R Z4781 u86 86),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1924,(R Z5184 u84 84),Z1924,Z1924⟩,⟨Z2706,Z5614,Z2706,Z2706⟩,⟨Z3859,Z6985,Z3859,Z3859⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p36023 ok36023)
