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
private def s26933 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 131950455947318) (lf 13154844740) (lf 90117)) (node (lf 26940786647049) (lf 9150666010240467468316) (lf 26940786647049) (lf 26940786647049)) (node (lf 62128917192777) (lf 1053952271081603130) (lf 62128917192777) (lf 62128917192777)) (node (lf 1949886) (lf 111059801817096) (lf 1949886) (lf 1949886))) (node (node (lf 81000834017446539126980612) (lf 1080981567373705302) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 1396180759362191382) (lf 1008922871206674472) (lf 1396180759362191382) (lf 1396180759362191382)) (node (lf 120960977551514) (lf 8043744292016778559552) (lf 120960977551514) (lf 120960977551514)) (node (lf 3195197) (lf 15570403340) (lf 3195197) (lf 3195197))) (node (node (lf 84023517438318590189256710) (lf 1053925882802389016) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 117111747322053) (lf 1026930672914726956) (lf 117111747322053) (lf 117111747322053)) (node (lf 128108474179749) (lf 8634085144969901506636) (lf 128108474179749) (lf 128108474179749)) (node (lf 3375473) (lf 12349259798) (lf 3375473) (lf 3375473))) (node (node (lf 12819095703) (lf 1080949679992406044) (lf 12819095703) (lf 12819095703)) (node (lf 113813212455107) (lf 963880277192015926) (lf 113813212455107) (lf 113813212455107)) (node (lf 62129856929871) (lf 8855473108646722584676) (lf 62129856929871) (lf 62129856929871)) (node (lf 1035913685262712860) (lf 1044926384021225508) (lf 1035913685262712860) (lf 1035913685262712860)))) (node (node (node (lf 1409359877) (lf 128652189450298) (lf 1044942878440718398) (lf 1409359877)) (node (lf 3020251149) (lf 109955995058216) (lf 3020251149) (lf 3020251149)) (node (lf 132506252353681) (lf 1053958868151468090) (lf 132506252353681) (lf 132506252353681)) (node (lf 3293449) (lf 9395404812) (lf 3293449) (lf 3293449))) (node (node (lf 1695883) (lf 1080992562489983082) (lf 1695883) (lf 1695883)) (node (lf 1564735) (lf 1053967664244621352) (lf 1564735) (lf 1564735)) (node (lf 53332690034719) (lf 8412634141893413404744) (lf 53332690034719) (lf 53332690034719)) (node (lf 3391821) (lf 101165807435796) (lf 3391821) (lf 3391821))) (node (node (lf 88520954929289) (lf 8855301930079440338968) (lf 88520954929289) (lf 88520954929289)) (node (lf 1630279) (lf 1053958868151468076) (lf 1630279) (lf 1630279)) (node (lf 128108608413863) (lf 8412697198885266473044) (lf 128108608413863) (lf 128108608413863)) (node (lf 3424633) (lf 6051252716781923729434) (lf 3424633) (lf 3424633))) (node (node (lf 123705863954589) (lf 85765799723036) (lf 123705863954589) (lf 123705863954589)) (node (lf 44535388872717) (lf 963886874261880886) (lf 44535388872717) (lf 44535388872717)) (node (lf 131407411994799) (lf 7674476113383164837896) (lf 131407411994799) (lf 131407411994799)) (node (lf 125353386082344) (lf 828755801064947750) (lf 125353386082344) (lf 125353386082344)))) (node (node (node (lf 73735) (lf 981890281211904064) (lf 114362497499206) (lf 73735)) (node (lf 12819243183) (lf 126450682773544) (lf 12819243183) (lf 12819243183)) (node (lf 186922681647172) (lf 1080987063388209210) (lf 186922681647172) (lf 186922681647172)) (node (lf 3162391) (lf 84671790792716) (lf 3162391) (lf 3162391))) (node (node (lf 3288604689) (lf 9150287705672744402968) (lf 3288604689) (lf 3288604689)) (node (lf 106115624206496) (lf 126450682740780) (lf 106115624206496) (lf 106115624206496)) (node (lf 14967038111) (lf 8634058121173113978952) (lf 14967038111) (lf 14967038111)) (node (lf 3391835) (lf 1507348) (lf 3391835) (lf 3391835))) (node (node (lf 119857237680266) (lf 9150539907251877609496) (lf 119857237680266) (lf 119857237680266)) (node (lf 127008023109831) (lf 1035951066443415596) (lf 127008023109831) (lf 127008023109831)) (node (lf 136905372803273) (lf 9150666041026793046100) (lf 136905372803273) (lf 136905372803273)) (node (lf 126452897726475) (lf 108861986488346) (lf 126452897726475) (lf 126452897726475))) (node (node (lf 8265006124671624773784) (lf 1026906483658801180) (lf 8265006124671624773784) (lf 8265006124671624773784)) (node (lf 130306155323533) (lf 1080983764853276726) (lf 130306155323533) (lf 130306155323533)) (node (lf 132507191877809) (lf 6493974564656153624584) (lf 132507191877809) (lf 132507191877809)) (node (lf 116557292929068) (lf 1044946175365038118) (lf 116557292929068) (lf 116557292929068)))) (node (node (node (lf 900799099506311300) (lf 1053952273028038728) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 62126769446929) (lf 963880277192015912) (lf 62126769446929) (lf 62126769446929)) (node (lf 14899929238) (lf 8412616123096857378880) (lf 14899929238) (lf 14899929238)) (node (lf 3309861) (lf 1044928581433901068) (lf 3309861) (lf 3309861))) (node (node (lf 5570224147) (lf 83566507950104) (lf 5570224147) (lf 5570224147)) (node (lf 55531042021443) (lf 900825483422728236) (lf 55531042021443) (lf 55531042021443)) (node (lf 6913040483) (lf 8412670172889455689804) (lf 6913040483) (lf 6913040483)) (node (lf 3506533) (lf 1044923084546768918) (lf 3506533) (lf 3506533))) (node (node (lf 120957017759884) (lf 8855473066865280729112) (lf 120957017759884) (lf 120957017759884)) (node (lf 128107132035271) (lf 112155286782006) (lf 128107132035271) (lf 128107132035271)) (node (lf 130307900137643) (lf 8412724223781565628506) (lf 130307900137643) (lf 130307900137643)) (node (lf 1026904286984699928) (lf 855785095008075808) (lf 1026904286984699928) (lf 1026904286984699928))) (node (node (lf 15302172804) (lf 9150503880653881835548) (lf 15302172804) (lf 15302172804)) (node (lf 14027448519) (lf 918839882200645690) (lf 14027448519) (lf 14027448519)) (node (lf 8121147447) (lf 96766150443016) (lf 8121147447) (lf 8121147447)) (node (lf 136348770959404) (lf 936849889374634032) (lf 136348770959404) (lf 136348770959404))))) (node (node (node (node (lf 155659) (lf 112159514787898) (lf 127556637884486) (lf 155659)) (node (lf 1333091880732491784) (lf 109955994976296) (lf 1333091880732491784) (lf 1333091880732491784)) (node (lf 123709085573325) (lf 981896874993221690) (lf 123709085573325) (lf 123709085573325)) (node (lf 3187075) (lf 122054918258696) (lf 3187075) (lf 3187075))) (node (node (lf 7526974222789667537028) (lf 1117012563415990362) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 136352328261784) (lf 1117009263874179112) (lf 136352328261784) (lf 136352328261784)) (node (lf 14832853197) (lf 8412697187890150195264) (lf 14832853197) (lf 14832853197)) (node (lf 3547567) (lf 127553415331860) (lf 3547567) (lf 3547567))) (node (node (lf 117657945956486) (lf 900803493190123544) (lf 117657945956486) (lf 117657945956486)) (node (lf 117111478853765) (lf 954875276826345516) (lf 117111478853765) (lf 117111478853765)) (node (lf 127558718357668) (lf 9150611993433217990732) (lf 127558718357668) (lf 127558718357668)) (node (lf 3482023) (lf 7453367393773962166294) (lf 3482023) (lf 3482023))) (node (node (lf 35736342749209) (lf 864776894657429532) (lf 35736342749209) (lf 35736342749209)) (node (lf 129207314784459) (lf 1053952271081603126) (lf 129207314784459) (lf 129207314784459)) (node (lf 61030076833839) (lf 9150666049822886068324) (lf 61030076833839) (lf 61030076833839)) (node (lf 9060057128) (lf 828759099465662500) (lf 9060057128) (lf 9060057128)))) (node (node (node (lf 2483134469) (lf 900825483422728199) (lf 15570812990) (lf 2483134469)) (node (lf 1433647) (lf 125351036895272) (lf 1433647) (lf 1433647)) (node (lf 8855446076609906966672) (lf 1026938369496236090) (lf 8855446076609906966672) (lf 8855446076609906966672)) (node (lf 3260685) (lf 6493929530858903093260) (lf 3260685) (lf 3260685))) (node (node (lf 1433759) (lf 702645107706527768) (lf 1433759) (lf 1433759)) (node (lf 12953575583) (lf 1080992560946429992) (lf 12953575583) (lf 12953575583)) (node (lf 123710025195735) (lf 7896161336625625464904) (lf 123710025195735) (lf 123710025195735)) (node (lf 3375445) (lf 936836688792256532) (lf 3375445) (lf 3375445))) (node (node (lf 87971199107208) (lf 8265042148516679974936) (lf 87971199107208) (lf 87971199107208)) (node (lf 56630687883331) (lf 1008923970718318636) (lf 56630687883331) (lf 56630687883331)) (node (lf 127558852591782) (lf 8412724220483030745172) (lf 127558852591782) (lf 127558852591782)) (node (lf 3539321) (lf 7231844337501482516506) (lf 3539321) (lf 3539321))) (node (node (lf 88521223381137) (lf 963856087936057372) (lf 88521223381137) (lf 88521223381137)) (node (lf 114912724082885) (lf 1035944469373550646) (lf 114912724082885) (lf 114912724082885)) (node (lf 16040911023) (lf 101164196724744) (lf 16040911023) (lf 16040911023)) (node (lf 131950455947304) (lf 7305703377987562766374) (lf 131950455947304) (lf 131950455947304)))) (node (node (node (lf 1122439) (lf 1053947874981527616) (lf 130855172161606) (lf 1122439)) (node (lf 16040452267) (lf 900825483422728232) (lf 16040452267) (lf 16040452267)) (node (lf 14765695172) (lf 1080989262411497530) (lf 14765695172) (lf 14765695172)) (node (lf 3293463) (lf 7010483400919983849484) (lf 3293463) (lf 3293463))) (node (node (lf 10805715085) (lf 864774695634141208) (lf 10805715085) (lf 10805715085)) (node (lf 5033730115) (lf 105557411708972) (lf 5033730115) (lf 5033730115)) (node (lf 193520556818512) (lf 9150593976835685220424) (lf 193520556818512) (lf 193520556818512)) (node (lf 3318163) (lf 13288128532) (lf 3318163) (lf 3318163))) (node (node (lf 18143888236557) (lf 8412697165899917639704) (lf 18143888236557) (lf 18143888236557)) (node (lf 8486466157489772093574) (lf 1035953265466703916) (lf 8486466157489772093574) (lf 8486466157489772093574)) (node (lf 1117020816129425608) (lf 9150566962934502342742) (lf 1117020816129425608) (lf 1117020816129425608)) (node (lf 83571943768088) (lf 6125057710773940551712) (lf 83571943768088) (lf 83571943768088))) (node (node (lf 2617548835) (lf 1116978477548388380) (lf 2617548835) (lf 2617548835)) (node (lf 8117504253868195217548) (lf 1117015860944044086) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 132506789224625) (lf 6272631650169745866760) (lf 132506789224625) (lf 132506789224625)) (node (lf 123154362794028) (lf 15570616358) (lf 123154362794028) (lf 123154362794028)))) (node (node (node (lf 106507) (lf 1008918475777507404) (lf 106507) (lf 106507)) (node (lf 132504104607889) (lf 1053952271081603112) (lf 132504104607889) (lf 132504104607889)) (node (lf 1794139) (lf 9150485886046581620800) (lf 1794139) (lf 1794139)) (node (lf 3408169) (lf 1044931879968833548) (lf 3408169) (lf 3408169))) (node (node (lf 10182728842672787832836) (lf 918817891967926296) (lf 10182728842672787832836) (lf 10182728842672787832836)) (node (lf 55531042086981) (lf 981890277923356716) (lf 55531042086981) (lf 55531042086981)) (node (lf 7181492323) (lf 9150539935839179931724) (lf 7181492323) (lf 7181492323)) (node (lf 3424615) (lf 7305649325995941199894) (lf 3424615) (lf 3424615))) (node (node (lf 6375612447) (lf 9150666008041444212760) (lf 6375612447) (lf 6375612447)) (node (lf 128107132035209) (lf 123151745237046) (lf 128107132035209) (lf 128107132035209)) (node (lf 1071986469458493610) (lf 9150612001129799385178) (lf 1071986469458493610) (lf 1071986469458493610)) (node (lf 1116976279800709144) (lf 7305766425083811184672) (lf 1116976279800709144) (lf 1116976279800709144))) (node (node (lf 30239724199971) (lf 9150539909450900865052) (lf 30239724199971) (lf 30239724199971)) (node (lf 14966972619) (lf 1008911876090232890) (lf 14966972619) (lf 14966972619)) (node (lf 2039929) (lf 891813890416492552) (lf 2039929) (lf 2039929)) (node (lf 109960223064118) (lf 107763951239216) (lf 109960223064118) (lf 109960223064118))))) (node (node (node (node (lf 1106053) (lf 119856096297018) (lf 13960151120) (lf 1106053)) (node (lf 128654538793098) (lf 119852807585832) (lf 128654538793098) (lf 128654538793098)) (node (lf 132505178579145) (lf 1053954470104891450) (lf 132505178579145) (lf 132505178579145)) (node (lf 3326211) (lf 738667307118788620) (lf 3326211) (lf 3326211))) (node (node (lf 81605370723245044590002182) (lf 1080987064931844192) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 34638576050203) (lf 1117010363385823272) (lf 34638576050203) (lf 34638576050203)) (node (lf 15101304989) (lf 8855464081656258527296) (lf 15101304989) (lf 15101304989)) (node (lf 3227975) (lf 855768595756695572) (lf 3227975) (lf 3227975))) (node (node (lf 13745439023113) (lf 1008889885857628184) (lf 13745439023113) (lf 13745439023113)) (node (lf 125907840311429) (lf 1035940071326973996) (lf 125907840311429) (lf 125907840311429)) (node (lf 61029808365639) (lf 9150639015030982262860) (lf 61029808365639) (lf 61029808365639)) (node (lf 3391859) (lf 8191246163922941165590) (lf 3391859) (lf 3391859))) (node (node (lf 53330676293661) (lf 963856087935975452) (lf 53330676293661) (lf 53330676293661)) (node (lf 8634004080183119200394) (lf 963882476215304246) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 16175194347) (lf 630578715964833800) (lf 16175194347) (lf 16175194347)) (node (lf 105562176487464) (lf 12349374500) (lf 105562176487464) (lf 105562176487464)))) (node (node (node (lf 9463472261) (lf 918839886160166976) (lf 1044946177378304068) (lf 9463472261)) (node (lf 7449485359) (lf 105557411708968) (lf 7449485359) (lf 7449485359)) (node (lf 6107603027) (lf 1026940568519524410) (lf 6107603027) (lf 6107603027)) (node (lf 3244303) (lf 82472767504396) (lf 3244303) (lf 3244303))) (node (node (lf 1187857) (lf 7379400274593406222360) (lf 1187857) (lf 1187857)) (node (lf 1441187619047604256) (lf 105557411676204) (lf 1441187619047604256) (lf 1441187619047604256)) (node (lf 123710025162911) (lf 8486457146985404858440) (lf 123710025162911) (lf 123710025162911)) (node (lf 3490133) (lf 792723697592205332) (lf 3490133) (lf 3490133))) (node (node (lf 1269787) (lf 8265060162915189489688) (lf 1269787) (lf 1269787)) (node (lf 98531217821735768159698950) (lf 1080981565829988396) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 136904835916005) (lf 8486529211176512684116) (lf 136904835916005) (lf 136904835916005)) (node (lf 3383707) (lf 8191075029336124031002) (lf 3383707) (lf 3383707))) (node (node (lf 123705863938193) (lf 1053928081825644572) (lf 123705863938193) (lf 123705863938193)) (node (lf 121509793849541) (lf 1008923970718318646) (lf 121509793849541) (lf 121509793849541)) (node (lf 202317723713616) (lf 828744803935240200) (lf 202317723713616) (lf 202317723713616)) (node (lf 3892674567) (lf 909828290939273254) (lf 3892674567) (lf 3892674567)))) (node (node (node (lf 1122313) (lf 1116998269764829248) (lf 15570960464) (lf 1122313)) (node (lf 8781505959783715651750) (lf 981890277923356712) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 14765695172) (lf 1117019159478976570) (lf 14765695172) (lf 14765695172)) (node (lf 3244315) (lf 87970325725196) (lf 3244315) (lf 3244315))) (node (node (lf 11879456905) (lf 963853888912687128) (lf 11879456905) (lf 11879456905)) (node (lf 6644359235) (lf 117653516009516) (lf 6644359235) (lf 6644359235)) (node (lf 123710025212065) (lf 9150611991234194735176) (lf 123710025212065) (lf 123710025212065)) (node (lf 3440993) (lf 1900564) (lf 3440993) (lf 3440993))) (node (node (lf 18143888187405) (lf 8412724187497681911832) (lf 18143888187405) (lf 18143888187405)) (node (lf 40136939708425) (lf 1053968763756265516) (lf 40136939708425) (lf 40136939708425)) (node (lf 61030076604459) (lf 8634103164865969160278) (lf 61030076604459) (lf 61030076604459)) (node (lf 83572212318232) (lf 7305658338692754096160) (lf 83572212318232) (lf 83572212318232))) (node (node (lf 55528088969251) (lf 9150449837458353291292) (lf 55528088969251) (lf 55528088969251)) (node (lf 6376005711) (lf 1117018059967332406) (lf 6376005711) (lf 6376005711)) (node (lf 1085498367650955440) (lf 1044925282630533128) (lf 1085498367650955440) (lf 1085498367650955440)) (node (lf 126450682658823) (lf 12349423658) (lf 126450682658823) (lf 126450682658823)))) (node (node (node (lf 1155211) (lf 963886877550231636) (lf 1155211) (lf 1155211)) (node (lf 1080969475564880016) (lf 981896874993221672) (lf 1080969475564880016) (lf 1080969475564880016)) (node (lf 1558297154224275530) (lf 8412634137495366893632) (lf 1558297154224275530) (lf 1558297154224275530)) (node (lf 3244331) (lf 12349177868) (lf 3244331) (lf 3244331))) (node (node (lf 30238247673875) (lf 1035911484024389656) (lf 30238247673875) (lf 30238247673875)) (node (lf 97926090784102505085681668) (lf 1053947873035026476) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 7181459491) (lf 8486466156383682871372) (lf 7181459491) (lf 7181459491)) (node (lf 3391851) (lf 6494019608349008805910) (lf 3391851) (lf 3391851))) (node (node (lf 6375596055) (lf 864776894657396764) (lf 6375596055) (lf 6375596055)) (node (lf 1044945627757707400) (lf 131948912001078) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 15906726117) (lf 8486529217773582450784) (lf 15906726117) (lf 15906726117)) (node (lf 85771235573788) (lf 114359947362336) (lf 85771235573788) (lf 85771235573788))) (node (node (lf 88859811084653856798556166) (lf 8855419025868775440412) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 16040845519) (lf 1080969471201902650) (lf 16040845519) (lf 16040845519)) (node (lf 3080313) (lf 104462731952136) (lf 3080313) (lf 3080313)) (node (lf 119855827861558) (lf 111062486171696) (lf 119855827861558) (lf 119855827861558))))) (node (node (node (node (lf 1597579) (lf 125351036928011) (lf 15973417070) (lf 1597579)) (node (lf 3288703019) (lf 128649974349864) (lf 3288703019) (lf 3288703019)) (node (lf 132505178579089) (lf 981901273039798330) (lf 132505178579089) (lf 132505178579089)) (node (lf 3178761) (lf 882782497342128140) (lf 3178761) (lf 3178761))) (node (node (lf 1433745) (lf 1080989263955099748) (lf 1433745) (lf 1433745)) (node (lf 532525) (lf 1026943867054456872) (lf 532525) (lf 532525)) (node (lf 8265136760400524181660) (lf 9150620994035402981440) (lf 8265136760400524181660) (lf 8265136760400524181660)) (node (lf 3457353) (lf 10334978068) (lf 3457353) (lf 3457353))) (node (node (lf 1261025489527685140) (lf 1080947480969297944) (lf 1261025489527685140) (lf 1261025489527685140)) (node (lf 8412634141899923931268) (lf 981901273039798316) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 13208400242012121219110) (lf 8486466160781729382484) (lf 13208400242012121219110) (lf 13208400242012121219110)) (node (lf 3539315) (lf 114359276273686) (lf 3539315) (lf 3539315))) (node (node (lf 87046200935750735069642768) (lf 1035913683047645212) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (node (lf 1679437) (lf 1035940071326974006) (lf 1679437) (lf 1679437)) (node (lf 16175194319) (lf 6272523563778688778248) (lf 16175194319) (lf 16175194319)) (node (lf 116557292929064) (lf 1044942876695887908) (lf 116557292929064) (lf 116557292929064)))) (node (node (node (lf 13221601413) (lf 954868683179196480) (lf 15570862148) (lf 13221601413)) (node (lf 4228243495) (lf 117653516009512) (lf 4228243495) (lf 4228243495)) (node (lf 5839151123) (lf 1117012562409111610) (lf 5839151123) (lf 5839151123)) (node (lf 3178773) (lf 7010456379322219577356) (lf 3178773) (lf 3178773))) (node (node (lf 5435957261) (lf 8043483061248158040088) (lf 5435957261) (lf 5435957261)) (node (lf 106115288670369) (lf 117653515976748) (lf 106115288670369) (lf 106115288670369)) (node (lf 122610245099679) (lf 8043744296414825070664) (lf 122610245099679) (lf 122610245099679)) (node (lf 3473751) (lf 792726996127137812) (lf 3473751) (lf 3473751))) (node (node (lf 85231410240267290920763402) (lf 9150503878454858579992) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 127007486189767) (lf 1035947767908483116) (lf 127007486189767) (lf 127007486189767)) (node (lf 136904835915977) (lf 8855473099850629562452) (lf 136904835915977) (lf 136904835915977)) (node (lf 9060139019) (lf 12349292570) (lf 9060139019) (lf 9060139019))) (node (node (lf 123708011454617) (lf 900805692213379100) (lf 123708011454617) (lf 123708011454617)) (node (lf 121510062301381) (lf 1080981565829988406) (lf 121510062301381) (lf 121510062301381)) (node (lf 132507192107217) (lf 5903651732698609958920) (lf 132507192107217) (lf 132507192107217)) (node (lf 105557411594251) (lf 7453367402570055188518) (lf 105557411594251) (lf 105557411594251)))) (node (node (node (lf 110511187370117) (lf 981894679258415176) (lf 15973810286) (lf 110511187370117)) (node (lf 62125695672361) (lf 1053947873035026472) (lf 62125695672361) (lf 62125695672361)) (node (lf 12618104422856248672326) (lf 7527172407557188288576) (lf 12618104422856248672326) (lf 12618104422856248672326)) (node (lf 3277089) (lf 828753600296828940) (lf 3277089) (lf 3277089))) (node (node (lf 14027202705) (lf 1035911484024356888) (lf 14027202705) (lf 14027202705)) (node (lf 111063963566275) (lf 126450682773548) (lf 111063963566275) (lf 111063963566275)) (node (lf 123709958095008) (lf 9150639012831959007304) (lf 123709958095008) (lf 123709958095008)) (node (lf 3375461) (lf 828750302432985110) (lf 3375461) (lf 3375461))) (node (node (lf 87971467575436) (lf 8634103130781108699160) (lf 87971467575436) (lf 87971467575436)) (node (lf 1477224663142154248) (lf 1117021358502264876) (lf 1477224663142154248) (lf 1477224663142154248)) (node (lf 1630363545428901930) (lf 8855473100950141190230) (lf 1630363545428901930) (lf 1630363545428901930)) (node (lf 954846689523597323) (lf 828759099197227040) (lf 954846689523597323) (lf 954846689523597323))) (node (node (lf 88255274378863047984037892) (lf 9150485866255372320796) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 6375989319) (lf 1080992560946430006) (lf 6375989319) (lf 6375989319)) (node (lf 811091) (lf 1044926382142177288) (lf 811091) (lf 811091)) (node (lf 128652189450284) (lf 111062083518506) (lf 128652189450284) (lf 128652189450284)))) (node (node (node (lf 1155085) (lf 981902375571374166) (lf 1155085) (lf 1155085)) (node (lf 34638307581975) (lf 1080976068271767592) (lf 34638307581975) (lf 34638307581975)) (node (lf 122610245001371) (lf 8043735284817523802176) (lf 122610245001371) (lf 122610245001371)) (node (lf 3359031) (lf 107761535320076) (lf 3359031) (lf 3359031))) (node (node (lf 47832447000599) (lf 83566776467480) (lf 47832447000599) (lf 47832447000599)) (node (lf 125907571876035) (lf 954873077803057196) (lf 125907571876035) (lf 125907571876035)) (node (lf 1603336999258325028) (lf 8412697194487219961932) (lf 1603336999258325028) (lf 1603336999258325028)) (node (lf 3244399) (lf 96767089967126) (lf 3244399) (lf 3244399))) (node (node (lf 14966595743) (lf 981870486713860124) (lf 14966595743) (lf 14966595743)) (node (lf 50033081294923) (lf 1053947873035026486) (lf 50033081294923) (lf 50033081294923)) (node (lf 15906676941) (lf 8855473106447699329120) (lf 15906676941) (lf 15906676941)) (node (lf 963856091224653852) (lf 828753601907441700) (lf 963856091224653852) (lf 963856091224653852))) (node (node (lf 126455515504774) (lf 8855473069064303984668) (lf 126455515504774) (lf 126455515504774)) (node (lf 53331750395977) (lf 981894675969933370) (lf 53331750395977) (lf 53331750395977)) (node (lf 1941725) (lf 1044942874816839688) (lf 1941725) (lf 1941725)) (node (lf 128649974431751) (lf 12752191550) (lf 128649974431751) (lf 128649974431751)))))) (node (node (node (node (node (lf 155653) (lf 136348502523958) (lf 127556503666756) (lf 155653)) (node (lf 1333091880732508196) (lf 3624239144) (lf 1333091880732508196) (lf 1333091880732508196)) (node (lf 53331750363153) (lf 1117002666804314170) (lf 53331750363153) (lf 53331750363153)) (node (lf 1818814) (lf 114358336749576) (lf 1818814) (lf 1818814))) (node (node (lf 112710479126669) (lf 1117010364392734806) (lf 112710479126669) (lf 112710479126669)) (node (lf 12953526425) (lf 1026937269984591912) (lf 12953526425) (lf 12953526425)) (node (lf 122060489179290) (lf 8412679173491640680512) (lf 122060489179290) (lf 122060489179290)) (node (lf 3326269) (lf 693636807732150292) (lf 3326269) (lf 3326269))) (node (node (lf 84023517546408279848181766) (lf 1080947480969265176) (lf 84023517546408279848181766) (lf 84023517546408279848181766)) (node (lf 125907840344261) (lf 1053952271081603116) (lf 125907840344261) (lf 125907840344261)) (node (lf 130307497435301) (lf 9150593979034708475980) (lf 130307497435301) (lf 130307497435301)) (node (lf 3408241) (lf 127555698081814) (lf 3408241) (lf 3408241))) (node (node (lf 14966579351) (lf 1116978477548240924) (lf 14966579351) (lf 14966579351)) (node (lf 120410416455883) (lf 981894675969933366) (lf 120410416455883) (lf 120410416455883)) (node (lf 62129856929839) (lf 9150621013826612281444) (lf 62129856929839) (lf 62129856929839)) (node (lf 1080949681536499740) (lf 7305676355290286866468) (lf 1080949681536499740) (lf 1080949681536499740)))) (node (node (node (lf 2483101701) (lf 131950724382778) (lf 108864402407486) (lf 2483101701)) (node (lf 3288703013) (lf 112155286749224) (lf 3288703013) (lf 3288703013)) (node (lf 8855446076609906966728) (lf 1080980466318344250) (lf 8855446076609906966728) (lf 8855446076609906966728)) (node (lf 3178765) (lf 5682272791614206427148) (lf 3178765) (lf 3178765))) (node (node (lf 1302663) (lf 1117024658043895920) (lf 1302663) (lf 1302663)) (node (lf 35738356244535) (lf 1080989262411497512) (lf 35738356244535) (lf 35738356244535)) (node (lf 53332690001999) (lf 8486421118188385828936) (lf 53332690001999) (lf 53332690001999)) (node (lf 3457357) (lf 855771894291628052) (lf 3457357) (lf 3457357))) (node (node (lf 101715631349911) (lf 7527172385566955733016) (lf 101715631349911) (lf 101715631349911)) (node (lf 47833655337027) (lf 1080980466318344236) (lf 47833655337027) (lf 47833655337027)) (node (lf 131407143297191) (lf 8486484175180238897236) (lf 131407143297191) (lf 131407143297191)) (node (lf 3449251) (lf 6125039693076896153626) (lf 3449251) (lf 3449251))) (node (node (lf 106113677910169) (lf 900805692213346332) (lf 106113677910169) (lf 106113677910169)) (node (lf 1495239061920104516) (lf 981901273039798326) (lf 1495239061920104516) (lf 1495239061920104516)) (node (lf 16040943823) (lf 76974940848136) (lf 16040943823) (lf 16040943823)) (node (lf 125351036780555) (lf 7231889380094826070054) (lf 125351036780555) (lf 125351036780555)))) (node (node (node (lf 188423) (lf 1008911878707740736) (lf 1044949476047454278) (lf 188423)) (node (lf 16040468655) (lf 128649974464552) (lf 16040468655) (lf 16040468655)) (node (lf 186922681647124) (lf 1117015860944044090) (lf 186922681647124) (lf 186922681647124)) (node (lf 3211543) (lf 6051252709085342334988) (lf 3211543) (lf 3211543))) (node (node (lf 5436088337) (lf 83565836828696) (lf 5436088337) (lf 5436088337)) (node (lf 106115221553312) (lf 128649974431788) (lf 106115221553312) (lf 106115221553312)) (node (lf 8265145767599913156766) (lf 9150566955237920948296) (lf 8265145767599913156766) (lf 8265145767599913156766)) (node (lf 3440987) (lf 909834881834975252) (lf 3440987) (lf 3440987))) (node (node (lf 119857371897994) (lf 8412679151501408124952) (lf 119857371897994) (lf 119857371897994)) (node (lf 7896134315035445444742) (lf 1053965465221333036) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 9150666052579048063176) (lf 8412697199984778100822) (lf 9150666052579048063176) (lf 9150666052579048063176)) (node (lf 702645113813434392) (lf 111061009776666) (lf 702645113813434392) (lf 702645113813434392))) (node (node (lf 8265006124671624773776) (lf 1035913683047759900) (lf 8265006124671624773776) (lf 8265006124671624773776)) (node (lf 121509793800333) (lf 1026943867054456886) (lf 121509793800333) (lf 121509793800333)) (node (lf 132507057856721) (lf 828750301493461000) (lf 132507057856721) (lf 132507057856721)) (node (lf 116557561364524) (lf 114360350015526) (lf 116557561364524) (lf 116557561364524)))) (node (node (node (lf 900803497552822404) (lf 1080973870792310856) (lf 900803497552822404) (lf 900803497552822404)) (node (lf 91880723694654925561987088) (lf 981894675969933352) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (node (lf 14430027926) (lf 8486403099391829803072) (lf 14430027926) (lf 14430027926)) (node (lf 3162407) (lf 828759097855049740) (lf 3162407) (lf 3162407))) (node (node (lf 46730922074131) (lf 83566776385560) (lf 46730922074131) (lf 46730922074131)) (node (lf 46734412161093) (lf 918839882200645676) (lf 46734412161093) (lf 46734412161093)) (node (lf 7181475939) (lf 8486457149184428113996) (lf 7181475939) (lf 7181475939)) (node (lf 3539301) (lf 6272631657866327261206) (lf 3539301) (lf 3539301))) (node (node (lf 2214846491) (lf 9150620972045170425880) (lf 2214846491) (lf 2214846491)) (node (lf 128106595147913) (lf 116553870164022) (lf 128106595147913) (lf 128106595147913)) (node (lf 131407411765419) (lf 9150593986731289870426) (lf 131407411765419) (lf 131407411765419)) (node (lf 1035911486239457304) (lf 891813892027105312) (lf 1035911486239457304) (lf 1035911486239457304))) (node (node (lf 30239321546787) (lf 7896161312436369653788) (lf 30239321546787) (lf 30239321546787)) (node (lf 14966989007) (lf 954868679756480570) (lf 14966989007) (lf 14966989007)) (node (lf 7986798679) (lf 1044931879700398088) (lf 7986798679) (lf 7986798679)) (node (lf 9060171830) (lf 12349472816) (lf 9060171830) (lf 9060171830))))) (node (node (node (node (lf 286739) (lf 116557292929082) (lf 936859785516154954) (lf 286739)) (node (lf 58827831877675) (lf 112155286667304) (lf 58827831877675) (lf 58827831877675)) (node (lf 123709085573321) (lf 1008918473160097850) (lf 123709085573321) (lf 123709085573321)) (node (lf 3195139) (lf 15570370568) (lf 3195139) (lf 3195139))) (node (node (lf 918813498284261508) (lf 1026943869403299936) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 4228341803) (lf 981902372551442472) (lf 4228341803) (lf 4228341803)) (node (lf 14832853149) (lf 9150566950839874437184) (lf 14832853149) (lf 14832853149)) (node (lf 3178821) (lf 738675003700232212) (lf 3178821) (lf 3178821))) (node (node (lf 117658348609670) (lf 918817891968040984) (lf 117658348609670) (lf 117658348609670)) (node (lf 125907571875973) (lf 963882476215304236) (lf 125907571875973) (lf 125907571875973)) (node (lf 129757741613220) (lf 8634112166567665778764) (lf 129757741613220) (lf 129757741613220)) (node (lf 3506545) (lf 7674728322658879438870) (lf 3506545) (lf 3506545))) (node (node (lf 53328528793625) (lf 900805692213264412) (lf 53328528793625) (lf 53328528793625)) (node (lf 129206509461699) (lf 1080973869248479286) (lf 129206509461699) (lf 129206509461699)) (node (lf 13503521126143398363182) (lf 9150639029324633423974) (lf 13503521126143398363182) (lf 13503521126143398363182)) (node (lf 9328492584) (lf 96768029491236) (lf 9328492584) (lf 9328492584)))) (node (node (node (lf 4630618117) (lf 900825487650652224) (lf 108864805060676) (lf 4630618117)) (node (lf 3288719403) (lf 126450682740776) (lf 3288719403) (lf 3288719403)) (node (lf 8855446076609906933904) (lf 1080981565829988410) (lf 8855446076609906933904) (lf 8855446076609906933904)) (node (lf 3293453) (lf 7231799293808627335180) (lf 3293453) (lf 3293453))) (node (node (lf 1695903) (lf 702645108377616408) (lf 1695903) (lf 1695903)) (node (lf 105565935485086) (lf 1117021358502264872) (lf 105565935485086) (lf 105565935485086)) (node (lf 15101321435) (lf 8043735289215570313288) (lf 15101321435) (lf 15101321435)) (node (lf 3391829) (lf 10737680404) (lf 3391829) (lf 3391829))) (node (node (lf 101165338640520) (lf 8855337958876459368472) (lf 101165338640520) (lf 101165338640520)) (node (lf 56630687948871) (lf 1026938369496236076) (lf 56630687948871) (lf 56630687948871)) (node (lf 1071984270166769830) (lf 8486511196778003169364) (lf 1071984270166769830) (lf 1071984270166769830)) (node (lf 3187075) (lf 7305631313796454940698) (lf 3187075) (lf 3187075))) (node (node (lf 106113677893785) (lf 981870486713974812) (lf 106113677893785) (lf 106113677893785)) (node (lf 121510062301387) (lf 1053958868151468086) (lf 121510062301387) (lf 121510062301387)) (node (lf 8855513644349823500462) (lf 9126969352) (lf 8855513644349823500462) (lf 8855513644349823500462)) (node (lf 136348502523944) (lf 96768163708966) (lf 136348502523944) (lf 136348502523944)))) (node (node (node (lf 1237127) (lf 1053947875249963072) (lf 1044949476315889738) (lf 1237127)) (node (lf 12819226791) (lf 918839882200645672) (lf 12819226791) (lf 12819226791)) (node (lf 1802453) (lf 1117018059967332410) (lf 1802453) (lf 1802453)) (node (lf 3326231) (lf 7231844329804901122060) (lf 3326231) (lf 3326231))) (node (node (lf 11879456909) (lf 900803493189976088) (lf 11879456909) (lf 11879456909)) (node (lf 5570601027) (lf 109955995090988) (lf 5570601027) (lf 5570601027)) (node (lf 193520556818464) (lf 8486529204579442917448) (lf 193520556818464) (lf 193520556818464)) (node (lf 3342687) (lf 936859778536783892) (lf 3342687) (lf 3342687))) (node (node (lf 2214830107) (lf 8486484142194890063896) (lf 2214830107) (lf 2214830107)) (node (lf 8486466157489704943750) (lf 1053967664244621356) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 1117024664621465800) (lf 8412724221582542372950) (lf 1117024664621465800) (lf 1117024664621465800)) (node (lf 83571943850008) (lf 6493992592248802672672) (lf 83571943850008) (lf 83571943850008))) (node (node (lf 2885984291) (lf 8486367050803601473564) (lf 2885984291) (lf 2885984291)) (node (lf 8707800064226900869260) (lf 1035953265466703926) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 1085498367919587536) (lf 6493992579054663139336) (lf 1085498367919587536) (lf 1085498367919587536)) (node (lf 123154631229484) (lf 828759099868315690) (lf 123154631229484) (lf 123154631229484)))) (node (node (node (lf 221195) (lf 1026932871938015243) (lf 221195) (lf 221195)) (node (lf 105564995960976) (lf 1117002666804314152) (lf 105564995960976) (lf 105564995960976)) (node (lf 52232909905947) (lf 7822338327135587500096) (lf 52232909905947) (lf 52232909905947)) (node (lf 3424553) (lf 882806691430170636) (lf 3424553) (lf 3424553))) (node (node (lf 83418980732527781374738436) (lf 963853888912719896) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 46734412128261) (lf 1008911876090232876) (lf 46734412128261) (lf 46734412128261)) (node (lf 6913024067) (lf 8043744298613848326220) (lf 6913024067) (lf 6913024067)) (node (lf 3457383) (lf 90170020102166) (lf 3457383) (lf 3457383))) (node (node (lf 2080595991) (lf 85764860084252) (lf 2080595991) (lf 2080595991)) (node (lf 1044949476249747652) (lf 125351036928054) (lf 1044949476249747652) (lf 1044949476249747652)) (node (lf 129758144315562) (lf 9150621008329054142554) (lf 129758144315562) (lf 129758144315562)) (node (lf 85770966990876) (lf 104464342564896) (lf 85770966990876) (lf 85770966990876))) (node (node (lf 56628540137507) (lf 8043744272225569259548) (lf 56628540137507) (lf 56628540137507)) (node (lf 16040714443) (lf 1026926274868150330) (lf 16040714443) (lf 16040714443)) (node (lf 25233924214) (lf 936849886690279432) (lf 25233924214) (lf 25233924214)) (node (lf 112159246352438) (lf 1044942877501194288) (lf 112159246352438) (lf 112159246352438))))) (node (node (node (node (lf 1138821) (lf 123154362794042) (lf 127557308973136) (lf 1138821)) (node (lf 128654538793098) (lf 123151745122344) (lf 128654538793098) (lf 128654538793098)) (node (lf 114912724066449) (lf 1080976068271767610) (lf 114912724066449) (lf 114912724066449)) (node (lf 3482023) (lf 747674506507747340) (lf 3482023) (lf 3482023))) (node (node (lf 1187979) (lf 1117015861950873696) (lf 1187979) (lf 1187979)) (node (lf 532539) (lf 1026940568519524392) (lf 532539) (lf 532539)) (node (lf 14832804045) (lf 9150611986836148224064) (lf 14832804045) (lf 14832804045)) (node (lf 3293511) (lf 882790193923571732) (lf 3293511) (lf 3293511))) (node (node (lf 18143619768329) (lf 1026904284635545624) (lf 18143619768329) (lf 18143619768329)) (node (lf 125908377182341) (lf 1053954470104891436) (lf 125908377182341) (lf 125908377182341)) (node (lf 56631493189671) (lf 9150666036628746534988) (lf 56631493189671) (lf 56631493189671)) (node (lf 3424627) (lf 1044943975268007958) (lf 3424627) (lf 3424627))) (node (node (lf 53328528744465) (lf 981870486713892892) (lf 53328528744465) (lf 53328528744465)) (node (lf 8634058124478226456714) (lf 981896874993221686) (lf 8634058124478226456714) (lf 8634058124478226456714)) (node (lf 132507192090799) (lf 5682227753418909384712) (lf 132507192090799) (lf 132507192090799)) (node (lf 105562444922920) (lf 1071957877390688292) (lf 105562444922920) (lf 105562444922920)))) (node (node (node (lf 11074084997) (lf 918839882200645643) (lf 114362363281476) (lf 11074084997)) (node (lf 3154468903) (lf 109955995090984) (lf 3154468903) (lf 3154468903)) (node (lf 5704933443) (lf 1035947767908483130) (lf 5704933443) (lf 5704933443)) (node (lf 3260687) (lf 6051225687487578062860) (lf 3260687) (lf 3260687))) (node (node (lf 1140957193) (lf 7526974227183351070744) (lf 1140957193) (lf 1140957193)) (node (lf 106115691389105) (lf 109955995058220) (lf 106115691389105) (lf 106115691389105)) (node (lf 15101321423) (lf 8634031099575349706824) (lf 15101321423) (lf 15101321423)) (node (lf 3539285) (lf 11006148628) (lf 3539285) (lf 3539285))) (node (node (lf 50031738724379) (lf 8412634115505134338072) (lf 50031738724379) (lf 50031738724379)) (node (lf 118210990497987) (lf 1117010363385823276) (lf 118210990497987) (lf 118210990497987)) (node (lf 128108608659657) (lf 8855464092651374805076) (lf 128108608659657) (lf 128108608659657)) (node (lf 83571943604235) (lf 1044923084815204378) (lf 83571943604235) (lf 83571943604235))) (node (node (lf 123708011454621) (lf 1080949679992520732) (lf 123708011454621) (lf 123708011454621)) (node (lf 130305886871749) (lf 1026938369496236086) (lf 130305886871749) (lf 130305886871749)) (node (lf 202317723713584) (lf 82472499068936) (lf 202317723713584) (lf 202317723713584)) (node (lf 9328607276) (lf 936849888703545382) (lf 9328607276) (lf 9328607276)))) (node (node (node (lf 40134926082057) (lf 1116998270033264704) (lf 130855843250256) (lf 40134926082057)) (node (lf 1450033) (lf 1008911876090232872) (lf 1450033) (lf 1450033)) (node (lf 1761367) (lf 1080992560946430010) (lf 1761367) (lf 1761367)) (node (lf 3178785) (lf 828752500785184780) (lf 3178785) (lf 3178785))) (node (node (lf 14026940553) (lf 981868287690604568) (lf 14026940553) (lf 14026940553)) (node (lf 13356277955) (lf 119852807700524) (lf 13356277955) (lf 13356277955)) (node (lf 123710025113761) (lf 8634112164368642523208) (lf 123710025113761) (lf 123710025113761)) (node (lf 3490145) (lf 15972810772) (lf 3490145) (lf 3490145))) (node (node (lf 2214830101) (lf 8855446045267516456984) (lf 2214830101) (lf 2214830101)) (node (lf 44535120453641) (lf 1080990361923141676) (lf 44535120453641) (lf 44535120453641)) (node (lf 58830516477995) (lf 8855464093750886432854) (lf 58830516477995) (lf 58830516477995)) (node (lf 864774700399067160) (lf 7453232291282698944544) (lf 864774700399067160) (lf 864774700399067160))) (node (node (lf 55528357437477) (lf 7822320292945868685340) (lf 55528357437477) (lf 55528357437477)) (node (lf 7449747535) (lf 1053968763756265526) (lf 7449747535) (lf 7449747535)) (node (lf 1085497268139327664) (lf 828753600028393480) (lf 1085497268139327664) (lf 1085497268139327664)) (node (lf 126450682658827) (lf 127555698245674) (lf 126450682658827) (lf 126450682658827)))) (node (node (node (lf 1269899) (lf 963886874261880843) (lf 1269899) (lf 1269899)) (node (lf 131954281685136) (lf 1008918473160097832) (lf 131954281685136) (lf 131954281685136)) (node (lf 1558297154224275482) (lf 8855355995265201438784) (lf 1558297154224275482) (lf 1558297154224275482)) (node (lf 3309867) (lf 127555697999884) (lf 3309867) (lf 3309867))) (node (node (lf 47830433718291) (lf 1053925882802307096) (lf 47830433718291) (lf 47830433718291)) (node (lf 97926681079912863791333380) (lf 1080969471201902636) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 1876069) (lf 8634040108973627719756) (lf 1876069) (lf 1876069)) (node (lf 3441003) (lf 7674611229068567592982) (lf 3441003) (lf 3441003))) (node (node (lf 10805829787) (lf 900805692213231644) (lf 10805829787) (lf 10805829787)) (node (lf 1044949476249747592) (lf 136347495383094) (lf 1044949476249747592) (lf 1044949476249747592)) (node (lf 15906726093) (lf 8634103170363527299168) (lf 15906726093) (lf 15906726093)) (node (lf 900805696441352220) (lf 122056528871456) (lf 900805696441352220) (lf 900805696441352220))) (node (node (lf 11678310534) (lf 9150566931048665137180) (lf 11678310534) (lf 11678310534)) (node (lf 1712209) (lf 1116998268757737530) (lf 1712209) (lf 1712209)) (node (lf 2040040) (lf 7453367386077380771848) (lf 2040040) (lf 2040040)) (node (lf 123154362794038) (lf 114361021104176) (lf 123154362794038) (lf 123154362794038))))) (node (node (node (node (lf 106661890015364) (lf 125353654517818) (lf 130857454469230) (lf 106661890015364)) (node (lf 26941055131661) (lf 131948911886376) (lf 26941055131661) (lf 26941055131661)) (node (lf 132506252353737) (lf 1008922871206674490) (lf 132506252353737) (lf 132506252353737)) (node (lf 3211529) (lf 891789696731086860) (lf 3211529) (lf 3211529))) (node (node (lf 1695889) (lf 1053968765702455398) (lf 1695889) (lf 1695889)) (node (lf 532509) (lf 1080987063388209192) (lf 532509) (lf 532509)) (node (lf 1826911) (lf 9150666030031676768320) (lf 1826911) (lf 1826911)) (node (lf 3195211) (lf 738678302235164692) (lf 3195211) (lf 3195211))) (node (node (lf 1261021641035644936) (lf 1116976278525132824) (lf 1261021641035644936) (lf 1261021641035644936)) (node (lf 8412670170696942895236) (lf 1008922871206674476) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 13208400238163494748198) (lf 8855401042256591503444) (lf 13208400238163494748198) (lf 13208400238163494748198)) (node (lf 3252619) (lf 122055857782806) (lf 3252619) (lf 3252619))) (node (node (lf 87046201075363972785569808) (lf 1053928081825562652) (lf 87046201075363972785569808) (lf 87046201075363972785569808)) (node (lf 44535388921925) (lf 1053954470104891446) (lf 44535388921925) (lf 44535388921925)) (node (lf 16175194287) (lf 6493884492663606050824) (lf 16175194287) (lf 16175194287)) (node (lf 117656804573224) (lf 108862657576996) (lf 117656804573224) (lf 117656804573224)))) (node (node (node (lf 13221798021) (lf 954868679756480523) (lf 130855037943876) (lf 13221798021)) (node (lf 7449468967) (lf 119852807700520) (lf 7449468967) (lf 7449468967)) (node (lf 6107586627) (lf 1026943867054456890) (lf 6107586627) (lf 6107586627)) (node (lf 3195157) (lf 7231817308207136849932) (lf 3195157) (lf 3195157))) (node (node (lf 2214731785) (lf 8412417942723020161048) (lf 2214731785) (lf 2214731785)) (node (lf 869299194036617376) (lf 119852807667756) (lf 869299194036617376) (lf 869299194036617376)) (node (lf 14967070927) (lf 9150548940839411433544) (lf 14967070927) (lf 14967070927)) (node (lf 3490135) (lf 11408850964) (lf 3490135) (lf 3490135))) (node (node (lf 120407194837147) (lf 8265096191712208519192) (lf 120407194837147) (lf 120407194837147)) (node (lf 127008023060679) (lf 1053962166686400556) (lf 127008023060679) (lf 127008023060679)) (node (lf 136905372803301) (lf 9150621005030519259220) (lf 136905372803301) (lf 136905372803301)) (node (lf 9328607239) (lf 7305793443383040573466) (lf 9328607239) (lf 9328607239))) (node (node (lf 123708011454609) (lf 918820090991296540) (lf 123708011454609) (lf 123708011454609)) (node (lf 130306155323589) (lf 1117010363385823286) (lf 130306155323589) (lf 130306155323589)) (node (lf 132507192107185) (lf 84671522357256) (lf 132507192107185) (lf 132507192107185)) (node (lf 105562444922924) (lf 107763280150566) (lf 105562444922924) (lf 105562444922924)))) (node (node (node (lf 110511187435657) (lf 1008916276754251848) (lf 110511187435657) (lf 110511187435657)) (node (lf 62126769446957) (lf 1116998268757737512) (lf 62126769446957) (lf 62126769446957)) (node (lf 12618104422856248672278) (lf 7822320312737077985344) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 3178789) (lf 7453232280287582666764) (lf 3178789) (lf 3178789))) (node (node (lf 7674638256168252833928) (lf 1053925882802274328) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 1613893) (lf 128649974464556) (lf 1613893) (lf 1613893)) (node (lf 1013431976714698912) (lf 9150666034429723279432) (lf 1013431976714698912) (lf 1013431976714698912)) (node (lf 3391845) (lf 7305631311597431685142) (lf 3391845) (lf 3391845))) (node (node (lf 120957017759898) (lf 8855464059666025971736) (lf 120957017759898) (lf 120957017759898)) (node (lf 1477224663142137864) (lf 1117024657037197356) (lf 1477224663142137864) (lf 1477224663142137864)) (node (lf 1630361895557480490) (lf 9150621006130030886998) (lf 1630361895557480490) (lf 1630361895557480490)) (node (lf 963853892201398296) (lf 7305703374689027883040) (lf 963853892201398296) (lf 963853892201398296))) (node (node (lf 10773348921001831055364) (lf 8412634117704157593628) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 7449731143) (lf 1117021358502264886) (lf 7449731143) (lf 7449731143)) (node (lf 203417570787410) (lf 6494019600652427411464) (lf 203417570787410) (lf 203417570787410)) (node (lf 131950455947308) (lf 1044949474168406058) (lf 131950455947308) (lf 131950455947308)))) (node (node (node (lf 42334217805837) (lf 1008923973335646294) (lf 42334217805837) (lf 42334217805837)) (node (lf 1396149973036613654) (lf 1117004865827602472) (lf 1396149973036613654) (lf 1396149973036613654)) (node (lf 122060556427466) (lf 8412670166292385923136) (lf 122060556427466) (lf 122060556427466)) (node (lf 3408183) (lf 108861046964236) (lf 3408183) (lf 3408183))) (node (node (lf 47832446984211) (lf 864774695634255896) (lf 47832446984211) (lf 47832446984211)) (node (lf 117111747289283) (lf 963880277192015916) (lf 117111747289283) (lf 117111747289283)) (node (lf 195719848296484) (lf 8486484170782192386124) (lf 195719848296484) (lf 195719848296484)) (node (lf 3285391) (lf 1044931880639922198) (lf 3285391) (lf 3285391))) (node (node (lf 10671579287) (lf 1008892084880736284) (lf 10671579287) (lf 10671579287)) (node (lf 58829979623499) (lf 1080969471201902646) (lf 58829979623499) (lf 58829979623499)) (node (lf 1080994218402152652) (lf 9150621011627589025888) (lf 1080994218402152652) (lf 1080994218402152652)) (node (lf 981870489734168604) (lf 7305658340891777351716) (lf 981870489734168604) (lf 981870489734168604))) (node (node (lf 26940786663461) (lf 9150620974244193681436) (lf 26940786663461) (lf 26940786663461)) (node (lf 62127843418185) (lf 1008916274136809530) (lf 62127843418185) (lf 62127843418185)) (node (lf 1933532) (lf 108860778528776) (lf 1933532) (lf 1933532)) (node (lf 128651921014838) (lf 891820490707484740) (lf 128651921014838) (lf 128651921014838)))))) (node (node (node (node (node (lf 286725) (lf 136348770959414) (lf 936857586492899398) (lf 286725)) (node (lf 1333088032240467976) (lf 3892674600) (lf 1333088032240467976) (lf 1333088032240467976)) (node (lf 101553310987325458780586000) (lf 954875276826345530) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 15973728446) (lf 8191291192222633558024) (lf 15973728446) (lf 15973728446))) (node (node (lf 112710479093893) (lf 1008926172358901850) (lf 112710479093893) (lf 112710479093893)) (node (lf 16711688377) (lf 1053958868151468072) (lf 16711688377) (lf 16711688377)) (node (lf 15101305051) (lf 8855401031261475225664) (lf 15101305051) (lf 15101305051)) (node (lf 3350935) (lf 101165136265236) (lf 3350935) (lf 3350935))) (node (node (lf 86871620378758) (lf 1116976278525100056) (lf 86871620378758) (lf 86871620378758)) (node (lf 112713432342661) (lf 1080973869248479276) (lf 112713432342661) (lf 112713432342661)) (node (lf 129757943210180) (lf 8486529206778466173004) (lf 129757943210180) (lf 129757943210180)) (node (lf 3441009) (lf 104463671476246) (lf 3441009) (lf 3441009))) (node (node (lf 14966841503) (lf 85765531205660) (lf 14966841503) (lf 14966841503)) (node (lf 120410282221763) (lf 1026930672914726966) (lf 120410282221763) (lf 120410282221763)) (node (lf 62129856897071) (lf 8855491123045232099428) (lf 62129856897071) (lf 62129856897071)) (node (lf 1080949681804935196) (lf 93469494558756) (lf 1080949681804935196) (lf 1080949681804935196)))) (node (node (node (lf 4630585349) (lf 136348502523962) (lf 111063425695806) (lf 4630585349)) (node (lf 26941055082509) (lf 116553870131240) (lf 26941055082509) (lf 26941055082509)) (node (lf 8265082710607389065360) (lf 1117009263874179130) (lf 8265082710607389065360) (lf 8265082710607389065360)) (node (lf 3195149) (lf 6051207673089068548108) (lf 3195149) (lf 3195149))) (node (node (lf 1433735) (lf 1117024658312331376) (lf 1433735) (lf 1433735)) (node (lf 34638576148527) (lf 1117018059967332392) (lf 34638576148527) (lf 34638576148527)) (node (lf 53332690001951) (lf 8633995070778330677320) (lf 53332690001951) (lf 53332690001951)) (node (lf 3178833) (lf 882793492458504212) (lf 3178833) (lf 3178833))) (node (node (lf 101715631349897) (lf 7822320290746845429784) (lf 101715631349897) (lf 101715631349897)) (node (lf 47834058006599) (lf 1117009263874179116) (lf 47834058006599) (lf 47834058006599)) (node (lf 130857454854342) (lf 8855419056655101018196) (lf 130857454854342) (lf 130857454854342)) (node (lf 3473785) (lf 6272613645666841002010) (lf 3473785) (lf 3473785))) (node (node (lf 123705863954585) (lf 918820090991263772) (lf 123705863954585) (lf 123705863954585)) (node (lf 1495239061920104460) (lf 1008922871206674486) (lf 1495239061920104460) (lf 1495239061920104460)) (node (lf 16040943791) (lf 693629111150739464) (lf 16040943791) (lf 16040943791)) (node (lf 126452897726504) (lf 7674611237864660615206) (lf 126452897726504) (lf 126452897726504)))) (node (node (node (lf 319495) (lf 1026926277217255488) (lf 122059079008326) (lf 319495)) (node (lf 11745452199) (lf 131948912001064) (lf 11745452199) (lf 11745452199)) (node (lf 1531270608053633044) (lf 1035953265466703930) (lf 1531270608053633044) (lf 1531270608053633044)) (node (lf 3227927) (lf 6125039685380314759180) (lf 3227927) (lf 3227927))) (node (node (lf 5436219409) (lf 83566507917336) (lf 5436219409) (lf 5436219409)) (node (lf 1597507) (lf 131948911968300) (lf 1597507) (lf 1597507)) (node (lf 1843297) (lf 8412724213885960978504) (lf 1843297) (lf 1843297)) (node (lf 3473755) (lf 936856480001851412) (lf 3473755) (lf 3473755))) (node (node (lf 1286173) (lf 8855401009271242670104) (lf 1286173) (lf 1286173)) (node (lf 8486430125394151096454) (lf 1080987063388209196) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 1117024664621465828) (lf 8486484176279750525014) (lf 1117024664621465828) (lf 1117024664621465828)) (node (lf 702645114081869848) (lf 1044949473094664218) (lf 702645114081869848) (lf 702645114081869848))) (node (node (lf 8265006124671624741008) (lf 1053928081825677340) (lf 8265006124671624741008) (lf 8265006124671624741008)) (node (lf 130305886822541) (lf 1035951066443415606) (lf 130305886822541) (lf 130305886822541)) (node (lf 132507057856689) (lf 87970057289736) (lf 132507057856689) (lf 132507057856689)) (node (lf 117656804573228) (lf 1044949473899970598) (lf 117656804573228) (lf 117656804573228)))) (node (node (node (lf 900803498022609030) (lf 1117002667811340360) (lf 900803498022609030) (lf 900803498022609030)) (node (lf 91882494649641645491159056) (lf 1008916274136809512) (lf 91882494649641645491159056) (lf 91882494649641645491159056)) (node (lf 122060220711062) (lf 8633977051981774651456) (lf 122060220711062) (lf 122060220711062)) (node (lf 3211559) (lf 7305703363693911605260) (lf 3211559) (lf 3211559))) (node (node (lf 46731190542357) (lf 864774695634173976) (lf 46731190542357) (lf 46731190542357)) (node (lf 55530505183301) (lf 954868679756480556) (lf 55530505183301) (lf 55530505183301)) (node (lf 6778806339) (lf 8634031101774372962380) (lf 6778806339) (lf 6778806339)) (node (lf 3359079) (lf 6493992586751244533782) (lf 3359079) (lf 3359079))) (node (node (lf 2214846487) (lf 8855491081263790243864) (lf 2214846487) (lf 2214846487)) (node (lf 128107132035269) (lf 117653516009526) (lf 128107132035269) (lf 128107132035269)) (node (lf 130857723322570) (lf 8486529214475047567450) (lf 130857723322570) (lf 130857723322570)) (node (lf 1080947482513244184) (lf 936849888300892192) (lf 1080947482513244184) (lf 1080947482513244184))) (node (node (lf 30239724216359) (lf 8043735265026314502172) (lf 30239724216359) (lf 30239724216359)) (node (lf 16040730831) (lf 963875879145439290) (lf 16040730831) (lf 16040730831)) (node (lf 7986798647) (lf 855785093397463048) (lf 7986798647) (lf 7986798647)) (node (lf 9328607286) (lf 127555698294832) (lf 9328607286) (lf 9328607286))))) (node (node (node (node (lf 548899) (lf 116557561364538) (lf 13557497930) (lf 548899)) (node (lf 90067113590792198824411146) (lf 116553870049320) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 132505178595529) (lf 1026932871938015290) (lf 132505178595529) (lf 132505178595529)) (node (lf 3227907) (lf 130851011411976) (lf 3227907) (lf 3227907))) (node (node (lf 918820095555379338) (lf 1035951068658057312) (lf 918820095555379338) (lf 918820095555379338)) (node (lf 4228341787) (lf 1026938369496236072) (lf 4228341787) (lf 4228341787)) (node (lf 15101305045) (lf 8486511185782886891584) (lf 15101305045) (lf 15101305045)) (node (lf 3162439) (lf 747682203089190932) (lf 3162439) (lf 3162439))) (node (node (lf 1253401) (lf 954846689523875864) (lf 1253401) (lf 1253401)) (node (lf 125908377247941) (lf 981896874993221676) (lf 125908377247941) (lf 125908377247941)) (node (lf 1062977070777794724) (lf 8855473095452583051340) (lf 1062977070777794724) (lf 1062977070777794724)) (node (lf 3539313) (lf 107762206408726) (lf 3539313) (lf 3539313))) (node (node (lf 35736342732825) (lf 918820090991181852) (lf 35736342732825) (lf 35736342732825)) (node (lf 129207314768067) (lf 1117002666804314166) (lf 129207314768067) (lf 129207314768067)) (node (lf 13503516619794991923246) (lf 9150666050922397696102) (lf 13503516619794991923246) (lf 13503516619794991923246)) (node (lf 9060139048) (lf 1044931881579446308) (lf 9060139048) (lf 9060139048)))) (node (node (node (lf 2483200005) (lf 900825483422728203) (lf 1044943978355015748) (lf 2483200005)) (node (lf 3288719399) (lf 128649974431784) (lf 3288719399) (lf 3288719399)) (node (lf 8855446076609772716176) (lf 1117010363385823290) (lf 8855446076609772716176) (lf 8855446076609772716176)) (node (lf 3162383) (lf 7453160222693544607756) (lf 3162383) (lf 3162383))) (node (node (lf 1695919) (lf 702645108646051864) (lf 1695919) (lf 1695919)) (node (lf 1581121) (lf 1117024657037197352) (lf 1581121) (lf 1581121)) (node (lf 123710025162959) (lf 8265096218100487585864) (lf 123710025162959) (lf 123710025162959)) (node (lf 3424597) (lf 127554086502420) (lf 3424597) (lf 3424597))) (node (node (lf 828750302635278472) (lf 9150485864056349065240) (lf 828750302635278472) (lf 828750302635278472)) (node (lf 98530627489893313900199942) (lf 1035945568885194796) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 130857387475110) (lf 8634085149367948017748) (lf 130857387475110) (lf 130857387475110)) (node (lf 3219847) (lf 7674566195271317061658) (lf 3219847) (lf 3219847))) (node (node (lf 123705863938201) (lf 1026906483658768412) (lf 123705863938201) (lf 123705863938201)) (node (lf 130306155323595) (lf 1080980466318344246) (lf 130306155323595) (lf 130306155323595)) (node (lf 1974385) (lf 127552475791368) (lf 1974385) (lf 1974385)) (node (lf 9060139052) (lf 1044931881713664038) (lf 9060139052) (lf 9060139052)))) (node (node (node (lf 1368199) (lf 1080969472745799744) (lf 15570911306) (lf 1368199)) (node (lf 16040452263) (lf 954868679756480552) (lf 16040452263) (lf 16040452263)) (node (lf 1745092) (lf 1053968763756265530) (lf 1745092) (lf 1745092)) (node (lf 3490073) (lf 7305631306099873546252) (lf 3490073) (lf 3490073))) (node (node (lf 14026940557) (lf 918817891967893528) (lf 14026940557) (lf 14026940557)) (node (lf 6644342851) (lf 112155286781996) (lf 6644342851) (lf 6644342851)) (node (lf 193520556703776) (lf 8634103157169387765832) (lf 193520556703776) (lf 193520556703776)) (node (lf 3375457) (lf 13556596756) (lf 3375457) (lf 3375457))) (node (node (lf 15944730714125) (lf 8855419023669752184856) (lf 15944730714125) (lf 15944730714125)) (node (lf 1646665) (lf 1080989262411497516) (lf 1646665) (lf 1646665)) (node (lf 1117024664621449416) (lf 9150593984532266614870) (lf 1117024664621449416) (lf 1117024664621449416)) (node (lf 83572212285464) (lf 90170691190816) (lf 83572212285464) (lf 83572212285464))) (node (node (lf 2886000675) (lf 8633941003393546321948) (lf 2886000675) (lf 2886000675)) (node (lf 5436465227) (lf 1053967664244621366) (lf 5436465227) (lf 5436465227)) (node (lf 1085498367919587504) (lf 828752500516749320) (lf 1085498367919587504) (lf 1085498367919587504)) (node (lf 125353386082348) (lf 96768432144426) (lf 125353386082348) (lf 125353386082348)))) (node (node (node (lf 352267) (lf 1035940073541779532) (lf 352267) (lf 352267)) (node (lf 131954281685166) (lf 954875276826345512) (lf 131954281685166) (lf 131954281685166)) (node (lf 52232909840411) (lf 7896125303430559924288) (lf 52232909840411) (lf 52232909840411)) (node (lf 3457321) (lf 909828289194442764) (lf 3457321) (lf 3457321))) (node (node (lf 10182981044251920580612) (lf 1008889885857513496) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 55530505150469) (lf 1026926274868150316) (lf 55530505150469) (lf 55530505150469)) (node (lf 6913024035) (lf 8265105227498765598796) (lf 6913024035) (lf 6913024035)) (node (lf 3539303) (lf 91269531746326) (lf 3539303) (lf 3539303))) (node (node (lf 6375596059) (lf 85765531172892) (lf 6375596059) (lf 6375596059)) (node (lf 936859236700815496) (lf 126450682773558) (lf 936859236700815496) (lf 936859236700815496)) (node (lf 130857655943338) (lf 9150639022727563657306) (lf 130857655943338) (lf 130857655943338)) (node (lf 85771235459100) (lf 107762877497376) (lf 85771235459100) (lf 85771235459100))) (node (node (lf 56628540203047) (lf 8855401011470265925660) (lf 56628540203047) (lf 56628540203047)) (node (lf 14966972615) (lf 1035933474257109050) (lf 14966972615) (lf 14966972615)) (node (lf 25233924214) (lf 12349145096) (lf 25233924214) (lf 25233924214)) (node (lf 116557292929078) (lf 108863462883376) (lf 116557292929078) (lf 116557292929078))))) (node (node (node (node (lf 1597573) (lf 123154631229498) (lf 14899675230) (lf 1597573)) (node (lf 15704875146) (lf 125351036813352) (lf 15704875146) (lf 15704875146)) (node (lf 132506252353741) (lf 1117004865827602490) (lf 132506252353741) (lf 132506252353741)) (node (lf 3514795) (lf 765688905285664780) (lf 3514795) (lf 3514795))) (node (node (lf 1187975) (lf 1117015862219309152) (lf 1187975) (lf 1187975)) (node (lf 483373) (lf 1053962166686400552) (lf 483373) (lf 483373)) (node (lf 14832803997) (lf 8634112159970596012096) (lf 14832803997) (lf 14832803997)) (node (lf 3342663) (lf 891797393312530452) (lf 3342663) (lf 3342663))) (node (node (lf 18143619751945) (lf 1035911484024504344) (lf 18143619751945) (lf 18143619751945)) (node (lf 8412670172896167502018) (lf 1117004865827602476) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 61029808136231) (lf 8265105231896812109908) (lf 61029808136231) (lf 61029808136231)) (node (lf 3473779) (lf 7674755344256643710998) (lf 3473779) (lf 3473779))) (node (node (lf 53330676293657) (lf 1008892084880769052) (lf 53330676293657) (lf 53330676293657)) (node (lf 8634058123378647646346) (lf 1008918473160097846) (lf 8634058123378647646346) (lf 8634058123378647646346)) (node (lf 16175194343) (lf 5903588682303826657288) (lf 16175194343) (lf 16175194343)) (node (lf 109960223064104) (lf 7305766427282834440228) (lf 109960223064104) (lf 109960223064104)))) (node (node (node (lf 13221568645) (lf 918839886428602432) (lf 1044949475913236548) (lf 13221568645)) (node (lf 4228243499) (lf 112155286781992) (lf 4228243499) (lf 4228243499)) (node (lf 5704933395) (lf 1053962166686400570) (lf 5704933395) (lf 5704933395)) (node (lf 3293455) (lf 6125012663782550487052) (lf 3293455) (lf 3293455))) (node (node (lf 2214731789) (lf 7822122132363240767512) (lf 2214731789) (lf 2214731789)) (node (lf 106115691389089) (lf 112155286749228) (lf 106115691389089) (lf 106115691389089)) (node (lf 15101321375) (lf 8855392028460266979400) (lf 15101321375) (lf 15101321375)) (node (lf 3359063) (lf 11140382740) (lf 3359063) (lf 3359063))) (node (node (lf 50031738740763) (lf 8486421091800106762264) (lf 50031738740763) (lf 50031738740763)) (node (lf 127007083520195) (lf 1008926169741606956) (lf 127007083520195) (lf 127007083520195)) (node (lf 136905372803303) (lf 9150611997831264501844) (lf 136905372803303) (lf 136905372803303)) (node (lf 85770966892555) (lf 828752501724708890) (lf 85770966892555) (lf 85770966892555))) (node (node (lf 106113677861009) (lf 1116978477548355612) (lf 106113677861009) (lf 106113677861009)) (node (lf 112713566560397) (lf 1035945568885194806) (lf 112713566560397) (lf 112713566560397)) (node (lf 202317723467824) (lf 8191029983444245594120) (lf 202317723467824) (lf 202317723467824)) (node (lf 105557411594247) (lf 12349390886) (lf 105557411594247) (lf 105557411594247)))) (node (node (node (lf 79790579942186610048679940) (lf 954873081494143048) (lf 1071984268622544976) (lf 79790579942186610048679940)) (node (lf 62125695688745) (lf 1026926274868150312) (lf 62125695688745) (lf 62125695688745)) (node (lf 52232641372183) (lf 1117021358502264890) (lf 52232641372183) (lf 52232641372183)) (node (lf 3211553) (lf 90169349013516) (lf 3211553) (lf 3211553))) (node (node (lf 11879587985) (lf 1008889885857480728) (lf 11879587985) (lf 11879587985)) (node (lf 13624713411) (lf 123151745237036) (lf 13624713411) (lf 13624713411)) (node (lf 123709890896033) (lf 8855473093253559795784) (lf 123709890896033) (lf 123709890896033)) (node (lf 3514795) (lf 5903651740395191353366) (lf 3514795) (lf 3514795))) (node (node (lf 88521223397517) (lf 9150593950447406153752) (lf 88521223397517) (lf 88521223397517)) (node (lf 44535120437257) (lf 1117019159478976556) (lf 44535120437257) (lf 44535120437257)) (node (lf 1630363545429098570) (lf 9150611998930776129622) (lf 1630363545429098570) (lf 1630363545429098570)) (node (lf 900803497418096664) (lf 91270202834976) (lf 900803497418096664) (lf 900803497418096664))) (node (node (lf 55528088969221) (lf 8412616103305648078876) (lf 55528088969221) (lf 55528088969221)) (node (lf 5302214727) (lf 1080990361923141686) (lf 5302214727) (lf 5302214727)) (node (lf 974947) (lf 7305658325498614562824) (lf 974947) (lf 974947)) (node (lf 128649974349831) (lf 1044942877098541098) (lf 128649974349831) (lf 128649974349831)))) (node (node (node (lf 1400971) (lf 1080980467862077524) (lf 1400971) (lf 1400971)) (node (lf 1515685) (lf 1026932871938015272) (lf 1515685) (lf 1515685)) (node (lf 1558297154224209946) (lf 9150503900445091135552) (lf 1558297154224209946) (lf 1558297154224209946)) (node (lf 3178801) (lf 7453340366678639755276) (lf 3178801) (lf 3178801))) (node (node (lf 30238650343447) (lf 1080947480969183256) (lf 30238650343447) (lf 30238650343447)) (node (lf 112713432342723) (lf 1116998268757737516) (lf 112713432342723) (lf 112713432342723)) (node (lf 195719848542276) (lf 9150548943038434689100) (lf 195719848542276) (lf 195719848542276)) (node (lf 3457387) (lf 93468555034646) (lf 3457387) (lf 3457387))) (node (node (lf 10805829783) (lf 918820090991149084) (lf 10805829783) (lf 10805829783)) (node (lf 1044949476249731208) (lf 918839882200645686) (lf 1044949476249731208) (lf 1044949476249731208)) (node (lf 16175177957) (lf 8855464099248444571744) (lf 16175177957) (lf 16175177957)) (node (lf 918820094950866972) (lf 15570567200) (lf 918820094950866972) (lf 918820094950866972))) (node (node (lf 15436406918) (lf 9150593952646429409308) (lf 15436406918) (lf 15436406918)) (node (lf 53331750412361) (lf 918844280247222330) (lf 53331750412361) (lf 53331750412361)) (node (lf 16712007864) (lf 7674728314962298044424) (lf 16712007864) (lf 16712007864)) (node (lf 125353386082358) (lf 122057602613296) (lf 125353386082358) (lf 125353386082358))))) (node (node (node (node (lf 1089541) (lf 126450682773515) (lf 7305793463174249873470) (lf 1089541)) (node (lf 3020251173) (lf 136347495268392) (lf 3020251173) (lf 3020251173)) (node (lf 123709085524113) (lf 1026937269984591930) (lf 123709085524113) (lf 123709085524113)) (node (lf 3227913) (lf 909804095509004300) (lf 3227913) (lf 3227913))) (node (node (lf 1302667) (lf 1080990363466727526) (lf 1302667) (lf 1302667)) (node (lf 368669) (lf 1117015860944044072) (lf 368669) (lf 368669)) (node (lf 53332690034775) (lf 7822338331533634011208) (lf 53332690034775) (lf 53332690034775)) (node (lf 3244363) (lf 747685501624123412) (lf 3244363) (lf 3244363))) (node (node (lf 1261025489527685128) (lf 8412580072309605793816) (lf 1261025489527685128) (lf 1261025489527685128)) (node (lf 8412670172895966150788) (lf 1026937269984591916) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 131407277777095) (lf 9150548947436481200212) (lf 131407277777095) (lf 131407277777095)) (node (lf 3375481) (lf 15570485270) (lf 3375481) (lf 3375481))) (node (node (lf 88521357631641) (lf 1080949679992438812) (lf 88521357631641) (lf 88521357631641)) (node (lf 44535388921869) (lf 1080976068271767606) (lf 44535388921869) (lf 44535388921869)) (node (lf 16040943847) (lf 7231754255613330292744) (lf 16040943847) (lf 16040943847)) (node (lf 119855827861544) (lf 114360215797796) (lf 119855827861544) (lf 119855827861544)))) (node (node (node (lf 882795696314450053) (lf 963875882433953856) (lf 1044957172494745668) (lf 882795696314450053)) (node (lf 11879702699) (lf 123151745237032) (lf 11879702699) (lf 11879702699)) (node (lf 6107586579) (lf 1035951066443415610) (lf 6107586579) (lf 6107586579)) (node (lf 3227925) (lf 7305604284502109274124) (lf 3227925) (lf 3227925))) (node (node (lf 3288473609) (lf 8486204919017992585240) (lf 3288473609) (lf 3288473609)) (node (lf 106115624272048) (lf 123151745204268) (lf 106115624272048) (lf 106115624272048)) (node (lf 14967070879) (lf 8412697192288196706376) (lf 14967070879) (lf 14967070879)) (node (lf 3539287) (lf 11811553300) (lf 3539287) (lf 3539287))) (node (node (lf 86871888846986) (lf 8412670144302153367576) (lf 86871888846986) (lf 86871888846986)) (node (lf 127007486173379) (lf 1080983764853276716) (lf 127007486173379) (lf 127007486173379)) (node (lf 132506789388489) (lf 8855491114249139077204) (lf 132506789388489) (lf 132506789388489)) (node (lf 117656804573195) (lf 107762474844186) (lf 117656804573195) (lf 117656804573195))) (node (node (lf 7084274890716363292816) (lf 954848888547131420) (lf 7084274890716363292816) (lf 7084274890716363292816)) (node (lf 114912724033677) (lf 1026940568519524406) (lf 114912724033677) (lf 114912724033677)) (node (lf 132507192074449) (lf 6051252706886319079432) (lf 132507192074449) (lf 132507192074449)) (node (lf 109960223064108) (lf 108862791794726) (lf 109960223064108) (lf 109960223064108)))) (node (node (node (lf 684626317392527492) (lf 1026930675263766600) (lf 684626317392527492) (lf 684626317392527492)) (node (lf 62126769446953) (lf 918844280247222312) (lf 62126769446953) (lf 62126769446953)) (node (lf 12618104419007622332438) (lf 7896107289032050409536) (lf 12618104419007622332438) (lf 12618104419007622332438)) (node (lf 3195173) (lf 1044926382410612748) (lf 3195173) (lf 3195173))) (node (node (lf 1543675923) (lf 1080947480969150488) (lf 1543675923) (lf 1543675923)) (node (lf 46734143692867) (lf 131948912001068) (lf 46734143692867) (lf 46734143692867)) (node (lf 123709957996704) (lf 7896161338824648720460) (lf 123709957996704) (lf 123709957996704)) (node (lf 3424613) (lf 87970996813846) (lf 3424613) (lf 3424613))) (node (node (lf 990879889489084556) (lf 9150611964845915668504) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 114912455614661) (lf 105557411708982) (lf 114912455614661) (lf 114912455614661)) (node (lf 131407546245323) (lf 9150639020528540401750) (lf 131407546245323) (lf 131407546245323)) (node (lf 981868290710913048) (lf 96767761055776) (lf 981868290710913048) (lf 981868290710913048))) (node (node (lf 10773348923200854310916) (lf 8633995046589074866204) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 7449862223) (lf 1117024657037197366) (lf 7449862223) (lf 7449862223)) (node (lf 8121147495) (lf 93467615510536) (lf 8121147495) (lf 8121147495)) (node (lf 131950724382764) (lf 15570649130) (lf 131950724382764) (lf 131950724382764)))) (node (node (node (lf 80999653353768227677749252) (lf 1026938371845161046) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 1396180759832092710) (lf 963886874261880872) (lf 1396180759832092710) (lf 1396180759832092710)) (node (lf 122060556427418) (lf 8855392024062220468288) (lf 122060556427418) (lf 122060556427418)) (node (lf 3424567) (lf 1044943974596919308) (lf 3424567) (lf 3424567))) (node (node (lf 47832447049751) (lf 963853888912801816) (lf 47832447049751) (lf 47832447049751)) (node (lf 125907840311491) (lf 981894675969933356) (lf 125907840311491) (lf 125907840311491)) (node (lf 130307766132933) (lf 8634058123372137234508) (lf 130307766132933) (lf 130307766132933)) (node (lf 3309935) (lf 855785094336987158) (lf 3309935) (lf 3309935))) (node (node (lf 12819095707) (lf 1026906483658653724) (lf 12819095707) (lf 12819095707)) (node (lf 99739700883462732043010058) (lf 918844280247222326) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 1957999) (lf 9150666047623862812768) (lf 1957999) (lf 1957999)) (node (lf 1008892087498440732) (lf 7453232293481722200100) (lf 1008892087498440732) (lf 1008892087498440732))) (node (node (lf 22542605918217) (lf 8855491083462813499420) (lf 22542605918217) (lf 22542605918217)) (node (lf 44535388905489) (lf 1026930672914726970) (lf 44535388905489) (lf 44535388905489)) (node (lf 16040845503) (lf 1044943974328483848) (lf 16040845503) (lf 16040845503)) (node (lf 128649974431755) (lf 909834889216999492) (lf 128649974431755) (lf 128649974431755)))))) (node (node (node (node (node (lf 548869) (lf 105562444922938) (lf 13289062470) (lf 548869)) (node (lf 1333091880732508168) (lf 105557411594280) (lf 1333091880732508168) (lf 1333091880732508168)) (node (lf 114912858317001) (lf 963882476215304250) (lf 114912858317001) (lf 114912858317001)) (node (lf 3162371) (lf 1044949471886704648) (lf 3162371) (lf 3162371))) (node (node (lf 702640716170477700) (lf 1080983766396960858) (lf 702640716170477700) (lf 702640716170477700)) (node (lf 16711622809) (lf 1080980466318344232) (lf 16711622809) (lf 16711622809)) (node (lf 14832853205) (lf 9150548936441364922432) (lf 14832853205) (lf 14832853205)) (node (lf 3506497) (lf 10066509844) (lf 3506497) (lf 3506497))) (node (node (lf 963857191877664902) (lf 864774695634288664) (lf 963857191877664902) (lf 963857191877664902)) (node (lf 125908377215173) (lf 1117002666804314156) (lf 125908377215173) (lf 125908377215173)) (node (lf 129757943210148) (lf 8855464088253328293964) (lf 129757943210148) (lf 129757943210148)) (node (lf 3457393) (lf 7305793441184017317910) (lf 3457393) (lf 3457393))) (node (node (lf 1318945) (lf 85765799641116) (lf 1318945) (lf 1318945)) (node (lf 129206375243971) (lf 1035937872303685686) (lf 129206375243971) (lf 129206375243971)) (node (lf 61030076833871) (lf 9150639028225121796196) (lf 61030076833871) (lf 61030076833871)) (node (lf 1116978478555529244) (lf 1044928583044513828) (lf 1116978478555529244) (lf 1116978478555529244)))) (node (node (node (lf 1409392645) (lf 136348770959418) (lf 114361960628286) (lf 1409392645)) (node (lf 3288702989) (lf 117653515976744) (lf 3288702989) (lf 3288702989)) (node (lf 8855378520966094717072) (lf 981902372551442490) (lf 8855378520966094717072) (lf 8855378520966094717072)) (node (lf 3244301) (lf 6272568601973985820684) (lf 3244301) (lf 3244301))) (node (node (lf 1695879) (lf 702645107438092312) (lf 1695879) (lf 1695879)) (node (lf 12953575599) (lf 1117019159478976552) (lf 12953575599) (lf 12953575599)) (node (lf 105784551419033653416149022) (lf 9150503904843137646664) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (node (lf 3244369) (lf 891800691847462932) (lf 3244369) (lf 3244369))) (node (node (lf 828750302635278472) (lf 7896107267041817853976) (lf 828750302635278472) (lf 828750302635278472)) (node (lf 56630687899719) (lf 981902372551442476) (lf 56630687899719) (lf 56630687899719)) (node (lf 130857454854310) (lf 9150566961834990714964) (lf 130857454854310) (lf 130857454854310)) (node (lf 3506553) (lf 7010483408616565243930) (lf 3506553) (lf 3506553))) (node (node (lf 123708011454623) (lf 954848888547098652) (lf 123708011454623) (lf 123708011454623)) (node (lf 1495239061920055308) (lf 1026937269984591926) (lf 1495239061920055308) (lf 1495239061920055308)) (node (lf 16040911055) (lf 720650709317615624) (lf 16040911055) (lf 16040911055)) (node (lf 128651921014824) (lf 828759099599880230) (lf 128651921014824) (lf 128651921014824)))) (node (node (node (lf 581639) (lf 1035933476472012864) (lf 15570878534) (lf 581639)) (node (lf 12819226795) (lf 136347495383080) (lf 12819226795) (lf 12819226795)) (node (lf 186922681532436) (lf 1053967664244621370) (lf 186922681532436) (lf 186922681532436)) (node (lf 3277079) (lf 6272613637970259607564) (lf 3277079) (lf 3277079))) (node (node (lf 9731940489) (lf 83566776352792) (lf 9731940489) (lf 9731940489)) (node (lf 4765294659) (lf 136347495350316) (lf 4765294659) (lf 4765294659)) (node (lf 53332689952801) (lf 8486511190180933402696) (lf 53332689952801) (lf 53332689952801)) (node (lf 3490139) (lf 13153894420) (lf 3490139) (lf 3490139))) (node (node (lf 18143888236565) (lf 9150548914451132366872) (lf 18143888236565) (lf 18143888236565)) (node (lf 8486466154191170060422) (lf 1117015860944044076) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 1080992019110461640) (lf 8855419057754612645974) (lf 1080992019110461640) (lf 1080992019110461640)) (node (lf 83571943735320) (lf 15570518042) (lf 83571943735320) (lf 83571943735320))) (node (node (lf 8265006124671490523280) (lf 1080949679992553500) (lf 8265006124671490523280) (lf 8265006124671490523280)) (node (lf 8707854109071898132676) (lf 1080987063388209206) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 132507057660081) (lf 1044923083607244808) (lf 132507057660081) (lf 132507057660081)) (node (lf 119856096297004) (lf 122056931524646) (lf 119856096297004) (lf 119856096297004)))) (node (node (node (lf 1138699) (lf 963882479503720524) (lf 1138699) (lf 1138699)) (node (lf 132504104607919) (lf 1026930672914726952) (lf 132504104607919) (lf 132504104607919)) (node (lf 122060220711062) (lf 8855337980866691924032) (lf 122060220711062) (lf 122060220711062)) (node (lf 3309863) (lf 96766418878476) (lf 3309863) (lf 3309863))) (node (node (lf 46730922074117) (lf 900803493190008856) (lf 46730922074117) (lf 46730922074117)) (node (lf 55531042054213) (lf 963875879145439276) (lf 55531042054213) (lf 55531042054213)) (node (lf 6778806307) (lf 8855392030659290234956) (lf 6778806307) (lf 6778806307)) (node (lf 3408231) (lf 828752501456273430) (lf 3408231) (lf 3408231))) (node (node (lf 4228128799) (lf 9150638986443679940632) (lf 4228128799) (lf 4228128799)) (node (lf 128106595131529) (lf 119852807700534) (lf 128106595131529) (lf 128106595131529)) (node (lf 130857723322538) (lf 8855464095949909688410) (lf 130857723322538) (lf 130857723322538)) (node (lf 1116976279532273688) (lf 12349341728) (lf 1116976279532273688) (lf 1116976279532273688))) (node (node (lf 56628540153895) (lf 8486457122796149047324) (lf 56628540153895) (lf 56628540153895)) (node (lf 13893198023) (lf 981890277923356730) (lf 13893198023) (lf 13893198023)) (node (lf 7986667575) (lf 882806691161735176) (lf 7986667575) (lf 7986667575)) (node (lf 105562176487478) (lf 104465416306736) (lf 105562176487478) (lf 105562176487478))))) (node (node (node (node (lf 77978150488493595035746308) (lf 117656804573242) (lf 127556906319946) (lf 77978150488493595035746308)) (node (lf 11678343306) (lf 117653515894824) (lf 11678343306) (lf 11678343306)) (node (lf 123709085556937) (lf 1035940071326974010) (lf 123709085556937) (lf 123709085556937)) (node (lf 3318163) (lf 1071984263790706696) (lf 3318163) (lf 3318163))) (node (node (lf 918820095354028164) (lf 1053965467167572064) (lf 918820095354028164) (lf 918820095354028164)) (node (lf 3959775259) (lf 1053959967663112232) (lf 3959775259) (lf 3959775259)) (node (lf 15101305037) (lf 8855446067257749012544) (lf 15101305037) (lf 15101305037)) (node (lf 3211591) (lf 765696601867108372) (lf 3211591) (lf 3211591))) (node (node (lf 18143619768341) (lf 981868287690752024) (lf 18143619768341) (lf 18143619768341)) (node (lf 117111747289221) (lf 1026932871938015276) (lf 117111747289221) (lf 117111747289221)) (node (lf 1892455) (lf 9150621000632472748108) (lf 1892455) (lf 1892455)) (node (lf 3359091) (lf 108861718052886) (lf 3359091) (lf 3359091))) (node (node (lf 53328528777241) (lf 954848888547016732) (lf 53328528777241) (lf 53328528777241)) (node (lf 8043708269824413548682) (lf 954875276826345526) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 132507192090855) (lf 9150666053121420951658) (lf 132507192090855) (lf 132507192090855)) (node (lf 9328607272) (lf 909828290805055524) (lf 9328607272) (lf 9328607272)))) (node (node (node (lf 4630683653) (lf 918839882200645639) (lf 111063828348996) (lf 4630683653)) (node (lf 4228259887) (lf 136347495350312) (lf 4228259887) (lf 4228259887)) (node (lf 5839167571) (lf 1008926169741606970) (lf 5839167571) (lf 5839167571)) (node (lf 3211535) (lf 7674521151578461880332) (lf 3211535) (lf 3211535))) (node (node (lf 7600842271574581133446) (lf 7084252369413516525592) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 4362477601) (lf 3892756524) (lf 4362477601) (lf 4362477601)) (node (lf 15101321431) (lf 8412670170690432434248) (lf 15101321431) (lf 15101321431)) (node (lf 3473749) (lf 765702099425329172) (lf 3473749) (lf 3473749))) (node (node (lf 101165808427144) (lf 7822338305145354944536) (lf 101165808427144) (lf 101165808427144)) (node (lf 98531217785703672605851654) (lf 1053959967663112236) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 132506789404901) (lf 9150593983432754987092) (lf 132506789404901) (lf 132506789404901)) (node (lf 3416479) (lf 87971265249306) (lf 3416479) (lf 3416479))) (node (node (lf 106113677893777) (lf 1035913683047727132) (lf 106113677893777) (lf 106113677893777)) (node (lf 114912724082829) (lf 1117009263874179126) (lf 114912724082829) (lf 114912724082829)) (node (lf 62129856716849) (lf 6124994647185017716744) (lf 62129856716849) (lf 62129856716849)) (node (lf 9328574508) (lf 882806693175001126) (lf 9328574508) (lf 9328574508)))) (node (node (node (lf 1630343) (lf 1080969473014235200) (lf 122059750096976) (lf 1630343)) (node (lf 16040583343) (lf 963875879145439272) (lf 16040583343) (lf 16040583343)) (node (lf 14765695172) (lf 1080990361923141690) (lf 14765695172) (lf 14765695172)) (node (lf 3522841) (lf 7674566187574735667212) (lf 3522841) (lf 3522841))) (node (node (lf 10805715081) (lf 954846689523728408) (lf 10805715081) (lf 10805715081)) (node (lf 5033746499) (lf 116553870164012) (lf 5033746499) (lf 5033746499)) (node (lf 123710025212113) (lf 8855464086054305038408) (lf 123710025212113) (lf 123710025212113)) (node (lf 3408225) (lf 13959299092) (lf 3408225) (lf 3408225))) (node (node (lf 1946378261) (lf 9150566928849641881624) (lf 1946378261) (lf 1946378261)) (node (lf 44535120453701) (lf 1117018059967332396) (lf 44535120453701) (lf 44535120453701)) (node (lf 1925227) (lf 8486529212276024311894) (lf 1925227) (lf 1925227)) (node (lf 83571943882776) (lf 6494001599448057430048) (lf 83571943882776) (lf 83571943882776))) (node (node (lf 1351717) (lf 8855301932278463594524) (lf 1351717) (lf 1351717)) (node (lf 5436465223) (lf 1080989262411497526) (lf 5436465223) (lf 5436465223)) (node (lf 1085498367919390896) (lf 90169080578056) (lf 1085498367919390896) (lf 1085498367919390896)) (node (lf 125351036813323) (lf 1044931881982099498) (lf 125351036813323) (lf 125351036813323)))) (node (node (node (lf 614411) (lf 1080976069815566412) (lf 614411) (lf 614411)) (node (lf 131953275027600) (lf 963882476215304232) (lf 131953275027600) (lf 131953275027600)) (node (lf 50033349713947) (lf 8043699256020504772672) (lf 50033349713947) (lf 50033349713947)) (node (lf 3522857) (lf 936849886958714892) (lf 3522857) (lf 3522857))) (node (node (lf 1237015) (lf 1026904284635430936) (lf 1237015) (lf 1237015)) (node (lf 55531042021381) (lf 1035933474257109036) (lf 55531042021381) (lf 55531042021381)) (node (lf 7181459523) (lf 8412679180088710447180) (lf 7181459523) (lf 7181459523)) (node (lf 3359083) (lf 1044926383081701398) (lf 3359083) (lf 3359083))) (node (node (lf 4228112407) (lf 85765799608348) (lf 4228112407) (lf 4228112407)) (node (lf 8560226109437932765320) (lf 128649974464566) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 16175177963) (lf 9150666044325327929434) (lf 16175177963) (lf 16175177963)) (node (lf 85770967105564) (lf 108862389141536) (lf 85770967105564) (lf 85770967105564))) (node (node (lf 88858040197222780681601030) (lf 9150548916650155622428) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 16040714439) (lf 1053947873035026490) (lf 16040714439) (lf 16040714439)) (node (lf 25233924214) (lf 127555697967112) (lf 25233924214) (lf 25233924214)) (node (lf 117656804573238) (lf 1044943977012838448) (lf 117656804573238) (lf 117656804573238))))) (node (node (node (node (lf 1597575) (lf 125351036928007) (lf 1900728) (lf 1597575)) (node (lf 26941055131685) (lf 126450682658856) (lf 26941055131685) (lf 26941055131685)) (node (lf 123709085556881) (lf 963886874261880890) (lf 123709085556881) (lf 123709085556881)) (node (lf 3547567) (lf 855760899175251980) (lf 3547567) (lf 3547567))) (node (node (lf 1302673) (lf 1035953267681312868) (lf 1302673) (lf 1302673)) (node (lf 483357) (lf 1117012562409111592) (lf 483357) (lf 483357)) (node (lf 14832738461) (lf 8855473088855513284672) (lf 14832738461) (lf 14832738461)) (node (lf 3408201) (lf 936833390257324052) (lf 3408201) (lf 3408201))) (node (node (lf 10330320810210796666888) (lf 1053925882802421784) (lf 10330320810210796666888) (lf 10330320810210796666888)) (node (lf 7822338331541218279556) (lf 963886874261880876) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 13208400242012121219142) (lf 8412679184486756958292) (lf 13208400242012121219142) (lf 13208400242012121219142)) (node (lf 3506547) (lf 111060741341206) (lf 3506547) (lf 3506547))) (node (node (lf 87045020344130017658339344) (lf 1026906483658686492) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (node (lf 8634058124478159274122) (lf 1026932871938015286) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 132507192058063) (lf 6051162634893771505672) (lf 132507192058063) (lf 132507192058063)) (node (lf 112159246352424) (lf 107763145932836) (lf 112159246352424) (lf 112159246352424)))) (node (node (node (lf 11074117765) (lf 954868679756480519) (lf 122058944790596) (lf 11074117765)) (node (lf 7449468971) (lf 116553870164008) (lf 7449468971) (lf 7449468971)) (node (lf 6107619411) (lf 1080983764853276730) (lf 6107619411) (lf 6107619411)) (node (lf 3326223) (lf 6272586616372495335436) (lf 3326223) (lf 3326223))) (node (node (lf 3288473613) (lf 7895909108658213191704) (lf 3288473613) (lf 3288473613)) (node (lf 106115691323553) (lf 116553870131244) (lf 106115691323553) (lf 106115691323553)) (node (lf 14967070935) (lf 9150539933640156676168) (lf 14967070935) (lf 14967070935)) (node (lf 3424599) (lf 127554489204756) (lf 3424599) (lf 3424599))) (node (node (lf 50031738707987) (lf 8855355973274968883224) (lf 50031738707987) (lf 50031738707987)) (node (lf 118211393167559) (lf 1026940568519524396) (lf 118211393167559) (lf 118211393167559)) (node (lf 132506789404873) (lf 8634112170965712289876) (lf 132506789404873) (lf 132506789404873)) (node (lf 9060024331) (lf 1044926383350136858) (lf 9060024331) (lf 9060024331))) (node (node (lf 123705863905425) (lf 864776894657544220) (lf 123705863905425) (lf 123705863905425)) (node (lf 130305886871693) (lf 1053959967663112246) (lf 130305886871693) (lf 130305886871693)) (node (lf 132507192107241) (lf 1044917586049024008) (lf 132507192107241) (lf 132507192107241)) (node (lf 105562176487468) (lf 127555698212902) (lf 105562176487468) (lf 105562176487468)))) (node (node (node (lf 79791760605864921497911300) (lf 963880280480464968) (lf 15571075166) (lf 79791760605864921497911300)) (node (lf 35737416605737) (lf 1035933474257109032) (lf 35737416605737) (lf 35737416605737)) (node (lf 65426780905495) (lf 1117024657037197370) (lf 65426780905495) (lf 65426780905495)) (node (lf 3244321) (lf 1044925282898968588) (lf 3244321) (lf 3244321))) (node (node (lf 14027071633) (lf 1026904284635398168) (lf 14027071633) (lf 14027071633)) (node (lf 13624729795) (lf 125351036928044) (lf 13624729795) (lf 13624729795)) (node (lf 123709958095056) (lf 9150620998433449492552) (lf 123709958095056) (lf 123709958095056)) (node (lf 3539297) (lf 7305604289999667413014) (lf 3539297) (lf 3539297))) (node (node (lf 121506840682637) (lf 8486529178191163850776) (lf 121506840682637) (lf 121506840682637)) (node (lf 1477224663142154308) (lf 1080992560946429996) (lf 1477224663142154308) (lf 1477224663142154308)) (node (lf 1630363545429098538) (lf 8634112172065223917654) (lf 1630363545429098538) (lf 1630363545429098538)) (node (lf 954846692946640920) (lf 1044926383752790048) (lf 954846692946640920) (lf 954846692946640920))) (node (node (lf 10773096719422698307588) (lf 8486403079600620503068) (lf 10773096719422698307588) (lf 10773096719422698307588)) (node (lf 7449731147) (lf 1117019159478976566) (lf 7449731147) (lf 7449731147)) (node (lf 974931) (lf 91268592222216) (lf 974931) (lf 974931)) (node (lf 128649974349835) (lf 108863060230186) (lf 128649974349835) (lf 128649974349835)))) (node (node (node (lf 1663115) (lf 1117009264881107028) (lf 1663115) (lf 1663115)) (node (lf 1507492) (lf 1035940071326973992) (lf 1507492) (lf 1507492)) (node (lf 1558295504352788506) (lf 7896161332227578953792) (lf 1558295504352788506) (lf 1558295504352788506)) (node (lf 3211569) (lf 7305793435686459179020) (lf 3211569) (lf 3211569))) (node (node (lf 47830836387863) (lf 1116976278525018136) (lf 47830836387863) (lf 47830836387863)) (node (lf 117111478853827) (lf 918844280247222316) (lf 117111478853827) (lf 117111478853827)) (node (lf 195719848542244) (lf 8265123241897275113548) (lf 195719848542244) (lf 195719848542244)) (node (lf 3162479) (lf 7305703369191469744150) (lf 3162479) (lf 3162479))) (node (node (lf 12819112095) (lf 954848888546983964) (lf 12819112095) (lf 12819112095)) (node (lf 1663051) (lf 1008911876090232886) (lf 1663051) (lf 1663051)) (node (lf 16175177933) (lf 9150612004428334268512) (lf 16175177933) (lf 16175177933)) (node (lf 954848891969896476) (lf 130852622024736) (lf 954848891969896476) (lf 954848891969896476))) (node (node (lf 126455515504774) (lf 9150611967044938924060) (lf 126455515504774) (lf 126455515504774)) (node (lf 62127843434569) (lf 954873077803057210) (lf 62127843434569) (lf 62127843434569)) (node (lf 2039992) (lf 107761266884616) (lf 2039992) (lf 2039992)) (node (lf 126452897726518) (lf 15570698288) (lf 126452897726518) (lf 126452897726518))))) (node (node (node (node (lf 872488965) (lf 126453166161978) (lf 107764890763326) (lf 872488965)) (node (lf 24741897609229) (lf 3892756520) (lf 24741897609229) (lf 24741897609229)) (node (lf 132505178546321) (lf 1035944469373550650) (lf 132505178546321) (lf 132505178546321)) (node (lf 3260681) (lf 936825693675880460) (lf 3260681) (lf 3260681))) (node (node (lf 1433739) (lf 1117019160485757030) (lf 1433739) (lf 1433739)) (node (lf 1423172670513840156) (lf 1035953265466703912) (lf 1423172670513840156) (lf 1423172670513840156)) (node (lf 53332690034767) (lf 8043699260418551283784) (lf 53332690034767) (lf 53332690034767)) (node (lf 3342667) (lf 765699900402040852) (lf 3342667) (lf 3342667))) (node (node (lf 1261025489527668744) (lf 8486367048604578218008) (lf 1261025489527668744) (lf 1261025489527668744)) (node (lf 8412670172896167501956) (lf 1035944469373550636) (lf 8412670172896167501956) (lf 8412670172896167501956)) (node (lf 131407277777063) (lf 8265123246295321624660) (lf 131407277777063) (lf 131407277777063)) (node (lf 3408249) (lf 130851950936086) (lf 3408249) (lf 3408249))) (node (node (lf 106113677910173) (lf 1116978477548273692) (lf 106113677910173) (lf 106113677910173)) (node (lf 42336231399437) (lf 1117004865827602486) (lf 42336231399437) (lf 42336231399437)) (node (lf 131407411994831) (lf 7453115184498247565320) (lf 131407411994831) (lf 131407411994831)) (node (lf 123154362794024) (lf 15570599972) (lf 123154362794024) (lf 123154362794024)))) (node (node (node (lf 1105927) (lf 981890280943468608) (lf 111063962566726) (lf 1105927)) (node (lf 11879702695) (lf 125351036928040) (lf 11879702695) (lf 11879702695)) (node (lf 1744981) (lf 1053965465221333050) (lf 1744981) (lf 1744981)) (node (lf 3277077) (lf 7674539165976971395084) (lf 3277077) (lf 3277077))) (node (node (lf 5435957257) (lf 8855139800492854706200) (lf 5435957257) (lf 5435957257)) (node (lf 106115624272032) (lf 125351036895276) (lf 106115624272032) (lf 106115624272032)) (node (lf 14967038159) (lf 8486484168583169130568) (lf 14967038159) (lf 14967038159)) (node (lf 3359067) (lf 127555160375316) (lf 3359067) (lf 3359067))) (node (node (lf 981871590655615114) (lf 8855392002071987912728) (lf 981871590655615114) (lf 981871590655615114)) (node (lf 127008023044291) (lf 1117012562409111596) (lf 127008023044291) (lf 127008023044291)) (node (lf 136904835899593) (lf 9150639019429028773972) (lf 136904835899593) (lf 136904835899593)) (node (lf 123154362793995) (lf 1044942876024799258) (lf 123154362793995) (lf 123154362793995))) (node (node (lf 8264866511433774596240) (lf 981870486714007580) (lf 8264866511433774596240) (lf 8264866511433774596240)) (node (lf 121510062301325) (lf 1053962166686400566) (lf 121510062301325) (lf 121510062301325)) (node (lf 132507192074417) (lf 6125039683181291503624) (lf 132507192074417) (lf 132507192074417)) (node (lf 112159514787884) (lf 111061815083046) (lf 112159514787884) (lf 112159514787884)))) (node (node (node (lf 7379382255801213173892) (lf 1035937874518523976) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 62125695639569) (lf 954873077803057192) (lf 62125695639569) (lf 62125695639569)) (node (lf 14899929286) (lf 8043681241621995257920) (lf 14899929286) (lf 14899929286)) (node (lf 3227941) (lf 93467883945996) (lf 3227941) (lf 3227941))) (node (node (lf 1812111379) (lf 1116976278524985368) (lf 1812111379) (lf 1812111379)) (node (lf 55530505150531) (lf 136347495383084) (lf 55530505150531) (lf 55530505150531)) (node (lf 123709823778976) (lf 8043735291414593568844) (lf 123709823778976) (lf 123709823778976)) (node (lf 3457381) (lf 8191075027137100775446) (lf 3457381) (lf 3457381))) (node (node (lf 120956816408716) (lf 8634112137980363456536) (lf 120956816408716) (lf 120956816408716)) (node (lf 128106595147973) (lf 109955995090998) (lf 128106595147973) (lf 128106595147973)) (node (lf 131407546245291) (lf 9150666042126304673878) (lf 131407546245291) (lf 131407546245291)) (node (lf 1008889888475185176) (lf 1044931881311010848) (lf 1008889888475185176) (lf 1008889888475185176))) (node (node (lf 15369281669) (lf 8855355975473992138780) (lf 15369281669) (lf 15369281669)) (node (lf 14027448523) (lf 900825483422728250) (lf 14027448523) (lf 14027448523)) (node (lf 8121147479) (lf 828759097586614280) (lf 8121147479) (lf 8121147479)) (node (lf 136348502523948) (lf 891813893100847152) (lf 136348502523948) (lf 136348502523948)))) (node (node (node (lf 81000833945388945089052676) (lf 1035945571099918422) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 1396180759832092694) (lf 981901273039798312) (lf 1396180759832092694) (lf 1396180759832092694)) (node (lf 999920078253801626) (lf 9150539929242110165056) (lf 999920078253801626) (lf 999920078253801626)) (node (lf 3522871) (lf 114358605185036) (lf 3522871) (lf 3522871))) (node (node (lf 84022336846697872777953286) (lf 1026904284635512856) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 125908377182403) (lf 1008916274136809516) (lf 125908377182403) (lf 125908377182403)) (node (lf 130307766132901) (lf 8486511192379956658252) (lf 130307766132901) (lf 130307766132901)) (node (lf 3342703) (lf 936849887629803542) (lf 3342703) (lf 3342703))) (node (node (lf 14966579355) (lf 1035913683047612444) (lf 14966579355) (lf 14966579355)) (node (lf 99740291179273090748661770) (lf 954873077803057206) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 62129856929895) (lf 8634112179761805312100) (lf 62129856929895) (lf 62129856929895)) (node (lf 1026906486007955484) (lf 91270471270436) (lf 1026906486007955484) (lf 1026906486007955484))) (node (node (lf 26940786663433) (lf 9150638988642703196188) (lf 26940786663433) (lf 26940786663433)) (node (lf 62128917192781) (lf 1035937872303685690) (lf 62128917192781) (lf 62128917192781)) (node (lf 1949918) (lf 7674755336560062316552) (lf 1949918) (lf 1949918)) (node (lf 128652189450294) (lf 936856486981271620) (lf 128652189450294) (lf 128652189450294)))))))
set_option maxRecDepth 524288 in
private def p26933 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x10402a413980d604e20f7c04503dd02060348080865f011c197407d80d201f21bfc06f06fd0cb6023832c8663011c19841f1808a07c2080c0430201040e021810281ff010c07f437d80de0df203fc06900fd1bee1ff83a28def41844e746e98e461c4a36ec7230dd11ade39186b68cfb1c8c33e466b8e4619aa36ac7230db91a8639786a08c1b1c6c306465f8e36197a31ec71b0c7918b6395862c8c0f1cac30346898e561bda337c6890cdd193e344864e8da71b5436946c78daa1b1a35dc6d50d751ac636a86b08deb1c2437a46eb8e121baa351c7090d451a6638486988dbf1c2436f46818e621a02377c7310ddd1b9639886e48d0b1a1437f46cb8d0a1b2a364c6c90df9198636486608cb31bec32c46118e5a1842305c72d0c151976396865c8bb71c642ed470f8e2e176a341c7150bb51a0638785da853f1a0c14f46118d020a7a007c611001d1836306800e8c17182c00746078c0e003a331c0bb0082198a896c04102c602f408a81ff0042051c331512b818e00c402e443d80ea10f2843c0d7210d0e3e03b838e811f01c4047408b80e2022a1c8c07707210e5603b839483eb01340fa41f7809a07da109c0750425083e03a820e842b01d410a4345809e0d12082c04b0209042e025810a80bf012402f406580920192044c0710111021e0388086811b01c4046410980960422083c04b020d01860248060827b01cc09e414180e605021a3c04f068d0d2602783488687013c1a1508f85ae423a841c03321054226069908883f301340fc5129849e43ba893c657032d44962bc85faa197012c0ba81230209198e86580548c7702f431d8662a24702f43315121878241f2846c4d321190d2e027834aa23f1644302469f8d0a1a7a88ec069016e0894014807ca237037408780fea23305d405751178676118a837c07520dd4456024803300c118ce29b8060812318cc048511381b244461f180ae8c7f1bec31f50e38d1a186234dc68f0e5a1a6a1c9c0770725435604890e30201002e13c800a872f43541cb50e9803e020286ac017015d432686480908c6f18dc04846758082044c080462d8c5a0242132c67504c91c4639787110bb5199e2e482708c9301040fe802300a9188608980bb03fe08b4005c0410c421b2433381ef0016001486a46218082188432490e8a21f1724137510d8c8a194286dc00f0122436c30546738d9219ca885c5bf21011a563428694a21316fc138462f8c5e0242352c091080a1a9431651078486172a31dc63b01d1432e8658196a20b1874313420d85220832881c437093a11ca0f9c04d03e544066b2837b1a0943fe036820ca1fb19cc364862a8c1301c40658608a1f706e426f466d8e1219b287cc283120143de21890bc8c2b185435841f3847e07ca87ac42d09951b0639786c08e431c8c39046358c6a0242355c72f0d5543ce1ff8c10a1e306cc160463b8c761cb430d50ef87ca02ba876c04b03020412865c6570c3b1c6c30e4663808a07fc33146938226065a331c02100a9189639686248c1f176c86586d88c1300dc04340078cc6199c304860f0c321a4c00346318c620242003c00700ad43ae048832f0c621a4638d869095532aa41058a44a1d3015400180fea11300cc84450e780fa439613186250e5a19da323c6470121191638d8644a1c7191438d86308c8f18cc32380fe800f001c19746418e561902870c043004602ec0898055218f02448638618a1bf01340f950d3a1a6198a86ec72b0cc50176024805c8d1b1cac34650db8e5a18ba86cc0c10ca5432686486348ca7065c04890c70ca504fe039813ea1af025c13550d581fe015432090d38e561862868c197219f03a432a90cd8e5a18ea865c7310e1d43260f7860f0ccd1bc639786f0a18f1cac3164707809a092c0f940638092018a309c6130e0d050e0398142a18b165430050c38802426233fc3010926112230bc6170cfd430607c81e71dd942fe29c85f2a17b110c2f7c6b10bde185630a8726a177063c26550b98bba17aa85bc5e3064e116285ac4cb085e1b443568442a16709745a646798e6219e2858c495089542be24485faa15b03e413f47138e26176a855c4190b9d1ab639186aca153035c161464d8c2a1932853c0531b651afe39886bea14b14d42f950a381aa09aa850c5410be5427e22c909d8d521ad639886b484cf09a413380aea137179c07c845a887b091c10742f1886210f4178800f0d161cac30343c78ae612241c483c6a13317ac264842d8e421c8c36844238846026c2165097885e1102108c075048e084284ac48f038206fc0bb82bca0ff0b5c83f509380ee0f9c16b83968ceb198c3958674a123026c05581bea117118c84546478df6191a847c04f07ce0d0a846c3e3211705e426141c7812a028c0e141c1838e025c0e0508980920da4030508789a642161f1842aa10701240688060a103035415c82708d4b1cac352507f80ee0f9c1c7507d89aa17ea83dc4cf0bf541e60bc81bf09a217ea83ac07705aa41d283bc3e1009e0d741698344a0eb0ea41ef838ea0e7077c00d5071892e17ea837c249042515661bd85588bdb17b427b906d8e3e1b6e39786daa0d7123c2fd506986f611da833c40b083a02ba832c5df0bdd418e2f085eea0c30a6c14e8af2939f273c14c899ca0bf096c2da41f9848a07e282ec1e70405416e1fd84011a05) (q (ReplayFast.packedGroup 6 0x1b043698821030e0ad42668e8300ee01c42fc8497091648843df87c70fb210c48348441051a39d2403c80710960a44711480d8f661dc614290250246027c14a87e521be1dc40ae881520c648ac38f8811101948ae0388073092a057a0aec07100e60572408c6ab00ee01c403990630e4e1b4c8f08811086211040ac815f030e0ad424b84cd10120e6c1d08e751c5a09e472d51e180e201cc8f04771853a1dc270ac4851c291b26246844a87af0f5c31ac58b0d9218d2708ce9b02923842711c07100e6388c425522981f23a7e0728e869c8f074c7244e1580ee01cc255847e900f01d44038e150292053474f4e15900e01c403a8e15028e391a913c1331c6d057624881b302b9489626592238936180a910c07700ea15aa90fc37b0aa947ce1bd8470a15b127478d509d8bce42b2812c7e1104d3c9e2f380f901ca116c84e84428fc30a543f04f258862110a76ac4e304160dec2ad4e8380e201cc0af4e239e4a09e47418ed502a2388a792c07100e63c8c74681511c693a3e0e991d69c6f079c79b480780e201d40398e371e4a05447474123900e048c14b82950ed93a8e8f985ea8ad301dc03a85689c93138c27b4e178e4217c2425c07100e6385c4254e398542180a70bce171d460534724484b9c723c9a420c5e104fe17ac394c6170e5120d684182c28e2b12bc26c4123900e02740828123106a1c5404e8105013e01c403982ab0356056238ac71503560afa41ac07100e617e40af471580ee01d403985fb092e122c2b58293106a2104425837b1fb21c54812412380e201cc0918158904301c40398158900f201c3b8807100e60564865807100e6057c2fc849709162024408807700ea15ac410837b201938fe0a881471c7d486e04f809304dd3a4679c8e7102923d9a403c8071d2148662c885ce9d2301c40399216900f027408281230216027c14182ab100e486c0c892189c733a440a88e389c2f051c0a48e16a43701c490d8eab243b0534728521b80e63cba90cd1591029485e7608f39029a39c290ac0390115484e5418a6d05ca297a908c06d045618d2907c0d90851483602281c90c0d457e169915ea41707f40e481d69ceb0e6c1d08e74a41305dc057520781aa05e40575205a0020d54808520387de0d22900c23d041d47fe019805ea3fb41647e48515208d47ee27185eca3f313ec8fbd06d0bd547b602591eca3eb138c27c4e19873a0e6c70c51f38b6644ce30987249da744cc76981111e3e154477a4ed39d76154476951f18ada15cc1c751ef8d3e003a8f6c04f08c947ae1f785fea3d30d54786413981be044409c51e784820aaa8f2c075048e02ba8f1d09320fe15cc2b351e18916057a8efc4b7028547762578460a21b182c30d50d58086435209cc16b0272443408051db82f6042a8ecc3ed069147361f391cc84e7032c045426d84e6026413651d789c213da8eac42f0885474e37286d8a3a3123422451cf8ade17ea8e6c2d70689472e36a86f2863f15d42e94315862a005418f51c9819a022a8e3c2d5062d471614385f6a3870a0c2fb51c1890e112a8dfc6ab0db613d42ec8440a37b14f428251bb850609da8dcc30d089d46de183844ca36b106c26f51b389120e2423d51b1885a17aa8d7c71f0bd546b62be85fe8b37123c87441b18b3602ba0d0c1b1034202ba8d5c72120c546a612785aaa34f16ac8d2c24f0c05468e1f284d6903b01bc036919a8fa71f4c14a881ca34317ac8cfc7210de50e961ff83a4a207440c361919d8e4217aa8cdc4e30ab5466615383eb0b55465e2188476a32b01c406480aea327122424051918a321bac3414197832e195403e518f807202228c6c6250d1d438e19790e300ad44460bc80d72221462e2488160a3133fb48c3c3511fd1461612082b30ccd460e12185c107ca16aa8c0c4ab027d45fe0bd813ca2fb05bc13c80fea2f71214254847aa2f302e401583a1010145de2b8856aa2eb09bc0568426a2e717041385171a25605628b7c497011545b625784d6a2d71a541965169877e055c044516782ae17ea8b2c6e90d8611c28b1c5990bfd434e0e4864921a607ba333c0d90ccd45861f6834aa2bf0d7c1a2515d80960604057515b89a607128acc4af0c05455e0c18104a2ab15cc2b551538ae641c28a8c5a30bfd15a62c88568a29f090c2df826ea29b0efc2fd5119809644622e3c5c70bf5452e0c282aaa293124c2fd50618aee17ea328c13920c219428a3c241030a444a8a2c03104820344304826f0116450e2bb9070a2830b1c19651298302012c89446558c4a1952366c6bf0d9a132289fc493089544f61f08342a27744dc38b513987c2109238bc0c90e2d44de2e185faa19f433c0cc513585a60d2a899cecd02223c5a898c61d00ad44be155824f0bfd4486163832ea237106c2e950e98ae617ea873c57920e14386280831a8d771aec38750958d7e11c2314c1630c5219640cb82ad0555418631e80e89e87058c0a380210cc5273e16983188e6303341de808a8e5f035c0df472d891e070a395c2ab049e1c8e25785fe887708b40fd80b70052089421d471b81ae109238cc2e308811c5e2159121084d1c561488f42887701a487342f188760bc2003c047000d1c4e0b290e0841b01b41064709892e425237fc165223518ce02486328ceb059433a462182ca188237ec06921d1015e020805680ab) (ReplayFast.packedGroup 6 0x1346eb804b1b661cdc2fe90270e82227c31a85f102ca43d239bc04d0092375c0e4804b1b6600fc6f8860102de09e411c85bf1bc207ec39b90c89b270d347b980a70146411407e8d93098518d602680491bae00fc7069027047618d26c9c4870bf536466c98da71b2205246d24d939b2636540a68db89b2705440a38d929ee7005c008857709fa0c627b5ced91bd100362f3842f24621112002c00d000a438a450c5770ae6228207ac5750a0903c607a80f121b53b661a983551ff5227614285f4804b0ca47d491c5004a0fcc05280a3012a013c0258049038a22743a3878d0f2a381492683730a823b747b982710f5209e47ae85af1ed617f47bb489d8146471404a81c5113a3ea402585f31ef61d549238ed89ef7029404a804b0a8214e41388f7b1c0a07fc77c81131eb93dee04a80a504e201343a992431ef61d9244ecfa9238a02940518095009a01246eb85f70be60a140e28dc5248e150429c82711bc2490c924889d24993ea68e280250bee0a140518095038a0134025804924ae36cc6eb8dc524aa3ea292bc04f009a0d4c92b8fbd1f533ea48529242a08b013c0248e0906a6411292bc04f00960d4c78781131edd3ea63af84010ec93dee12e8faa9bab013c02680491baa3dec1008fa8913b227412e8846804b17dc1438024a0a707ec0fe8de0a04f013c0248e0d0a2a37ea07dc04f00963c6482082790a2a409c2fe9052804b0ca40129257009a496407d8fc31f921d4c0268747014a199c7d582570e9103ee3a380a5012a490c0ff90a504e23fdc07d8ff2a4b31d2c027804d009601246d98e031bae09e49218df101f617f4295525781460ca478dc095038a012c0248f1b1b66371492ac10f1b553c6e0518095038a012c78d8113022a3a1a78dc04b1db33b740888eaa9c0b013402580491bae3bb40898f5486530a142fb40fd809e012c23140fb814e02548528539085500962fb8285009e41140268fc700963c6c8278e052212029401f92550e6e1e3407e80fb1db217fc2f991730a720d947fa87a5206e08b405e81eb06560ca401290da9db3013c8228e051db242943ca83270f4949560ff90570cce3fd2929c7f3111a079c3cf52438e8e490c3a5510980923822702c04d1f8e012c02784650f3617dc3018e0524a617cc2ff80a5012a07fc8848ff4a4a7012c027846505661e6c928c1ff1fe938162f985ff0096013c23280491c0a48b429c879b10fe079c3f74ed9814e0254215904e9b63043c6d84ea19d423a1608981151d093a8675081111db1493e0538095085615dc2124709812a029c21584250b921c2489b5249a492079c926c79f032a1e42925c1fb1bc549263f981950fcd3a2608981151d11491e42d8755032a20aa922c04f009a1654295524383ce1d8a920c3b90bf548fe2fd8495092e0c5a8b9c0a5012a45ca7c9cf931b8d48f624585faa4771d8c3aa83270eb548e63a3879b01f21e3291bc04d0092374c7d382011ef13e260ff81fd1f1148d60ff8746a467013c0268528a16f178c35d90b6a45b029c04a922c800f001c0f8521f891605828f2c1c9047607c2898c40522621a9a02fc031018e017a8e3c3ef06893e4e7af81ff1ead3cd616a838e97ab03240aa808680c3031c03046ad8bc21ab45b84b8b85322b72356c5e1052e1ab424889b28d5b0a5c1498f93052a2ee4257872322b217742f086ad15e6093c1548bd51002169c8e346ad8bc22e742f08bb922b20a4c3648bad052e3e4c391824f095e17742eb85d51e6a1bcc35684d902ee479438c8b8aa3cb135c8f690669f27213c0ae87849e6b1c8c2be8f35243e3e4a8e3c48f055602bc7e5c1bb082e136a7d7c0d709b13e4e5ea859d17b12ee62ef85e117713e3e0d0881a8d8b1bd43624f358e4615f45ea8bc10b3a45ec5ec83770aa93b9e0258049037204a2739c71f0db613d272cc6010b6e17ca729c5950bfd208e173881f89c613d240dc49109b520260bb91e48fcb0b9c8df47b38bf2056a3d7c5070a0a00ec8e3478f8afe13a42aa473b85f20c2c00d46d58072023a319c6e30cde080a1ebc6d50e0908860f38fb680cf1ebc033877110461ecc04f809300e201d43c7826f04b2398c1108fca80cf1dc43d787b300ce01c403a8fd3044239ca033c7710f5e1ecc3f28123013e024c038801321be1e3c40481e503ce207c319852f103607840e98dcd1ca602cc77380731e6a01dc7c7881f0b5a1cec033816b0b2a0f5c7c948098f6601dc038801300ea3e8472c8fb10436087c7d38f790b8a17240f0850107963ecc7d7839b101148c635486b508b548860dc82be8fc303948ea47af8f5e48843f0522f8a661412785c1d309f538be2d585fe9c573c2c717839b1c553c2e1ce839f1e1548b62de842aa4431dc42fb502583720b0a73ac40f09bd388e24d857d0c0915a62b7856890970ba427a482185d2205638788118d621102406c5750bf51f6617484408f5f0a543d747cb8e3e17c23e3c59d0ad91f0e2be87bf854218023d7c7710f5e1f643e188150bc205743e587bf0862204424587c68f7f01dc03880730bd61c7c39386ab0da620842208187099a057c24b87bf07420e6c73647d980e201cc40682970fb1203624a88148fb3057c3b64771850a40943b8880d0fb2205614b876c902301dc039843109021f1a3ecc7af0bc2057491587cb0f8617ac38f87270d56))) (q (q (ReplayFast.packedGroup 6 0x440448317028a131a040c04f0102411a1d4c01700220ea483a91c1062d020631480dd022202f4010834d009e3ddc0ff91230c32186c3208625219a19740768f9b1cf6072400b8011010208941cc81d909e60c62040c04f01023d0410d873d087a3e0a076c695087e03b23e0c0a7012a00448b4913a8e7b013c0258ee91f2a03748be400b809e411c16e8433009e399439a804f069a029c05280952312002c26a84511cfa48c42e184270af215cc109873d0f9a1f04173902a8e7b013c39e8e7a9daf0a147d44e7da0fa002e39a834d249e39f415a804f069a029c05180950bf641f42128497037e04348c480bd009e01340258f0f1f7a408c0ff822d001539f61a680a7012a41f439684248e6b1cd4052908110dd39de816835520851cd60278735208e0ae4052910b0cce0d34053804f002e00447bb8e65062e0c648e08501071e3e6c2b281fd0f4e1e5c3ce837b207d3996815835520811cd615c872d8bf619260518095092e1cb216ec433009e0b747b187351eb61924027804b1db601347a880a5012a09ac14182b30e9609e47b4473588660b74027804d1ea207fc3248049009604a43a344c7887e03aa16ec2dd001210cc2638737022a02ec010862901ba05948674009898a0022314c04f00963c3a16ec2dd009e410220ac495062d0fd6891822d218d0b7616e81650096013c0b48f1102c63b5c2198737022a01241fa907b099e131c094923102c21d0a1fac04b009e0d340538095084a493c2158f1307ea44da16ec4330e6e045405d8021069a029c0518095009e1054212842b07323ddc8228fef0926125c24483b9027e0e2439a87770c520b7473b862700fe39f42e48e6503fe1daa73bc11501760084027804b007e187402a91231cee3c4c2e48ef69cef191406e86ff03c61832314c0a50146013c0258e771e0e3cec03f80dd0c52189c80e864522f93fbe1cc804f226e171c08a80211cfa3fbc03f9105224541160538095069a493c8a68424882b10cc39b92490cae492c30e804f009a3ef408a9123208a029404a804f082a0ef41379188a49710cc39b8115009601248c584c702521d0a924c4c508661cdc08a80bb0332131e39b84c702a2013c73d44c7828a025400880868013131c004407f82a202d403f508b802e0044246908aa48f167429650818b8a4202918c3c1208946e689985b09faf41c40df4fa9814e02542e18fa89e8308940404bd597aa17ea764c5bf1bfd38f61a890008e6f1cdc1a68017002238f4247848d062e3b2230ac615088138f671e8737069a029c04a842507723b2602780491b563b241a88ec68e7b086c7eb400387b200fc0b884550e7a02f40ff822d0c5a435430c800300a91cde0248dab1c7a0d3439b835121923b1a71ec04f1c7a3d047644db9809e36e48038353202136968718da4a1eb0d4481c50e386a64142870c0a5012a443c81c50c98bf63656053809507763654213400b82de002a845c48f062d19de32e8676a08b00448e450278b3a18026ffc0a5012a09c26d0cdff073e36827fdc01700220c6c2bc83169f53109c2bc854c9ef70c9c07e887a9ee70d441a9834d014e0254026903920663eec21585c91ee6461a7bbc04f009a3ef27b9c1ff0f3d3d061a98ece9e5717ac726c6810e3938f60248daa9bb3061c0944db9809237b26dad24b1bb1369e285854c97ab029404a85c504dd228627084f4913340cc916903a910f221c0fe82011f8617247d548879efe3e740ff85c91f1521d61a680a7012a4144922842a90df013c8234761a49e17ea3a0c3511ffd1a5600b801121c10c367c492368013013c1868009200d0e261c48f2b029a39321c4c151028e38f2004c009014e028c34a904509860d3420083f9061a013c823835520561d8424480250e820e242fd4741814e028c26184890e811d86027804d1f7a005c00883190a023e6c0fe87968e8317ec2bc857510dd00260048695061a013c025874102223c3a3a0c30d0e6f013c764471382263a1a324c04f00963b6c0888ea6871315dc45088a31132138c73985f080131a541aa830d07f2100c1a6804f002e0044004864907120c6c8154649814e013c0258049208a04a48e0908a87130e241aa804f20550e26027904708a614041c443f589121d021c4c04f009a012c02480111e1e3ef476481291f36008406e86490c32186c3208625020245f40b590231e820ad45ea81c71cf6051403f400988a60d5418683f508061004012804f0ece17c438f87250e4e1b6c37586d309960e243b09047001240aa33ac49323710e263b283890ec6165411943898bba138428d84f903fa1d1a119c04f009a14b2081c3890ac90026025804f1e1e05940268fbd0a023e6c0fe86490c32190433a8103001209e43899023046610f47eb4695861a10ce024804f1bf50c361fa8401004a0d4c1a78737114617c438f87270d561b4c6d3830d10ea425c2238441099610d42198431110e36d408786950ec936d6440804b009212dc6da4695821a0d340b281010c961a54198850f0a950c366d3802508021cdc1fc886f069e0d4c1a680491bee0c342a64da786a636960248e0a8e6f0d4c02487371c15365600b80110aee15d418c4737869e0d4c02487371bed364e167837c8e83028c838813e8e6f005c008834d1b260c6c280852f06a60fd42018401004a01248228dcf0092) (ReplayFast.packedGroup 6 0x204005834d009a012c024800100420d441a9811100d6000c6d28fc32066422c01f8129094e3fcc05e912303fe08b430c861b0c82437486680ed1f3a434c0e481f105ba03ec827403f869a01ac005800106a60d4400190332116369439b8081014a137c01f84031fe500fe0268fc3022248d2001c06b0e6e0004088800b009601240018129012203ac01f84af0eb500fe39b80010222002c024804b000604a43998351009a00fc19281551f7643847b69187017605941fa4155801601ac39b800102220124025800302520244075834d1b2a41ea07fc151028e3902075c34d00160d4481b8d9501d5024624d845523da1d6a001c09100d6134c8f68737000204440058351009a3eec81b90e10006461a048c06b09aa0d34864406b8e6e0004088800b010201ac048849b08aa47b4004875a8123002c035834d00020d4439b811106a6008406e808101460254026804b009200943b38129012236947e1903302aa070c07f814517aa18ec7f94155809a3f0c15c8ff303fe1eaa07fc0a3012a005c00881c30c921052048c025069a0d440538095084a493c2fd804d0c920ee415a8fbb203e09e4401406b869a002c00080a7012a01ac212842b01223dcc1dc913700160244000835310ea3dec4464091869a029c04a806b084a0e6400580010e6e04441a9804d007e17c439386d3012243d47e483a90202413474083d5059e07a42664091814e02541a6806b085616b439b80010222002c1a98351009a172404891871f762264891822d07b6145430c86890b15024600580010be21c9c369834d014e0254035842508561cdc08883530772112c026804b00921a5444387470252061c266406b81fa002c000835306a240cc0268fc31b4a0d3405380a300d6115422b904f0bd6130c39391c10da61a547ce81fd09921e7a035c7370002044400583530096012443d875b0be204a439381870da61332004c28711050006005804b00920c6c000812900120c94034c0fd0eb5002618d80490e6e012c00081290e6637140268dd70102002c1a6806904f237c4004806b1c150026024804b02523714005834d1c060d3c0048df70ebe422c26f406b82ca01340248dd701ba029c04a803f230a378411680c10122435432c8455221201ac215922d0b5a18d2035c0a3009213140cc8145028e46046dd40698e66059402480dd014a025401f80690c8e030c0608e031bc2443c7054069809a01246eb822d047208ec6f08df11c1a0acc8b98ec91b49000618d808100161cdc1a6804906463694701834f079e37dc18c8155211601ac1fe800102de0f646f8400181ba012401f80ff0c8e190c034806f000243346d18e01076a131a1fec049014a03142018de087b301ac1a6804900160c8c701834f1bee0554845831b079e028c3a58739035a188c26b91811bc217f46dd816b07f901ae1a6804900160c8c701834f1bee055484583cf009a375c05182791be2135c2fe83d9230236ec035862302d60ff46f04623869a012400583231c060d3c6fb8155211602046d284a7814a100e84085fa87fb012470680c50b5e18d21ecc31b00920c8c701800b009a375c13c8df102aa0d341a78df72116135c25785fd009e06b4296923a82ab020400583230e6e037418d80491c060f3c1ec834f1bee02940518155055637c218cc04d0092375c052822d047637848858e0c82ab0124051809507b2070c0aa804d1bae00fc11c827902de0c64323840307fa1cb4434415580d201ac6d181551b750f6602680491bae00fc15c82b51bc237c411680c504f205bc39c864686470c6c040800b0e6e0d341ec84a705060c8a253c00b012a1cdc18d83d9069a029c21286490ec110ce369868687b3037405180950092004426284d323da38240b883d908aa0b743ad864b035a1b2c3bc84a708d204fc6dd814d08da368c70083af01110c6e024808100161cdc1a680a3012a04340878dc5063637dc1a78e031c1610cc0e281bd09aa134c22891ed1c12115443882e305ce219c873887c88670c8c76b907c8647029c0518095084a493c7eb431b80921cdc0878dc5021a0d340518095002e004418d81bf247e0c661a685f906310c6e1a6908b0bf60c662258ffa81031cdc0248081063204446f6431980963c02186d241084907a6013806901ba059403f80b50c4e188c322860d0c5a07a407f4081809202046f641019b2a029c04a83bd084a03ae84585fa8103405c04080bb017a02cc0058353069a03ac7f08e630f823d62075c0810166002c1a8834d014e02546dc85c9084e39c41de9000810336e4005835120021cdc010808100aa0d3400b80111b2a405c075830d0a02490418c40eb9b2a029c04a85c92482109a040d0171b720204075804b1e020124005834d009604ac38484d323da405422a875a81d71864320861b0e6e0084005834d009a012c024803f024e1ccc0808f671e023ed41d486ff02ca037480683d5059e03aa080c0490e6e012c09387330c32190430d800b06a60084026803f1eca3bfc7d986ff02ca03740808323064a03ae075860a85bb05c422a810081d707a431640819c7a002e027900705ba10cc02787351fda0d340058737086600840278017002218a408880dd010221bc7bb81ff2246186c866865d01da3e6c0e480eb063613cc0ed40eb812a004421f80eb028a021a263c095002e)) (q (ReplayFast.packedGroup 6 0x455c22f52838a9a405a940c0010f7949fe26b84df0966068293ec2d3068d49ee2718554a4f3106c1b95277886210bc6a35275885e2a2a939c0f91e01499e1749266a4e312bc729526f835a1c5232ec57f0cb949b60d9849109bd104e21791cb082549ae24885faa4d3183c8eb526785ce329a932c4b30c09498e2178810962f10c458b5261886210dc68e525f90a20a643ef525d80021ef414c87cca4b715fc10e5259882e1024057525780f205823c7d0dd0f1d495613382c288eb15543628474a49f178491f524d89361812925c2fb089d492601d81e0a47f138c783523b89360ddc23852358e6e0202918c5951ca617348a385ca8aaf1afc7fd4223897e17fa10ec2230e061b6c3788e49043a155a916c1d3242348442f8406b845601aa90ec41f0ba148468368e488827179c07c841308e5482e371866f20b9425684a86d8a40b1b0423951f1810a03b28efc3ed0bfd0e5e03b8396a39704c40ad43d783a639241eb8222a38f138438844f784ba16ca111c4e30b66086411184f70aad46f60888ef88aaf138c2ab51a181f2014c08e84cd0daf193c36b519d87ae16d23f2c0cf02c11bf63f286fca32f13a42f2857f2313079c28c518787e2180a717c4c31c5d1ade180845088271adc22d4407880e104a8c0c6c50aa90cde19b85aaa2fb074c89d517381f22caa8b7cba7127a03e468b5169893a132a8a6cae903a6294289dc2e901021cdc27d481185d22042899c1e71f5540be88584c89cf30b8c819902f073a39e286ac3ff21a944c62ef8ab8a207177c88151238156109230ac42f0c29443e1939046a21715f480f510984ba0fd2883d19d0d863f82882c70b099143d606b81c5015610a2871c299149514fe29f85f286670ccc16c50e1a26616d2366c6cd08e143761f48392a1ab09642da50d387fe09641fa470b8da61c2a867c3ff07f2319a866c3ff07f232d271cc49b1c71432621b849d2135431e24d8e62a127096c2d9508b86161422380c6e50e01420612d825914a5413e1719096a08b15d48de503f849a437a81bc1cb0c1a19c487f46078c0e1a2c179502d86761492811d22308e536962ba8da4a03f126c2ff501d88620b8c1fc837b0882406e1d186a38d461aba2f7c5e10bde0202807c3f921313fee21884729fdf056c0af80c901153f86218906898df317c1718c6e8c2b18542f84fd79c9a42e25d4c5e10bba2ea23aac0010ea93f4e1c98ef787d23bda7d9c4e90afe155a7d4c17702b53e5604d84c2835306a40b080c702513e0e056809b04dd1e3e84983930f1e119a7bdc15b02be03240e24f77849218025d8c5df0bc22ec22acc57d0de21562228c49508a13dce0d782c09ed314a42938f6587de0d0a396c5790e59197e32f85ea872b0b541ca46b78d6e1b0a7b1c10508cd3d6e2bb91489eb30fe42644f518aea14bc2824b17886e2c5a7a1d1f7103d2046408881e9e8310bc79dc2e71046204640886e09e5f10bc6a44f2788622ce2789d0df0a593c4617491be9e0f074c2f64eff8836174277bc3eb0bfd385e70b86e09dd31b9438e4edb89c217742f64ed78642145a764d1070ba539f605481bc9cef1acc327811e9ce703e4359864f0231399619d845e9cc717fc2be85549c8300dc04745f58bea14d42a08cca9c7b03340444e178d62111a6dcc2a10c09369629785068ce70f7c3394d9587be0e425eac2e90201226616b83e70721221e1b5803506e521d6218842f1a8521be218873c90cb000442d4861a362132a415c493061e113a40dc00110c91f36000882a8f830004430478f815604123b9c4010b61104e20980ae8ec30fcc2d8473d89d21ce62ee8f2a888b111439bc6b10dc11cd609991968e6717748d0878e8e5b0c0c917470981ae10aa2adc55b1c2e1bca37fc6f10dfb1c0c2d846cb81b209c234ac8b10d1348146f6468781ca43da339c3eb0b9d19a619d83a8876b0ed40964665899a10b621685f08cbf10b4266465d864e145a32cc6e90de6156a325c52d0a4e14e41a14647882214f4181836e89ef472c27b464585ce47e2321c0010ee519062ef919c8c7702fc8984635830a477a18dc3f3063518a60148f408c4f43d482346258046482a311c42f1e4d186e06c910e841b04547a141e9846a083203fc3cd03d1009e013807e8c3302cc37e458b8ae21592030c03100c10916122820e898f0ffc26444a78366206a22bc5310be508fe11f81f6882b074c10291d70db619a2201c5710a0d0ff68f8856687eb16d489985f0800b02f400243d98572428a1dac12f020d001e066808c800b001400343a9896e117a1bec4b708f90c96807901b0aa23f4a07fc0ff243a3cba191c95b126e0ba449f431b86a639da18cc0d104e10c3670590e3208d0b7617482e714b908e669d82e91a1d07be169913c83d30b241cd837c83b314748e341998ae60e1c2b24197839207bc0ed816f8cba19920aac06500c6026c00a83428203177427080fb9ce617aa005c095002245bc0434001814e0254025834d0016000407d835106a63c3478c8d95061a00040058737069a012c07d83511e1a01241a98f19020238c40aa81291dba054408a918b0e8505561a680fb00960d4c78c83511e1a365483e40fb809601246d940ed892e0582075c6270cbe0762048c57920d50206218844080d743fc3399210807f02d40cb4003877e44da000c73701ba) (ReplayFast.packedGroup 6 0x494c13e82a10bb20af412985b28bb31a6444685dd0bd61c94375857d0e3e494c28c871d0cf21fcc13e82810bb21b0435c82830ebd1ae615087f301f221ec301849b096e2214239828d10251a6634c8233111a17742f5871d0cf21fcc92987bf04f91a66449901f00491a1616d836c8c530c1c91745238a464a72288c56f1ccd133e2478e748843158c83740b7816e18a220bc4851b610f2e243844e81e3010c07843c9879617e41e44359890a4b020dbc359120206dc26f84dd090a1234248849b095e2efc5d589b1176e10dc07284430d521afc239813316dd0de68d285fe86b34b5c48083591736103c5c48379176e105c204810d0ffe1fec96386010c0612d405785a917a60d245168065064e014c6fd437986b22e6c24781b70e290d661f987ff25a20d648ac84af0e46093c2678b8906f22f642d5842117b617cc28e845e88431c8c2be85b10e061c1435587210bd61b242eb871917550de63ff92d106b245643fd84210df10d669688bb706f2106c5c483590b7a16545e98349221d0de61bc8bd907e615f434292db17b614445e991b9217114462d485108d0b4b441cc8901021a109c04b80d3020e06dc38989008a234b443ff87fb083a419c25a86f90c05133e20e841b22b212bc5bc435986f21c8c5db81b71202133c5ed85df06b212d426c8485091a12445df8bab0d0e26c21accb89036e24049688723176e133c5ed85df07e6043408385110c0a431424d84ab17a60d245df8327086e3dbc787845902261ae434c83588a23108496887ff0ff61be2267c5ff099e44dc2f94379a5a2144430087f91202043439185ff096a041c9688399036e1a141bc47f98ffe1fec20e86f9a58e4b5a342c50f176e2e242138349064e034c7b78dfb02263c3a1bcc5ff1202043439184b5020e0e6496884ab07262efc3ff87fb0c02451c5db87fd0ff22f4c85f8b89084e28b405880d300a6429c7068de11c0203dc11883790c6e1636342858c8a232f643918bb725a20e641f989010ffa1fe45ed85df0bd61c7c392871d0d82184c35a85b10b6a08c42ff849b09562efc21b845908b611c41ea82cf01ee14442c686f90d0a1a4431b832f01620d3421345118d6a11642888680a1f316a430050e1a1c217aa5bcc24f225216ac19d846492034b5c87c91a3120206dc3ff87fb16f24b548898b890816481415f52d5a2b21c8c15482a707ca02bc06c82c2a307460c3025113920217dc5db834d036e2de45b791a30ffe1fec8898bd3064e4b5490283490576411c2e4854aa5ab06dc25984d909220a5c4d85113a2264814968c4b3257d444e3008603057616a425a9112a40b0aa496380d307692de68d181b716f248147b390170b920abc7f152cf9ca61654862852f228e1732965d231218948162fb8bdb16f206dc90287050e4217ac2ef8bb70e2a124496c520596f2468c1f98bd9259616d28d1c1b709be2404967828323461c8c0db87ff0ff60afc15482c309ba0ed425980d12591468e8d191c517b5468e8d19159176e06dc26f84dd090a1234248848f09362efc5d589b1173610dc90286ab0d820204221847308e2051c1cd8f70a40b177c8d751a3836e17f426e50ef82ee093c26b80d721dd06de8d181b71361468e90286030bfe093c96887ff0ff6468c0d052cb84ba28b20dbd2050c0605dc2ff824f25964b443ff87fb25aa24040db91a3015d4b560a2810d25aa06f2902d20525af4b5c5bc5205a5b62f6c2578bb709562efc21b849b036626c48328b6f0e3e04cc90252db8bee4b5c1428b78a5b30a6c4d852d785262dba96ac0d709ad4b4e0dd92c6836316640d852d1a5964b3e24889b105362de2966c4d10c054b2e0d989b1052e2dba964d2c70c02180c15f82bd240f090c90352c785520a9c05752c5854e180412190f0a58706ec16052c18956136a95fc3e50bfd4af67608ded02223c0295dc03500c54ae601c8158a56f159c95ac2450a59189e3138e0aa567405422a9006818f031c04552b185fe1412957c1b323153f361ef84249bbf0c4c6ef417382e6050a750c17702b1370e7cf8e0b03fa3f226d8c4a908f936a67508dc31b6236a27c2c2ff089d399e2c785669cbf3f447f1821b1ce10b5603b82d49cab39547e68e67043e3e2a72ace55042e089472f4e559caa086c7c252ad8126027c1355251815a4942891c0972245435e05490d6a4a3026c1354ff182f604127e3c17d0285382670492511f8d3efe7df8e0103fe3fc216ac2d5003519ce16a8673071d1c4e8968eab0e2636aa955ca8103ce34aa896cf3d1b66045476e4f3d821e04446e24ec79eda3eec6fb8fe91d8e44b479e52a99bda3f8c0ff8fb4a54f0fb41a246219eea382c7fb8f1d0c423f226e9c5751ba549861c6858a9e5f49847978d26a54b04ec23e52a38ba64a8c2e64f8985a6006a7bcc575042a374e2c9858a9b9b374c6e68f891ef1164e2b58593041d377e17f801a8e6300e43984dd39ba6377a951c3e508494a861f18424a53f00043ca529d849a07da948d2911ef54a6e1fc84cca5330a2413b4dd3840207ec6e9419d827606740ad4fb79bde3f940ff8fb6a52f06b426e4ddf9f4e3e246ef5295891604ec2404c27885e309a949c09b01560712948c17902b54a3e0a18158a51b122c23d528987f24a22945c24304e14a261719032a50f004400b8049009e0c741b6528588c6)))) (q (q (q (ReplayFast.packedGroup 6 0x17c408c864d0e4d398619d85289caf1b3426485d72361086e5ad8b4707fe2c5210bc21b1cd2395c10b8e60a39305fc0a14dfb9d960d546fd508581b242127e7c57f0b613e362be888a8fb310bc3ec4f87849e4822750c0cb006e022c83886088c630304318421b84363f3c10f8f8c8437089410d8f869b2b05f475043af875e472400a8d94a40f00e416a52058ae615928ffc2d3068547e62df928a8c6308c43185121879e0d3c890519d85a646728fbc427091e10aa8f9c361227945061a79140a373158c2934055817a01528d7c3ef069544660c0810a86ff035488c42c9879a0b241bf51a5802a3d928d1c04901a202ba05fc36900c9015e05f8056a33b0d7c0ec4ecb9d9637dc1a990329d970d3c1a88e029c5342e47748e289d8b08047cf4e2989c2146a349c0bb0d253896712821f042e38a2712ce2504363b9270fc48b2549386670c8ec49c3b3874765839f1c3d38761d0839b1c3908e611c8d82a32700ec18e41a5834a13720c8c4d50e3506360c6819092e309d416c803d003506360c68195031e25c20c6ca53031a25ea0c8c8d5119206444534ebf9d7e36b40ff8eb6a3030a6414d898a9ec30a1462d4f2186a60d3c6fc4efd8f5e0c52721c5750b2a390c2924eb1892206b48da4e9b87fe133232ac43101ca110a07fc0ff0ca93a2e83e85d29d070dec8c084709c8b087c10d8eb09c87028400c85950e46172c20d834280ef01dc03a856c9c233d840898efc9bb738447454d9b9c863c840a68e9a80e701c40398159013a024c14381c509223a0a6ccd27903850e260a68e4481d70e240754d979b32376c6cb82171b35376e10d821f1b95372604f809d00ce0aaa6cccd991b9208946ed51898af2141a8c3c5790a09459e8c9889308f544a603a807722ed444e25b85fea21f0ba440f510d819e47fa376c27b0c2e1bb284fc3af019a0f7c213509583661362346c60f09e91a2e346868aa0df0ef48c7501f897e458a7e0c41f0ba511d61bd84749f5f149c296833b0a993e062f291889e534a7411f85cc9e0f06142614edf890645fc2334edd839e09da753d1bf235d3a96383852c9cc712dc23d46ef89c60dec40f8e4b0db2126c3778e62922323b414a89109d3b16742924e998bf2112a74ac54d20693a4e1aa8fe89d1b16542978575259e172a742c3f1240d39d62ce85fe89f7467427d4dd18982180a6dac59d0a4d0d5e1ab8697010132560f3827c8cef2bbc64a820b17d9098e8b383c5242908ae1158db51ba108ae11581ff03fa3e32115cf8104023eb20b1c16b02c605b476f41d7817a08ac0e58023042e0804131867703ad399e2ef849d2131031e2428491027d00c601880c69cbb00dc8e44e4b8862138c17484f506f6425271dd1f7104538d684b842f213d386e21b91f29c2715e42864dd58b1e15926e9c151028e38d26e6c38505b1371e8c385aa8d2317940f386909b630f841a44bd9a58e180a5e9cfaf09ad1986330814d028e392a330ce3b02a23ca2075c0eb1c3502d605a8e128cab388474c81491d55066e74981491d4903ae75381491d2902d674681491d39009e05a8151004e19540cd40b78052089407580b68c5719843154055804601525dfc1ff1dd92ede7428dec970317a42a64b798bfa14b202ac20100a90d762fd83bb0b8e036421341ef86ba07ba4d8c5e10bbe2e02480c0970156109a449c17f0279060e0c18106912333d407c8b9e911f033c0ba81c4911b05d40ad43e7819e07121eec3e705ae0d2a1e9c3dd07a61322445c5710acd22160218045050121ee2d8807f24f521a624284ab08f921960c0810690b706e425792d509b9210e32786b28dff17fc25b83e9071d155637f85548df712dc94646a38df61a8c84b4005845a0012409c57704d91ffe06784de865b0f54167832c8ffb16442e647fb8b22159a37ec4010df91a5e35586968ff3126c26547f3809e012c76e84551edd1f2615a86028f7f09c46e6479fa12e1c64266477d809e012c23287ee8873037421c845a83db07b428c40e181c20374221475f90020ffc3f54459885e116239fc7110cf60a0238cc2db07e60db237cc35120691ae6027804b096e119a353c111021e371a34cd1d30a3517668868056865f1e7c19785d911260004850885a8d230a8c13e45d98bb22234000885b065e1a4429e888b09c2177478387c88d23176444685dd235e0cbc36d800110b6176444680a7012a013c0268049002e00443e48e8f111615d432388690116494c72e807b0efa17ec2458885071e3f041bd8dd3111d1766197800110b613de29b9244865f17643f9889109ee000442d853911261ae444586990afa17842f5871f0e4a1b6c30985b304ba210c38c82830ebe0cbc37c840584a6073c0fd8dd4865f224434c857d0bc217ac39286130b6216cc12f871f0de2000427b850f0e7e0f3c3df82c7065e1a44353859d080a223c1cd927a8f7f095412f85e10bd61c7433c871f0db647e427a81d103aa07ec27280f105011c6644886990afa17ac39286130b66094c38f86db09ee01340248dcd039e1be6724859d111d1ae627b85d90a6621922ecd23309ef13dc449800110b6176429f888a8bb3223434c87f30bca494c2be84e10a321b9c36d8e8f0f9113de448888d0d3215f42ee85eb0e4a184c2ec84f710851766448888d0bba1a642f5871d0cf21c94309857d0fe6) (ReplayFast.packedGroup 6 0x425c264883d0936118207dc7cd080a213427b88470092106c8bf853d108a138471988510bba013c1b682db01f510163c886ed014a16b404a8271080a01340248e088ddb1bb442880fd107a177c2f5871d0d6a1c7c35584050f9a20c4255883f0ea61b2441c4753886e177c027804b009242f484b845b05b60db426981291e7a1d4a418c6ed01fa10141978851107a177c2f587270da6131c418871f0d561f3402580490cfe3b8c6eccdd910c11bb620280250dda20f4732c4af23d91bb63e690bf108e013402582870fce43043a944058f9a101442887910dda14fc42246ed9cca211c270849b080a21448f6883d0bfe15f430182a1050e1f9c3a980f91f02079c3764e658f9a101485f8850880b126c73288471b5e21248d684049b5f013c0269246880b399442387cd1e3e14cc42287910936138c754804d009601242ef85ed1d4608040fd840508aa36ba78fce652466211a78ac5151e1d39968858e649dc720f405184c5012a07143a9804b009220e489691d49ccb126c7328ea9a3da20f2732c50f1cca17742f587250c26126c7548ee3065d3aa62d680a5014e16ac24d9209093a20c48d9883e9ccb126c027804b08ca3aa441e44eb89d63992754c04f00963aa2771c04f0f9a012c232883d0bba17ac39286130e3e1aac02485b107e60db426b82db091a425c41c4ea9a092115478f4e4f8402375a719c7cd083601242a0917e9c5b12348da4e2b8bbe17843f74e078bf2341a37cc295052e267a18dc31b1c0e1be48214dfd8b4e14b26edd083261a049a292c529207e14926cdc2830d16019c6cd468b80921a2a6cdd1bb089a00ec00d82ff2491361614a82971315341e2b2856b0492083a18dc31b1e4237f24d0cad70e030a744e0468b809604aa2d7caaf053a26822c0d1970e0216ca179c58107ee16c2163d2cf258e18020a8c1850bfd05360a88dda828f051c0a681491d51051e71081471c9d05466cd8151028e38ca015c3a100560d3c16391210d160bca1edcd851aa6359c70d8d0681874c6c12b825d16b502e605c80c31ca105c612e825b12d5011e02383db21d5059680c85af1fc5058e7158ee31c5a0e8478a40ef81de05940b181711e613f66036806f1fb14c6e5568a1d04b6296a365c6cb015a1a6a98cc4df02f2135a741c4e90afe3a0a877c60321de13628c7c3c3231d463619380eaa2f3378c2d78e06879f0f3c8c691788c77008c0fe863aa62f05f409e400586a6001298ac097015610aa989c2bd058606d47c3519f8bba3d0a7d9d0b9233e3eca777c043008a3bba01ac03506394c4614e8acea61f188c6af4e459c8a3882742c6011d0a180a986c177056e479a983d30702b14c2e0ac816109163f1a984c13d0282028c244838500354c1e90f817a8d370364215432d87aa1a6c196530585d2385c42550b7886e127485b530385ce2052980c2d322ce0d1297fc3ff0b694bf62ce8564a5f705dc6e85115819e445297cc4e91f01492e0bb912ea463034c02e517f809e0dcc3e64ee1a0fe118a05fc0d3017d38a62ee8e289d5b3ab43538ee086fb12dc1be917f08c147ae2c89112a2cf12fc8f5515b8b3a0ff2240cdf5090145063838526a083035c8204073850a01ca721c52f1c850e161c291668d2705943494d9382f2456a447d23121890f561ea8d9285930e6c16443cf879e4502249c49324950486090888e8ff715bc3fd4fcb891e3f2a282c5710a0937562b78dd482f705ec0a1506f819a41ba2c9c56f0b2548c692292309eef0a9c7bb419d89160672815c0c9231d401624784de9d97083c0cc80ad0a4e0d126fdcecb1bf640aa7b5cf6b200913d627084f49d4f0ba475352f7885a42ea332c2af0cc91cde27087d90e6e212a97ac2a321393aae0728eaa9ccb13842768606823303e408c43378c06399422f82a7066d4bce2f28c949f8309a47e052f1854232527e0c5750a7a3f02977c4bb22c513d627a9096a24f052c8b44439885e177c2f588610e3e1c7439386ab0d6a1b4c8ea909708b610e4264802f02ca043c07480c30c7a449a84ac375226a0dca239c431239611ca07bc491212903ce07b80f321b54bb62708f80a0830f947c344f58e6e13d26fdcdfb2081384625585fe97a72f4c21384d69bcb38446f251519c4e02bc25e8bd89c4f12ec8a844b98972387a712c59d048a15b203cc0791c4a389a975c0d503894ba60f392e781f20a02972c53b25c715d428352e189fa151a96fc6c10d9e054c2654f899f12180a96ec5710a154b6e784899ea5b312dc8d952d78e0a1b747c052d584ce0b02331c11302ca198a968c5bb0bf5176e27085e30bb54b3e9638dd103614a7628f929ca59712cc909c5a70bfd3e2615f82bd1d0a18024dbc9b713120a4c4c349b785320a544db4f09853a0a5c56f4ef1809e3e226fac13d028205fc23d4df39bea0e746f94ee39c563c2216ec2dd242629d203cc0791c4a3b8c1128ef0a583092c8a54e7d813239f2909d21305ba0b8c53342dd85ba484a952c0c9011944be8978602a5170d8489c525381320aaa7a7c093013a070a7a5c20b1f653d261f084649b8317e46ef850a820715cc0814199841e085412481989b7f14d49654dbd9b7a36fc6e081fd1e9d36fe10081fb1b7d36f67a58dbd03fe3d22917c03300c548261ff85b0818f031c2fd51b18aee41aa845c5910c0139a6299908a8233)) (q (ReplayFast.packedGroup 6 0x12400b874f092e0e3c21687ef1c5621e4433887120c643dc38f8727225a1aac36992bd030e020415c84cd07363efa216c2010e9e125c0e1832f0eea1fb43f8842d09ee126c3b2860300164c2a27bc7eb0992132c3af84f70fee177475390f70fea14f43764775a0c61c9c36986918d221d960c381fb09951d8e39386d30e4a184c3adc4c7221648223a7c1c3054a028c04a874e8ea70a9410081c301460254245874f837e1a42152c2a500111d2e2de84288e9310bc3884719a382130a100c2010ccf209414a87de8403002410081870386199c15a832f0c06126c3cf4667809a01249548009014a025415b860125a209ba100c00904020a96141868a84031a443a782950e9107960f282a504f9070e0e1841b0402123424787be8403070c20d91b1101a1b2494341c38012070c100876f0366199c40087f50012029404a804d00960124008826f0f5a0784161825903a636f47728dcb0506044c3a546678012124404a80110bf615e404592ae8403070c100440581ca4c12158c5dd0d0d080614b87e2838700241008283038508ce12c90e08387070c3b2876720c6178438e8679056215f4119876325e21802158c5e11d4609643a441c3880a070c004810d012a013c02486910366134c83c837306da0b6c27e8e65110621f4831906d0561191e004804b009217b2202c2010012012c02486468387080400480f723da101444180f90386123426c82b90c93012c02486491b6510168f6800900960124202864781f236cc32485ed85721c4a202c881080a418c392861307e646b42d844058012129c1ecc779053a1f12100c5ed1cca0804027804d00961d6c7808fb5200e1014921845516f24052158cf0b0f8909ae2178814840300240258049037204b20e1c7871006114c43b81c301f61d9a0e1c009014601240dc8283076903ee02592288013191c052804b0092004492e80090e26428c0e180fb03c1070e02580491bc246f475e400985621d4c05280490402373c0e180091bc1080610082b10ea602940ff826b00130f6400442018c8e0ac4052804d1c0a3dfc85181c31f5503ee15880fb04ae0974100853d0fb50026004925d040202946ff86670a7a46d4716848f250d002632380a300123c6a348c04b00921c4a324c04d00962efc77c426b856201347c581fd1f55080632382b1014a0254026804904d63afc3248095014a0ac41358691000203ec12e82570f7a08043ed46ed8096012408781151b6d1a4632382b1001203ec0518095009a012419781c5032a3e4a324c04b0092378c0888efa8c8f002437645ef8afe424a289c08b02b110fe3f0876e88671e942998794882336bc3d342b18f120a6407d4201809e012493c41fb893647b20e3c04f009a012c78a8eec83870134024820103f6375a012c5dd0afe3a8a004d25d01f6009400481c305361dda0e1c02501460254025804902521b240e14025801203ec858829310150026004802501f6071c3d482570fb5071e07d825b04ba1e22004c009004b1edc01281c724be10fc2f0877d030e06b419785eb0e4e1b4c26683f322861efa004c009038e0094052809504e203ec027804d009601240948187035a0cbc7f68fab1df2115413c84cb08660ac2004c04b082200243db8513222e227a289c4110f6e1dd4012400980121d4a208c0250bc2071c20888810bde144c43f45ef804a17842f5871d0cf2009407d879b0d22203a289c04f009a3a8c2be852c88231784027804b009211943c8849b009601246ec832e838f0094027804b0092191c2f081c708221de4232849b0d7212bc3bd832f0bde1c6484c41c78c8e0094831871f085e19242f081c71bfe03ec027804d00963fb47d58ef904f211547f387111fea0a6c28985fd0a5a1e02324c0fb038e10443b5825d0f05191e0e380250ea6191c14386490eeb029404a804d0f5609c48994649914603ec12e87aa8c8f1d4c3238287113d191e91985390f0e104614d80fa838f1edc32387cd004a071c32385e1009e012c02487750a7a14dc44b886d08220db416d8f430252226c32491ce8eeb028c04a804f009601246cc81288c8f071c3a980fb009e012414d8775050e191c20887870efe1a1408047cd89ee227a0e3c399087e012c02487bf0836071c09447bf809e01241b9853d250d009601280fb05361dba3dbc2870ea50096012804900961e460d68128804b00943bec049009604a2012c32f030e1e443be849b004a200c3cfc42d09951e463a98187065e1e4414388028f23013c02490650e3e1c9c35586d322d21fc48e0879f0fd91d4e2f6868b0ddb03ec149874e85470a8c6f245ed8096012495e44059ff2013413c8fb481f71f342f688470dda21442ee8405109a1e44052809504e203ec027804d0f6e09647ef8fa70a2a3a8a376c0fb0bed17b62f6840501f6029404a804d00921e441388fb68bdb1bb429c853310a221143f385e10bda138c6d788488ddb101407d80a5012a013402481cf0f7e1e42202c405108e13dc3e64405880a029405182ab0c0110163f387cd01f6025402680110f2208840f3853d23f2078491b40fb8f9a101442680fb2142214207dc7910f9a101442684f7108e42e438f86db01f614f44228e8f0f6d03ee3e68405109a13dc42380fb065e42e439386d30e3e1aac027804b009245fc1b883f305b6040442283071072) (ReplayFast.packedGroup 6 0x329464e8ca10862138c5be85e11e5504de026843f17ee32ac6598caf196e0a4c62d84e3052e274c5bf85e1026e10dc65485590afa13dc23a4559996a32ac659837b0bfe1c8c86e8423195a0ffc2a6904a88eb0dec65a855508ea0fcc866849b094e32b227bcb7f06f60a3c8cd91ab0de504de271837b0d061c3c37a86c723360a3c8344135826a04dc86d443f809a10fc27b85590ac3330c28a8b828ab3013421f84f70a870ba43778cd9171214562f08ea689ef32f4666829318c2333c6688b850bc2441c5c285e1052e27541bd843102620a3c27b8cc507fe1b342f5849b0e3e15642ff44f7892206cc0ad446f800217fc96586030afa093c3b08f8e887f30045fe832f97f207e62188810838f15f4391404d838e07e402691c91ce907e621f832f03f20a940fd82e908de32fc66b923510961754753446f85d2228436f8725246a42e4661443f8a9a10fa236cf110f9510fe74e8db520fe38921eccc6917aa318a0fccbfd07b22fda0e3c1c70bf210fc0fc444185263d820fcc04d038e17e40fc843f8b3a4bf43008433a0fe3a920fcc1f9065f327c6538c9d1942328c10fc43109c21ce20fcc543038e087c5fb8caf19620cbc83f8cb1196a0a5c4e98491084632b41ff8f4520860a3c7ed856320aa07e428a8fc4865f32dc65584e10bba32d414b89d30922108c65683ff20963d142378fd6843f150c18a843f05d23cfc197843308620ba410f443f97fa332c6678cd1052e27542488cc50ec642e2219ccdb17aa335210fc3d90266087c4eb84910846331c1ff9034843f138445086d90d0217742f28b8c838f071c83f821f009a167429687070c0110b61f9849b094d087e1b981c720fe087c2a68e9c843f087c0e3441199560cbe6618bd5197d087e180821f0a860c540fd82e91e7e3f5414783d8843f15842fd41c7843e1f1c02681c685230a541498ae0838f087c1b987c7062a0cbc2a181fb06020ba47ea81c71e7e0f6414890210bfa15b21eccc0317aa2ffa1e7c4af21de1c8a1b9cbf5052a2bda10fc43d043d0cbe5fc829515f90c065fb82a5852a2be210fc5fb0abe1802100c4e10d1907ee5fe81e9852a2c020e3d03d206211b479f40fb890a03ea0e1c54b0f5d05ce65b926719a104b603d892281f700042558e1521de3842053c4b708c102962d28600814715bc3fe40958ae642ba03ec70b241101a63fc911e809f05cc0b0404d8a8e17ca025c029043e072c03e90fd03d1012622a83ce802f4ad42b640099be63672000c00900020a142fb8000801713a432e400180020a943a3800b0012012c02485ed2579004614192208017000494f801100021eac00b800900160134141878d0e8e418c38f87270d561b4c19783f3014e0254027804906e20b6c0348799060e0c043d08429020249143d240698096012422384cd030e44b2026c0010096012434592bd0e8d002e19783f3009601241b2800b009a01a43a3812d030e197a034c32f009601245db865e80170cbc02685eb0e4e1b4c00583cb0f3a399c26481fb0f35002e004804d0bd61c9c369871f0d560cbc1418747009601243cc800b0f3648e426691d5022a36ca008c0010f56005c1f9806900220d3420d840f06ca070c3d48797009a17ac38f87250c2616c42be91d10f323c443d08433038e1c8c91c4069a53e01a4732879a80d3070c207879707e6013c02490650e3e1a841b882db00d21dac1d3807b0f1101a63a38009009601240d98712802f013c024801106e601a43338011069a000405380a5002e028c3d084330a7a02443cb80fb090a1e741c78201041e45da100c7a90f4e03f61bd873281f7013c02485fb09fa0db2051c0010022199c07d80a3009a3d0c20840fb80021e9408080a3809e01243424069854a00040088667009e01241b680690f320b6c00586150f35002e005879880d30b6c18387a101fa1e6c2ef90651e861c7c3d386db114236bc3d2400b801610c435c879c80170cbc026800900160804161404d8bc21e32005c6b90be21e343a3879d0e3e178487b80e50d561b043b584410016126c2388ffb10c2426409881870736056c24b87968017002435c80a30c060ad40a1930b0016056a008d29f000301a440d80690002013419780fb0c86124400885fa81f70a743de404d81f601a400087e920c61c9c369800109ee1a4442b4011800201a43f485e1009e013494083d910c6418c12c87251d461bac2be80110ae21f048cb852d10bd0046052809504de01a40268049002207842a6822a87b300042ba856f10ba493c3e04201830e07ec43041c39dce002207dc2a50eaa01a60e1832f04020a9403480fb20ca1c9c36983d9085a125424387430eba449c881442d854a0f6407d806903860cbc832871f0d56177c10080a7012a013c0248757212e0b6c1b6837107e64264733849b0eba17fc244874a87b303ec03481c3065e0a9483287270da61c7c355820107b210b427b87f10fda122c21f44f7809603e478086470c9110b619780a3012a125424381bf0ef6063c3f990ba87b3419439386d30e3a1ad400482ad093a10dc85d909b08721dbc24a87ec81f701a422982a50402070c19780a70146012c3b3880301f203ec44484c3215903ee3b38487091621dc07d878680d301a407e888280d30a940348201085a125407e83d8885b070c197875304020024053804d0096))) (q (q (ReplayFast.packedGroup 6 0x2ba3c1c29915a91e06186804c8eff0a6c4db45cd8bf217323bec597067214aa3bdc5a7015d16867058dc31d8a07cc7fb416582ca404223ec5a108f91de61c685648b433fc4230459f8b3e16840574777892206b48c5815b00c205ec094477582121c4a3b7ce7d05551dae9058e8e8ecf130c897476584d242aa32cc20b0cb11d8e270875d8bca1d723b0cdc70c0101360268297053a2b2a026c04d0ebf36144dc475d992a1f0c7c0437d890e0df23abc175020d1d5604d80ab03791d4e0b0803904e51d3e25f80ae865b115419646d1856e1b421d0c74f07420e741cd8e6a87433ff41d08e6c801300246d0839b0742367a3a7ce6f20160e7c7ff474b9b92199a3a3cfc7028612d43014743897e484a027c04f02bd157637d855d22251cee7e38dd102851ce68978d950c051c3e06582708a2b1454601404da16201320bec17d1f511ba637485fe8deb02ac2d546ef896a1bbc96181b08ddf09a437742c7a03e0b1a377c267036249920b9c49102e50236065808c8ddb074c74782572415000600092c88dd3000487746df80024c4a368c0011d091b3600090408d8f00048a846c580023e22361c0011b811ae60008dbe8d53000496a42c780020b1a348c001240d1a360008f868d1700044b8468580022f62341c0011d19199e00092c68cbf0004969465d8002216a0d8c00103610b5600082d48c9300046ef464780024962203c001080d190e00092548c83000439d45f5800220222f6c0012329068600081a08bab000488842678002099a2b9c00120e502be00080ae8ac30004833401b8002006a2acc4e1260911fe3698e9a879f097497f43a980020f3a152c723095e45b41f28bd2852345a432086d082e7000493f413791323d8a026c291065201340b98411026d07a6123908a826f04dc15281e91b0a04da0f4c173009a10240f486fb11320ea20f4c04d02e6102409b81e9052a2c1c57b8b0315f60ba4271842f0bbe2052204c48b239d0f1e27085e324d105ce148832902e50dce09e847e82e704dc28a81730ab204dc02683730812126c25b8295054a2bfc4d882950bd61c7c39391bf0da60b6c26483f3078e2c0c57d84e30e91102614a82a5081217845594409852a17ac38f86f10912025458184e30e2210bc23d8afb06ee444c2be927a86e700040268173091212ac70a82911f960dcc2048bd886e712ac26b4291852204da0b9c173196a327465b8561195a2dfc2f0837282e70c542b084230ae6329c66d817319920ffc74a45738ab204dc14a846d15ed158607d804c8ab307a409b455780024b2c5ec43738ec617aa09bc373065204da2a1c2e9237e10fe36787030eb510462bb90ae86e7300c5fe804d06e62d7c04a841086e72ff46018bf708da2fd2180c083255d01360268329065d07ee24e81fb1e4a42d4354814b0aad07ee0a792df1ff50136180832f009a07ec1b9843f0a2b0a54583443f809a0cbc0fd8373052a2bf40268431052a10fc55985e1160613de2718f2a887f10c414b857320e2268c2f085eb0e3e1b0438884e113ae4bf491d8e7486e7300c5fc843116be0dcc208cc011596493c519437396be17842b9907120d626e45fd90bd0bd603940a9871f1212218436d91bb0936073c73a91d717fd04d60178134865f0a4409bcbdf05322b2a026c373026e013419784331fa614546558bf7195e32cc000837b14be21545bf8411086e32a480f82c70132437c27b81e7050a3ec2208c37b082210fa28ac137009a0cbc2198fd3062a145400085611982138c531885905d22e0c2a18cbf0ab2079c450842f0db207d465c86e51f72407c1638f81013215441098fa28ac30ba40fc8b890862156466985438a6a227228accbd199a10c41bd8515050a17d228acb85082313a42084433a11610f43fd432f865e2fd41498c58865f0cbc21944f7a14a32c2219c43317ed10fe6588e5309362be423886c51da910462f286e922ca1bcc863432f809a0cbc1ec8411087e07e41498c6488232fe40fc8c0087b3164484585ff030a1fec12382aa865f0cbc5fe413786e6013409b83d909ee10442ca90c5054e14542a185611955150e2a182a48a2b375483f8f12882313dc28a84108ac706ec26e451589ee1454152856303f233622b1c43110222f546694515800215a428a8563086e32a480f82c704d215240514563996e32c42708ba90d061b7c8eb8a5f03a62be228ac2e90862145466b8b8d0ab313842f2868c8a2b2f5428a8b8689ef32f46578cd1086213dc666837b0ab2332c729849b170a11c48d586c28ab310c439e8cd089ef164427b8dd5218a41fc1538f1289ef332c5c2856f0a92299c794847583ce3f221ecc13707b210fe1498c5e87b304dc026843f07b210cc23a8e5309360a4c7258c6488eb0ba41498c6918ca467c63143d9826e0f64219c29318b50f66026859107b2375421990c487b310fc1ec8293026d1106000856f0b22172c05185690bfe451c845443f826e0cbe1498c60826f2ff46018bf705d22fe45fb80810d621c9c8318b5e809b04dc0268bf505260ca462c404d809a04dc197843f05260ca462f443f826e11d427b81f9196a0dec026832f1fa60a5c22089d30ab2108c21f8cac89ef013409b84f7065d15662bd926a89ef0a4c1948c6488eb01340f4832e887f0ffc805432f98022ff41978bf6826f013409b8c9f194e) (ReplayFast.packedGroup 6 0x4840e383310cee09b424885e90512015c299806b1fca3c0c12d858981f2283a02bc05704b6162202bca0f00ae285a2c4c0250fcd0cc60e38121159226ec33b85e10bd61c7c35585e905120cc42c4832b10ae0a642488b230fba2c144d18053002a0cfc031884b1bd22cf404082db069e013c16c909f2021162633b81c7066209b42f482891fc6162412b8b3086630a6450d41c782422b244dd86770bc217ac39286130dd61c7c2f4828904da21343c99197109e2bc4579833104b2071c2d9433188a617a414487b515ca1ee43dd8ae113460bcc0298015058a0cfc031884b1bd22ba4198843121ee1a3c07380e30e2213c43054af384da152c57782591fc92bc642b8fe304b22bba427cfe30b122bc23c9c121109e1e4c2f7484f8bd20a240849273149d2136426884f0bdd21362f4828902122132090c6770bd20a24090826d15e62be457dc25d1fc52be63f6812095e719dc3e24121937619dc2f085eb0e4a1bac2f4826d0f8a28c48cb8af302412bde19f928495e70a241c48857065e014c6f6922f2531215e2998856824317a414481211fc62bc612c8ae69463281c14a8a30959326ec2f4828915912b8e2a590169593114491582ff13452ace4678ea711992aa6255846e94cf33841ff8d2894c730141ff8c1a94bb28dc7538a348cef26ec2f48289042a405c7e8852f03ea3ed433b838903ce1fb61498299140919de33b81e70fda28c24ebc1750209275614988c693a7125c40649bb93761e5a4e6c277249211424e5c5e1113e3a9c33849bb8bc217a414485eb0e3e1b6c76e8e488b0f26ec0e98ae51d4e2b8a090c5e9051249cc2c391db024245c24ddca4d1d4e292a446cc471d4e3042404c5e10f8a227c1c484e90afe1ccc7d985b306ee086437d8ae90e9f10c4388467185260a64566464d95c60a545f0432b89220caa30ec3771cc517be24883a886570ea4050880883db15fc90441eb89821d3a0c4c0f90f31047614c829315a1046614d8299131d01ae08391db1119015e07c90630e3a19e497a87270c9a1c9430986eb0bc213a40f6832b0bde3ecc2bf80251f9e1464130804503d601ac87f81890ce2046408e861d0042015a3ccc1091e39162608492728a27041c8ed809702ea144a2c3d273020e05d43cc4517885e1cf2195c4e90b0e0cac28b41ed89d216240f649b9926633bc8648cf88ecb15dc3b244b1a60249f2184d22b0611069625881a4936f390c341438589120e12079c0d71b25010e02180f29363091476545d980821762131c0c904c5002e2f1800a934715cc13b49a193420a5c98849a1937a0a544c7497192e20a7414a89c492e32b6c14b899a8baf38ec2eb8f3a91470a6414988e2913f2274572829517c5227614c8293159d226e44d829b052622b244bc4e3112d226e4578297120d225e217868091132224578829517dd222614c829315b5220e4418bef052e2732441c29b05262712434c29b052626ea415c489096e11f23edc82b003518968bd8899109505be7828eeb1df23bb46d9822f039205bc31241f18fb621a20d0c1a102b505be0b781f08b4f169c0004881810a00f243fc1111e3920ae19f852c8107020c0764493892620aa43ec4370e2120ae415801a90f3492c3014877943e0a5450147bd8f7a25bc14e8a0490e31c7c38e86ab0d6a1e844678a8114fe432453e486d8c0212fc333486788622052431c9a1052a0a5c4cb485f91de0a54489485d885e393242dcf251a85216642c89c7052a267242cc297053a2b7217ac33505ea373209dc4ab10d204ec89748579cc240fc8164715835a124438a4855892206b426792af02b6476c428c0310251213649092731909212e25487f090930cec9424847941a096c52648458bc2289a41fc1df1cd120f62928839866a006a418c4af22b20ad426e48258376206e87c80ae8c0f13c42778606837306e40974811a3060b02407c40b083a199c2ab84b521f21582405c3e3257d20268ac91a90e45200e86f85268303060430147958bc217745e545bb8552067c2dd87b28c87407c1638097035e190a2ddc17f058216ec30243898f2a0a641498ad8816b02d46e983891e45200615e82bf033e099a3dbc2670ba11e5e3db8796897312e425b912e8ddf17f437747e98bba1fa23fec64120891fe63fc8999052e2b623fcc29d052a270a3fbc7f713320a644e547f785360a7457747f5852a2fa2184c45105ef0c2417b801a8fe730346148e1b18611fc625c8f628fdf1fbc14c8293155d1fbe5ae829515611fb61058a068fd70a9c3bec40d0ba2099c383877c86eb001c1ba47e98bbe17845da47e794820a4c52b47e39ed21f7e1a180ad21bd1f6e25587cda62e180a3e5c747027612ac89747c58f8a0a4c5c547c595e60a545f847c38af242ba3e0d159095e3f2c33347bfa4da1cc4957452b8b9607bc29547bd852e0a544b547b785260a6456b47af836a190a3aac75509b91eb601881608f5746bc8b085fe8f530bf48c3438f911645dc2d1838e8f4f00dc0b047a58a520b4c7b444db895e136a3d0c081212e2a2a3cfcaa914350e861d08a5c8f3b483c85484288f37084c11e809925451e666f68ec1022a3d9a1bac6d500620dd23cbcaed052a2faa3cacaef052a2fb23c8d1011afd1dfe4db877f052e0a74564478d802a07823c4c19f091604ec0ad4787835e056a206c40d083e)) (q (ReplayFast.packedGroup 6 0x34bc6a68895188635f482d842f0d8a3cec98b8d771e721f0c0998d6287cb0f9420085148b0f202c25443e58506336c5008bdd114a357c6a08c570d8a10bc2f393171e7204cc6b785871b120f943e1901107f2344a2c3c4e326050f9614184a9015a0f7c1f2820f201a40642a88fd089531a6c38482c289473b641a78de6881f44142da43af87da0d0c00c8000875308dc44143a785ee11321d2c0d708510d6e965880f09be4c64198c2b5104908de1948236865f4b2c40786c50657197c26f4307860e18a42fc844885e71b142fe8ea485d70044141902504824b2c15491a305230a0c0dc423793fe0a745ac4231a0021a248448db11bda0d44803416d87f605b20d6d0910e11047e200818f00a6039426686d7023d069696b920882db0b8c072835b0d2e111a0b4c5df112d00fe01f87ee81bf2d8c5b5846d16c103065898b21165e413c581403f807e222202bc3ff24123a6c26385b507a608c40b490d8807f178401f80df018217ac392861300ae05b424781a5053606b482f83f322d9069601f80c1034a037c02b816d091e0a6c3c283a8835b1db41d4405780ae00fc06f849724de05b606f816d034a03043e285e10bd61c943758293053204643f682f3232e1004305838882db1dfc01f80df018217848588497113e17ac38f86f10db60a4c14c87970f623d0c724816d05de0b84218843515a6187411b41a585221dfa09dc43109ed03063bf80df007e015c24b80c1035a462c0ad813b0eee103c0d28142818300fc06f913f05d6274c2f085eb0e3e1c94309811901821cb440442eb8efe0bac148803f01be44fc2f085eb0e3e1c9430987971c760134195866910110cae36d85e109c639243a7914c85d7037c89f832a8523450c06f422781020b6c285416d89c61c4206fc057007e037c38a877e827745ec25483af252d046617582930f05037e3bf811900ae42c42eb90b1028a418c38f86c10d5617840868293053219c444e8ad501be0cc456987c50916203208ec3210251037e2188f2501023f841bd8471005e037c0b6865082331dfc2f0803f2162046451885eb0e4a1bac38f86ab0d42227c326811d0f8a465c1c48857065e030417183fb15d60e9c11390e0823b42c444f811d065e2034171848b01020e9208ec8570a7a0e240f381f51f9104663cb877f0bc242c42c3403f823a194c14884a3007e04ec04881190536199437b826d02e23fdc01285330fed04ee08e86530522128c01f813b23620464332c5e10bd61c7c3558299053621a48c0904f1321194e148865301220472329c29100ae0c460d6849102b6476c428918a85230a443bf42fd8a160bf4188801a8523047401f82910bc217ac39286eb05260a643f68ad522861f14884919708022b64305c72d1595047601f84a30bc217ac38e889f0f2e225c08e42918efe182c25185e1007e17ac38f86ab05260a6444f86710fda047456a842f209e425c56582db0f26073c14882af8f8a0ffc884429185320a4c2f085eb15aa227c38f86ab212e0b6c392866d1ea220341c4848b20ba2b4c15782908c17128c01f85d793961e5a11bc81d24f6466c11b90368b07306c7538c0a894742c43bf446f9f0a113c189801a86630ffc179c66521c104ee2ba841b0a7a446c76490d7255a49448d189b7212900fe01f877e8253079c71441218f5215cc8c4403f807e015c0948120826315e46d38e12825312440d6816102b6476c0948091006104861798121009a175c3cb4121807e124402b81ad0bc217ac38f82f302b61c74267803f2162178409081310d8210bc44b8c7120d204ec64442f3a162227a090c653190500fe175803f0d1e17841988497101a03062f587270da61c94309814500ae04343e2832f05e610042d885b5146213342c180c104b21ed43dc81208663015c08685e1216217ac39286130e4e1b4c347803f06621c7c350846f18ba31b41fc929b203a0b8c0c38c81074e122c92b446f8bd61c9c36987250c261c7c3558145212e10e424e84a318de122c406846f209e20cc4178c730ee610042da8583099a03040904331828a31dc41d883718b60cc46358497101a182c63e433198b620dc41d814507f24a6c7ac8e67094a128c63c848b101a31f490483310b6900fe01f82eb8fea2baa01fc68f007e1cb42f085eb0e4a1bac1c48a31232e450c3e2403f8d1e1784858889f0cee193451885eb0e3e1aac0a2909708720b6c175849b094a127401f83a597ce0a54574403f8bd61c9c369871f0d42051402b810d251a41141bb87c51d360e94869803e8f271424299873d07111a3e2f090b10bd61c743cb889f112e19de5f2829515cd161e2f5871f0db6161c724465398da3c4463b460b85e6100486185b10b6a1334252833088df20a44168c6718b2433c74d9209098e16d40b483d30663160c86c432b8bc22b9463d923f149901ae778928480af22243f7877f0cee17a4144805700d60cac1368afb13a90cae03580570cee17a414488c904da23940e3c2591fc50486266909902d2194a035c0570cee248414c88f480af19dc2f48289038e0cc41368afb0cee09b40e3833102422b244dd85e10bd61c94309871f0d5617a4144805700d63f8c12d878b141a2824048846f1552282c25782e30f4101ae2a58fe504b6285c50480911f9e0fec50540579376048433b805710ae0caa02bc34d1376) (ReplayFast.packedGroup 6 0x4fc01385030bf6077c16d80071c1608447ee83310be21c7c22386ab13420e7484b8926866304b43d483b907620c348268f65070904b618b842305a60c32013c13f000e142409f86f7000e382c15681df06621314048814b011e3a040138ed1073a239c09688b086631bdc0038e0b06623b4434b839d82221e6211ed051061a0e744914211848a042410982111f923c7411e8695205209e431043858aa24162013d0391c16189c1aa908f20a241341f0839f084e035c7688f750e26009a09fc0070dee04fc026861b02963c741d780050dee001c7cf8e0b055a40e43138355211e413407d82151da23f7408881d70aa617c41fa871f0d5a0e1230dd2490bd3013470590390c4e0d54828878d22790ebe18a906b091e0eec32943858e2249dc49f413f800a1bdc0038e0b009a0e1416d85f10e3e1b6c355881f027d0e1670590390c4e0d548288423262a06b489e83e1020e3dd42158f1d022603341c2861a8663382c81c835520a209d42c3413f9da2042478e916f0222425c4a14007800a0ebc2f486f70be21c7c355876d0a964b2c5c0809101f60e4c0a5872d042a001c27e86d50bf6050409f82b5259904fe38980ff116a089c45c40078a964b2c07d87711b4e17e437484b5027e0cc43b886e92596052c15684df000e193c21382c1013217f486f86771da61d023b6c72d075e001437b876d030e0ad415c90910d2a084c2f886030e3e1c9c24d81790d561b4c2f68e551342132c48889950fc22ca23b6c0050dee1db416d85f10e3e1aac22389a1212e0424896874f116d111e38f86ab088e26823b6c005170217a439686f70262108c3ba89110d2e26843a7928911651d3e14b829d11c51d0607f8ec7116222d417188b28e5b09d41d7469791620a5c484461ba62a0fcc09f891101fe22dc73388b8875f09dc37b80051702042428084ff0d2e0ebc83e8091034e4a943a043af8c360ebc15e469581321d3a1d7c6f70d2e06b40028b810a0204241d7931701921a5234bc2c30c3700145c085010dee17a408486090c361a5c39681a70e8304f434ad2bd242e1a5234bc6970e811d3e05481be8e830424396cda90d2a0afc98b80fe8def0a0c13b86f70e330a0c34740499cbe3c0480a8e71200e404402490008e2b09147e446f785061bdc80b451f8846147c09046f785061bdc0da8715057a0ebe00285e90a961c1c38c851d075e17fa38ccdfd0e951c5600285e90dee06d42a582b721f209ba37bc283025d1b5e18d804c8d670d0c6fd46af8a3a37ea34bc0d5037e02a4137461b8a9a186c32780ad01221a6a347d1151069028688c8126804302842d385ff07da3a9200fc021003e388233bcddd1c1a15447004669869237ea332c03b04ed0d7615c835d07c61362329c4d7061a0fb48ff4651856618121f2c8f716660f94563464f81b245d230ed1791c1d182e8098def06aa400a251cf6b09461d046f544cd8bfe180415484cc8baf1dc400d451f812602842154515a45e09da266c3ed0e310c9e95d844c852337bc8098353201107ee614821d15a106265b5821d155d05b616c801a8017476490185fe800b0a440028329001632ec4ec8cb7125a03940a58b8d01f23a1a0a5c10710ca02a404b81a704de0b0208fc0f917a1046e68e80f9175d002e08d80050652002c28792cb01f604240fd814b02da02441938799099a03e408f416d82da062478e41fb8a9a13cc048839303f60c9c26683e5023f27bc548811f19e90f9607c83e4899b26d4517811f173d0f9678b8357214e017c95d8155017e00ae7188f0d1e1e00ac78c435794f60dec54b4327928e24e44a783fb05c6413c1bd901a83f7250468e8baf19d2349c07c837b02123c5a005c54b03f602440fa80fb02960c9c7e4879900162eec6ad81e71521002e07c800b13690c9e4a389631272253c19383fb05c60d5a0fdc54b029605b43cc8189831227bc08b8d54831310bc07c8f3b17a105b64a38f4112b9052e4a08d1d03122eba08dc32912d228046af8d4101ca1f84359864f17ba2ab407c80530235002e3f086af0dd6002c5cc8a2b023f014c0b6411781ca0b9c70b8822800b001414281171976276465b8cc9125a2e340c787e101ca39ca08bc28502960f9408b82c104a607ec08f8285099a25544fa8a9d02ca1f8407280530d66193c08d44cd8802488c20741fb93d22504697818f0a29045e142814b030e424415c87090a2a047c0fd895513ea2a740b287e101ca014c421811683f710bc79d8401099a3fcc36786ab209e07ec4c1825925b507ee0fd87e1129e25743e189388a2b25046978d1d175e2a2420091a087cb052c43283e50a2a047e4a38d4d13de047c54845158a2a27d446089b51306100407c8f19214e02fc3cc45158a2a25540b28e9e8a2b145408f8297148d145614b891a87cb27a414b8c2482972ab466d8d7d12d228046af8d4100a6063c0728e770fc100161f2800502960afc06a81bf07a305e4301414b87ca17dc1549317056e041c79c8f671e0214541e8814b13b114564a38d4d031e27ba1e8c16508024044254908507c24aca0b2c95501f22f22002c2bd05863f8c15382a9212206fc25480cf202205946f685fd0b56405c80a850f0a3e14741e892a91f6a001480343e58bee25a46af810924e62f72148c3e505064094148908304ed0f968e182830b0e40441f28cc913ea))))) (q (q (q (ReplayFast.packedGroup 6 0x2ee305804c804f1134002c005004e02ec06380650132083c3fd40bb804e018400282ad017648bc28a92bb02aa019414292dd0132025c06780d101a601342a690df027a3e7c0208e811fee03fc21d40bb818e009a051d05b1a2635049448d7c80833ef47dd834f1f85009e00280270082028c01380050b22009c002856f02a50106013800502ea010414282b90b22473c2b785cf01ae41f405d81a30b161522020c1750082009c002856f045e009c00285bf240217dc0cb422f857a05dc198921882eb009c0028591000a009c0ba8285045e0b0421e8196845f00140138175050a16fc9008196842343142a441978a22222c2a441758ade0b0c2df8153a402159a05dc56f0b1e37540d185ce804f0ab401380bb065205d470585a11f3e008c0a98f7504220ad415c90291fee08bc0eb8fdd048a3f240cb82790eae3c720cbc197144228bc5128a2704d70b9c30a421182ea405a0a9c0bb02ea009c2d08ed1011e054c4534175800a0ca42a6854b00be15c40b7c59d256d02ee01391ba811f02ec705405fa11e14742c5402784ea009a015c8bb118222ac45a85e10c89009e80b800500560ca42a6854b00be0ad401390f9041d017e01583290a9a13fc002854b00be16742b3843d0579017e00282b901aa480402f85f70a99017e8a7888a80570014015805f0a9a152c160843d004d017e14282c28057001490083290a9a152c013c59d111500160028211004e00ac02f851500ca0a1404b8269019e04f410a82c101fe395415088a9133e26144c885e10bd61ca484e402b8a56009c108808f000a00ac0b78575063e0fd4286416f811e0014108862d005608ac2a9804d000a05bc18a8577248105be2958447056a023c0028027042218b4015822b042a09ac31385b9240617ec198850f062e05d472a816f0b13280c2c488c280570014108808f0c5a4b8c015462d83ea1c1c862452f9caa045c504452b800a0844109808f0a56370c015852f0aa7174c2bb831505ba40e2297c0270422023c109852b00560b0443282150aa6001404782130a560134313826b0b2a36c2015c211011e0014134802a8a5708449718004805701346e1802b061a14bc18a82d324fa15dc7b2852a8a5f0c34847903905ba15dc1e485cb234a021a015c5c10b8e00ac135c62707c2149c1a4408f811e009c1088005042a0ca422382b904d6194c29785751b4a20342a88e550192463c285452f809a045c72a80c9254a021c8d88003002a00e484886b2822f045c461426b83ea437c290852f01521a54026839d23620e7a109c1f30e0e0b02047c213004e111c1428211000a085404785751b4a07d431682c10b9e21941df826b0ca6288451988cb14d22984504820b01f23bd2329c65320a6373c0ff8f8a8ca73eac7278f7e84d707d46fd80ef047a0b6c389905311be236446888cf11b61fa4274826a8c5b111c00286218b7e186e15986008b2f236446888db11aa234c27490b68aa3154450c84e9142d08f66e78f9d06a63e6a047c213088e0a140028549009a08f41608707011e0c542bb85fb0b9e0f0c2cb80db0e95023e0138005058221941568dfb211e14742e785f90aee0fb41a180151bea023c389874087db0fb48b1423d888e0a142a4823d0009084e1098211004e00142e482c110ca170c10a850b0aa741bc72a8713262e03fc4544551943a283c50687e910ba17aa109c027000a17241608865042208542a891f3002a4c5c109871301fe39544544551888e0a142a480050b920b0438385bd0a59045e50a8a1912d6045c5064447842209da18bc33120fa0c5a108c027245e09d410844059eca1e021fbc62700990fd6406833120fa0ee489142118422405a1dfcf6524060b4c7a8421184ea08421d8c4e308090ebe75a81111dd90eae026839f862a37ea192ced30ced0846002802704220ca419282bd02ee0e74084839f0aea15dc2db8549254a0c547528707009a4af484792a9119e39e4466439f800a009c1088329064a0af40bb839d0212173c95e8007255216642ca88cb069215242808dfa873b170c19843859bf60132198d07d0e5d0c961088027000a09a415b85c50b7e41e4302421184ea084218bc3bf224508f615990c4846b3a4c7f94213800638f2108c2bf262e0b0c3048027021236a407f88ad052a22a20edc28301420afa00fc01f0099072e2e385c1064a068e1d58fcc804f0a0c01381678d1e09da0a5c14b1bad00ae1dc8314804f0a0c13b8283004e00ac16140278506009c01582be82973eec1aa8fc2827f14040f040ef9bae3ef41a98fc2818f0a0c38c827681770e747684005800a25c2020c283025e00ae0d1810b0255009e88c8dda800f07cc38382bc800b1bdc003805f000a48bc95d815500ca026404b80cf01a2034c0848213027a03fc72a8991131e26144c588a90bbe10bc71d80f90e7a00aa00fd0391c16189c1aa8db120a1001e00286f7000e382c156813f09e6007c7cf8277004e08547ee81d71fee0ae40f98f751b86232c0898798804f09dc7058f9f0046010415682151fba01b40eb81cb1fee0acc15c81f320523dd46e18167046a02ec0ed879f0cb60fd41fb862c803f009c09f86f7000e382c0ef8503042202440a58317011e3bf478e8ed105a63a0400f904d022202cc11e8ed101ba0ab4480907d20f6031c7ba80ef01fe4342108c0050dee) (q (ReplayFast.packedGroup 6 0xca400f40539e3247a46d9401f80a6001400f80f721ce4922029c053003e462400281cb2162014c2d0808f009a235c46f88cf04d6234200fc00501ee0304858801f00a6052c01d81cb0a0649ac096808f03b5052e00280f70f7e00140e580f721620424029801f028a0ab4211814b24fa0c342d08f1d208e06c422a8a60829703dc02985250f4a0b4c3ef40c1a1620c52029c01f00a603dc2a6850104ed014e002801f0a9a439c02940559bc23fcc1a98fec805300a4112911d0c560772029c0f7003e153427e8005039649ac2a5805303b600140e581090ee208c2029c0050396007c2a690b101ee042427e926b084614043b881450bf6122c0298023855a031c7018f191f3a3b3c01180dd01d218f431f86570c3e1a4c02a8f7105723fca029c1090a96143c2a6850109fa13cc16d8713033e0ae40d7826302960e5410a8e5500a617c41f28b5880a71c7c35580c102a6014c329929d0ced054e4388a028297017c2cf92b681ef054c00290e7000a054c0a581cb0476007c07b926d061d03de21181ef01ed08ee00f8005062e189c89e85090f523974957851e829700140a581cb850606ac097414b800a054c873823b000a072c936814b0212007c95e81da8477052c0e58688829700140a990e7003e152c3b88005039649b40a581db021208c6389819f056a06bc87c877b0c01076e491892b125a24a446590d311cd052e0a9801f0a9600140e5926d028a0ab46fd851d0a42052c0ed85fb09fe042411882b50c0108c638980c72066380c78c8ecf1f3a3dc401781fd0cc5076e2fc82751b4d072e0a98005003e072c07b83e30122076a0e5c005003e108c24b912502a700140e5907102a608be93683c1255d054e0a98405045e054c2f4422f803e4c540e5800501ea41c41e08153009a041c31383e10d360c4a0e5c005003e072c07b926d03df0f8c0edc427019a4aba0e5c01f084610140a9c54d003f007c194815305a63d948ef834282af125424b831482a700140a990b1101a007c830831482a7001424a801f092e0c5407a84910bf2019c084868302a6055c280800708821e6c0e5831f0b9609a42cc86671001072e0ed82690b824a8430282b71b5217040e591fd12bd076e2e682c30d9a0af20abc27702a7001407a8495003e125c18a81090922122c0ab850102a61c4c198830d0e62448c94741538922125c2fc82b902a5055e0028495003e125c18a92e3000a007c03380f50c42055a0d8ca6b14c2299421c8a5e82af17e424a848b0922125c18a868303b607d408486730b9e194c2c98f790aa239540ab87130b2e06c20edc1f50e6216f42e490750ca615947bc8e550aa1007e00f81db101a17a4002801f03b6203422885fb0aee013431381ef0b8e36c42dc822f228243c20f7c62720720b740f78dc303e61742117c5771b6244e42dc8099100507be2918dc283b7076c00f880d226e1e341f6804c83b7007c00285ad055a1144194880d0bf644dc2e285b70aee013405ecdfb0a92143c290865302960b747cb8df720763fa48f2823b017a099207ac1ab03b5007e00f80f5003e06447a885f903de08bc1df8db1069247642e780ab0c0a0adc1da81071b5208c4198422f800a007c0c8806703be07bc00d84970916019c16c86c5087a1fec1c990dd22c507be002801f0a76064403381df1ea2125c2fc82830a2606c40f783bf1b62476432885ce8363124424a8145055a08bc0d882b9056616fc3898605124a24b44948927093610e20d8c5f90b9e0cc4389819f035e06c2117c48b0b7a0cc411787128663239c14a890883df125c2458dfb0b7a39740f7822f856a423430241ef9bf617240d1d30b058106462fc850a82a706bc951401f8322007c2fc878d02a506460d18005092e001c2fb8549009a1a242de85c9088e14b4161833d0321068e13a801f84ee068c2fc8771003d068e13b8329000a17e42a4804d004e37ec28e861b0b9d009e19485490922125c24585bd0b92448c0a181ef1d4a009c7b981a283df124424b8495055a14849458653035e0b7476340278ee21a2c7528157058100160028d9b064e08bc13a80270d920012013c005004e112a0a6c2130d2a437a013c005045e1dc40a680271b363d6c084839d0bf2121c361804d03de0c34169850c83df01340f790752246149468383311e521c4c6e185968a2b1a9c6db401f911e007a286d13d1eca172a266c97123f6218a223c5bd23e614b21cec027000a08bc3b88649000a112c11782850a9205340028f5b004e366c2fc848d073a1434223919d09990e760f7839c8a1b07cc94e85ce888f1654296439d8b7a448c296839d04250fb66fd83ed068510ee2ba850a86273a047fb8f9f1c163c741128ec50b110bee3338810829b009c0a682fa861f108c047905105ff24ac49183ff12510bee002822f0ee21924026414d800a08bc01382ff0ee2053493e830d05f6006c364830f08450bee002822f004e0bfc0a6927d061a0bec3648422829b0014117802705fe053400a87e30a490536002822f0ee2009c17f801b05a6149205ac14d03fa02d217fc2850a9a0c4c17f85d6880b0c5c02643f58cca0b521aac3531cf5031e063895307f624c2117c22f04ed0c5e81c8e0b06aa4142117c005004e00ec92482ff02eb019c00d415382a610142e54153a27a0fda06bc5f72505031e1fc8401126d) (ReplayFast.packedGroup 6 0x77c90d87db229e03de0da812e81b701ac211802301b6152c13b8067035a013407b817d0c1503de01180db00ce09dc035854b035a06fc02640db804602ec0f9806b04ee036c29280f7243606b207bc423009a182c33289ce81b709dc0028d9b0a9a077c90d87db02a6453c06a82be817701ac01180bb0a9607d47db87bc8177008c03380bb0e0e1b1205dc005004609dc03580f7017a02ec0ef806700360cfc0cf813f05b2390421187db07d6036c0da800081b70aec06d8127049e457205dc4230a9a0c5405d40bd800a4a1405e833f03be05d20dfc4230521054e00d90ed02a503de6cd802301ee424416140f780d603da0cfc33f0a4903de011827700ce067c2a581ad0f1a0d1407b41ad8ae64ac42fc8f84833f008c13b80050846067c292833f02fa15cc05d419f84ee00146cd854d03be15cc15e800702a6275c16140f7a49203da0bec6651de101ae035812d84d204b2035c023058601ac0da812d800a019c163406b80460af41618177037e024c002812d0cca01aa096c00500460af416181770d2a0414848871b0bda1c1c95480a71dc21a241d0404b86aa39fa013c2351bc1008e011804b004e0336117906a804f008c02590e70046012c24b9061050a153401382b90bf601347c1869b062e0f140764027804e0a14011804b092e41842a68ff71c1649241418005055a3e7c0eb8fdd250a083c12489b0804f0a14011804b092e41842a69071009a0c5c31383c107c21c240764023800a0a0c3b8804b004e008c15c92851de200e495c921f260e050c0bf8460804700143b8804b004e0bf4327926d000a0a1414187710096009c15c80cd05fa108c0a2812d0bf205840ad82731fe21e9c389802303b504b613a850a819b009c15c804b019a055c3a940cd8096009c06682b90922137c26c80d90b8e0f8c21340cd804e0a14002804b08a20a9405ec54d0421009e013804b0ee20a0c002928505a63bc401c81a32196118495380050506012c3b88027250a3bc401c81a3035e0ad40cf8341103500f6768887f1c15009e013804b0506001401e81b3092243c4935815b02fa15c43128142807b09d4013804b050a0a0c05e8771000a4b74284854b250a08542908341067e076400d803d025a0b04128819f0bd902f640682750321009e02580c1009642c401381ad050a15342d680270a92012c85882ad070a147402682750179009e002804b0ee217bc0258005004e3dcc16091392542432c2324027a2460ad40139139019a012c90f928e804f0fdc211913704ea012c0138422816741fc942404b8ee208ec106812104ca49240599201041a001414182650ee24a147788039016609ac11d82b305720ab4025882b0e750a963b882fc84d70eec9204265841a08ec3b8812104761014059823b07ee0f84159800504ca171c8ac869a84cb0f8405980d90ee2001416391f6841b09d41358265041a08ec05982b305720a0c00282ad0806141c2fc86d5250a480444c8df5009509ae132820d047602cc15285f904ea141a132c23b041a09d4284420d841a4924135420d847602cc15982b905060014156928504ca0c548e081411e8e16847ba8ed1041a382a17ec269058d012e0258f470b423dd41068ed084cb013418b80d904c90a961ae85c7084509ae11d8405047602cc159800501b20fdc132d159227108ee13a823a849b276c4ee898d13c2493c4d2423b816608ec1598283050a0014942824d0a96147430040b5816a3642126d2851b4a0934169915f254e02ac082846082930d5c55540b98d561952025cdbb1be2380c6d18ddd1b9e371405c8149009509362e2850a847702cc15982850a9243142a642319d123ab2116c8d71566237a059c2750165084621181ac83df079c45e41ad862a101208bce1d1c323b0a07bc54908461b5a059c0b301ee024407b80b3000a045c97181ad0a0d045e07b8283050a001408b854b250a14740598723000906b62fc82a4822f36942ba850b250a467483b85ce81ef02cc14280f70a9a06b4835859b05061b240268117078a0f0418b4117809a085410b85a1022d06b614280f70a9a02cc14180050d920c5402682110376432c18b90871e92109a07bc0b323620a0c07b80b30ee2001415681ad042206ec0d390cb1d1611842b784ad09a6085405785d103de09341154211858243b48ee41ef862a0b746fc8f991fd6075c7ea41ad800a0a142a49271016503de36480b381ee02cc2bc877105f902ce0028283050a03dc3b8928507320ab40a68653035a3bc401c81cb0a9a3a047058ff71f3e3f2405982250c3208b487241cb8aee17ec1dc85d3233a173a0d6c28505060534329804d055a072c2a683171da2382c0d693151eea04f41068f4683970a1414180f70ee200142bb85fb03960b0434a90cb042211842ea85d2839743b40e584610bfa17320eec54d0809072e2bb8549009a072c35785ce8397106416341b18d8611ba0bcc17907f2100453c417995360fec53941538fb60cfc0a5c5fd08cd03de1418285000a052c34a9091219605342308653093605e42f6820f1caa280c5098a0b143a03dc504414b800a0a1414182c1025b0ad4876870708c21c4c329849b11be231446688d5119603de2f0900e811f0644224401f8bfa1182002c08f003e001413b9083058606ac886408f803e0014141806500c206bc06881a2803f))) (q (q (ReplayFast.packedGroup 6 0xe1e2bf84e9034900963f485eb0e3e1c9435586eb134221643fc89710f7a15fc274851903ce009412c88e115721f844c243858d2a0b0201dc0e5007508d63f485eb0e3e1c7435586c10cf20e1411a838712e225341bd8936870f0e1c1c5865513fa0dec4ef438b9a7a0dec67343858fd217ac39286130dd61c7c35589710f7a26843fc91970afe0e1447089850caa2aea11ac235127e253448c8735117d08d63f48387046a346c32a89ec846b10dc11a8477026626044d992e913f10e1e6a38d250fc227c21c2c5b304b21ef2083c8650306041a03ec07d1d350dfe56a829713290d867bb820e86bb34bc1748d0286af122c23e4355813a17ba179c2f313a20a5c5f942fd85fa31d21a9c42f09c620521a2c6012582149a1a0c2511b690cf65e7895b01f2354a090c12112d105960b28d4c85cb2b1c59982e511ed0c5e5ad81671b1e082c77a42b9862e31fa0f4c21503d2164415c908a805700ac68940a3862a013421180a286471d343a288070ea10c7e44c87f086370ba42f284e110cd066e330819b1c410c5e1498c24861f13e48fa84e11b150bfe270842f10410bf61498c14820f041c30280a90de9047e08f8d5485bb455c16e42f785561d820c8c1912521058e0b18c9285e70a6c14989c885cf2c545aa8b250ab22d3a172d0c9168d0296107843d01490b8e21e84210c0105fe7e3814302fe181216ed0ed0c050b5625e8e1e85a70e2c2d185648577180415cd14b0bfd031e06382fe856f391475742a58bd61c7c35586db23f6475c6ab8d0b0fb234da148c56700ea1de400d426ba3aa216a132cd0d1ab21f6469c420188620ba410042518b3a39d49608600849330647538c08830312dc0538181225d08ee270820c846b308c0ee8442845f00fc3cb889f0b3608ba118c797113e08be23681b8844745cc55f4211836223ba106c4311e55058e1498c4a822f0bdc2274009822e0024088816280f301e40888d9683e70a5c4fb41dd938e308c072891882cf059c4b441b1846214546d640a3814606c481941d783ae072a025c04b1b45076e027808b012e050a0ebc29505322fca0e5cadf05262bd20dfc0d30851066664d829318ad036e0cc80da837319c432641b1836234d417182e71a1106c617282e719d106b67038480834f312c0d1c295169d067e96e857105aa341a0bac44b089a17e41fa8d0682cf2f7407c8d5e824f006c0cc812682970c8c0a541538002202c1c083c8829725144b0893f09ea256a098c947128225744b18737127104be3628001087a168c1c5856c825b168c111412b896e120c1c6801a824f036c00d40d98bd61c7c36d80d8824335045ee930f1401036e1c3915481b3218c8eb87f881af311c14a8b4a80c334cc7928d668077344c6c48d8d0ab23502015c2e91a81008e19c83fc8043280414b8c56803f21644b887330ff1001e1b09284800b001c0028021050a0a0c91792bb00ca01840318099012e033c06880d3002a04140d1813d041e007c160843b013601340118549068a052c2e840238b2a1d9437f844d1caa03fc011898c803f00841418007245e018c032809900c203441078097019e068c09e801501a6026c95d8771050a007c0d892dd02620e4472a80ff131a262c011ce79131d007e1428283000e019404b80d1019e018c082809921be005404d80050582007c1a29284803f153400f85268043059c003c0070046001403386430042008c2fb402180ce001c01180211346001401581ab007500ae01182c300ce001c011802113460054015812101ae049c139930681af008c002803b95ee2b8a015c067000e008c01089a3000a09dc27f854b15ee049c7509306804300840028067000e008c32140218046035a003c03b00460014003802100ce0b0c0dd82c6804304b4003c0db0076008c00285f700ce00ac81282bd058606ec0d38105262e105c231843d02fa001c8b3868d23c6008404881df1c82109c3ed80d88043459c003878d068a06ec2fb80210d1a3eba06cc54b1f6e0c5c1d0402b8076008c0dc80671f06008c06d9201007600143648609039e17dc0958241262e0adc1378417012e036439184af0f82136c08285f91b52119c83f856b0b560cfc2b9804d1d2200aa095c03b22b2001201dc0230bee00ea05ec90d031e26f2035c96d052e287a01dc06b017a04bc03380050076072c01182c302564734163841901920f2209fc6f91e122722095c00500d602f4011812f057a019c0958e52825f04b405ec03b00d6008c03380bd239a04bc13b817d079200dc2a5918703c104be1f084a8817b019c01d8023000a0cfc13b817d0ae6161c0ee403b80d6008c0028067007602f415e845f025717f43b2886c817b019c01d82fd000900ee03380bd004600142a580db025e00ec0ef804d063604ac161908708bd04be03380bd0a96036c035812103c104ae7c1869a81b7008c13b40bd804602f4002928501b606d416340db8a4a0b0c15f85bf1d4902f6011806b017a001429292850a9a077c280857326120b641c0812b0d36036a095c2f30dbe17fa06dc5250a9a140494281f30c1214b48a781b509463a443af40bd800a46ec942406b804617dc03540bb88460b740bc903280d702ec035802315c502ee06d80bb00d6008c13b81f3017a04fc293852504860fbc095812f02460dfa09fc02304ee001405e81f30a9a) (ReplayFast.packedGroup 6 0xf5c1b9837724f61bcc3909063226217aa129c9710c0643e430083f1097a15f42f8871f0e4a1bc430989a110c6216423691bf24f616cc2d8818505b60ddc12983f3079217b41604213800a053641f853310790286090877f029a0a0c00f80670d8a1c1c00282130b4e016c0da80a084271b1415485ff09860ce429641bb8bbe21120a6c213003e1dfc03380050a6620fc0a682830d8a1c1c0dd414d8efe001400f883f0a660484033814d037720e42944121803e1dfc0338005101e06ec090813e837712ac1ac81bb0aad048600f877f00ce0bac09082138206008c43189a10f7a25c410985df0bc22d9414b89a8842717ac91f871f0e3a1aac44b8b2711d619544c84185849a0a7414b8acc8243007c965877f00ce001429981210afa16a40c280110c06042425a80af03762164160825323463a8c0d885df0bc223f20c2c121000a203c96585fd0cbe1372090c0050a664b2c30085270cbe084a081c77f00ce0014011801f0b3a39d4300849b030a0a9c0f480170e96130c0818245060e060c10787c706ee1c1c7528db506c60f2c201812106b60acc3688da91282251c4ae893912220ba435143cb80ce1ef41ad825305661b446d489110796103c1ff890b052a23a21e5cbb9126e24fc753895a86b74aa4197c2750ca50c1e002828301ef016c07b42459116162c29982452371005e2ce801683d316743008e7500ce0014965865f0956065c19a82130a59024629b8efe80bf017c2a64023827e007c048803f000a019c0118189a18a165429b82a90fd5008e00f8023012200fc0028d9b060e1ef48e081890afa17fc24d832f03d20d162ef8bb111fa4bdc4d4432f8bc200fc6cd81e98bd61c7439386b50da6218c26681d307f106260f4818903f70a5c14a898483132dc40c48b6e83d3178443185eb0e3a1ad40f481fb052e0a5445483ef132507ee14a837e83d31784266897110b2074c0fd88e306fe43245694091803e008c2ce807703d200142ff860105520244261801786720fa400b432b947a25bc97b88c683d3007c19581e90a210cae00f859d04a214b41a084270a9a0cd41af83390796065e052915a80471234011803f000a019c1ad832e8047167473a8601096a109c19583450556008c29b8247032d0cae2ce80770c0212349658005101e0caa011ce75096a16747088601068a0944155854d0a5a091c19a8022884f15c42c592b70c52423a210cbcd175611b45cd441989c613a454f4417911a30821d8ca3f146e290c4b788c7076228d21fec1e709d24644388857f0cf6059c14043f5a0c63ba48cb43ed948a28f45218a4103da28d21d3c43124e90e366168c55189630949318c148717291c1498a5a85e700fc17941a598a231546218c57182a13840d24375944a11b4511436f92263c44485436b886210bc4f54317893a10e2189c431184d0996132894085b30a5c4fd4265824e34ec68e8a890236176c0f382378c2e0a0211ac297134d07c621891c6822f1aac1328d25022e346a0dfc2490bd61c7c0df84311d4e1c442708c0e837f307c08b8c16835b2dac5b18ea716c1067e14b89b482eb1aec864415387fe399a097ca3d052e25ea08bc4e110f900d66188c292192244a012c289202d007e00f877f006a045c012813e824f049c5dd85e317ad049e2f285e71ab5045e0028489082242bc2408545010f0ecc1ee83ad06d501665928b15158e2d545998b5905d217941a94035827e007c3bf8025006a01643f487bd0bd61c7443183fd134225c47538897161501660338091000900d6043877f00ce001400f84331c4e06b42a283dd071a006c0488035050601643ce866506dd00d608481bf06ea221c8c98035241e0c4a048c487022d00963f4801f004a1dfc047c00500ce0e9a046cac716aa17941fa4087827e1fa436481f1003e00963de88630bd626843fc871f09c23b6c38881d3086210bc593401f8efe001403387fd0c82009413a81df0ae61b1415382a9003e02443e181271c5e026c0438152803f04fc3bf8025011a001403387fd0fd219042b988590bd6007c3fc89710e4a0ddc2bf84e90dd63b5c16c408d804a09d43bf80670d8a10f415482a70ae600142b88d07025e222c2fd838d0bfa02340ba8498811b019c2b08562804b1dfc00280670c821ff40fa819f0a1608542bc8235011e00948dd8109046e0c5c201838b22560234329438b870e0e2c72a8f83241e0fb2201ca47052e260a012d1bb0049023e3bf800500ce190404742358efe001403386410a1615e40cf87fd03e2474413b813f050608d20cfc43308064b740cf830b0a950ad62a29016830f061c15a924d099510164768b4116524ba455e43fd83a613321fcc37f09960dfc1c2818f132626141f7d0c913210e163a788a8849708fc0fb824b07090c3e0e983ef061d0fde5868ea716310fd65638b550e221b9c8cb43ef9d1e08e218bc31718ad0e1e5638b55168e0e1c58a41a58afe06921f6c3e518a2356c5eb8d0f1af6082c07c83ff1de50f9612c857f0b661c0c38286f10dba3d2c8cb8b7287c7434c60843df951229ec5538aa50e6e2a421dfc96b052a25ba1ddca9914e63a9c54043a1946a28fc51b8a410e6e28e21cec03f03ad0e5633c92f28723322c6498a5b15ea3264643843703a60f1a1b8c2591d4506fe1b5837107be06fa1c5c93912d2237c4b1890512aa)) (q (ReplayFast.packedGroup 6 0x49c426080b900f6001416382670a6e487203dc01f000201ac72984c1218a0aac123851105e501ae01080670042001403d8001003e0b1c7e08269083e02f403587650afa039403e82d903e613840c7407d95be31445238b73189601f497640e581ca04744318295134207ec4b889930bc204ea08ec29701c903de3ca8d291ae235846b984e9041903963de812b0be21c9437580e5245a1c02072caaf15b24bb456b406b827e0004010801f058e09a4002841f017a3f0403d806b01ee09344d0846d10c501ae0008021003e0b1c1348005083e02f403d81211f82092c80f8393052e01ac06f85e1076226844318ea7030902f62b7921880f7000400f86c901720df403d40b98026024c04e809f024615a40338f4f00ba00fc14482ab10a6209c40282a30ed101ee000801f0d92407c03d8e53218a1654260870701720a2415588490132090405e85cf1eb64a8205ec5f90a5a05f422740b9800a099c29b85cd089501ee000801f03ea008400281b50cfe10cc942832100f604fa047c5e503ce1a64747406b982a31445238b73139230e462a8c4b00d62b7a03dc6c900f60a5c1df81fb10c604a43fc407da3a63a3a03dc07b138627044b789c5130e177491f407b8f1e01ec03e92f7093607ec43187bd0ff2047422f407d91c6244c46388f9249e245a03dcc3d147a302c6178c3b16d22b5461f806b80f60dec0f381d31cb639047be4021800210cc1794001803e1dfc0028021011e007c3bf80050042000400f877f000a2124010405b854e43e201dcadb15a62b5c09d8ace80431dfc0108283056a00ec3bf801f00ce008414186c5054e00141548407040215e4181806b0a16077c00d833305ae0e041cb805b06d900863bf801f00ce0484125803b04020504002867f017200842f8871f0e3a1aac33c819f0312151405e89f9130201f44d940bd8d560a5c0cf40b98efe007c0338121049600ec1008141000a19fc05c854501ca02f40a78297026626b44d5821f135d04ce2f081a50be21c7433c807d0ff102e63bf801f000a00ec33f820100d604cc05c4201a5b2084a072c0e505b207cc2708201052e27cc4c189b508621794388867b00f908064f48baf1512489c69340e598a2291c5b989c9184a246c0f380e51d6d07767928081041a00bc07184ea834b25f44bf823b12f1053e5d485eb0e3a08d433c829712ee01f44f340bd849602f4125814f1386270410f89be829f06942f8871f0e4a1aac375814f11f219545b3414f8d5605042f081dd04021a1c7928915029e38da100c90f185e30cc97b84e122163e020eeca3b0d0e231a0d2c79512261a1c61840bd946e307c4de8c1b121a02f45b1822103ce4bdc7ab849b0f9106263bf803b0f8601ac0c48858833f30dc61181dd1e490626002867f031202e61d480b905b215fc274818f852e27cc4c189b513d210c42f281e7232102e66288a4716e627246128c391236465c05c86e68313001433f8133826625c414a82970f7a26141fa87f8826704ac0fd87f907ea1ef2095c917186a308462682b1138901ae3bf800500760c0c03392dd01b615ca01dc77f003e001401d833b250a0014035808f8246445a035c00500031d0c1418000807704ac3bf801f00ce01ac04780d902663504500803b12d104ce3bf801f00ce04840958545011e0364125806b080604cc15982d9033e179414b89f313d227dc10089e0811f01ac0958545003e0df40fa8141011e36346b78bdd18ae28049138aac811f1dfc00f837d00d607d46cd812b00ce04842a2808f0266067c16c854508e904ce6288b731392310c60a8c4b1236079c0c783ff034a3f147ab812d0749023e0a08a47130629ec54e8a9711be063c1ff81331e663d1497d872e80d7007c3bf812b011e01ac0c485f10e3a19e41758307096e180c150829d25e6094a183c12b003e1dfc0338121011e01ac17580d90be21c7433c81890496050414e8545052e01f44fc42eb982631242368c2280d7007c3bf806701b201ac159c4b70c060aa408280a681ef25f44bb846d12e903660028283000204b425f83370bfd000607b800080d71dfc00f812b0a8a023c03581fb10c626842f0906308da036438f81d30d560e141fb8655131901ae033812100d50a7614b89b284a70a5c4fc4189948a0a5c4c0412f8afe0dec1ff855480fb079c979828d1e6d01ae03581410bc204bc03e829712fe25f44bc897509c2418c1ff90991e8e1c7c235871080fb25bc51a832b118e126c0c785ff0afa01f2095c12b027d05265538a2f148e2aac5448a97029228742f284e908621962095c77f003e001442b8859003e1dfc0c48067036a04ac3de87f912e20fd40fdc1fb0b5d093e5b78b6916c207b45b64213896e444c301824f0b56459c1f58ede825700142b885fb093212dc3019317025619040ef92dc836b46dc0024189a2b23724090d15905521c8c1278005095e158441884dd0cba275c23041038b3a09447d740a186d6278c21b89e48047138c43e401f803e1dfc0028067031204fc3bf8067000a007c050802305061b1415481210206169a090c2830d8a0aa400285ff09761d2c081c05b036a0ed2011c0230242040c00f877f00ce028410987bd12e2094c154886313422164236818509120a742ff849b05660d1491f81fb155d0ace2f0924f070a13dc1bf842f25ee264214ec57d0bfa) (ReplayFast.packedGroup 6 0x4ce59b90c91655048e3f485eb0e3a1ad406f81bf006b00d461d41178fd202e405980e50741032e1ba8a28817342c4000403182462912008c0b3003e0014000926b02ba004440792cb094e12d40f4857b0b2a14dc3db40118002007c05986c90022032c002815d0bde1fa4248926b036600c4758841b0b76473c253849b09661aa415085eb0e3e1c7436d86c10cf202e408b8473025e06dc5de910f172504be979827f129603e46a24117852a048205cc0b908e62a54538910f152500c6000801f01661b24008815d0bde151424881b3255e056c018817b01ea06c40a541138fd2045c69940cb800a05742f787e90922032c20d91cf094e105c2f5849b0e3e1b6c36081130fe604ae723803a822728fc51b8a3503f228ea065cc491856304c6118737189d004605985ad0a8a007c000815d0bde1fa436480cb00220a5455f8ab71d4e2ad2008c1130fd2418c38f8295024200445888b0f03e22c32008d0630e3a19e424881b308da2d2497992af02b60a84018817b00220842090cb1d16322c7c58b91c682271fa4072c295142a282c7538a0c819705742f787e9035a05742f783a120c61c7c35580cb15ae2b3456787d915a1032e0ae85ef0fd212440d9825906e243842be83f3094e43ec0c184b3096a4abc89592c503ee02bc0658fad1df63d7c30e81e702262452059c01f000a02cc06dc067029902e653e8a8514da386c53f40b3817202cc000801f00ce42c4156814501b603f40728121052a2d4a090c29516ae2c8c4378b3c81cb019c07e8145055a036c0728c4e81fb1ff400240e58bba314c6098c37184613a41bd84310bd61c7c36086f1218e11c206dc0e50186036c3e9829516a22c7c58887d115822ce45a0837b0bc2418c21883ff1cae1c7c38e90bd0d02438424f86a10d8213bc278825504be0e8c09a8fe081b70a5407e8121157a2b0c55a80db157504862ee906303ce0fd438f87250e3a1c9c59d8b430fae1f5458986ab0c2619e43698f2505023a6c087805681fb2c841fa8ab68187030c14a8a0d142221bc50c40e581ca04ac07e83f50242096456d40fd96ce2d8407e8b6e824317741fa90e121e630fa05ec0bd183d03965218a41146a28f451d80db89d204ba05cc0b30002007c85880050172036c090813301ca0a545628b53027e2cf2072c0db02420a540728b11156a2c3409fd0630e3e1c743608679026e0a3497940e5852a153c07287d30fa22b0459c8b410bc2418c1ff90e121321c9412a825f0942127c30986370b1a4822072c13f01ca2af209fd0630e3e1c9438e87270d82184c33c86d325e60a841468137166a482471184c6826f15c4218847706ee341a099c001003e001405990b1017204840998295164504ce14a8b1b16122adc83187250c2648242be888b05c6162a090c0db000a02e40fa8121189e04ae61e812995b2434c6074121800a02e42b88129024230dc5b88add03ce42e438f87250d5619b411381cf06c2080c13a82191f4104a62ee8acf1846298c1194121a1721c943098361111615f42d985b104b22b541ff8acc82332b3c6028c2321a6306a06dc1190186046400280b90246048406d4123852a286a090c29501ca284a08cc0050172290451a8a3d148a03961ff90b90e4a184c2d883611f1902e629e84408167000400f80670242046400286c924d615c43f485750166039405c811d02460a545604123821a17c438f871d0d8219e414a88f116222ce4596909d051a3f8208ec29516a1043614a8b1e817302e408681b7023a2ad45ce857f06e10476274811d158a2f04105837b0ab50476399829506f62aea086c1e7021a0fd493b873c817302e45c78ce707ea339208cc85500090436831871d052a19e4597828101f2215447940b981720a5455b40b982060fd42748d1b1a4a02e45914103852a2c82072c067024249ac2b88575016603946078b6118220fd460940e580ce048493585710aea02cc3f48491036603946268c33183e2db4831871f0d82040a072d26b0aea15c405e926b0ae215d40724103a3963f82072c3130bd61c7c39e86c1092206cc56d8c53186a0964870842d08e502f66108c2307ea2d8a059c0b3018602f406dc2951415030e14a8a16817b1fa405e83a7052a1cf450c40bd950a283453f8a7d09d202e61bd84370cb102ce5218a41146a291407e8a3a80fb30546128c39189607e462a405f943e28fc2f08a5c803f007c219839c803f075c000803f22a6000400f805f021a051403e8a31023206e43e285f121a61c9439387b90f6a184c369805680fb017c3f68119055e06e202fc03f0002007c2cd805f062101ae8f881e0809300fc010401f873a0f6400f82890092167412881030a5a01dc19f89a280930a2415a801f051244a42b880490166341a02fd15906aa1caa00fc433003e16741288db50a5a017c19a8339032d00861c58199051209b40e381ca803f007c010404981b6268a00fc025003e0a240fa91290ae2268c136801505a64aa4084912b00c6017480b82f90132025c0698363041e130c02440258a8a0092010c28902121fb43f78a4f24e6232200fc289000249ac2b889cd0a8a09b4117839101863f92000c01f000201ac010807ba03e019c1638283012e1eba035c001003e01ac25b91eb0c0601ec20882a9027a04dc241407b803e0604035c01f0002407c0358e530b2a)))) (q (q (q (ReplayFast.packedGroup 6 0x1c745a18b3b11e61f5c3ea86ab0d8219e435a91bf08623c9410681e521920bbc17080e309ce2cbc00787430d3e061201dc0c30bc2032c916803a8197308461f8917186a314c56d85eb21ee09641b881d30e4a15f433685ff0412126c08a88608187178406180cb09c60a54506820d1421032e14a8a18818728dc521813b147501860198001003e00448739143092e43a402b8061018617842f8871f0e4a1c7436d86eb0cf21d8c065811d09c6391c793871081972c7c9168d36818701842f0807a81670fd461f407b8be200ec38f81d30db648448eb8c4c80c3030c5228a41140a496c52140578d6e001201ac01f00020334008403380020044873803316d60a5455f4033803e0004008849721d2439c8a18067073200141a685e100c202c42f8871f0e3a1aac33c803300f6217c06b8035052a22143e78b3700ae2c7201ac5f10e3e1b046248c31183a2b5c1b8857d0bfe21b424d81af08e500ce2f8871d0d6a00d4019885f052a04ca058c309000902065a48295188901ee51f8295142901860d984ce805f0c040574011803e0014000802f00b600dc0088067218a165429b82a90ef900de0d5828323760b0c15f930b006e09ca008c02f0046004202bd0f70102083407380e30c0d008e00f8849000900460088001003e02cc01790b1000a051400b85f10e4a1c7439386130da60184011842100ae060c23681691721015e5d8817c804717c439386d30e3a1ad433c87250c261c7c15681450bc2008c442805708da01ec679813b19d501ee2368145112e10e424e8cfc80af0ab403d80570eb633748648cde80f7346c49f90c91a49008e2f080231e2233b444b8d008047345468f80231a59018600280170be21c9c369871d0d6a1c94309871f0d820ab4096803301b201841508841067a1d6c4dc40618c06180424d857d08720f6c9048cee802f167473a8601002e3c1a019c5e11222352c6b085eb01f210dc38e88410d6a0a84911845a805f02cc05c8061019610cc0178421006648b4034cab708da2ad2019cba7177a21bc5e5402f8002007c030806700d20b1c1348f73054202640fb8433035e407c0598033019602e42f0807b0bd61c7c36d802f016217842f5871d0cf24bcc14a8b1f08da33ec09d8d0a816304ac20b402f8bc217ac38e86790e3e1b04355839301e24bcc42081e5110a09f43e98d311aca1e446bf80e103c610c41068f25010211c4277802f016103c64898c45181a30c460e8c4703ce3c941bd827b021e3d4a03dc001003e01840338069058e09a47b982a1086602cc06580b9002203dc2f085eb03020e5438e40698002007c0598061019602e400887e9055a051403480df00f603c414a8ab708da054a078cbb3174e0c5c5de407b82fa2f0a034c7e9006617ac39386d30e3a1ad433c871f055a051403d806901e20a540bd812081e30924078836f08da432460340f1982e432448640698d560364135887502961c444a18d4f09d2079c9798d5105020a84087806881b324f469090c91a2d01ee0a78134806701ec8dd80f500660782065c0b30172032c2f0805f00c210cc06c82950246283206cca8315262a8420c820c80c302e400f8067002202cc000814501e2036408980610be21c9439386130da604b409f8183031211b42ee8b9883133a9c5cc823b1725060e5d6875b171d04fe5e285dd02f904b65e78bc30eb62e5a030c06701b217842298067000a0d342f5871f0e4a1c7439386db0d561b0437586130cf21b4c030813f03ca22143b187d30302060c753893519f6083479280810862138c27384e501ce038c685860d025a1a740c2c0b121320b2423840b18936128424f86850162436a0c1cd390eb6338a0c0cd2b1d4e33fa09fc005069a0ab417581170eb6303c60281e71d1e4bb445082e11c520a7c1e9916a822f17842c140618e4e1b4c38e86790e4a184c38f86ab0bc20ab408b8885027e06040c1875b00c2256c6c081e725e60a04150810f2449060e682886b19f2077449941819a6634c467092f31c72131a09fc71d0cf21c7c3608d291ac235c421892f305420a34811411785d6244c6228c0d102e206461d90d324123a6c30883d30b0a064c0c5862e8227032c2f085eb0e3a19e444285eb077608b4089811702473a9c53b823b14e1045e39386d30e4a184c543875b14d9044e2f587270da61c94309871f0d561e8c5418aa3153e29d4549820d24120ffc74d8f2501020b3427683d321c2062c31880e701c61832078c01f000203c40d58283237603d415f82c3228a4c2a078c117016602e4008801f000205143f485eb0e4e1b4c38e86790e3e1aac1568123027e03c40be81131d4e054e5c883171725044e0898ba3171e054c5d0417d974a3a9c5ca40f18fd217ac38f86ab0e3a19e439386d3027e1c9430986eb0db607940a7817b01e2044a0bdcea702f633c411d8cea82f710bc21c8711093a138467d40f18cf2221402b817b1a32337443981e725da3b6c4508e9b05be0bb414083d303a2064c07840578eb2015c497417b8d6a19e407c90c90502079c691414f829e3a9c67f823b19ed053e49d8d1525564b9a09fc7e9027e2f3c5e18bbd172e054c5d9413f826a04fc699814b1aa504fe09a813f04d6052c4a18cef1a9e3a6c0f3810f0501052e21c849d1aca4ba44a4413f94ce34847338d16826b352c6b892e912a1) (ReplayFast.packedGroup 6 0x47041c6813100662e7c5d78bd117b6498c5dd4033824e00cc6c58d830472356c1a98d3a8067049c0f3803309d2011c14a8058808f34d46aa811f085e1cfa019cd111b0e357417f8d3e8023005c0128001000e122c2fd8011081215742a28109238200d40988f1d1122068c0b2816702363c4436782951d36043c1734023804a030a00bc025002e0004003848b0bf6019c00880fd0ae2008c0614025802e0004003848b0bf61e241568011028a00cc0308409005e041405c802500ae1fa42f587270da61c7433c871f0db6011c03d82a503a601f42108ab5221e2ada03ec08105420a2c03e8f1d1fba09e438a407d8b6e171403e4081a5e623c484e8b2c80fb0b040c382bc80f71fa406b8081052a13a458e87491655015e3f485eb0e3a19e439286eb0e3e1b6c06f841700ae391c40f8acd05d22b3a02bcc1d122630a4622805718750096012805e80c300cc00b8001000e122c2fd80110a8a15ec2ae810923823c743f4806100f601f42a287e90bd61c7c03087270da61c7433c87250dd61b6c0238295011a04040418ab505d22ada046c7e9021a3a9c5884083a02e4bb40f392f30afa3f241508187047e0b0203ec85f052a088a023c7e9080a011c747818080f717ac38f80df02320dbc01d80f91d4e301a030c7e901ca017a023c135178500ee6248c0d1876434c56b40338002005c03380112162001c24585fb0ae200bc07e8005069a0ab40a280330076011c14a8b5316ae2c8c28b8b30808f00cc3f485eb0e4e1b4c38e86b50cf21c94309871f052a018403d8047158207b455a4047852a1fa41fa81e50fa604344788b11165a48242638e9b01f210bc22e84a503261c44168804680f71fa456188f3023a4ba459740618fd2101201dc7e90bd61c7433c87250c261bac05e803b16e2313c6208c2b1232314c02bc1e725f210e407c857d093636e413d403b849e00ec02b83f50251015e1f18ada807702cc61e40338fd217ac3928613004a0fb2017c6fb096e0c7a012c2950aa1005e00b81d6803f0004003848b101a008200bc001000e122c01f91cf004a15c491e401181f6001e000801f000e06ac8dd803723e2439c0f040078022007c0028001000e450c24b90e721d2019c00b802f0076015c79781a7006602c42718295158e2d1c59f88f700c22cca02bc05b0e86015c0f5868480af06bc041403398ae246c5238c43184a30e456f8c5503a6391c12c821d0dc21b8c2be86b10da619bc2ff8f250412126c08a84ca805f016c01992cb096a00ba00bc0110002007c003849721d2450c873805700fa005c04880b109c6032c0468b5b1ade2f746c6807b1c8d02362718295167e10c404640cb943a2ab492d8aa681630a545ac4091852a2c9200bca47002e2b7a03ecaa51b062d3c6c383e51b1101862f38174806b315c60a8c43184a150c62540078022007c00080b1000e00d40308b15164a2cfc5ac81f9169d018601a80070002007c058801100c101ee2f284310c1d018614a807c806b00440038001003e00d403380b1000a03f40a681490047008c5ad838716b1008e14a801798ae31441f28c54800f10cc000801f006a02c40088005000e005c01180c2800f007c00280cb0a66004403d806100f6004401a8001003e02c406181f5000a032c0488b5b04362c545928b47167e2d540f385e5019a10fc3608137051e0d840038fa4819b23dc59982e501f208dc35e40cb8a0a0be41b0838e81230a5403dc011006a000400f80b10186051462b8c1518a22dcc6218c2518722b7c12c81e707fe01ec20785b508a6126c38187050c061aac360866b0cfa0a847928137040e04e413d40238122018406540178046005a048c0c3019602440d18295162a2c9418d8b54819730546128c39189645f456f40c3948e0a5450e40b1892a013c058809702861e1a058d21508a1024614a8b3e80f7315c60a8c4318722b7c61683ff04b212742074035802200d45b98061852a2b1a01ac001003e001401984b50966126c008815d0bde1b24797926b092206cc01a807b101a1aa42b786ef04ce0184150809100b2049c132830f0db21afc33c8473025d01ee0008011003e06cc248800502ba17bc3648033093600d4935807b0af6053479781270162030c06580cd09d21c448b286e706f6465c68940cd9ab6104c4b140cb92ce104c6ae40c3824e35ac1fe8d6c8163349c6a08d3b19d23a0c69f407b8002004400f81b3092200140ae85ef0d9200cc24d80351e5e49ac2b881e900c20994098807b03a62cfc2098b3280f73cbc03d913b082633d203dcd49078e35aa030c95d1ad234d42098d54806b2a2446f8a9708262a42019c15d0366129c407841d0836102c17d874b21e218142d2826e8023007c000801121ce00cc0d5806b237500ce00f80010022125c87490e700ce41c40028033006a21dc01d85f10e3e1b6c030807b052a2b0c55d8ab7103e10c416d84f70bbe2ae4027833b010a0edc0b6407b955e391c5b7406180c20a545608ac315762adc2ee813a80c32db42ee807a8077000402b801e806b00cc00f80010022125c87490e72286019c1cc8005006a018402d80b1018600ec06584e30bc20d342f892110e3e1c9438e81d303aa074436d86f10e22184c33c881f103a0b2c44282f121be2c6459e8897086a2c9c007869f10f615f47d740cb8bc2040c2f582950e3e)) (q (ReplayFast.packedGroup 6 0xa494e803a805304240028289000614c4852802904da010421e806100d2019c02a4069800a01a4247900526321dba034c00504da013436483150af637ec2fd851d0bfe134402ac71300a901863e3908f248d0106002826d25961b2487c8601204e180c107851d096a01042bd8647200a17b4329852e80830134835907b073d00ee30092c10bfd00ce5268a55149629640fc8a5080070014144800300e6000c04e8005013e0aac084801300c607d404981bd002100a6049809d037a027c155810900231c4c191400384ea000a003cf6d1ede0d446e24003800642c4003400b940e0a4c502400780060c9c00180112382002c00284932246001c89740118016000c03b806d227e113493e830d238200140e08109028207d438986d5002e01a2005c6c9000701dc03680290006450c03a83150066002c6d880110c4e44dc24585ff000f001c9504033805201b400180050512450c18a807500ee12448a180050be644dc0198dfa800701dc001912b00ca055495d8099012e034406980cf03ee083c09e80351caa01044c2896b03ce2662001c077000a0a24036802900fa000a00bd0d70b7e479c3004003800a07040fa85f302121c4c03f857720c2005c244814100060f0c1dc80ff00c203bc0f788aa8007001401d8dfb06b6000c030407f8be60c5404091370017002c6fd407d80ee0014144806d0052001403f91b1062a17cc03e85c31bf5020618a849900164bbc6fd801122461094929860080fb01fc6fd801100f901fe8ec83491b621d5203ed07b0bfd01ee03280bf0ffd016e97580a900b501d6895806500ea025c067848b251d01de014804c80db00a42a3806b800a17cc144405b81aa09c2019d1d906920d1c01984d7015600540ed8f7a805300a4002828900d609d487380050be614ec13681f500164b7428585f900da108c02d8075a2561f94032406d800a09b40fa800b01f6012c3a3804f015a056c895871700b737ec329805a80bf019404c809705ed01660e0826d0e26194c453829b119100a60028289021200a202ac65300ad012e02c82f68053017c014401d83821c4c0638e031f863e7400e8f70805317cc28092bb0a7607d4005800504da01ac32980570ca6051427980050e26016c13180ef00aa08f402581c9005101ae002877e80bf17cc28092bb0a764b840fa800b000a017c07d926b028241bc033800504da1c4c034c65300c1019e07984d50dd1018646588d111b24634453405f8be614ec002842321ce1dfa02dca49052628ca02cc0ab096a00da02bc9d51191012624890e90115011e45d829b123900fe01f8257216500fe50a825b154500f646e88c304b6232200bcdb10692480c00b403ba4a217243344037a34e17fa01ac19b01d60d3c0a38f2d028e38fc74b4033a3b20f7423d402f9c4239141128eb8805b1114450402b8802132438585b0804b13840474023a38a0002010c4910341007e1b284d6803b07f40c64017a4a2173a008c6270b7a37ea006c07500e20032007c0a50429003610b822b0f15001e04b8f9480030004003800d2286003c25b92d9002e004400e801e802f001c000800f096e0d5a007c001001a001c0078017002200768f0800503560bd48f8801a802f0004003800f002e019c002800d05ea016c002801b05aa47c40428305080e06bc1e48383015d003e00680070002003c00881ab23761f0c035401180220e72007c011000200348a18007002e041c007821503ea450c3e185451dde1e34002834d091617ec1cc84691da2021c7ee8fc91e3a41347ec81cd01ba008c8b09047004200740f04023a0ae17fc8d7832d208d003e0008007001a450c0088017020e450c3e18545091617ec1cc8469028a07d410a8eef1f923f747cf806d039a007c25d800f209a0edc23c815e801f3b440168f1d01ba0084823834b226a00541629039241a003c31c869f01d201fc01e923120a1008616791ef07a9007e2ff928d2332180a00bc011000200348a180488023003404a8006801b00440038001001a00dc25c40118002003401b839d0002001c245800d239e02e400b802106821534128819d23c2042c0d480110a5a0d8c136835b003e075a010c54504da00847fb81f51f92405c0ff8e0b024a1eb2010c3df003f00cc02f40178172005c2b88001000e122c8e7800d23c2067408581a9002249842c582910ae6070c18592dc802316942d180ae801b001c0008011001a12dc73a802e801b00440038001003e003405c8021051200fc15c816305fa072c1c582e903a640047c8878d2325008624580050bf6019c3c4805b0af610342ca853725de1eda006c01f0002001c24581090022473c2ce8e1100ee470401180a30042016c2ff80250d8e126c293852d035e0c841b18035034602440068b9f1792150c5ee400d8122003401582950a862c52015cd5f0056179c71a400d92aa05946a6835d225a0032011c007002216747088001003e470424591cf028a08c415685ff0936008c012852d064200ec14a8069157d00ee2f085eb0e4a1c7439386130d6a1b4c14a803b08b22cc4585875b165100ee5918b1b0eb62c22019c1bb01c9009602d90de8047017c01d811901be178408b8ea70872301a00fc011004a008c00f40258022005c01f802381b6001200bc5710b3a4bf4122908f256d00460008007004a005c0118011005e) (ReplayFast.packedGroup 6 0x73c02b826d03ea00dc0278b4100d22af2027c0010bee0a1402782991919013e74786e30cde080c0f3804e806f2f0c8998d708033001c2268019006e00042fb8285001a09b400980070be6001429c81f50a7e194c7f4805f1532019c1748a7280bf00042f980050a7207d401b85f7050a003413686530062004c29f805f21c600042fb8285001a17cc002853903ea00dc1368653006201e400c801307fe3fcc87a801680bf285450685431415006601b80010bee0a14006826d002617cc002853903ea14fc01d86530062006402e8543108d0176505825b1495016e12e8aea806f00042fb8285006e44ac3bf803d800217dc142816102b21ce424591c8806f01041f3401385ba00042fb828500261dfa013cf5d1df2043c75e4019a102284a009c00520e20064076912b0e26004c03c4019800217cc00285390bee0a1402081c5013200f2009c0010bee0a1440985f30a7207d4197400b8ca601e2003c0010bee0a142f980050a72001c0098027021200dc38980412526071404c80c90032003402d81f50ece0aec91e855f04ea39541ad800a80af294c14c8a12809f0a645bb403da2a600f201bc013000200142f983650a7207d429f85f7050a01e401b804f12a2255c47f891d03ce018c4ac915312660ffc7e1404f809e00042f980050a7217dc14288a3123d014e00085f3000a14e42fb82850711013e00085f7050a013c47d829911c1013e16d88a10db21b9433c84e10eba01e201bc079000217cc00285390a7e17dc142800d120624844ad896103ce014c47a4013800217dc13a80010be6009c00381090bee0a140e0871300f2001429c81f50ca600042f98027000e04242fb828503821c4c03e8079000a14e40fa800d003a1804121807f0e1e02d414988ae800f001400085f306be4a12002c0010bee000c0038057001a001400085f3000e151c873842300260cc42fb800301020a1425c807525ba37ec8b38037009e0642009c0010bee000c00282850be600342a38081002601040e28099007a4b7402bc4b1250900f600085f7050a006600682f6802701d400b4005800217dc13a80010bee0a1400681c1000e004c00280190be6151c0fa826d25ba017c3294019800217cc013801785ba1c4a009c0010bee0a1444d4005800a001e0408010800b00042fb8275000217dc14281c1001a00c40c68005002617cc2a384f303ea005c21186cb017e15e40368f4d1eaa3d7400381c9016e0ef47284017800217dc14281c1001a00c403c818d000a17cc2a380170cea3dc420080671d5625ea00bc1791ee1004e006839907f601da006c00100ca1dfc040800125ca450c0408001008e0a1c032803d0bf6005c24a80130032024c04f92ad00ba437c15d800d0b7a15040ec83aa807b000401e85f2809f3f1c8e48602807b17e40008047050e01942a085c30b6e000c8b68e590bfe00f431a804f00ad005e8a18001008e0a1c03285fb247a018424a83d900d6150400b807506b61fb4019408184ea011a03fc8930f9901f600088a30652241a029c25703a6014a03dce031e320444767407991860a54463407788463dc2039c0fb0e8d0016002897305362922017ca0d005e233a037c4d310f101b683b850a80cf019c58d406b8be60002034d20b23ad019e14a8c1a80cb428400240638afe09742c040618d7207d202cc06f079a0e6c35240578f6617ea02ac25903a61daa029c6331d1d013e02081c4809b03cc389402f80f200bc15b40478bee000201fc287000500ee01f8c9114aa0964576402786ce4aea008c0010be6000413b828705ba011c00882850a7214d42988003009a4a143a180a708c247740ec817f0982180400e803d038a0194215871311364ae4013801b8076015a008c285050e006c049809d013e01cc0de805d21be0aac008404780020a1c0238af70005011e29c83350a4900f604c8097055500ee01d803d11c901060bb83d0807b097412b88f48077096412b8920806b0a4c51b402b94de29f45468a8f03f22a2a00ed1e70482025c1384003800a0a240018457003a42c413a806b003a01d4002802b02ae03042fd90e910260ecc1e28215009e058494a80fb038a395404c90df0ca6002a015c0050512000c29a801d021201d4015908f0a42147401d804d007a0104300821502a2479c329803500ad01061f084230e1241c41e080ec807b14d4902856d01764804329403b800600ac28e8521211e00141448535003a042403a80730922013407d92cb0f961804027834302b64c34064801500ce17d402480270ca600f401ac053064a2a3c07c8a2c8057001414480030a6a007403a8073005601346fd8423110241c41d6816c80570014144801d00ea01cc248804d1bf61f2c033815a803b09d400e40299d7637740888ef4803b001414485f3000a0a2400190a50a6200a40e0801d2256019403192bb0132025c04d80d1002a113486f813d0c96083c2be80ff1caa262c4c7899d132e1bf44ca401d800a00a40848289000614c4852802b1d32452421180350e0e007201ad0a50846001487c90df003900ae02680050382429438980590e0e244430086030afa167424d8047005624fc4a28f4112c900a60018005051214c43648029225601940aa92bb017e01ec04c809701a2033c2fc8485027a05bc107804d006a028472a898f132e3cec4cd4029800a))) (q (q (ReplayFast.packedGroup 5 0x4c005839920d6166c00783c500960db411487ab0ca60b140188079002a01ec75a8eb31d9a36ac1e6863a802b00a47ec807b0036031442380e301ce00746eb8db31bee38046dd80450031002e00085f30006194c0008047000a008c2f982dd23ba00fc29f800b001200e418e82c505b600440098071069a01cc001828501f6003401880790e26032443c902b009212cc0108215005600cc1148035074e00a47ec807b0526007c51f802d1481002e0238001000a008c00882dd23ba00fc004807306da1eac00a800b09223fba00fc0e301ce006c130801d1bae36cc6e78e0103920f34021401d875e07342ec401b9df204446f0401982d60162005c001004617cc00180890192005c005401387ba1a441b64009808e0004002802305ba477401f8073002203ec009800907ba3bdc79a836c8027011c000800500460a14006848f200a166c0af8e7d0095002600080050046011c2f982dd23ba003c01f80730006002400c8d070bf2194c0af801f0936004a00cc001000a008c02385f305ba4774007803f0a7e00440018285001a012c2bd837924d6126c32980128013000401185f305ba000c007865300f239540048a0a802701e40178e551406283c311896a800700040238005004607d494e90bf0e46000a002c001238a0012003c00d063200741218600800b004c00380010be6001429c81f50a7e17dc142800d04da00640e782dd006e009400d803b04b2014c02783ff21aa1c0c38286db0cd6475c101820903ce013447f404f853231c402a8b74809b01440278ff28077003400085f30bee0a14002853f0a7207d400380130032073c16e8037004a006c01d829914ad00ee00680010be617dc14280050a7e14e40fa8007002600640e782dd006e009400d803b009a475c14c8a54809b1b6c381829925fe292a01dc037004a00640e780130002001429f85f7050a003401d805d23ae0ffc37086db0da61c0c81792088037006c03c8a0b142a281c50b819523ae11fc370401b80362c3c01d8b49157e417497f866f0e19006e00d8b1115de0ffc12e84fb05d21fdc2288b1e8037475c37186db0cde1c0c02b81e70406013400d4057956a0f3c558404d875e0812012c0010bee001429f801905ba073c009800d000e17cc29c8285006200945a98ac511ea2d3427091d703ce179436c86e30dca19bc976851b040a15f419080510bfe01341b64025853232445bd8c971242079c0128415064201441b6804fa1ea1c4a01bc001000a14fc00685f30a7217dc1428057006e35d45a28d79178e1bb46474037800217dc1428057006e096402d4037800217cc2fb8285000a14fc29c800d0032) (ReplayFast.packedGroup 2 0x11c14280050046010443c81bd09a2057a004c001008e008c0018285225600f444d40038002011c00280230be60b748ee803f00060a14004806f083a005c03c86530002011c2f98285230a47e430040098002011c142800d04da011c0008005004617cc16e91dd007e0d34039801100060a14262800d0012)) (q (ReplayFast.packedGroup 1 0xfc0018369000e024c04c81730efd001e0238001000a008c001912b00e6002c01e82dd050a001c007800d0012009c72a80ff133a05c44c4400b8002) (ReplayFast.packedGroup 0 0x11c13a80050d9200040028023008e17cc14282dd23ba))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok26933 : (runProg 6 (evenMask 217) (s26933,get4 s26933 0) p26933).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.H2 := by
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
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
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
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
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
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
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
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z444 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z455 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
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
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z578 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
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
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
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
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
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
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z868 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z880 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z928 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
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
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1714 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1718 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1731 := (m.upC 33 0 [37, 49, 1] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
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
  have Z1765 := (m.sepC 34 (by decide))
  have Z1767 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1803 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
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
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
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
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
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
  have Z2030 := (m.sepC 39 (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2043 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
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
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2091 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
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
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2515 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2516 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2521 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2522 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2524 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2525 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2605 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2625 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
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
  have Z2738 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2748 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2749 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2755 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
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
  have Z2837 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2838 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2853 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2856 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2857 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2859 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2860 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2862 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2864 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2865 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2866 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2868 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2869 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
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
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2953 := (m.upC 56 1 [57, 24] (by decide))
  have Z2960 := (m.upC 56 1 [60, 24] (by decide))
  have Z2962 := (m.upC 56 1 [48, 24] (by decide))
  have Z2963 := (m.upC 56 1 [40, 24] (by decide))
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
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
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
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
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
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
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
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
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
  have Z3918 := (m.poolC true [28] [2, 4] 0 1 (by decide))
  have Z3939 := (m.poolC true [42] [2, 4] 1 0 (by decide))
  have Z3947 := (m.poolC true [47] [2, 4] 1 0 (by decide))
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
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4011 := (m.poolC true [11, 41] [4] 0 0 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4018 := (m.poolC true [11, 44] [2] 1 0 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4026 := (m.poolC true [11, 49] [2] 1 0 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4038 := (m.poolC true [11, 55] [2] 1 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4044 := (m.poolC true [11, 59] [4] 0 1 (by decide))
  have Z4050 := (m.poolC true [13, 19] [2] 1 0 (by decide))
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4062 := (m.poolC true [13, 26] [2] 1 0 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4074 := (m.poolC true [13, 35] [2] 1 0 (by decide))
  have Z4078 := (m.poolC true [13, 37] [2] 1 0 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4086 := (m.poolC true [13, 42] [2] 1 0 (by decide))
  have Z4090 := (m.poolC true [13, 44] [2] 1 0 (by decide))
  have Z4094 := (m.poolC true [13, 47] [2] 1 0 (by decide))
  have Z4098 := (m.poolC true [13, 49] [2] 1 0 (by decide))
  have Z4102 := (m.poolC true [13, 50] [2] 1 0 (by decide))
  have Z4110 := (m.poolC true [13, 55] [2] 1 0 (by decide))
  have Z4112 := (m.poolC true [13, 55] [4] 0 1 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4122 := (m.poolC true [19, 21] [2] 1 0 (by decide))
  have Z4124 := (m.poolC true [19, 21] [4] 0 1 (by decide))
  have Z4130 := (m.poolC true [19, 26] [2] 1 0 (by decide))
  have Z4136 := (m.poolC true [19, 28] [4] 0 1 (by decide))
  have Z4138 := (m.poolC true [19, 31] [2] 1 0 (by decide))
  have Z4140 := (m.poolC true [19, 31] [4] 0 1 (by decide))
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
  have Z4182 := (m.poolC true [19, 59] [2] 1 0 (by decide))
  have Z4194 := (m.poolC true [21, 26] [2] 1 0 (by decide))
  have Z4196 := (m.poolC true [21, 26] [4] 0 1 (by decide))
  have Z4197 := (m.poolC true [21, 28] [2] 0 0 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4201 := (m.poolC true [21, 31] [2] 0 0 (by decide))
  have Z4202 := (m.poolC true [21, 31] [2] 1 0 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4204 := (m.poolC true [21, 31] [4] 0 1 (by decide))
  have Z4206 := (m.poolC true [21, 35] [2] 1 0 (by decide))
  have Z4212 := (m.poolC true [21, 37] [4] 0 1 (by decide))
  have Z4214 := (m.poolC true [21, 41] [2] 1 0 (by decide))
  have Z4216 := (m.poolC true [21, 41] [4] 0 1 (by decide))
  have Z4218 := (m.poolC true [21, 42] [2] 1 0 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4226 := (m.poolC true [21, 47] [2] 1 0 (by decide))
  have Z4228 := (m.poolC true [21, 47] [4] 0 1 (by decide))
  have Z4230 := (m.poolC true [21, 49] [2] 1 0 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4233 := (m.poolC true [21, 50] [2] 0 0 (by decide))
  have Z4235 := (m.poolC true [21, 50] [4] 0 0 (by decide))
  have Z4237 := (m.poolC true [21, 52] [2] 0 0 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4242 := (m.poolC true [21, 55] [2] 1 0 (by decide))
  have Z4244 := (m.poolC true [21, 55] [4] 0 1 (by decide))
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
  have Z4353 := (m.poolC true [26, 52] [2] 0 0 (by decide))
  have Z4354 := (m.poolC true [26, 52] [2] 1 0 (by decide))
  have Z4355 := (m.poolC true [26, 52] [4] 0 0 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4358 := (m.poolC true [26, 55] [2] 1 0 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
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
  have Z4400 := (m.poolC true [28, 49] [4] 0 1 (by decide))
  have Z4403 := (m.poolC true [28, 50] [4] 0 0 (by decide))
  have Z4404 := (m.poolC true [28, 50] [4] 0 1 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4412 := (m.poolC true [28, 55] [4] 0 1 (by decide))
  have Z4414 := (m.poolC true [28, 59] [2] 1 0 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4421 := (m.poolC true [31, 35] [2] 0 0 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4423 := (m.poolC true [31, 35] [4] 0 0 (by decide))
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
  have Z4454 := (m.poolC true [31, 52] [2] 1 0 (by decide))
  have Z4456 := (m.poolC true [31, 52] [4] 0 1 (by decide))
  have Z4458 := (m.poolC true [31, 55] [2] 1 0 (by decide))
  have Z4460 := (m.poolC true [31, 55] [4] 0 1 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4476 := (m.poolC true [35, 41] [4] 0 1 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4484 := (m.poolC true [35, 44] [4] 0 1 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4498 := (m.poolC true [35, 52] [2] 1 0 (by decide))
  have Z4502 := (m.poolC true [35, 55] [2] 1 0 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4518 := (m.poolC true [37, 42] [2] 1 0 (by decide))
  have Z4526 := (m.poolC true [37, 47] [2] 1 0 (by decide))
  have Z4531 := (m.poolC true [37, 49] [4] 0 0 (by decide))
  have Z4534 := (m.poolC true [37, 50] [2] 1 0 (by decide))
  have Z4542 := (m.poolC true [37, 55] [2] 1 0 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4555 := (m.poolC true [41, 42] [4] 0 0 (by decide))
  have Z4578 := (m.poolC true [41, 55] [2] 1 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4598 := (m.poolC true [42, 49] [2] 1 0 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4610 := (m.poolC true [42, 55] [2] 1 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4622 := (m.poolC true [44, 47] [2] 1 0 (by decide))
  have Z4638 := (m.poolC true [44, 55] [2] 1 0 (by decide))
  have Z4642 := (m.poolC true [44, 59] [2] 1 0 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4658 := (m.poolC true [47, 52] [2] 1 0 (by decide))
  have Z4662 := (m.poolC true [47, 55] [2] 1 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4674 := (m.poolC true [49, 50] [2] 1 0 (by decide))
  have Z4682 := (m.poolC true [49, 55] [2] 1 0 (by decide))
  have Z4694 := (m.poolC true [50, 52] [2] 1 0 (by decide))
  have Z4698 := (m.poolC true [50, 55] [2] 1 0 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4710 := (m.poolC true [52, 55] [2] 1 0 (by decide))
  have Z4722 := (m.poolC true [55, 59] [2] 1 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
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
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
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
  have Z4765 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [11, 21, 50] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [11, 21, 52] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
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
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [11, 31, 50] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [11, 37, 50] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [11, 44, 50] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [11, 49, 52] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [11, 50, 52] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [11, 50, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [11, 52, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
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
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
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
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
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
  have Z5090 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [19, 26, 50] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [19, 26, 52] [] 0 0 (by decide))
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
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [19, 35, 52] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [19, 37, 50] [] 0 0 (by decide))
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
  have Z5161 := (m.poolC true [19, 42, 52] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [19, 44, 49] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [19, 44, 52] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [19, 49, 52] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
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
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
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
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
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
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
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
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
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
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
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
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [35, 44, 50] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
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
  have Z5718 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [37, 42, 52] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [37, 50, 52] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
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
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 52] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 52] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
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
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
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
  have Z6887 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 43, 54] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [10, 20, 39] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 20, 43] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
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
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 27] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [12, 18, 51] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [12, 33, 43] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [12, 34, 43] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 36, 43] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 36] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 30, 34] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 20, 33] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [18, 20, 39] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 36, 43] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [20, 34, 43] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [20, 36, 43] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [23, 36, 43] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 36, 43] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 36, 43] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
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
  have u89 := posOk (f:=f) (i:=89) ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mpr h89)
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
  have u25 := (R u89 Z1235 89)
  have u26 := (R u90 Z1288 90)
  have u57 := Z2931
  have u121 := Z2932
  have u122 := (R u121 (R u89 Z2953 89) 121)
  have u125 := (R u121 (R u89 Z2960 89) 121)
  have u113 := (R u121 (R u89 Z2962 89) 121)
  have u105 := (R u121 (R u89 Z2963 89) 121)
  have u62 := Z3177
  have u126 := Z3178
  have u58 := (R u62 (R u30 Z3190 30) 62)
  have u63 := (R u127 Z3211 127)
  have u91 := (R u121 (R u90 (R u89 Z1265 89) 90) 121)
  have u93 := (R u121 (R u90 (R u89 Z1268 89) 90) 121)
  have u81 := (R u121 (R u90 (R u89 Z1270 89) 90) 121)
  have u73 := (R u121 (R u90 (R u89 Z1271 89) 90) 121)
  have good : Claims4 f s26933 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),(R Z4358 u91 91),(R (R (R Z7744 u28 28) u44 44) u108 108),(R u1 Z4 1)⟩,⟨Z982,Z5054,Z982,Z982⟩,⟨Z2047,(R Z5528 u93 93),Z2047,Z2047⟩,⟨(R (R u127 (R (R Z3259 u123 123) u125 125) 127) u128 128),(R (R Z6870 u44 44) u108 108),(R (R u127 (R (R Z3259 u123 123) u125 125) 127) u128 128),(R (R u127 (R (R Z3259 u123 123) u125 125) 127) u128 128)⟩⟩,⟨⟨Z270,Z4610,Z270,Z270⟩,⟨(R (R Z1365 u25 25) u28 28),(R Z5150 u84 84),(R (R Z1365 u25 25) u28 28),(R (R Z1365 u25 25) u28 28)⟩,⟨(R (R Z2346 u105 105) u125 125),Z5617,(R (R Z2346 u105 105) u125 125),(R (R Z2346 u105 105) u125 125)⟩,⟨Z3599,(R (R (R Z7032 u44 44) u52 52) u108 108),Z3599,Z3599⟩⟩,⟨⟨Z515,(R Z4809 u91 91),Z515,Z515⟩,⟨Z1749,(R Z5252 u86 86),Z1749,Z1749⟩,⟨Z2602,Z5734,Z2602,Z2602⟩,⟨Z3826,(R (R (R Z7253 u28 28) u44 44) u108 108),Z3826,Z3826⟩⟩,⟨⟨(R u71 Z748 71),(R Z4918 u84 84),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1898,(R Z5445 u91 91),Z1898,Z1898⟩,⟨Z2828,Z5854,Z2828,Z2828⟩,⟨Z4102,(R Z7499 u52 52),Z4102,Z4102⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z4408 u93 93),(R Z7774 u52 52),(R u1 Z37 1)⟩,⟨(R u30 Z1084 30),(R (R Z5090 u84 84) u91 91),(R u30 Z1084 30),(R u30 Z1084 30)⟩,⟨Z2076,(R Z5547 u93 93),Z2076,Z2076⟩,⟨Z3357,(R (R (R Z6897 u44 44) u74 74) u108 108),Z3357,Z3357⟩⟩,⟨⟨(R u71 Z326 71),Z4710,(R u71 Z326 71),(R u71 Z326 71)⟩,⟨Z1553,(R Z5179 u84 84),Z1553,Z1553⟩,⟨Z2405,Z5657,Z2405,Z2405⟩,⟨Z3672,(R (R Z7072 u28 28) u74 74),Z3672,Z3672⟩⟩,⟨⟨Z577,Z4835,Z577,Z577⟩,⟨Z1765,(R Z5273 u86 86),Z1765,Z1765⟩,⟨Z2649,Z5762,Z2649,Z2649⟩,⟨Z3860,Z7293,Z3860,Z3860⟩⟩,⟨⟨Z788,(R (R Z4952 u91 91) u93 93),Z788,Z788⟩,⟨Z1937,(R Z5464 u91 91),Z1937,Z1937⟩,⟨Z2864,Z6726,Z2864,Z2864⟩,⟨(R Z4166 u84 84),(R Z7568 u28 28),(R Z4166 u84 84),(R Z4166 u84 84)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z4440,(R (R Z7823 u44 44) u108 108),(R u7 (R u1 Z89 1) 7)⟩,⟨(R u71 Z1163 71),(R (R Z5110 u84 84) u93 93),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R (R (R Z2157 u44 44) u46 46) u58 58),(R Z5569 u93 93),(R (R (R Z2157 u44 44) u46 46) u58 58),(R (R (R Z2157 u44 44) u46 46) u58 58)⟩,⟨Z3422,(R (R Z6928 u44 44) u108 108),Z3422,Z3422⟩⟩,⟨⟨(R u7 Z342 7),Z4749,(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R (R Z1656 u94 94) u128 128),(R (R Z5217 u86 86) u91 91),(R (R Z1656 u94 94) u128 128),(R (R Z1656 u94 94) u128 128)⟩,⟨(R u127 Z2446 127),Z5683,(R u127 Z2446 127),(R u127 Z2446 127)⟩,⟨Z3735,(R (R (R (R Z7133 u28 28) u44 44) u74 74) u108 108),Z3735,Z3735⟩⟩,⟨⟨(R (R Z650 u73 73) u93 93),Z4866,(R (R Z650 u73 73) u93 93),(R (R Z650 u73 73) u93 93)⟩,⟨Z1808,(R Z5293 u86 86),Z1808,Z1808⟩,⟨Z2709,Z5786,Z2709,Z2709⟩,⟨Z3955,(R (R Z7379 u44 44) u108 108),Z3955,Z3955⟩⟩,⟨⟨Z807,(R Z4973 u93 93),Z807,Z807⟩,⟨Z1966,(R Z5485 u91 91),Z1966,Z1966⟩,⟨Z2914,Z6782,Z2914,Z2914⟩,⟨(R Z4214 u86 86),(R Z7621 u52 52),(R Z4214 u86 86),(R Z4214 u86 86)⟩⟩⟩,⟨⟨⟨(R Z190 u84 84),Z4498,(R Z190 u84 84),(R Z190 u84 84)⟩,⟨Z1202,(R Z5129 u84 84),Z1202,Z1202⟩,⟨(R (R (R Z2238 u105 105) u108 108) u123 123),Z5592,(R (R (R Z2238 u105 105) u108 108) u123 123),(R (R (R Z2238 u105 105) u108 108) u123 123)⟩,⟨Z3495,(R Z6980 u52 52),Z3495,Z3495⟩⟩,⟨⟨(R u1 Z402 1),(R (R Z4769 u86 86) u91 91),(R u1 Z402 1),(R u1 Z402 1)⟩,⟨Z1720,(R Z5235 u86 86),Z1720,Z1720⟩,⟨(R u57 Z2509 57),Z5711,(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3782,(R Z7200 u52 52),Z3782,Z3782⟩⟩,⟨⟨(R (R Z704 u74 74) u94 94),Z4895,(R (R Z704 u74 74) u94 94),(R (R Z704 u74 74) u94 94)⟩,⟨Z1850,(R (R Z5420 u91 91) u93 93),Z1850,Z1850⟩,⟨Z2755,Z5817,Z2755,Z2755⟩,⟨Z4026,(R Z7444 u28 28),Z4026,Z4026⟩⟩,⟨⟨(R (R (R Z913 u81 81) u84 84) u86 86),Z5010,(R (R (R Z913 u81 81) u84 84) u86 86),(R (R (R Z913 u81 81) u84 84) u86 86)⟩,⟨(R u71 Z2010 71),(R Z5510 u93 93),(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨(R u57 Z3022 57),(R (R Z6835 u44 44) u108 108),(R u57 Z3022 57),(R u57 Z3022 57)⟩,⟨(R Z4248 u86 86),(R Z7692 u28 28),(R Z4248 u86 86),(R Z4248 u86 86)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R Z4380 u93 93),(R (R Z7752 u28 28) u52 52),(R u1 Z12 1)⟩,⟨(R (R Z996 u28 28) u52 52),(R (R Z5061 u84 84) u86 86),(R (R Z996 u28 28) u52 52),(R (R Z996 u28 28) u52 52)⟩,⟨Z2058,(R Z5534 u93 93),Z2058,Z2058⟩,⟨Z3318,(R (R Z6878 u44 44) u108 108),Z3318,Z3318⟩⟩,⟨⟨Z295,Z4642,Z295,Z295⟩,⟨(R (R Z1445 u84 84) u91 91),(R Z5155 u84 84),(R (R Z1445 u84 84) u91 91),(R (R Z1445 u84 84) u91 91)⟩,⟨(R u126 Z2382 126),Z5626,(R u126 Z2382 126),(R u126 Z2382 126)⟩,⟨Z3620,(R (R Z7051 u52 52) u74 74),Z3620,Z3620⟩⟩,⟨⟨(R (R Z543 u73 73) u91 91),(R Z4814 u93 93),(R (R Z543 u73 73) u91 91),(R (R Z543 u73 73) u91 91)⟩,⟨Z1753,(R Z5258 u86 86),Z1753,Z1753⟩,⟨(R (R Z2610 u113 113) u122 122),Z5741,(R (R Z2610 u113 113) u122 122),(R (R Z2610 u113 113) u122 122)⟩,⟨Z3830,Z7266,Z3830,Z3830⟩⟩,⟨⟨Z764,(R Z4924 u86 86),Z764,Z764⟩,⟨Z1905,(R Z5450 u91 91),Z1905,Z1905⟩,⟨Z2838,Z5860,Z2838,Z2838⟩,⟨(R (R Z4122 u84 84) u86 86),(R Z7512 u28 28),(R (R Z4122 u84 84) u86 86),(R (R Z4122 u84 84) u86 86)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4421,(R (R (R Z7792 u44 44) u52 52) u108 108),(R u1 Z41 1)⟩,⟨Z1129,(R (R Z5096 u84 84) u91 91),Z1129,Z1129⟩,⟨Z2080,(R Z5553 u93 93),Z2080,Z2080⟩,⟨Z3376,Z6906,Z3376,Z3376⟩⟩,⟨⟨(R u71 Z330 71),(R Z4734 u86 86),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R u127 Z1589 127),(R Z5187 u84 84),(R u127 Z1589 127),(R u127 Z1589 127)⟩,⟨Z2428,Z5663,Z2428,Z2428⟩,⟨Z3707,(R Z7077 u74 74),Z3707,Z3707⟩⟩,⟨⟨(R (R Z594 u74 74) u108 108),Z4842,(R (R Z594 u74 74) u108 108),(R (R Z594 u74 74) u108 108)⟩,⟨Z1779,(R Z5278 u86 86),Z1779,Z1779⟩,⟨(R (R Z2663 u113 113) u123 123),Z5768,(R (R Z2663 u113 113) u123 123),(R (R Z2663 u113 113) u123 123)⟩,⟨Z3864,Z7299,Z3864,Z3864⟩⟩,⟨⟨Z795,(R Z4957 u91 91),Z795,Z795⟩,⟨Z1951,(R Z5468 u91 91),Z1951,Z1951⟩,⟨(R u127 Z2869 127),(R (R Z6738 u28 28) u74 74),(R u127 Z2869 127),(R u127 Z2869 127)⟩,⟨(R Z4178 u84 84),Z7581,(R Z4178 u84 84),(R Z4178 u84 84)⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z4454,(R (R Z7829 u44 44) u108 108),(R u71 (R u65 Z115 65) 71)⟩,⟨(R u71 Z1171 71),(R Z5115 u84 84),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R (R (R Z2183 u105 105) u108 108) u122 122),(R Z5574 u93 93),(R (R (R Z2183 u105 105) u108 108) u122 122),(R (R (R Z2183 u105 105) u108 108) u122 122)⟩,⟨Z3428,Z6937,Z3428,Z3428⟩⟩,⟨⟨(R u71 Z362 71),(R Z4755 u84 84),(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R u1 Z1666 1),(R (R Z5222 u86 86) u93 93),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R (R (R Z2475 u44 44) u46 46) u64 64),Z5691,(R (R (R Z2475 u44 44) u46 46) u64 64),(R (R (R Z2475 u44 44) u46 46) u64 64)⟩,⟨Z3756,(R (R (R Z7154 u44 44) u74 74) u108 108),Z3756,Z3756⟩⟩,⟨⟨Z654,Z4877,Z654,Z654⟩,⟨Z1816,(R Z5298 u86 86),Z1816,Z1816⟩,⟨(R Z2716 u84 84),Z5794,(R Z2716 u84 84),(R Z2716 u84 84)⟩,⟨(R Z3982 u86 86),Z7398,(R Z3982 u86 86),(R Z3982 u86 86)⟩⟩,⟨⟨(R u1 Z814 1),(R Z4977 u93 93),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1972,(R Z5492 u91 91),Z1972,Z1972⟩,⟨Z2923,Z6794,Z2923,Z2923⟩,⟨(R Z4226 u86 86),(R (R (R Z7628 u44 44) u52 52) u108 108),(R Z4226 u86 86),(R Z4226 u86 86)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z4526,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨Z1228,(R Z5134 u84 84),Z1228,Z1228⟩,⟨Z2295,Z5596,Z2295,Z2295⟩,⟨Z3509,(R Z6990 u52 52),Z3509,Z3509⟩⟩,⟨⟨(R Z461 u26 26),(R Z4773 u86 86),(R Z461 u26 26),(R Z461 u26 26)⟩,⟨Z1729,(R Z5239 u86 86),Z1729,Z1729⟩,⟨(R u57 Z2518 57),Z5715,(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3787,Z7208,Z3787,Z3787⟩⟩,⟨⟨(R u7 Z714 7),Z4901,(R u7 Z714 7),(R u7 Z714 7)⟩,⟨Z1863,(R (R Z5424 u91 91) u93 93),Z1863,Z1863⟩,⟨(R Z2769 u125 125),Z5826,(R Z2769 u125 125),(R Z2769 u125 125)⟩,⟨Z4044,Z7454,Z4044,Z4044⟩⟩,⟨⟨Z928,Z5019,Z928,Z928⟩,⟨(R u71 Z2018 71),(R Z5514 u93 93),(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨Z3071,(R Z6841 u28 28),Z3071,Z3071⟩,⟨(R Z4322 u91 91),(R (R Z7708 u44 44) u108 108),(R Z4322 u91 91),(R Z4322 u91 91)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z4392 u93 93),(R (R (R Z7759 u28 28) u44 44) u108 108),(R u65 Z19 65)⟩,⟨(R (R Z1072 u81 81) u86 86),(R (R Z5065 u84 84) u86 86),(R (R Z1072 u81 81) u86 86),(R (R Z1072 u81 81) u86 86)⟩,⟨Z2068,(R Z5538 u93 93),Z2068,Z2068⟩,⟨Z3327,(R Z6887 u74 74),Z3327,Z3327⟩⟩,⟨⟨(R u7 Z317 7),Z4662,(R u7 Z317 7),(R u7 Z317 7)⟩,⟨Z1461,(R Z5163 u84 84),Z1461,Z1461⟩,⟨(R u126 Z2390 126),Z5640,(R u126 Z2390 126),(R u126 Z2390 126)⟩,⟨Z3645,(R Z7059 u74 74),Z3645,Z3645⟩⟩,⟨⟨Z548,(R Z4819 u93 93),Z548,Z548⟩,⟨Z1757,(R Z5263 u86 86),Z1757,Z1757⟩,⟨Z2625,Z5748,Z2625,Z2625⟩,⟨Z3835,Z7275,Z3835,Z3835⟩⟩,⟨⟨Z774,(R Z4928 u86 86),Z774,Z774⟩,⟨Z1920,(R Z5455 u91 91),Z1920,Z1920⟩,⟨(R u127 Z2853 127),(R Z6713 u74 74),(R u127 Z2853 127),(R u127 Z2853 127)⟩,⟨(R Z4138 u84 84),(R (R (R Z7527 u28 28) u44 44) u108 108),(R Z4138 u84 84),(R Z4138 u84 84)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4426,(R Z7806 u52 52),(R u65 Z62 65)⟩,⟨(R u7 Z1139 7),(R (R Z5102 u84 84) u93 93),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u57 Z2089 57),(R Z5560 u93 93),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨Z3385,(R (R Z6913 u44 44) u108 108),Z3385,Z3385⟩⟩,⟨⟨Z334,Z4739,Z334,Z334⟩,⟨(R (R Z1631 u28 28) u64 64),(R (R Z5209 u86 86) u91 91),(R (R Z1631 u28 28) u64 64),(R (R Z1631 u28 28) u64 64)⟩,⟨Z2434,Z5667,Z2434,Z2434⟩,⟨Z3713,(R Z7084 u74 74),Z3713,Z3713⟩⟩,⟨⟨Z599,Z4852,Z599,Z599⟩,⟨Z1791,(R Z5282 u86 86),Z1791,Z1791⟩,⟨Z2694,Z5774,Z2694,Z2694⟩,⟨Z3881,Z7304,Z3881,Z3881⟩⟩,⟨⟨Z799,(R Z4962 u91 91),Z799,Z799⟩,⟨Z1955,(R Z5474 u91 91),Z1955,Z1955⟩,⟨(R (R (R Z2899 u52 52) u54 54) u64 64),(R Z6754 u28 28),(R (R (R Z2899 u52 52) u54 54) u64 64),(R (R (R Z2899 u52 52) u54 54) u64 64)⟩,⟨(R (R Z4197 u86 86) u93 93),(R Z7591 u28 28),(R (R Z4197 u86 86) u93 93),(R (R Z4197 u86 86) u93 93)⟩⟩⟩,⟨⟨⟨Z141,Z4462,(R (R (R Z7844 u44 44) u52 52) u108 108),Z141⟩,⟨Z1177,(R Z5119 u84 84),Z1177,Z1177⟩,⟨(R (R (R Z2188 u74 74) u108 108) u122 122),(R Z5579 u93 93),(R (R (R Z2188 u74 74) u108 108) u122 122),(R (R (R Z2188 u74 74) u108 108) u122 122)⟩,⟨Z3445,(R (R Z6942 u44 44) u108 108),Z3445,Z3445⟩⟩,⟨⟨(R u71 Z366 71),(R Z4759 u84 84),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R u1 Z1675 1),(R (R Z5226 u86 86) u93 93),(R u1 Z1675 1),(R u1 Z1675 1)⟩,⟨Z2484,Z5696,Z2484,Z2484⟩,⟨Z3760,(R (R (R (R Z7168 u44 44) u52 52) u74 74) u108 108),Z3760,Z3760⟩⟩,⟨⟨Z663,Z4883,Z663,Z663⟩,⟨Z1822,(R Z5303 u86 86),Z1822,Z1822⟩,⟨Z2735,Z5803,Z2735,Z2735⟩,⟨(R Z3996 u93 93),Z7416,(R Z3996 u93 93),(R Z3996 u93 93)⟩⟩,⟨⟨Z868,Z4989,Z868,Z868⟩,⟨(R u7 Z1986 7),(R Z5497 u91 91),(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R Z2929 u128 128),(R Z6804 u52 52),(R Z2929 u128 128),(R Z2929 u128 128)⟩,⟨(R Z4233 u86 86),(R (R (R Z7648 u28 28) u44 44) u108 108),(R Z4233 u86 86),(R Z4233 u86 86)⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),Z4554,(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R Z1233 u84 84),(R Z5140 u84 84),(R Z1233 u84 84),(R Z1233 u84 84)⟩,⟨(R (R Z2316 u46 46) u61 61),Z5602,(R (R Z2316 u46 46) u61 61),(R (R Z2316 u46 46) u61 61)⟩,⟨Z3521,(R (R (R Z6997 u28 28) u44 44) u108 108),Z3521,Z3521⟩⟩,⟨⟨Z496,(R Z4779 u86 86),Z496,Z496⟩,⟨Z1734,(R Z5243 u86 86),Z1734,Z1734⟩,⟨(R u57 Z2525 57),Z5720,(R u57 Z2525 57),(R u57 Z2525 57)⟩,⟨Z3803,Z7227,Z3803,Z3803⟩⟩,⟨⟨(R u7 Z723 7),(R Z4908 u84 84),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R Z1868 u108 108),(R (R Z5428 u91 91) u93 93),(R Z1868 u108 108),(R Z1868 u108 108)⟩,⟨(R u126 Z2803 126),Z5838,(R u126 Z2803 126),(R u126 Z2803 126)⟩,⟨(R Z4068 u93 93),(R (R Z7479 u44 44) u108 108),(R Z4068 u93 93),(R Z4068 u93 93)⟩⟩,⟨⟨Z940,Z5033,Z940,Z940⟩,⟨(R u71 Z2023 71),(R Z5518 u93 93),(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R (R (R (R (R Z3097 u28 28) u44 44) u52 52) u58 58) u64 64),(R (R Z6852 u44 44) u108 108),(R (R (R (R (R Z3097 u28 28) u44 44) u52 52) u58 58) u64 64),(R (R (R (R (R Z3097 u28 28) u44 44) u52 52) u58 58) u64 64)⟩,⟨(R Z4338 u91 91),(R (R Z7719 u44 44) u108 108),(R Z4338 u91 91),(R Z4338 u91 91)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),(R Z4399 u93 93),(R (R (R Z7765 u28 28) u44 44) u108 108),(R u65 Z30 65)⟩,⟨(R u30 Z1078 30),(R (R Z5069 u84 84) u86 86),(R u30 Z1078 30),(R u30 Z1078 30)⟩,⟨Z2072,(R Z5543 u93 93),Z2072,Z2072⟩,⟨Z3351,(R Z6893 u74 74),Z3351,Z3351⟩⟩,⟨⟨(R u71 Z321 71),Z4682,(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R u62 (R u30 Z1515 30) 62),(R Z5172 u84 84),(R u62 (R u30 Z1515 30) 62),(R u62 (R u30 Z1515 30) 62)⟩,⟨Z2396,Z5645,Z2396,Z2396⟩,⟨Z3656,(R (R (R Z7064 u44 44) u74 74) u108 108),Z3656,Z3656⟩⟩,⟨⟨(R (R Z569 u28 28) u44 44),(R Z4823 u93 93),(R (R Z569 u28 28) u44 44),(R (R Z569 u28 28) u44 44)⟩,⟨Z1761,(R Z5269 u86 86),Z1761,Z1761⟩,⟨(R Z2635 u52 52),Z5756,(R Z2635 u52 52),(R Z2635 u52 52)⟩,⟨Z3841,(R (R Z7283 u44 44) u108 108),Z3841,Z3841⟩⟩,⟨⟨Z780,(R Z4932 u86 86),Z780,Z780⟩,⟨Z1924,(R Z5459 u91 91),Z1924,Z1924⟩,⟨(R u127 Z2859 127),Z6719,(R u127 Z2859 127),(R u127 Z2859 127)⟩,⟨(R Z4150 u84 84),(R Z7544 u52 52),(R Z4150 u84 84),(R Z4150 u84 84)⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4430,(R (R (R Z7813 u44 44) u52 52) u108 108),(R u65 Z68 65)⟩,⟨(R u7 Z1146 7),(R (R Z5106 u84 84) u93 93),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u57 Z2099 57),(R Z5564 u93 93),(R u57 Z2099 57),(R u57 Z2099 57)⟩,⟨Z3412,Z6923,Z3412,Z3412⟩⟩,⟨⟨(R u7 Z338 7),Z4743,(R u7 Z338 7),(R u7 Z338 7)⟩,⟨Z1649,(R (R Z5213 u86 86) u91 91),Z1649,Z1649⟩,⟨Z2440,Z5672,Z2440,Z2440⟩,⟨Z3721,(R Z7107 u74 74),Z3721,Z3721⟩⟩,⟨⟨Z620,Z4857,Z620,Z620⟩,⟨Z1797,(R Z5287 u86 86),Z1797,Z1797⟩,⟨Z2700,Z5780,Z2700,Z2700⟩,⟨(R Z3915 u91 91),(R (R (R Z7358 u28 28) u44 44) u108 108),(R Z3915 u91 91),(R Z3915 u91 91)⟩⟩,⟨⟨Z803,(R Z4967 u93 93),Z803,Z803⟩,⟨Z1961,(R Z5478 u91 91),Z1961,Z1961⟩,⟨Z2907,Z6764,Z2907,Z2907⟩,⟨(R Z4203 u86 86),Z7606,(R Z4203 u86 86),(R Z4203 u86 86)⟩⟩⟩,⟨⟨⟨Z182,Z4484,(R (R (R Z7851 u44 44) u52 52) u108 108),Z182⟩,⟨Z1195,(R Z5123 u84 84),Z1195,Z1195⟩,⟨(R Z2210 u44 44),Z5587,(R Z2210 u44 44),(R Z2210 u44 44)⟩,⟨Z3472,(R Z6961 u28 28),Z3472,Z3472⟩⟩,⟨⟨(R u71 Z370 71),(R Z4763 u84 84),(R u71 Z370 71),(R u71 Z370 71)⟩,⟨(R (R Z1706 u105 105) u113 113),(R (R Z5230 u86 86) u93 93),(R (R Z1706 u105 105) u113 113),(R (R Z1706 u105 105) u113 113)⟩,⟨(R (R Z2503 u108 108) u128 128),Z5703,(R (R Z2503 u108 108) u128 128),(R (R Z2503 u108 108) u128 128)⟩,⟨Z3775,(R Z7192 u28 28),Z3775,Z3775⟩⟩,⟨⟨(R (R Z699 u74 74) u94 94),Z4890,(R (R Z699 u74 74) u94 94),(R (R Z699 u74 74) u94 94)⟩,⟨(R (R Z1843 u44 44) u52 52),(R Z5308 u86 86),(R (R Z1843 u44 44) u52 52),(R (R Z1843 u44 44) u52 52)⟩,⟨(R (R Z2743 u54 54) u61 61),Z5808,(R (R Z2743 u54 54) u61 61),(R (R Z2743 u54 54) u61 61)⟩,⟨Z4011,(R Z7434 u28 28),Z4011,Z4011⟩⟩,⟨⟨Z887,Z5000,Z887,Z887⟩,⟨(R u7 Z1995 7),(R Z5503 u91 91),(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u57 Z2945 57),(R Z6816 u52 52),(R u57 Z2945 57),(R u57 Z2945 57)⟩,⟨(R Z4240 u86 86),(R (R Z7674 u44 44) u108 108),(R Z4240 u86 86),(R Z4240 u86 86)⟩⟩⟩,⟨⟨⟨Z247,Z4590,Z247,Z247⟩,⟨Z1358,(R Z5145 u84 84),Z1358,Z1358⟩,⟨Z2336,Z5609,Z2336,Z2336⟩,⟨Z3572,(R (R Z7012 u44 44) u108 108),Z3572,Z3572⟩⟩,⟨⟨Z503,(R (R Z4799 u91 91) u93 93),Z503,Z503⟩,⟨Z1741,(R Z5248 u86 86),Z1741,Z1741⟩,⟨(R (R Z2585 u54 54) u58 58),Z5726,(R (R Z2585 u54 54) u58 58),(R (R Z2585 u54 54) u58 58)⟩,⟨Z3821,(R (R Z7244 u44 44) u108 108),Z3821,Z3821⟩⟩,⟨⟨(R u71 Z740 71),(R Z4913 u84 84),(R u71 Z740 71),(R u71 Z740 71)⟩,⟨Z1873,(R Z5439 u91 91),Z1873,Z1873⟩,⟨(R u126 Z2815 126),Z5844,(R u126 Z2815 126),(R u126 Z2815 126)⟩,⟨Z4086,(R Z7491 u28 28),Z4086,Z4086⟩⟩,⟨⟨(R (R Z969 u81 81) u91 91),Z5048,(R (R Z969 u81 81) u91 91),(R (R Z969 u81 81) u91 91)⟩,⟨Z2041,(R Z5524 u93 93),Z2041,Z2041⟩,⟨(R u126 Z3207 126),(R Z6861 u52 52),(R u126 Z3207 126),(R u126 Z3207 126)⟩,⟨(R Z4353 u91 91),(R (R (R Z7737 u28 28) u44 44) u108 108),(R Z4353 u91 91),(R Z4353 u91 91)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z4362 u91 91),(R (R Z7746 u28 28) u52 52),(R u1 Z5 1)⟩,⟨(R (R Z992 u28 28) u52 52),(R (R (R Z5058 u84 84) u86 86) u91 91),(R (R Z992 u28 28) u52 52),(R (R Z992 u28 28) u52 52)⟩,⟨Z2048,(R Z5530 u93 93),Z2048,Z2048⟩,⟨(R (R u127 (R (R Z3260 u123 123) u125 125) 127) u128 128),(R (R Z6874 u44 44) u108 108),(R (R u127 (R (R Z3260 u123 123) u125 125) 127) u128 128),(R (R u127 (R (R Z3260 u123 123) u125 125) 127) u128 128)⟩⟩,⟨⟨Z288,Z4614,Z288,Z288⟩,⟨(R u90 Z1432 90),(R Z5151 u84 84),(R u90 Z1432 90),(R u90 Z1432 90)⟩,⟨(R (R Z2347 u105 105) u125 125),Z5619,(R (R Z2347 u105 105) u125 125),(R (R Z2347 u105 105) u125 125)⟩,⟨Z3604,(R Z7037 u74 74),Z3604,Z3604⟩⟩,⟨⟨Z518,(R Z4810 u91 91),Z518,Z518⟩,⟨Z1750,(R Z5254 u86 86),Z1750,Z1750⟩,⟨Z2605,Z5736,Z2605,Z2605⟩,⟨Z3827,(R (R Z7255 u28 28) u52 52),Z3827,Z3827⟩⟩,⟨⟨(R u71 Z749 71),(R Z4919 u84 84),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1899,(R Z5446 u91 91),Z1899,Z1899⟩,⟨Z2829,Z5855,Z2829,Z2829⟩,⟨Z4110,Z7505,Z4110,Z4110⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z4412 u93 93),(R (R Z7778 u44 44) u108 108),(R u1 Z38 1)⟩,⟨(R u30 Z1087 30),(R (R Z5091 u84 84) u91 91),(R u30 Z1087 30),(R u30 Z1087 30)⟩,⟨Z2077,(R Z5548 u93 93),Z2077,Z2077⟩,⟨Z3372,Z6901,Z3372,Z3372⟩⟩,⟨⟨(R u71 Z327 71),Z4722,(R u71 Z327 71),(R u71 Z327 71)⟩,⟨Z1554,(R Z5180 u84 84),Z1554,Z1554⟩,⟨Z2406,Z5658,Z2406,Z2406⟩,⟨Z3675,(R Z7073 u74 74),Z3675,Z3675⟩⟩,⟨⟨Z578,Z4838,Z578,Z578⟩,⟨Z1767,(R Z5274 u86 86),Z1767,Z1767⟩,⟨Z2658,Z5763,Z2658,Z2658⟩,⟨Z3861,Z7294,Z3861,Z3861⟩⟩,⟨⟨Z790,(R Z4954 u91 91),Z790,Z790⟩,⟨(R (R Z1945 u46 46) u54 54),(R Z5465 u91 91),(R (R Z1945 u46 46) u54 54),(R (R Z1945 u46 46) u54 54)⟩,⟨(R u127 Z2865 127),(R (R Z6727 u44 44) u108 108),(R u127 Z2865 127),(R u127 Z2865 127)⟩,⟨(R Z4167 u84 84),Z7570,(R Z4167 u84 84),(R Z4167 u84 84)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4442,(R Z7825 u52 52),(R u7 (R u1 Z99 1) 7)⟩,⟨(R u71 Z1165 71),(R (R Z5111 u84 84) u93 93),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R (R (R Z2159 u44 44) u46 46) u58 58),(R Z5570 u93 93),(R (R (R Z2159 u44 44) u46 46) u58 58),(R (R (R Z2159 u44 44) u46 46) u58 58)⟩,⟨Z3424,Z6932,Z3424,Z3424⟩⟩,⟨⟨(R u7 Z343 7),(R (R Z4751 u84 84) u86 86),(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R (R Z1658 u94 94) u128 128),(R (R Z5218 u86 86) u91 91),(R (R Z1658 u94 94) u128 128),(R (R Z1658 u94 94) u128 128)⟩,⟨Z2449,Z5685,Z2449,Z2449⟩,⟨Z3737,(R Z7146 u74 74),Z3737,Z3737⟩⟩,⟨⟨(R (R Z651 u73 73) u93 93),Z4870,(R (R Z651 u73 73) u93 93),(R (R Z651 u73 73) u93 93)⟩,⟨Z1813,(R Z5294 u86 86),Z1813,Z1813⟩,⟨Z2713,Z5790,Z2713,Z2713⟩,⟨Z3974,(R (R Z7384 u44 44) u108 108),Z3974,Z3974⟩⟩,⟨⟨Z808,(R Z4974 u93 93),Z808,Z808⟩,⟨Z1968,(R Z5488 u91 91),Z1968,Z1968⟩,⟨Z2916,(R Z6783 u28 28),Z2916,Z2916⟩,⟨(R Z4216 u86 86),(R (R Z7623 u44 44) u108 108),(R Z4216 u86 86),(R Z4216 u86 86)⟩⟩⟩,⟨⟨⟨(R Z191 u84 84),Z4502,(R Z191 u84 84),(R Z191 u84 84)⟩,⟨Z1203,(R Z5130 u84 84),Z1203,Z1203⟩,⟨(R (R (R Z2239 u105 105) u108 108) u123 123),Z5593,(R (R (R Z2239 u105 105) u108 108) u123 123),(R (R (R Z2239 u105 105) u108 108) u123 123)⟩,⟨Z3498,(R Z6982 u28 28),Z3498,Z3498⟩⟩,⟨⟨Z444,(R (R Z4770 u86 86) u93 93),Z444,Z444⟩,⟨Z1723,(R Z5236 u86 86),Z1723,Z1723⟩,⟨(R u57 Z2512 57),Z5712,(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3783,Z7203,Z3783,Z3783⟩⟩,⟨⟨(R u7 Z707 7),Z4896,(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1854,(R (R Z5421 u91 91) u93 93),Z1854,Z1854⟩,⟨Z2761,Z5821,Z2761,Z2761⟩,⟨Z4030,(R Z7446 u28 28),Z4030,Z4030⟩⟩,⟨⟨Z919,Z5012,Z919,Z919⟩,⟨(R u71 Z2012 71),(R Z5511 u93 93),(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨(R u57 Z3032 57),(R Z6837 u52 52),(R u57 Z3032 57),(R u57 Z3032 57)⟩,⟨(R (R Z4314 u91 91) u93 93),(R (R (R Z7693 u28 28) u44 44) u108 108),(R (R Z4314 u91 91) u93 93),(R (R Z4314 u91 91) u93 93)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R Z4382 u93 93),(R Z7754 u28 28),(R u1 Z15 1)⟩,⟨Z1032,(R (R Z5062 u84 84) u86 86),Z1032,Z1032⟩,⟨Z2061,(R Z5535 u93 93),Z2061,Z2061⟩,⟨Z3319,(R (R (R Z6879 u44 44) u52 52) u108 108),Z3319,Z3319⟩⟩,⟨⟨(R Z296 u86 86),Z4650,(R Z296 u86 86),(R Z296 u86 86)⟩,⟨(R u30 Z1449 30),(R Z5157 u84 84),(R u30 Z1449 30),(R u30 Z1449 30)⟩,⟨(R u126 Z2384 126),Z5630,(R u126 Z2384 126),(R u126 Z2384 126)⟩,⟨Z3632,(R Z7054 u74 74),Z3632,Z3632⟩⟩,⟨⟨(R (R Z545 u73 73) u91 91),(R Z4815 u93 93),(R (R Z545 u73 73) u91 91),(R (R Z545 u73 73) u91 91)⟩,⟨Z1754,(R Z5259 u86 86),Z1754,Z1754⟩,⟨(R (R Z2611 u113 113) u122 122),Z5743,(R (R Z2611 u113 113) u122 122),(R (R Z2611 u113 113) u122 122)⟩,⟨Z3831,Z7267,Z3831,Z3831⟩⟩,⟨⟨Z765,(R Z4925 u86 86),Z765,Z765⟩,⟨Z1909,(R Z5451 u91 91),Z1909,Z1909⟩,⟨(R Z2850 u63 63),Z5864,(R Z2850 u63 63),(R Z2850 u63 63)⟩,⟨(R (R Z4124 u84 84) u86 86),(R (R Z7518 u44 44) u108 108),(R (R Z4124 u84 84) u86 86),(R (R Z4124 u84 84) u86 86)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4422,(R (R Z7799 u44 44) u108 108),(R u1 Z42 1)⟩,⟨(R u7 Z1132 7),(R (R Z5097 u84 84) u91 91),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z2081,(R Z5556 u93 93),Z2081,Z2081⟩,⟨Z3378,Z6909,Z3378,Z3378⟩⟩,⟨⟨(R u71 Z331 71),(R Z4736 u91 91),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R (R Z1600 u91 91) u93 93),(R Z5188 u84 84),(R (R Z1600 u91 91) u93 93),(R (R Z1600 u91 91) u93 93)⟩,⟨(R u127 Z2430 127),Z5664,(R u127 Z2430 127),(R u127 Z2430 127)⟩,⟨Z3708,(R (R (R Z7078 u44 44) u74 74) u108 108),Z3708,Z3708⟩⟩,⟨⟨(R (R Z596 u74 74) u108 108),Z4846,(R (R Z596 u74 74) u108 108),(R (R Z596 u74 74) u108 108)⟩,⟨Z1782,(R Z5279 u86 86),Z1782,Z1782⟩,⟨(R Z2664 u123 123),Z5769,(R Z2664 u123 123),(R Z2664 u123 123)⟩,⟨Z3866,Z7300,Z3866,Z3866⟩⟩,⟨⟨Z796,(R Z4958 u91 91),Z796,Z796⟩,⟨Z1952,(R Z5469 u91 91),Z1952,Z1952⟩,⟨Z2874,(R (R (R Z6744 u44 44) u74 74) u108 108),Z2874,Z2874⟩,⟨(R Z4182 u84 84),(R (R Z7584 u44 44) u108 108),(R Z4182 u84 84),(R Z4182 u84 84)⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z4456,(R Z7835 u52 52),(R u71 (R u65 Z125 65) 71)⟩,⟨(R u71 Z1172 71),(R Z5116 u84 84),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R (R (R (R Z2185 u74 74) u105 105) u108 108) u122 122),(R Z5575 u93 93),(R (R (R (R Z2185 u74 74) u105 105) u108 108) u122 122),(R (R (R (R Z2185 u74 74) u105 105) u108 108) u122 122)⟩,⟨Z3430,Z6938,Z3430,Z3430⟩⟩,⟨⟨(R u71 Z363 71),(R Z4756 u84 84),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R u1 Z1668 1),(R (R Z5223 u86 86) u93 93),(R u1 Z1668 1),(R u1 Z1668 1)⟩,⟨(R (R (R Z2477 u44 44) u46 46) u64 64),Z5693,(R (R (R Z2477 u44 44) u46 46) u64 64),(R (R (R Z2477 u44 44) u46 46) u64 64)⟩,⟨Z3757,(R Z7158 u74 74),Z3757,Z3757⟩⟩,⟨⟨(R u30 Z655 30),Z4878,(R u30 Z655 30),(R u30 Z655 30)⟩,⟨Z1817,(R Z5299 u86 86),Z1817,Z1817⟩,⟨(R Z2717 u84 84),Z5796,(R Z2717 u84 84),(R Z2717 u84 84)⟩,⟨(R Z3990 u91 91),Z7400,(R Z3990 u91 91),(R Z3990 u91 91)⟩⟩,⟨⟨(R u1 Z817 1),Z4986,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1973,(R Z5494 u91 91),Z1973,Z1973⟩,⟨(R Z2925 u128 128),Z6795,(R Z2925 u128 128),(R Z2925 u128 128)⟩,⟨(R Z4228 u86 86),(R Z7633 u28 28),(R Z4228 u86 86),(R Z4228 u86 86)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),Z4531,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R (R Z1229 u84 84) u86 86),(R Z5136 u84 84),(R (R Z1229 u84 84) u86 86),(R (R Z1229 u84 84) u86 86)⟩,⟨Z2308,Z5598,Z2308,Z2308⟩,⟨Z3510,(R Z6993 u28 28),Z3510,Z3510⟩⟩,⟨⟨Z462,(R Z4775 u86 86),Z462,Z462⟩,⟨Z1730,(R Z5240 u86 86),Z1730,Z1730⟩,⟨(R u57 Z2521 57),Z5717,(R u57 Z2521 57),(R u57 Z2521 57)⟩,⟨Z3789,(R (R Z7211 u44 44) u108 108),Z3789,Z3789⟩⟩,⟨⟨(R u7 Z716 7),(R (R Z4904 u84 84) u86 86),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R Z1865 u108 108),(R (R Z5425 u91 91) u93 93),(R Z1865 u108 108),(R Z1865 u108 108)⟩,⟨(R (R Z2770 u113 113) u125 125),Z5830,(R (R Z2770 u113 113) u125 125),(R (R Z2770 u113 113) u125 125)⟩,⟨(R Z4050 u84 84),(R (R Z7457 u44 44) u108 108),(R Z4050 u84 84),(R Z4050 u84 84)⟩⟩,⟨⟨Z932,Z5021,Z932,Z932⟩,⟨(R u71 Z2019 71),(R Z5515 u93 93),(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R (R (R (R Z3092 u44 44) u52 52) u58 58) u64 64),(R Z6843 u28 28),(R (R (R (R Z3092 u44 44) u52 52) u58 58) u64 64),(R (R (R (R Z3092 u44 44) u52 52) u58 58) u64 64)⟩,⟨(R Z4326 u91 91),(R Z7710 u52 52),(R Z4326 u91 91),(R Z4326 u91 91)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z4394 u93 93),(R (R Z7761 u28 28) u52 52),(R u65 Z20 65)⟩,⟨(R (R Z1073 u86 86) u93 93),(R (R Z5066 u84 84) u86 86),(R (R Z1073 u86 86) u93 93),(R (R Z1073 u86 86) u93 93)⟩,⟨Z2069,(R Z5539 u93 93),Z2069,Z2069⟩,⟨Z3335,(R Z6888 u74 74),Z3335,Z3335⟩⟩,⟨⟨(R u71 Z318 71),Z4666,(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R u62 (R u30 Z1504 30) 62),(R Z5166 u84 84),(R u62 (R u30 Z1504 30) 62),(R u62 (R u30 Z1504 30) 62)⟩,⟨(R u126 Z2391 126),Z5641,(R u126 Z2391 126),(R u126 Z2391 126)⟩,⟨Z3649,(R Z7060 u74 74),Z3649,Z3649⟩⟩,⟨⟨Z551,(R Z4820 u93 93),Z551,Z551⟩,⟨Z1758,(R Z5264 u86 86),Z1758,Z1758⟩,⟨Z2629,Z5750,Z2629,Z2629⟩,⟨Z3837,(R Z7276 u52 52),Z3837,Z3837⟩⟩,⟨⟨Z776,(R Z4929 u86 86),Z776,Z776⟩,⟨Z1921,(R Z5456 u91 91),Z1921,Z1921⟩,⟨Z2855,Z6715,Z2855,Z2855⟩,⟨(R Z4140 u84 84),(R Z7530 u28 28),(R Z4140 u84 84),(R Z4140 u84 84)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4427,(R (R Z7808 u44 44) u108 108),(R u65 Z64 65)⟩,⟨(R u7 Z1141 7),(R (R Z5103 u84 84) u93 93),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u57 Z2091 57),(R Z5561 u93 93),(R u57 Z2091 57),(R u57 Z2091 57)⟩,⟨Z3386,Z6918,Z3386,Z3386⟩⟩,⟨⟨(R u7 Z335 7),Z4740,(R u7 Z335 7),(R u7 Z335 7)⟩,⟨Z1637,(R (R Z5210 u86 86) u91 91),Z1637,Z1637⟩,⟨(R u127 Z2435 127),Z5668,(R u127 Z2435 127),(R u127 Z2435 127)⟩,⟨Z3715,(R (R (R Z7091 u44 44) u74 74) u108 108),Z3715,Z3715⟩⟩,⟨⟨Z609,Z4853,Z609,Z609⟩,⟨Z1793,(R Z5283 u86 86),Z1793,Z1793⟩,⟨Z2695,Z5776,Z2695,Z2695⟩,⟨Z3895,(R Z7305 u52 52),Z3895,Z3895⟩⟩,⟨⟨Z800,(R Z4963 u91 91),Z800,Z800⟩,⟨Z1956,(R Z5475 u91 91),Z1956,Z1956⟩,⟨(R (R (R Z2900 u52 52) u54 54) u64 64),(R (R Z6760 u44 44) u108 108),(R (R (R Z2900 u52 52) u54 54) u64 64),(R (R (R Z2900 u52 52) u54 54) u64 64)⟩,⟨(R (R Z4200 u86 86) u93 93),(R Z7592 u28 28),(R (R Z4200 u86 86) u93 93),(R (R Z4200 u86 86) u93 93)⟩⟩⟩,⟨⟨⟨Z161,Z4464,(R (R Z7845 u44 44) u108 108),Z161⟩,⟨Z1182,(R Z5120 u84 84),Z1182,Z1182⟩,⟨Z2189,(R Z5581 u93 93),Z2189,Z2189⟩,⟨Z3469,(R Z6949 u28 28),Z3469,Z3469⟩⟩,⟨⟨(R u71 Z367 71),(R Z4760 u84 84),(R u71 Z367 71),(R u71 Z367 71)⟩,⟨(R u65 Z1689 65),(R (R Z5227 u86 86) u93 93),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2489,Z5698,Z2489,Z2489⟩,⟨Z3762,(R (R (R Z7169 u44 44) u74 74) u108 108),Z3762,Z3762⟩⟩,⟨⟨(R u30 Z664 30),Z4886,(R u30 Z664 30),(R u30 Z664 30)⟩,⟨Z1825,(R Z5304 u86 86),Z1825,Z1825⟩,⟨Z2738,Z5804,Z2738,Z2738⟩,⟨Z3998,Z7417,Z3998,Z3998⟩⟩,⟨⟨Z877,Z4992,Z877,Z877⟩,⟨(R u7 Z1987 7),(R Z5499 u91 91),(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R Z2930 u128 128),(R Z6808 u28 28),(R Z2930 u128 128),(R Z2930 u128 128)⟩,⟨(R Z4235 u86 86),(R (R Z7650 u28 28) u52 52),(R Z4235 u86 86),(R Z4235 u86 86)⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),Z4555,(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R (R Z1234 u84 84) u86 86),(R Z5141 u84 84),(R (R Z1234 u84 84) u86 86),(R (R Z1234 u84 84) u86 86)⟩,⟨(R (R Z2318 u46 46) u61 61),Z5605,(R (R Z2318 u46 46) u61 61),(R (R Z2318 u46 46) u61 61)⟩,⟨Z3524,(R (R Z6999 u28 28) u52 52),Z3524,Z3524⟩⟩,⟨⟨Z497,(R Z4780 u86 86),Z497,Z497⟩,⟨Z1735,(R Z5244 u86 86),Z1735,Z1735⟩,⟨Z2560,Z5721,Z2560,Z2560⟩,⟨Z3805,Z7233,Z3805,Z3805⟩⟩,⟨⟨(R u71 Z733 71),(R Z4909 u84 84),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨(R Z1869 u108 108),(R (R Z5429 u91 91) u93 93),(R Z1869 u108 108),(R Z1869 u108 108)⟩,⟨(R u126 Z2806 126),Z5839,(R u126 Z2806 126),(R u126 Z2806 126)⟩,⟨Z4074,(R (R Z7483 u44 44) u108 108),Z4074,Z4074⟩⟩,⟨⟨(R (R (R Z964 u81 81) u84 84) u91 91),Z5034,(R (R (R Z964 u81 81) u84 84) u91 91),(R (R (R Z964 u81 81) u84 84) u91 91)⟩,⟨Z2030,(R Z5519 u93 93),Z2030,Z2030⟩,⟨(R (R (R (R Z3118 u108 108) u122 122) u123 123) u128 128),Z6857,(R (R (R (R Z3118 u108 108) u122 122) u123 123) u128 128),(R (R (R (R Z3118 u108 108) u122 122) u123 123) u128 128)⟩,⟨(R Z4342 u91 91),(R (R Z7723 u44 44) u108 108),(R Z4342 u91 91),(R Z4342 u91 91)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u73 73) u81 81),(R Z4400 u93 93),(R (R Z7768 u28 28) u52 52),(R (R (R u65 Z34 65) u73 73) u81 81)⟩,⟨Z1079,(R (R Z5070 u84 84) u86 86),Z1079,Z1079⟩,⟨Z2073,(R Z5544 u93 93),Z2073,Z2073⟩,⟨Z3352,(R Z6894 u74 74),Z3352,Z3352⟩⟩,⟨⟨(R u71 Z322 71),Z4694,(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R u62 (R u30 Z1516 30) 62),(R Z5175 u84 84),(R u62 (R u30 Z1516 30) 62),(R u62 (R u30 Z1516 30) 62)⟩,⟨Z2401,Z5650,Z2401,Z2401⟩,⟨Z3663,(R Z7068 u74 74),Z3663,Z3663⟩⟩,⟨⟨(R (R Z570 u28 28) u44 44),(R Z4824 u93 93),(R (R Z570 u28 28) u44 44),(R (R Z570 u28 28) u44 44)⟩,⟨Z1762,(R Z5270 u86 86),Z1762,Z1762⟩,⟨(R Z2637 u52 52),Z5758,(R Z2637 u52 52),(R Z2637 u52 52)⟩,⟨Z3854,(R (R Z7287 u44 44) u108 108),Z3854,Z3854⟩⟩,⟨⟨Z784,(R Z4933 u86 86),Z784,Z784⟩,⟨Z1925,(R Z5460 u91 91),Z1925,Z1925⟩,⟨(R u127 Z2860 127),Z6720,(R u127 Z2860 127),(R u127 Z2860 127)⟩,⟨(R Z4154 u84 84),(R (R Z7548 u44 44) u108 108),(R Z4154 u84 84),(R Z4154 u84 84)⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4431,(R (R Z7814 u44 44) u108 108),(R u65 Z71 65)⟩,⟨(R u7 Z1148 7),(R (R Z5107 u84 84) u93 93),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u57 Z2100 57),(R Z5566 u93 93),(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨Z3413,Z6924,Z3413,Z3413⟩⟩,⟨⟨(R u7 Z339 7),Z4745,(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R Z1653 u94 94),(R (R Z5214 u86 86) u91 91),(R Z1653 u94 94),(R Z1653 u94 94)⟩,⟨(R u127 Z2441 127),Z5678,(R u127 Z2441 127),(R u127 Z2441 127)⟩,⟨Z3722,(R (R (R Z7114 u44 44) u74 74) u108 108),Z3722,Z3722⟩⟩,⟨⟨Z629,Z4861,Z629,Z629⟩,⟨Z1799,(R Z5288 u86 86),Z1799,Z1799⟩,⟨Z2703,Z5781,Z2703,Z2703⟩,⟨(R Z3918 u93 93),Z7370,(R Z3918 u93 93),(R Z3918 u93 93)⟩⟩,⟨⟨Z804,(R Z4968 u93 93),Z804,Z804⟩,⟨Z1962,(R Z5479 u91 91),Z1962,Z1962⟩,⟨Z2908,(R (R Z6775 u44 44) u108 108),Z2908,Z2908⟩,⟨(R Z4204 u86 86),(R (R Z7608 u44 44) u108 108),(R Z4204 u86 86),(R Z4204 u86 86)⟩⟩⟩,⟨⟨⟨Z185,Z4486,Z185,Z185⟩,⟨Z1197,(R Z5125 u84 84),Z1197,Z1197⟩,⟨(R Z2212 u44 44),Z5588,(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨Z3488,Z6965,Z3488,Z3488⟩⟩,⟨⟨Z386,(R Z4764 u84 84),Z386,Z386⟩,⟨Z1712,(R (R Z5231 u86 86) u93 93),Z1712,Z1712⟩,⟨(R Z2504 u128 128),Z5705,(R Z2504 u128 128),(R Z2504 u128 128)⟩,⟨Z3776,Z7195,Z3776,Z3776⟩⟩,⟨⟨(R (R Z701 u74 74) u94 94),Z4891,(R (R Z701 u74 74) u94 94),(R (R Z701 u74 74) u94 94)⟩,⟨(R (R Z1844 u44 44) u52 52),(R Z5310 u86 86),(R (R Z1844 u44 44) u52 52),(R (R Z1844 u44 44) u52 52)⟩,⟨(R (R Z2744 u54 54) u61 61),Z5809,(R (R Z2744 u54 54) u61 61),(R (R Z2744 u54 54) u61 61)⟩,⟨Z4014,Z7437,Z4014,Z4014⟩⟩,⟨⟨(R Z888 u26 26),Z5006,(R Z888 u26 26),(R Z888 u26 26)⟩,⟨(R u7 Z1996 7),(R Z5504 u91 91),(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R (R (R u57 (R Z2948 u25 25) 57) u58 58) u61 61),Z6818,(R (R (R u57 (R Z2948 u25 25) 57) u58 58) u61 61),(R (R (R u57 (R Z2948 u25 25) 57) u58 58) u61 61)⟩,⟨(R Z4242 u86 86),(R Z7680 u52 52),(R Z4242 u86 86),(R Z4242 u86 86)⟩⟩⟩,⟨⟨⟨Z267,Z4594,Z267,Z267⟩,⟨(R (R Z1362 u25 25) u28 28),(R Z5146 u84 84),(R (R Z1362 u25 25) u28 28),(R (R Z1362 u25 25) u28 28)⟩,⟨(R (R Z2342 u105 105) u125 125),Z5611,(R (R Z2342 u105 105) u125 125),(R (R Z2342 u105 105) u125 125)⟩,⟨Z3574,(R (R Z7018 u44 44) u108 108),Z3574,Z3574⟩⟩,⟨⟨Z509,(R Z4800 u91 91),Z509,Z509⟩,⟨Z1743,(R Z5249 u86 86),Z1743,Z1743⟩,⟨(R (R (R Z2586 u52 52) u54 54) u58 58),Z5727,(R (R (R Z2586 u52 52) u54 54) u58 58),(R (R (R Z2586 u52 52) u54 54) u58 58)⟩,⟨Z3823,(R Z7246 u52 52),Z3823,Z3823⟩⟩,⟨⟨(R u71 Z742 71),(R Z4914 u84 84),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1879,(R Z5440 u91 91),Z1879,Z1879⟩,⟨(R Z2821 u86 86),Z5845,(R Z2821 u86 86),(R Z2821 u86 86)⟩,⟨Z4090,Z7494,Z4090,Z4090⟩⟩,⟨⟨Z971,Z5049,Z971,Z971⟩,⟨Z2042,(R Z5525 u93 93),Z2042,Z2042⟩,⟨(R (R u126 (R (R (R Z3210 u94 94) u122 122) u125 125) 126) u128 128),(R (R Z6865 u44 44) u108 108),(R (R u126 (R (R (R Z3210 u94 94) u122 122) u125 125) 126) u128 128),(R (R u126 (R (R (R Z3210 u94 94) u122 122) u125 125) 126) u128 128)⟩,⟨(R Z4354 u91 91),(R Z7741 u28 28),(R Z4354 u91 91),(R Z4354 u91 91)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R Z4364 u91 91),(R Z7749 u28 28),(R u1 Z6 1)⟩,⟨(R (R Z994 u28 28) u52 52),(R (R (R Z5059 u84 84) u86 86) u93 93),(R (R Z994 u28 28) u52 52),(R (R Z994 u28 28) u52 52)⟩,⟨Z2052,(R Z5532 u93 93),Z2052,Z2052⟩,⟨(R (R u127 (R Z3261 u125 125) 127) u128 128),Z6875,(R (R u127 (R Z3261 u125 125) 127) u128 128),(R (R u127 (R Z3261 u125 125) 127) u128 128)⟩⟩,⟨⟨Z291,Z4622,Z291,Z291⟩,⟨(R u90 Z1433 90),(R Z5153 u84 84),(R u90 Z1433 90),(R u90 Z1433 90)⟩,⟨(R u126 Z2377 126),Z5622,(R u126 Z2377 126),(R u126 Z2377 126)⟩,⟨Z3613,(R (R Z7043 u28 28) u74 74),Z3613,Z3613⟩⟩,⟨⟨(R (R Z540 u73 73) u91 91),(R Z4811 u91 91),(R (R Z540 u73 73) u91 91),(R (R Z540 u73 73) u91 91)⟩,⟨Z1751,(R Z5255 u86 86),Z1751,Z1751⟩,⟨(R (R Z2607 u113 113) u122 122),Z5738,(R (R Z2607 u113 113) u122 122),(R (R Z2607 u113 113) u122 122)⟩,⟨Z3828,(R (R Z7261 u44 44) u108 108),Z3828,Z3828⟩⟩,⟨⟨(R u71 Z751 71),(R (R Z4922 u86 86) u91 91),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1902,(R Z5448 u91 91),Z1902,Z1902⟩,⟨Z2832,Z5857,Z2832,Z2832⟩,⟨Z4112,(R (R Z7508 u44 44) u108 108),Z4112,Z4112⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z4414 u93 93),(R (R Z7783 u44 44) u108 108),(R u1 Z39 1)⟩,⟨Z1088,(R (R Z5092 u84 84) u91 91),Z1088,Z1088⟩,⟨Z2078,(R Z5549 u93 93),Z2078,Z2078⟩,⟨Z3373,Z6903,Z3373,Z3373⟩⟩,⟨⟨(R u71 Z328 71),Z4724,(R u71 Z328 71),(R u71 Z328 71)⟩,⟨Z1564,(R Z5181 u84 84),Z1564,Z1564⟩,⟨Z2408,Z5659,Z2408,Z2408⟩,⟨Z3689,(R Z7074 u74 74),Z3689,Z3689⟩⟩,⟨⟨Z589,Z4839,Z589,Z589⟩,⟨Z1770,(R Z5275 u86 86),Z1770,Z1770⟩,⟨(R (R Z2660 u113 113) u123 123),Z5765,(R (R Z2660 u113 113) u123 123),(R (R Z2660 u113 113) u123 123)⟩,⟨Z3862,Z7295,Z3862,Z3862⟩⟩,⟨⟨Z791,(R Z4955 u91 91),Z791,Z791⟩,⟨(R (R Z1948 u46 46) u54 54),(R Z5466 u91 91),(R (R Z1948 u46 46) u54 54),(R (R Z1948 u46 46) u54 54)⟩,⟨(R u127 Z2866 127),(R Z6732 u74 74),(R u127 Z2866 127),(R u127 Z2866 127)⟩,⟨(R Z4170 u84 84),Z7573,(R Z4170 u84 84),(R Z4170 u84 84)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4446,(R (R Z7827 u44 44) u108 108),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u71 Z1167 71),(R (R Z5112 u84 84) u93 93),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R (R Z2161 u46 46) u58 58),(R Z5572 u93 93),(R (R Z2161 u46 46) u58 58),(R (R Z2161 u46 46) u58 58)⟩,⟨Z3425,Z6933,Z3425,Z3425⟩⟩,⟨⟨(R u7 Z344 7),(R (R Z4753 u84 84) u91 91),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨Z1659,(R (R Z5219 u86 86) u91 91),Z1659,Z1659⟩,⟨Z2454,Z5687,Z2454,Z2454⟩,⟨Z3738,(R Z7147 u74 74),Z3738,Z3738⟩⟩,⟨⟨Z652,Z4873,Z652,Z652⟩,⟨Z1814,(R Z5295 u86 86),Z1814,Z1814⟩,⟨(R Z2714 u84 84),Z5791,(R Z2714 u84 84),(R Z2714 u84 84)⟩,⟨Z3976,(R Z7390 u52 52),Z3976,Z3976⟩⟩,⟨⟨Z809,(R Z4975 u93 93),Z809,Z809⟩,⟨Z1969,(R Z5489 u91 91),Z1969,Z1969⟩,⟨Z2917,(R (R Z6789 u44 44) u108 108),Z2917,Z2917⟩,⟨(R Z4218 u86 86),(R Z7625 u52 52),(R Z4218 u86 86),(R Z4218 u86 86)⟩⟩⟩,⟨⟨⟨(R Z192 u84 84),Z4506,(R Z192 u84 84),(R Z192 u84 84)⟩,⟨Z1207,(R Z5131 u84 84),Z1207,Z1207⟩,⟨(R (R Z2240 u108 108) u123 123),Z5594,(R (R Z2240 u108 108) u123 123),(R (R Z2240 u108 108) u123 123)⟩,⟨Z3500,Z6985,Z3500,Z3500⟩⟩,⟨⟨Z453,(R Z4771 u86 86),Z453,Z453⟩,⟨Z1724,(R Z5237 u86 86),Z1724,Z1724⟩,⟨(R u57 Z2515 57),Z5713,(R u57 Z2515 57),(R u57 Z2515 57)⟩,⟨Z3784,Z7204,Z3784,Z3784⟩⟩,⟨⟨(R u7 Z710 7),Z4898,(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1856,(R (R Z5422 u91 91) u93 93),Z1856,Z1856⟩,⟨(R (R Z2766 u113 113) u125 125),Z5823,(R (R Z2766 u113 113) u125 125),(R (R Z2766 u113 113) u125 125)⟩,⟨Z4038,(R Z7448 u28 28),Z4038,Z4038⟩⟩,⟨⟨Z922,Z5013,Z922,Z922⟩,⟨(R u71 Z2013 71),(R Z5512 u93 93),(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨(R u57 Z3033 57),(R Z6839 u28 28),(R u57 Z3033 57),(R u57 Z3033 57)⟩,⟨(R (R Z4316 u91 91) u93 93),(R (R Z7695 u28 28) u52 52),(R (R Z4316 u91 91) u93 93),(R (R Z4316 u91 91) u93 93)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R Z4384 u93 93),(R (R (R Z7755 u28 28) u44 44) u108 108),(R u1 Z17 1)⟩,⟨Z1044,(R (R Z5063 u84 84) u86 86),Z1044,Z1044⟩,⟨Z2062,(R Z5536 u93 93),Z2062,Z2062⟩,⟨Z3321,(R (R Z6880 u44 44) u108 108),Z3321,Z3321⟩⟩,⟨⟨(R Z297 u86 86),Z4654,(R Z297 u86 86),(R Z297 u86 86)⟩,⟨(R u30 Z1450 30),(R Z5159 u84 84),(R u30 Z1450 30),(R u30 Z1450 30)⟩,⟨(R u126 Z2386 126),Z5633,(R u126 Z2386 126),(R u126 Z2386 126)⟩,⟨Z3642,(R Z7055 u74 74),Z3642,Z3642⟩⟩,⟨⟨Z546,(R Z4816 u93 93),Z546,Z546⟩,⟨Z1755,(R Z5260 u86 86),Z1755,Z1755⟩,⟨(R Z2612 u122 122),Z5744,(R Z2612 u122 122),(R Z2612 u122 122)⟩,⟨Z3832,(R (R Z7268 u44 44) u108 108),Z3832,Z3832⟩⟩,⟨⟨Z770,(R Z4926 u86 86),Z770,Z770⟩,⟨Z1914,(R Z5452 u91 91),Z1914,Z1914⟩,⟨(R Z2851 u63 63),Z5866,(R Z2851 u63 63),(R Z2851 u63 63)⟩,⟨(R (R Z4130 u84 84) u91 91),(R Z7520 u52 52),(R (R Z4130 u84 84) u91 91),(R (R Z4130 u84 84) u91 91)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4423,(R Z7801 u52 52),(R u1 Z43 1)⟩,⟨(R u7 Z1135 7),(R (R Z5098 u84 84) u91 91),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z2082,(R Z5557 u93 93),Z2082,Z2082⟩,⟨Z3382,Z6911,Z3382,Z3382⟩⟩,⟨⟨(R u71 Z332 71),(R Z4737 u93 93),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨Z1606,(R Z5190 u84 84),Z1606,Z1606⟩,⟨Z2432,Z5665,Z2432,Z2432⟩,⟨Z3710,(R (R Z7080 u52 52) u74 74),Z3710,Z3710⟩⟩,⟨⟨(R Z597 u108 108),Z4847,(R Z597 u108 108),(R Z597 u108 108)⟩,⟨Z1787,(R Z5280 u86 86),Z1787,Z1787⟩,⟨(R (R Z2665 u113 113) u123 123),Z5770,(R (R Z2665 u113 113) u123 123),(R (R Z2665 u113 113) u123 123)⟩,⟨Z3868,Z7302,Z3868,Z3868⟩⟩,⟨⟨Z797,(R Z4960 u91 91),Z797,Z797⟩,⟨Z1953,(R Z5470 u91 91),Z1953,Z1953⟩,⟨Z2878,(R (R Z6746 u52 52) u74 74),Z2878,Z2878⟩,⟨(R (R Z4194 u86 86) u91 91),(R Z7586 u52 52),(R (R Z4194 u86 86) u91 91),(R (R Z4194 u86 86) u91 91)⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z4458,(R (R (R Z7838 u44 44) u52 52) u108 108),(R u71 (R u65 Z126 65) 71)⟩,⟨(R u71 Z1174 71),(R Z5117 u84 84),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R (R (R (R Z2186 u74 74) u105 105) u108 108) u122 122),(R Z5577 u93 93),(R (R (R (R Z2186 u74 74) u105 105) u108 108) u122 122),(R (R (R (R Z2186 u74 74) u105 105) u108 108) u122 122)⟩,⟨Z3437,Z6939,Z3437,Z3437⟩⟩,⟨⟨(R u71 Z364 71),(R Z4757 u84 84),(R u71 Z364 71),(R u71 Z364 71)⟩,⟨(R u1 Z1669 1),(R (R Z5224 u86 86) u93 93),(R u1 Z1669 1),(R u1 Z1669 1)⟩,⟨(R (R (R Z2480 u44 44) u46 46) u64 64),Z5694,(R (R (R Z2480 u44 44) u46 46) u64 64),(R (R (R Z2480 u44 44) u46 46) u64 64)⟩,⟨Z3758,(R (R (R Z7159 u44 44) u74 74) u108 108),Z3758,Z3758⟩⟩,⟨⟨Z657,Z4880,Z657,Z657⟩,⟨Z1818,(R Z5300 u86 86),Z1818,Z1818⟩,⟨(R Z2718 u84 84),Z5800,(R Z2718 u84 84),(R Z2718 u84 84)⟩,⟨(R Z3992 u91 91),(R (R Z7407 u44 44) u108 108),(R Z3992 u91 91),(R Z3992 u91 91)⟩⟩,⟨⟨(R u1 Z823 1),Z4987,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R u7 Z1981 7),(R Z5495 u91 91),(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R Z2926 u128 128),(R Z6796 u28 28),(R Z2926 u128 128),(R Z2926 u128 128)⟩,⟨(R Z4230 u86 86),(R (R Z7639 u44 44) u108 108),(R Z4230 u86 86),(R Z4230 u86 86)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),Z4534,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R (R Z1230 u84 84) u86 86),(R Z5138 u84 84),(R (R Z1230 u84 84) u86 86),(R (R Z1230 u84 84) u86 86)⟩,⟨Z2310,Z5599,Z2310,Z2310⟩,⟨Z3512,(R Z6995 u28 28),Z3512,Z3512⟩⟩,⟨⟨(R Z464 u26 26),(R Z4777 u86 86),(R Z464 u26 26),(R Z464 u26 26)⟩,⟨Z1731,(R Z5241 u86 86),Z1731,Z1731⟩,⟨(R u57 Z2522 57),Z5718,(R u57 Z2522 57),(R u57 Z2522 57)⟩,⟨Z3792,(R (R Z7223 u44 44) u108 108),Z3792,Z3792⟩⟩,⟨⟨(R u7 Z720 7),(R (R Z4906 u84 84) u91 91),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R Z1866 u108 108),(R (R Z5426 u91 91) u93 93),(R Z1866 u108 108),(R Z1866 u108 108)⟩,⟨(R (R Z2771 u113 113) u125 125),Z5833,(R (R Z2771 u113 113) u125 125),(R (R Z2771 u113 113) u125 125)⟩,⟨(R Z4056 u86 86),(R (R Z7464 u44 44) u108 108),(R Z4056 u86 86),(R Z4056 u86 86)⟩⟩,⟨⟨Z935,Z5026,Z935,Z935⟩,⟨(R u71 Z2021 71),(R Z5516 u93 93),(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64),(R (R (R Z6844 u28 28) u44 44) u108 108),(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64),(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64)⟩,⟨(R Z4330 u91 91),(R (R Z7714 u44 44) u108 108),(R Z4330 u91 91),(R Z4330 u91 91)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z4396 u93 93),(R (R (R Z7763 u28 28) u44 44) u108 108),(R u65 Z23 65)⟩,⟨(R (R (R Z1074 u81 81) u86 86) u93 93),(R (R Z5067 u84 84) u86 86),(R (R (R Z1074 u81 81) u86 86) u93 93),(R (R (R Z1074 u81 81) u86 86) u93 93)⟩,⟨Z2070,(R Z5540 u93 93),Z2070,Z2070⟩,⟨Z3337,(R Z6889 u74 74),Z3337,Z3337⟩⟩,⟨⟨(R u71 Z319 71),Z4668,(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R u62 (R u30 Z1509 30) 62),(R Z5168 u84 84),(R u62 (R u30 Z1509 30) 62),(R u62 (R u30 Z1509 30) 62)⟩,⟨(R u126 Z2393 126),Z5643,(R u126 Z2393 126),(R u126 Z2393 126)⟩,⟨Z3651,(R Z7061 u74 74),Z3651,Z3651⟩⟩,⟨⟨Z557,(R Z4821 u93 93),Z557,Z557⟩,⟨Z1759,(R Z5266 u86 86),Z1759,Z1759⟩,⟨Z2632,Z5754,Z2632,Z2632⟩,⟨Z3839,Z7278,Z3839,Z3839⟩⟩,⟨⟨Z777,(R Z4930 u86 86),Z777,Z777⟩,⟨Z1922,(R Z5457 u91 91),Z1922,Z1922⟩,⟨(R u127 Z2856 127),Z6716,(R u127 Z2856 127),(R u127 Z2856 127)⟩,⟨(R Z4142 u84 84),Z7532,(R Z4142 u84 84),(R Z4142 u84 84)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4428,(R Z7810 u52 52),(R u65 Z65 65)⟩,⟨(R u7 Z1143 7),(R (R Z5104 u84 84) u93 93),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R u57 Z2093 57),(R Z5562 u93 93),(R u57 Z2093 57),(R u57 Z2093 57)⟩,⟨Z3388,Z6919,Z3388,Z3388⟩⟩,⟨⟨(R u7 Z336 7),Z4741,(R u7 Z336 7),(R u7 Z336 7)⟩,⟨Z1638,(R (R Z5211 u86 86) u91 91),Z1638,Z1638⟩,⟨(R u127 Z2437 127),Z5669,(R u127 Z2437 127),(R u127 Z2437 127)⟩,⟨Z3716,(R (R (R Z7103 u44 44) u74 74) u108 108),Z3716,Z3716⟩⟩,⟨⟨Z615,Z4854,Z615,Z615⟩,⟨Z1794,(R Z5285 u86 86),Z1794,Z1794⟩,⟨Z2697,Z5777,Z2697,Z2697⟩,⟨Z3899,(R Z7310 u28 28),Z3899,Z3899⟩⟩,⟨⟨Z801,(R Z4964 u91 91),Z801,Z801⟩,⟨Z1957,(R Z5476 u91 91),Z1957,Z1957⟩,⟨(R (R (R Z2904 u52 52) u54 54) u64 64),Z6761,(R (R (R Z2904 u52 52) u54 54) u64 64),(R (R (R Z2904 u52 52) u54 54) u64 64)⟩,⟨(R Z4201 u86 86),(R (R (R Z7593 u28 28) u44 44) u108 108),(R Z4201 u86 86),(R Z4201 u86 86)⟩⟩⟩,⟨⟨⟨Z162,Z4476,(R Z7848 u52 52),Z162⟩,⟨Z1189,(R Z5121 u84 84),Z1189,Z1189⟩,⟨Z2207,(R Z5582 u93 93),Z2207,Z2207⟩,⟨Z3470,(R (R Z6955 u44 44) u108 108),Z3470,Z3470⟩⟩,⟨⟨(R u71 Z368 71),(R Z4761 u84 84),(R u71 Z368 71),(R u71 Z368 71)⟩,⟨(R u65 Z1692 65),(R (R Z5228 u86 86) u93 93),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2495,Z5699,Z2495,Z2495⟩,⟨Z3763,Z7173,Z3763,Z3763⟩⟩,⟨⟨Z680,Z4887,Z680,Z680⟩,⟨Z1831,(R Z5305 u86 86),Z1831,Z1831⟩,⟨(R (R Z2740 u54 54) u61 61),Z5805,(R (R Z2740 u54 54) u61 61),(R (R Z2740 u54 54) u61 61)⟩,⟨Z4002,(R (R Z7419 u44 44) u108 108),Z4002,Z4002⟩⟩,⟨⟨Z880,Z4996,Z880,Z880⟩,⟨(R u7 Z1990 7),(R Z5500 u91 91),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u57 Z2939 57),Z6811,(R u57 Z2939 57),(R u57 Z2939 57)⟩,⟨(R Z4237 u86 86),(R Z7665 u52 52),(R Z4237 u86 86),(R Z4237 u86 86)⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z232 65) 71),Z4578,(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R u90 (R u89 Z1316 89) 90),(R Z5142 u84 84),(R u90 (R u89 Z1316 89) 90),(R u90 (R u89 Z1316 89) 90)⟩,⟨(R (R Z2319 u46 46) u61 61),Z5606,(R (R Z2319 u46 46) u61 61),(R (R Z2319 u46 46) u61 61)⟩,⟨Z3545,Z7003,Z3545,Z3545⟩⟩,⟨⟨Z499,(R Z4781 u86 86),Z499,Z499⟩,⟨Z1739,(R Z5245 u86 86),Z1739,Z1739⟩,⟨(R (R (R Z2581 u52 52) u54 54) u58 58),Z5723,(R (R (R Z2581 u52 52) u54 54) u58 58),(R (R (R Z2581 u52 52) u54 54) u58 58)⟩,⟨Z3806,(R (R Z7234 u44 44) u108 108),Z3806,Z3806⟩⟩,⟨⟨(R u71 Z736 71),(R Z4910 u84 84),(R u71 Z736 71),(R u71 Z736 71)⟩,⟨(R Z1870 u108 108),(R Z5432 u91 91),(R Z1870 u108 108),(R Z1870 u108 108)⟩,⟨(R u126 Z2809 126),Z5840,(R u126 Z2809 126),(R u126 Z2809 126)⟩,⟨Z4078,(R (R (R Z7484 u44 44) u52 52) u108 108),Z4078,Z4078⟩⟩,⟨⟨(R (R (R Z967 u81 81) u84 84) u91 91),Z5040,(R (R (R Z967 u81 81) u84 84) u91 91),(R (R (R Z967 u81 81) u84 84) u91 91)⟩,⟨Z2035,(R Z5521 u93 93),Z2035,Z2035⟩,⟨(R (R (R Z3119 u122 122) u123 123) u128 128),Z6858,(R (R (R Z3119 u122 122) u123 123) u128 128),(R (R (R Z3119 u122 122) u123 123) u128 128)⟩,⟨(R Z4346 u91 91),(R (R Z7727 u44 44) u108 108),(R Z4346 u91 91),(R Z4346 u91 91)⟩⟩⟩⟩,⟨⟨⟨⟨Z35,(R Z4403 u93 93),Z7769,Z35⟩,⟨(R u30 Z1081 30),(R (R Z5071 u84 84) u86 86),(R u30 Z1081 30),(R u30 Z1081 30)⟩,⟨Z2074,(R Z5545 u93 93),Z2074,Z2074⟩,⟨Z3353,(R Z6895 u74 74),Z3353,Z3353⟩⟩,⟨⟨(R u71 Z324 71),Z4698,(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R u62 (R u30 Z1520 30) 62),(R Z5176 u84 84),(R u62 (R u30 Z1520 30) 62),(R u62 (R u30 Z1520 30) 62)⟩,⟨Z2402,Z5653,Z2402,Z2402⟩,⟨Z3665,(R Z7069 u74 74),Z3665,Z3665⟩⟩,⟨⟨(R (R Z571 u28 28) u44 44),Z4832,(R (R Z571 u28 28) u44 44),(R (R Z571 u28 28) u44 44)⟩,⟨Z1763,(R Z5271 u86 86),Z1763,Z1763⟩,⟨Z2645,Z5759,Z2645,Z2645⟩,⟨Z3858,(R (R (R Z7288 u44 44) u52 52) u108 108),Z3858,Z3858⟩⟩,⟨⟨Z785,(R Z4934 u86 86),Z785,Z785⟩,⟨Z1928,(R Z5461 u91 91),Z1928,Z1928⟩,⟨(R u127 Z2862 127),Z6723,(R u127 Z2862 127),(R u127 Z2862 127)⟩,⟨(R Z4158 u84 84),(R (R Z7557 u44 44) u108 108),(R Z4158 u84 84),(R Z4158 u84 84)⟩⟩⟩,⟨⟨⟨(R Z87 u74 74),Z4434,(R Z7815 u52 52),(R Z87 u74 74)⟩,⟨(R u71 Z1158 71),(R (R Z5108 u84 84) u93 93),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R u57 Z2102 57),(R Z5567 u93 93),(R u57 Z2102 57),(R u57 Z2102 57)⟩,⟨Z3415,Z6925,Z3415,Z3415⟩⟩,⟨⟨(R u7 Z340 7),Z4746,(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R (R Z1654 u94 94) u128 128),(R (R Z5215 u86 86) u91 91),(R (R Z1654 u94 94) u128 128),(R (R Z1654 u94 94) u128 128)⟩,⟨(R u127 Z2443 127),Z5681,(R u127 Z2443 127),(R u127 Z2443 127)⟩,⟨Z3724,(R (R (R Z7124 u44 44) u74 74) u108 108),Z3724,Z3724⟩⟩,⟨⟨(R (R Z646 u73 73) u93 93),Z4862,(R (R Z646 u73 73) u93 93),(R (R Z646 u73 73) u93 93)⟩,⟨Z1803,(R Z5289 u86 86),Z1803,Z1803⟩,⟨Z2704,Z5783,Z2704,Z2704⟩,⟨Z3939,(R (R Z7373 u44 44) u108 108),Z3939,Z3939⟩⟩,⟨⟨Z805,(R Z4969 u93 93),Z805,Z805⟩,⟨Z1963,(R Z5482 u91 91),Z1963,Z1963⟩,⟨Z2910,Z6779,Z2910,Z2910⟩,⟨(R Z4206 u86 86),(R (R Z7614 u44 44) u108 108),(R Z4206 u86 86),(R Z4206 u86 86)⟩⟩⟩,⟨⟨⟨(R Z188 u84 84),Z4490,(R Z188 u84 84),(R Z188 u84 84)⟩,⟨Z1200,(R Z5127 u84 84),Z1200,Z1200⟩,⟨(R Z2213 u44 44),Z5589,(R Z2213 u44 44),(R Z2213 u44 44)⟩,⟨Z3489,(R Z6969 u52 52),Z3489,Z3489⟩⟩,⟨⟨(R u1 Z389 1),(R Z4765 u84 84),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1714,(R (R Z5232 u86 86) u93 93),Z1714,Z1714⟩,⟨(R (R Z2505 u108 108) u128 128),Z5708,(R (R Z2505 u108 108) u128 128),(R (R Z2505 u108 108) u128 128)⟩,⟨Z3778,(R (R Z7198 u44 44) u108 108),Z3778,Z3778⟩⟩,⟨⟨(R Z702 u94 94),Z4892,(R Z702 u94 94),(R Z702 u94 94)⟩,⟨Z1845,(R (R Z5418 u91 91) u93 93),Z1845,Z1845⟩,⟨Z2748,Z5812,Z2748,Z2748⟩,⟨Z4018,(R (R Z7440 u44 44) u108 108),Z4018,Z4018⟩⟩,⟨⟨(R Z889 u26 26),Z5008,(R Z889 u26 26),(R Z889 u26 26)⟩,⟨(R u7 Z1997 7),(R Z5506 u91 91),(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u57 Z3020 57),(R (R Z6825 u44 44) u108 108),(R u57 Z3020 57),(R u57 Z3020 57)⟩,⟨(R Z4244 u86 86),(R (R (R Z7683 u44 44) u52 52) u108 108),(R Z4244 u86 86),(R Z4244 u86 86)⟩⟩⟩,⟨⟨⟨Z268,Z4598,Z268,Z268⟩,⟨(R (R Z1363 u25 25) u28 28),(R Z5148 u84 84),(R (R Z1363 u25 25) u28 28),(R (R Z1363 u25 25) u28 28)⟩,⟨(R (R Z2344 u105 105) u125 125),Z5614,(R (R Z2344 u105 105) u125 125),(R (R Z2344 u105 105) u125 125)⟩,⟨Z3575,(R Z7020 u52 52),Z3575,Z3575⟩⟩,⟨⟨Z512,(R Z4804 u91 91),Z512,Z512⟩,⟨Z1744,(R Z5250 u86 86),Z1744,Z1744⟩,⟨Z2598,Z5728,Z2598,Z2598⟩,⟨Z3824,(R Z7248 u28 28),Z3824,Z3824⟩⟩,⟨⟨(R u71 Z745 71),(R Z4915 u84 84),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1893,(R Z5443 u91 91),Z1893,Z1893⟩,⟨Z2825,Z5850,Z2825,Z2825⟩,⟨Z4094,Z7495,Z4094,Z4094⟩⟩,⟨⟨Z973,Z5051,Z973,Z973⟩,⟨Z2043,(R Z5526 u93 93),Z2043,Z2043⟩,⟨(R u127 Z3257 127),(R Z6867 u52 52),(R u127 Z3257 127),(R u127 Z3257 127)⟩,⟨(R Z4355 u91 91),(R Z7742 u28 28),(R Z4355 u91 91),(R Z4355 u91 91)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R Z4372 u93 93),(R (R (R Z7750 u28 28) u44 44) u108 108),(R u1 Z7 1)⟩,⟨(R (R Z995 u28 28) u52 52),(R (R Z5060 u84 84) u86 86),(R (R Z995 u28 28) u52 52),(R (R Z995 u28 28) u52 52)⟩,⟨Z2057,(R Z5533 u93 93),Z2057,Z2057⟩,⟨Z3317,(R Z6876 u52 52),Z3317,Z3317⟩⟩,⟨⟨(R Z294 u86 86),Z4638,(R Z294 u86 86),(R Z294 u86 86)⟩,⟨(R u90 Z1436 90),(R Z5154 u84 84),(R u90 Z1436 90),(R u90 Z1436 90)⟩,⟨(R u126 Z2380 126),Z5623,(R u126 Z2380 126),(R u126 Z2380 126)⟩,⟨Z3618,(R (R (R Z7049 u44 44) u74 74) u108 108),Z3618,Z3618⟩⟩,⟨⟨(R Z541 u73 73),(R Z4813 u93 93),(R Z541 u73 73),(R Z541 u73 73)⟩,⟨Z1752,(R Z5256 u86 86),Z1752,Z1752⟩,⟨(R (R Z2608 u113 113) u122 122),Z5740,(R (R Z2608 u113 113) u122 122),(R (R Z2608 u113 113) u122 122)⟩,⟨Z3829,Z7265,Z3829,Z3829⟩⟩,⟨⟨Z758,(R (R Z4923 u86 86) u93 93),Z758,Z758⟩,⟨Z1903,(R Z5449 u91 91),Z1903,Z1903⟩,⟨Z2837,Z5858,Z2837,Z2837⟩,⟨Z4114,(R Z7510 u52 52),Z4114,Z4114⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z4416 u93 93),(R (R Z7787 u44 44) u108 108),(R u1 Z40 1)⟩,⟨(R u30 Z1090 30),(R (R Z5093 u84 84) u91 91),(R u30 Z1090 30),(R u30 Z1090 30)⟩,⟨Z2079,(R Z5551 u93 93),Z2079,Z2079⟩,⟨Z3375,Z6905,Z3375,Z3375⟩⟩,⟨⟨(R u71 Z329 71),(R Z4733 u84 84),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R u127 Z1588 127),(R Z5185 u84 84),(R u127 Z1588 127),(R u127 Z1588 127)⟩,⟨Z2423,Z5661,Z2423,Z2423⟩,⟨Z3691,(R Z7075 u74 74),Z3691,Z3691⟩⟩,⟨⟨(R Z593 u74 74),Z4840,(R Z593 u74 74),(R Z593 u74 74)⟩,⟨Z1773,(R Z5277 u86 86),Z1773,Z1773⟩,⟨(R (R Z2661 u113 113) u123 123),Z5766,(R (R Z2661 u113 113) u123 123),(R (R Z2661 u113 113) u123 123)⟩,⟨Z3863,Z7298,Z3863,Z3863⟩⟩,⟨⟨Z794,(R Z4956 u91 91),Z794,Z794⟩,⟨(R (R Z1950 u46 46) u54 54),(R Z5467 u91 91),(R (R Z1950 u46 46) u54 54),(R (R Z1950 u46 46) u54 54)⟩,⟨(R u127 Z2868 127),(R Z6733 u74 74),(R u127 Z2868 127),(R u127 Z2868 127)⟩,⟨(R Z4174 u84 84),(R Z7578 u28 28),(R Z4174 u84 84),(R Z4174 u84 84)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4450,(R (R (R Z7828 u44 44) u52 52) u108 108),(R u7 (R u1 Z101 1) 7)⟩,⟨(R u71 Z1169 71),(R (R Z5113 u84 84) u93 93),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R (R (R Z2162 u44 44) u46 46) u58 58),(R Z5573 u93 93),(R (R (R Z2162 u44 44) u46 46) u58 58),(R (R (R Z2162 u44 44) u46 46) u58 58)⟩,⟨Z3427,Z6934,Z3427,Z3427⟩⟩,⟨⟨(R u71 Z361 71),(R (R Z4754 u84 84) u93 93),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R u1 Z1663 1),(R (R Z5220 u86 86) u91 91),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2463,Z5688,Z2463,Z2463⟩,⟨Z3739,(R (R (R Z7148 u44 44) u74 74) u108 108),Z3739,Z3739⟩⟩,⟨⟨Z653,Z4874,Z653,Z653⟩,⟨Z1815,(R Z5296 u86 86),Z1815,Z1815⟩,⟨(R Z2715 u84 84),Z5793,(R Z2715 u84 84),(R Z2715 u84 84)⟩,⟨(R Z3978 u84 84),(R (R (R Z7393 u44 44) u52 52) u108 108),(R Z3978 u84 84),(R Z3978 u84 84)⟩⟩,⟨⟨Z810,(R Z4976 u93 93),Z810,Z810⟩,⟨Z1971,(R Z5491 u91 91),Z1971,Z1971⟩,⟨Z2920,(R Z6791 u52 52),Z2920,Z2920⟩,⟨(R Z4224 u86 86),(R (R Z7627 u44 44) u108 108),(R Z4224 u86 86),(R Z4224 u86 86)⟩⟩⟩,⟨⟨⟨Z194,Z4518,Z194,Z194⟩,⟨Z1217,(R Z5132 u84 84),Z1217,Z1217⟩,⟨(R (R Z2241 u105 105) u123 123),Z5595,(R (R Z2241 u105 105) u123 123),(R (R Z2241 u105 105) u123 123)⟩,⟨Z3505,(R (R Z6988 u44 44) u108 108),Z3505,Z3505⟩⟩,⟨⟨Z455,(R Z4772 u86 86),Z455,Z455⟩,⟨Z1726,(R Z5238 u86 86),Z1726,Z1726⟩,⟨(R u57 Z2516 57),Z5714,(R u57 Z2516 57),(R u57 Z2516 57)⟩,⟨Z3786,(R Z7205 u28 28),Z3786,Z3786⟩⟩,⟨⟨(R u7 Z713 7),Z4899,(R u7 Z713 7),(R u7 Z713 7)⟩,⟨Z1860,(R (R Z5423 u91 91) u93 93),Z1860,Z1860⟩,⟨(R (R Z2767 u113 113) u125 125),Z5825,(R (R Z2767 u113 113) u125 125),(R (R Z2767 u113 113) u125 125)⟩,⟨Z4042,(R (R (R Z7449 u28 28) u44 44) u108 108),Z4042,Z4042⟩⟩,⟨⟨Z926,Z5016,Z926,Z926⟩,⟨(R u71 Z2016 71),(R Z5513 u93 93),(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R u57 Z3034 57),(R Z6840 u28 28),(R u57 Z3034 57),(R u57 Z3034 57)⟩,⟨(R Z4318 u91 91),(R (R Z7701 u44 44) u108 108),(R Z4318 u91 91),(R Z4318 u91 91)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z4386 u93 93),(R (R Z7757 u28 28) u52 52),(R u1 Z18 1)⟩,⟨(R (R (R Z1070 u81 81) u86 86) u93 93),(R (R Z5064 u84 84) u86 86),(R (R (R Z1070 u81 81) u86 86) u93 93),(R (R (R Z1070 u81 81) u86 86) u93 93)⟩,⟨Z2067,(R Z5537 u93 93),Z2067,Z2067⟩,⟨Z3326,(R Z6883 u52 52),Z3326,Z3326⟩⟩,⟨⟨(R Z298 u86 86),Z4658,(R Z298 u86 86),(R Z298 u86 86)⟩,⟨(R u30 Z1455 30),(R Z5161 u84 84),(R u30 Z1455 30),(R u30 Z1455 30)⟩,⟨(R u126 Z2388 126),Z5635,(R u126 Z2388 126),(R u126 Z2388 126)⟩,⟨Z3644,(R Z7056 u74 74),Z3644,Z3644⟩⟩,⟨⟨Z547,(R Z4818 u93 93),Z547,Z547⟩,⟨Z1756,(R Z5262 u86 86),Z1756,Z1756⟩,⟨Z2613,Z5745,Z2613,Z2613⟩,⟨Z3833,(R (R Z7274 u44 44) u108 108),Z3833,Z3833⟩⟩,⟨⟨Z771,(R Z4927 u86 86),Z771,Z771⟩,⟨Z1919,(R Z5454 u91 91),Z1919,Z1919⟩,⟨Z2852,Z5869,Z2852,Z2852⟩,⟨(R (R Z4136 u84 84) u93 93),(R Z7525 u28 28),(R (R Z4136 u84 84) u93 93),(R (R Z4136 u84 84) u93 93)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4425,(R (R Z7804 u44 44) u108 108),(R u1 Z44 1)⟩,⟨(R u7 Z1137 7),(R (R Z5100 u84 84) u91 91),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u57 Z2086 57),(R Z5559 u93 93),(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨Z3384,Z6912,Z3384,Z3384⟩⟩,⟨⟨(R u71 Z333 71),Z4738,(R u71 Z333 71),(R u71 Z333 71)⟩,⟨(R u30 Z1620 30),(R (R (R Z5208 u86 86) u91 91) u93 93),(R u30 Z1620 30),(R u30 Z1620 30)⟩,⟨(R u127 Z2433 127),Z5666,(R u127 Z2433 127),(R u127 Z2433 127)⟩,⟨Z3712,(R Z7083 u74 74),Z3712,Z3712⟩⟩,⟨⟨(R (R Z598 u74 74) u108 108),Z4849,(R (R Z598 u74 74) u108 108),(R (R Z598 u74 74) u108 108)⟩,⟨Z1788,(R Z5281 u86 86),Z1788,Z1788⟩,⟨Z2693,Z5772,Z2693,Z2693⟩,⟨Z3875,(R (R Z7303 u44 44) u108 108),Z3875,Z3875⟩⟩,⟨⟨Z798,(R Z4961 u91 91),Z798,Z798⟩,⟨Z1954,(R Z5471 u91 91),Z1954,Z1954⟩,⟨Z2888,Z6751,Z2888,Z2888⟩,⟨(R (R Z4196 u86 86) u91 91),(R Z7589 u28 28),(R (R Z4196 u86 86) u91 91),(R (R Z4196 u86 86) u91 91)⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z4460,(R (R Z7843 u44 44) u108 108),(R u71 (R u65 Z127 65) 71)⟩,⟨(R u71 Z1175 71),(R Z5118 u84 84),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R (R (R Z2187 u74 74) u105 105) u122 122),(R Z5578 u93 93),(R (R (R Z2187 u74 74) u105 105) u122 122),(R (R (R Z2187 u74 74) u105 105) u122 122)⟩,⟨Z3439,Z6941,Z3439,Z3439⟩⟩,⟨⟨(R u71 Z365 71),(R Z4758 u84 84),(R u71 Z365 71),(R u71 Z365 71)⟩,⟨(R u1 Z1672 1),(R (R Z5225 u86 86) u93 93),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2482,Z5695,Z2482,Z2482⟩,⟨Z3759,(R (R (R Z7163 u44 44) u74 74) u108 108),Z3759,Z3759⟩⟩,⟨⟨(R u30 Z658 30),Z4881,(R u30 Z658 30),(R u30 Z658 30)⟩,⟨Z1819,(R Z5301 u86 86),Z1819,Z1819⟩,⟨Z2719,Z5802,Z2719,Z2719⟩,⟨(R Z3994 u93 93),Z7412,(R Z3994 u93 93),(R Z3994 u93 93)⟩⟩,⟨⟨Z864,Z4988,Z864,Z864⟩,⟨(R u7 Z1984 7),(R Z5496 u91 91),(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R Z2928 u128 128),(R (R Z6802 u44 44) u108 108),(R Z2928 u128 128),(R Z2928 u128 128)⟩,⟨(R Z4231 u86 86),(R Z7641 u52 52),(R Z4231 u86 86),(R Z4231 u86 86)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),Z4542,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R (R Z1231 u84 84) u86 86),(R Z5139 u84 84),(R (R Z1231 u84 84) u86 86),(R (R Z1231 u84 84) u86 86)⟩,⟨Z2313,Z5600,Z2313,Z2313⟩,⟨Z3515,(R Z6996 u28 28),Z3515,Z3515⟩⟩,⟨⟨Z493,(R Z4778 u86 86),Z493,Z493⟩,⟨Z1732,(R Z5242 u86 86),Z1732,Z1732⟩,⟨(R u57 Z2524 57),Z5719,(R u57 Z2524 57),(R u57 Z2524 57)⟩,⟨Z3801,(R Z7225 u52 52),Z3801,Z3801⟩⟩,⟨⟨(R u7 Z722 7),(R (R Z4907 u84 84) u93 93),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1867,(R (R Z5427 u91 91) u93 93),Z1867,Z1867⟩,⟨(R u126 Z2800 126),Z5835,(R u126 Z2800 126),(R u126 Z2800 126)⟩,⟨(R Z4062 u91 91),(R (R Z7470 u44 44) u108 108),(R Z4062 u91 91),(R Z4062 u91 91)⟩⟩,⟨⟨Z938,Z5027,Z938,Z938⟩,⟨(R u71 Z2022 71),(R Z5517 u93 93),(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R (R (R (R Z3094 u28 28) u44 44) u58 58) u64 64),(R (R Z6846 u28 28) u52 52),(R (R (R (R Z3094 u28 28) u44 44) u58 58) u64 64),(R (R (R (R Z3094 u28 28) u44 44) u58 58) u64 64)⟩,⟨(R Z4334 u91 91),(R Z7716 u52 52),(R Z4334 u91 91),(R Z4334 u91 91)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R Z4397 u93 93),(R (R (R (R Z7764 u28 28) u44 44) u52 52) u108 108),(R u65 Z27 65)⟩,⟨Z1077,(R (R Z5068 u84 84) u86 86),Z1077,Z1077⟩,⟨Z2071,(R Z5542 u93 93),Z2071,Z2071⟩,⟨Z3339,(R Z6892 u74 74),Z3339,Z3339⟩⟩,⟨⟨(R u71 Z320 71),Z4674,(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R u62 (R u30 Z1510 30) 62),(R Z5170 u84 84),(R u62 (R u30 Z1510 30) 62),(R u62 (R u30 Z1510 30) 62)⟩,⟨(R u126 Z2394 126),Z5644,(R u126 Z2394 126),(R u126 Z2394 126)⟩,⟨Z3653,(R Z7063 u74 74),Z3653,Z3653⟩⟩,⟨⟨(R Z568 u44 44),(R Z4822 u93 93),(R Z568 u44 44),(R Z568 u44 44)⟩,⟨Z1760,(R Z5268 u86 86),Z1760,Z1760⟩,⟨(R Z2634 u52 52),Z5755,(R Z2634 u52 52),(R Z2634 u52 52)⟩,⟨Z3840,(R (R Z7279 u44 44) u108 108),Z3840,Z3840⟩⟩,⟨⟨Z779,(R Z4931 u86 86),Z779,Z779⟩,⟨Z1923,(R Z5458 u91 91),Z1923,Z1923⟩,⟨Z2857,Z6717,Z2857,Z2857⟩,⟨(R Z4146 u84 84),(R (R Z7542 u44 44) u108 108),(R Z4146 u84 84),(R Z4146 u84 84)⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4429,(R (R Z7812 u44 44) u108 108),(R u65 Z67 65)⟩,⟨(R u7 Z1145 7),(R (R Z5105 u84 84) u93 93),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R u57 Z2095 57),(R Z5563 u93 93),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨Z3390,Z6920,Z3390,Z3390⟩⟩,⟨⟨(R u7 Z337 7),Z4742,(R u7 Z337 7),(R u7 Z337 7)⟩,⟨Z1640,(R (R Z5212 u86 86) u91 91),Z1640,Z1640⟩,⟨(R u127 Z2439 127),Z5670,(R u127 Z2439 127),(R u127 Z2439 127)⟩,⟨Z3719,(R (R Z7105 u52 52) u74 74),Z3719,Z3719⟩⟩,⟨⟨Z618,Z4856,Z618,Z618⟩,⟨Z1796,(R Z5286 u86 86),Z1796,Z1796⟩,⟨Z2698,Z5779,Z2698,Z2698⟩,⟨(R Z3903 u84 84),(R Z7330 u52 52),(R Z3903 u84 84),(R Z3903 u84 84)⟩⟩,⟨⟨Z802,(R Z4966 u93 93),Z802,Z802⟩,⟨Z1960,(R Z5477 u91 91),Z1960,Z1960⟩,⟨Z2905,(R Z6762 u52 52),Z2905,Z2905⟩,⟨(R Z4202 u86 86),(R (R Z7595 u28 28) u52 52),(R Z4202 u86 86),(R Z4202 u86 86)⟩⟩⟩,⟨⟨⟨Z164,Z4478,(R (R (R Z7849 u44 44) u52 52) u108 108),Z164⟩,⟨Z1193,(R Z5122 u84 84),Z1193,Z1193⟩,⟨Z2209,(R Z5584 u93 93),Z2209,Z2209⟩,⟨Z3471,(R Z6957 u52 52),Z3471,Z3471⟩⟩,⟨⟨(R u71 Z369 71),(R Z4762 u84 84),(R u71 Z369 71),(R u71 Z369 71)⟩,⟨(R u65 Z1698 65),(R (R Z5229 u86 86) u93 93),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R (R Z2501 u108 108) u128 128),Z5700,(R (R Z2501 u108 108) u128 128),(R (R Z2501 u108 108) u128 128)⟩,⟨Z3764,Z7181,Z3764,Z3764⟩⟩,⟨⟨Z693,Z4889,Z693,Z693⟩,⟨(R (R Z1839 u44 44) u52 52),(R Z5307 u86 86),(R (R Z1839 u44 44) u52 52),(R (R Z1839 u44 44) u52 52)⟩,⟨(R (R Z2741 u54 54) u61 61),Z5807,(R (R Z2741 u54 54) u61 61),(R (R Z2741 u54 54) u61 61)⟩,⟨Z4010,(R Z7421 u52 52),Z4010,Z4010⟩⟩,⟨⟨(R Z885 u26 26),Z4997,(R Z885 u26 26),(R Z885 u26 26)⟩,⟨(R u7 Z1993 7),(R Z5501 u91 91),(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u57 Z2940 57),(R (R Z6814 u44 44) u108 108),(R u57 Z2940 57),(R u57 Z2940 57)⟩,⟨(R Z4239 u86 86),(R (R Z7669 u44 44) u108 108),(R Z4239 u86 86),(R Z4239 u86 86)⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z233 65) 71),Z4582,(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R (R (R u90 (R Z1340 u74 74) 90) u94 94) u122 122),(R Z5143 u84 84),(R (R (R u90 (R Z1340 u74 74) 90) u94 94) u122 122),(R (R (R u90 (R Z1340 u74 74) 90) u94 94) u122 122)⟩,⟨(R (R Z2320 u46 46) u61 61),Z5608,(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,⟨Z3546,Z7009,Z3546,Z3546⟩⟩,⟨⟨Z500,(R Z4782 u86 86),Z500,Z500⟩,⟨Z1740,(R Z5247 u86 86),Z1740,Z1740⟩,⟨(R (R (R Z2582 u52 52) u54 54) u58 58),Z5725,(R (R (R Z2582 u52 52) u54 54) u58 58),(R (R (R Z2582 u52 52) u54 54) u58 58)⟩,⟨Z3818,Z7241,Z3818,Z3818⟩⟩,⟨⟨(R u71 Z739 71),(R Z4911 u84 84),(R u71 Z739 71),(R u71 Z739 71)⟩,⟨Z1871,(R Z5436 u91 91),Z1871,Z1871⟩,⟨(R u126 Z2812 126),Z5841,(R u126 Z2812 126),(R u126 Z2812 126)⟩,⟨Z4082,(R (R Z7485 u44 44) u108 108),Z4082,Z4082⟩⟩,⟨⟨(R (R Z968 u84 84) u91 91),Z5045,(R (R Z968 u84 84) u91 91),(R (R Z968 u84 84) u91 91)⟩,⟨Z2036,(R Z5522 u93 93),Z2036,Z2036⟩,⟨(R (R (R (R Z3120 u108 108) u122 122) u123 123) u128 128),(R (R Z6859 u44 44) u108 108),(R (R (R (R Z3120 u108 108) u122 122) u123 123) u128 128),(R (R (R (R Z3120 u108 108) u122 122) u123 123) u128 128)⟩,⟨(R Z4350 u91 91),(R (R (R Z7728 u44 44) u52 52) u108 108),(R Z4350 u91 91),(R Z4350 u91 91)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),(R Z4404 u93 93),(R (R Z7772 u44 44) u108 108),(R u1 Z36 1)⟩,⟨Z1082,(R (R (R Z5088 u84 84) u91 91) u93 93),Z1082,Z1082⟩,⟨Z2075,(R Z5546 u93 93),Z2075,Z2075⟩,⟨Z3355,(R Z6896 u74 74),Z3355,Z3355⟩⟩,⟨⟨(R u71 Z325 71),Z4702,(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R u30 (R Z1521 u26 26) 30),(R Z5178 u84 84),(R u30 (R Z1521 u26 26) 30),(R u30 (R Z1521 u26 26) 30)⟩,⟨Z2403,Z5655,Z2403,Z2403⟩,⟨Z3670,(R Z7070 u74 74),Z3670,Z3670⟩⟩,⟨⟨(R (R Z572 u28 28) u44 44),Z4833,(R (R Z572 u28 28) u44 44),(R (R Z572 u28 28) u44 44)⟩,⟨Z1764,(R Z5272 u86 86),Z1764,Z1764⟩,⟨Z2646,Z5761,Z2646,Z2646⟩,⟨Z3859,(R (R Z7289 u44 44) u108 108),Z3859,Z3859⟩⟩,⟨⟨Z787,(R Z4935 u86 86),Z787,Z787⟩,⟨Z1931,(R Z5462 u91 91),Z1931,Z1931⟩,⟨Z2863,Z6725,Z2863,Z2863⟩,⟨(R Z4162 u84 84),(R (R (R Z7562 u44 44) u52 52) u108 108),(R Z4162 u84 84),(R Z4162 u84 84)⟩⟩⟩,⟨⟨⟨Z88,Z4438,(R (R Z7819 u44 44) u108 108),Z88⟩,⟨(R u71 Z1161 71),(R (R Z5109 u84 84) u93 93),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨Z2136,(R Z5568 u93 93),Z2136,Z2136⟩,⟨Z3417,Z6927,Z3417,Z3417⟩⟩,⟨⟨(R u7 Z341 7),Z4748,(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R (R Z1655 u94 94) u128 128),(R (R Z5216 u86 86) u91 91),(R (R Z1655 u94 94) u128 128),(R (R Z1655 u94 94) u128 128)⟩,⟨(R u127 Z2444 127),Z5682,(R u127 Z2444 127),(R u127 Z2444 127)⟩,⟨Z3733,(R (R Z7126 u52 52) u74 74),Z3733,Z3733⟩⟩,⟨⟨(R Z649 u93 93),Z4865,(R Z649 u93 93),(R Z649 u93 93)⟩,⟨Z1805,(R Z5290 u86 86),Z1805,Z1805⟩,⟨Z2706,Z5784,Z2706,Z2706⟩,⟨Z3947,(R Z7375 u52 52),Z3947,Z3947⟩⟩,⟨⟨Z806,(R Z4971 u93 93),Z806,Z806⟩,⟨Z1965,(R Z5484 u91 91),Z1965,Z1965⟩,⟨Z2911,Z6780,Z2911,Z2911⟩,⟨(R Z4212 u86 86),(R (R Z7619 u44 44) u108 108),(R Z4212 u86 86),(R Z4212 u86 86)⟩⟩⟩,⟨⟨⟨Z189,Z4494,Z189,Z189⟩,⟨Z1201,(R Z5128 u84 84),Z1201,Z1201⟩,⟨(R (R (R Z2236 u105 105) u108 108) u123 123),Z5590,(R (R (R Z2236 u105 105) u108 108) u123 123),(R (R (R Z2236 u105 105) u108 108) u123 123)⟩,⟨Z3491,(R (R Z6978 u44 44) u108 108),Z3491,Z3491⟩⟩,⟨⟨(R u1 Z392 1),(R Z4766 u84 84),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1718,(R (R Z5233 u86 86) u93 93),Z1718,Z1718⟩,⟨(R (R Z2506 u108 108) u128 128),Z5709,(R (R Z2506 u108 108) u128 128),(R (R Z2506 u108 108) u128 128)⟩,⟨Z3780,Z7199,Z3780,Z3780⟩⟩,⟨⟨(R (R Z703 u74 74) u94 94),Z4894,(R (R Z703 u74 74) u94 94),(R (R Z703 u74 74) u94 94)⟩,⟨Z1847,(R (R Z5419 u91 91) u93 93),Z1847,Z1847⟩,⟨Z2749,Z5814,Z2749,Z2749⟩,⟨Z4022,(R Z7442 u52 52),Z4022,Z4022⟩⟩,⟨⟨(R u90 Z910 90),Z5009,(R u90 Z910 90),(R u90 Z910 90)⟩,⟨(R u71 Z2007 71),(R Z5509 u93 93),(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨(R u57 Z3021 57),(R Z6829 u28 28),(R u57 Z3021 57),(R u57 Z3021 57)⟩,⟨(R Z4246 u86 86),(R Z7690 u28 28),(R Z4246 u86 86),(R Z4246 u86 86)⟩⟩⟩,⟨⟨⟨Z269,Z4602,Z269,Z269⟩,⟨(R (R Z1364 u25 25) u28 28),(R Z5149 u84 84),(R (R Z1364 u25 25) u28 28),(R (R Z1364 u25 25) u28 28)⟩,⟨(R Z2345 u125 125),Z5615,(R Z2345 u125 125),(R Z2345 u125 125)⟩,⟨Z3579,(R (R Z7027 u44 44) u108 108),Z3579,Z3579⟩⟩,⟨⟨Z514,(R Z4807 u91 91),Z514,Z514⟩,⟨Z1746,(R Z5251 u86 86),Z1746,Z1746⟩,⟨Z2599,Z5733,Z2599,Z2599⟩,⟨Z3825,(R Z7252 u28 28),Z3825,Z3825⟩⟩,⟨⟨(R u71 Z746 71),(R Z4916 u84 84),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1894,(R Z5444 u91 91),Z1894,Z1894⟩,⟨Z2826,Z5853,Z2826,Z2826⟩,⟨Z4098,(R (R Z7497 u44 44) u108 108),Z4098,Z4098⟩⟩,⟨⟨Z976,Z5052,Z976,Z976⟩,⟨Z2044,(R Z5527 u93 93),Z2044,Z2044⟩,⟨(R (R u127 (R (R Z3258 u123 123) u125 125) 127) u128 128),Z6869,(R (R u127 (R (R Z3258 u123 123) u125 125) 127) u128 128),(R (R u127 (R (R Z3258 u123 123) u125 125) 127) u128 128)⟩,⟨(R Z4356 u91 91),(R Z7743 u28 28),(R Z4356 u91 91),(R Z4356 u91 91)⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p26933 ok26933)
