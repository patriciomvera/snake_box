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
private def s35038 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3375445) (lf 15570567200) (lf 90117)) (node (lf 123708011454617) (lf 125359359058016) (lf 123708011454617) (lf 123708011454617)) (node (lf 98531217785703672605851654) (lf 126459138850856) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 15772459235) (lf 1053968771943579750) (lf 15772459235) (lf 15772459235))) (node (node (lf 614411) (lf 83571943604235) (lf 127556906319946) (lf 614411)) (node (lf 11879669901) (lf 7527109335172172431384) (lf 11879669901) (lf 11879669901)) (node (lf 114912724082885) (lf 7527136375461634375738) (lf 114912724082885) (lf 114912724082885)) (node (lf 1630363545428901930) (lf 15570370568) (lf 1630363545428901930) (lf 1630363545428901930))) (node (node (lf 12013756563) (lf 117657073008680) (lf 12013756563) (lf 12013756563)) (node (lf 1499191) (lf 1080949679992406044) (lf 1499191) (lf 1499191)) (node (lf 132506252353737) (lf 9150485886046581620800) (lf 132506252353737) (lf 132506252353737)) (node (lf 1085497268139327664) (lf 765696601867108372) (lf 1085497268139327664) (lf 1085497268139327664))) (node (node (lf 1286173) (lf 963875882433953856) (lf 1286173) (lf 1286173)) (node (lf 7084410014100092207262) (lf 9150593952646429409308) (lf 7084410014100092207262) (lf 7084410014100092207262)) (node (lf 122610245066907) (lf 8855392030659290234956) (lf 122610245066907) (lf 122610245066907)) (node (lf 3293461) (lf 7674755344256643710998) (lf 3293461) (lf 3293461)))) (node (node (node (lf 1597575) (lf 3277151) (lf 1044931881713664038) (lf 1597575)) (node (lf 12013854883) (lf 136354743771256) (lf 12013854883) (lf 12013854883)) (node (lf 8486466157489704943750) (lf 7527136373262611120182) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 1062977070778040516) (lf 101164196724744) (lf 1062977070778040516) (lf 1062977070778040516))) (node (node (lf 13758603405) (lf 864774700399067160) (lf 111063828348996) (lf 13758603405)) (node (lf 4228259887) (lf 8855301930079440338968) (lf 4228259887) (lf 4228259887)) (node (lf 8707800064226900869260) (lf 7896125300132025040954) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 1941739) (lf 7674521151578461880332) (lf 1941739) (lf 1941739))) (node (node (lf 47832447049751) (lf 900819990092513334) (lf 47832447049751) (lf 47832447049751)) (node (lf 828762948696850582) (lf 7527109337371195686940) (lf 828762948696850582) (lf 828762948696850582)) (node (lf 5839151123) (lf 9150539929242110165056) (lf 5839151123) (lf 5839151123)) (node (lf 7986798647) (lf 11811553300) (lf 7986798647) (lf 7986798647))) (node (node (lf 990879889489084556) (lf 1116998269764829248) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 6644342851) (lf 1116992771199516712) (lf 6644342851) (lf 6644342851)) (node (lf 14832803997) (lf 8855401042256591503444) (lf 14832803997) (lf 14832803997)) (node (lf 3277089) (lf 1044923084815204378) (lf 3277089) (lf 3277089)))) (node (node (node (lf 9463472261) (lf 3441003) (lf 12349423658) (lf 9463472261)) (node (lf 30239321546787) (lf 7526974227183351070744) (lf 30239321546787) (lf 30239321546787)) (node (lf 128106595131529) (lf 8633995060882726027318) (lf 128106595131529) (lf 128106595131529)) (node (lf 128108608413863) (lf 828752500516749320) (lf 128108608413863) (lf 128108608413863))) (node (node (lf 1695919) (lf 819740903416971292) (lf 122059750096976) (lf 1695919)) (node (lf 1450033) (lf 8855392002071987912728) (lf 1450033) (lf 1450033)) (node (lf 14966989007) (lf 8265105217603160948794) (lf 14966989007) (lf 14966989007)) (node (lf 16175194347) (lf 87970325725196) (lf 16175194347) (lf 16175194347))) (node (node (lf 18143619768329) (lf 1080963975187660854) (lf 18143619768329) (lf 18143619768329)) (node (lf 3959840795) (lf 8486367050803601473564) (lf 3959840795) (lf 3959840795)) (node (lf 120960574963908) (lf 9150593972437638709312) (lf 120960574963908) (lf 120960574963908)) (node (lf 1818814) (lf 7453178242589612261398) (lf 1818814) (lf 1818814))) (node (node (lf 12819112095) (lf 125358016880716) (lf 12819112095) (lf 12819112095)) (node (lf 46734412161093) (lf 1008911876090232872) (lf 46734412161093) (lf 46734412161093)) (node (lf 15101321375) (lf 9150666041026793046100) (lf 15101321375) (lf 15101321375)) (node (lf 3178801) (lf 6493992592248802672672) (lf 3178801) (lf 3178801)))) (node (node (node (lf 1122313) (lf 3359091) (lf 1044943977012838448) (lf 1122313)) (node (lf 26940786647049) (lf 963853888912687128) (lf 26940786647049) (lf 26940786647049)) (node (lf 129206509461699) (lf 8855419040162426601526) (lf 129206509461699) (lf 129206509461699)) (node (lf 136905372803301) (lf 127555697967112) (lf 136905372803301) (lf 136905372803301))) (node (node (lf 14026940557) (lf 125354795687964) (lf 14026940557) (lf 14026940557)) (node (lf 3691405347) (lf 1117018062114979864) (lf 3691405347) (lf 3691405347)) (node (lf 62127843418129) (lf 1035953271103864890) (lf 62127843418129) (lf 62127843418129)) (node (lf 202317723713584) (lf 108861046964236) (lf 202317723713584) (lf 202317723713584))) (node (node (lf 101165808427144) (lf 1035930175722176523) (lf 101165808427144) (lf 101165808427144)) (node (lf 35738356244535) (lf 8855392004271011168284) (lf 35738356244535) (lf 35738356244535)) (node (lf 118211594469526) (lf 8634031099575349706824) (lf 118211594469526) (lf 118211594469526)) (node (lf 3260681) (lf 96767089967126) (lf 3260681) (lf 3260681))) (node (node (lf 87045020344130017658339344) (lf 1008923973335646294) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (node (lf 117111747289221) (lf 125358553333800) (lf 117111747289221) (lf 117111747289221)) (node (lf 123710025212065) (lf 9150639020528540401750) (lf 123710025212065) (lf 123710025212065)) (node (lf 3440961) (lf 891813892027105312) (lf 3440961) (lf 3440961))))) (node (node (node (node (lf 286731) (lf 3490133) (lf 91270471270436) (lf 286731)) (node (lf 8265006124671624773784) (lf 1053965467167572064) (lf 8265006124671624773784) (lf 8265006124671624773784)) (node (lf 127007083520195) (lf 1117021358502264872) (lf 127007083520195) (lf 127007083520195)) (node (lf 15504007363) (lf 1117021365750136938) (lf 15504007363) (lf 15504007363))) (node (node (lf 1663115) (lf 109960223064075) (lf 1900728) (lf 1663115)) (node (lf 11879620749) (lf 8264979098121896673304) (lf 11879620749) (lf 11879620749)) (node (lf 121509793849541) (lf 1026926280639512634) (lf 121509793849541) (lf 121509793849541)) (node (lf 131407411962059) (lf 747674506507747340) (lf 131407411962059) (lf 131407411962059))) (node (node (lf 46731190542357) (lf 15301148683) (lf 46731190542357) (lf 46731190542357)) (node (lf 11437512784544503578662) (lf 7379517370382741323804) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 8855446076609906966728) (lf 8265060184905422045248) (lf 8855446076609906966728) (lf 8855446076609906966728)) (node (lf 811091) (lf 738678302235164692) (lf 811091) (lf 811091))) (node (node (lf 15944730714125) (lf 1008911878707740736) (lf 15944730714125) (lf 15944730714125)) (node (lf 1441187619047604256) (lf 1117018062383415324) (lf 1441187619047604256) (lf 1441187619047604256)) (node (lf 999920078253867162) (lf 9150548943038434689100) (lf 999920078253867162) (lf 999920078253867162)) (node (lf 3277079) (lf 1044949472826228758) (lf 3277079) (lf 3277079)))) (node (node (node (lf 1335443) (lf 3408225) (lf 1044939578295173158) (lf 1335443)) (node (lf 1351717) (lf 1080990361923141643) (lf 1351717) (lf 1351717)) (node (lf 44535120453641) (lf 1026926280371077174) (lf 44535120453641) (lf 44535120453641)) (node (lf 1062977070777794724) (lf 7674521149379438624776) (lf 1062977070777794724) (lf 1062977070777794724))) (node (node (lf 1187975) (lf 963853892201398296) (lf 15570862148) (lf 1187975)) (node (lf 4228243495) (lf 7896107267041817853976) (lf 4228243495) (lf 4228243495)) (node (lf 1695823) (lf 8486421110491804434490) (lf 1695823) (lf 1695823)) (node (lf 15906676941) (lf 6125012663782550487052) (lf 15906676941) (lf 15906676941))) (node (node (lf 118207768879251) (lf 963870384875814966) (lf 118207768879251) (lf 118207768879251)) (node (lf 12416639129) (lf 8264979100320919928860) (lf 12416639129) (lf 12416639129)) (node (lf 14295916691) (lf 8486466149786613104704) (lf 14295916691) (lf 14295916691)) (node (lf 25233924214) (lf 12751192084) (lf 25233924214) (lf 25233924214))) (node (node (lf 2214846491) (lf 963880280480464968) (lf 2214846491) (lf 2214846491)) (node (lf 14161584323) (lf 954865381221548072) (lf 14161584323) (lf 14161584323)) (node (lf 53332690034775) (lf 8855419056655101018196) (lf 53332690034775) (lf 53332690034775)) (node (lf 3162407) (lf 7453250302382673575962) (lf 3162407) (lf 3162407)))) (node (node (node (lf 13221601413) (lf 3162479) (lf 108863060230186) (lf 13221601413)) (node (lf 56628540137507) (lf 8264843990133075312664) (lf 56628540137507) (lf 56628540137507)) (node (lf 8560226109437932765320) (lf 8486457137089800208438) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 131407143297191) (lf 7674593206973476683784) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 2214731789) (lf 864776894657298443) (lf 15973810286) (lf 2214731789)) (node (lf 11216124835161333678096) (lf 8265123213309972791320) (lf 11216124835161333678096) (lf 11216124835161333678096)) (node (lf 16040714443) (lf 8855401027962940342330) (lf 16040714443) (lf 16040714443)) (node (lf 132507192058031) (lf 93467883945996) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 1261021641035644936) (lf 864793392365174842) (lf 1261021641035644936) (lf 1261021641035644936)) (node (lf 105015911276715) (lf 7822320292945868685340) (lf 105015911276715) (lf 105015911276715)) (node (lf 14765695172) (lf 1117018064799334464) (lf 14765695172) (lf 14765695172)) (node (lf 3187075) (lf 7305631311597431685142) (lf 3187075) (lf 3187075))) (node (node (lf 14966579355) (lf 1080976069815566412) (lf 14966579355) (lf 14966579355)) (node (lf 117111478853827) (lf 1116998268757737512) (lf 117111478853827) (lf 117111478853827)) (node (lf 14967070927) (lf 8855419057754612645974) (lf 14967070927) (lf 14967070927)) (node (lf 3359031) (lf 828753601639006240) (lf 3359031) (lf 3359031)))) (node (node (node (lf 79791760605864921497911300) (lf 3252619) (lf 15570698288) (lf 79791760605864921497911300)) (node (lf 1333091880732491784) (lf 1035911484024356888) (lf 1333091880732491784) (lf 1333091880732491784)) (node (lf 8634058124478226456714) (lf 9150593966940080570422) (lf 8634058124478226456714) (lf 8634058124478226456714)) (node (lf 9150666052579048063176) (lf 7674728314962298044424) (lf 9150666052579048063176) (lf 9150666052579048063176))) (node (node (lf 11879587985) (lf 1080949681804935196) (lf 11879587985) (lf 11879587985)) (node (lf 1466531) (lf 9150666008041444212760) (lf 1466531) (lf 1466531)) (node (lf 114912858317001) (lf 8855473085556978401338) (lf 114912858317001) (lf 114912858317001)) (node (lf 132507192107185) (lf 114358605185036) (lf 132507192107185) (lf 132507192107185))) (node (node (lf 87421711769747) (lf 1116994971229945914) (lf 87421711769747) (lf 87421711769747)) (node (lf 11732412989545260630046) (lf 1026938373254332444) (lf 11732412989545260630046) (lf 11732412989545260630046)) (node (lf 52232909905995) (lf 9150548940839411433544) (lf 52232909905995) (lf 52232909905995)) (node (lf 3244301) (lf 12349259798) (lf 3244301) (lf 3244301))) (node (node (lf 123705863954589) (lf 1080981567373705302) (lf 123705863954589) (lf 123705863954589)) (node (lf 7822338331541218279556) (lf 1117009263874179112) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 123709958095008) (lf 1035953273251348570) (lf 123709958095008) (lf 123709958095008)) (node (lf 3178821) (lf 7305766425083811184672) (lf 3178821) (lf 3178821))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3473751) (lf 1044931881579446308) (lf 77978150488493595035746308)) (node (lf 2617548835) (lf 126459139121254) (lf 2617548835) (lf 2617548835)) (node (lf 118211393151171) (lf 7822257256844736544822) (lf 118211393151171) (lf 118211393151171)) (node (lf 8634112179769926238370) (lf 5682227753418909384712) (lf 8634112179769926238370) (lf 8634112179769926238370))) (node (node (lf 9887797105876965343236) (lf 702645106632753163) (lf 107764890763326) (lf 9887797105876965343236)) (node (lf 96768433094796) (lf 8855274908481676066840) (lf 96768433094796) (lf 96768433094796)) (node (lf 130306155323589) (lf 9150449853951027707962) (lf 130306155323589) (lf 130306155323589)) (node (lf 1071986469458690250) (lf 891789696731086860) (lf 1071986469458690250) (lf 1071986469458690250))) (node (node (lf 83418980732527781374738436) (lf 128651921014824) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 101717107957911) (lf 8043600157037493141532) (lf 101717107957911) (lf 101717107957911)) (node (lf 8855446076609906933904) (lf 9150503900445091135552) (lf 8855446076609906933904) (lf 8855446076609906933904)) (node (lf 1859795) (lf 855771894291628052) (lf 1859795) (lf 1859795))) (node (node (lf 2214830101) (lf 125357211607104) (lf 2214830101) (lf 2214830101)) (node (lf 106115288670369) (lf 9150666010240467468316) (lf 106115288670369) (lf 106115288670369)) (node (lf 15101305051) (lf 1035953272311824460) (lf 15101305051) (lf 15101305051)) (node (lf 3490073) (lf 1044957169407737878) (lf 3490073) (lf 3490073)))) (node (node (node (lf 872488965) (lf 3514795) (lf 108862791794726) (lf 872488965)) (node (lf 160531180961796) (lf 1117021359509012586) (lf 160531180961796) (lf 160531180961796)) (node (lf 1477224663142137864) (lf 9150449851752004452406) (lf 1477224663142137864) (lf 1477224663142137864)) (node (lf 61029808136231) (lf 5903651732698609958920) (lf 61029808136231) (lf 61029808136231))) (node (node (lf 1302667) (lf 125354527219736) (lf 114362497499206) (lf 1302667)) (node (lf 12819243183) (lf 9150485864056349065240) (lf 12819243183) (lf 12819243183)) (node (lf 7449747535) (lf 8043735281518988918842) (lf 7449747535) (lf 7449747535)) (node (lf 62129856929895) (lf 7453178237092054122508) (lf 62129856929895) (lf 62129856929895))) (node (node (lf 6715326495144419672198) (lf 125356540485686) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 136901614297241) (lf 8855274910680699322396) (lf 136901614297241) (lf 136901614297241)) (node (lf 14698569923) (lf 8265123235300205346880) (lf 14698569923) (lf 14698569923)) (node (lf 2039992) (lf 13288128532) (lf 2039992) (lf 2039992))) (node (node (lf 2080595991) (lf 125357748478024) (lf 2080595991) (lf 2080595991)) (node (lf 15235342531) (lf 125356808290344) (lf 15235342531) (lf 15235342531)) (node (lf 53332690001951) (lf 9150593983432754987092) (lf 53332690001951) (lf 53332690001951)) (node (lf 3408169) (lf 104463939911706) (lf 3408169) (lf 3408169)))) (node (node (node (lf 73735) (lf 3342703) (lf 12349472816) (lf 73735)) (node (lf 127005875298467) (lf 8855139800492854706200) (lf 127005875298467) (lf 127005875298467)) (node (lf 1663051) (lf 8043744286519220420662) (lf 1663051) (lf 1663051)) (node (lf 1071984270166769830) (lf 93467615510536) (lf 1071984270166769830) (lf 1071984270166769830))) (node (node (lf 3288473609) (lf 954848891969896476) (lf 3288473609) (lf 3288473609)) (node (lf 132504104607919) (lf 1026943870544117784) (lf 132504104607919) (lf 132504104607919)) (node (lf 1712209) (lf 8634058113476532584506) (lf 1712209) (lf 1712209)) (node (lf 16040943823) (lf 909828289194442764) (lf 16040943823) (lf 16040943823))) (node (node (lf 101715631349911) (lf 963872583899070522) (lf 101715631349911) (lf 101715631349911)) (node (lf 104466155454618) (lf 7896125283639350624284) (lf 104466155454618) (lf 104466155454618)) (node (lf 12618104422856248672326) (lf 9150639008433912496192) (lf 12618104422856248672326) (lf 12618104422856248672326)) (node (lf 3293443) (lf 6494001593950499291158) (lf 3293443) (lf 3293443))) (node (node (lf 1318945) (lf 125358553751636) (lf 1318945) (lf 1318945)) (node (lf 125908377182403) (lf 963882476215304232) (lf 125908377182403) (lf 125908377182403)) (node (lf 8265145767599913156766) (lf 9150593984532266614870) (lf 8265145767599913156766) (lf 8265145767599913156766)) (node (lf 3506491) (lf 1044926383752790048) (lf 3506491) (lf 3506491)))) (node (node (node (lf 7379382255801213173892) (lf 3449251) (lf 909834889216999492) (lf 7379382255801213173892)) (node (lf 12550791339) (lf 6863008534118911098904) (lf 12550791339) (lf 12550791339)) (node (lf 44535388921925) (lf 1117018064128245814) (lf 44535388921925) (lf 44535388921925)) (node (lf 1117024664621465800) (lf 108860778528776) (lf 1117024664621465800) (lf 1117024664621465800))) (node (node (lf 1204243) (lf 100064886702120) (lf 1204243) (lf 1204243)) (node (lf 12282388627) (lf 900805692213231644) (lf 12282388627) (lf 12282388627)) (node (lf 132505178595529) (lf 7527172407557188288576) (lf 132505178595529) (lf 132505178595529)) (node (lf 132507057856721) (lf 1071984264059142156) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 120407060603027) (lf 900825483422728203) (lf 120407060603027) (lf 120407060603027)) (node (lf 12953575607) (lf 8265123215508996046876) (lf 12953575607) (lf 12953575607)) (node (lf 1558297154224209946) (lf 1035953272043389000) (lf 1558297154224209946) (lf 1558297154224209946)) (node (lf 3211535) (lf 7305793441184017317910) (lf 3211535) (lf 3211535))) (node (node (lf 88521223381137) (lf 1008926172358901850) (lf 88521223381137) (lf 88521223381137)) (node (lf 8412670172896167501956) (lf 1080981565829988392) (lf 8412670172896167501956) (lf 8412670172896167501956)) (node (lf 1859683) (lf 9150639022727563657306) (lf 1859683) (lf 1859683)) (node (lf 3293511) (lf 1044942876427452448) (lf 3293511) (lf 3293511))))) (node (node (node (node (lf 1335429) (lf 3440987) (lf 15570599972) (lf 1335429)) (node (lf 11476967587) (lf 131956697071623) (lf 11476967587) (lf 11476967587)) (node (lf 7896134315035445444742) (lf 1026922981836144694) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 130307766132933) (lf 7674476113383164837896) (lf 130307766132933) (lf 130307766132933))) (node (node (lf 13758505101) (lf 819738704125280280) (lf 114361960628286) (lf 13758505101)) (node (lf 129754184581260) (lf 8265006119719660945432) (lf 129754184581260) (lf 129754184581260)) (node (lf 121509793800333) (lf 1026930678686089274) (lf 121509793800333) (lf 121509793800333)) (node (lf 1071985919098699946) (lf 5682272791614206427148) (lf 1071985919098699946) (lf 1071985919098699946))) (node (node (lf 30238650343447) (lf 136348502523944) (lf 30238650343447) (lf 30238650343447)) (node (lf 105015642841255) (lf 8633895967397272535068) (lf 105015642841255) (lf 105015642841255)) (node (lf 6107603027) (lf 1026937276158607424) (lf 6107603027) (lf 6107603027)) (node (lf 8121147495) (lf 127554086502420) (lf 8121147495) (lf 8121147495))) (node (node (lf 121506572230797) (lf 1053947873035026443) (lf 121506572230797) (lf 121506572230797)) (node (lf 106115624206496) (lf 125356539822120) (lf 106115624206496) (lf 106115624206496)) (node (lf 15101305045) (lf 9150639015030982262860) (lf 15101305045) (lf 15101305045)) (node (lf 3277083) (lf 6272613645666841002010) (lf 3277083) (lf 3277083)))) (node (node (node (lf 1409392645) (lf 3408231) (lf 122056931524646) (lf 1409392645)) (node (lf 1351813) (lf 702645107438092312) (lf 1351813) (lf 1351813)) (node (lf 128107132035271) (lf 8855337975369133785142) (lf 128107132035271) (lf 128107132035271)) (node (lf 131407277777123) (lf 6493974564656153624584) (lf 131407277777123) (lf 131407277777123))) (node (node (lf 1433735) (lf 1116976279532273688) (lf 130855172161606) (lf 1433735)) (node (lf 16040452267) (lf 9150503878454858579992) (lf 16040452267) (lf 16040452267)) (node (lf 7449731143) (lf 8634031091878768312378) (lf 7449731143) (lf 7449731143)) (node (lf 61030076833839) (lf 6272613637970259607564) (lf 61030076833839) (lf 61030076833839))) (node (node (lf 7896026205551422750854) (lf 1053942375476805639) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 1116998273120780440) (lf 7822284264148849655836) (lf 1116998273120780440) (lf 1116998273120780440)) (node (lf 186922681647172) (lf 9150566950839874437184) (lf 186922681647172) (lf 186922681647172)) (node (lf 1933532) (lf 127557308121108) (lf 1933532) (lf 1933532))) (node (node (lf 6375596055) (lf 1117002667811340360) (lf 6375596055) (lf 6375596055)) (node (lf 1613893) (lf 1116994970222805032) (lf 1613893) (lf 1613893)) (node (lf 15101321435) (lf 1117018066141511764) (lf 15101321435) (lf 15101321435)) (node (lf 3162411) (lf 108861986488346) (lf 3162411) (lf 3162411)))) (node (node (node (lf 1122439) (lf 3457393) (lf 1044939578966261808) (lf 1122439)) (node (lf 1035927981531652230) (lf 864774695634141208) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 129206509478091) (lf 8855401025763917086774) (lf 129206509478091) (lf 129206509478091)) (node (lf 128108608659657) (lf 8191147077034557440008) (lf 128108608659657) (lf 128108608659657))) (node (node (lf 5436219409) (lf 981870490002604060) (lf 5436219409) (lf 5436219409)) (node (lf 132504104607889) (lf 9150593950447406153752) (lf 132504104607889) (lf 132504104607889)) (node (lf 53331750395977) (lf 8486511182484352008250) (lf 53331750395977) (lf 53331750395977)) (node (lf 8855513644349823500462) (lf 104463000387596) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 87971199107208) (lf 125356808290311) (lf 87971199107208) (lf 87971199107208)) (node (lf 483357) (lf 7896161312436369653788) (lf 483357) (lf 483357)) (node (lf 122609976631447) (lf 1026932878648901704) (lf 122609976631447) (lf 122609976631447)) (node (lf 3547567) (lf 8191102048734865047574) (lf 3547567) (lf 3547567))) (node (node (lf 53330676293661) (lf 1080980467862077524) (lf 53330676293661) (lf 53330676293661)) (node (lf 125908377215173) (lf 1080976068271767592) (lf 125908377215173) (lf 125908377215173)) (node (lf 193520556818464) (lf 1117018066275729494) (lf 193520556818464) (lf 193520556818464)) (node (lf 3309885) (lf 7305703374689027883040) (lf 3309885) (lf 3309885)))) (node (node (node (lf 1138699) (lf 3187075) (lf 13289062470) (lf 1138699)) (node (lf 15772115115) (lf 8633895965198249279512) (lf 15772115115) (lf 15772115115)) (node (lf 1495239061920104516) (lf 8855491097756464660534) (lf 1495239061920104516) (lf 1495239061920104516)) (node (lf 61030076604459) (lf 114358336749576) (lf 61030076604459) (lf 61030076604459))) (node (node (lf 5570224147) (lf 109960223064104) (lf 5570224147) (lf 5570224147)) (node (lf 12349489316) (lf 1008892084880736284) (lf 12349489316) (lf 12349489316)) (node (lf 114912724066449) (lf 8265042170506912530496) (lf 114912724066449) (lf 114912724066449)) (node (lf 1085498367919587536) (lf 10066509844) (lf 1085498367919587536) (lf 1085498367919587536))) (node (node (lf 8043492070650799079562) (lf 918839886428602432) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 12819325103) (lf 1026943870812553244) (lf 12819325103) (lf 12819325103)) (node (lf 122610379350219) (lf 9150639012831959007304) (lf 122610379350219) (lf 122610379350219)) (node (lf 3326223) (lf 1044942875756363798) (lf 3326223) (lf 3326223))) (node (node (lf 123705863938193) (lf 1035947767908483083) (lf 123705863938193) (lf 123705863938193)) (node (lf 56630687899719) (lf 1117012562409111592) (lf 56630687899719) (lf 56630687899719)) (node (lf 7181459523) (lf 1080989269927788640) (lf 7181459523) (lf 7181459523)) (node (lf 3457353) (lf 7674755349754201849888) (lf 3457353) (lf 3457353)))))) (node (node (node (node (node (lf 155653) (lf 3391829) (lf 130852622024736) (lf 155653)) (node (lf 123708011454609) (lf 125359359090784) (lf 123708011454609) (lf 123708011454609)) (node (lf 98531217821735768226848774) (lf 128658162139176) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 15369789635) (lf 1080990369707851878) (lf 15369789635) (lf 15369789635))) (node (node (lf 1155211) (lf 85770966892555) (lf 13960151120) (lf 1155211)) (node (lf 15906250923) (lf 7822257240352062128152) (lf 15906250923) (lf 15906250923)) (node (lf 121510062301387) (lf 7822284280641524072506) (lf 121510062301387) (lf 121510062301387)) (node (lf 1630361895557480490) (lf 130851011411976) (lf 1630361895557480490) (lf 1630361895557480490))) (node (node (lf 14161240211) (lf 119855827861544) (lf 14161240211) (lf 14161240211)) (node (lf 30239992635415) (lf 1116978477548240924) (lf 30239992635415) (lf 30239992635415)) (node (lf 123709085524113) (lf 7822338327135587500096) (lf 123709085524113) (lf 123709085524113)) (node (lf 974947) (lf 855768595756695572) (lf 974947) (lf 974947))) (node (node (lf 18143888236565) (lf 963875879145439243) (lf 18143888236565) (lf 18143888236565)) (node (lf 1581121) (lf 1035953269090598940) (lf 1581121) (lf 1581121)) (node (lf 122610245001371) (lf 9150539935839179931724) (lf 122610245001371) (lf 122610245001371)) (node (lf 3162391) (lf 111060741341206) (lf 3162391) (lf 3162391)))) (node (node (node (lf 1204363) (lf 3318163) (lf 936849888703545382) (lf 1204363)) (node (lf 15235080355) (lf 1053968763756265483) (lf 15235080355) (lf 15235080355)) (node (lf 1646665) (lf 7822284278442500816950) (lf 1646665) (lf 1646665)) (node (lf 1062977070778040484) (lf 9126969352) (lf 1062977070778040484) (lf 1062977070778040484))) (node (node (lf 7526974222789667537028) (lf 900803497418096664) (lf 114362363281476) (lf 7526974222789667537028)) (node (lf 7449485359) (lf 9150449835259330035736) (lf 7449485359) (lf 7449485359)) (node (lf 8707854109071898132620) (lf 8043699252721969889338) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 16175177957) (lf 82472767504396) (lf 16175177957) (lf 16175177957))) (node (node (lf 84022336846697872777953286) (lf 918834388602028086) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 855785096552431766) (lf 7822257242551085383708) (lf 855785096552431766) (lf 855785096552431766)) (node (lf 14430150867) (lf 8043744292016778559552) (lf 14430150867) (lf 14430150867)) (node (lf 7986667575) (lf 127555160375316) (lf 7986667575) (lf 7986667575))) (node (node (lf 120956816408716) (lf 1116998270033264704) (lf 120956816408716) (lf 120956816408716)) (node (lf 5033746499) (lf 864793387331960872) (lf 5033746499) (lf 5033746499)) (node (lf 14832738461) (lf 9150548947436481200212) (lf 14832738461) (lf 14832738461)) (node (lf 3195173) (lf 7674593216869081333786) (lf 3195173) (lf 3195173)))) (node (node (node (lf 11074084997) (lf 3457387) (lf 127555698245674) (lf 11074084997)) (node (lf 30239724216359) (lf 7822122132363240767512) (lf 30239724216359) (lf 30239724216359)) (node (lf 128107132035209) (lf 8855355989767643299894) (lf 128107132035209) (lf 128107132035209)) (node (lf 131407143526599) (lf 90169080578056) (lf 131407143526599) (lf 131407143526599))) (node (node (lf 7600842271574581133446) (lf 837755301658050588) (lf 15570960464) (lf 7600842271574581133446)) (node (lf 62126769446953) (lf 9150539907251877609496) (lf 62126769446953) (lf 62126769446953)) (node (lf 16040730831) (lf 1026938375267598394) (lf 16040730831) (lf 16040730831)) (node (lf 132507192090831) (lf 7453232280287582666764) (lf 132507192090831) (lf 132507192090831))) (node (node (lf 18143619751945) (lf 1080963975456096310) (lf 18143619751945) (lf 18143619751945)) (node (lf 3959775259) (lf 8633941003393546321948) (lf 3959775259) (lf 3959775259)) (node (lf 14765695186) (lf 1035953271506518080) (lf 14765695186) (lf 14765695186)) (node (lf 15973728446) (lf 7674539171474529533974) (lf 15973728446) (lf 15973728446))) (node (node (lf 14966595743) (lf 125358016397323) (lf 14966595743) (lf 14966595743)) (node (lf 46734412128261) (lf 125357210992680) (lf 46734412128261) (lf 46734412128261)) (node (lf 122610245099727) (lf 1026940576169934934) (lf 122610245099727) (lf 122610245099727)) (node (lf 3211569) (lf 7305649331493499338784) (lf 3211569) (lf 3211569)))) (node (node (node (lf 40134926082057) (lf 3391859) (lf 111062486171696) (lf 40134926082057)) (node (lf 1333091880732508196) (lf 981868287690604568) (lf 1333091880732508196) (lf 1333091880732508196)) (node (lf 129207314768067) (lf 9150566945342316298294) (lf 129207314768067) (lf 129207314768067)) (node (lf 132506789388489) (lf 104462731952136) (lf 132506789388489) (lf 132506789388489))) (node (node (lf 10805715081) (lf 1035913685262712860) (lf 10805715081) (lf 10805715081)) (node (lf 3691405331) (lf 8855473066865280729112) (lf 3691405331) (lf 3691405331)) (node (lf 62128917192777) (lf 1053967669613379642) (lf 62128917192777) (lf 62128917192777)) (node (lf 1657386792661942320) (lf 1044943974596919308) (lf 1657386792661942320) (lf 1657386792661942320))) (node (node (lf 1269787) (lf 1053944576715079738) (lf 1269787) (lf 1269787)) (node (lf 34638576148527) (lf 9150539909450900865052) (lf 34638576148527) (lf 34638576148527)) (node (lf 122060220711062) (lf 8855392028460266979400) (lf 122060220711062) (lf 122060220711062)) (node (lf 3293449) (lf 1044931880639922198) (lf 3293449) (lf 3293449))) (node (node (lf 87046200935750735069642768) (lf 125358687969366) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (node (lf 125907840311429) (lf 1035944469373550632) (lf 125907840311429) (lf 125907840311429)) (node (lf 123710025113761) (lf 9150666042126304673878) (lf 123710025113761) (lf 123710025113761)) (node (lf 3506497) (lf 936849888300892192) (lf 3506497) (lf 3506497))))) (node (node (node (node (lf 548875) (lf 3539285) (lf 1044926384021225508) (lf 548875)) (node (lf 8265006124671624773776) (lf 1080987064931844192) (lf 8265006124671624773776) (lf 8265006124671624773776)) (node (lf 118211393167559) (lf 1117024657037197352) (lf 118211393167559) (lf 118211393167559)) (node (lf 15504007331) (lf 1117024664285020272) (lf 15504007331) (lf 15504007331))) (node (node (lf 1155085) (lf 117656804573195) (lf 15973417070) (lf 1155085)) (node (lf 15906250917) (lf 1026922979822878744) (lf 15906250917) (lf 15906250917)) (node (lf 130305886871749) (lf 8486367067296275890234) (lf 130305886871749) (lf 130305886871749)) (node (lf 131407411962027) (lf 765688905285664780) (lf 131407411962027) (lf 131407411962027))) (node (node (lf 46730922074117) (lf 15301959720) (lf 46730922074117) (lf 46730922074117)) (node (lf 11437512784544503578646) (lf 7527091322972686172188) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 8265082710607389065360) (lf 1026932878112030784) (lf 8265082710607389065360) (lf 8265082710607389065360)) (node (lf 811059) (lf 747685501624123412) (lf 811059) (lf 811059))) (node (node (lf 1946378261) (lf 125357210992647) (lf 1946378261) (lf 1946378261)) (node (lf 106115691389105) (lf 8855473069064303984668) (lf 106115691389105) (lf 106115691389105)) (node (lf 999920078253801626) (lf 1026940575498846284) (lf 999920078253801626) (lf 999920078253801626)) (node (lf 3293463) (lf 122055857782806) (lf 3293463) (lf 3293463)))) (node (node (node (lf 1597587) (lf 3440993) (lf 107763280150566) (lf 1597587)) (node (lf 1315073083908046852) (lf 1080990363735162982) (lf 1315073083908046852) (lf 1315073083908046852)) (node (lf 44535120437257) (lf 8486367065097252634678) (lf 44535120437257) (lf 44535120437257)) (node (lf 1892455) (lf 82472499068936) (lf 1892455) (lf 1892455))) (node (node (lf 1302673) (lf 981868290710913048) (lf 130855037943876) (lf 1302673)) (node (lf 7449468967) (lf 8265042148516679974936) (lf 7449468967) (lf 7449468967)) (node (lf 5436465227) (lf 8855355991966666555450) (lf 5436465227) (lf 5436465227)) (node (lf 1941733) (lf 6272586616372495335436) (lf 1941733) (lf 1941733))) (node (node (lf 100615985488019) (lf 981884783385329718) (lf 100615985488019) (lf 100615985488019)) (node (lf 16711622839) (lf 1026922980091314204) (lf 16711622839) (lf 16711622839)) (node (lf 14698602707) (lf 8634040102376557953088) (lf 14698602707) (lf 14698602707)) (node (lf 3080313) (lf 909834881834975252) (lf 3080313) (lf 3080313))) (node (node (lf 2214846487) (lf 981894678989979720) (lf 2214846487) (lf 2214846487)) (node (lf 15235326147) (lf 963872580610506792) (lf 15235326147) (lf 15235326147)) (node (lf 53332690034767) (lf 9150566961834990714964) (lf 53332690034767) (lf 53332690034767)) (node (lf 3211559) (lf 12349292570) (lf 3211559) (lf 3211559)))) (node (node (node (lf 13221798021) (lf 3244399) (lf 111062083518506) (lf 13221798021)) (node (lf 56628540203047) (lf 1026906487148216344) (lf 56628540203047) (lf 56628540203047)) (node (lf 1044945627757707400) (lf 8634031089679745056822) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 1071984270166999238) (lf 91268592222216) (lf 1071984270166999238) (lf 1071984270166999238))) (node (node (lf 3288473613) (lf 864776899690758172) (lf 3288473613) (lf 3288473613)) (node (lf 91882494649641645491159056) (lf 1026940572009185304) (lf 91882494649641645491159056) (lf 91882494649641645491159056)) (node (lf 14966972615) (lf 9150548933142830039098) (lf 14966972615) (lf 14966972615)) (node (lf 16175194319) (lf 828759097855049740) (lf 16175194319) (lf 16175194319))) (node (node (lf 1261025489527685128) (lf 900822189115768890) (lf 1261025489527685128) (lf 1261025489527685128)) (node (lf 105015911276699) (lf 1026930676672823324) (lf 105015911276699) (lf 105015911276699)) (node (lf 1761367) (lf 8855473088855513284672) (lf 1761367) (lf 1761367)) (node (lf 3195139) (lf 87970996813846) (lf 3195139) (lf 3195139))) (node (node (lf 12819095703) (lf 1117004866834595916) (lf 12819095703) (lf 12819095703)) (node (lf 125907571876035) (lf 918844280247222312) (lf 125907571876035) (lf 125907571876035)) (node (lf 14967070879) (lf 9150566962934502342742) (lf 14967070879) (lf 14967070879)) (node (lf 3408183) (lf 7305658338692754096160) (lf 3408183) (lf 3408183)))) (node (node (node (lf 110510650499205) (lf 3375481) (lf 130853695766576) (lf 110510650499205)) (node (lf 1400875) (lf 1053925882802274328) (lf 1400875) (lf 1400875)) (node (lf 8634058123378647646346) (lf 1035953270835429430) (lf 8634058123378647646346) (lf 8634058123378647646346)) (node (lf 1117024664621465828) (lf 107761266884616) (lf 1117024664621465828) (lf 1117024664621465828))) (node (node (lf 14027071633) (lf 1116978478555529244) (lf 14027071633) (lf 14027071633)) (node (lf 1466515) (lf 819740897712603164) (lf 1466515) (lf 1466515)) (node (lf 123709085573325) (lf 9150620990736868098106) (lf 123709085573325) (lf 123709085573325)) (node (lf 132507192074449) (lf 1044949472155140108) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 102815008792731) (lf 1116994971498381370) (lf 102815008792731) (lf 102815008792731)) (node (lf 106115691405487) (lf 8486466129995403804700) (lf 106115691405487) (lf 106115691405487)) (node (lf 52232909840411) (lf 1026940575230410824) (lf 52232909840411) (lf 52232909840411)) (node (lf 3260685) (lf 127555698081814) (lf 3260685) (lf 3260685))) (node (node (lf 106113677910169) (lf 1080981567642140758) (lf 106113677910169) (lf 106113677910169)) (node (lf 8412634141899923931268) (lf 981902372551442472) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 1013431976714698912) (lf 1053967671760863322) (lf 1013431976714698912) (lf 1013431976714698912)) (node (lf 3162439) (lf 104464342564896) (lf 3162439) (lf 3162439))))) (node (node (node (node (lf 1106053) (lf 3490135) (lf 7674737337554715590692) (lf 1106053)) (node (lf 2885984291) (lf 126459138850827) (lf 2885984291) (lf 2885984291)) (node (lf 127007486173379) (lf 7896044233139708969014) (lf 127007486173379) (lf 127007486173379)) (node (lf 128108474425541) (lf 5903588682303826657288) (lf 128108474425541) (lf 128108474425541))) (node (node (lf 9731940485) (lf 702645114081869848) (lf 7674737351848366751806) (lf 9731940485)) (node (lf 129754184630436) (lf 9150422813661565763608) (lf 129754184630436) (lf 129754184630436)) (node (lf 114912724033677) (lf 7527172404258653405242) (lf 114912724033677) (lf 114912724033677)) (node (lf 1071986469458690218) (lf 909804095509004300) (lf 1071986469458690218) (lf 1071986469458690218))) (node (node (lf 10182981044251920580612) (lf 128652189450280) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 105015777091751) (lf 8264961085922410414108) (lf 105015777091751) (lf 105015777091751)) (node (lf 8855446076609772716176) (lf 7896161332227578953792) (lf 8855446076609772716176) (lf 8855446076609772716176)) (node (lf 1859763) (lf 891800691847462932) (lf 1859763) (lf 1859763))) (node (node (lf 1946329101) (lf 1035933476472012864) (lf 1946329101) (lf 1946329101)) (node (lf 869299194036617376) (lf 837769590141796392) (lf 869299194036617376) (lf 869299194036617376)) (node (lf 14832853205) (lf 1053967670821339212) (lf 14832853205) (lf 14832853205)) (node (lf 3522841) (lf 1071984264730230806) (lf 3522841) (lf 3522841)))) (node (node (node (lf 1409359877) (lf 3539297) (lf 111061815083046) (lf 1409359877)) (node (lf 1351843) (lf 1117021359777448042) (lf 1351843) (lf 1351843)) (node (lf 114912455614661) (lf 7896107283534492270646) (lf 114912455614661) (lf 114912455614661)) (node (lf 13208400242012121219142) (lf 84671522357256) (lf 13208400242012121219142) (lf 13208400242012121219142))) (node (node (lf 1433739) (lf 1035911486239457304) (lf 1044949476047454278) (lf 1433739)) (node (lf 16040468655) (lf 8265060162915189489688) (lf 16040468655) (lf 16040468655)) (node (lf 5302214727) (lf 8265096210403906191418) (lf 5302214727) (lf 5302214727)) (node (lf 62129856929871) (lf 84671790792716) (lf 62129856929871) (lf 62129856929871))) (node (node (lf 7895918115861830975622) (lf 125356540518454) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 12953526425) (lf 9150422815860589019164) (lf 12953526425) (lf 12953526425)) (node (lf 14698569875) (lf 1026940574693539904) (lf 14698569875) (lf 14698569875)) (node (lf 16712007864) (lf 936859778536783892) (lf 16712007864) (lf 16712007864))) (node (node (lf 4228112411) (lf 1035937874518523976) (lf 4228112411) (lf 4228112411)) (node (lf 14161633475) (lf 1035930175722176552) (lf 14161633475) (lf 14161633475)) (node (lf 105784551419033653416149022) (lf 1035953272848695380) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (node (lf 3424553) (lf 7305793443383040573466) (lf 3424553) (lf 3424553)))) (node (node (node (lf 188423) (lf 3375473) (lf 127555698294832) (lf 188423)) (node (lf 819750800901554310) (lf 9150287705672744402968) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 50033081294923) (lf 1026938374999162934) (lf 50033081294923) (lf 50033081294923)) (node (lf 1071983720075411622) (lf 1044928581165465608) (lf 1071983720075411622) (lf 1071983720075411622))) (node (node (lf 5435957257) (lf 963856091224653852) (lf 5435957257) (lf 5435957257)) (node (lf 12953460881) (lf 8486511163792654336024) (lf 12953460881) (lf 12953460881)) (node (lf 53331750412361) (lf 8855419042361449857082) (lf 53331750412361) (lf 53331750412361)) (node (lf 16040943791) (lf 936849886958714892) (lf 16040943791) (lf 16040943791))) (node (node (lf 101715094462601) (lf 981886982677020730) (lf 101715094462601) (lf 101715094462601)) (node (lf 104466155389082) (lf 1026932875696111644) (lf 104466155389082) (lf 104466155389082)) (node (lf 12618104422856248672278) (lf 9150666030031676768320) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 3318163) (lf 828753600967917590) (lf 3318163) (lf 3318163))) (node (node (lf 53328528793625) (lf 125358553784404) (lf 53328528793625) (lf 53328528793625)) (node (lf 117111747322053) (lf 981896874993221672) (lf 117111747322053) (lf 117111747322053)) (node (lf 1843297) (lf 1035953272982913110) (lf 1843297) (lf 1843297)) (node (lf 3522875) (lf 7305676353091263610912) (lf 3522875) (lf 3522875)))) (node (node (node (lf 900799099506311300) (lf 3473785) (lf 936856486981271620) (lf 900799099506311300)) (node (lf 15772016811) (lf 7379517368183718068248) (lf 15772016811) (lf 15772016811)) (node (lf 44535388921869) (lf 8634112154473037873206) (lf 44535388921869) (lf 44535388921869)) (node (lf 1117024664621449416) (lf 1044943974328483848) (lf 1117024664621449416) (lf 1117024664621449416))) (node (node (lf 1543675923) (lf 102263641554984) (lf 1543675923) (lf 1543675923)) (node (lf 12550824099) (lf 954848888546983964) (lf 12550824099) (lf 12550824099)) (node (lf 132506252353743) (lf 7822320312737077985344) (lf 132506252353743) (lf 132506252353743)) (node (lf 132507057856689) (lf 693636807732150292) (lf 132507057856689) (lf 132507057856689))) (node (node (lf 120409073885339) (lf 918839882200645639) (lf 120409073885339) (lf 120409073885339)) (node (lf 12953575599) (lf 1026940572277620764) (lf 12953575599) (lf 12953575599)) (node (lf 1558295504352788506) (lf 1053967670552903752) (lf 1558295504352788506) (lf 1558295504352788506)) (node (lf 3244303) (lf 7453367393773962166294) (lf 3244303) (lf 3244303))) (node (node (lf 106113677893785) (lf 125358956036103) (lf 106113677893785) (lf 106113677893785)) (node (lf 1630279) (lf 1117010363385823272) (lf 1630279) (lf 1630279)) (node (lf 7181492323) (lf 9150666044325327929434) (lf 7181492323) (lf 7181492323)) (node (lf 3342663) (lf 7674737335355692335136) (lf 3342663) (lf 3342663))))) (node (node (node (node (lf 1597573) (lf 3473755) (lf 1044928583178731558) (lf 1597573)) (node (lf 12013838499) (lf 131956697260144) (lf 12013838499) (lf 12013838499)) (node (lf 8486430125394151096454) (lf 8633913996089433210934) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 130307766132901) (lf 76974940848136) (lf 130307766132901) (lf 130307766132901))) (node (node (lf 10537246853) (lf 819738704393715736) (lf 15570812990) (lf 10537246853)) (node (lf 1433647) (lf 1026926278357811224) (lf 1433647) (lf 1433647)) (node (lf 130305886822541) (lf 8855337977568157040698) (lf 130305886822541) (lf 130305886822541)) (node (lf 16175177963) (lf 5903633720499123699724) (lf 16175177963) (lf 16175177963))) (node (node (lf 47830836387863) (lf 837769595309211702) (lf 47830836387863) (lf 47830836387863)) (node (lf 105015642841239) (lf 8855256896282189807644) (lf 105015642841239) (lf 105015642841239)) (node (lf 5704933443) (lf 8486457142587358347328) (lf 5704933443) (lf 5704933443)) (node (lf 8121147479) (lf 11140382740) (lf 8121147479) (lf 8121147479))) (node (node (lf 121506840682637) (lf 1053947875249963072) (lf 121506840682637) (lf 121506840682637)) (node (lf 106115221553312) (lf 1035927976698888232) (lf 106115221553312) (lf 106115221553312)) (node (lf 15101305037) (lf 9150666036628746534988) (lf 15101305037) (lf 15101305037)) (node (lf 3178785) (lf 7010483408616565243930) (lf 3178785) (lf 3178785)))) (node (node (node (lf 2483134469) (lf 3424615) (lf 15570616358) (lf 2483134469)) (node (lf 1876133) (lf 6862891440528599253016) (lf 1876133) (lf 1876133)) (node (lf 128106595147913) (lf 9150485880549023481910) (lf 128106595147913) (lf 128106595147913)) (node (lf 128108608643271) (lf 828750301493461000) (lf 128108608643271) (lf 128108608643271))) (node (node (lf 1695879) (lf 1116976279800709144) (lf 122059347443786) (lf 1695879)) (node (lf 12819226791) (lf 8265096191712208519192) (lf 12819226791) (lf 12819226791)) (node (lf 7449862223) (lf 8855392020763685584954) (lf 7449862223) (lf 7449862223)) (node (lf 13503521126143398363182) (lf 7010483400919983849484) (lf 13503521126143398363182) (lf 13503521126143398363182))) (node (node (lf 1253401) (lf 1053942377423388726) (lf 1253401) (lf 1253401)) (node (lf 1531963) (lf 7896071240443822080028) (lf 1531963) (lf 1531963)) (node (lf 186922681647124) (lf 1026943873228472384) (lf 186922681647124) (lf 186922681647124)) (node (lf 16040845503) (lf 1900564) (lf 16040845503) (lf 16040845503))) (node (node (lf 6375858207) (lf 963882479503720524) (lf 6375858207) (lf 6375858207)) (node (lf 42336097181763) (lf 900825483422728232) (lf 42336097181763) (lf 42336097181763)) (node (lf 123710025162959) (lf 8634112170965712289876) (lf 123710025162959) (lf 123710025162959)) (node (lf 3195179) (lf 111061009776666) (lf 3195179) (lf 3195179)))) (node (node (node (lf 1237127) (lf 3482023) (lf 107763951239216) (lf 1237127)) (node (lf 26940786663461) (lf 900803493189976088) (lf 26940786663461) (lf 26940786663461)) (node (lf 120410282221763) (lf 9150548930943806783542) (lf 120410282221763) (lf 120410282221763)) (node (lf 136905372803303) (lf 1044931879700398088) (lf 136905372803303) (lf 136905372803303))) (node (node (lf 9731940489) (lf 125354794778631) (lf 9731940489) (lf 9731940489)) (node (lf 1080969475564880016) (lf 1035953268822163480) (lf 1080969475564880016) (lf 1080969475564880016)) (node (lf 62127843418185) (lf 8634085135074296856634) (lf 62127843418185) (lf 62127843418185)) (node (lf 1974385) (lf 7305793435686459179020) (lf 1974385) (lf 1974385))) (node (node (lf 101165808427158) (lf 125356808921146) (lf 101165808427158) (lf 101165808427158)) (node (lf 532509) (lf 8265096193911231774748) (lf 532509) (lf 532509)) (node (lf 122609976533143) (lf 9150503904843137646664) (lf 122609976533143) (lf 122609976533143)) (node (lf 3178761) (lf 1044926383081701398) (lf 3178761) (lf 3178761))) (node (node (lf 53328528744465) (lf 1117009264881107028) (lf 53328528744465) (lf 53328528744465)) (node (lf 117111478853765) (lf 1117004865827602472) (lf 117111478853765) (lf 117111478853765)) (node (lf 1585320401457250336) (lf 8855473100950141190230) (lf 1585320401457250336) (lf 1585320401457250336)) (node (lf 3162431) (lf 96767761055776) (lf 3162431) (lf 3162431)))) (node (node (node (lf 106507) (lf 3219847) (lf 127556637884486) (lf 106507)) (node (lf 129205167022243) (lf 8855256894083166552088) (lf 129205167022243) (lf 129205167022243)) (node (lf 1495239061920104460) (lf 9150639002936354357302) (lf 1495239061920104460) (lf 1495239061920104460)) (node (lf 58830516477995) (lf 8191291192222633558024) (lf 58830516477995) (lf 58830516477995))) (node (node (lf 10403111059) (lf 112159246352424) (lf 10403111059) (lf 10403111059)) (node (lf 1507506) (lf 125354794876956) (lf 1507506) (lf 1507506)) (node (lf 132506252353741) (lf 1026930679088742464) (lf 132506252353741) (lf 132506252353741)) (node (lf 1085498367919587504) (lf 127553415331860) (lf 1085498367919587504) (lf 1085498367919587504))) (node (node (lf 8043618172539944263818) (lf 954868679756480519) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 12819325087) (lf 8486511165991677591580) (lf 12819325087) (lf 12819325087)) (node (lf 122610379350171) (lf 9150666034429723279432) (lf 122610379350171) (lf 122610379350171)) (node (lf 3195157) (lf 7674737329858134196246) (lf 3195157) (lf 3195157))) (node (node (lf 123708011454621) (lf 1080983766396960858) (lf 123708011454621) (lf 123708011454621)) (node (lf 56630687883331) (lf 125359358738472) (lf 56630687883331) (lf 56630687883331)) (node (lf 7181459491) (lf 1117018066946818144) (lf 7181459491) (lf 7181459491)) (node (lf 3391821) (lf 114359947362336) (lf 3391821) (lf 3391821)))))) (node (node (node (node (node (lf 286725) (lf 3424597) (lf 1071984265401319456) (lf 286725)) (node (lf 7084274890716363292816) (lf 1035951068658057312) (lf 7084274890716363292816) (lf 7084274890716363292816)) (node (lf 98531217821735768159698950) (lf 131956697071656) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 15369789603) (lf 1117019166726881382) (lf 15369789603) (lf 15369789603))) (node (node (lf 1269899) (lf 9060024331) (lf 127557308973136) (lf 1269899)) (node (lf 11476967565) (lf 7896044216647034552344) (lf 11476967565) (lf 11476967565)) (node (lf 130306155323595) (lf 7896071256936496496698) (lf 130306155323595) (lf 130306155323595)) (node (lf 131407546245323) (lf 675616911396077580) (lf 131407546245323) (lf 131407546245323))) (node (node (lf 945853788618670227) (lf 123154362794024) (lf 945853788618670227) (lf 945853788618670227)) (node (lf 34638307581975) (lf 6863008536317934354460) (lf 34638307581975) (lf 34638307581975)) (node (lf 132505178546321) (lf 7896125303430559924288) (lf 132505178546321) (lf 132505178546321)) (node (lf 974931) (lf 891797393312530452) (lf 974931) (lf 974931))) (node (node (lf 18143888236557) (lf 981890280943468608) (lf 18143888236557) (lf 18143888236557)) (node (lf 35738356162593) (lf 1053967667600113692) (lf 35738356162593) (lf 35738356162593)) (node (lf 120410684874907) (lf 1026938376475557964) (lf 120410684874907) (lf 120410684874907)) (node (lf 3211543) (lf 1044946174291296278) (lf 3211543) (lf 3211543)))) (node (node (node (lf 1335435) (lf 3342687) (lf 12349390886) (lf 1335435)) (node (lf 12013887651) (lf 1053968765970890854) (lf 12013887651) (lf 12013887651)) (node (lf 44535120453701) (lf 7896071254737473241142) (lf 44535120453701) (lf 44535120453701)) (node (lf 1044961022799544484) (lf 127552475791368) (lf 1044961022799544484) (lf 1044961022799544484))) (node (node (lf 81605370723245044590002182) (lf 918817895927611416) (lf 1044949475913236548) (lf 81605370723245044590002182)) (node (lf 3154468903) (lf 7527172385566955733016) (lf 3154468903) (lf 3154468903)) (node (lf 8707854107422429315212) (lf 8265060181606887161914) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 16175177933) (lf 1044917586317459468) (lf 16175177933) (lf 16175177933))) (node (node (lf 84023517438318590189256710) (lf 918834388870463542) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 855784546461073558) (lf 7896044218846057807900) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 14698586323) (lf 8265105220901695832128) (lf 14698586323) (lf 14698586323)) (node (lf 2039929) (lf 1507348) (lf 2039929) (lf 2039929))) (node (node (lf 120957017759884) (lf 918844284206678088) (lf 120957017759884) (lf 120957017759884)) (node (lf 13356277955) (lf 900822184887795752) (lf 13356277955) (lf 13356277955)) (node (lf 8265136760400524181660) (lf 1026940576035717204) (lf 8265136760400524181660) (lf 8265136760400524181660)) (node (lf 3227941) (lf 91269800181786) (lf 3227941) (lf 3227941)))) (node (node (node (lf 13221568645) (lf 3506539) (lf 107763548586026) (lf 13221568645)) (node (lf 56628540153895) (lf 7895909108658213191704) (lf 56628540153895) (lf 56628540153895)) (node (lf 1044949476249747652) (lf 9150503894947532996662) (lf 1044949476249747652) (lf 1044949476249747652)) (node (lf 131407143526567) (lf 1044925282630533128) (lf 131407143526567) (lf 131407143526567))) (node (node (lf 1187857) (lf 837755301926486044) (lf 130855843250256) (lf 1187857)) (node (lf 11215908654132681310224) (lf 1026938372985896984) (lf 11215908654132681310224) (lf 11215908654132681310224)) (node (lf 13893198023) (lf 8486466146488078221370) (lf 13893198023) (lf 13893198023)) (node (lf 16175194343) (lf 91268860657676) (lf 16175194343) (lf 16175194343))) (node (node (lf 10330320810210796666888) (lf 1116992772206690358) (lf 10330320810210796666888) (lf 10330320810210796666888)) (node (lf 34638576050203) (lf 8855301932278463594524) (lf 34638576050203) (lf 34638576050203)) (node (lf 14295908548) (lf 1053967670016032832) (lf 14295908548) (lf 14295908548)) (node (lf 15973728446) (lf 1044919786011836438) (lf 15973728446) (lf 15973728446))) (node (node (lf 10671579287) (lf 125358016913484) (lf 10671579287) (lf 10671579287)) (node (lf 11953832472922519257092) (lf 1053947873035026472) (lf 11953832472922519257092) (lf 11953832472922519257092)) (node (lf 14967070935) (lf 8486484176279750525014) (lf 14967070935) (lf 14967070935)) (node (lf 3244337) (lf 90170691190816) (lf 3244337) (lf 3244337)))) (node (node (node (lf 79790579942186610048679940) (lf 3424627) (lf 114361021104176) (lf 79790579942186610048679940)) (node (lf 1333088032240467976) (lf 1008889885857480728) (lf 1333088032240467976) (lf 1333088032240467976)) (node (lf 8043708269824413548682) (lf 1026943872557383734) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 136904835899593) (lf 1044939576281907208) (lf 136904835899593) (lf 136904835899593))) (node (node (lf 11879456905) (lf 1035913683047514123) (lf 11879456905) (lf 11879456905)) (node (lf 1499315) (lf 9150620972045170425880) (lf 1499315) (lf 1499315)) (node (lf 53331750363153) (lf 1080989267377651770) (lf 53331750363153) (lf 53331750363153)) (node (lf 202317723467824) (lf 111060070252556) (lf 202317723467824) (lf 202317723467824))) (node (node (lf 50031738724379) (lf 1080966174210916410) (lf 50031738724379) (lf 50031738724379)) (node (lf 96111964126363120197550110) (lf 8043744272225569259548) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 999917328870719638) (lf 9150539933640156676168) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 3178765) (lf 855785094336987158) (lf 3178765) (lf 3178765))) (node (node (lf 88521357631641) (lf 1035945571099918422) (lf 88521357631641) (lf 88521357631641)) (node (lf 125908377182341) (lf 1053958868151468072) (lf 125908377182341) (lf 125908377182341)) (node (lf 123709890896033) (lf 1026943874973302874) (lf 123709890896033) (lf 123709890896033)) (node (lf 3522881) (lf 12349341728) (lf 3522881) (lf 3522881))))) (node (node (node (node (lf 286739) (lf 3359063) (lf 828759099465662500) (lf 286739)) (node (lf 8265006124671624741008) (lf 1117015861950873696) (lf 8265006124671624741008) (lf 8265006124671624741008)) (node (lf 127007486189767) (lf 7084387493895012302902) (lf 127007486189767) (lf 127007486189767)) (node (lf 15772442819) (lf 9150666053121420951658) (lf 15772442819) (lf 15772442819))) (node (node (lf 9887580933094851559428) (lf 126452897726475) (lf 130857454469230) (lf 9887580933094851559428)) (node (lf 15906250893) (lf 8486340027006813945880) (lf 15906250893) (lf 15906250893)) (node (lf 112713566560397) (lf 8633941019886220738618) (lf 112713566560397) (lf 112713566560397)) (node (lf 131407411765419) (lf 855760899175251980) (lf 131407411765419) (lf 131407411765419))) (node (node (lf 46731190509573) (lf 126452897726504) (lf 46731190509573) (lf 46731190509573)) (node (lf 11437512780695877238806) (lf 7822239228152575868956) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 8855378520966094717072) (lf 8633995066380284166208) (lf 8855378520966094717072) (lf 8855378520966094717072)) (node (lf 679987) (lf 765699900402040852) (lf 679987) (lf 679987))) (node (node (lf 1946378253) (lf 125357211574336) (lf 1946378253) (lf 1946378253)) (node (lf 106115691389089) (lf 9150620974244193681436) (lf 106115691389089) (lf 106115691389089)) (node (lf 990912328639266970) (lf 1026943874033778764) (lf 990912328639266970) (lf 990912328639266970)) (node (lf 3326231) (lf 15570485270) (lf 3326231) (lf 3326231)))) (node (node (node (lf 1597603) (lf 3473761) (lf 1044942876830105638) (lf 1597603)) (node (lf 1315073083908046852) (lf 1117019160485757030) (lf 1315073083908046852) (lf 1315073083908046852)) (node (lf 1477224663142154308) (lf 8633941017687197483062) (lf 1477224663142154308) (lf 1477224663142154308)) (node (lf 61029808365639) (lf 8191029983444245594120) (lf 61029808365639) (lf 61029808365639))) (node (node (lf 1433745) (lf 1008889888475185176) (lf 111063962566726) (lf 1433745)) (node (lf 11879702699) (lf 1026930676404387864) (lf 11879702699) (lf 11879702699)) (node (lf 5436465223) (lf 9150503897146556252218) (lf 5436465223) (lf 5436465223)) (node (lf 1941709) (lf 7010456379322219577356) (lf 1941709) (lf 1941709))) (node (node (lf 118208171532435) (lf 981884783653765174) (lf 118208171532435) (lf 118208171532435)) (node (lf 106115288719513) (lf 8486340029205837201436) (lf 106115288719513) (lf 106115288719513)) (node (lf 14430134467) (lf 8855401031261475225664) (lf 14430134467) (lf 14430134467)) (node (lf 2040040) (lf 936856480001851412) (lf 2040040) (lf 2040040))) (node (node (lf 4228128799) (lf 1008916276754251848) (lf 4228128799) (lf 4228128799)) (node (lf 13624729795) (lf 981886979388424232) (lf 13624729795) (lf 13624729795)) (node (lf 53332690034719) (lf 1026943874570649684) (lf 53332690034719) (lf 53332690034719)) (node (lf 3227943) (lf 127555698114586) (lf 3227943) (lf 3227943)))) (node (node (node (lf 882795696314450053) (lf 3285391) (lf 15570649130) (lf 882795696314450053)) (node (lf 88858040197222780681601030) (lf 8486204919017992585240) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 1044949476249747592) (lf 8855392018564662329398) (lf 1044949476249747592) (lf 1044949476249747592)) (node (lf 1071984270166999206) (lf 8191102041038283653128) (lf 1071984270166999206) (lf 1071984270166999206))) (node (node (lf 5435957261) (lf 900805696441352220) (lf 5435957261) (lf 5435957261)) (node (lf 12953460911) (lf 8855419023669752184856) (lf 12953460911) (lf 12953460911)) (node (lf 16040714439) (lf 8265123232001670463546) (lf 16040714439) (lf 16040714439)) (node (lf 16175194287) (lf 7305703363693911605260) (lf 16175194287) (lf 16175194287))) (node (node (lf 1261025489527668744) (lf 918836587893719098) (lf 1261025489527668744) (lf 1261025489527668744)) (node (lf 105015911211163) (lf 9150485866255372320796) (lf 105015911211163) (lf 105015911211163)) (node (lf 52232641372183) (lf 9150620994035402981440) (lf 52232641372183) (lf 52232641372183)) (node (lf 3227907) (lf 1044923084546768918) (lf 3227907) (lf 3227907))) (node (node (lf 14966579351) (lf 1117004867103031372) (lf 14966579351) (lf 14966579351)) (node (lf 117111747289283) (lf 125357747929128) (lf 117111747289283) (lf 117111747289283)) (node (lf 14967038159) (lf 1026943874704867414) (lf 14967038159) (lf 14967038159)) (node (lf 3424567) (lf 7453232291282698944544) (lf 3424567) (lf 3424567)))) (node (node (node (lf 110511187435657) (lf 3408249) (lf 12752191550) (lf 110511187435657)) (node (lf 10994520702000933650442) (lf 1080947480969150488) (lf 10994520702000933650442) (lf 10994520702000933650442)) (node (lf 8634058124478159274122) (lf 1053967669344944182) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 1080992019110461640) (lf 1044942874816839688) (lf 1080992019110461640) (lf 1080992019110461640))) (node (node (lf 14027202705) (lf 1116978478823964700) (lf 14027202705) (lf 14027202705)) (node (lf 12550856883) (lf 837755296490520604) (lf 12550856883) (lf 12550856883)) (node (lf 132505178595533) (lf 9150639005135377612858) (lf 132505178595533) (lf 132505178595533)) (node (lf 132507192074417) (lf 122055186694156) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 120407194837147) (lf 900825483422728199) (lf 120407194837147) (lf 120407194837147)) (node (lf 106115691405471) (lf 8855401011470265925660) (lf 106115691405471) (lf 106115691405471)) (node (lf 1558297154224275530) (lf 1026943873765343304) (lf 1558297154224275530) (lf 1558297154224275530)) (node (lf 3293453) (lf 104463671476246) (lf 3293453) (lf 3293453))) (node (node (lf 123705863954585) (lf 1117010364392734806) (lf 123705863954585) (lf 123705863954585)) (node (lf 8412670170696942895236) (lf 125358687567912) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 123709957996704) (lf 1080989269525135450) (lf 123709957996704) (lf 123709957996704)) (node (lf 3227975) (lf 7305793446681575456800) (lf 3227975) (lf 3227975))))) (node (node (node (node (lf 1138821) (lf 3359067) (lf 108862657576996) (lf 1138821)) (node (lf 2886000675) (lf 126459139154022) (lf 2886000675) (lf 2886000675)) (node (lf 127008023044291) (lf 8043618185729653817398) (lf 127008023044291) (lf 127008023044291)) (node (lf 128108474425509) (lf 7231754255613330292744) (lf 128108474425509) (lf 128108474425509))) (node (node (lf 10537279629) (lf 83571943735320) (lf 108864402407486) (lf 10537279629)) (node (lf 129754184630412) (lf 7379562404179991855128) (lf 129754184630412) (lf 129754184630412)) (node (lf 121510062301325) (lf 8043681238323460374586) (lf 121510062301325) (lf 121510062301325)) (node (lf 1071986469458493610) (lf 936825693675880460) (lf 1071986469458493610) (lf 1071986469458493610))) (node (node (lf 10182981046451145187332) (lf 131950455947304) (lf 10182981046451145187332) (lf 10182981046451145187332)) (node (lf 105015777091735) (lf 1026920781068025884) (lf 105015777091735) (lf 105015777091735)) (node (lf 1728595) (lf 8043735284817523802176) (lf 1728595) (lf 1728595)) (node (lf 1728691) (lf 909815090625380372) (lf 1728691) (lf 1728691))) (node (node (lf 88521223397517) (lf 1035933474257109003) (lf 88521223397517) (lf 88521223397517)) (node (lf 106115624272048) (lf 918834384642424872) (lf 106115624272048) (lf 106115624272048)) (node (lf 14832853197) (lf 1080989268585611340) (lf 14832853197) (lf 14832853197)) (node (lf 3162395) (lf 6051252716781923729434) (lf 3162395) (lf 3162395)))) (node (node (node (lf 2483101701) (lf 3309923) (lf 1044946175365038118) (lf 2483101701)) (node (lf 15369281699) (lf 1117024658043895920) (lf 15369281699) (lf 15369281699)) (node (lf 128106595147973) (lf 1026930678417653814) (lf 128106595147973) (lf 128106595147973)) (node (lf 13208400242012121219110) (lf 6051252706886319079432) (lf 13208400242012121219110) (lf 13208400242012121219110))) (node (node (lf 1695883) (lf 1053925884748972056) (lf 122059079008326) (lf 1695883)) (node (lf 11745452199) (lf 1026932875427676184) (lf 11745452199) (lf 11745452199)) (node (lf 6375989323) (lf 1026937275755954234) (lf 6375989323) (lf 6375989323)) (node (lf 62129856929839) (lf 6051252709085342334988) (lf 62129856929839) (lf 62129856929839))) (node (node (lf 7896026202252887867526) (lf 1035927978913873974) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 16711688377) (lf 7379562406379015110684) (lf 16711688377) (lf 16711688377)) (node (lf 8043744303020015894674) (lf 8634058116775067467840) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 16712007864) (lf 13556596756) (lf 16712007864) (lf 16712007864))) (node (node (lf 6375596059) (lf 1035937872303685643) (lf 6375596059) (lf 6375596059)) (node (lf 15235375299) (lf 1053944574500093992) (lf 15235375299) (lf 15235375299)) (node (lf 12913148743045081579550) (lf 1053967671358210132) (lf 12913148743045081579550) (lf 12913148743045081579550)) (node (lf 3457321) (lf 107762474844186) (lf 3457321) (lf 3457321)))) (node (node (node (lf 319495) (lf 3408241) (lf 7305766433879904206896) (lf 319495)) (node (lf 1035923583015338118) (lf 819738698689347608) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 58829979623499) (lf 8486466144289054965814) (lf 58829979623499) (lf 58829979623499)) (node (lf 132506789404901) (lf 828759097586614280) (lf 132506789404901) (lf 132506789404901))) (node (node (lf 3288604689) (lf 963856091493089308) (lf 3288604689) (lf 3288604689)) (node (lf 16174817457) (lf 8634085116382599184408) (lf 16174817457) (lf 16174817457)) (node (lf 62127843434569) (lf 9150566947541339553850) (lf 62127843434569) (lf 62127843434569)) (node (lf 16040911055) (lf 12349177868) (lf 16040911055) (lf 16040911055))) (node (node (lf 101715631349897) (lf 1008908580172857402) (lf 101715631349897) (lf 101715631349897)) (node (lf 102816283967642) (lf 8486421093999130017820) (lf 102816283967642) (lf 102816283967642)) (node (lf 12618104419007622332438) (lf 7822338331533634011208) (lf 12618104419007622332438) (lf 12618104419007622332438)) (node (lf 3482023) (lf 7674593214670058078230) (lf 3482023) (lf 3482023))) (node (node (lf 35736342732825) (lf 1035944471588290644) (lf 35736342732825) (lf 35736342732825)) (node (lf 125907840344261) (lf 1008918473160097832) (lf 125907840344261) (lf 125907840344261)) (node (lf 53332689952801) (lf 1053967671492427862) (lf 53332689952801) (lf 53332689952801)) (node (lf 3178813) (lf 93469226123296) (lf 3178813) (lf 3178813)))) (node (node (node (lf 900803497552822404) (lf 3506553) (lf 13154844740) (lf 900803497552822404)) (node (lf 12550758563) (lf 8264961083723387158552) (lf 12550758563) (lf 12550758563)) (node (lf 42336231399437) (lf 8855473083357955145782) (lf 42336231399437) (lf 42336231399437)) (node (lf 1925227) (lf 7674755336560062316552) (lf 1925227) (lf 1925227))) (node (node (lf 1812111379) (lf 102263909990440) (lf 1812111379) (lf 1812111379)) (node (lf 12550824083) (lf 963856087935942684) (lf 12550824083) (lf 12550824083)) (node (lf 123709085556937) (lf 7896107289032050409536) (lf 123709085556937) (lf 123709085556937)) (node (lf 132507057660081) (lf 720658405899026452) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 120409073868947) (lf 918839886160166976) (lf 120409073868947) (lf 120409073868947)) (node (lf 12953575583) (lf 8486484144393913319452) (lf 12953575583) (lf 12953575583)) (node (lf 12765570287405265141786) (lf 1080989268317175880) (lf 12765570287405265141786) (lf 12765570287405265141786)) (node (lf 3260687) (lf 7674728322658879438870) (lf 3260687) (lf 3260687))) (node (node (lf 123705863938201) (lf 125358956036107) (lf 123705863938201) (lf 123705863938201)) (node (lf 47833655337027) (lf 125358956036136) (lf 47833655337027) (lf 47833655337027)) (node (lf 6913024067) (lf 1035953273654001760) (lf 6913024067) (lf 6913024067)) (node (lf 3408201) (lf 108862389141536) (lf 3408201) (lf 3408201))))) (node (node (node (node (lf 1204359) (lf 3490139) (lf 828759099599880230) (lf 1204359)) (node (lf 15235063971) (lf 131956697071627) (lf 15235063971) (lf 15235063971)) (node (lf 8486466154191170060422) (lf 8855274924974350483510) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 128108474179749) (lf 693629111150739464) (lf 128108474179749) (lf 128108474179749))) (node (node (lf 112710479093893) (lf 837753102634795032) (lf 108864805060676) (lf 112710479093893)) (node (lf 3288719403) (lf 8486367048604578218008) (lf 3288719403) (lf 3288719403)) (node (lf 8707854109071898132676) (lf 9150485882748046737466) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 15906726117) (lf 7231799293808627335180) (lf 15906726117) (lf 15906726117))) (node (node (lf 47832447000599) (lf 837769595577647158) (lf 47832447000599) (lf 47832447000599)) (node (lf 855785096552530086) (lf 9150404801462079504412) (lf 855785096552530086) (lf 855785096552530086)) (node (lf 5704933395) (lf 8634031095177303195712) (lf 5704933395) (lf 5704933395)) (node (lf 8121147447) (lf 127554489204756) (lf 8121147447) (lf 8121147447))) (node (node (lf 87971467575436) (lf 1080969472745799744) (lf 87971467575436) (lf 87971467575436)) (node (lf 1597507) (lf 1053942375476805672) (lf 1597507) (lf 1597507)) (node (lf 15101304989) (lf 1026938377012428884) (lf 15101304989) (lf 15101304989)) (node (lf 3211553) (lf 7305631313796454940698) (lf 3211553) (lf 3211553)))) (node (node (node (lf 4630618117) (lf 3457383) (lf 7305703380186586021930) (lf 4630618117)) (node (lf 15369281669) (lf 7084252369413516525592) (lf 15369281669) (lf 15369281669)) (node (lf 128107132035269) (lf 1026932877440942134) (lf 128107132035269) (lf 128107132035269)) (node (lf 131407277777095) (lf 87970057289736) (lf 131407277777095) (lf 131407277777095))) (node (node (lf 1433759) (lf 85770966990876) (lf 15570911306) (lf 1433759)) (node (lf 16040452263) (lf 1026937273474252824) (lf 16040452263) (lf 16040452263)) (node (lf 14027448523) (lf 9150539925943575281722) (lf 14027448523) (lf 14027448523)) (node (lf 13503516619794991923246) (lf 7305631306099873546252) (lf 13503516619794991923246) (lf 13503516619794991923246))) (node (node (lf 18143619768341) (lf 1053942375476805643) (lf 18143619768341) (lf 18143619768341)) (node (lf 4228341803) (lf 8265006121918684200988) (lf 4228341803) (lf 4228341803)) (node (lf 186922681532436) (lf 8634085138372831739968) (lf 186922681532436) (lf 186922681532436)) (node (lf 1949918) (lf 130857453862932) (lf 1949918) (lf 1949918))) (node (node (lf 10805829787) (lf 1008918475777507404) (lf 10805829787) (lf 10805829787)) (node (lf 46734143692867) (lf 954868679756480552) (lf 46734143692867) (lf 46734143692867)) (node (lf 15101321431) (lf 8855491114249139077204) (lf 15101321431) (lf 15101321431)) (node (lf 3244331) (lf 15570518042) (lf 3244331) (lf 3244331)))) (node (node (node (lf 1368199) (lf 3506545) (lf 7674737344151785357360) (lf 1368199)) (node (lf 22542605918217) (lf 918817891967893528) (lf 22542605918217) (lf 22542605918217)) (node (lf 129206375243971) (lf 1026940574022451254) (lf 129206375243971) (lf 129206375243971)) (node (lf 132506789404873) (lf 855785093397463048) (lf 132506789404873) (lf 132506789404873))) (node (node (lf 10805715085) (lf 125354795655196) (lf 10805715085) (lf 10805715085)) (node (lf 1466419) (lf 1053967667331678232) (lf 1466419) (lf 1466419)) (node (lf 44535388905489) (lf 8855446063959214129210) (lf 44535388905489) (lf 44535388905489)) (node (lf 62129856716849) (lf 1044942875085275148) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 101165338640520) (lf 125356808290315) (lf 101165338640520) (lf 101165338640520)) (node (lf 173727132631068) (lf 1026937273742688284) (lf 173727132631068) (lf 173727132631068)) (node (lf 122060220809414) (lf 8265096218100487585864) (lf 122060220809414) (lf 122060220809414)) (node (lf 3211529) (lf 93468555034646) (lf 3211529) (lf 3211529))) (node (node (lf 53330676293657) (lf 1117009265149542484) (lf 53330676293657) (lf 53330676293657)) (node (lf 125907571875973) (lf 963886874261880872) (lf 125907571875973) (lf 125907571875973)) (node (lf 193520556703776) (lf 9150621006130030886998) (lf 193520556703776) (lf 193520556703776)) (node (lf 3309887) (lf 1044931881311010848) (lf 3309887) (lf 3309887)))) (node (node (node (lf 221195) (lf 3416479) (lf 936859785516154954) (lf 221195)) (node (lf 8633913991695749628042) (lf 7084387477402337886232) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 1495237412451287052) (lf 9150666024534118629430) (lf 1495237412451287052) (lf 1495237412451287052)) (node (lf 1630363545429098570) (lf 1044949471886704648) (lf 1630363545429098570) (lf 1630363545429098570))) (node (node (lf 12013723795) (lf 116557292929064) (lf 12013723795) (lf 12013723795)) (node (lf 1458340) (lf 1035913683047612444) (lf 1458340) (lf 1458340)) (node (lf 123709085556881) (lf 8633977051981774651456) (lf 123709085556881) (lf 123709085556881)) (node (lf 1085498367919390896) (lf 738675003700232212) (lf 1085498367919390896) (lf 1085498367919390896))) (node (node (lf 8043618171440365453450) (lf 954868683179196480) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 12819292335) (lf 8634085118581622439964) (lf 12819292335) (lf 12819292335)) (node (lf 121510733373595) (lf 1026937276963913804) (lf 121510733373595) (lf 121510733373595)) (node (lf 3227925) (lf 108861718052886) (lf 3227925) (lf 3227925))) (node (node (lf 106113677861009) (lf 1117012563415990362) (lf 106113677861009) (lf 106113677861009)) (node (lf 56630687948871) (lf 1080987063388209192) (lf 56630687948871) (lf 56630687948871)) (node (lf 13060772241828601151522) (lf 9150639026026098540640) (lf 13060772241828601151522) (lf 13060772241828601151522)) (node (lf 3457357) (lf 1044949473497317408) (lf 3457357) (lf 3457357)))))) (node (node (node (node (node (lf 548869) (lf 3473749) (lf 828753601907441700) (lf 548869)) (node (lf 8264866511433774596240) (lf 1035951066443415563) (lf 8264866511433774596240) (lf 8264866511433774596240)) (node (lf 118210990497987) (lf 136354743648296) (lf 118210990497987) (lf 118210990497987)) (node (lf 15772475619) (lf 1080992568731107434) (lf 15772475619) (lf 15772475619))) (node (node (lf 1400971) (lf 100064618266635) (lf 14899675230) (lf 1400971)) (node (lf 15906201765) (lf 8043618169236979400728) (lf 15906201765) (lf 15906201765)) (node (lf 114912724082829) (lf 8265006138411358617658) (lf 114912724082829) (lf 114912724082829)) (node (lf 131407546245291) (lf 738667307118788620) (lf 131407546245291) (lf 131407546245291))) (node (node (lf 46730922074131) (lf 15301926952) (lf 46730922074131) (lf 46730922074131)) (node (lf 11437260579116744491030) (lf 7084369465202851627036) (lf 11437260579116744491030) (lf 11437260579116744491030)) (node (lf 132506252353681) (lf 8043699256020504772672) (lf 132506252353681) (lf 132506252353681)) (node (lf 974899) (lf 10334978068) (lf 974899) (lf 974899))) (node (node (lf 2214830107) (lf 981890281211904064) (lf 2214830107) (lf 2214830107)) (node (lf 4362477601) (lf 1080989265364385820) (lf 4362477601) (lf 4362477601)) (node (lf 999920078253867210) (lf 8855401037858544992332) (lf 999920078253867210) (lf 999920078253867210)) (node (lf 3227927) (lf 114359276273686) (lf 3227927) (lf 3227927)))) (node (node (node (lf 1597579) (lf 3375457) (lf 127555698212902) (lf 1597579)) (node (lf 15235113123) (lf 1080990363466727526) (lf 15235113123) (lf 15235113123)) (node (lf 40136939708425) (lf 8265006136212335362102) (lf 40136939708425) (lf 40136939708425)) (node (lf 1062975421309026468) (lf 828744803935240200) (lf 1062975421309026468) (lf 1062975421309026468))) (node (node (lf 1187979) (lf 954846692946640920) (lf 122058944790596) (lf 1187979)) (node (lf 4228243499) (lf 7822320290746845429784) (lf 4228243499) (lf 4228243499)) (node (lf 8707854109071898083468) (lf 1026932877709377594) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 1974509) (lf 6051225687487578062860) (lf 1974509) (lf 1974509))) (node (node (lf 84023517546408279781031942) (lf 954863185621057590) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 12953526455) (lf 8043618171436002656284) (lf 12953526455) (lf 12953526455)) (node (lf 14295916739) (lf 1026938375670251584) (lf 14295916739) (lf 14295916739)) (node (lf 25233924214) (lf 15570763796) (lf 25233924214) (lf 25233924214))) (node (node (lf 1302559) (lf 954873081225707592) (lf 1302559) (lf 1302559)) (node (lf 13624713411) (lf 918836583665713192) (lf 13624713411) (lf 13624713411)) (node (lf 1826911) (lf 8634058127770183745620) (lf 1826911) (lf 1826911)) (node (lf 3309861) (lf 1044926383350136858) (lf 3309861) (lf 3309861)))) (node (node (node (lf 11074117765) (lf 3539307) (lf 7674737340853250474026) (lf 11074117765)) (node (lf 30239724199971) (lf 8043483061248158040088) (lf 30239724199971) (lf 30239724199971)) (node (lf 936859236700815496) (lf 1026937275487518774) (lf 936859236700815496) (lf 936859236700815496)) (node (lf 127008828350631) (lf 828753600028393480) (lf 127008828350631) (lf 127008828350631))) (node (node (lf 1140957193) (lf 864776894657298439) (lf 15571075166) (lf 1140957193)) (node (lf 11216124826914795094032) (lf 9150548914451132366872) (lf 11216124826914795094032) (lf 11216124826914795094032)) (node (lf 14966972619) (lf 8634040099078023069754) (lf 14966972619) (lf 14966972619)) (node (lf 132507192058063) (lf 7453250294686092181516) (lf 132507192058063) (lf 132507192058063))) (node (node (lf 1261025489527685140) (lf 1116992772475125814) (lf 1261025489527685140) (lf 1261025489527685140)) (node (lf 11584834533905444192282) (lf 9150449837458353291292) (lf 11584834533905444192282) (lf 11584834533905444192282)) (node (lf 120960574963908) (lf 1080989267780304960) (lf 120960574963908) (lf 120960574963908)) (node (lf 3162371) (lf 828750302432985110) (lf 3162371) (lf 3162371))) (node (node (lf 12819095707) (lf 1035940071326973963) (lf 12819095707) (lf 12819095707)) (node (lf 112713432342723) (lf 1080969471201902632) (lf 112713432342723) (lf 112713432342723)) (node (lf 122610245099679) (lf 8634058128869695373398) (lf 122610245099679) (lf 122610245099679)) (node (lf 3309873) (lf 6494001599448057430048) (lf 3309873) (lf 3309873)))) (node (node (node (lf 79791760533807327459983364) (lf 3473779) (lf 122057602613296) (lf 79791760533807327459983364)) (node (lf 1333091880732508168) (lf 125354526441496) (lf 1333091880732508168) (lf 1333091880732508168)) (node (lf 8634004080183119200394) (lf 8634085132875273601078) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 136905372803273) (lf 7453367386077380771848) (lf 136905372803273) (lf 136905372803273))) (node (node (lf 14026940553) (lf 1080949681536499740) (lf 14026940553) (lf 14026940553)) (node (lf 1532083) (lf 9150638986443679940632) (lf 1532083) (lf 1532083)) (node (lf 62128917192721) (lf 1117018064396681274) (lf 62128917192721) (lf 62128917192721)) (node (lf 132507192107241) (lf 1044946173620207628) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 85231410240267290920763402) (lf 1080966174479351866) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 11732417495893935505438) (lf 8265105201110486532124) (lf 11732417495893935505438) (lf 11732417495893935505438)) (node (lf 1794139) (lf 1026938376207122504) (lf 1794139) (lf 1794139)) (node (lf 3195149) (lf 936849887629803542) (lf 3195149) (lf 3195149))) (node (node (lf 106113677910173) (lf 1035945568885194763) (lf 106113677910173) (lf 106113677910173)) (node (lf 8412670172896167502018) (lf 1080980466318344232) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 123709958095056) (lf 9150593986731289870426) (lf 123709958095056) (lf 123709958095056)) (node (lf 3547567) (lf 127555698163744) (lf 3547567) (lf 3547567))))) (node (node (node (node (lf 548899) (lf 3424599) (lf 96768029491236) (lf 548899)) (node (lf 8265006124671490523280) (lf 1117015862219309152) (lf 8265006124671490523280) (lf 8265006124671490523280)) (node (lf 127008023060679) (lf 7527109351664846848054) (lf 127008023060679) (lf 127008023060679)) (node (lf 15772442787) (lf 630578715964833800) (lf 15772442787) (lf 15772442787))) (node (node (lf 81000833945388945089052676) (lf 702645113813434392) (lf 7305793463174249873470) (lf 81000833945388945089052676)) (node (lf 15906152589) (lf 8633913979596758794264) (lf 15906152589) (lf 15906152589)) (node (lf 121510062301381) (lf 8855301948771138011194) (lf 121510062301381) (lf 121510062301381)) (node (lf 129207851638955) (lf 882782497342128140) (lf 129207851638955) (lf 129207851638955))) (node (node (lf 10182728842672787832836) (lf 126453166161960) (lf 10182728842672787832836) (lf 10182728842672787832836)) (node (lf 11437512784544503480342) (lf 7896026204447548293148) (lf 11437512784544503480342) (lf 11437512784544503480342)) (node (lf 8855446076609906966672) (lf 8855355995265201438784) (lf 8855446076609906966672) (lf 8855446076609906966672)) (node (lf 1666396739890462770) (lf 101165807435796) (lf 1666396739890462770) (lf 1666396739890462770))) (node (node (lf 18143888187405) (lf 125357210992651) (lf 18143888187405) (lf 18143888187405)) (node (lf 106115691323553) (lf 9150638988642703196188) (lf 106115691323553) (lf 106115691323553)) (node (lf 999919527894007962) (lf 9150593979034708475980) (lf 999919527894007962) (lf 999919527894007962)) (node (lf 3424537) (lf 130851950936086) (lf 3424537) (lf 3424537)))) (node (node (node (lf 7158066364012550996100) (lf 3490145) (lf 7674737338654227218470) (lf 7158066364012550996100)) (node (lf 1315073083908046852) (lf 1080992562489983082) (lf 1315073083908046852) (lf 1315073083908046852)) (node (lf 1477224663142154248) (lf 8855301946572114755638) (lf 1477224663142154248) (lf 1477224663142154248)) (node (lf 56631493189671) (lf 1044917586049024008) (lf 56631493189671) (lf 56631493189671))) (node (node (lf 1695889) (lf 1008889888743620632) (lf 1044946177512521798) (lf 1695889)) (node (lf 11879702695) (lf 8855337958876459368472) (lf 11879702695) (lf 11879702695)) (node (lf 6376005711) (lf 7896161328929044070458) (lf 6376005711) (lf 6376005711)) (node (lf 1957999) (lf 7305604284502109274124) (lf 1957999) (lf 1957999))) (node (node (lf 118209782145171) (lf 1008906381149601846) (lf 118209782145171) (lf 118209782145171)) (node (lf 136902151184567) (lf 8633913981795782049820) (lf 136902151184567) (lf 136902151184567)) (node (lf 14430134419) (lf 9150548936441364922432) (lf 14430134419) (lf 14430134419)) (node (lf 16712007864) (lf 13153894420) (lf 16712007864) (lf 16712007864))) (node (node (lf 6375612447) (lf 125357748445256) (lf 6375612447) (lf 6375612447)) (node (lf 14161600707) (lf 1008908577555300392) (lf 14161600707) (lf 14161600707)) (node (lf 53332690001999) (lf 8634085149367948017748) (lf 53332690001999) (lf 53332690001999)) (node (lf 3309863) (lf 7674701303260138422298) (lf 3309863) (lf 3309863)))) (node (node (node (lf 1105927) (lf 3309935) (lf 936849889374634032) (lf 1105927)) (node (lf 88859811084653856798556166) (lf 8633778871607937433624) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 1044949476249731208) (lf 9150539923744552026166) (lf 1044949476249731208) (lf 1044949476249731208)) (node (lf 1044962122311188646) (lf 1044926382142177288) (lf 1044962122311188646) (lf 1044962122311188646))) (node (node (lf 2214731785) (lf 918820094950866972) (lf 2214731785) (lf 2214731785)) (node (lf 16174686383) (lf 9150566928849641881624) (lf 16174686383) (lf 16174686383)) (node (lf 16040845519) (lf 1026940574290886714) (lf 16040845519) (lf 16040845519)) (node (lf 16040943847) (lf 882806691430170636) (lf 16040943847) (lf 16040943847))) (node (node (lf 88520954929289) (lf 954865384644313146) (lf 88520954929289) (lf 88520954929289)) (node (lf 104466155454634) (lf 7822338307344378200092) (lf 104466155454634) (lf 104466155454634)) (node (lf 65426780905495) (lf 8855491103254022799424) (lf 65426780905495) (lf 65426780905495)) (node (lf 3260675) (lf 90170020102166) (lf 3260675) (lf 3260675))) (node (node (lf 14966841503) (lf 963886877550231636) (lf 14966841503) (lf 14966841503)) (node (lf 125907840311491) (lf 954875276826345512) (lf 125907840311491) (lf 125907840311491)) (node (lf 14967038111) (lf 8486511197877514797142) (lf 14967038111) (lf 14967038111)) (node (lf 3522871) (lf 91270202834976) (lf 3522871) (lf 3522871)))) (node (node (node (lf 684626317392527492) (lf 3424633) (lf 127556101013566) (lf 684626317392527492)) (node (lf 10994736874783047434250) (lf 1116976278524985368) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 1679437) (lf 1080989267109216310) (lf 1679437) (lf 1679437)) (node (lf 1117020816129425608) (lf 7674737322161552801800) (lf 1117020816129425608) (lf 1117020816129425608))) (node (node (lf 7674638256168252833928) (lf 100064618266664) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 12282388643) (lf 864776894657396764) (lf 12282388643) (lf 12282388643)) (node (lf 123709085573321) (lf 9150666026733141884986) (lf 123709085573321) (lf 123709085573321)) (node (lf 132507191877809) (lf 15570403340) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 102814874558611) (lf 900825487650652224) (lf 102814874558611) (lf 102814874558611)) (node (lf 12953575611) (lf 9150548916650155622428) (lf 12953575611) (lf 12953575611)) (node (lf 1558297154224275482) (lf 9150593976835685220424) (lf 1558297154224275482) (lf 1558297154224275482)) (node (lf 3162383) (lf 1044939577221431318) (lf 3162383) (lf 3162383))) (node (node (lf 123708011454623) (lf 1117010364661170262) (lf 123708011454623) (lf 123708011454623)) (node (lf 8412670172895966150788) (lf 1053959967663112232) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 123709823778976) (lf 1117018066544164954) (lf 123709823778976) (lf 123709823778976)) (node (lf 3260743) (lf 107762877497376) (lf 3260743) (lf 3260743))))) (node (node (node (node (lf 1204357) (lf 3391835) (lf 114360215797796) (lf 1204357)) (node (lf 11208532131) (lf 128658162409578) (lf 11208532131) (lf 11208532131)) (node (lf 127008023109831) (lf 8264979114614571089974) (lf 127008023109831) (lf 127008023109831)) (node (lf 125909316706469) (lf 7453115184498247565320) (lf 125909316706469) (lf 125909316706469))) (node (node (lf 112710479126669) (lf 83572212170776) (lf 111063425695806) (lf 112710479126669)) (node (lf 129753781928076) (lf 7527136356769936703512) (lf 129753781928076) (lf 129753781928076)) (node (lf 130306155323533) (lf 8265042167208377647162) (lf 130306155323533) (lf 130306155323533)) (node (lf 1062978719843958954) (lf 9395404812) (lf 1062978719843958954) (lf 1062978719843958954))) (node (node (lf 1237015) (lf 131950724382760) (lf 1237015) (lf 1237015)) (node (lf 101717107859607) (lf 8486322014807327686684) (lf 101717107859607) (lf 101717107859607)) (node (lf 5839167571) (lf 8265096213702441074752) (lf 5839167571) (lf 5839167571)) (node (lf 15168323762) (lf 10737680404) (lf 15168323762) (lf 15168323762))) (node (node (lf 121506840682651) (lf 1053947873035026439) (lf 121506840682651) (lf 121506840682651)) (node (lf 106115624272032) (lf 963870381587218472) (lf 106115624272032) (lf 106115624272032)) (node (lf 14832853149) (lf 1117018065604640844) (lf 14832853149) (lf 14832853149)) (node (lf 3244315) (lf 6125039693076896153626) (lf 3244315) (lf 3244315)))) (node (node (node (lf 4630585349) (lf 3359079) (lf 114360350015526) (lf 4630585349)) (node (lf 15369281699) (lf 1117024658312331376) (lf 15369281699) (lf 15369281699)) (node (lf 110514274869385) (lf 8633977046484216512566) (lf 110514274869385) (lf 110514274869385)) (node (lf 13208400238163494748198) (lf 6125039683181291503624) (lf 13208400238163494748198) (lf 13208400238163494748198))) (node (node (lf 1302663) (lf 1080947482513244184) (lf 15570878534) (lf 1302663)) (node (lf 12819226795) (lf 8855355973274968883224) (lf 12819226795) (lf 12819226795)) (node (lf 6375989319) (lf 8486457139288823463994) (lf 6375989319) (lf 6375989319)) (node (lf 62129856897071) (lf 6125039685380314759180) (lf 62129856897071) (lf 62129856897071))) (node (node (lf 7896026205551489900678) (lf 1035927976698888203) (lf 7896026205551489900678) (lf 7896026205551489900678)) (node (lf 16711622809) (lf 7527136358968959959068) (lf 16711622809) (lf 16711622809)) (node (lf 1744981) (lf 8855419045659984740416) (lf 1744981) (lf 1744981)) (node (lf 1941725) (lf 13959299092) (lf 1941725) (lf 1941725))) (node (node (lf 4228112407) (lf 1080973870792310856) (lf 4228112407) (lf 4228112407)) (node (lf 8338874188302428700867) (lf 1080966172666970152) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 123710025195735) (lf 1080989269122482260) (lf 123710025195735) (lf 123710025195735)) (node (lf 3522857) (lf 7674737332057157451802) (lf 3522857) (lf 3522857)))) (node (node (node (lf 581639) (lf 3441009) (lf 104465416306736) (lf 581639)) (node (lf 1035927981061849222) (lf 837753097467265048) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 120410416455883) (lf 8634040096878999814198) (lf 120410416455883) (lf 120410416455883)) (node (lf 136904835916005) (lf 96766150443016) (lf 136904835916005) (lf 136904835916005))) (node (node (lf 5436088337) (lf 981870489734168604) (lf 5436088337) (lf 5436088337)) (node (lf 16174686353) (lf 8855446045267516456984) (lf 16174686353) (lf 16174686353)) (node (lf 62128917192783) (lf 1026943872825819194) (lf 62128917192783) (lf 62128917192783)) (node (lf 16040911023) (lf 127555697999884) (lf 16040911023) (lf 16040911023))) (node (node (lf 828750302635278472) (lf 1008908580441292858) (lf 828750302635278472) (lf 828750302635278472)) (node (lf 532539) (lf 9150503880653881835548) (lf 532539) (lf 532539)) (node (lf 122609976631495) (lf 8265060189303468556360) (lf 122609976631495) (lf 122609976631495)) (node (lf 3514795) (lf 91269531746326) (lf 3514795) (lf 3514795))) (node (node (lf 53328528777241) (lf 1035944469373550603) (lf 53328528777241) (lf 53328528777241)) (node (lf 112713432342661) (lf 125358016397352) (lf 112713432342661) (lf 112713432342661)) (node (lf 193520556818512) (lf 1080989269256699990) (lf 193520556818512) (lf 193520556818512)) (node (lf 3195197) (lf 828759099197227040) (lf 3195197) (lf 3195197)))) (node (node (node (lf 900803498022609030) (lf 3539321) (lf 127556503666756) (lf 900803498022609030)) (node (lf 15771984035) (lf 1026920780799590424) (lf 15771984035) (lf 15771984035)) (node (lf 44535388872717) (lf 9150620988537844842550) (lf 44535388872717) (lf 44535388872717)) (node (lf 61030076801099) (lf 111059801817096) (lf 61030076801099) (lf 61030076801099))) (node (node (lf 1812127763) (lf 105562176487464) (lf 1812127763) (lf 1812127763)) (node (lf 12416606373) (lf 981870486713860124) (lf 12416606373) (lf 12416606373)) (node (lf 132505178579145) (lf 8043681241621995257920) (lf 132505178579145) (lf 132505178579145)) (node (lf 132506789224625) (lf 101165136265236) (lf 132506789224625) (lf 132506789224625))) (node (node (lf 6862900449933387776138) (lf 918839882200645643) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 12819325111) (lf 8855419025868775440412) (lf 12819325111) (lf 12819325111)) (node (lf 122610379350227) (lf 1117018065336205384) (lf 122610379350227) (lf 122610379350227)) (node (lf 3293455) (lf 107762206408726) (lf 3293455) (lf 3293455))) (node (node (lf 106113677893777) (lf 125358956437594) (lf 106113677893777) (lf 106113677893777)) (node (lf 47834058006599) (lf 1080983764853276712) (lf 47834058006599) (lf 47834058006599)) (node (lf 6913024035) (lf 1053967672163516512) (lf 6913024035) (lf 6913024035)) (node (lf 3424585) (lf 1044943975939096608) (lf 3424585) (lf 3424585))))) (node (node (node (node (lf 1335431) (lf 3539291) (lf 96768163708966) (lf 1335431)) (node (lf 11476983971) (lf 131956697292912) (lf 11476983971) (lf 11476983971)) (node (lf 8486466157489772093574) (lf 9150422830154240180278) (lf 8486466157489772093574) (lf 8486466157489772093574)) (node (lf 130307497435301) (lf 720650709317615624) (lf 130307497435301) (lf 130307497435301))) (node (node (lf 13758472325) (lf 837753102903230488) (lf 1044943978355015748) (lf 13758472325)) (node (lf 3288719399) (lf 8633941001194523066392) (lf 3288719399) (lf 3288719399)) (node (lf 8117504253868195217548) (lf 7822338323837052616762) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 15906726093) (lf 7453160222693544607756) (lf 15906726093) (lf 15906726093))) (node (node (lf 47832446984211) (lf 864791193073483830) (lf 47832446984211) (lf 47832446984211)) (node (lf 855785096552530070) (lf 7379535384781250838556) (lf 855785096552530070) (lf 855785096552530070)) (node (lf 6107619411) (lf 8855392024062220468288) (lf 6107619411) (lf 6107619411)) (node (lf 7986798679) (lf 11408850964) (lf 7986798679) (lf 7986798679))) (node (node (lf 120957017759898) (lf 1080969473014235200) (lf 120957017759898) (lf 120957017759898)) (node (lf 4765294659) (lf 1080963973643681832) (lf 4765294659) (lf 4765294659)) (node (lf 14832804045) (lf 8634040113371674230868) (lf 14832804045) (lf 14832804045)) (node (lf 3244321) (lf 87971265249306) (lf 3244321) (lf 3244321)))) (node (node (node (lf 4630683653) (lf 3391851) (lf 1044931881982099498) (lf 4630683653)) (node (lf 15369281669) (lf 7379400274593406222360) (lf 15369281669) (lf 15369281669)) (node (lf 114912455598217) (lf 8486421108292781178934) (lf 114912455598217) (lf 114912455598217)) (node (lf 131407277777063) (lf 1044923083607244808) (lf 131407277777063) (lf 131407277777063))) (node (node (lf 1695903) (lf 819740903148535836) (lf 1071984268219891786) (lf 1695903)) (node (lf 16040583343) (lf 8634031073187070640152) (lf 16040583343) (lf 16040583343)) (node (lf 14027448519) (lf 8043744288718243676218) (lf 14027448519) (lf 14027448519)) (node (lf 132507192090855) (lf 7453205258689818394636) (lf 132507192090855) (lf 132507192090855))) (node (node (lf 13745439023113) (lf 1053942377691824182) (lf 13745439023113) (lf 13745439023113)) (node (lf 4228341787) (lf 1026926278626246684) (lf 4228341787) (lf 4228341787)) (node (lf 121510330785989) (lf 8855446067257749012544) (lf 121510330785989) (lf 121510330785989)) (node (lf 1949886) (lf 5903651740395191353366) (lf 1949886) (lf 1949886))) (node (node (lf 10805829783) (lf 125358016397319) (lf 10805829783) (lf 10805829783)) (node (lf 46734412128323) (lf 963875879145439272) (lf 46734412128323) (lf 46734412128323)) (node (lf 15101321423) (lf 9150639019429028773972) (lf 15101321423) (lf 15101321423)) (node (lf 3309867) (lf 6125057710773940551712) (lf 3309867) (lf 3309867)))) (node (node (node (lf 1630343) (lf 3539313) (lf 108863462883376) (lf 1630343)) (node (lf 26940786663433) (lf 954846689523728408) (lf 26940786663433) (lf 26940786663433)) (node (lf 129207314784459) (lf 8634058111277509328950) (lf 129207314784459) (lf 129207314784459)) (node (lf 136904835915977) (lf 12349145096) (lf 136904835915977) (lf 136904835915977))) (node (node (lf 11879456909) (lf 125354794778635) (lf 11879456909) (lf 11879456909)) (node (lf 3959873587) (lf 1080989265095950360) (lf 3959873587) (lf 3959873587)) (node (lf 62128917192781) (lf 9150593969139103825978) (lf 62128917192781) (lf 62128917192781)) (node (lf 202317723713616) (lf 7674737324360576057356) (lf 202317723713616) (lf 202317723713616))) (node (node (lf 828750302635278472) (lf 125356808953914) (lf 828750302635278472) (lf 828750302635278472)) (node (lf 1564735) (lf 8486457122796149047324) (lf 1564735) (lf 1564735)) (node (lf 122060220809366) (lf 1026937276695478344) (lf 122060220809366) (lf 122060220809366)) (node (lf 3227913) (lf 7305703369191469744150) (lf 3227913) (lf 3227913))) (node (node (lf 53330676293649) (lf 981902375571374166) (lf 53330676293649) (lf 53330676293649)) (node (lf 125908377247941) (lf 981901273039798312) (lf 125908377247941) (lf 125908377247941)) (node (lf 123710025212113) (lf 8855491115348650704982) (lf 123710025212113) (lf 123710025212113)) (node (lf 3350935) (lf 855785095008075808) (lf 3350935) (lf 3350935)))) (node (node (node (lf 352267) (lf 3383707) (lf 13557497930) (lf 352267)) (node (lf 11879669925) (lf 7379535382582227583000) (lf 11879669925) (lf 11879669925)) (node (lf 1495239061920055308) (lf 7379562422871689527354) (lf 1495239061920055308) (lf 1495239061920055308)) (node (lf 1630363545429098538) (lf 122054918258696) (lf 1630363545429098538) (lf 1630363545429098538))) (node (node (lf 14161207443) (lf 117656804573224) (lf 14161207443) (lf 14161207443)) (node (lf 1507492) (lf 1053928081825529884) (lf 1507492) (lf 1507492)) (node (lf 132505178579089) (lf 8855337980866691924032) (lf 132505178579089) (lf 132505178579089)) (node (lf 1085498367650955440) (lf 747682203089190932) (lf 1085498367650955440) (lf 1085498367650955440))) (node (node (lf 8043618172539877081226) (lf 954868679756480523) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 12819292319) (lf 8855446047466539712540) (lf 12819292319) (lf 12819292319)) (node (lf 122610245066955) (lf 8634031101774372962380) (lf 122610245066955) (lf 122610245066955)) (node (lf 3277077) (lf 1044943975268007958) (lf 3277077) (lf 3277077))) (node (node (lf 123705863905425) (lf 1117012563684425818) (lf 123705863905425) (lf 123705863905425)) (node (lf 98530627489893313900199942) (lf 1117015860944044072) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 15504023779) (lf 9150666047623862812768) (lf 15504023779) (lf 15504023779)) (node (lf 3490125) (lf 122056528871456) (lf 3490125) (lf 3490125)))))))
set_option maxRecDepth 524288 in
private def p35038 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x440e075910288cb0224232425380ba094a233c08908cd11ae044846a84af017412b425580ba095212cc05d04b109f6043827c8837017c20d413180b604c209bc05b026d04e602d813880e30164038407780b201da051c083014504d602d81348267016c099407380b201ca86bc08521ad05e6042817882ef02140bb417d810a05f220ec05f0839107e02f841e8833017c20c5115875a445287ec04321f9480e15f91aea4031e7c0f051ff8d521ce28fec05b037e054409851aba35601928e6c60d005d469606891cd234947ee06891a4a3f3125c87a4f158d5a0a4a75fcebf030a060c7494ebf9d7e062478a478b8c3a0faa1b4c78b0fba0da2210c05f084147de3508294a3eb1b043a151f381d614323eec8230fb9449602191248f2b21e43ca51f180f6032c01d808ca3df03cc09e8122a3db00ac1f751eb8a860fba8f4c40f0ac11dd602c804300e502963ba80a4a3cf010c88451e581da478e26080c28ea71d4c048477f909a1dfa8f0c0e10349477e3f5875a88d3022423451dd85ae030a8d3c0e9040d1f1e05287c7024911b6044846c836706cc03e91a6801b0c1400651a781ee0c148d351db806202428ecc75f0f7946168c280a48ef31de405251d7879e189a8eac54d234d1dbe3b780a4a3034604127486390fa218c38751a384320a628c7c6f705b51ebe028825d006a01923b1c75f0f890036028876310461ebc126800d000a463a3b1c0510ec61e2c8d15193802202948c9874a8f7f208c3df51d38dda43e23f9c7df0fe5474637682da8ea71d4c05247718ee202928e7c03300a2033c0c18067239b1dec08751aba35607828cbc217232d472e02880c7011a019c8e4c75f0ed109b61a2826ca38f147c2d4856ea2f701748bd51c59bd211546c851c380fe09b28e0c2630f6a21ca8dfc7bf10461db28dec2af04a51ed642d87b4a3770ccc53c51b98a3245a23abc757101145ee157917aa36f144c2ec481790fa205a8dac4390a1921be438886e8eef1ddc05251b3864e0e5a401c87d100546c60fd83988ef71dec43d875ca35f130c06151ad80b6072c18a81308f7321e43dc47ad90d21eb28d5c79f0ebf21a43af51a580aa097c8d251a9828207828d3c053014a1f1c09351a5806601923b3c87b0ecd09be03f8055042a469413787bb8f5621ec3dd47a980aa46923a9c76f10f21d923a4c0cb058d001e3d487af0e921d4c3ad87f1000d1dce3b980a4800f001c03447ed90d21fb28d2c215049d468e032800302450b2616480a4a34302348cfc2c5233b1d9c43d87c2a33712f406147898f1202923c3c8690f0d1f1e3c388690ee51e263ba878902450b263bb82c90ea61f1a003c00708011e0e43c8782a33301948bfc0a522fe1d6a8cbc2bb00ba0c4c1294799909a1e628c5d18b0f51465643c87a880df016403747eb90f21faa8c9c87b0ee1464606a879aa30b46143bb479b83c202948bf879a82f702140bd518f824601948c6c783231721e43ad5189821e1e748c3c87b0ef5444e0449112a30b09348c1c7530f5d20fe43e883ea3031ebc05287530eed05fe04280fb02fd45fe43c876ea2fb017415d917b842e094a03ac05900e9216602e82bb042e09523aac75510b110fe022843ea2f302140bf51778d8a1cfa8bac4e3225d45ce1e987cf8b3e15023acc7590f9d45c611082230e2d45be08e916d848a3d5a8b5c65f0e5945a629d872990121ca43abc75710e9459e0eb85d8a2cb025c25351638e321c9a8b0c71f07f215428afc2e505f545761958730a2b7445c01751598bb2145c41588050a75455e29185428f9321fc3e4515585ce0cdc17d51538bae200c43e8828a2a3148c8a7c5a10a85453620a83b6a2970ccc17d514985ce0bea8a3c5950e71451608e830a90cb2194387514389fe1bf2402c87110091e463ab8790a283018c71547d1903a20c43e8481590fe205289fc81510fe21aa89ec65b0e5944ee333872ca2732004406c87f101944de89a871685a30b6416880c2a26b00a40158610a2671c8c08e8552a2631a7c2ca845f093944be393912d8bae144e43788711055142628480af0a2544ae28b8538a253005c01583e88437086c10c8354a24f0dbc1a8512580b2039403751238b36082410381c1072943de1d690f68fb7022426283ad08d91f0605580af0ac217421b3c2a105920d9c3e088790fb5448605780bf040d447e2b0910a8fdf1fbc3c4c84d0f11447620d911b8c761c5a88cc0b5017600ba88bc21b043a1c5a88ac05f098a1062889c4c708d9444626780c2a21f166c251510d8e22157a885c1c30ba14426071805902aa01ba883c59b094d083e05480b70415082610780ab041144163568738a207178c880c4c10a2143fe16d80bd041543f602c80e500e543ee02c844100e543e6074839105b543de04484c508c943d62f28738a1e7177c39c50f18386081c2f08738a1db02241d390eca1df12fc02f8433074a106a21fc05901ce10fc03950ed890212f423250eb8a5a14bc38a82f921d308fc11b802ea1cf1ab4872c5a30e71438e22a8680a1c31ab486fc59b0e71437622a8572a1b713bc28180c2a1b31c6c39450d7820605e286ac7110c9e192c15e8252a1a71c743944c8f991e0d5c1ad8b30991f2d141ac8c8ea1a3149c294802ea19f16a428f856ca197136486550cd848a098a6c7c4db09c6363a865c3f90859) (ReplayFast.packedGroup 6 0x16e434249b58db2258615f8740908f1b6440fc4c30bcd1a163a0873d057e132436c86850e7115c61a38a07103a01f404087f10ae215cc4eb85a70a2a147c4f3855d0bce43bc2a0481d80fa02042c8859913f21fc44eb47ff85aa0e623e9c2790d250d1e9588739256201f4040807f103e211c42287d30ffe20744b089f90ae215cc3f885a70e1a275c3a085a106be23941a3835b255d2586040807b0b2e165447289c706b64a9c23d89951452134426c82d5136a1c0240fd2b5144601f4040807f0d021a0c35785f10e16284c39e873f0b4e0d7c7d489f90ae2207c3e9834712c24b0611d92bd85ce0bf27d4c07d010201fc2cb85770af615e447287171f520d641a48960a56b4ac439c92b100fa020403d92b511ca16842cb85a3257a275c4fc89c714521fc4360881b0ffa11ec26884d925814ad695a835b13294b0637c89b5936a198c50952b5a56a4afe4b0836f25714af603e80810b42165c2d189d713f2271c3f892a725771ff440d52b984f24ade173834ea56b4ac403e808100f60d6447285a10b2e168c4eb89f9138e1fc440d87fd254e11ec51484d10d824ace16a86fca54f020403d92a6a5631aac50952af92c20dbc4ca52ad85ce0dbc3a0873f069e0ae426786d8a5571c9c954c86f10814a9e26f847a926f471c40c87d190de1c9a2bac07d010201fc39e873f0b4e16e42de835f06e20dbc4fc89e7126e258428f82df068e1f442ba51838982141c06147f18a3215ca004c0550fe21fb48c187730012093a952c08301ba030a3cec5950b191c3e31a88350e1d07860f0879d01194a8e02480a2a20f11a423683a7220d477e20091df00d1478e0e180eb23c54a8601c805301924a8442187830ec94a860c7808c8fbb181c348436585420e143bb87dd06c94a7e2ce81a4a53b00dc213840123be019a94dd05f2533109c82d529785620e2c8c752958082028a949c2b30dde130c36c5291810a16fc2dc80c3003a05e22e1c5c3251f14ac2c3528d838a03ec0bb528b8d5a1292944c58121ad4a1e08082e702ed43ee072804521f54a160db830502454a0e29585910b6e161a916c69d24594a060bb817b0206161a8e6c60f239949fe3218716a4fb1bbc16d527b8c221c5a93cc5a10e7149de902819ca4eb16f42f3431186220ebe1d883af0e2d49ce24a819b014549c61d583e8a4df066c39c526d897e106a935c83b103215b2934c6cb0e79499e02f80c2a31708443d7918b0499499617282f8a31f03b48c7526389961082930c4350835497e2f1820ca4bb16f43a0525b806210ac23b80672392023a92cc1cd0261495e34f8696a4ab1a7c87252538da21cf2928c6010c41493e0e582b107160c541c0524d8d36492e3608694a493125439c46f58dea1ce2923c0c10a1549160e78380a487167c39c51a18d4a1ce23cbc16723421e5a920c6a7052d48fe1b680c2a47b0a2c34b923b8e260bea91cc2b1039e479291bc6a521c944460e79110a46b181c34b52338a4645ca901c1cb00b6480a918c133005610623cec7670f3948be1d583eca2230afc888522d8c021a5a915c0f5021d48a640a88270bad489e2cf8542a44b12fc20c4869a44221a2911c4bf0a1521a606e8868a4431bc439c521f851e1ce290ec3a507d1486e01683eaa31346240f1474f8efe1d3a90cc2e706a9485e79a813f1f05485626683a50835473e8e78130a427010c037521187020afc39e487f862a21fa907c39f0801483625f8420a4171a8414951f98a021c028f7c4f70e01476e34f8738a39f03f417d51cb8d5243923cac61d07d91dae07b81a90ed21d943b587870f2a1e84091816703c20c0419d8383070146ae3b491a18efa043a8c0c1a9030600cc8d55123874a0faa88ec3a507d943fe07582069f77166c10543ab87560ea438b487fa35a04dc07e835510fb0e0415f887b8b7a1cf2432c29f04b6032c01d886490f303ac2854871878214e2434c51123f21432433c3451f75219603d91a08ea701ec3a9486180aa460242dc05f2239001e02b800684db01fc13641b3855206ca428c0f5239d213e03d91ca909b168c891484981d243fa421c1ab23dd20f603d91da84df0a94137406980a201a2032c05100c9019e028806682cf01f40b3424d80aa0932048c07b0121100602b8400811b01ec04643ff80ae0ffa202c0570809100e02b8402849f0154127412780a6049a092c0530249048e0298122811f01ec047483b90e22192418c8711075203e438880e8fef21c43fb47cd90e21f323d9c8710f651e3e438878e8ff721f43fd474d90d21d323d2c8690f491df6434877c8edf21e43b7474790f21d1a3f3c87910911f963f387e48fa71f9c3e947b78fce1eda3c9c7e70f2520be418882e903b20c440e48139062204a404c83110111ffe41887fe906f216c421483590b620f23fec85b0ff91fe642d87f88fab21fc3ea482590fe20da3efc7df10a1208e3ef88248bfb208c2fe47d790461f5a410c823109d1e9e41187a68fb3213441047a1909a1e823a8c87b0ea11d2e43d874a8f4721ec3d1470f90ce1c3a3eac8610e1d17f641a85fc86bb1f541ae47d78fb20d723a8c7d706b900463a880108e9f1d3c008474d8e9a00423a5c74b00211d1e3a38010a357033c02891aaa41301440d480d10286097c01981832355481e15b86c106de09f2902c0db008201ba8dec05d2379)) (q (ReplayFast.packedGroup 6 0x3ae277ac59d03f60682779c5d91d33169c3a04e8d88aa19f2742c4550ad927fe2d48f8a93df3bcc74281851de92776391914491db219c05880a712d63a3479f88ed02ca27fc4f785910b26283c4ee83331176081c08481d71e2d27be4b588671d1a3cfc476816513fe251c04480852096162c2c689ef0b4e145429289dd1d323d0e391811d0212154c89c853a9e7f25240418087010a1cdc14a839103393c0628c853a9d330ccc45d4e8d86b223b44a380b50166029c0418087004a021412989490e6e168c2ce8f9b052a27345078a370a1e0e2c26f8faf1f460c147a14949810602140d148cb9e020c147798f3f031e3a62433c0b1004604c474683331292219c465873106b223b2925c6610e593e6631c87169e03020c0428f971dfe063c7544eab8d4e0a524abc083010e02147558f99031e3c0246cc2950166492a465c94910ce23644ab83591195492e05382daa08308ec14b48cb86be1cdc041808711821c741b088cb0e7e1abc14a8f9b058223a47d8d3110e4d255e4338949022e255c9a688c09f371cdc041808705aa0a52788c089010a4ce2764c089010e492a75dc71305f93ab61ac88c09d1b219c4a4895706ae232a4abc359129117f604180851d1a3ab2008c5fd002124b61af874091b302c401181392096219c4a4811712ae24b446c82df1d760d7c9a54ebb9d763b249a893449d93020c04383451d92062478f4ebb81063e6c79481891db13a367468f1103123aea7cdc0851f61255e05880230272219c4a480b320820e044ab925d0162029c105934e92af1c7416f811712ae232c1b0934892af008c0b2895726893ab67568f9aa083008c4338949022e020c04292e323fa4cdc82053518046255e8fe8956a08323049a6835f20814b8e433894925c64d3e460816526894b8e05880230262045c19992e2a68b020c04293451e0d4b8e971934d85be4d2e38e934986161c9c3acc75910ed4d1e87e839aa68b3e7c0c78eb2901314ec404887521a54d0e2de85e8a6831444251504b81120214295858c92f300c403391c91079219e4a48023016204c44a6897910ce008c05881310166020c042838103e60672433c867130f07cc1cb49798106021439b81a290cf0224043808505f61ce438985a30b2e1a5c1ab8979130e266c22a904b10ce425a820c087010a3eac820834520d92536041808502a206724a4c023129223140418085033a47f4041808503461cdc2d18597129a254c17d8089010e1c4c34b896308aa41fa99fc2dd05f54cee7d58ed5030a3f924a4c94912ad3c0e36086fc92af020c04293369293008c058813102a204e405983330702252499d81d912ad3ab6781818f1d593a360c181851d194cee041933b1e2e4cf60c48ec0a67702147cf53398a5617142c74957a4ba255a99bcf251f56062476a5335856a087c12a4227844a089c38b5333902e20a42ec5331842e0952997c3a90a460fbc32c83e8a4c30e94930532d838e0d340bb532b81d24ca60e080c2a64f03a4992c1c301854c8e83a842b21054c86266841ea63f0704158838f07014c760719212a637010c0385319a19240ec31890b6a61b016c9864ec78a563b1a98bc59d22ad4c56025922ea6274c24061808506a93a3e23984711d1d059e0b38338a6231b84383c75510e5059e0b382e70e0d499e2f98c6c8e0f1c1c0b381c1041a08142ce873106aa02140b791fd24cd4c3e34c869f08c9499e1bc85bd0e7a179c2b184c324cd1c1e0e0820d040a167404385bd0e7a179c9018707261b017c2b147078382083498485bd0ac60c3e266873c860f0c1c383830e82cf07041c0887d015a083207bc1b101ee059a985c2b107014c2604382b701854c1e15d8252a60b125c353850ea6071c54980c5bd0abd4bfe08091788f8f014c3e351d9a3b2470a97ec21523854bee025802ea5f3182438b52f785a61ab404c8294a5eb071407d8138a5e7132c20f52df898a4b7a978c1c7069a0adc1c052ef8b4602840d252dd8402166496e4c8396460d6c64152ed8a2e14ea975c59d0bd14ba62cc8738a5cf16642a052e58a561622971c35f072d45ce2929172a5c31a6c39c52df875a106a96ec5ef0bd20e6c91c839687e31a8c38043e787ce006c1f852db809212341d383e8a5b31c4c31352d7866e1cc296ac3330e614b4e2c985250a854b462928546a59f08ec17e52cd8cc61882965c33305fd4b262ca80a1258f05cc0d152c587be151a961c3d9257f148c2a252b587b21522958c5010bdd4abe1ef8626a54f09e41aa51dd8c021a428edc59508be161a7d4c5971d8f05cc2c44a298a261c9a511c605005d284e43a8726940f21b439349f9905220ac401886f0a761c1439349c78c0a180c01749958a720ee40d284a703a213442ee48e58a4a161a2bac6af0e790d1e2c8873880f301e4958873880f301e41a38a070b3a23941a38a0706b615d44ca407980f2206c41b8347140e1abc4e38a2313f21674472835b06b24afc4ca49f980f2206c41b86af138e288c4f3c6a10e71275e2cd91da938f020403f8680908f0b3c8ee481d8d9a030a0f4c1f903d2030a03cc079068e281c40e86878d4e1ce2342c86f21a515c615f86d880f30d1c503881d0ae227e42dc86850b161d0439e82bf108e071c15f8347140e223403c808100f601fc36880c30e721a1c76380e1254a17aa342c347140e) (ReplayFast.packedGroup 6 0x38ac71e937b827a388a1fec0b70152083402d83fd0282050c77c43fd80b60fee7a5813f1e2d0cc602e805b00b2392c7ab81411f9d0cbe19a87308493017c02d85230ac1047e05d80a9227a197c28840378e620cd402d8f8b218239ec05b80a9006e08347ff814100ba40e405c937d112900de02f90b500ba40e402d8f8b21820cbc73d87310172013c198937d110a23bc090811f26f61cf4396927d0cbe10f4833890d214e0a7c068824907fa0fec01b9192a6f7017c85a832f26f644f447c83f912194df612f90c7231e419a9b4c92f140a091448251d1912a4da444c4e7b80b239fa197c05d2072016c02f856311fe1cc43a0832f1cf61cb439e80b90152097c8e890669cf7016c02f8563071623fc72cc25f20cd0cbe39687410e7a016c02f85630e62016473d91070dd64a5c32f89e91cb223fc4f282c3048a26041978928a6f702ec05485112181389e09e8e269e1f3c3c77bc14102863bda787cf0f027e3d1a9bcc0bb01521444352850aa6ef02a405d85110a161bdc4269220a6df4dbc1229375920a077447b537384b6396a9b8c59702e6067a9b7c92f03ba247a77dc14102863bea9b6c9ad114607744b7536b80be01743628650a6d309144595367891e1ce29b2c7390b42168c1f4527d817202a493e4c43988638fa9b1c5970e714d8602e805b06ee0bb4192535f9166228c1fc88a8a6bb225447f811d11dd4d6e02e80591c8e40741309006a01b097c12e900ca6b3097c44a53578d5608ec96c82f8a6ab017402d832185ca0c828d9c05f00ba44e62ff864ea21f145c8b085d7101a209a883c0bb015244e2191c05d00b60dc41914fdd8d1a1a3c3254007800e093a746c2ed06a1376e2cb81a49a97010406d807099d3006c0108027005a31d6868854498c3133420d4c4d8c0e1a62621cfdd04be3f4261cc3a708c930be8b8825292cf0e341a749438a5a23a61da87168b87165422b85c2906f036c03947038e321c7441b925d10f616f415f870311d2250c6748c1d0daa0dfc4b389650186323c0f4899f812a4a7a4a1c8370e3a1c6492e887b0e0616f4474899f057e0ddc1bd8c751286250461786d501860d6c58d809503d206924cfc59d191e0ddc58d835b185d23a68f6836f18391c0e41b925d0e3a0cec1ac87030b3a2c6c1b88c8e8e0744141ab883724ba1c743818c4306e2343a381c71d106e49741ab8821189a0d64474887b057e16f438c87050e06318442088050bd207044cf88711871267e2f3930d21b523a64cf8ef511d130e661c837119fd313662683711a3d318643d86af0b7a31846a591ed1d1a376a6efc0eb0bd1376e63a86cf18f1361e2648689076a119a41bc71b0e3a316441b8dc90b721d048f683771b0e34b241bc7190e361c7462c91b31a5a20dc1bb8d8786ae33224f5c1e9246920de38d87050e3a1c648d98d2d1bb631643a0873f0b8216fc35786d70d9e0d5c66482ed1bbe159c4f589e9069e0d441358163220e361c86e90e3103720dc40d5107818613f404c86ad220e443a8d9cc591bb60dc48f685c10e7e1b5c2df89eb13d2030c10191b29a97318492e887b057e1abc4ce8d4b133e30bc36a86cf06fe030c6a7867d08aa1144687859b09fa026435684a298c321ec357925d18c20dc46a58d370d9e4a0c9aa8d4e98c321ec3578c7518c21b3c9418c7926ab114433e535380b601641008158a6a317cc6c853498d8a1cf2984c5230e2d4836225920d089d4b8e29383eaa46b16742f5522d8652457a8f6c3710e8142360e09308a10317fc9714a2b85d60bf2512c6b10be619f250ac6ad01420a52499c3cb07ba00ba489c01723d9243e04480872469242e46287312096242c465866a921702cc0128253209623144858943122e4d3c515490ba096231404480871266243c916890a921f243c05a80b312261b64358908c9267412c46280b50166022404389332086420450a86d9144a19e48464a158112021c9168a14926702cc01282532096231405a934f269224cc36c534981660094129934f26924232499c089010e48b449953498112021c35786b1269224fa9a7c245204d4d263508694a68b232c4af53398772151299bc201072d4c4608492eca5c7196431051458c461c4c17c4f758db21cf2750c089010a165c2c54e9d9eea3a842388e9c9eeb11cc23a8f74a2731bac2885041804a094a79fc71505f5056e100815a9d9308041cd4ebf89ea17ba756c6af0e853a6e34d8ec893df1a8c39c496388aa433a4abc5a30945247630386cf0d3123d635788ed86be1cfa462c867118a23b479f8eac91db23b4059802504a60e441c588cb1e7e17f447048cb8106021c35590408bfb255c2fe8345119523b60418087052a1cdc355894906b22382462c867066a23b448e8f3f118a1c740598083010e0094042825311ea1c9c43987b50eaa258c1148ebf052a0b041c5839104c617f4465830513de060c0c48e9aa097020c04382d51d553afe355895e92c73cfc46280890106021c148829705820e2c1c882d50d42255c465896712c63afc33c86e09f5f1cdc14a4fa3810602142d081a29deb020c0428ef49d17164474548218b32455a3bbc6bb10421dda743cf09030a3a1a465c083010a232c2fe4f9b823a3c360848ef89d731c5417e4e8b811202142dc858a92af021c4ab8e8b030a06247864e8b92ae020c0438e8b0306))) (q (q (ReplayFast.packedGroup 6 0x7424b850b0a2211bc9c78fb920c2167c2d18595091e05e4442888311a21dac1de8edb0ed2023c77186f71d9a097c45e4edb8286033c019805f00b6013c3af806523f63b6c7bf86f71ebd3b6e3c380f3108609043a6476b817202dc02f805b1db63dc47d9808f01e61dac3b4908f0f0e4a12830c46f00be488437a814300663b8c830808f239247ea7dcc0bb0152108c9bc92490a15125e269888b1f72125c0a18059084602ec054805b02b2223c977859d275d3ee6269888b0286016c02c929f1f7205644474fb99116134c24b818f00be3b8224bc1830302050c05b801d1f7205e405480130146125c243859b00b60164879858702b21c5417e823b11613ee602f8fb8880b1754202408f831e023a9ddc07f042a1d2a047c0c9011d4e6601080130b324e629dcc7110a8d4ede3678652a76b167c9d9c5230a8d4ec637990f8a75f1a1c28653ad80be017432753ab8e0e1b7a9d4d0e5040d4e4e05d80a90de24e4a9bad3750e714e2e3768e74a70b017c02d87110ac93cc638a85649c63109c83a488b9c62108c01080131e62166c2cc83e911151d5e3ab85389e634e147188423017602a4285848f1117017c02c8e231e62109c7974003896e013c0dc854d1116034412f829f0ede1f1c3ad800300c938c602c8e23270a108c718842727423cba9c2c05f270a4e2c798538180be4e0483c84292105384e9d28e12a74f109c85453a58852430a9d1c0bb015242a437b91050a191ea615287a8a7431ce49cfc0bb01521244446850ca73b124439c539b836e00329ccc59b07d11f0e3d187c2a72f1b3c39f4e75817202a416d4e199cea11d470c4e8d82e63a329cac02100260fb435483e8a72714343548672a3ff008400983ed23fe0fa29c8c3f9049227829c4d389202d4e362138429084602ec054805d2152428c81585110dee4e3494c538f80be0174818538d84be24129c5c4291e6d4e2612e8904a70f1c9c3ea886aa70b0164711538383a205629c0c0591cbd4dfe2ff8622a6e71c442b04e4fa6e6393a9bdc6730ce217fc31353758de64dbe3558672a6db0aa4006535ba146441c85552c5a58a097413090370dee407a962d009202e097c37b900ea3bf108c05d80a921864dac288518580be42da896d3790e713e762cf91569d5f44b439547958042004c3ca4e1da01a4d6a442c8851f3a062475e4885831e060c7574405910a02ec05b851b216a174421184e309b2101402f90b7085642748c2859523be387439c51df817602dc2e885952189461602f805d2062008400983eb0c3a405412e88faa18b1ce435486a313912216442851b080a017c02d90c5027e3df2862c4051c63017c7984e2d82823be270fc05f00b63d2409f8f129c3b1a9450d48858a3610ac20284e50846017c01080131c3a387c44283ed2139387e05d805f00b6016429190b502b24b4c88f4885910a10ac02f909c910b017c44290b69c3b10ac20284e500be22c485b888521392766291859f2589221602f805d2062187480a825d006a1ebc108875d0f4608b228dc40509a7016402f8e70894f1ab405084a6880b134c2718037085210944428a350e5621b443a8803105e387470f89d9225614f429c85d90a3a146c28c89fb1c5a04f420288b69c5b27a402d80590b8a38b2202c13b084606ac092878d0fe6101431586709c3f387401b84e3110a13644e484250852108c02c8e6b07be19ca70ec4291c2701647404885885201644428e80911b008400986a50d460faa442c4250852016473580210026108c70983ed0c3a195421484d309ca138c01b8059216a390c02c805d1c96016c71588850e7643144468a2d0eee1cac0d591b6910b017402c8e4b0422016c715804f1cc61cfc0db830505521bb472b825b110a4612709c42323be02ec05b90b5049238442e8477780ba0164725804f1d06431415587769c23164c39c4e0f9c22387c70781851c3938467088e13031238c2708c18f030638428efc02100261a9430c83ea87f70fec4975003801e00148ef4feb8d461882513c2d507350fee271894086631aac39c4037865e4dec96b803709a202e405b80a900be016c02c820d26fe0fec44a88ef11f20cc49ba844d0cce3d2c7ff82db122a0c147ed86dd1fd61cec80143fba6fe02dc96b80a9041a289c9bd805b0e5a4dbc451936d07f54dbe05c80a900b6199c32f82db26de0cc412f8f6102823f6a9b7c0a901720b6c02e88a123a24e0445b4a27a6f64b5c05c80b70152017402c8e4b0e621cb419a820d1c7a4db4333865f05b6395c19591d126de289c9ba537ba5ae00dc3988335065602dc054820d00ba016c02c93851c56392c71e937b27054e1602f805d08524e148189383a70644f48e850b580be016473f842921694e1602f805b08523df40a08ff4a70722b427188b6a7030b0c80f537f86564d5294ec39f2539289e51382c3132500de3988337006d4df612d825d1cad431602f80591d0618c473842c78ec60b1a08fc05f00b63e1c85883050c62426439d90c4806f0cbc01b873126fa0174195937f023e40dc81d88ad114202dc054820d00ba3f3c0ec888f112a02ec05c918f203e0b0c45b913b25de142a08fc895017202a48e8825f227a0b6c834811f20c94dfe44c805f00ba016c02c8e2b1cf2392c18291d11cc6047c39d8650a6fb02dc19783fd8152083402d805907fa) (ReplayFast.packedGroup 6 0x221c0fa851b0bce4a4472b873b1c6606c41de41218846016400685671cf2109473580f7273212b402e8e4b017202dc05483051cc6179c39d8121252238cc03e851b03620ef472b451b8846016400685671cf2109473580f72732134c70984e581720fee9d88738877b016474180d90dba1dda090c78700b2159c73c800d00ba392c1828e6301ee108c2128e6b2732179c2de873b00be07d49af87390ca64e54388854281ef134c00685671c26137444580f30f0e016473c84ad0f7e109473580bb017202dc054804f041606043f183bd1cc60fec272830107020cec09080a50f8e1e642a5854d1cf603dc88581731c65048605b80591116134c0798787001a159c73c84ad084a39ac3df84e50152082c21181b90362048428d8e3313c2065c8a891fe89cb134c00685671c26016473c84251cd6222c0798787095a1efc1fd80b70152082c3f1820d09ba013c3c481b90a360ca449744dd80ba016472580b9053e0aac72b91d31d050fee02c84e509ba03344de8e1b0222220a1dec059016e02a43df820b0fc60174725804f06be0aa418281b707f61e2427284dd077a26f23f1c07b00fa386c0ca8e328f7f017402c8e4b009e0e441c68e571cc60a7c06c8305036e1e24440832d110d159e3c384d3001a222c21185670fc60ccc3df47e3801a02a444587870ace108c05d850b022244b22d9c82f0fc5159e07980b70152016400e80130ba6178c9868e7f037212dc2a687af11521e340fa882311a616cc2b381791c6606242b58e1b1cee121c051478780b2134c006888b084602dc054813b027a38f43c38e6b084a39e4740888d041a08142f285e30a924c3473f854d139e0f044dd91cb13c522363df8ebd21e91efe05d80b70152142c9bc93a88f0f0164445813d1c7a04ec02e8e4b09a6108c05b80a90042004c3c38e790f7e081c106838d1cc60c149b283fb8846017402d8737272a22342a183fb0e2a0c923dfc00d0846222c02c813d1c7a1e1c709802100264e6439c861921c20faa3c3d39f21ea4e7c05d80a90ec9134e445805909a61e1c09f8e5e8f0f016c7b44765a6ce142a123c03900f603cc0d5808f01921da43b287870e9a1dbc123812289a701642698e5e8f174e7c05d80a90926142c3a5d3990e71134e84484d3019e0344063800d0852108c3a5904f1d961efc7eb474b89a6031c0068427084602ec05493810dee143476a849320e9134e9c0800d084e41d4445803309a60194211802100264e7c844874b1c3a18749b383ea8e974e7c05d80a90dee4d9c28644d3a1124e04269874b00b63da402c800d0846016c0ae93770bc64c34843854d11511d2e3ad87830eba222c019800d0846017402d8059009e055c440878b1fca3da48128481108606ac079907f09660e8c3a5478b80b2222c02d815711021d6c3c1875d001a10a4019805d009e3f8c7b39023108606ac079812507ea0fdc3a5c78b0e951ebe0dc854d02491e2e123876e89a738c4006c05f20f20034269805f0f16417c3d7888b1d9a134a3dcc0a90042004c05183e903021ee2766c05f1d9a42da240c0210026120487692d307d13b3676680f3027e00cc211805f271e097c8fd875d230e1e8c4349015042208b2434c7950a6e044a3dfc0bb0152004c93988688f5f017c85b800d09a6017c3d78423017602a43df86f10d5a143275ec33527251efe87a878b08464de43df838d00be108c05d80b701521ce487a850b0b46081c09d929b01a2017c02e805b1efa40c484a8e1f84be0a7c9cd47bf884602ec05490f5077a142a3c5c78b01724ec48c247bda13e10ac859478b80be1e2c85b83910172474c8c784230176017c0108013271e1ebc1f483eb25a618743098465202a1a4412e891111f6240c22a90ac8f5f427421590b08f170e441dec1110e710eee0db936c822302dc05485a31f750036269888b00be01741de8fe11f963b6c7ec800d051a04441448fc304ba02a400980a300be108c05d873911f61674285890509b23fca088c28d00be1ce424a84990775003602f80331d7a031c00681110ed20232088c00d00be3af4063805b1e9203cc02e8fcb1c3e00cc211875f0efa1e1c3d78111250a3f0c29b8fe91fee1e5494b83bb9fda10ac7f9400d80be3af4063805b1e9203cc02e8fcb1c3e00cc05b801d030222140bb833b0f163fa40db82a9001a09747e1827f07751e2e00e80b702ee0cec02f932d07773f4c02e805f1f96085415280c700f6108c02780210026470c3de87bf0ebe1d343b687af107a3f0c23783bb1fee1e2c7f64edb89a60ef402f805d1f96097c70f805900b6056444a47b98a6e04421dec3bd080a134c3dc888b0286033c0198ecd01e606ac8c444058ba61012766c05f00b63df21dec3bd00be42c2509c5a107d11ee61de84d31116050c06780b700be017402d801d0302063c0c18a13205e3dec76f8fb7035605dc19d87b905120a0480990470f5e084415291d88f73007405b81770676016c02f8f7b00ba40bc82e8ecd23f6097c006875b21261ee499692fd208d284e445818109a610ac509818f00be3b84054801301461ab405b801d228e05e2766c05f003a0a7c15482a520aa4cb481e4a138306060402f80a9002622147d980a30932220e24d8738902747ec14f917e8ed71c6c24bc5511026284a1dec4d31116050c0678033084602ec05b80a900be)) (q (ReplayFast.packedGroup 6 0x134437e423d87c608f43134eb389ee198c1ea84489d5f06f40614e7b855a0b6a718c1d71535387600088cc934f00044d34e138e361f42641c21f056a09f2630c6530cd52cee0e492908aab1c6c2aa46bb89a21aea126c6a10499024601d809096734e9c85b4a1381c24c12446c1f525d5222e158932a910f145c7a148838d4a47ba440c0cd24b50a9e0a1918084db0a9c136485182862142427c031109d1f9e2cb87e6823f072408f44a78b46129a434c5971d8d210e06e9272907b014c4214837818e20f2411c69d23b9010602088369027072494447e782e6162a3f1c1730b121c541aa47c789be175a3dfc34d07311ef60fd92348f73195c39647af842e094a3d5c36f0e7d1e961b8873e8f470abc12c47a1802e00ac1f68f9d07d51e6610b82568f2b0ebc936478b8e26193a3c4c6010d3a188a3c3d30f0d251e1637287070e55001e068800682cf0e340b3478385ce0d423bdc161026d1dde26482b90d1a1b62003d003000d1da629585c50ab91d9e2e292e48ecb320c1ab835916711d761ab83591675155628b8554848f091c99e8f9e8e9716642a146bb88521ef22edc5ff0c95159e07282da8a9f09fc1aa451b9d024e9485b44e581b64a5226ec7170756134e305802e890f0e9491244818c7a3182202c0fb235904561f583ef084614dc033877b02290fee35382da87ef03a4102820d05b60fd62ce8686849b09e4149422f8422093411787a30f550ef603b8075015e006c20c400d8a1e111a000c0bb0152016c211800d00020ef421384291eee3e1c9cf876500020034445842300b60ef42138f7700b210a47c3878b1d460fd40ac8f4b031e050c94f888e87eb108c1de805b08523e1c2138f77273e43d21dec05b00b238aa196c5a3034908b63b487a504590a0617282fc83c7065405141e18d52437a089c1250f0a461c08941238a3214e208fc58302f1032606481e08223125491040038a6a1c5a000c88b01e6134c006842300ba016c02c80010066109c214813f0222000c709903721464e64091815909ca419406891fb04be0a7c3ad875d0f0646548c38869202e462c108824f0f5e047c86041238846044400680010852109c00190a32732384c44584d3017217bc09183fb20c9048e02e9037027e4d62001c1111116000409f800d00b6016400181590246078c14085bd11510a06088888b000204fc006805900b6000c0ac812303c6177c44084270846017402783f7050240ac9d18fef2532033c0d5881285030034088888b000204fc02c805b0006056409181e308464e7c8794247831e060c75941e38846003421390a7273e1d2a091c5a70a9a4c344544003824604442f1930d0bca222c000813f001a109c211805d2056429c9d180032531048e08885e508464e82088c88b000204fc00684d3024604442d3854d261a023c4544111801a048c2118001084e222c09f8429006603cc26980b70152017402d8059006e22e40ac81e31c2640dc8518247041604440c09375234a4192123c05d206e0e44832825f1231044605b80a90042004c10581111425078e01b8423084e02ec054850b26f21ce402e8111091e0e34196902b21220c144a241238846003400080bb0152078c285851102464e342479221001a048c0008423017602a40f1850b271a123c28886db08de10a4010801323be28149c890c507d9048e21180bb0152078c285846f001a0004445813f08520174027872b10ea20bc09193a7207612043c590bd1dde12cc1d182470bb9048e05d80a90846078c28886db1116000409f800d0852109c02e86f702464a64815935b23f60a7c25c86310eb61f9c35d4123801a00043958875105e108c05d80a903c6142c2378511111604fc21480b700ba013c3c5848f05024b4c8ab85d102460fd42a683f720723bb412385da8503017402d80590f2a4b1444a815903a217720f1c001001a10a4213842300be016c70990a303c6158c2d382491d5e017481b87952711078e00680010852109c851805d206e384c21180bb016e048c2a6854f21821c9c2e8887525a620bc3ca901704ba175c48241239116000409f800d0852016c02c89e111521cac0ac887503a2048641785dc81ef16f42b1408f866e27b2000c88b01e60034211805b00b21e1c0008e3d02b206ac07b84ad07ee12cc73c88a9024a39dc12487850902229c3b38e6b078200fc452808f090e386a07bc78700b2222c02d800102b2220471e805d1c96134c006842301ee0c14731812302423a02091c05900b6056471e800d084639e421284051cd622b49cc85ee824306ac02e80591c9603cc05d80a9009e4a5c72b829f01aa02943e387a10a9a39ec0908511220e1b6c3bb4121817202dc05480590ba6078c0c08183252238ca07bc8810356016402e8e4b01e6108c02788430f0a03dc3c480d70192035473c8e1b1cae1e2c735839f007e4eec1408e5081ef017402c8e4b053e0aa41558e571cc63a0c1c5927d2716384a000c78709a60034445842300b2159c7098e79084a12b473584dd01ee4e64090851b000206dc1de8e62800303cc02c804f02461e243c2807b010200048c38e1b1cee12343dc451b80b202e406c83fb1cad0ef61de80f700b2159c73c80b7003a06e40d890b51c664d842dc9178877b04842118059001a159c73c84251cd603dc9cc8787095a02e405b80a91132) (q (ReplayFast.packedGroup 6 0x522e2d090d10a85522611d829892af02844ab501d83ea17b27b6cf6d027e398a72ad01d201a3952a43c517197d521605780bf04193fce0f88ff2a907070c0cf54818b464a2aa3fd179033951f6740884f1ddd51ee2cb8586a8f308340ce547781fa1582a38c4d928e1267e0f4899f018551d62998588a8e70acc16d54718782428aa37c23b0c4d51b604a8294a47f0dac91f546b812a0b4c14a54698026008402c805f07de111a3f3cfa90fce519e2988466a8cb004c010805900be0fbc2255463890a1ce2a30c4070899517e2b092590ab9424e226909300dd51766168a9f023a34aaa2dc673211151660b9858ca8af179c2f785bf03d151561d2841ca8a713cc2839312a8a30dbc1a7544f8a021132a26c5190a2e37225f5c51717d5512e08e8f68a893146428b8d22a88f16f49a441f98b7a07e492e46338d6218caa22c36f24b922360fd859d0bdd07e62ce8731111a17a40fc8166a887167439c416b86f605ac1a8544186f250fe366873ea87b146428f8da2a8770de4962834ea87313f427580c29037206c86e54378116069281ed3cb207950d6168839aa8671c5c269c60909a550c60b98350a85f169c3a1542d879a151a7a3c11d1e8d505e32e9416a85714b497c54298d8a4d2437d92390df1509e40a9388a84b48dc62054238b9a1cf29ebc2e727ad5086357867ea83f1b2c2e8541d901a21aaa0dd295018547fe28f91ff0add4aee95d8478a83311543f85417881e1942a0ac8170add504e3a09411a7fe1742a07c4cb0e794ece2d093b2a81b0b0c3705333a6664e22a05c13f1ec1502608e80630296177442ec7931065048642e81dd0241501e07181a4a80b17cc6a154038be61c843589401848a18d29ffc73f27fb133c3a04f758ba23dd29fdc3d3253147fe8ff8552881717342058562a7f3131c2e85003899223a423644e989d2400a3f8c7f127ef206c33e53f588161b629f9c3790e7e0ae495b53f187560faa9f7cc47157a04746ce53ed8b521762407c51f0b52203c8e353eb875e10829f4c245203d4f9e1dc92cca7cb0af461753e38b4e154a49bc71b126d4f8605f850a8eaf145c3ab53df87f242da9eec6af27294f6e29690e8a7b30b0c3c253d786720bea9eac7d110324e0247ad3c30bad1b8e37188f507114f4e075820d017e143a9e8c6650e594f3e3e888570dbd4f3638386e4a45348a42b653cb898e11a29e4c52d0e2d4f1e173833505f54f1611f82fca2a70f0426c915302454f0e417885ca783137c26c8cfe925b169c49653bf8092068a9dec51f0b5244ca8bfc5a722fd4eee358901290a7209442953b1842e193a9d7c4c708cd4ea61e0912aa74f14ac94853a584d619fa9cdc5ff27354b3635192cca7471b2c27886f8a743192c9cfc2bd04a51d1e3a387e907894e6e207864aa7333a642b750b58d4642d29cac5a70e794e4e28c83c109b2115429c87fd88f21ff4403538f8e3a4e3a9c8c5a726914e3e3948122a71b0f04091538b89b244ba9c4c5190add4e0628c90dca6f3006401683e8a6ef33dc1e08d06a6eb17fc38b48698b8a21a23abc7570e5530ae38e87191855312638e871918911f6e3ed855ca683020c04480a7016a4d02451c00111454db686190010baa431a9b3c2f3069d45960759164a6cb11a48cac4c723294d7e2f986b10cfd4d6e0e0819ea6b30d441a9808705e54cf62d38fb2a65702140438352a64702bc2e842f385e60bd401740db83e2069406d8158a61f1c7438d8c24834308340d0503d8fb611a481e8564a60b0dbc1cb52fd833e068c06e820ca58b0ae439f52b381821742955c6af107e438a399c6570e654a662d08548a52b07dc1cc52918c9e1934944c4cd08313eee3548fbaa4fb058c2b9527385da0ddc1a8525b85da0ddc1a75249805e0bcc26e4ecb9d961c9a407c819101e44ca235c3a708d548d6291855ca3ff203c40c51ef826215928efc6a52485477626c85d6a3b31a8c2ff86550c41474e35392b29b97145c6e551658b4645928e4c2530ca5469602583eca32b132439e518b904a21aa511c6290c460f8c51145858b0a1c5a8c4c0bd0409461e40587930299461608e880b0f26051a8c0c40f0ab945fe39e86af0cf944fe26886af0df91f8e2cb87e291d30ecc474472f8e5e196c3338d70a25b189c311866307d1441e02380a2a1db038405150c5876a184285ac5ff0caa188a76dc4bd1db542b629981750b11429e1bb8740a13f0eb42628466a12b426484a84252121424e22280450899423e28c85171b8541d600089aca0ab02ac82a506183b207545684e319c622cfa527c1d9149d28a651485d8a0bb44fc2b9505582f202bc015846ca09f167c1f08546a08f00044dc496f800225ba81ec0bf026140be156827ca0472654395501389c61b7a801c4f901853fde296802e9fe707940614fed86ee1d124cac5a310da21d4401882f13293fa642386fc9fc7134436f4fe18be61c649c34fd98bfe194a7ebc1650fe13f4e38c92ab14493f2e297802e9f871c442ae4fbb87aa42027dcc1c501f605e27dbc0eb0a213ece1b787409ef7250c2364f71907e215436f4f6781da0b6a7afc02f05ea3d2629787169e8714bc09785649dc74c8c72f4827902a209a76fc10923713b6e26486fc9dab103c3b4477b8ef6057a766c5dd0a27144c3954ecb8a261772319c3f90c653b1e39492ec9d7b) (ReplayFast.packedGroup 6 0x315c2298c7b0e36134409d81370c5a1d0c8bb85a70b7231cc20f8c5f07f2147c7fa8f7d0aa2050440887f9085d18b62839507103e24fc49d94e7185a543c86c44538e7a177c910872c8237541c316873f0e7a170435e8393027621ec39e85c1026e541c237881f08a6046a35ec93f1276140c86d94e729f230b2229c62b18ae30dc286841f07f2039c7fa8e7102823df208dc73d072604ec43d85c1026e11bca8385b908d2317c49f893b0e7e48e462b893d127231cc8b58c370a1a2e7406280e700c645047418e571cee046c15184530ef21f7c35e462d98f221ec62b950708de13441c9893d127231ec38d872710da21cc43588170eaa203436f86e505461cfc39e85a70b72170462f851f0aa2154c2b7856d09660e8c08d862d0d7a212c3ef87ed0ef2100406284230a1918b64068551127e24ec8b0862d186e1f5486d834106f2306a1c9d4ed2a0e0e4c53c91bb066e31eaa0ec6d70e7d46eea7691bb185a5414a7b85a724ba315c2dc8c5f0a3e507463c871b09a22e7416193cda79a1c9aa0ed25d18ae14048bb8c3718e64584a0e9162a9ef46ec616881f29ed54168dd8c2d103e5414a7bd4f70bd1544615f92030db2103c2b15505a37630b4a82893f1276170406183792a19543e43688032a22543c2f455118b22166462f938d1895543e49f893b0b82460ca20950d86ae306aa82ca79072653b42838c7909a20cdc63d94f1a7b22e728ddd1bb072753b453c881f127e24eca78950b072630dc2779505072d542e92e887b06ea0dcc26180c301da0e6a8f2d2930e850e4e53c873118ae108c40f94f1260a306ca76893f1276479463983f92a16541420f8393216e1bdc338550b903e16fc2f495098b3a0d6458c51e5a3ca5414a83c5bf29c1479639f874107261b5c2e091e4aa0b0dd4a7380e70ef553c6a76881f185a53c47f290890dee0e1c8285503a6921b148bb865524721beaa80d42922ed53c63988c7b185a207ca78885710de1c9c38d8c57268653de2ce94fca9e330b4a7684d118f253dc37254ed903e17bc53c94f1066653b443d881f127e24ec1cb8375073617b43bd85bf01ca53aaa7dc13929e70bac17d54eda9da4b5c63d54eda9da497462b881f0bde17b42c885990b3a166c2d38c5f18962c64620851f29e6200c40b81230a7615bc2b6818308e23feaa79c71b140d53b640f873b0bd950560e082bf0bce03ac8d7481f903e53b458c481fa82a1d0439e82bf29e624fc49d881f03d153de1618b9ca9db50543a081c10e7a0afca7694f3127e24eca7b8a7903fe207c06154f7830204eca7b8204a9db5054a768740a82b24fc49d85bf282a53ec616820329d55056a808c7b0b7a315c2dc8c5f0a3e16fc2d3893f12765054616950310da0d6c40b8b1903d215bc1ab816318360de41388352aa07436462b5415aa0231ec2de8c570b72317c28f85bf0b82169c49f893b040607ec1c680c3163250ec86c8c1b10da0594a0a55018e6253eca7fc335185950ee39f82b928760d4c0808178a9f753eca7ec35b163153ee2df893f127607a4a7cc35727e6306aa7bc0eb0bcd53d610194e6903b1b2c40e54f38bc21d04a7694f18b3a2c64a77c35b185953b60fd8b1906de0d6460d54eba9ce1cfc3a0839729d30e54993c2b3264d539e1ba8373018553961018398a9c716e42f554e189861cf2a6fc1d90bb153767928e5f027e3da2a6dc299052e0b3413e54d9808a01d2a6bc0490339068604280830341129604180890949163604280890b192ce659c8e80a9ab04bc9b954d3a10e153483c54d185de3d22a62c2f3005e05bc29794c4a99f180c1e88620a99b07ec94f43e9802600841f44605897a142a178c3e505e108d630282350c451b2635f86c904f9532e0de9178a99305442b1512d8c0a44b2a63c02f02de4d62a62c12902094cfe80c8e8104ba40ea97cc29705320b3c13e4f0f847e527a71dc2e525f1389e08b8151267e0c2a710cf0f1c76389c71054c387a2149c2a354c18d7e1a4a896c6a32259068605380b1034152c604494b0a97f073c1a854bd82de068a0b8c171034551d60b89474a97714ac38b54b9855a0acc34953e181564f82a5bc1c5026551fe175947ea96b0e343c154b3838a03ec0985039838e45e272cce7f1cb240e2819d0331cee097c83154b1874e00baa57c3a71db61192896c019005a44b2716d2091e2e38b4711412581e60492a56c2d50531482682d8e2b02863d2a82dc13d027e38f27dacfef205639ac82d8f2f24123ed20d4c1a9059152ae16a8293073252a615b827ca8f70ecc2324ff780b6072c07f8ff702714f6ea3d8f4927b5529e26c83c108fd529672f905104be4092a51c4cb08350c76172831ca8f70b9438b449d88b612729d7c5970a6605c4a1e93af0b1950f62cb947b0b12119c0b891189b9750f46e58daaa94305b42c44f6d9db611a2794cf6d1e51527e82c82faa01b0bbc38b5007a0b21c5a72ac3a520b1390672a8e41201a401aa4ec0ff0e2d526e75d8622a0b30ba4175802e85e30f44a4742ef85de0bc2829c52b28f539568298e5485e30bc401750298982142a732d0591cca097c8145499800223e2a4bc2bd04a952560ee9492a907520c97e549389b21772a48c2ff05fa0b9419c548f94560bf4174802ea0a7098412d8e4683cb05b40f2819ea04f3984829825f204d523629782f10e2d))))) (q (q (q (ReplayFast.packedGroup 6 0x402e26784c70fb93e460e494be9c9f1b3c3264e458a5651ea216c42d0fea048a4b0c24512c11f0e355926e853b0a747278e44853b0a7412f825d20210a768058261204106c60d881b51f2108ae068829d042600d413082c50f8608aaa83c73d24721cfaa82c71b0b5244ba9fec5910b3a05e2742c51f1d0916162c2835486a71a8413c8353069e1c4c080811f0d2d212e303884aa17f1aa431450af8b42151a81ac6bf0fb93aa60c781831d511de60d680d70ef13e869fe86d89e270ae413e48ad8e4209144564f0b897e107a783d4e70e813c162cf85489bbf377c2f34effa06a42bc31890be9d233c147484e899dfe3a220c2ce971e0e061478b4f059e2606147824eff9dfe061478547a7831e06247d0422d807608b4048476d8f4e1db2820d0410185019601a8064a9ff097c7ab4ef79dee397aa7ccf610282395aa7bc02707d553be0e3834d250153b62638c38a9c71c9433954c18e76194a032c26100c9121e2198486a96f02ac05f850ca8b3005ca2c5481839205daa3ac1cd026d516601583eaa8731a84a21540d96f629340ee8b40a7bf038c0df820c856b2c4c57c824516f5087e10f82b504a54eae3d78043015a01ba9cad2fd10c306fc0cf40fb81f652da038c0e30419003e09b81350156005c038400b898a0eb4210400980121004005800f10c14da625d84b10bad283634e8a0ca6b3014c02a830ca5a31a9c14952af8b2216e42c45265857a096291ec1cb026d46ee16086e4858f08042de950b0bd901a606882c700d1466ea598564a2c31e4c405515b8e7a1714889c4c708c9429638a855e9db743442a046c39db61b0c34850758a5e1582835c32722bd414e19392649ee33dc433e47dba2261f6a7ffc04b29613d2e2e290529d7f016c9ac80fb005d001e14f80069c7f06f404280eb233512ce8b8825687ff12cc1d183fe94f306fc0a88206941b18043494a0b8d821bea504c6c10d251fd640187f4940b169c2ec4a01841a07744f8c05f00b63d2c2a68ff493c30e343a049bd8c0e1f4a4d6c1411ffd262689589550bb918d602f805b0ac624a2290c0f30a42154a125c24b0c6925060b291c681f303e4079853a9247250426f892292c30b7c184495587721344223493f884e4292482c05f00b623b629585c50ac9220e09f813d1c7d1c26482870911062834000913b135922b616f83610611220e00089ad0e12220c3318a00910722b45028719140e00044d688ad140a1c240548013107e23b435382d5127a220c35786c1137a28242f9867f0cfa09ac22a8293052a27c490f8597014524be360882291db22b450287190e4e21cc41a89890e1223b435786c1141217cc31a893f26d123b638486a7115a281438c872710d61f2443987b513121bec160893f125e4da4866822911da0c2416e82fc927f4d841ab8954927b1a9c16a86fa927704747ad48ad8e1200044d687ab8cba4daa384ca010e121eac32c90748f5746cc384c709141a00044d693d114011c265058a050f561abc38c872710e61d54384940d13111c265058a050e321eac393886b0f9221cc3aa88350d5e24e449793690c6a1c2c184835f0e120e5416086e08e131eac50287190e4e21cc41a86af10da24e49b4863510d61f24497870b06120c34384881712760ccc456493b86be24bc08e89e10e82169c2e289f10ade058c3c1833f12a91eae49e893b127e281438c872710d61f243d2892f26d223b418482df0f5625523e9c6a10fa524fe00089ad00ba017c3288659140124ee02e805f12763f64500493d941a4e5401b493b9416262450280a901720b6c161805d203e0b0c02f905f0c6241aa49cc327064521fe324949690e30ca417d41718b2e05c2425c69b2981207e05094809023166c75f47df8b2e516211ec6ad04791af635492ae8123032c048462d8b2e51d211ac6ab046915462c992d0822b00cc08a4365835a0d92250c1cb10fd127e13f923c849f128439b849e800b0194002824e89fb010c8ad44eb85a60b3406143938b22538a08dc4eb02360e4c40f893f127617bc2f685910b3216742d385bd0b8216fc62f8c4b1632315c061851f021214ec40088150ade059460d94ef06de0b4c1cc44eb8236207c05e84530b7213ac39d85ef0b3a50eca848c1a89d7046c40f873f06f2306ca8485ee823713ac61694f90235114e4b0873c8237046c620893b127e50e42e084eb185a114c3a044eb8726046c62084f5186e154462b84fd09d604ec49f893b29ce1cfc3a085c101861b5c639841f173a01dc1fc80631ce1154608d8c410b36207c9a1411b89a20e4c09d893f2a0e046c92e85bd10f60afc3168c370aa231e436c86bd18f61cc4396863d0ac6157429791ac8d7b21ec35786df10aa215c401886f0e4e208438288711895154649f9507023621ec92e893b0a0e539c35e881c88a70deca86411baa0e315c08d8501186e114c37586c518e6107c9ef411b823631e426886af1022154463d87df18e64eac8b147df8dae1f7a408d50708de0e4c09d850d0156039c09b88108e0f1b7c38390d89023207c71683928fbf541c49f893b0a06436c2e0874129ce1af61bd950d185918b6281850124ba16f4a8845518a02541c8b5873102361b64a7c94fe88a7046c43d8c57103e0e4c2298c7b0e3615442e085e90b2216642ce8c5f18963b7c58c4551986e207c1c9950710f6) (ReplayFast.packedGroup 6 0x171c74a55d18d9e1a843ee55cf9c8a1c5a305c6070c1609f2ae6c23b2921572e074820cab93091408e830c9f931a8c3114f5385761cfa723cfc91ea6050472355c78c3219b2ae2c61d0e59570e30087169037115440d867cab831b0434855bf902e20a40c885d8ab7b39a43a053db85ca4f6aaddc6af2635554634e9550ab730b7c43155b78b8a14ac8ed55b590ae20c4a0046e98dd21ce2ad9d4e720222072ad8c63f24c956be2df95ad8daa1cf2734c397072a133c39f4e5580be3952733ce6908e6399a7b9ce9d1ee5569ead38bd6ab570ebc20c55a9857649128c4c0ad2311569e5f083c11799569636087a4ab470ccc17c55a18cc6188aacfc333229156769088740ab3712f423244398872488aaccc04703454666028825f053e4662acbc0ad0701565605380b10415220677790c32152220474045bb8b7617b4ac9c4bf0ac556463538e10938f271c11d956caa030ebc20e52d984763f1e39b82f11f834b6417e4fbf8bb2209c2b64e3988be493271bc65b2a0138d671a8e371c7209747e34e3784c2096c71b4e359f8238d412f8fbeab1f010c03a558d839e45daac5c6a104f20a5aac4c4df0dbd561e9fe8738ab0b1a9486f4e4d9c9a175472455838d821cfa8e0c72705864702837c6a705aa1c02312cebb0c491e1e303801b0032194c129821f01821e1a821c72b028e1e4443a4345a0de410c1a28facab03103c89c557f84724af20ffc1ff0bd94c9604484c726494fe60e493f8aafb07248bc557b85aa0e52abcd1a9085639c2abbc1dd0bb14aee22a92bb1d0955d60769100aae7170c29582b30db217148ed557185d64b3aab7c6b10dbd0f4e1e98f04aadb1aac313556b8d421a42ab4c16f06aa0a140ce55678d4209e434b556588be495aab1c23905f9558601790d1079a42ba8b2c0a922ca03ac7ff84a292af1ab44ab5329857e4ca2aafc05929151dce06a8772a65b0d3499691790b2e54f2aaec0ad04a5556e1d28418aab30bdc97d55578a1a46bc8825555843e45ec14b5553a0d645ea137c67904dd51ce37694728ee70a8c3b9520f895a109490755518c02189aa9fc3a52a7d46be286859b0a211fbe350829887ff03b48d74127824e1fbc1ff554f8c8a1c5aaa6c439244946be15991ae8ddf1bbc288554b844e09f2032c0d100c9100e2a68402aa9313342104401839604e21d1c3a30801551e1d7841aa93b03f4a4e52fb87564bea0e6c1cd02651dde0e083f68887110c03b457d89921a343bb84690afa1a1a8b8c4c722e1551612d826eaa871964aa0c6ab26f554fe21a8480aa7b02540d2553b8186207493494a189821bf28d4d1a91cd610a485151a9884a109c73c4f3384c24062067c0cf23513cb624487389d2b165ca504e8f9d1e3cb2749ce931e6611d474a4e9388ee11c4749487f899a21fc324802d084154e62df9268aa6f012c1f74979818e25e2a9ac355038e0d3a0f6c1ed0bd954ce2f28878aa6307242bd817aaa5b038424a902897832f04a96552f8e260bdc17482eb076e01340174bc1978207740eb8aee97832f040ea8af8aa5b299452c81d914713c8e7918e2504be3c72a95c10102ed2c7e1ad8357163d39b621484251cd954a60228072aa4f039403b54ed891215e4a76443388663c2635185ff0d8a3c2432544338bfe1b14219864aaa4b16740fa92b0a903137c2ee53f78a32042429d4247810e49320c2c24703094ad62cc92b4a483020c04392409fbf43d4380431f864e0dc418f4f958106021c8fb4f6588aa4fdc2b64433814e476435186f90df610cc911848f0de93c2605a80270d8a21ec37c850108313136044808718993bf6389864a9d57020c0438eaa9d6b3f7c0a08f649d0f3a1c77e41899d6a3e540c48f08a433020c042819d0162029c19b820d0b3a252275bc1891d6d3a4655d890a910b221474847798fe61de255dc087010a48623ddc60715751ea63dd87a8a77314ac2c74a238d52288a310c6a90c411af62cf83df27721af23cec02b0a621e74a4085868f7f1efc14a5523852e548606f80a2a637171439e476381c64c6a165c0d104be47ec14f87630595506e275941a8fd707ec2f447e98fd61fa2a8fc493254554762e69268aa37038438055198a0a1c02a8bc04102b154563268653081e19caa89c6a10c0e1a4aa00c7212801544693287a30df553a60e18fb2a7ff0dbc9ff87410e7e53a4982550f812a0a62a86c1cf0ba10fce1f98ad0a84317c4a10550ba8ee517a763c71b1d8d5426329950386261cfaa37c58f251a1592110c2bb22fa094c11082f8a4370aec6175171876615fc2364ac986de0e5218cc7170ca645c418c4abb8d9e192a54cc6af0f4922be00c921a86330aec18c82528aef0aec1898c2e87e70fcc217c6ab04764dfa1f9c709115e52fc56b85ff0cb2195c5558ad90d561cac43688731006205c3aa83f30a2a10bc559873909b61b7c357873d0b4e15dc564856d08a211543ee8ad494eb136c37243f38cae2b642ff86ab0e5621b440183f3156610be39c859f0b2a2aec56485190a720ee4a3743f38bfe1c5c16e865715b2299438488af297e2b5c32c872b10d61f2443987550ff22aac26d878527b21b7c54c86af0f4a1cfc53a835f06e61c7461783091fb2097c1f9842ea9a3534401754bf8d8a195435195030df14c9e32394d4899f133c99350218d9e1cf2808c5cf0e81)) (q (ReplayFast.packedGroup 6 0xe7c90787e90789014e0218053042e01cc916958e810301ec0408eb08c131c5c2bfc57f098e51ea093c54d024d176e7038dd71bda3a146ca40d79c0e37b46db93811b29033606680d71d8114ce2cc85488a634f24a68443f8906518a029c43f0f3248b402944b18a3e345208fc02b023d10fe029922d042e094c8be941c87ab1c5c1b2c53306c90e8e8f4852d1f950d96298802e8537422c36e905080ff0ecc71d405386ca010c03780ad2662039c029829b00fe465c39f43858e22582a1b2c07f232e010c03780ad26620bbe31f873e80af3a747b980571d3d0a6e324844480ff457c9d5405788ee3e02029c441087e014c02b8f89087e593c842405780a6015c15e87af22be593c7c640578086085c03f84b105de108c21b8053070a1e6402b84371dfa0bea02bc7990c56085c129829b22fa12b402b91e72c9e3d347c28f6f01021de41d142ef842e0e9c1778365043e094c3cc80c12a26119c246848b05290d9610b804300ff0d9403f42ef874e010c02c82172962022421b9497057a19143d7900d05de14cc61c900307aa3f742ed44b18c1245ea1c2cf7f2c9e41ea029c0532002479c844407f80fe0952029c4370846010c02c8c8300a60c041c2933506ca191479d883d0f1a1fcc85b862b010e12c420183a70d1a40348b890c6870b10dc6418053070a18269169124870b10dc6418053070a4cc41b2842f0bb512c625684b08bb74cc4021821700b248b4172806f240a029c14a83ab2a9e1ab486883ee86cb10dc02185db06ca192c39b86ad0e2218248f54385886e320c029804300ff02b4916806e80a7035c0d58053042e087c8bd825322fa0a6c15e9069216e413484d90c9095a01fc1c286dd0591320e21f90c289630e8c85e4365886e3bc43258607087e0c0498e922d22be449490291972c9e0a54641833b20023cf47c48f7f1ede3d8c75284b100ae01ec1b24f3d9e764a847774ef186023cf498e922d22be4014902964f1de24a847c9531da45a4c72b27c153062e4eaab26cf67018258cab25c5ef0386179aa0ac741282a17a2951c4992545592623182f2ac8f435c38b488587f22212307c6a10c1e09dc34951f784f247da382ca290e0a408a61cc4c9292e30e4299954eac8b05d42998104aa57071c1a5952aac8710a4003560f815602fc2885329872a0e6c0fe9328a553458c954935eaabb583c8864f5b80a601547ad4073aaba01cab20d5a720ed58fe02283eeac7b14ac2af563b8cd24222b1cc1cb0261133e39f84cf0e810c860e0838f05620c841c05635ac6a0672b1bc19d034a165c81c449d878e1272b1acddb02fd58ce07685109cd347b41b883271cd1206e28f81651035402e80585d0ac6316e43a0562f8f120f54338562d82fa05ec7dc8103005602fc20d8564ac5705441045629839205eaa5cd4b91ecd46761d2830f08351d2626f86e4812302448ce8748ac4f1974a1454df8d9e1f72413d389104e537ab12c1c12021588e0718774ac430bbc017860f261153de00a94f6ac3f19649bf561d8be65002b0dc1c12b39586612f95a6ac2f2c0c1618b90ac2b09cc34a56138e261c440978104ac23039c037560fa9464dcab06c05f089a25ba3a9d0f728f61582255c47309561d4a6efcddf040a17a2221c0e70885582e08284d2ac130b6c14856079e32576e4418f4cab4354ac89b817689f713ec3804b7d8a5617143b3928d0abd2b563a081c72b39293e5278d3d16fa075456a4aa195ae2a840ec8a50aa5b361c2c352bb8d824c6a860c7152a950c3e2e6830e81fb03f420050bb8e261c541138c831e261932776d0bb21823bb473f921988e625e2080c10102f9125e38d851f0b52125a32ac5a909be4aea25bc0eb2bb5100e25b8402886719542194f09866a48623cec6551e11116e22d879c819f06ac067525f8386497a361c69b0d854ebe01493aea74f1c449d35429a85245da377c0ed0ddd547e3569146a95b1a8cad0542d8bbe54b29efc59f2859393e3038e4ea5a30b54968414f829e4f7a504c69b1411494635394ac91cb164c47250358d3a49420e2c69b206905fe0e2817ea9570384a8f543b86f250ea27ec05909f94be635394aa89431a9c97c436581aa0d92202c40509414ebe00b93aea74f14c49d35429a6d650a2962c373258912762ca849c83cb165c0f2557981ba4a8a0f1c0dd03c54fe62c193f8a35301241d3848d07d542768d49579213958162cc85e6949f293c0eb81dd1685293e5278a9eac07144c8b353e78a2a1c449f385389d9b0e1c766475b8eb616c43b756018b3e4412affc5c50b261da484f88e4abfb134437255fb900e1abc3aa9588abf3165c34355f78d4e49e2afac36113b957ce0848f16abe3091431b45818e2a3ecc2c09126abdf17dc3a35043823a410a9fac741230215741b993f4abdb07dc1cd55eb8e422582a8cc2d92a3157a61af8960aa331a8c3319518abcf1b143d251b7a36e4362af2c5c924d1578e8e39201830e4fb2290c5170e361c9c514886d10d621d4401880d105e4bb489585530a42175c01f81ab027a043c06b877d24015786036809501dd577e1ed854493bb0b7c4ee5235881e48d2aeec10922d11fae2ce87eaa37746ec1cd55db89864ca2aecc1091d8d55e6abc90b0abaf16e439e4eb59bbe14342f34e5d9d6a3972377c4c30ddd57562e5873caba7030c2e492528b8f) (q (ReplayFast.packedGroup 6 0x4ec00080b90152017402c85b307f61eac516926f048a3b144278e4a86c3023c4ce80370c5e233c48c805f00b601644f685632a4a056405d805f00b61eac4828a2d223e1c5417e822906c21f843d990cc86c307442e9838906be0d844b486a70e72065c3c148cf8a6e1c7431a81d103ea1c243938875105e177426892371341023e047862f006e02e405482db0b67174c02f805d00b601640ac81d103ea1c2482f901f1ec2153418285d90b660e22047c05f00b6233c0479373133a237451693ad0cb2288246ec8cf133a3a7401b408f811e2632467c0370e3a18bc46789e911c623744f248e3806e1c74393887310d61d543e489e32bfa00dc2e9805f00b21134223861d11fe22b495e895091bb017c02e8fb10d5e3f644f148cf8e3a017c02d80590ac626242d3805b00b23a7c384462f806e017c02d805911ba1c743178e5d11a6158c2d389050b7a235c384938f12aa44ba317c8dd006e434c43685171cfa1c744678e750ba6017c02e805b20be407c7b083050606153482b886320ce0d6c2f8862f0e76194c4714e7d8ba6233c72e88bd0586239a46ec8cf006e263446e83371cfa3a7605c80a900ba246416d93e89cfb28d42e98e6d8586246246ec98d11ba0cdc51648dd91ba197c4758e5d86b6174a46ec53700be01642268e6d09ea46cca3248cf9cba174c02f805906b6233c75988dc9cdb083c31a4e5d88de14dc02d80591342140410781589cb309147e749a180be0164226866328d100de01b85d306b622fa4cec337131900de01b805900b626260fa8158806f00dc31ac05900b6056201bc70903a2262431a85a7006e25144c9c5130bb126264c681d10e12262419b89449313017c02c90d910da21d4401882f27da24ac9698989124d26364b783450ba645241ab889c930b0b9ca184981920a27f24bac3611cb925be02d805929b923de79f90ae907b41b402e83052049174e4b78981130a20f44ba866b11ee02e405482db0ba6017402c823b1c8126162e98730930339b44ba497d8e3a3ec24bac83d0ba602e4054805d00b223dc16d9026923f017402c8e40907b20f44c987ab12dd228628086fc907b20f448f85d326a920f64b785d300ba23dc41e934e8ba725bc2e9899d114244ec4d048a192de174c4ce883d12de174c4ce87ab13262284384916310ea20bc436880300be016c02c960d089613441dc898d07b225f489593e70bae26042d3855e914325bc2e9899d00b21404b06883d8cc626322e9c8f70ba602e436d80a905b620f402e80591cb1174e73e89a11d3a260438d872710d620344368803107a25bc2e985b9130a22844be92b51319228628f871b00be016c02c91692256154c1dc84470bc6056482d88a08ba739f474e883d017602dc38485d11342260438d872710ea20bc3e3897510da200c4b7805b00b245cc2e98e9fa70628a274ece7d134220f44b7805f00b224144c2930d0b7a1c24124897d0e5621b443a8803105e048c4aa85d69cfb20f401b8e7d13023a1e2de930c9cfb25bc8b5899300ba016c1958337123e45bc450483d92de20f44d093d1131939ce02f805d1907181c9db483d907a264c4b78c831cdb19644c64c83907a264c02f805d2272263249fc6311ef920f69ee883c8ba7260405b85d301520834450805b00b225f490492ec907b169c41e930d130120f6315883d0e321c9c439875510da200c2d38c83127e1c22641c6db017202ec36c85a72b1216a44ba898523b614944be912b07723f8c898483d8b4e017c02d8563107a26022fac5f52bdd20f602f805b107924fe02f896f00b6158c4c087190e4e21cc3aa886d1006016436f84d1088e179c1dc8599225625f241ed0b90a9a3e3a130c2611c9509ee0b9827b254e59243ef427b8e2a0d9413d83548fe7149486b46c986de4cac9ff46bb8e361c7449444fd8d7639f449f90b2893f1b543294321a1fa0c840ab44378e261c5432793e51df905f68a587130e2a0ccc8af92cb2292453c2a285430e6e167c1a2817d010e029c05988671cda30bc485815d21f6193c21b8774868b0164641417da596452c38a85450096150c2cf83332292453c17592d302fa1d2c27e92d50fe620f47ff802f07a21b2439b87130ce60d14348849f0da24ca21a2ce73072a09fc1a24e739c7639b487e838f02c139b61cd9579052938ee15b90c08d93289cabd86c903fa12dc655d0290e791b2651395790d9113f61999149268a13f49a992dc89fb452c38a84fd0a891aee35d8e6d1ce531d663a8c9309be326a63ac4d909c632aa27ec33322924b54965823b09fa339a364c2d50d4e41bc8e982950d9219ba27ec33322924b2c3f9914b0e2a0bac9a2804b09fa0f2411d8c9918ea0ccc8a492cb0fe6457c8a5871505d64d1402584fd27be0f2411d8c190e3a1c9c43a882f194e1364a49908303a2289c28444fd805e13f4641c05b02b931d63f98c7525960ccc8a4914b05d61c249a2804b005e0f4466b4c75a29630e638a8544907b577ca4f83c918e91fce174914a8fd3500c42986e089ab1acc26a86de8f1b0dfc8084779ab66539c39f475986c225843ac91628dbb444499286908d1b073c39e418983123a1a325c0851d5d06260c4818f03063a9a322cffd1dd64a8479c44c58b22166429a43c59dba3fc49508f78873f1314722911480e742a485b8425218500f623b803d084a) (ReplayFast.packedGroup 6 0x1c2e18080b700ba007445991d12806500445a870b061222c41af869d0e72561c2ce87831f4a223c0b2889c929722dc39e86af003e1d041c68fe30bd91386180801f0b4e1fac270888f0e820dbc49fc3591139174e4b0889c89c34c3427045758ba615d400f813b0152017c02c870703f6178c878844d088e186474389e28bd7007c02d80590b11174e41e801f00b601642f54575860220f400f87eb261a15d44f6811d0ba616642f4839109eb016c02c84f51c5515d6986801f00b601642ba85eb823a38ac27a8589872238b22bac71d13d2434c43688030aea58142c44575a1a621cc3aa84d10aea1b7a2c4c9cf003e02dc00e87bd11a604249fb916913be14542c885890bd61ce40bb838d256e244614392bc907b24444b78e8711f222dc869886b10e61d5438e830100be017402d88a9127224fc45385171ed2409483c8303107a47442a687d5210e17c4a60493f803e16642f784d1237524e600f805d00b60164a528f69071e20f2488c8f900b60164a6e88b8921b0dbc3c148f9803e016c02c820102bd23ce49c801e91c70b9ca2848cd8be2017c02e8905270a27f42d3851908aa3d943578efe90df276c8958123130227b23bdc5a50e7118be35286a313421bc4a3245d391d625142a589db09c20ff445c44e1803e02dc02c820106661dea1fec05b1f350ca608e8944806f169c8b3401f806e007c317805900b6138471680b7015208142e980b907ee21bc161832907fa0fd450d486f80b6016472b8665a8163c82194c329006e1994ae643fd89c202dc01b83fc8e0f016c02c8e2c8c5f138401b80b70152016c02c862f041a38b2317c329006e000405c80b701520074009862f1cea463c1fa83f7119a17bc2cd93fd01460612317c01f006e016431784e10002174c05b80a91cae0b0c4db83f5040a23340ea8e3c8c5f138400f84f5027e3c8400f805d04be3c6a27ac05d00b653fc7b0432989c202e401b862f016e0fdc1948f1900b60164aed43298ba613840ee870903aa13d4353944306523872317c4f50d4e138400f80010ba6017402c870723f21c0487a8c4303aa510c46644f589c2007c00080b90152017c02e805905b613d431789b71e461c1c3c58c4321ea11323c5c05b00b204f40a18e2e8e0f138400f80370ba602dc054805d00b21c2410681dd188518be2e9801f0586017402c80b901520b6c31744f580ba016400f80b901520b6c27085d30d563c8c50d82c309e918be79184e109eb016c02c8e5b027e3d8a270c037116200dc4c688a327a20ce49b0889d06ae174a1f4c7150a8d083e98888be803f007c2e9898d0002083c486803707d20ce49b0862e87d3197c47c4361921a196447c401f8002017c02c83e92366007c22689ae803f138402f805b00ba0fa41b0864f26e617c43888e7323661944357878b11c6007c4f184d10e0d007e01b8001016e02a40108013003e26dc4f48a2f10de43644f8886d041a081441f84f5287a19f44e4845513f5238e3c590c690df074401b85d3116e07740ea870925d6239a3c5c4d100be01741f486510e760fa41b084e1122a017c02d805d0c9e4dcc3c583250d76194435793ce89c3017c02d805d07d2193c9b9871123661cb401b8001015201644dc88b913da113443784e124be38b2270c72d006e22e405b80a900b601647c584e11cfe08344d6486f8e5a00dc45c85d3016e02a42708a010e111386396805900be00044dc844d09ea1d2ca3243e9841e24321b0c20f006e00042e980b70152017c02d805906c24dac39689b3116628b4226832909a21c2410681dd2412177441589f910de275486c824913c90d86486865d2931083e483820f00020d8447c866512310d86107872d1231083e1078e750e32174c48a872710da20fc483823b0d560a4c135935f12220934317420f8e32281c0008803041e23e402f80590896198c483420f806e2254a4c89070cc60f6447e83b90a6e083c194958507d10ca602f8059289d083e01b80b70152016c02c820d241214f2105c5a72619045602f805d00b624fc7ab408f8e32023a01bc98d065200da047c6b11f6100de01b8001135e174c000803704764af41ab894a806f0d8411d898d066e2884047803713a21a9c05b80a90c6a4ba493c820a806f00dc1b08229027602e405482db11c618d41e9820f14361c742e980210026270448390d3058621cc9e68f2106b61ed4270811504d1083e94c8533041d238e04789d086c3174c1b0808f11c60d6c46848e386c202dc054805b00b2056410587059d721d2a2d9c715229d0d8604785d3257a0bf438a914f06ae253a047c08f0b660d8495e85d30c5e174c161835712c90d862d9803706c21c7404782c10ba64af417e8713295a1c1432e890714221d644ad47058ba6017402c829d0c5f0d5c47945b38c5e16cca92823b0b661a9c1b080370e3a1c24393862f00be016c47192ef014207444ca87050a2e169c2b189e291c700dc1b085b30e3a1c243938875105e14dc02d805902b207442ee84d1134116ce04785b30476286a2d9c5d3058608ec4834361811e0d842d948dd8a1e51a2467c0a10fc31ab414c45b3931a174c19b8e6d14690fee355944286c3267404782c10a6e24641b0866314410d8602f805d00b20084009829d089a112c11d84f707dd023e047899d0c5e00dc02d805906c2056446789190302)))) (q (q (ReplayFast.packedGroup 6 0x744798921041e1c2444480bb01520c8c1fe8449136e144419490d310ea20bc43987550002017c02d8059009e1f1cac484df2902169c25d878503a615d43b9825f048a1fb471484031cdd112600f80a9002649e492180a3047649421fec01d000226ba194d24313490c8e000801d0d5626ba107c001003a166405cc331135d02de23884771dcd01769a9801e804320f4451801d81721c24191883d003a008486c8875105e017405b85a10b26223c4559201126d02de41e805d0042007405c870921b221b4401871b064602ec054805f00b2229c89583b9088e112c268912f2a0a169c455873d0b2a0ca202ec021003a02e438488f3107a436443a882f10da200c191805d016e092449589270b2e083a124c05b023a3da42f584f4816f1c2405b80a90b42164c10388d703ae27c48b3405da1b221d4417886b101a007c1c185a90a3e459c8998521117e16844934021803a152c479883d064602e438480bb016e016c45c8945023a00844fe85d113fd008645c85930b2e276c1fe88ea803b11244f6802111d600743734021889227b412489db120a27f428c883d117202e438488f3128a0c8c39b805d00b601642d189cb0042201c40088030eaa20543e4882911a2144c3d58a2d048a391c3c587210b4e1aea3c5c01f0ada175c22a8a312b061b041c58ebc8d77007c7d987412bd225a2289c9cb0e1222d451a40218892272c41e88b901721c244f6824913b624144fe88f3128a0c8c39b80bb0152017402d805910de3c041dc8a21210228b412280210a1e28d426f8e49027e3d52010c0bb0042241423289cb0492276c33192cd206a2334518444991e620f419180b90e12017c02d80590a2622a444c8249120a1c7445388ab21a621b4401812307721aec2d188a5118622dc45893e70cc6159422485a709a244ba35dc88f003a24fa289c3230172007c05d80b71166144c2d082490ba2234c7d9835912a1144e05c8709116623cc191801f0176017402d8059004222742d184650a2624a435d89df1376273c86991b910da21d49048803105e53740e881230722177423890328a270c8c44e85a301721c2447988dd124e24ac289878b0b4e174c96789308f17175c2ec89230f5624d438c91b91262198c3c548dda1a621d441787078e0e234600f81d10bb2169c2e98741071a0bea461c875105e21cc3aa88b58f8e4f74ac4489d817220f405b80a9113922ce41e8323017202dc0548597113b081c383483d907a007a194c6eb0a1d0c8e1948323068a016c02c94dd11610c8e194832307b24d5a1f4c3e905f91ba617e8715215d18d696985d08c5f0bf438a854286530c8c2a483230172007c1ec92d322ae0ccc45880b70176174400f8741071a1c1a191c0a9017202dc1918329040e007c19980b9015202ec02e80590c6a1ce414590270c361a1c3174635817202a400f80bb123e0cc416a87390c5f1ab446e432981720ca438480bb0152017c02d80590c6a38b445c88a711521d5c1dc844b088e1344910850f2a0a547c45545d580720322194c3292619174e02f805b1e610ca600f906b0651138605d80210d421ab423343298b4e0c8c05c801f003a0ca4199805b00be158438a9373003e017402c87392b4618bc44e9027072a186c39d8c608653241438480b70152081c194835f09c224fc44744e18ba622cc38e90d309c221ac51487c903ae230c46b82df237204f418545d38ba622fa194c01f0e7e1abc1cc82c10dd20ca445996030baa22fa459c8eb0dcf0d644b445d58e3a580c7d888e6865322e444c897d116d007605b801d120a05e4486801e864702e4384801f0baa0744191832926c23ecc45a894486530c8c00f80b9017602dc194836f0dce26142e846e79f66007a194c3230baa074405c87090652434c43a882f003e0dbc7794329803e07444ed836f120a1b9c3a089fd296a169c0b193328647007c2ea88b306520c8c49c89448dcf1b9c44e82fe8dcf017402c90271c821ce430d8a20865322cc05c870913b6007c2ea81f303a202ec05b805f00b200741c8838d0652241439f874113fa45e435785a70a323efc2ec8451105220b4401875510de0ee439c81a3142611243738a35103e56244e54329917227b4479832909e922ce00f85d503a202e4459838d0e121d0445ac5a7132522ce17f805d00b2529444ec28b0e71175600f85d5107b0ccc1a245d58e721c1c35588b08aeb017402c8575028239322bac05d00b63d642ea8f5486c70b7c1218363061102e605c86870a021a9c97485748e17481c3ff45758b362682270c8d106b2253a05cc01f01720c9c9aa80b989c202e445f801f03f6016c02c857511f2388444c4575803e138405c88bf0b3a15d490f94cc8aeb138405c88bf07f6007c0fd805d00b215d41608399053a19ac3f5805f00ba1cec75d86528aeb007c0fd859d0e7215d4146929e8aeb017402c8e35003e016c02c833329f2226205cc57509c2060400f80b901520d6448d82e71f662cec89345758aea007c19184e12292174e1ac891a8aeb0c9c00f44e1803e20f4199883d0aea138474388b7117222a4869871d10da21cc43587550f92252c2dc88ab0a3e1c2c357889d11661cfc00f835f06de174a44ec01f00be0174329873f0be20dbcadc889c8e17434c43587c910e620d443688170e3a3a1c454870b1ce622d474290e11149) (ReplayFast.packedGroup 6 0x16f493a84c31d6922c62ca8d7719f6359c6b68b4b1ad622ae0ec88a9a7da384c41547d191561f442ce88a88fa31f44455c89d19f51f463e888a99aee33ec6b38d6d115235643568d77115220546ac48a99aea229e26f93d9179922960009456914707a4a9e80c28fa335dc67d8d670fa222761ad8b4a8fa31f448828d588fa302e438d851713620b9c39c87d110322104abf86a11ae622746b585b90229227674290dd0b4e058c1aa873d04d6144a3c5d09f08ce159401581308b1716e495794670b1518ce00086a50d823a6c71c86332baa09cc42391432ba502e605c878b1931226633794df0c0e225688a8652911f0d5c1ac8b348c67000406080af017e574a05cc0b92bf218ca342c315247918ce319832f0d092226940858a90df0d5c67f483d8002028497784a7103e38fc0d1483b84d60b0450a48158a2e1c6c05089950e4d1a1664c8685102915d64d885d70ae9209e00095af1e0d205664c835719f635646bb8d751362175c61a871d102a35b44618726902b32641ab8cfb017216e464c83590fd62d2a3f8c82910aa22d23f6c6a5228d1f8e17295aa8f7716a441347ab8002412c16a86a50d821bf427f84ed29ce560a3c5c35916951dde13e8f13056e1cfa228c0a1103e068c228927c8e5f16a43848f0122b220040c394268e13062cadf93888dcf16fc3de40b981723264342c35921ce2d2a2f5c6ad01420a5a05ccd591abe17ac05c86330dce35ac64c8d730a32115438485a70e5e17cc3428f65153230d2397c3350e5d1c269a491ed1ae230d4342c5f30d091b9e360869b1d36560c39e837506e6279c8e986e70b4a130419a85888dcf0004a9c91831fd11a1616f8721107649ac420917e849349341248a088bd717ac6ac467da2ee1b1430386e7038917ae05c8c990c6635ac6af8d770a321c246b984550bd635c436293490f4a169c61a856d0d0a20622f5c5191aee17cc38c867d0d5e1e942f58c348cfb11547b2867d0b4e21048f6883b05be30d2384c6c12b4a1c243039349038a45dc88990f706e600b48e447099ae2569461a869b0cde2f34a888707848a40ea373d0f709ea0c6235dc0010d361b0437c82131d361cf491c95828c6732641ab8cfa89c313d438b40b989c202e46498357065e33c22c4c0012b7a0dd4a7584eb2bd902e605c84e119324d946af8d73000235ac22a8d7513620d5c1ac8cfb16960cd42eb95bd186a0dd41b985891ae218ccad7899e8c6735d42848d6d09be41f22c4c5f30e421622270c4e11ab117aeadc8a068baf000473445d385be3f822c4c6b10a3228943f88841068220ea270cd5f017232646b58d7306ae138467d4575a1a630d2270cd751aee00044d88e69186a1c749ea8001136239a461a871d06b22d2c22a851902c60d0c2708d6d09be48a439385a710da4aac39e45138d5e438a270c59d03f6067a22fc0010e7a56bc3a086af057e3f8c4f540b989c213d4ae880b908be19cc3dd90f72ba113d6a3d857f24a513864f3873709c202e44f3873708be138630386cf29be1cfc25dd0f70631117e6ac89e7193235c46ba8d7706b22d2c2ce8d6d1186458a224c5bd282a21ea201c2f5025259121fec59508be5594a77858a86c316441b043b38ce2188a1d4c00123990d8600085b91d165054aeb43458b8a58f2194c6cf137909b6abf81148493183488942138d36282a107d3c32b11082e50291f482bf09d42d180a102be0ea41d9928a82bf0004a63834d0345045600087e31f5209d41b240bba996069205cc66d0e5902a61a6817a80bf00ec109808d237e09b202ec38f0eed016e00086a701420a5c46782cf05ae168c97781a30c9613b44ab845908ae016c95e84a080b700a413a94ca80b303a473d404fa93a04ca00fce671c29000600f8001066a1cc400040138be618ca000c001107a2254009801f00b601642c494dc804308ec3559144803b0ccc99b40138002526400e80011232004c00f804f00ba0c9c19988ef112a434c4368875100620bc38484d100be016422583b90042016c02c853d0bba0744904405d8002016c02c834529ba2252027c70909a2016c02c843d009e083c02e889502be0744765405d8e12016c02c8ef71d95013e384801f064e02e43938875105e013c2a889032a0a175c10588fe809f007c19380b90e4e21d4417886d10061c24199889500b6016447e804f11fe4d742ee92ed028638aa00ec0011232007c00984d101520074211850100ba245444a896f064e02e439388730eaa1b7c357890706c2045443d935c815352640548e8711fd02a602f805921b221b4401844b077244ac010c0bb11f9004e02f8059003a1134010801d000202a4009890703c2092439b859d01465222191c4551fa5092602f80590e721864223420fa6aa02e2010c83d00020074010805f00b2111c05d88fd0772013c3ab88fe809f013c47e40bb87b2241a027c04f0a322414481404f809e1c2205cc71d11dd013e48288f30e5623bc44a890310da1c748dc81091006205c45e8539009e169c2b69389145244bc0b181d108e2067c2d188fa809f174c96789068043000448c401da932000600e9047003a008400088f31242013c4d390d310da200c05d8709041e38742ce80b8841f4c449fb89a913564a0c2c884e10e7102ee010801d000223cc49090d310ea20bc00082490e0e26a2027c0210002)) (q (ReplayFast.packedGroup 6 0x149c11c87d0911f2c7c4478c7e93931b3c3a249c7837e04da4e0c0af017e08124dec28d034926ee2e680c288eb11d44dd847308e23b3a4ddd07108ee3b4200fc01f1c3211c423b8e1688eb3b4c83e847520e526e62e08840935f40e48bc89878b821d0224dc49b229d14962e695ac8937168439c85250a5202ec24d9298817702ec0d148458b424b4c2a185490a52149c1f58845009202ea4bed039202245e20f4c949018607a48f0858e922316844a4914f25321c5429488af13120bf2473c5a10142068c0b789492afe4af4119897c919b168431792990e9622c602592e2914b0df4a0e4845a77e0faa420c6d90e891f46119802e837352cc9ca4127837203cc09346dd838e4d6a364c0b904f7453c38a827b05f90d4e4d7873c84f73e8c2d090e7047208cc9f889b6817302e413d93c7017209ec1a987d1017209ec4208353817209ec364833304f602e436e8fb30b4e0d4ca228d5d1aca2a9cb01872b169221d4873882f10891b7613d80b92b3e1b72422cd5d1ac609ec05c8d55267a1f1a1a9c0b904f60d4c42287d18fa20dbc8bb87832b3e19bc45281bd0ffd22961b782d50732081c075906e908b02e413d835310830dbc8bb866f0d4e1ffc87a906e8fa30b543e04779aa3a1de23e0c36f26560e6494a81e7103a1cfa1a9c0b904f6567c1a946e386de50447d943538fa21b8c05c827b06de4cac87388411f661cfc80885cd0b8a50ec061836f05ce1e0c7dc817910261f04014802b0e2e0d4c93f8610908302e413d87d121ce0dbc99585d711c61e0ca598673043e3e3484d903b060a30ec5848a732bb230ca3e8c7d10172567c13d47d18fa21b8c05c827b0dba3ecc2e285a511c6201648887388fa302e413d836f0fa20ccc4c347d18dc602e413d836f1aee1b747d988690b4e35d46b68d591ad6137c28c9229225e115438c8d73272e35c236ec0b904f60dbc99585d70db91b8e13d80b9288a0dbc99585d7003a1b763c194b31ace30d4556811d0ce63e322c7c59d114909ee6af8cfb11622334371858f04f61b72341c3af0ed109ee6b6889d2a3a02e44348d6b0a32455455681dd179a35644518abb2882030c353827b108e02544c68d7326ca0a546b884550be609ac99a8fbf0d06169c4208845214e20144178c350246177412284771d851b76466858f0dc602e46b686dd169607643e846dd979a359c05c88a3288245544738aad026e30d408e913d1ae209648b6400180021b724dbc0011db5192e000864a93670004a7543d580020f521b2c00106c90e1600083848d93000436449af80025052298c0010a610e8e00083a2935b000499449ab80025882267c001099d12de00084b693530004ade49a780024b624d2c001138d268600089ea89a70004269499f800250ca4cec0011f8d264e0009006931b000471b477980021de24c4c00125f526160009558930300047ff43ff80020ffa4bec0012ac125be000953a92d30004a0d4965800254ba4b0c0011ebd256e0008f0692ab0004a5f49518002541a4a7c00126cd252e000904089d7000427549458002539a49fc00129e90b1e00082c692730004a4f481d8002207249ac001298d24ce00094c4926300047f9492b800252c2494c0011e1d249e00093da9247000491f49218002522a48fc00120b10bc600082f092370004a2949198002523a48ac001133d13a600084e8921b0004a1a42f380020bca483c001249124160008a2289bb000426e4903800224ca47fc001211923f600093129117000444548478002211a47dc001254907a600081e891f300048f142d180020b42479c00121d123be00090ea8187000406148eb8002436a017c001005d237600090d09173000486a458f8b1e22c6873889c8b1f233445886e3017222e40008abb05ce5104a8e86a70d0e16942e2852b26364d243a0871706f64c4c6c388470b1e0d3414a866f2a3522e600088b1017221a46b585191ab235dc371951d15765104173816b01861a9c343957f108e025445c8f6d1ae6115446e8ff3245a067461a816320ba434a46ecbcd155a01d483f90331cee0ce418b92168fa71b043e982790e2649341aa93f90e7922c637188dd0d4a233487288b10e71239e1bb90a71d1a507c39f48dd919a1b8c6bb8d6d1ace356444e8e1310322374556871b0a2e1a1c9168597186a35ac9c785a90ada11c489748dd83ba57648db8b4b0b521a1c2cb8d6a91af20fc41c48cd919a33ea0ffc00103fd234e360827904921cf2468c37724b92336466889c83ff16f492e887b06f6207428381fe919f0004173951d0b7a4974a20837b28a607fc98948cd87ea1b8e3718d5e918720bca4048bf83ea167439c92bd051f0a3c94f48bda2924af4143925b06711b8e3718cfa914f0b0c3a448a385ce20b61bd8f910e811f468aa8b4b041257cc556444980021122371c89d0fa2228c37144e18c1a4f2213dc0012afe2aec17386a104f24a9c13d816f0752138434b46e38172439c6ba8d6d1ab2137c8aa8aad03ba520441688330eaa1f945e682c30dc5228e00080b905ce05ac9f98abb0b3a229c2df88a2914f000405c8abb0b3a505439e47d199f622743e885a30b3a229a45cc0012afe0b9c13c92a724b606640b7958b22920ea411993c9298a0ce23e8d0e70fa2229a45bc3a90fa5229e6bb8d7519f635b44538d588fa344143e888b390f6) (q (ReplayFast.packedGroup 6 0x3e3409b800f037e3cec740814320012f36a258137037e2f3235cc35b06ae2c12125c5f30d72092a41dd2a91076023a7c4cadb1ba657d46704f859c623f927c0c6af06be50ba7bfcab51b0a4ef46c54f65968a07745bf4ea194562694ab687132ac538c67b290611c6234ea5becd470026349a4d0ce8b1341276e2ff8b7c916f1a944ed4759957622da136cea104d91c6638c87589ef34674a2a490581022412178c2f10dd33e8c3744e679f46399a710cfa31c4102a60e380a89c77165c9634d678b4218ba219c43312a91e763ce895488b7165422d431f85ca0c7a301c0eb24bd0d2601593ae8103180c6b3407d80fa020218dc3491c7503f618d80fc812f025c8b249658e2a25927b9c0d123313dbe0e3932c9edb4764aa14045808a557a17ac2f52ad13afe9958ebe800f097c00349a79196269a4d2c8cb1349253e995894e80271c7c009492992520bfa7b2cb3f149607745bc4c85a9e604d23aec75d145e32127b1cf6306b630361ab8a3a960f30341ac8b069ec728f41ac8a7c967b2cf41ac8c86990b1d7464242f19f460bc275bc3571a15254e4af8c191986254c75b845e99030f049d481231b852cde65c83571a392c865908c8106b22cda7accf59191a0d645a14f5f99760d5c68f4f5986b60d5c5974b2186b60d5c5904f55969e0d6c6814845a4ba16f443e81cb21491d9e2ca852b0b8a21143b34f4daac64fc204ec40f0a46517a026c09d00993d0e6a3835b170d29ce2698a729e7b04fc7c64f399caa267a483cabb120d0cb604b832c9e671c549ef904f123d254e65f8a8712a6145c08e93e308bd3af62cb8ebc9e630dec1bc88fc9d7b103c2958ebc957f367c08e8abe896312c46894f23ac361d0278cc3db1e1f23743a54f07889658442224ea98e7e17344a249e59d520d6c77f45d98772279208ac59726e24b1c0e8809b0bb2169c08a47e78fce2cac1ad8c889dff349c9768d189dfb3c046e14ef79a160d6c5a94ef196f20d6c69d47e786ae0d6459f416dab5e16e43f3858b02da5672775c2371c8d3b9eac0939f273538de0fa8e369dbb022c23f4e378b3a4d0a374c6e9215e08fc71b49a18b7256bc39e86d713413b6e75292749da704d4294874a9da3103c72482fa972f1c745cb4ecf8b7a49741c685ec831b063423e4ecb84063b0ea0e80c28e8f17ec2fc87469d7b17148cd92e49d4b13bc75285709d6f169c7424eb384020582758d1e507313abe2778503128a209c2e0941d11d53aa65ae92ed16d13a9e26094e08ae349742b8887a9d4b140c207925d0b7a21ec901856298b31c6c38e8c58846b103c11a85ff27425602034c29f00d139b61738e6c9d3f072c3a04e9d8b9e1cf2746c71d0e3231aa744cccf0b52330a049c23901260a62743c44d089e10241f74e7d8be62e0a619c6a718664b42736c84704fe54d26e7c23b1cda0bf2569cdcf023a2b4a486d51d0ef202ac0fb890c9cf74c1456494e9234d39d67448ea91d6e3e5a2e3c5c70b8a5672739c37b202139be10c8e4698ab1c6462a4e6d8e260ba417589032599161e29592e50b0e4a3484f85629cd354ac17d4e6791ee0bec72ec3db0792247a72dc5c70a5618b48f74e4d805614b4a2f4e498e2a542a71fc1cf0396158a37fce3f23d1194627886ff07160b4411086509c8f0ba417e4e41a76222e271fc129133d315638d871d18a935c62c88d709c7330cc1494419a522106406082529c6f08dc46e4e2987ca0f440174e218b423876a61862f0a8614a44794e1981c20a5270bc0e1220d38564d7816d0b725672709c6a9228d361e29788f29aeb07f44864d73938217b26b8c7110b7254b4aeb4d6daa92498c39e4d67879e18826b1c6d108c90bb61bb925b266a0bb26afc4eb29c935761d292909ab30c543a04d5580da05621bec37d287d32662e2928e99271aaca444c7f815a03042874bcb88ea2f2a630c5f3103530d60e88dda87b30f6494c44cd899a424a619d10705292f3672f8f2502863f92493c8f30c06249a25bc93d20de12dcabd4b7d8c065572276c4ff09da030a4c3c37f130d2cee029844a966b47147004b1fa26a5232584c8470e012ab66e992ed1b652a6629185648b8f14ac2e34a7391ba1c5a51ac52d2c7d28c61bf837d09e128be1ad8b2489e313c428280c2945b0ee48954a239262030c42395e0944303ec3c14a1b8a3602e2509c8af131128462cf88dd07c21522505c017013658da503c6a7012608e414b46478e22191c2b24a058e6e1bea328c6c7081a19424ffc3af08950bb617689ff06a12806176927306ee27fe07d832493fb0ddc74649fb8daa030a4fccf4309a527c6296899e93db3a0499f8f33237a41a214dc29b210527ae0eb9480916f0b9cabf92a702de22da27dc6a509f519de09e91b888f719dc23d4845a966157a326c21f0c99126e24d884493d3166ca5b49e58b46114244ac59d03ea4a7c0cf804102fe05623eec8950fb9272e9a489cb22ed278e2e8959c93bf1b04ac1873d039e0e0415b824893b70b648a149d5809623724d8d3492b1a402a44ec5990d0d20160b2880e8173227419780b88d933e8439f457591c6166440240b99aee1b245a589b1113a02e42ba886d107e0d6464c836f05ce238cab1826b04f209d46b988dd0e7e508438b489d99f61b2444e49d18e2a4b9a4e7c59316f9272e0e792b307010fa62a383e90a52) (ReplayFast.packedGroup 6 0x34c16446b5a57a1d92359c72710da205c96983d30d6516d60c885dc8adf4bb40c894808aab2bbc5a29403168111ee04088f31209115e2ce845183ea11421ecc5331e3208cc382416d87b2167405281f502da114647281a5033e4bd4a8b416d8e3a1c9c436881707b202940fa845102da4bbc2aa416d87b2167405281f50e3a1c9c4368457033e21cc41a92b110220f646938163102e167428b8d471786342ca0190dd1a8605b46994457814a0f6438e872710da205c68c84518b3a07d48a792d30a2a06940cf929902c634cc86e856f1a16169c249901c87b30f6438e80a50e4e21b4401881708f623dc2da8d171a4a33e49d48d090b46145c4f7912b0772168c9778451094e207c0f88d3108ae14422dac8f708f61c741ec872710ea20bc43587c910e61d540c080a5027616d448385a30d5227bc05090230e1a145c9ac898319ea34b426a86b4920f029409d871d07b21c9c439875510ea20bc23d88f70b6a21b43fd890719ea341426c949327260f040e88d2308fe165ca1b49078e4e21d441788730eaa21b44018181225614842d485af26ee165c4f785eb275225dc4b98d0f0d6b404c27186e50d6a17743cdc0d506b916d60c08d1312fe25ec67985b51a06168c4f7879b1a3d16d6679897b12fe060426c949323ba54142d885af1a2a165c4f78d1f2b1216d437248f788f62396465823b2ae24b3c38982e9120655b223dc47b1a7515564018d191a4e33ec9d48d0a88f70f642aa847a8fb30284811455581421ab468c8d270a2e408a23dc71d07b21c9c43a882f10e61d5443688030ff60604052813b1a3226446938d0b0a4244ac28b83c30b6216a46998597022a1a1c6448d472b72520426f9589019211ea1ecce210e3a1c9c436881725a60f642aa8d3a87b34fec1ec86b39a1634ec69389631a65155605285a10aaa27bc35983df0dd11ace38e872710ea20bc439875510da1fec0c0813b0bd61acc4bb8d0512e6343c3cdc4d509c645d436f86e50bba16c42da46b38b42524c9e081d1034a022c23f83b90dd117ae4b6897119fe33c49e094812b121f1c37281af26d216d635a91908aab1c743938875105e168405c8d272bee351c27191750bba54142d381d11a6606942a891a911c9128e72a8e4888bf500c69443f79e660bea052c7252b9a0fdc1ab80a50e4a0ce48a48ce287ef0294392833904da35121ebc35b1629029639295cd07ae0294392833906ae452460c43d7814a1c94ae68c2883ab07547b2435d8bba44bc0d7879a814b0d7405243a7882a517a1aec725067209b611d82fe80b301642f542358cb208d2052c725067202941fb414f86b62bea052d0e707ae3efc136835d014a16740a7871d0e4e21ac40688730eaa20d4436881706ae272c5d8895f194e4f64a0184db19c202e41d38edb12a50f5e1ae814f0e4a0ce4359426d86ba053c38e872710d61f24392833904da02942ce814f0e4a0ce417f8e67262e563c33985550b690d76052814f0e3a1c9c43988351a8e2f0ca01835d1a850e9e2dc845e86bb264454d871d0e4e21cc3aa87250672117c2de94752896349a052c725067202941048f8483730a5c8178298814b053c38e872710d61f2443988350e4a0ce405281b904da299c56f8ad1157a1f649ec940309c6168c05086ad09a22b6c1ab80b9132a128c2538a8b0a2a0e9c1eb94bd120d09b67d182ff11ee399c11c914905f619cc5458e55086e299c4568ada8373053c392833928b61c940a781b906ba029438e872706721f642d181a104da4f6426884a7078e0f5c49c426d8d5a028443a882f1b6e37e44ca95770a320d5c2d38ded04da33923ecc72506721acc9ec83570e4a0ce43ec9149194d1f66392833909be452466b476f9afa137c6d646b386ae45246724677993e137c65941b98672168417f8e672b1e06e433985b59cc23dac09f8f2686bb02940a7871d0e4e21d44178c0517f60774a4083570bba2f5c5d884d10b46028495e957f297a129c4ab82331255029654d87250672053ca2d814f0e4a0ce4733871d178606043938873106a351c69d8d192806350c1ae80a51a150d7669d80a10d5a265428c85171a663af469340a59316263c38e872710ea20bc43587c910e61d54ac487c729021abc35a86b30b4e06bc0ed876f014a0d743ec82df0e8a0d7c4ee830b0cee16d2792c1091e493f8e2f9824507f218da0a7c14f0e4a57327eec2df2b913e261ab8a56829f053c7c44fcba2fa087c95b4fa98b221a1a7c4c72506720fde8a487e6829f0fd438e87250e4e21ac3e48fa91f7e52440a7823906720bec7c4808507ed3e2639289392112392420384150cdd0fde04180b101663aac1fb819c93970d5c65a414f8e4a0ce4343859713963e243cc9025048a299c0a78bec9f8f129c49589569f7f1c949eb4fa98e4a0ce438e872710da200cafb914919120b7c68c89911f5208e449c802b1f7e14b434385971a66146409195b91fc20ee42f88d43246e40f48a64fbf9536349c09a944a9f531c94a484fa58cba42227d0c6a7015a0b5c5e6d0c10525053e392833928962f3497a814f24ed3e6e68b8d1f1a364eec6794f979b22023c6ca4f938b3a11227c8c6b12b11101e7248407123d26ee2e789ba8607145c38e83029f1f1aaca4d4b61823a3e2a430c35b16c1155609b92f510c10c0e2f98fe107f218dc18185549f17)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1c9c43683571006139c0f084d689cf08ec12192bd145d135e355823b0e3a1c9c439883510c20d6c7aa8af327b2500c26d8b5f2c3e2d22134c16d01ae08ec033824b093a42d438e872710da08ec401879d048616c206bc05921c2019c02c824b0e3a05b4393886d1006035c1ad82691dee2da489587e7170e1c743938873106a053c16193d928064af423b8471170656bc1b084691dca0a24831426982da019c12585d881af17643f38fa90d4e1c74393886d107e200c17380d702c60d54135835b05ce4af42a78b5316d22dcc9d490e316961abc45040d78e3a1c9c436881706b62d4c9c08b7280cf016405281f50b3a067c94f80670b3a487c17e82eb1c29019e05288bf00b3092c0b680a501ae01643ae8066848708ec4a940678fce04ec2ca92bd04521c742ec872710e620d43da886d10060d6c4f28ef11e86053c46f8b6911b606341619403238244ac28b84e309ae139c1348243007e4a74033875b0ed517661ad8b5c8b2b4af4114871d0e4e21cc3da886d10060d6c4f28ef1029e2da45ae912b0d0e16545b98937092e22a4a828425070e214413443e38d520f3e17e871305d60ba431383cf07c600ba02cc16d0496035c38e872710ea20bc436881710064bbc05083570bb2187c11d8c9300b6016230fc6ad196a335c40a8cc28bb302842d182e72afe4af496494bd259e08cc7e384d125de07442ee8dad1b9a379428b85d92255035e12580d70c3e1d7638e872710da200c960823b0eca254c3ae474f89be4f6230fc0a501ae092c38e816d0476239435592cf257a0bfc7c783570e260ba431383b9073a1c9c43688030c3e31d40c68cc922563d7a30fccb3225633021cec6ab0e26189c7d084a105c254a43e1829302b21bb4927873e81af035c3f380d704961c740b6839d1dee127e778845f1e850e763538abb0e3a1c9c43988350f6a21b4401835b1dee3bc40a78b5d16d24ea495e8b4b0452589c5c185f3219a5004160913f1d9907c62d2868681af1c740b6872710da205c1ab80d703e2335c6538cc3199e3a2474242e19e260c6c39f41f181ae05b41ab871d0b2e335c653868708be339206bc0a50302092c38e816d0e4e21ac3e4813b0e4a2aec173957f257a45247e58233076a258c17080d702c61e0c1aa835f050a06740f88e2702aa23fc1ce83e70a1219cc440439d884651f433582e3870a103424f42e18e6e2aec173957f04660ed409d816b05c21e0c1aa854f06f20a140ce81f112dd0b860c0871d0e4e21b440b880302c605bc30f802f073a0b8c6d28d8b05c23204b1380b885c724dc6ce93811b090b8638e872710da200c6d289f31b8627d46f4851725da44ac2f98fe1007e23dc17182e10e9d258e55d82e72afe4af411983b502da1c74125868701ae058c0d1895f850a0d5206bc72710da205c30f80d7031a137c6c291c71b150ed61a483650fbe0f541da802e8c3f36b46c693811bc9092e125861f11c31664882461f91c216642a487050c3e1ce2470c74b0e2a16642a488cd11c20f647a648e191c22aec1ac895e919b3e8c1ec88cc92230f7c11b823f136d092e2da824a91cf23742a1424b82da239c488859f07a61c741ad8b7916961a1c1258b869223239c0b6835b0e3a1c9c436881725a62da45a98ef112c62dca473c91109370f4c473849a92232444294cfa32532453c6b383c9009614a4483c905005d1e7638e872710e620d41ad8b5f15e61e7448348f790061c7428b92ed10c60b8c087479d96b22d7c1fc8b4888bf137c0c6424b89c6063676693cc82db05b4125818d0f3a16d4472871d0e4e08ec355845f0bfe189c1dc88f70eae16c247bc7650d5608ec2ff862705ce55fc0f0927088bf21cc41a88f71a5a117c5df49578476232c9ab82f907960f7448f492b8cb210ba3cec92b0496063424e879d0e3a1c9c7d484b111ee34a47f082dd259d23de11d8873106a21b4401871d11ee254e89583b91d4124ae0c686a325d2092a483c5f32be106360c6816d167e1c74393886d0496438468c8d2710064bb428a83611a65145640b8d0b03164e02258d44909610636125816d0b32150c2a492d30e3a0ee429385150e4e21b44c88b3f1a6606341f08a11120b08cc48c418d902e1fec6858455031a4372125c16d04962414960875c920b092c0b6871d0b6a08ec393886d10064b3c95e87130eca28b4ab648f799e6346c7f18bbc8b6b269c4658e1c86073a8496794c307ca247a125c71d02da092c47b8b3f0e4e21b46938875105e200c18180b91a8e34ec77f84e30b690c0e0b688f704961c7459f872710d62034439883510da200c69d8cfb1dfe34640c88303236e4e446a148f78e3a092c0b688119a4e204439286730172349c3938875105e21cc41a886d102e34ec4c88b3f16fa1f9c6a395e31a860b9c95e957f1f9645d469993a70b4e164c2a890ad09b920463938875105e21b440b8d3b167e578cac88d3284972394125449d9196373a125c16d0496127469345b1a57a1d7224ec71d0d662cfc3938875105e21b440b88031a8e34ec4c88eff0fce578c0c8957f1a664af48db85dd290208cc2d384d11a161ab42ca849d215a00ba125c16d04950b26b138d428497349c38e86b3167e1c9c43a882f10e620d43da886d10061b6c69d898f13163bfc3f38191257a46dc2ee8bc3045216c42d793911a86092c122826504c6) (ReplayFast.packedGroup 6 0x77c38e872710da547c69d81711a6508d6a8f951d05ce39cca208f7b018613b404c824e82e3200c7808b3f132220fc38487e70b4e05c49a4940483bf3e7468c4171aa3a39cca20823480b7168c4a4805b04760f8a02dc06722a2016c38e806725de07448a88d191a8e20ec3938875105e34ec1348d430bba3b5427180b880b74bbc0e8871d00b608ec11982390142077c393817110ea3f1c41784d10bba34ea06ac72710ea20bc439875509c613549e686df0bba035415181911192231c1ae42b98b8a14ac2e1855f1daa045c185835f0e8a55cc36c82b9142909a63568d3b036a34ca11ac6a5108e25bc27686fd01321abc9d2829483bf1a9469d8d331a3206d628c87d881371964773403980b2029401c8725036a08d404d81df0e3a1c9c1ab88730eaa0d6c23e92c1166108d638e81b50e4e21cc02c803903be09a43aa887b0d5e07b67a186e10586053a0efc059014a00e42de8235016207b428081de846b16f4467959c83bf54e4a23925d0b7a07fc90888452a8e38fa04dc23b11961aac0fa957107ea3e3c95e82fd253e239433888950e2a026c9bd8f390b6e15720dac1b500b200e438e8269078608ec11a847908d61c9c436887310061d540ef847d84761aac43d925d0d5e1b84160829306364b3a23cc3c30476232c13481b500b200e4052912d03fe4974422887d0942558c05580a2846b0f0c4658059014a00e411a8957093a16f475285710bda0544205446b8b2216dc95e8586878709a40da803900b21c74393886d070e346459f83c31a650e767fb8562870f4a0c2db852b213e1572134c0a500b238dc01c41df9a3e33fc687938d1a6d06d601c882100b1063613a816d8c222582046c59713dd00e60b690d310da1fec38e818d00720d5c11d835b036a023495e8b20811b0d6c11d845f011a4af464741b5a57a2ca2046c23b0b6a44b424e92c10aaa2c8a01cc18d00b205b4869886d0e3a02941ad808d1dee127c3f3835b21a621d4417886d10061fec09d8039036a07c201cc35b00723bc20dac52b2afe0b9c55d8afb0dfe434c439883504d22e0a01ccb5d16961364a4983c108fe077c01c853c811b1fec052813b25a64afc1dc846b1dee3bc45b9845508f242f423e84d9109e2d2c2208e76807314e401c808d0a3a46aa0c6c05902da434c43688030e3a02948a881b504760b2447292cf06ae0bfc7c792bd0e260ba4ab683b9073a0e1c0918c9519a633340c684db19450e1e7af8677031a32ca0dac0a500b245440b690d310da205c401871d02760d5c0da85b1070e271465382e72afe4af4119942b12650e1e1c38357030203d42ca88691bca2fd43a78dec8b63454409d85b117ae36541618f968b631c94335838706ae0604869886d102e200c38e80f50b2a4af47e5886920762fd41228de88b2b0d5c672854f88be335a1c3cbe11b6e1dbc9ec41b586ae434c43a882f10e620d43da886d10061c741c381b51b1a27145eb8ca705ce55fc95e8115045208cc6c58933024600ac4f8951d1ce651049a88d9109ce091486680b90c6e109476641b58302434c43a882f10da205c401813b01ea06d42a795f91bca333c4fb8d6b05ce55fc95e94930466074449982f513e1153e32e840f1f4a10dc17e8233047222e48f487170252253426941b5a2a21c94afc8bf5199e37a42a792bd048a0f9c05c866f1f960f0481640f58a323c04091938108aa15b401f80f5036a1e5a2a7cccf13ee54747398515a882139e2788a22870f45448698875105e21cc3da89cb13a635f46d68be105ce55fc95e8115045208cc7e58da51266115401589f11b660914866951d28820e1c4a189311f99135e30b871682db0294273816d0e3a1c9c4368875105e21cc3aa88030ff608ec02c87250a2a16542a785b102764af459e8c8f111e035ca4083c109ad16c62da823b1f361d942178f6d05ce55fc9384595a5822c822a7c5b5047644b42a792bd167a1556250888f0116529a2a7c23b0b6a1ad228ac71d0e4e21cc41a823b093a08d42aa8359257a2e8c6459403191d139e02c816d0e3a029409d818122a208ec17e88e5257a1c4c17487272ada21b4439887507721fe43aa882f0592200c3fd80c98192048c6838d3119ee035c26c8edd09410b2611d82fd0e2655b447282ff22a2165c64c85c5213e4b6ca6481a48193345c6818cf323ba1364a49843108fe06bc01880c884974904423950f0185035e2f593c101ad05b60b680590e3a0294393886d10e621d43fd8803106a20bc69d8b3f1a161f9c173957f049634641e18d33059233ec1e0949309af064429e42c985922f0a1e1c8030a2a3c02164c9910a5609a437f8d4284d317ccadd94008497342c96992bf1a660ee4235845508fa064c79a416d814a01648a881810e3a04ec393886d10ea1fec401882f1a763464685816d04d234cc125812284d3016438e872710e61d542cb86871a8e137cab78ed51a85092e052871d00b22f0c68591511a32262c4c7872710ea20bc43587c910e61d5443688171006060409d83c304d232241b1824b1a8e5624a4084df279a4da43cd424b99120b7c02c91511a32264435395f9049509a64c88181067604543eb8d330f024e049158f00849734cc28c8fe1059105b669d8cfb1a16136406bd49323ba0f0423f81af0baa14f2033c1f525dd01660338059049605b406b82690e3a)) (q (ReplayFast.packedGroup 6 0x77c284426985fe39a4144933a84cb4b54199945a846b035c1978ae7171e35e411a83271812018c1328e811a96563c03b8f3b1dde0bf405580e3250e1e9a132cc7b181235e45738e0d146619cc1328dbf04d237f42cc92e90c360c0a134c06309c6075c2ee882b0f1e1fdc0a58431023a0ee495f8de084cb018c0d78d990d52053486f8dfc835f136c0d74235a11208d413285990e7219cc30d861913a20be2132cb8f15ce3c946df423d990a512a11acd79171e2b9c7068dfd09c6075c8418fe503db44847db41b595fe0d645da414d89c6075c03181090bba21740a640d781ae354207ad5b52b11035e06b93d11a89035e96b8a9f01ae33f46a78b4301ea343426d8bc500c606bc68e915d10422f1454f945d1da63e348a084431f0d06be1e0810908621fd429e40f5a1c2035e96b8b43149e08241ac8c8d05ce2a7c67e9563178a01d40318e3c81933d2c96f8768811b261c2c8808d0b72575c44484c908ce162c0158176811b0ddcb18405b970e05946f640398072016c61694fd00cf016c01c811b011a016c01c806703be3102046c03900b631b2033c03900b6019c63c8c67185a137ca78406780b600e4a12803900b602348a88c4b18da019c61b83c1086631cc8b1886d1006048c62f80a590d2171a046c05b0072315c38d872710da200c0338c37011a312c9d49424811b016c01c8c5700ce30dc63394250e361c9c43a882f10e61fe426c91dd2a0a169c62f855126920ee48658c7280cf00e402d88e518d9016e01c806701ae016a033c0a5011a38dc03340a39f42028c250408d8072016c07a81af019206d4046818d8e3606320dad30f031a30920d7c05b00ce115c05240f58b6a016e02d90e100cd016e02d80670072029409d8c29187a0d6c1ab872b162a306443681f51006205c9b880f4811b0d6c587405b80ce00e447088cd046a2aec02d406780ce077c0338039011a319462381ed0d5a06d46148c5d06ae4b2460c408d80ce3e7424d81ae80cf1cac0338039011a309c1ab92c1182d02360338039011a035e96082348193308c1ad8b0c811b21b4401823d00ce00e405286ab04764af40468357182203541218c150592304a046c067007208ec05292cf0e2655b41dc82e9257a23940c08875105e21cc3aa87f910da200c3fd823d0276308461180c9011a035a11ec5b500cd08d635c8b0680cf019c01c81ed87ae30a20d7c03907ae4c3c359881080cf029401c8c2906ae04ec0338c192afe4af41198c1905ce2aec0c083b50e5621b44018817187a03d662380f518b9019e01c8c2922a257dc6298c65187a31bc38d845e80b3020c46c40398072016403381af06ae0d6c9608b2e835f019c01c805906b62e120c6c7290485019e033805900724b047ac405b8b320fa43a583d911621c1202cd0e700b60fec02c805b00720d5c67188bf0149016e0c686ab014a016c8a8803900b21c74393886d100606bc11d82c925820d5c06a8cd0835f4b0459b418d8072364c01c8df700b6029401c80590e3a063450b835708be338c703886905ce37ac9c783c102d6547428a80b8831b45446da405b831a016c02c80390e3a1c9c43688032582090c1ab8cc680b700e402d8d92822b1a9cb13405b8e3a016401c8df700b601640c680391bee1a9c38e872710ea20bc43987b510da200c50b8dd525da4ea405c96271c020d5c6718115257a300c6f58229048a24dc454885104c9063602c8039031a16d46d78d7f1b3e06bc6de84df27b22f920d7c43313de36ec2cb8da7092e0fe424e8d60831b00e46da80391b2657dc01c8df700b200e438e805b88be381a02cc03900b601642ce899b0891016601c80a500b2353c4cc899703021c7409d8d3d0e4e21cc43a8755105e053c68681df1a89053e26f958929021f1c3729369054606bc8c8405b807234ac02d8d3d07f6019e01c8d4480b700e402c8d4f1332266c4cb81810e3a029409d872710e621d43aa882f00ce343435685a30142016c68e849b12221af2033d48109be1f1cac481af0dca16bc151919080b300e402c90e71a19016638e803900b2454468e872710da200c6a2849d19fa27bc1e08597024634d202cc03900b234aa02dc5171329016638e80390e4e21b440195f71a3a090c6a2403980b2077c01c405980ce1f9c03380390d5a01640c6805b014a08d486f835b2afe0b9c55d871d0e4e21cc3aa8f431de207b40a786b117064f64a1584d109c6452405c840f1daa2dcc9c783b9120a111c0a983a2846b019c01c805900b63e742ec406780721ab402c818d0e3a016c393886b0f92029411a823d00ce0d5c6728cd7176206d43ec93d9199e1c3427182b9017108f605085a3157652f4173957f257a08cc01789891286207a11ac71d0e4e21dc3f280a122a2168c6db89d3107636cc9778be103a20b0c1ab8389279a32d41af84d1297a0b9cabf92b7094e057c26e418d8072077c0c6803921ce1f9a0c6c05900723e74abf82e715761a94a8e86871ce608d49178847078e1264b13818d0529016e01c805b03bf08ec35682fd03be1c4c8eb41df8476232c17e817192321c4c11e40d582460ee47e0405b80724384052805900723e740b88d1900b61c7409d872710da21cc40188351322351c69d87e705ce55fc5e194031a864af4a158233005e04a420183a31a6602e406a8f0082e3029402c803900b6) (q (ReplayFast.packedGroup 6 0x42f425f83612b560b7417382e11e76413409f822b0cf61cac3c2886d0e0616da248c53d01723a048548b390856430c91284bf004e1f8cad582f721c2555c4d495a701da45f4813446b87ce437c2cd849108d516de431944d158114f687083e688b7003c162851d1d0202e42e1905308b60ee4395886d100616da22dce8121522ce421590c30a12583c0f68f0b244a12fc91890010a223e340a095ab01c20b9c22d853c8b8702e42e1804b07ce0fb41d2851b0b8f123c88245c39d0242a459c842b218612fc16482f72b5516de17e8f3b05d604d47c693ef027e44ac56245b188564894861451d8a3a4af400787250ce2538c28e85ff1dd655b435585af8e721656a6d804909324a8ca909271015a2f322c3c1851f6a28fc52183c1148115d694d825f0aab40ac21390308a7b583c268817b07e606145229505148d147600787250935145605680bd040d13561998156858b0ccc16282fe895f2aec17383d4858b08ec257400581a20a7c16287c50ebe1eb400244af8666003ca719088894f13f405c449f897e58ca24ec63d2139126e11d867282af588c9a340fd85f603f40ab449787ce441424c8fae806700cc0188e9688fb394474186791ced11e602582fe88d7179c28d84cb2ab5119e1938abb1189117e3888e4088af56ac26585e6876f4214730842b20ed07be39e873f06ea07ba14dc32712324af44624269ab1e0bfa0f7c4cb0c6906beac794d9030f30e417e414d9672146c2848491248505267309085085241ea0a2c3b7123d04de97993210e79003e1348145065e003c6b48b4d1aca2ac40848137064e018c61d811d1df104de6b28ab11e4a2d32031c13728ea02ac05f81ef2aae17b2007c149028a0cbc0d78327030e18acad78361085a003c14d803d03c2018c7c58457023a053201ecae105723e32007c67303c211a4007806308ae00f40a6cb6f17e605346c4403d823a00f222bcb1d17420534622442da47a102ea3a8740807b3e0c20591411a9653641de84431d463ddc7be803d1f0d102e5ed845517f1018e5638ab9159e136c1e093a908aa1ff2007cac31b462fa46278d831b56018c08e84551f06003c73b41878ce2102c77581e104ae0d8414d842d20763e2c0c38c5b1bba09145f94187823a061c58e442d958e2b9455c8acf07f2136c1e0842c881719c45708f8b0573376408e8c7085372b0c6d18b61189d06be197826d28b505261978ae91722378c6e081092622202c3c981af064e05220d7cdc115d23c945c8414998fa302c08e80630291061e9888807106a004c61f8b9b029b018c0d74147904a20020a2c187064e0cd40a28d69169a35946b78ab11876075c98881092309051619a829b064e0ae40a283990582115c0a68335064e051c56c8b8117fe102c988810900c6202c3c98148828f138c74c814688af2d8c5618db103ae115a0a2c327066a0a6c0e88457029a117c56c8b8117fe102c988810900c645840a2445f89c6177441488032752117c5c481df16ad117e3979311159e2b847098ab888af2b0c6d88da3189e2fa42719408886721740a542b985361a141b782b9086605365638dd116de05345f9443388662e045298b1d1606138c08e8f872282110c7c5443388662b642058f0c886710cc0a68359177110ce1ac8a9285732d8c1ac8cbc8537302c6bd8dff15d22e446f18dc100c6075c08491872621061e15c829b030e0e5c07482070863070c3a0418785721cc41ba83711cd20e3c09b8fab1fca3da42198431030e2d32219cac71ba2075c5b744318816138c841823d2aea12fca69440b95b20474634429b872a0e6c828837306ea4484103823d01c6420c14d8e5f0e761b6484490870c5618fc31e84af294a4094b21907885731cc45748a371bc6175c642944b18f909a615c83331d9209a487e82fe87872e241ac8ce685734b54199959f0592420c15c8d6f1702283c66f8dff1b1e26a47348dfb1f56384c0b28de685730ae427184df0172077c6ad42c99d4e08f215cd59f066635ec5c88a3719de26a47348fab02ca37cc70582a31c26420c26c8d9a847b58cc7db839a846b194c18c917b0e2a0be20a3c8f50dc9035e06b8235006f0b241978b8f047a00dc1e18327028e52cc51992bf1cba449c15c4147971e148c2b0840f255a0ae201bc2c9065e0f0c193823d146600dc2058dfc806f0cbc6df82c9065e2b9c5c781d702120f0c11e8431022e051c78b8793071a20cc01b874088632e3c1ac8ced05ce3ecc89392ad102647a21e1d06b05920cbc519823d0786102e43d85bd24ba3a949fa83750bda14bc09883c7881624fa1e1c2c9065e0f1a1c4d5af1d5e17bcb25838d1d9508f6164832f15ce378451985d718f604745c783891b7e08f451985d70b3231ec391836106a637c42ba85a723fe0594676423d85920cbc5738b8f1bc228cc2eb8c7b071236fc1e1823c8713221c2d3838887c70acc36c423d95ce378451985d7047a31ea1ebd5af1d5e26a449f85ee878f2e3c73d82b887870b24197832718f62e3c1e18ced05ce238c41692bd0dc60a1c70843c395ce37f46f0880525a637c21d1c35f1d5a50021c4cfb305710d7639d831885934b541998b8f22920ae61ac8cec84cb312c5f282451b7508d606b8265046909a61998eb284cb0ccc96a8265171e0ae41008ec904d2007215ccd791c1a37f427190830547) (ReplayFast.packedGroup 6 0x18a252c4291dc10ef61de8ad709b62aca031c06305fd08ae33784b680c7018c00784a50456012c17d904b05d60ba448f873113020f440e2866f0803100451344a5a11208ac30e85d88937087cad88a0c88d74dec212d0a91d0210ac86142dd8e62516a031c2ff001e0b7444e8063047619b439a963a8637052405c42dd8466003c0be82dd05aa1a9c513957b03821454890820711f603ac14a92070df90b7603182390476003c33684b728aa02e428d85090d5a167c1e6934112710a8646e854480c708e4119800f02fa018c150904b0d4e289cabd88dd08024ba40e086a70a2a448410388fb01d60a5437e831b1f310a860318239046608ec00782a105ba1ab4a7b88dd0e96018c15082dd047208ec35683eb074a1424398867314350ef626c84e3156d0b7611c823b0e6219cc835914905f642ec21b829501063952150c00f05421cdc79f85468543003c974823904660a8411d87310ce60edc05c42a1801e14242cf84a5136d018e11982cd00c608ac83582fb04a61c4c6ae84368457003c79f854480c70b5411d85d8801f018c020800f09aa563c928400f80c6010400783830542563c13494d9077a01dc8298e47066a0bf4aa880ad0156038c07280e7017219cc1299287203208ac7779069030a2192150c4d500c508be6c78d9b1b8251c46ff422ba06240ac212903680c7003c031822b0542084a115c46b001e018c11782a105ba0cd411542dd8d360b72117c46b00c608bc7238a2705420e6434290530b86098495e8e2d0bd50a8616a8062845f018c007822f05420cd41c8822b8d824b8434d86fd01d643d41158321104619ba150c22f08d6018c007869b05ba018c00786ed04fe1cc415042dd872a070428e8f02845f018c00786c1001e018c117833505ba0e648cb823b0d36226216ec00f00c608bc19a86ed04fe0a8215ed1770cdd0a864258a0d0cdd08be34d839b0dda0bec13f87130d2508ae34d86bf038a0c8437e40638706018c82982dd1c8e0af474089ed203200d424d90010bba0e341c8909b20d20a84115904d043e40ec1178305138e3e322eec2bd2111126e16e82bd00c6391c82989ed1e76032c248c19114710af6007832f0ce6018caa8869d057a4b6c14c8063001e0cbc339955105fe1a741c5873929da1d0215ec00f065e19cc34e82bc85bb018c96542bda9be19c2031c2bd05ba12442ee914920d63f2c30282e712ce0e341c880628197126c7404063850a40ec7408f8d1e763bbc834909b00c6032c70f44918476124230fd1150c7a208a302c68514411776acf82bc89230af49e38672857b08ec24885dd06660b741c88327001e02e474090691e76018c2f5825f20761e6410f87af0c0e0af428a869913ae44541f38b388bd7295c1ac8a3885bb124400785dd064e0ccc17b823b01723a048008f3b00c6292c0c78eef008e0a142f582dd0d421a5a16ec607245e0b722f5d11523522ce22eec4912111176639886728b8746f4983839884c309849be8e4304be403a130d01f04c2402229ec38b0e7d0db67219017085240520aece2d0b0d003e0ae836d1c8e003c96886a724a214f434385c323a64af478945c38a3a43d42e1453d801e0db472392f906de1ffa1b6c15d2b1e0db21c7cb3901710db61c7836d02ba003c16a906f046608e4353853d0d0d17562db825f0cc916de78d813f1ead16be378851c871f0e3c1b6815d001e08ec11982390d4e0cbc33787390a7a474c31e85af05ee48bc84e80b88b5f0e548a485ae8a7b43d442180eb0a3a448428a8faf0a1606f413e94b51099147687a90fe871f0db40ae800f05b20e3c37986ed095f43c43a1436d82ba003c28e8467095e14f41cc8685232e38b41cc906f047608cc11c86a70d0e24f415f84c306da52a414a849521d90db6353838306da248c27680e10b6d170e24a93e0895f003c29e839902ba147419a846705ee465c3428e2d06d70e6411d8233047219bc2d7836b07320db411c82330476170c8e986c70c723e6447e84af21ae257c07745c387320db435383830aaa13b42dbc7bf07ce161a2d7c6a7017252a424b82950aaa165684e863d23a5155608890ec8a7b0b54007451d944e003a07ec33301fa0e5a25bc2dd0171100682584b68643120c302415d866605740abc15705fd07ae28e8e4a82bb0ccc17f833306420e6c0f5915f02b90c86199955322be452417d82eb064210041cb451da05610ac81b41418aaa392a06bce4b206210a481b400f8a3a003c0a080d704d2563c1de8077064e0bf495e8e47086e02b405780e504fa095c36c90692032413498c95452075147606b814104d2563ca6c833526de4dea26ac33309aa0bfa0a0c33305fe135406bc00f070611ac28e90531c8e14f474080d713da29ac5ce8bef1f16050403190428a7b147419786730d5619c42ff956d1c8e4af42d7451d801e11ac2488e8121120c9c79d806304762b7224dc0631e751246197849a88d70ccc8358161080307ac0aed4fb02b90c86200832088b745ec8be8394858b0e0c06b400f858a003c6a5958f00ee4af472380ad01ca09f414842dda1523a0459c842b1e16430a007c51d001e3bac22d82dd085e1aac19892ad0b29116e007851d0c4a0b7611d800e80c704fc7c5400f8a3a0b1422d80b90922414c0318f8d08d6003c162851d2032391c740838321522ce421591152186)))) (q (q (ReplayFast.packedGroup 6 0x1aa423383ce818f0c9c01a82fd06660cd406984671c920ba42378383053609840e18e5500920af43398eef1d0241a481d80c7106e0a7c8cf42bd8d4a1ce424787012a7e1bf20e1c33506660bf419382e90536098405c8383038619cc2128f3b1d0207b4b079001250e0a9c7de41c3866a0ccc069846705fa0c9c17580350d4a1ce40e183990a2a47f415e90a511f21c020e1d1ad0386429439d8a04877700ac1f642318ce617620e1c6a50cde02e40cd849d0df9066e27f8778831b063426c84e317b106365fe84db17a9034e17e82e905d60ccc1938035031a034c0cd8515224247f485281c311f6324a0cdc035064e0cd419982fd05d60e6438a838d235a15dc8528e2d04c2169c5378a5514ba299452d871d2715034e1f3819b05360e64130912123fa569c43c8e6b1e5e428c8488f772056034c09f83ba83370f9c38a8383071a54ac2bb8fb504c2569a0c6c327006a0bf41998e490e2a119c2a185450e6e39540248298821f1cdc3134035821e00d400782ff21fa0e6c0f98762821f00d400783332b1e01d403b8041257a005c0fb80e5019758dc1cc4035865e003c873800f0196033c11d800f0196033c01a8f8e819f0f7c1f394f7115e359c4ea8542806b066c01a80cb0ce6187417f4035801e066c33991cb0069019672b90650852417a01dc03b23e21db411840358196066c339800f09aa38843389129006a019400784d5064e04d423384c480cb2ac4553818d155100d600784d5064e066c3398e21019644a409a86192886142430e8181006a38b41c887c3192500d61c183bd1cf23e1c80b8f37006a03cc087877d0efe1e7c3b080cf00ca3fec1c89064819741ac1f2800f2396003c1f2848709aa14f40cd8401111a032a200c50908021faa29ec425167210bc78544d5866607cc0b0448787ca121c19844c59c5a079c1c681f7283a27ec39f448783360f9439b823b26f51066a0795aa87cb0f94873800e87cb003c0cd83e50fd62234200c4c10a1a0384a6643e5833614242ec819b0ce50f7e2d085a307cd066e0cd800f07be27bc2008d6707ca150a200c9ef033646841f343df8336003c39b85a10b2e168c9bc83e704760b5496894af0f824b14497827c8337066c34340fd83e603f20cdc19b035f08ec0d741ef832e38b20d7c7371f81066e0cd8401035e066e0f7819b001e168c8af82fb08b61c4c398866f01723b8c37586f707be194c1cd84132a6507be19a866f03de0c862ca80b883df003c2d1859d0dee1bac19a819b0b2e1cdc0f7823304721f0419092950732142c42180c104fa0a52190c59d0b461cdca54946b19550c661c6917683df26c4337419b85fe066c0d7c73708ce10620cdc2ff065e003c39b866f0172053484e863d0a7a1bf20a6c2fd0e261c5495e832f0cde16742d185970dd61bdc9f092ff029a0c640169295064105362ce85a30b420e0c320843904c207dcad38fb4805b1c4c38a846712ca0c640cd8398801f003c0be81af0059018e3428104805b0534031804b005a003c0f785430a4e477c4f783ea83df018c007814d03de00b42cf823b115e24f483782d5098652ac7d795330e15018e0078eb900c6150a14dc5c30a2a094a031c00f00c6119c016814d03de1cdc4ce80b9090e146c1d2829a890f52ac928446b910638ba0a6c063029a07bc0168327001e33a42a285490e221cdc7f5829b08be12da0a6c00f08d600b40a681ef0a8202e429383cc88d7018c233802d029a07bc39b8419a85212da14dd22525121be2134c6bf0c9a212a0f7c06308ce003c14d826903dd0f96293804b07c3477c1f54269846e187413441ef80c60a6c17b802d08ce0cd400781ef0d0e012c337859f0a7e516426e41ef801e018c19a866f0a92018c14d800f0b321514016871103dd0f7e375954d0ca507be8bb86c503de465c329429b80c60a6c1ef800f1456018c2338e29001e3ae42a18063066a19bc016800f23be0f7c0be83270e6e166417e871307c210641f2953f03dd0f8624383e0883346f4ad886fc87cb1b1432943e18dd64f8432985af0b850f7e0c3800e829b1a8c7e0402d829a00b41ef8237017100b60078063029a00b419a83df046e087410b867307c222bc2cf929128aa4e7428d43e180c60cd40a683df046e19cc01683cc87bf018c0a6829b805a006414d43cda1522ce42d88e808607251475842a1972a04745e8414d829a02e4007806308ce0a840a683cd00962374181832702fa0f7c3a580cb8a12032c86183d1955e2a9426f8aaa879b003c0318467145638a405c414d801e018c150830308ce0f441e6804b11ba1d2c2a1859f224605321e6c00f00c60a84181846714563ae41f294550a360f34017874b07c214221e6c00f00c60a8418183e528aa146c75c83cd0e9614221f2c00f00c60a84181832707ca006c17e8713083210da1f2c00f00c6119c51582a106060c9c01783a5086e0bf20c4c18904ba39d21e8c2a1001e018c1f2846711ba0f7c181832702fa1d2c28480cb077a430a181c3350ce60f9430e83d105350a8615083030c4a02e400782a11d721f3c1508eb9001e150439b8063066a003c973850908d50c0e00782a100c6119c19a867326f61cdc18142a180c6119c00784d50542005c00d823f0a8a3c142a484c50a12176621280b889ab018c2338335001e19cc134c23f0541018e007817d04d2) (ReplayFast.packedGroup 6 0x119c19a8327006a00b494a8399244640a47e1856323fa00a400b82eb093a02e43378b38805b00d4002915127c20c9c1c1838d005a014491180e100aa45f41654055800a0bf495e8ddb28fd01461c7802d871a01442848005066a00d4910866f0dd61bc401684390c76038402a82f71e9206743df963680ab00140a68508805b0e340028333064e00d401682fd22fa194c9b98fc3296650b40ce40518a1200141998327006a12f40288055075a106c84f884b0d1e09a202ac035064e0ccc0028509071e014625e8e452442165c23290f70056517a002c005018e02040f085c700aa0e2c1c883270d5a0b4c88292a32aaa430c800909b1d023bbc81d90bd019a06b40288031055212aa0f6c467033507862458f2c8103031c02a80050716119c01a81e108f602047099035217e1884297828913b61f6c096824f07fe1cfa0f0c0550bb2001402a838f097e0e2c01a81e10dea4974b1941e1897e00140768467006a1de48d74189855e30ba063c467006a031c0c481b3018e01547c741b385ee185c0d4418980aa031c11d8624818f01540028035018e06241f3804b0a46208416a850903c202e2063c055000a0e2c1c88333064e00d41c182fd257a0ba472480c707ce4b4c0808fbd13da400479d82a71d01066e16c8778818f02e421280ed018d062602a85d900aa00141c5803501da0e3c063d25d244501562338035018e0bdc0e28054818f001419382fd00aa0e2c1998335006a392406386710c7a1cfa068c1891c1d031e72482eb216a031c1d29261294602fc09890a4818f1bcc7e04055800a0e2c19a866f22ee19ca002c0c704760344002819b00aa031c17b8333006a3e7405c829b03da4c5421240d1800a0e340cd8055018e119c1998327006a152c27d86a50e021ce428a912109fe120c3d788f914f2192c7409069213640ec85e90c71f1a3ef406884b5036500160cd80c705ee119c1998327006a001411f8237091e1e6474090691e76400481d814304be12420d5d03f04be406a002c0050731049677d9606800b0c9c063917d0336015401a83831f3a049400b802b07da02e474090691e7640ec80084251672097c0a1926d0c560012092c333006a031c193917d0336152c8d68e2d1d0241a479d903b20023e348fd81ab0249066e01a8467018e0bdc0cd81c58c2a06a638b93c91b0d066e19a86730cde0c6419a867300aa0ccc35287390cde031c17b80350732066c37e81a90c7a1cec29781c3a35a158a0cdc3350ce60154233819b0069057628d921d0849015602a815d053600d2092d18d02490576063823b00aa00d441083e7038602e421280c71c2e0c9c199803500aa0e648be81c308ce0dac11981c505ee0e0c1c3815d296620841f38f3b20023a040a1858682bb52dc2dd850d01c205742978105288a05ea0aec821070651140ae41c5838a41ba0aec3e7207205721b5c1c3018e00d402a882107ce0c9c1cc82f708ce0ccc11982390172109415586a121e60dac8d68ff7005649b47e1871686d744342b193c924d90aae303849c838b141c2798c33124652a20e1c055006a0cd40e1867280ab031c17b8467066600d40e28055055610041c68515224221e425c823f046e0fc4247836a8973448443c906f073d10061558055018e0c9c1c184010f3208ec165c39f20023a0479d906920761b6c0a182ca8803031c17b8467006a100411f8237091f17fc24e4401855601541cf86c512790e7e28484c486d71b6439f42ab806a148c06382f70802135c95f803480ab031c17b8333006a0154890887906d60e7c30a861b05561ce21cfc0c705ee119c19a80350cde19cc119823923a618e424e436b85ee00d4291836b0c2a1c5a1b5c0350a460bdc19a866f0ce6455c0d4c7371f321bf202ac0c705ee119c19a803500aa08fc11b86150352127433889ef055752ec2d241a9818e015430a82f7261200d202ac1c5018e0bdc2338333066a0c9c01a83830cde19cc36d839922fa0e7c1f3823304721a9c1b58687093a38b42d286390c763f0ca5986fd0af250b48148fb5030a01f406295a7169605042ba80551d0638cc72b8e711c7a0aac25c81a8873f031c17b8467073e11c6a2c8a12873f00d40638335038a0bdc11c86730a46151c39b866f1f321bf488b83990aaa0a541b794a8838b031c17b8333091e0e7c8908879038a11c4262c3e70bb10e7e24780c705ee0c9c01a81c5073e11c611f927120690e7e1f3839f0f3240ec74090692c3242a21cfc6070e2e09a422f85090aae0e7c85e90a926da430c21284711aad071624780c705ee119c19a8035038a08fc11b86010d3a127433887392576169224ecf4913e200ba0e2c66f0ce6071430386c32b9d123e06382f7006a148cae18400822703cc08944879d263a3c7954401818e00d41f2c2f7079f3d3495f41e18a8a448c28d40d38c0e4c22063c0c701a6078406980c7006a0f3c17e87131f920f94311435d86ba15921e7c0d306660cd41938035079e19c417e8e490c7a031c43d803487cb1cdc45943cfa16a1a8c75d862705fa3924a9f90ef0df9034e06390e101a50a6e1c6925c81a70cd40698673018e0ccc193803510420bf41f382eb01720a6c10191fd084a440cac9850c81a70ccc063803505fa0bac069829b0d4e3f7a14dc399235a4c0a0e1d4470cdd034e01a83350cde511c063c0d3018e)) (q (ReplayFast.packedGroup 6 0x49947a9422384ae087c1118a0881eb1ac42f980f489af14541cc44d582ca3d1205fc0bd017e0dd44dc44c59b7a11546c042c985922b045668a911fae2942164cc55098a0b246d093f716d90b2628f82c90ae605945808b1b1fba2e2a262cdc91b524c445bb44c3871a442c3a0420f841e520225eca2b013912e60588f9288c7118c5a38359192111e6367951320421cfc1398478894f56bc253448b89163442255c6a10c0e408430494de894f16e42c88ad50b1512966378adf023a375a11ec23d1aed0f4636083d12b0508be1f380b90a1208ba0e6c1cd0e81128e44d88930bfa227a24fd09f1cb5125e297913689230d5c65e44618b7218b438a8460891f3c2c59c448b86ae32b2241c6b1103511ee93889a488f317041c04439a4b210e2235c3810d91043e087948288cf0e1c6a4446386b60d5c59944619c2a4aba22ecdfb1bde3764570880f18e1116e2978559087346b43a0440b8d0a102a0e4c17b038e07243a0442b8b963a52212c6a104d21a5c349801b1ac5105e39f83d1a48a1cf21dec3bd07a1104670d8ea3027e3a5a001c3ab0005100675a80bf1bbd0ffe8c5872687ef112c1c743f18af21cf21dbd2ed1df90eb636790212b521cfa1d2cb1518ba2504629439f8b8a0d1474f959c859332ec164853a872b2b44562893715950e4628c9386870f0d5c673436b9aa20d5c6764321840a17b214dcf2905350c6e2078e4886331cdc31740d3881e3924069401f890e007c09f805685bb4b7c90a869085970d645c442c9966232ec0848a90846f08dc57442bd8a1a0aaa092c12508d63892157cfef1ff610ac71e422f845e08f4851402d805a386a155d64b040a17ba154c3af22324faa153caa306ae2a4a14dced92132425c90c8e6284d3548c149423d9b720f046cb423798fa04746f14235837e473a118c669213508864a288eb0dcd07f630689b30da21184ab541ed8da2508a0f3c5c526360d949dc84630d12264a0f0c45d24ad06ce20483ab1676193a0d7d59b21ee11120d6cdb71e0237b20cdc647093900d62878e868003000401a83332b1e01dc02080ad01ca4af40abc2fd0e2a033614882990d42552a01ac157000100161d78560800300040028035033609b4066419ba09624320b0c2ff047224e2066c00505b900068358001000a00d406681611d560e6c101877882c30b54066414d85d604c2066c001000a00d439881af21c208ec22d8673019a409c41083e72c810336002803500021cc40d7823b0ce64384169828b25d20f9c05c83b70a1a130c43d4001800a1cc400040cb9506075c591405195d60d645c94001a0d60002023c90f05550006028804701963aac01a8001057a00141cd80cd25be1de427f80dd049d033601a8051008e001406583951d56066c9a440cb85aa011e0008051000a00d406580cd029a4b7c0b082ff05f6031c1278047123e104404c89b282c312fc11e414d80a2032c0668001000a00d420a82ff05f60bac06388f30299033604380831f5e03320a6c2c90461032e000814d00a2001424f80cb05fe0bec14482eb018e093c1d688f30461032e00a80830112093c465911c800305340288005006a06b40008161072a032c0cdc73b116e3aa20b0c14d035a00040cd8034800305340d681610ce20144002803505f60bac23d81b300020e6c88180ca800305340d681610ce20014028914905f60bac23d82e90d5a06cc05c80350e2a517c38984fd1352125c1cd837305c207f400080ca836719c40d995750dde1cf20d9c005063506be00282fe835b005401380a7016a412c46595570ce60fb42534161800a058417d80350e2a0baca2f81ad03fa1de20d6c4370e260e6c1cb86ed0469058600282fb00a210dc0ef8672829b014400280350b3e46840a680cd05f6031c9da414d80a200140a68e9107ed05362cf91a1006a2764339843705f50336356934080a341ac002873100a1015628495a7031a428a028c0cd00aa01420a4c1fd02c1033602a8509000a053433882ff22920bec48582eb019a02e40a480c7076d05260029149029a242c17f80550ce20bec17580cd029202e20a6c00500aa0bec0a684370b6a0bec28480b9076e11e4a7b8e54829b16d43394051800a09b402841498a120522076c73b2c722a62066c8f3299e1cdca6140cb85f61c542ae40c788f2395202ac2d5000a0e6c02a81fd006a412c3bc4055800a0e541cd81c1040e029c2eb8005072a0e6c0e08207014e00d402a847909460bea02ac035000a0e541cd81c10a2a473c890887911f60884a5283450ea63b8c5e5402d894a3ba2002c02d21ce0012016c0350666119c00280c7005a01541c8832722a244a40d992bd05fa392472a804929ae376cb1a91790392429202ac035066a119c01680c7033608ec02a40c7805a0e4400280c707be26f439c40c7800a00b406383910b3a17bc2f480ed0dea130428640c7805a0cd401a8005276607b4028c673073d00b6028802d08ce00d40d98051005a00142338333064e00d41789129257a0bf472483a51caa012406591fd214a528c01a8333000a00b4178832708ce014417e9129257a392472a8049019607dc1c681e7082e3b0a040cf3b1e7a3a02028c02d047600b419a805100ab55043124051835e27ba016c005019e001401a9151005a131419a8673005a0c84337402d806a00142338f93000a) (q (ReplayFast.packedGroup 6 0x21b443a8817105e04343569147036a077c2d741b5975e2eac57695e31759043662a872710e61d540da85af18aa1c9c436880306b204341218af4836b2edc5d78bb517663e445d3405180a20f7400881651216007462a81b5090716bc5d841b5836a1aac1a3848305be12bc27b85d306b22bf227bc51917d512be5f28bdf17c62f7428f8fe089072ea45768a570b8e577222ecbb906ae2f221eec011079700e4231418b963a31f4622848318c505962da818b02ca1a1c35392e90b260f2c0be845c82cb00440c585b502ca580427d80f59c12382c6fd8e0518e203d46cb41658796242c0b243cb8316118a1d2c245171a0d6c6a6418b8b6a004401c890b02fa58040b2818b2b2209dc35782230a7631541918c6d18ba30f458a8c6b18c2314a191c2df0e4e21ac3e4859084ef1a9c00091d30616141425787fe8447335c6618b2b1516333c0eb88a88317004401c85b5121605940c58c550e4e21cc1ac8835170a2c5457d8b8328062e1a0c5c03902fa58040c54193951a2cb44f58ca88317335c6728ce319c2329c5958a8b0d62075c107416587b20002080cccf19ca338c6708323194d00460c58e9b0d82560c185846303160404ac181650c66064c111867504ee00442d8430b8a860002008c35f002109a61ac8b5e821b0d64579401198aa09a42d790d305be21b443588030f920c24af5830b26b2090403c8b831b22374c55680f90a2e1d5c0868863077e0042134c2df18aa2f846ce8db321b21c64122886b1a321f24186826927dd09de0b2818b032630641118cb51762330c6708b2b048a3b1c0848a8b0fce09a61999024832708ec30094ad001e15cc967418b8326062c08082690595064e080818b04d2339a0c5c10104d2062c2d8818b18aa0404350834704d2547c0c8c72710ea20bc43587c910e61d541ac8b8705be4d645a98afb16f2237c5c1858b115a04ec0a7418b820209a45958165020209a465a951f03163b1c661418b821219ac545827705fe062c11c819303223eb476b81e31fcd09de19987e684d31a84465823b0c021554aa887890ce20f741e58269123e09dc1ea410182ca0e9427b84ff078605941d284f709fe04043f383830a973154393886d102e152c1ac8b7316f2172c5b4454b9b5a36945ae89411b3913fe35085550ef513de1d281650d421a1c36085a50f561aec27f866f09ee152a27fc23b10461224aa84101874a059462a84ff0aaa19ac2df872710da21d440b882f0b860e0c2ee85c7020117765938b29164a172e2d485208b8f1464a4341018e4e21d441791692bba062c0c885c706660bec0808fac8b8f2a2454393ed1509170e6588caf1646578c6594183996a335c6678cc31656145c7448a2922d2060c49b45bf89fe1f9c2aac23b2c5e554227fc165074a1a843bd44d5919608ecaa8878909aa19c21d2c165074a13fc2aa890b003a16ee15c8ce68af30d645c642b98a1a36e46038b891c0a37646388ae1048a0b7c98882b910021f24186455588c613fe1d281650aaa000448585450cd613fa100c359161900760008201003a0ccc764837306ea13ac47585bf0bd913fe2bc84ff0b630d6458a44ff8af216bc62a84ff0e2a12cc16f872710d61f241ac8b830b160ccc9a745af86b22bea27fcc550e4e21ac3e4886d10060b7c17d833309fe16461ac858b97062da4ae48a4a8af3315465a8ccf16561464aee91691516064410090008ae71c4c1e88273141115561d287e68a971bf4212c2cf07a10e964eb88cb04761804aa8842504e609dc1d2800109ab0f741e58918874b08ec3c4955111964b3c17583d1120619c20b2c6a10b6a16bc17583a50002242c0be8e11026a04042a2866b09aa16bc17583a502fa04d438a84b30b6a000448586a11c2215143358f5b020258041c192e918aa05942a585910aaa1c9c439886b10ea1d543e4880d105e15ca2a5cc550b161c9c436886b10ea205c406882f0ac105962a085790a9616c42dd816514920ad449d8b668b773e9c7a2824515a516c666c8cc11512091449d43a5a5a60e9423145af8d4238442da86a125d20e94673845d22960d5c6a445958af2162c2c8c59106b22c6c5878587161516461ac8b108b17305460e8c13181e161e26f95048af3305c2bbc359162515ce2b983590aee4ef45b68b6b16a25624af58f810f8d15de5288891029e29022b9c2df06b2291c5ba95c916c915862b08573164a4ef451d4573abc62a1465089eb199115865438ca3164e27ac66945558e4e21ac40685550ac20d6451c93bd15e915861ac8af68aab2eb45d593bd14ad152e5b88359199915065d7835915f114f61ad8b28874b31542da86a125d21f9c0be853d0e4e21b440b8541074a30622a2d5830d82150e1b9837509e2474a2a0c72b10da21ac40b880d0a7a14fc2a0854306b22da22a1d3bd1282292a2a0c35916e514fe6678cc3277a2a2a29ecb7906b2335a29dcbf515f62ec45f68b9917f62014533451b9852319458a8c5d1156314a28ac339211114362868c5b0e3e31da286c7210e46377227fc4ff14cd141e1db85070a321f5428693f715ba17cc56d450d9cfa2e12283cacb02122dca27fcbe117ea4fdc57d44fb97720d6458144d78cd6422222ec45d1bde339c0b28b8885771e8c12c82bb09ad135626a8ae089e737ec5c481d91a9113565c48def19ce0ae426a44d984b2) (ReplayFast.packedGroup 6 0xd7c16295eb0305016e04d800f0022242c11a866b00b6023c67281490e5621ac3e482b505760724162866b06b208fc5c5408f801e004404d890b0cd6016c0a4808f0b8a09a43a08375068a4a340988029002e079a0a4c0010666046c0f685cd061e3a9c39e93f5088a28d4226411b829226ca047c011001e026c335805b121608d42d2873903920aec04786a1023630640c98359162d046e38e90d310d61f2408d8359047e2e0a08dc11b19c5023e485808f046b000443d925d0b7a0afc1ba88eb1d9e17b41638235078d0b161ac8b1a83070d645c5405b939e07240c182b50a4612cc67282c51c06091402d8fa6856b2edc1ac8b008327499c15a857706b22c4458c819316150ad660d8c15182e303c0c9c6b108aa137c7b84183904205f404782c5139e072429184b302fa434c439886b10ea1d543e4882f0306064c1ac823f116a2d5211fc245047d064e8698875105e1c1c0c941838a4612cc410818306b22dec15a823fabd60cfc7d341839042335a047c5410b5e2bb45d3808f14ae169c0eb873d0d5e083a04dc0110002003c0c18eeb0136242c132823f04d2169419842698a56171498d8741057e1b6418784c928dd08fe000869d0c021ce42d2852b0b8a1c5c3a082e905d654ac0f38903047e5542132d2c30001060e465925d06ea21ec15f80010b7a23ac76785ed11de0b1c11a855e8023004423141718c0e1b3c1d695148023004400780390c0e1b3c1d686532a2a2834411818302e20adc1c080ab05b608ecab6848d192505c620a86cf189a181c4e485570e2e264c11f817083071054367915a8023118c01c84d50fcd003e008800f269245dc3628687039e01441c0904b046d014635380ad059e0adc71c8295092a1bf2007c00f0022118c000892b0785003e008800f00a2056e5c3835919c90146008800f04d2060ca8f815b00a20994162c5b11831099601c83830e3a099439342b9969e22d45ad426590ea20bc439875504ca04ec15c835916f2237c46d814f16a50ae643a882f10da200c65a8cd719862cac2b78ca684d300440c186a10d9e537c1f8873883070044007815b00a209a401c83830306319462e8b15188e1cbc62941838e3a060c1ac8b7916ba2da42e58b7284d3056c00886070d421b3c349821f0fba194c206873d2a1a1cfa007c42f1256003c01c81b58d9e059424d8fd882b70044134800102b63a2c75781b482b7004413482b9003a0ccc433815a8573438400882772b5e11a40e48269000224ac028842d21c20ae41ac8b5316e62c545c28b691496115416f811d26960cfc7a042b9996a30645958a8b211e04244044277a1c2181c35086cf2042537c1a3873f0afe12ea134c4790071014600885b525a60142132c22306b22de45a98b1516d2292c26f871d05be0474897892d2695088e66b8c191656329c54590d303ae230c43a405184ca00e4b00817d00a2088c62c872710da21ac43a8817101a20bc2ca82690ac20d645288b77277a2db2134ccdd06b22dfa111c22306b22de45a98b730b0e2da2132c6070d421b3ca6f8693043e393c3ee8653086a15441e990f680a3166497486a1007200040be842d00a223149a283591182224ca2588d4848723c444b944b1201080e38d8b96836b16e41c98203104d0646a5282f704c10526036814882cb187c3394147898e5742047cbaf15da580c52b405187120f5a008c01102ca0f740288687028e242c16a82370d9606442dd401187ba242c028868705aa08dc3658191028e00440da808f0b623154191408f98aa242c34382370d5e051c0474237861609dc199957a836b0f740288687028e120a0c8c3331359051e16a86a7000208eca8c866319264a8c31440d58be63002047cc190e4e21cc41a8ce32c3a3382028c08f00a206d41e14051811e004402883dd12160594870801d058a03540a382b88317289446b9402828f035435583471b9614342bc85f3028e062c62d414785be09142f9870f2b721ac43e58237061903566758c1f1666332c65e8cef1526500c0a39310811f00440b283dd00a2035404781b50b6200440b2805101aa06d41ee808f18aa0e0c0c886ad228e152a0dac05107ba000400886ab0476255c19982bb1dd6536c9028261021b0b341c586c8811f3154047810d023713ec60c410d99c6023e62a80010d5608ec4ab83330e4e0aec775886d10e6536c4018835240a04340da826104860b04662808f19910356008816507ba0144485801d07fe315406a811b04ca16c4393887310d620d43e482690b720b241ac8b82859317cc1d195ea84d31c9c436880310d60b7c28342658022059402883dd21c2242c00e83ff01aa046c1b0826482370d645c240d5802205941ee8051121600741ff90e118aa1aac11d834702360994134872710da200c12180d518a109a611d86ab0e4e21b44398803106a090c06a8dc528063722132cc5504021c9c439883504ca500c134426598aa1c9c43587c910da205c4018da9098a0b2208dc23b0d56315408d872705be21b443588030f92099406a82431b8d09961328abf06190ffe62a84af19c60ffc27d8c13160a29c428b95dc89f71c9c439883519c2500c67243ff87fe06d2257cc550d5608ec1a3872710da21cc4018835021a06d412180d5197d06d665d8c11280632da086ccb90486331a028c4fb0022059462a80510e4e))))) (q (q (q (ReplayFast.packedGroup 6 0x4f340e987730216041c3a6408f8022003c0478101a29607cc19992cb05d60e5c1cd82892c6d023e04780ed008a0074008800f030231543938875105e21ac3e4886d10060e0c0808c5502c231bc6328c5d187a161c629416185be053c0b08db702ca375a0b0c14f02c20edc0b28ac51b0a374ca408245027a0c320b2c5210b5237a4ae48aca82c31dbc6d295051b39053e6e68df52b922b42080cc550e4e21ac4068c1901fb14fc66b408f98aa007402280ed0022242c000800f17621c9c602886d1732023c080833301fa058403681fc82032e6462a872710d620345fd8a6717ea4ef45f6408f902e300c06a95b909ee023c5f18bdf0ad23f4a022c01d01da004400792790d4e000473392790b42455c62a890b0cd61a841f48e5d07b60f2417e89050f320a2c143921f008a069439381d1071a21d44178101029e399419e81ab1ca5053e6028bfb29022f5a00ec0110002003c77a801d017f032c75795af0f7a170448a401d801e0044a218ef50b3a07ec07680bf003a0fd43358c05029b4a7c90f828d240a0a748d8837304b102fe008800f1dea510c0fd80010db61a8405f929f012a0a348d88373044103b60338010811f2f745f28bcf1d0a2f7a033c8e50001004600780ed0022019c23340118022023c00740ed80221a8c967823b05d215cc1708f8f0526008616786ed082d0046010801108cd034e6058bdb17fe2fe45f98655181100860ef800f029a38842ff8011004203b40698d391a223504690892b0d5634040a793931aa1034e008800f004205342ff80ed1c4224ac355814f09220d5c1b580d319bd053e36783ad29be43dc329414d802204246a4810900220e1a084c6ab259e08ec4728713076503b62ce80ed08a10046007803924aa00e400780110c0e1b3c1d6865321ee24749cb94df056e0e0439b86dc80230044010813b001e0604084814f185605320a7c35719ca306438e83570a9e329a0a6c727021b351c43a882f10e61d544c58d0b1a76263c0a7410989aa00e2008c01100710086010800f00ce57342334021801e0084047d23713bd008604783390042181c36783ad02e2194c6268415125103b692e84b910f9023e19c808f1d361a6c36081610ae618344748690811f0ce401086070d9e0eb47278c4d0ca6059420481608043008401bc66b0a29008619c89570ce20082008d439001f003c008808f006e54748258779066602ac6ba40d3995a33549c98c9c811f0044007951d011e14ac2e28f1125764d243a080d300021de43f683752a3256843c593b881a7003c1cf808f802200dc825803700020044007877905b2141404e809b25ee023a063ce8d1b5a37d46f28c651bee17cc16f8390811f004401b800f011e08d40f8409d8d363c0a04dce6f0eed023e008800f1042023c00a80a7016202cc4338e9b20965654037803906720e044d1896b128e25d445d408f8022003c29188212a3a023c9a491770d8a173c90d809b06720e0476880ad0562027437e91df20510276291873724764c2432980c70a8d026e00082d10cba28148ab408f8022003c291803700021514023877905b2000413285230d0e08dc50392d11f5e101c11980dd0e2e125c0178399076203b201bc011006e0f2a023c2270eed00de1e895830d8201443434011801e0044000809b006e0ccc0a6800f0022000404d80d3006f003c00880010136103c0478037014e02c443388c5040e0bec1cb87150e260d7201bc00f0022000404d840f006e1d9c0658525063602742e789bb0212103c367869f0f0e183c02341098d5a13ac97b809923461dda065c3732839026e00880cb0666026c26b40cb801e00dc06595b704d1032e04d866b001e004400080372466242c11a82bb01960b2c6758bb9183e2ccc65e8a93048a042478e40cb801e00444858235000200dc91981c9013619ac15d846f0846032c0868359162a1cac43587c915f605f411f8a4c82fb1c74395886b0f920b7c9ac886d10062e0c5b988df02b73c040918391007e041c2fa410d98921c9c43582010f920d64579823f16bd032e15d80cb16563a345458edf199d032e5d48cb7164632cc54180cb18224d3c12296031fa2169c4f0409b802200dc775809b0eee08ec136810d1e29046e2d382c88137004400080371c26003c4858235246613fa01bc03701360f0a02dd53705f900de008809b00b6003c08d803702b5046e0008333023605364338f3f23d1046e00080d38a4a0ccc08d4037801e004402d8001081e034c0a680370b8a46020a6c8b908be391a069c0110002003c02d840f006e14ac2e2931b0aca1d047cc81cb029900de01b800f0022000402d840f011e026c2d2873901a616c438e82df0e4e21b4439886b10ea0d6440187550f9220bc15c8b7326b2146478081232b7200fc1d086a1170a17ec5258b7911be2d4c08384df2b121f1ca40874d279a4da42d6877281a70004207808f044502763a08fc30ac60dd47a48130811f16f411a88670ac500de007801100b61494000809b1042148c0be923523d2034c8ab809d097a57fc2d385cf2796045c433873700521ddc27582951c72385c06e839906be023c01b8e0b1bf62e246cb8def15c2137c0eb84551ff1023e0478183269a0b120c1ccdd1662580c548408f84464d342d8405b81360f0c007809b011e0ad4395886b0f92339402d85c50e82) (ReplayFast.packedGroup 6 0xde27281e302b1007601c8d4d1aa63544618818b1a22354422a8d3880234f5c003c0072a3e0042007d11724f5001e00e8011001e001c08080a4803b003c0038101003a019c06a401d801e00442cb800702021a1c0f286ab2ae208ec96788e5021204e47c782ff26f61c540da80db007254a40ac845d003a0624a3990f91fb20304aad401d8526087c0c840098da61b4406140078022003c033801d001e004403383490b2e1a1c01f808f01f2000406380070012005401380830112029c05a89cd118a0fbc28784748013001c007801100ce0d2409a803f007a003c008806701f200dc07a86d50b12032c31c806b05fa1c54860842b09d6030c04a8290800f003c008859700ce0d2407c803701961ce409a8007004a0054053858d118a094c03787150486529414582f8800f019c047800f0022165c1a480f9007e00dc06581350d0e03d435786d50b121cac43988750eaa1e440038f8d0012129435780010dc21b7c16080ed09a2087c43f87af052248142264009980a299c00486de800f1abc1a4862b026a18e4ad8863d000e01ac06c8adf094a3d5c7a7825d1c56052c9028c3481b31b841608261240a055a035c23304720bdc1ea400780020d2409a8203180a299c36f8fb1000e00265fd84df0541001e06c84231eae3df414f84ad0012001c0d38e2b0186481403591091bb5031e7d180c681f3019c01f80d58072119a01bc08f001e0044033803f0b2e1a1c3358037121603d406a80d281eb165c39e873f0b9216244a2838d2a7903561a481351f1a00042cb868724ca0354076906905a60f8c94984cc81db40ec2cb825b04be422480c8e81243e479c6ed40d5a4ca40ec3578c550e4e21cc3aa8b99180a0c1436f8bfb2112426c268873b071a4db2063c3e907b60f24483408f80ce00440078e8b011e26842538eaf0001023e0088e8b0b72019c007808f000207ec3de850309de0c0a047c00f00220ce423082fa80cf003c00880458d424d8a01fc00f0022165c198401d9e96171424f4011801e0044080800f21ce004400080c7003a412c08a401d801e004401f801d008a019c0478ce700ce36e46cb8dfb1bde382470584df0a3211543f89229102e20fc2d393810686144c39e40c7801e004400e803f008a019c48580c7180e339c6dc8d971bde14646388e051c120b7c39085f308aa218c93587cb1072046a069c0f5180d031e2d091572bee0fa41dc80bf81ea034a022c03f008a035403c40458022019c00e8d970022007401f80670002242c2a28c070cd637ec6388e051c16091426f903b218631fc12c403f803a0044000800f28863bd43558c07017e0044007944307ea1aac2ce81fb0cd6053200ec00f21ce0044000800f007e032c080801d209645dc362865d06ea194200ec01d001e0044076803f011e011406a85250002108c395886d10e621d44018755105e05f438e80c701f203f40a38ca71386362c4df8ab51b260b7c8dc81230722042c0838746828f1cac439875510ea20bc07c871d10d61f244368817100622d46728a1d15be37b450c81ad1c0e287c16f83630a32048c085810708aa0e441df856d0bf605c207ecc05116a2f5a07ccdb7116a35f206ac0110002103c29295d11c9a1192063ca031b5a335c6f28d8d0e4e14644368817107e031c6fb938108aa0d0c2b693dd0d01031e000840f0d9e12ac3c38406808b0074007801101da00fc047818100f21cac43a882f10d62034439875510da205c1c1817d01fa01140ad80c706be4d3425288b51efd031e3a0873f0b4e1abc29085db2b123612047c529000101e636790210e7e051ca8640458e3a0fcc6e68cd71bca1c9c08e851f10d64d34406835f1d32154a01fc0ed002200044858045011e151401f8c1918da3a346238c5d18d630f4393851910da3f8440b8341270100fe0078011011e242c0a7877905b24a541af80ad04b200042a281f72a3a03b40a480d5008a031c38e872710d61f244368817100611a40b082df2bd64d341b19359061201e46d98de9166a380407c82410a320e4478081230ada17e401f817082c32a2c6708ca7199e32d467182451e021154183813d1f99031e008808f121600042a280ed008a00740638cd6829f003c00880ed011e0354022801d070606040a78c6518a6311c2e58c5c829f31540a4872710ea20bc435880d0f9221b41c18181029e200c07e82df02b60edc84781652b722b146e985f3048a57ac6ea830d06be04f4105415b957a36949de8d9c829f03f416f814e829307cc1998a2681ab03b40228b990e3a2ec416f80110002242c047854517c22fd460180d50721023e022801112160074076800f030219ac047814902c2056c395887310ea1d54417817d98de319445a8c3c82b7242c0a4871d0002108c0ad872682e3169c2d685ab12b603148c9415b90ea20bc43587c910e61d5443688030e3a0e0c0b882df26b205f40c1815b116a06b456f8e03048a57ac186835f027a3bca0adcd911386362c0ad8ab4830736dc6d98d7d2bd624b43e3417d90d61f2443688171b5a37946fa85192bd60d7c19f939882e333945458ce1194e25644ae8cd72b1252043a893690d6e076c0e9877082c32ec45cc82df0e3a1c9c43587c926b22fec533872710ea20bc439875510da200c4848be1180a30045eb8bf50722562426f94811e02048c1d085f726d2)) (q (ReplayFast.packedGroup 6 0x4b3c0338007003a238c173914906720d54a9a800b21ae1c5c1a783791f7201a455d83290022157c0ac89bb109203748fb401d800e09c413a827900d2002c1738abb257a4b3c11c828500da0074739951d0d0e3dec06083ab131214bc094849723d202fc1f640c1a57e169401cc4ed049d0076003813b257a09fc11c82e7259e09d410f800b157600e4a15849d005e1c44078812923d20414339834d003902fe9678f9d079d00e600382e7259e09e4acf8039257a09fc11c914904ea087c034800b1576125c01780bf0a5a03040a98004818314b433584f3188658ac002406d800e452417392cf04f2002c19c8001224e0dbc80894b302f2435c8f48496802305e40158fb90022557403689ba811f02e459c926d0bb101a6005800705ce2aec92e85bd06f601a4abf8361002207fc1aa85bd24ba21ec13c827500e60c3c1d785710c862582039c39d0ab901a60058007157608d49eb4033a54e125a008d0d71f72157a005c00705ce002ca28836f002205aca1886e328860a0c8d84011800e002c00890e105ce5144a8f959f06de452495e827f073244842614011800e0b9c005912728a20dbc55d801104720a1c13f8739073253a403982370d9620746af80330b4a15ec7d94033800e2aec005801104720b9ca28828704fe2b241b7839923ce01cca748237103a03143658d5f2b3e14748938001022a15f436d828525ea058c10f842307060cec29b959102f2442c015954900d20a6c77681bb06ce395c7b08f2120be00cc2a6811280d30a6c0608069011e2f6a060d0330baa388c7388e571c5639fc093811906cd023e0478069882201a473c84731ced01a601992170b6e11cc0349064811f2f4c5ea893717a101ceacf873905ce5144138827906de449c55d8073011e1694890858102ea15ec4cf8840811f1ce42f08fb280e753a49748e110dc500f653684df14b9002e00382e71576002c01e82fd02e6165c1aa821b2b320f541b287df0d1e439c1da403d80e600f4033c0391a9200e4033407b8dd603bc40e403d8016001c17392a70d4205d495e8239007900fe36082130dfa13c4337403d800e0b9c55d82790752161434b40318c625032008d2bd000d002e00382e71576002c0b582fd00e600f40478039002248dc343803f00624f5a01fc00b00221a9c3438007246e0b9c17e8073011e08ccabf803d1f9608a40b58abb06aa05bc0cc802f052a0b0416b8e6d103a00fc26984130ca500fe01c8c07007e365c6f784551c1100fe01c8dfb1bb237bc6388e05219e43343d98818806357dc353827104fe00fc01893490d8a52842e8403f8d4e13c427386cb0df900c61ef866f047a42a2008c00b000e0b9c17e8073046655fc01e8fcb02d62aec00885a3014252f409c8fc7007e09c427486730a2a036c8808030807f0d3c50a83791ecd00c609d914925de05542d180a1034608ccabf94bd1f8e0b9c0b58abb04e209fc0af834d107a13a449884dd0ce612a4863823120763bbc8348e81037601ec0188f728023002c00382e705fa01cc0478039007a08ccabf8fcb02d62aec8a48339018208bc01f80c706aa0d3c0b792f506f200bc26984090ca61b5400840c782d609c414280c705ea05bc498815105c5031e01784d30812194c36a89310ba2030c0ce8f6f0e810306119957f15762482047c233000e55fc1738abb254e05bc01783a911d2559a01ec0070016167417382fd243e510c2ce88bd03ea0692008c9311aaa030a005c00b000e004419480390d5a437c95e823904664b0455d803d00ce2d1c6978d391a421cbc6a0400b800e4af400882e70016561403987d3011e001c95e827f050a09c4008800b2b0a1f4c01c80731f96452419c80bf1a92477cac287d30d4a04ec1738abb018e0dec27686fd0e021cec40e866f0182400c03684231dda40cc2b58dee818f0d440b180c19b7237ec5c48dd90f7637ba05fcb0306b62f22039d2c1000d002e00392bd00220b9c0ef800b00e6023e1aa953502f2435c015800e80e700e4335827f1a9241a41ad9616807b167c473400b800e004435690df03be19ac95e82e7157609e495392b92a6a023c0b1837921ae18340058073018e02fc01e86ad045203043d880d3052a032c1608d4d219a30c2069c6ad01321234004869481970a54160826306b60e9458e40bf817e2f22063c007002209e41739535254e435c91340c1902e37ec6ec91c71bdd01ce356800b0cd608a491380c1077200f603984e90889002e005803c80e702e420e84b700e6039c3ba40c198aa1c9c43688030a36030406580c7096214e468c40c78586031a065cdd7225636da063c8730f6a43341ad8b8281832f840918bf4817f2fa45818bf917e61eec5ff408faa6a591a00ed03b20d20a7c19d8ebf21363e3418281b706d24a12008c00700220ca400e4011800e0044469801d80720b9c9678b8906b63522008c00705ce4b3c008801d0b4a279c01fc03901a50076008800705ce4b3c335803f0072301c00e806786b62e2201fc2e7259e4af455d8279254e1a8495c953502f20de40158913007e02e420e806723ee159c7b384fc80cf139470b84fc807f23ac22281af007b552434a4011800e0b9c96792bd04660044abf8abb1e1e237401e9339007202fa01ecabb257a08ccabf8f0f05ce09e495386a125723ee41bc803d1092159c0ac403d852a) (q (ReplayFast.packedGroup 6 0x2de0058007245a015c83581a101a608cc1728989047200bc1d780310cd602ec90283f6810345e497e4057806200fc069800700160b942ce82390466487c2ce89490346015c4d7802b0206003a02bcd7107a900fe003803f04f2496a01fc0d30016001c11d805706fa48dc97095830d363a6c360859706fe1cf401f827f0491015e005925500160114005800720d603d40698233047250e411d866b245a0b94180809b13ce007430683a900b60354b09812f03da05a40cc819708ca0204065806f01ce015c24540818cd60c04040806f01ce030402bc48700ae0f1405b864481ab034c003922d05ca035403e40cb82fe0a9c0929485041a06540758465003e122a040c17f0cd60604395808115160d5c08640c19d6e329a00ec0d3000e48b41728531019601f400e803713fd026e06982330472002c7d18920811b0ddc364401196721bac84e400b800e0b94438800700162aec008925b06ee0b9495e8219011a0c9499a942b04722584993802e811b49cc7dc85c5214d00e617287a523da0c7c2ac954e8017001c005803904a20044172906b22be524418b82390136066c2e2808c813700e4003801120d652448af831324ba08240298317010a0302046c251033614c41c285cf02f500e60698011001600e436294172b1e4d243439531000e1714af39447041245dc11c823305ca50ac8af80fd062a030201cc0d30472002c008800705ca026c20780392976171478889f880730044005809b081e001c83580d3046608e411d803901de0234172942b01fa021c04180a7016602d416d806f052a1ab402d800c8137001c83580110016034c1198239047600e404682090ce60362046d06b05ca50ac4c385bd114a438404d808d01fa020c05382db1f5e377a077c00700220b9400580d3047208cca15906b01de4b4c07e40ef810e020c05380b305b63ebc8ab40398c0e1b3ca8a400b8072002c99880b3042e004400382e510b2525c3a285c5017a05ec11c85310e220becb098317000a00ba047d2050886093a01cc011000e0b9483580f922be4b3c17e823904660414047878d06fa547434386a70212026c03681010b4a3dec0858027075603bc01c410b8f1a042424b81770412003c07e845b018104262708e9b257603f2047c105000e0b9417e8239259e03e4008866b011e0ebc1d58f07020f563c1c7408f85ca4b3c0808107092e0bf4119823920d603f488c80870106029c05982db00de0a5435695370a1e113c047410785ca0bf4119823920d6138407a80fd805e03f42984105800e0b9417e82330472457c8358011130e49742de8315020a54742b1910d075e14c420d80a70a020c82082c00722be004492e831521c216f44c382e505fa08cc11c906b1bbe158c8868737061e14c42b880870d2e43dc080c5c5068a35648af40f98022001c1729309139e148c96782fd043a03f407c92bf075626044c48247001d03e600380f9002103f6b09812f02f60dfc19240f985ca0bf4ab192cf0a46273c984906b257e0eac00781c92c2626ac07ac0a701660b6c7ca407b8dda01ea079c1cd064903c60438083014e02ccb04401d803a483203fc025004e1842008c0070022496c03f40ef8d5a0a2404c896e81db008c013853481b7563c05f40d99c62400206ad20d006f010c01b40d38502001a065c9130005031e1bf812b064903067168083030a224a05fc0b90ce60f3203fc031000e41ac3f3406da40a01b203ec075045501ce1d583ef00321842036d125052901a61d5805a80c702ac991404f98fe3d9a01bd58f003b01bc05780e7003900c600382e5259d00769f584448023001c172808722be4b3c17e821900220bb41bb92730c0a0c94029801d1026040c7f689890c7e19241fb401d86ee0b9419282ed2a9e1cfa008c00705ca0bf410c8777000e0b9417e828704720864043906b00221c4400e82770d9e537c104807f005e03fc7b18e2d00a601d4727843b0ca50076139800705ca0bf4143827f259e021c00e958306fe00fa00ec00705ca0bf410c827304aa08e4008871104fe4b3c142906b060219ac00e8209200240ec79d8eef20d22f04950825f1f1a3a0402780ab00dd007600382e5259e19ac17e821904e60954043823900220d94388828704fe0a14180898721c2072402784f500fa0c94348873b0da200249f580c520763cec83490bd1f7a3e3486390b701e60a7c25a81b123a90046139800705ca0bf4143827f04720864967828522be021c83587170c161a2c30683a904aa00441b095d5041200fc39e866b24c6400481d8f3b1dde432485b818f0061004639f81c900c5002e003906b2921001e0038abb05ce002c008801d2b3e0bec17e803706aa0d3c0b783792afe4b3c1198989126650ac29683af000a01cc8fe815313760254a9e8faf05ae3d9c335909d28c202e2033d0e70a1100de0058011003a001c17382fb05fa05ac55d821904e255fc967827904fe0a14499802b285614b41d783ab000a15748fe81530b9a00dc36c807b09ce0e3a01bc19d069a1cfa00ec00b000e0044173816b1576452419c945106de3ecc96285cd12d100460058007002217147d993d72afe4af411982e71576100c341802e8023002c00382e7157600744718355069e54d47dc837902f2452400b833900225474353884701860a5404c80368023001c173801d11c6) (ReplayFast.packedGroup 6 0x1bc403d409f826e427204dd2bd011a000419c8083001a1a1c353809b1c8e0bf438980b50e5a02dc09b809f213a126424495c10941027e353809e816f0f9c2d281372bca427400893e10a16565c39f40b581061a9c000800d21c20f9c050c0b5213a004405040b5a5e6107c7858d72814343cc39e409f82221bdc14c409b8d4e481403b82d7053102663458610812f439c067407fab9602f403f403ba40a01dc01d92bd05fa02ac071859728fd025600b83ba811b003405c408791d21192041c00d0cda0206000872d067101fe07482da80f7123c0324079a90a3eda039c0ad248d0196a80909c801b0034016403ba40a501c03b402da59e08ec389956c801b000419c84d90e5a187433095c7081604dc95e8079001a0d84a2181c9259e438438a802d231255e487c80cc805b4af4a6c80011c5a00b4024952104c201aa016d2bd000201ec0688c0d14790036396861d257a536433084d9026e00040ef800d005a0ef473c9037202e0974035402da57a38b4016931f099d00361048e2d077a39e481b9017001a3fea016c26103024af40008e2d00e61f0c06b806506da00b4108803a80f31cb430e92bd0c261984ae3800100f2510ca558c931c8e52e40dc407d8c0617941a9407b94b629845348885147101e63968661054501ce5dd8357174901ae7c48a5880bb292c02cc35b1535015e4da873c80274eec4298012806b1a7c13c958b013e026401a808305e6253ca9a8f310012116434a4053865211e2007c00f026100fe11282e080730b947244037a2ba000a01ac60d03c100c696b8002804f16740f4401d85620172007c52f28ee1c5a006c25d1781002e15882da800f1c94001c00705ca002c9168003001a2aec1bb927324b605bcabf8275126a134c4cf8a73093a057c1d783ab1402009c00780530501003e1bb82ef07ed00360078007001648b400685a3003a41ac0d0401d801a002c05086ad000e175c2d1800f245a524497781a3046606f410680ad012e03a40818a1524aa552a006c00f000e002c916800d0b2e1a1c00e802301623c440188133063d007600e800c804f24ac23d401d800e175c001800b245a457ca48806b0472134c3038348801b003c00180070016003400e837d2a3a4d24353867d0f1a092c1198777004e1a9ca8e89bb108e51b200ec00d001e000c003800b245a0074018832706e200e418e4031810e068439b8058804f02c4042922d20d601ca00ec00705ca002c001800d22a2175c00e942b001e48b4a488239046600bc24e852f025e53548f4911b2b1e02e4284815c803b0b949e286ab047600c2006c00f0006001c005922d05ca00348bb93492bee0dfc03185d12ac601bc05a84cb098204544aa80b924e24272006c00f0006001c005922d05ca003400a8027014e02d47d188cb01da016c037850f0e2e02fc743863b088d0036003800b0006003c0698037245a003411d89130056036c00e915f2a06001c0058003001e034c01b922d001a08ec489802b01b6007411982e5018e00d401f87370e7a1ddc2e884c100da132c223403f81a608ec01b8007001648b4007800d122600ac06d8003003a0b9406382390bae4bf40b180fb007e08340378e2d072a0a9a01fc0630e7900d60078079000500768af8233047208ec2eb922d05ca1b5436b86cf1e2600fc00e80ab00de00d200ec23b122608e40618095003a1cdc7d7806d009e3a1a00ed2fd2a7a040c8f3801c807f1b5c36a8f990c7e040c06392fd018602540ce90f91f5d0036005800722be08cc11c823b0bae003c001922d05ca134c0178989075e00fca8486d50dae1b3c789800c807f0ebc0d98106801b19cc006873700da111c8c78e190a1d003604080bb01564814006403781a608cc11c8921001500c69ba85ff0c4e4cbc9bf401d9f3249fc225400f8016167400195af000e22944c381e88007001c005922d05ca034c01f800315760ddc939816b13fa496c17685d702c605bc1359335043223444938325131209c41428117276655fc45e827f0a6200bc2f890c5075e207c046873f0e821a1c2d38197001e1c042788106801f1abc03d8061001e00dc6fd8d492aee0774219400f8e5621b440b883f0cfe36d49c48dea8007002c00185a3007e034c003922d20d6003c11980a125de068c0de820d015a03a413e8a14801f4384001c0070016034c01f801d06fa4cc491682e50062000c0148023002e00ac58f80c70eee57dc353806d122601f4278844724c649a421040038062001c835800b01a600fc00e83f506fa4cc491682e500ae1cdc2cb85a1047208cc3bb806d001e000c3c6951d12fa01cc423946d0185000e1548003245e0fda007c007001648b402b873701a600fc00e82330eee01b411c85a10b2e00c483583f506fa4cc4172866f00061e344be800f0e2214c4039c083014e51e2007c717001e01fc03983af09e2111a001c0f3055202dc38b800301da026a05bc07f00e6026e518844680af1a1c00e403795862b3c55c941915cd0076018866b007e034c003800b245a41ac11c8233006e1cdc2cb85a10eee01b402c801d226a034c1198239000e0b940178989075e0fda01bc0d3046608e4003906b00ae00c4335803f001648b40d08037069244d404d801c806f002c003922d00ae41ac0d080d3046608e4018866b05ca00bc4c483af11d202dc7a5803707ed)))) (q (q (ReplayFast.packedGroup 6 0x76406d8a6d0412002c07495f317cd002e0668bc701062e7c06d8a6d000e00dc1048bfd1602076406f8bf1001610b47a340e98a46489c0c680e78a123fea003c0df000e302c0739151011a16cc17d40e7819a2f1c0038c0b01ce29b419b914906ae2eda073c0df012a00dc5fe8be7019a2f1c04190e717b252541e08829100644ac0918bf1014a2fda06fc00701be302a06dc00725ae302a066c007065e302a041c00722ba302a01bc00301b600c401b80cd0106002c39840cda4ba21ec398872d0b7a037c066805c81cb12fc8da408f80d6023a029c1c700a5014615f8050800b14b400240e3ac5258b2041c0850006036c0718003122e3e4c04140e38656000a06fd13b01b74f4460240d9817208ec0008bbb06ae4af45d240d78dd2571417840d580022bc41ad8bba81a7071405c408b8e76073c98586fa80c350b414a4015800600541978c86802b0e0c01b800719be2ebc00a924b19ad005600a87b919ad00566438085066e2a2400a806121ce14f200ac08b19ba321c1618c171982047409d8cd9048a13642168f51003a005496994128117321c8a8853c80c301840038cde80c333741618061192e4f4466b4061994a33740598cd9182e091421183c109b629d4284885510ae1fec3d9883108fe098c133940319ae022c114806119b61aac14c95552aa2180416e80d6806b093401a82c10e922a5a068c0cf0e5a1cf4ace85e90dd627a2067c5e31e45033606691ad01fe00ac240855c819b158c852863d0f29032e9258002818f49b487783b10c4d028608f80a08187166c22440b787c24692059c0b31a2e36b411d80b680cb019439e40c18e5a000a05fd13b000502f689d800081771ac416187e8816f0d5c95e8cb2816b001c53740b3865e000a033c067154101762f3859d0bda4574018872d0e62002c02e855d0ac614bc8fe40b18006015602a872c814740dc832825f1cf1017602e84810e6200ac296855f02a206fc18881308143160c889409f9fea38f42148ffa812b025464d809785ce4b3c05c4095800221ba046c32b01050216398800281070cdc0064081978607745fd403bab1e00ea03dc737052e0a64156856680d71104a6c40679eca075c0ea8d3e8093000c39692bd00060bfc17e833705d610e403380490e2a0cd432f800d0072157c98084810b9e1cfc031820d00ee38b45058f6280930ba41758335066e247c88c80a7016202cc784820500de252c1c0804880cf0bac38a8003066e019c1d3800c80cf197c204843680cb155c42d4063815a02ac1c0405d8c7a4c8202ac6610171014e1a592fe809b07042184015817a0052023c3af1ad9009622385e709964faa00ed30b0562005605582da801b000419c800d0f72002c13d80010672005417b93150e5a000419c800d0cb6005417b958f00163c2405c8053213a019ca21807d051d0056040800b012e000419c800d0cb6002c01d92bd002a190431e801d01721cfc346930b04c2439c02a401d801a005431e8641222a000419c800b05fa0bac09a803b257a3c24315859d01720d84ad78e150e7e02ec0cf801d01ba01f447f81eb04c2439cad3806b004a42ac13790a0802b000419c800d0cb6002c17e87130e2a00ec784801501724274284804d21ca12140a2401580020ce400582fd05d600ec95e8f090b3a02e484e8e1500fa067a005c00106721cb400582f700020ce40068657002a017405c86572b1e018c02583ab008d018e89e8f050a12014c84e405d8002005419c800d0cae002c17b80b90002082432b958f047248bc04f80538c7a106200ac0010672003432b800b002a1d2c29985270096011eb0083ea804b3c7c728813f1eb900560008339001a195c00582f72b1e44f431580b908160d84ad795ab004a02140e4833b1f964fcc4518c8302f2030c86b90e1012a41547cc8015213a1cfc4a88e2d25e2050456e8047054a085423e91c30aea1ea2023ce512092109c82240258cae56bcad580b92b1e44f4000823921c248bc00a909d1c5a385c0c28a4a802b270401291f3002900964e085e52b564272005c00106721cb495e82fd0e2a0094000800b05fa0bac09a8339001a195c00082091c5a0172005c2fd0e2a4af40058025a40a01dc05680e50199002e00092bd001656c4012400b85fa1c14000800d257a018cad7800106720d8432b80b905d21c5489e90e100a60f9c9b2804700ca002c39b84010b820e0405682bc801706e414980df00150196ad7941d0e7e1d0431e85c1213a259407080c2804b1cfcad4873c802b115c84e400d80020ce40068f09001a02c455d800101660e040118135002a01d40128257014e08140244063814e02c410280b30702008c09a80499c5a128a006c08300c657dc041804900c648dc00683e705ee563c046806500f602d41fa86eb26c602fa031c04905ee020c00680a123be11c403140a180920bdc006931500c7012417b958f001a0004031820901720194785809f9c62026e7f78ff5084e38f2031c04905ee563c0008083001a02e405a80a08093026c6b3809b00924b4c95e809f000258049f080632b39012604d8083001a58040c38319000222bc95e82fd016e01240519521013902de14c84250371027e382809b811a020c006809b246e00ec1f380b7013e3c2c0088b392442165c05fc73d00c7018c81440b781060fd404d40b580ca) (ReplayFast.packedGroup 6 0x2b406e803d000a01fc8fb403d800a3dd471d846a8067006c001915d00221cb421e865f09b24f443988335001600cc5688adb14ee2a6c12280bb15ba495455a84df206d00ee1ab8001a57a0002019c00300224f440028ade8037000c8ae8019085a1cb4008806b0cbe13649e88731066a0824716800b003600ca01bca7b1cb22b8a019cadb1cb229da00dc0030e620cd400893d11c61006600880030e5a10d401c82fd000600449e8872d086a00e400c865f0036000c3988769007245744518abb005a41d40bc821b130900b621c94b30065006e00187310e5a004421a803927a20cd43f38019a2a2439c034401180064574398872d000a003400880490cda006c01f80050022000c39680490cda472c284802d006e4574398800d00360cd4052803b2aa24274187801900ae1c4c17582e7007a043a024c00322ba1cc4006801122a200ec19a872d000a195c29280b900920bdc98a8041213a142403c832d0a210106a1585250c7a0192016c0030e62004419a872d000a19b4016804d00fe083406e8c92807f3de401c82fc805b000c8ae8731001a0014396866d003600ec010c00322ba1cc471682fd05d610e200dc0030e621cb417b86151e1206a200cc30f2a8d00460018731000a1cb4008866d22ba00340168f7900724b3a008c01100061cc419a915d001a1cb400286570a4a02e40248209001a0bdcac78019262a38c4157964d0a2202b43d78e3d1fb6097c7e740199f3a0f92008c0030e620cd4104915d00162f0406a80110092000c396865722ba1cc400682f72b1e38b421c852f0f42446c04d40118016000c398833504124574006872d000a19b400882f72b1e185471681a9004610e2008c0030e620cd41048005000e2f0406a80110e5a19b48ae84d900321424b2684430d52031c7e28fcf1fb6026c108822d09263b0200cc0030e620cd41048005000e002c5e080d50e5a19b48ae800d003227647fd84e3016657cc57c4019831a3fea008c00508de136c073400580061b6c05e8085066e0cac002801101960304333865b001a02e426c951d0036082400c8bc100a200847fd8fc51fb63f3c14f803f008253647608fef08ee024201fc09f24c20aba010c003010a0cdc05e801101820cac333800d0036082400c8bc100a20014375873f0042105c03982b71e29008600292bc8037199c2de887b0dd6017200cc003018202141958005017a006495e80208033000c042832b0182196c26c8005066e02f4008820900320984001808506560cdc0608667001a196c0088005017a010495e839f01c6061200cc003010a0cdc05e801104120cac0608667001a547432d84d9019602e4002803f00a238d4221804100ea01dca6c809d257a006400d80c500c60e7c0718777083642547608fc51f3e017c7ea40518196000c0608667017202141958337017a1bdc0109527013e0b9c045403f8006021419b80cb002202f4718403d80a655f43a04011800600143538687010a0cac91b8083017a4af417e83d1082e00fc7d0829328e61cb2002c003010a0cac19b80bd05ee014491b8f09012602fc006958f011654740fc80550a1621e407081a50e6e263401e823b000a004405c40558006021419b80bf05ee022cac78093213a0152049c08505ee024c0014051810a000c02882f701270eac89d804b249602da028c00300a244ec0018085066e0caca5982f7001a022c47681c9114641d40bc4051810a0bdc001832b066e0144a2088a315761e0c05f800d0116024c48d84ed0182488495f87690b49024e04282f700060cac19b8abb017e0034045958f213a034c3964051800644ec04282f700060cac19b80bd2b1e022c058909d0e5a0044910873f00a2105a045c003010a0cac19b800d2a3a0ebc89e841a81071a9c0568453059e1b3437e86fb0bbe199c814400f8b7a58947e1800f0ac500060458083002a00047b183fb1515022e0418015000644ec398916b15222a34005832b066a29c453e8f63017650e454740838106000c1978f628107000c041872d0cc22a2a041ca9101062a3c00186a121ce4d8c93c8a81150e2a0c045803727a22a2a045c51922a60f042d385392bf61cf2041c08b01062a32045c0030f722a2a041c0031516020c9258a908107000c0418a8715164f4401b85f309c61ac47b8845523962a02041c59706622a2a030c5991e321522017c7310b7a21ec19580d100b9001634386a70e7e1cf40e78005082e4c2c04582b70dfa199c03040058d0e1cdc9f982e70e7e1cf40e78083001a125ca8e89bb0872211c04986fd000a50b401782330531020e39b866709e24e8c584403da2761a9ca8e86c12b061cf474e88470dfa50b47d791f7056e0f4201bc001006e025c53f403786ae2a52009cfa307b1002e53388e50016000452c835b07f628e2005c0b50016492c003400b8026472c00580b4802702d4009800b8f721b6c532803d0016298405a8a6927a204dc06c850907f242c2009c00b14c202d404a8a6900264f4406c4013806e297c532801314d6180404140959f760234399408389c6443c2d385a90e820ff4531400b816a020c0058a38810702d439686570e6200dc52f8a6527a2036436d80c914c6472c52e850922a651c42d38f792252070c3a04037816a035c51c80b500170d6c1978a58800f00dc5fe80cd178e037c04a80071602)) (q (ReplayFast.packedGroup 6 0x3ebc0548184803f02ac053874b00c21fcc10d401d8036005c042800900060004018872d000a029c010866d06c20bdc0578087001e01a422380470b7a15c48869566802b44944458e2c80230014001800100620214396801b014e0084336836100120bdc00b800f00160cd419581c900c649740238011088e48148f381848023000400d8085014e008400482f707560f64a9b400b810a002417b800300021cb4005861d00960eac1f59537003a004400a400b8062002c44980211495002e00b808500120bdc001800100621cb41b0801b015e021c007800b240a0374716400f888603ac716400b8036029c01080850012000c018800b002e0cd4002800f0046007c5a94023a3ce449401c4021810a002417b800300621cb419593d10c2a06a4006400f970e0b0c59f400b8002021400180310e5a005c007800b001238b422185ed0b7a563c035853300364f442d380ad015e02ac013832b17da2e645f0888715f5005e042800905ee000c00080310e5a0cd4195842d087203fc92e887b005200ac38b8f99080a185404c400f800200c4005801b01d60374004808523ce02bc05382f700061cb41958361002e16f443d80c3001e1d4c886953f003e06a45eb4017800200c4005801b01d6002404291e700061cb405382f7011a4f4432f8047088e0f6400b401d8b32166c02d401b810a002417b8003000200c4396832b00361cdc2ce8599003a023421693d10cbe005c02392131c5a111c026851c803b000400d859b010a000c018872d065600142de925d02ce17b422180e51c5a157407f843880370214001800100620cac00d925d02ce4d0a00dc0150012000c0008031010a1cb439c861b05ee0cd4195808d085a197c00b8019088613bc716804d019e08149f98026803317bc8f38024802f0eac870805a802b0214001800100621cb419a88210a66023421e80130555004605383d88013000c0188085066a0cac17e8011240a002400a40118006021400080310e5a0bf438a832b05d610e4980808d05ce004419a8017019e140c010800b04c2000c042872d066a4a5ca39873e802f00040018031010a0bf4173832b066a001400b801d01e21cfc26782b30042163c7b1401780061cb4008826100060214000803105fa1c5419582eb08724c0404693d105ce0cd45e183571761005617382e905221fbc3bb401180060214195800100621364ad8916b10f60032000c00325ae0002004c00500124fcc2b34009800a159c00e82b30e7d001e9f9800525721b22000c00300224f440008731066a34ec000800706ae0052003c001000600449e8800706b62de2003c001000600449e88bfb05ce001c00080030e5a004432f93d122ba00145688df91bea02ec00d8df6800f000c00893d1000245746324001800a0004001801127a21cc419a8d4700020014001801127a2001c0ee8ade800f0004002800300224f448ae8c6f000a000400380090032000c8ae872d0022197c26c93d10e620cd46ca8e03048a3f3c815804d00fe01c410693d30146037423b8ec480030024001872d0022197c9e88731066a0004005801718022f0c040820f06ae1abc3588bb10e7a300c17386a104f24a9c3ac80a10d29006e35089e7257a09e4953806d296607ba00bc0010012000c00893d117ad0006004800300224f4400080170036077455a401b802e0b0c00080090032000c8ae872d0022197c9e88731066a001455a801b124a0d5c60782e727e6008c7ed804f0ace111c023802d1c59006e00280030e620cd48ae872d0022197c26c801705864f440048001003609146c84023a7e6228c17380090032000c8ae872d0022197c26c93d10e620cd4002807f00e252149e988fb04c255fc22391f70466011c1d7816c80373f3c03f901e802f0004004800300224f4439883351a150006004800322ba1cb4008865f09b24f443988335000a137c0008017003630a4122903727a6110c7e78e4b02863c6a00dc0030e5a004432f93d10e620cd46a1401789be0484453400180061cb4008865f27a21cc419a80170452000401d8a9c8003000c398833522ba006c42b87cd14ee2a6c45680008037137c45387492b1255bc16086af153e482c39f873d006a09cc922401780061cb432f93d115b6000c9e88731066a457453b8a9b058643343a487b710bd002600c80110036000c9e8872d0cbe4574216873108720bac24b869f0a5e1c5c096802b002e008ca598335254e2464ace855b0066111c21f84f909d20024b0a40338d3e023c347806c8037000c0028731066a006c01e9205006600dc3f0403da40a4414892807a80733f6c7b0813d1e4100de00187310e5a023c8ca9205066a457417b804311d201bc055951f0d5a0a54236827913c500ce001872d22ba006c008843b011e022401c8e4d20ea0bf402187d08037000c398833521ce082400d8e2d0015006e0018731066a439c104915d0e5a004432f84d9000a006c716803300061cc419a93d105862a6a019c067006d006e00180110e620cd487382091c5a11bc8ae872d0cbe13649e88423003638c471e8fcf12f2097476082891f89006e1048e311fb50066001915d0e620cd439680110cbe006400d806b085a00cc716804d290a083405680dd007a00fc02289e2807f000c8ae8731066a1cb4008865f0032006c035842d006638b40269485041a) (q (ReplayFast.packedGroup 2 0x1e00780070062000c042800527a2002c19a8058800b003c001800100620214396833506560014006802f258219b2007c017010a002417b8003000200c4396832b22d6003402080f6800f000c0008361010a002400d80af014e0084018872d002e003c00580050cda00440038015003e007490291e70bde) (ReplayFast.packedGroup 1 0x90e1000602140008031000a4f44007800905ee0cd4195800703f21674784801300d2006490f807d253d)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok35038 : (runProg 6 (evenMask 217) (s35038,get4 s35038 0) p35038).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.H3 := by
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
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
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
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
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
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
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
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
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
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z444 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z455 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z458 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z466 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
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
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z578 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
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
  have Z660 := (m.upC 13 0 [12, 5, 29] (by decide))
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
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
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
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z928 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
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
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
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
  have Z1182 := (m.sepC 23 (by decide))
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
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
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
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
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
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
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
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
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
  have Z1713 := (m.upC 33 0 [32, 35, 37] (by decide))
  have Z1714 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1717 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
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
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1802 := (m.upC 34 1 [32, 38, 42] (by decide))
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
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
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
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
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
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2043 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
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
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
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
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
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
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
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
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2521 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2522 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2524 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2525 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2530 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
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
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2590 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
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
  have Z2640 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2652 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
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
  have Z2731 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2738 := (m.upC 52 0 [48, 36, 20] (by decide))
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
  have Z2807 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2809 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2812 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2813 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2815 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2828 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2829 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2832 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2838 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2853 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2854 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2856 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2857 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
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
  have Z2962 := (m.upC 56 1 [48, 24] (by decide))
  have Z2963 := (m.upC 56 1 [40, 24] (by decide))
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
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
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
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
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
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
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
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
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
  have Z3927 := (m.poolC true [35] [2, 4] 1 0 (by decide))
  have Z3939 := (m.poolC true [42] [2, 4] 1 0 (by decide))
  have Z3955 := (m.poolC true [50] [2, 4] 1 0 (by decide))
  have Z3974 := (m.poolC true [11, 13] [2] 1 0 (by decide))
  have Z3975 := (m.poolC true [11, 13] [4] 0 0 (by decide))
  have Z3976 := (m.poolC true [11, 13] [4] 0 1 (by decide))
  have Z3978 := (m.poolC true [11, 19] [2] 1 0 (by decide))
  have Z3980 := (m.poolC true [11, 19] [4] 0 1 (by decide))
  have Z3990 := (m.poolC true [11, 26] [2] 1 0 (by decide))
  have Z3992 := (m.poolC true [11, 26] [4] 0 1 (by decide))
  have Z3994 := (m.poolC true [11, 28] [2] 1 0 (by decide))
  have Z3996 := (m.poolC true [11, 28] [4] 0 1 (by decide))
  have Z3998 := (m.poolC true [11, 31] [2] 1 0 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4006 := (m.poolC true [11, 37] [2] 1 0 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4018 := (m.poolC true [11, 44] [2] 1 0 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4024 := (m.poolC true [11, 47] [4] 0 1 (by decide))
  have Z4026 := (m.poolC true [11, 49] [2] 1 0 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4034 := (m.poolC true [11, 52] [2] 1 0 (by decide))
  have Z4038 := (m.poolC true [11, 55] [2] 1 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4044 := (m.poolC true [11, 59] [4] 0 1 (by decide))
  have Z4050 := (m.poolC true [13, 19] [2] 1 0 (by decide))
  have Z4062 := (m.poolC true [13, 26] [2] 1 0 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4066 := (m.poolC true [13, 28] [2] 1 0 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4069 := (m.poolC true [13, 31] [2] 0 0 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4072 := (m.poolC true [13, 31] [4] 0 1 (by decide))
  have Z4074 := (m.poolC true [13, 35] [2] 1 0 (by decide))
  have Z4078 := (m.poolC true [13, 37] [2] 1 0 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4086 := (m.poolC true [13, 42] [2] 1 0 (by decide))
  have Z4088 := (m.poolC true [13, 42] [4] 0 1 (by decide))
  have Z4090 := (m.poolC true [13, 44] [2] 1 0 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4097 := (m.poolC true [13, 49] [2] 0 0 (by decide))
  have Z4098 := (m.poolC true [13, 49] [2] 1 0 (by decide))
  have Z4099 := (m.poolC true [13, 49] [4] 0 0 (by decide))
  have Z4100 := (m.poolC true [13, 49] [4] 0 1 (by decide))
  have Z4102 := (m.poolC true [13, 50] [2] 1 0 (by decide))
  have Z4103 := (m.poolC true [13, 50] [4] 0 0 (by decide))
  have Z4110 := (m.poolC true [13, 55] [2] 1 0 (by decide))
  have Z4112 := (m.poolC true [13, 55] [4] 0 1 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4130 := (m.poolC true [19, 26] [2] 1 0 (by decide))
  have Z4132 := (m.poolC true [19, 26] [4] 0 1 (by decide))
  have Z4134 := (m.poolC true [19, 28] [2] 1 0 (by decide))
  have Z4136 := (m.poolC true [19, 28] [4] 0 1 (by decide))
  have Z4138 := (m.poolC true [19, 31] [2] 1 0 (by decide))
  have Z4142 := (m.poolC true [19, 35] [2] 1 0 (by decide))
  have Z4146 := (m.poolC true [19, 37] [2] 1 0 (by decide))
  have Z4150 := (m.poolC true [19, 41] [2] 1 0 (by decide))
  have Z4154 := (m.poolC true [19, 42] [2] 1 0 (by decide))
  have Z4156 := (m.poolC true [19, 42] [4] 0 1 (by decide))
  have Z4158 := (m.poolC true [19, 44] [2] 1 0 (by decide))
  have Z4162 := (m.poolC true [19, 47] [2] 1 0 (by decide))
  have Z4166 := (m.poolC true [19, 49] [2] 1 0 (by decide))
  have Z4167 := (m.poolC true [19, 49] [4] 0 0 (by decide))
  have Z4168 := (m.poolC true [19, 49] [4] 0 1 (by decide))
  have Z4170 := (m.poolC true [19, 50] [2] 1 0 (by decide))
  have Z4172 := (m.poolC true [19, 50] [4] 0 1 (by decide))
  have Z4174 := (m.poolC true [19, 52] [2] 1 0 (by decide))
  have Z4176 := (m.poolC true [19, 52] [4] 0 1 (by decide))
  have Z4178 := (m.poolC true [19, 55] [2] 1 0 (by decide))
  have Z4180 := (m.poolC true [19, 55] [4] 0 1 (by decide))
  have Z4182 := (m.poolC true [19, 59] [2] 1 0 (by decide))
  have Z4314 := (m.poolC true [26, 28] [2] 1 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4318 := (m.poolC true [26, 31] [2] 1 0 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4326 := (m.poolC true [26, 37] [2] 1 0 (by decide))
  have Z4328 := (m.poolC true [26, 37] [4] 0 1 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4338 := (m.poolC true [26, 44] [2] 1 0 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4346 := (m.poolC true [26, 49] [2] 1 0 (by decide))
  have Z4348 := (m.poolC true [26, 49] [4] 0 1 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4351 := (m.poolC true [26, 50] [4] 0 0 (by decide))
  have Z4353 := (m.poolC true [26, 52] [2] 0 0 (by decide))
  have Z4354 := (m.poolC true [26, 52] [2] 1 0 (by decide))
  have Z4355 := (m.poolC true [26, 52] [4] 0 0 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4358 := (m.poolC true [26, 55] [2] 1 0 (by decide))
  have Z4360 := (m.poolC true [26, 55] [4] 0 1 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4372 := (m.poolC true [28, 31] [4] 0 1 (by decide))
  have Z4374 := (m.poolC true [28, 35] [2] 1 0 (by decide))
  have Z4380 := (m.poolC true [28, 37] [4] 0 1 (by decide))
  have Z4382 := (m.poolC true [28, 41] [2] 1 0 (by decide))
  have Z4386 := (m.poolC true [28, 42] [2] 1 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4394 := (m.poolC true [28, 47] [2] 1 0 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4397 := (m.poolC true [28, 49] [2] 0 0 (by decide))
  have Z4398 := (m.poolC true [28, 49] [2] 1 0 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4400 := (m.poolC true [28, 49] [4] 0 1 (by decide))
  have Z4403 := (m.poolC true [28, 50] [4] 0 0 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4410 := (m.poolC true [28, 55] [2] 1 0 (by decide))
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
  have Z4435 := (m.poolC true [31, 42] [4] 0 0 (by decide))
  have Z4438 := (m.poolC true [31, 44] [2] 1 0 (by decide))
  have Z4440 := (m.poolC true [31, 44] [4] 0 1 (by decide))
  have Z4442 := (m.poolC true [31, 47] [2] 1 0 (by decide))
  have Z4445 := (m.poolC true [31, 49] [2] 0 0 (by decide))
  have Z4446 := (m.poolC true [31, 49] [2] 1 0 (by decide))
  have Z4447 := (m.poolC true [31, 49] [4] 0 0 (by decide))
  have Z4448 := (m.poolC true [31, 49] [4] 0 1 (by decide))
  have Z4450 := (m.poolC true [31, 50] [2] 1 0 (by decide))
  have Z4451 := (m.poolC true [31, 50] [4] 0 0 (by decide))
  have Z4453 := (m.poolC true [31, 52] [2] 0 0 (by decide))
  have Z4455 := (m.poolC true [31, 52] [4] 0 0 (by decide))
  have Z4456 := (m.poolC true [31, 52] [4] 0 1 (by decide))
  have Z4458 := (m.poolC true [31, 55] [2] 1 0 (by decide))
  have Z4460 := (m.poolC true [31, 55] [4] 0 1 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4470 := (m.poolC true [35, 37] [2] 1 0 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4482 := (m.poolC true [35, 44] [2] 1 0 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4492 := (m.poolC true [35, 49] [4] 0 1 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4495 := (m.poolC true [35, 50] [4] 0 0 (by decide))
  have Z4502 := (m.poolC true [35, 55] [2] 1 0 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4518 := (m.poolC true [37, 42] [2] 1 0 (by decide))
  have Z4526 := (m.poolC true [37, 47] [2] 1 0 (by decide))
  have Z4529 := (m.poolC true [37, 49] [2] 0 0 (by decide))
  have Z4530 := (m.poolC true [37, 49] [2] 1 0 (by decide))
  have Z4531 := (m.poolC true [37, 49] [4] 0 0 (by decide))
  have Z4532 := (m.poolC true [37, 49] [4] 0 1 (by decide))
  have Z4535 := (m.poolC true [37, 50] [4] 0 0 (by decide))
  have Z4542 := (m.poolC true [37, 55] [2] 1 0 (by decide))
  have Z4546 := (m.poolC true [37, 59] [2] 1 0 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4566 := (m.poolC true [41, 49] [2] 1 0 (by decide))
  have Z4568 := (m.poolC true [41, 49] [4] 0 1 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4571 := (m.poolC true [41, 50] [4] 0 0 (by decide))
  have Z4578 := (m.poolC true [41, 55] [2] 1 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4598 := (m.poolC true [42, 49] [2] 1 0 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4603 := (m.poolC true [42, 50] [4] 0 0 (by decide))
  have Z4610 := (m.poolC true [42, 55] [2] 1 0 (by decide))
  have Z4612 := (m.poolC true [42, 55] [4] 0 1 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4616 := (m.poolC true [42, 59] [4] 0 1 (by decide))
  have Z4622 := (m.poolC true [44, 47] [2] 1 0 (by decide))
  have Z4625 := (m.poolC true [44, 49] [2] 0 0 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4628 := (m.poolC true [44, 49] [4] 0 1 (by decide))
  have Z4631 := (m.poolC true [44, 50] [4] 0 0 (by decide))
  have Z4638 := (m.poolC true [44, 55] [2] 1 0 (by decide))
  have Z4642 := (m.poolC true [44, 59] [2] 1 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [4] 0 1 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4655 := (m.poolC true [47, 50] [4] 0 0 (by decide))
  have Z4658 := (m.poolC true [47, 52] [2] 1 0 (by decide))
  have Z4662 := (m.poolC true [47, 55] [2] 1 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4674 := (m.poolC true [49, 50] [2] 1 0 (by decide))
  have Z4675 := (m.poolC true [49, 50] [4] 0 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [4] 0 1 (by decide))
  have Z4680 := (m.poolC true [49, 52] [4] 0 1 (by decide))
  have Z4681 := (m.poolC true [49, 55] [2] 0 0 (by decide))
  have Z4682 := (m.poolC true [49, 55] [2] 1 0 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4684 := (m.poolC true [49, 55] [4] 0 1 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4695 := (m.poolC true [50, 52] [4] 0 0 (by decide))
  have Z4696 := (m.poolC true [50, 52] [4] 0 1 (by decide))
  have Z4698 := (m.poolC true [50, 55] [2] 1 0 (by decide))
  have Z4699 := (m.poolC true [50, 55] [4] 0 0 (by decide))
  have Z4700 := (m.poolC true [50, 55] [4] 0 1 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4710 := (m.poolC true [52, 55] [2] 1 0 (by decide))
  have Z4714 := (m.poolC true [52, 59] [2] 1 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4722 := (m.poolC true [55, 59] [2] 1 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z4733 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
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
  have Z4747 := (m.poolC true [11, 13, 52] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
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
  have Z4799 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [11, 26, 52] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [11, 28, 49] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [11, 28, 50] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [11, 28, 52] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [11, 31, 50] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [11, 31, 52] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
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
  have Z4906 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [13, 19, 52] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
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
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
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
  have Z5117 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [19, 31, 52] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [19, 41, 50] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [19, 41, 52] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [19, 42, 49] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [19, 42, 52] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [19, 44, 49] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [19, 49, 52] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 52] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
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
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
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
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [28, 42, 50] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 52] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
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
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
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
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 52, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 52] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 52, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 52] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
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
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 23, 46] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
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
  have Z6884 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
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
  have Z6902 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 36] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 36] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [10, 12, 39] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [10, 12, 51] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 20, 43] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 36, 43] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [10, 36, 51] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [12, 18, 39] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [12, 18, 43] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [12, 18, 51] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 30, 39] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [12, 33, 43] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [12, 34, 43] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 36, 43] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 36] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 20, 34] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 20, 43] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 36, 39] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 36, 43] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [20, 34, 43] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [20, 36, 43] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [23, 30, 34] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [23, 36, 43] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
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
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 36, 43] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 36, 43] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [36, 43, 46] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [36, 51, 54] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  intro h28 h30 h44 h46 h50 h52 h54 h61 h64 h74 h84 h86 h90 h94 h108 h123 h127 h128
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := posOk (f:=f) (i:=30) ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mpr h30)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := negOk (f:=f) (i:=54) (fun eq => h54 ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := posOk (f:=f) (i:=86) ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mpr h86)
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
  have u22 := (R u86 Z1076 86)
  have u26 := (R u90 Z1288 90)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u58 := (R u62 (R u30 Z3190 30) 62)
  have u63 := (R u127 Z3211 127)
  have u122 := (R u126 (R u121 (R u90 Z2998 90) 121) 126)
  have u125 := (R u127 (R u126 (R u121 Z3151 121) 126) 127)
  have good : Claims4 f s35038 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3707,(R (R (R Z7484 u44 44) u52 52) u108 108),(R u1 Z4 1)⟩,⟨Z803,(R Z4650 u50 50),Z803,Z803⟩,⟨Z1788,(R (R Z5178 u50 50) u84 84),Z1788,Z1788⟩,⟨(R u121 Z2538 121),(R Z5853 u50 50),(R u121 Z2538 121),(R u121 Z2538 121)⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),Z3895,(R (R Z7757 u28 28) u52 52),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u86 Z1105 86),Z4815,(R u86 Z1105 86),(R u86 Z1105 86)⟩,⟨Z1951,Z5510,Z1951,Z1951⟩,⟨(R (R Z2743 u54 54) u61 61),(R (R (R Z6879 u44 44) u52 52) u108 108),(R (R Z2743 u54 54) u61 61),(R (R Z2743 u54 54) u61 61)⟩⟩,⟨⟨(R u65 Z430 65),(R Z4156 u84 84),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1341,(R Z4918 u84 84),Z1341,Z1341⟩,⟨Z2073,Z5596,Z2073,Z2073⟩,⟨(R Z2930 u128 128),(R Z7056 u74 74),(R Z2930 u128 128),(R Z2930 u128 128)⟩⟩,⟨⟨Z652,Z4434,Z652,Z652⟩,⟨Z1600,Z5040,Z1600,Z1600⟩,⟨Z2334,Z5714,Z2334,Z2334⟩,⟨Z3418,Z7278,Z3418,Z3418⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3754,(R Z7586 u52 52),(R u65 Z27 65)⟩,⟨(R u65 Z851 65),(R Z4686 u50 50),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1817,Z5432,Z1817,Z1817⟩,⟨(R Z2607 u122 122),(R (R Z6738 u28 28) u74 74),(R Z2607 u122 122),(R Z2607 u122 122)⟩⟩,⟨⟨(R u86 Z293 86),Z3998,(R (R Z7804 u44 44) u108 108),(R u86 Z293 86)⟩,⟨(R u7 Z1137 7),Z4835,(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨Z1973,Z5533,Z1973,Z1973⟩,⟨(R u126 (R u86 Z2807 86) 126),Z6912,(R u126 (R u86 Z2807 86) 126),(R u126 (R u86 Z2807 86) 126)⟩⟩,⟨⟨Z512,Z4322,Z512,Z512⟩,⟨(R Z1391 u123 123),Z4968,(R Z1391 u123 123),(R Z1391 u123 123)⟩,⟨(R u57 Z2099 57),Z5615,(R u57 Z2099 57),(R u57 Z2099 57)⟩,⟨(R u57 Z3033 57),(R (R (R Z7124 u44 44) u74 74) u108 108),(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨(R Z702 u94 94),Z4462,(R Z702 u94 94),(R Z702 u94 94)⟩,⟨(R u1 Z1669 1),(R Z5100 u84 84),(R u1 Z1669 1),(R u1 Z1669 1)⟩,⟨(R u126 Z2393 126),Z5758,(R u126 Z2393 126),(R u126 Z2393 126)⟩,⟨Z3472,(R Z7305 u52 52),Z3472,Z3472⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3805,(R (R (R Z7648 u28 28) u44 44) u108 108),(R u65 Z62 65)⟩,⟨Z919,Z4740,Z919,Z919⟩,⟨Z1860,Z5460,Z1860,Z1860⟩,⟨Z2649,(R Z6796 u28 28),Z2649,Z2649⟩⟩,⟨⟨(R u71 Z332 71),Z4064,(R (R Z7843 u44 44) u108 108),(R u71 Z332 71)⟩,⟨Z1182,Z4865,Z1182,Z1182⟩,⟨(R u71 Z2012 71),Z5552,(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨(R u127 Z2853 127),(R (R Z6942 u44 44) u108 108),(R u127 Z2853 127),(R u127 Z2853 127)⟩⟩,⟨⟨Z551,Z4358,Z551,Z551⟩,⟨(R u30 Z1453 30),Z4986,(R u30 Z1453 30),(R u30 Z1453 30)⟩,⟨(R (R Z2183 u108 108) u122 122),Z5636,(R (R Z2183 u108 108) u122 122),(R (R Z2183 u108 108) u122 122)⟩,⟨(R (R u127 (R (R Z3260 u123 123) u125 125) 127) u128 128),Z7182,(R (R u127 (R (R Z3260 u123 123) u125 125) 127) u128 128),(R (R u127 (R (R Z3260 u123 123) u125 125) 127) u128 128)⟩⟩,⟨⟨(R u71 Z739 71),(R Z4530 u50 50),(R u71 Z739 71),(R u71 Z739 71)⟩,⟨Z1723,(R Z5120 u84 84),Z1723,Z1723⟩,⟨(R u127 Z2437 127),Z5786,(R u127 Z2437 127),(R u127 Z2437 127)⟩,⟨Z3545,Z7400,Z3545,Z3545⟩⟩⟩,⟨⟨⟨Z141,Z3833,(R Z7716 u52 52),Z141⟩,⟨Z982,(R Z4759 u84 84),Z982,Z982⟩,⟨Z1909,Z5485,Z1909,Z1909⟩,⟨Z2703,(R (R Z6846 u28 28) u52 52),Z2703,Z2703⟩⟩,⟨⟨(R u71 Z364 71),(R Z4100 u50 50),(R u71 Z364 71),(R u71 Z364 71)⟩,⟨(R u57 Z1250 57),(R Z4892 u50 50),(R u57 Z1250 57),(R u57 Z1250 57)⟩,⟨Z2046,(R Z5572 u50 50),Z2046,Z2046⟩,⟨(R (R (R Z2900 u52 52) u54 54) u64 64),(R (R Z7018 u44 44) u108 108),(R (R (R Z2900 u52 52) u54 54) u64 64),(R (R (R Z2900 u52 52) u54 54) u64 64)⟩⟩,⟨⟨(R (R Z598 u74 74) u108 108),Z4403,(R (R Z598 u74 74) u108 108),(R (R Z598 u74 74) u108 108)⟩,⟨Z1554,Z5018,Z1554,Z1554⟩,⟨(R (R Z2239 u108 108) u123 123),Z5668,(R (R Z2239 u108 108) u123 123),(R (R Z2239 u108 108) u123 123)⟩,⟨Z3355,(R (R Z7244 u44 44) u108 108),Z3355,Z3355⟩⟩,⟨⟨Z779,Z4594,Z779,Z779⟩,⟨Z1756,(R (R Z5151 u50 50) u84 84),Z1756,Z1756⟩,⟨Z2484,Z5812,Z2484,Z2484⟩,⟨Z3616,(R Z7446 u28 28),Z3616,Z3616⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3713,(R (R Z7497 u44 44) u108 108),(R u1 Z13 1)⟩,⟨Z807,Z4658,Z807,Z807⟩,⟨Z1794,(R Z5188 u84 84),Z1794,Z1794⟩,⟨(R u121 Z2547 121),(R Z5858 u50 50),(R u121 Z2547 121),(R u121 Z2547 121)⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),Z3927,(R (R (R (R Z7764 u28 28) u44 44) u52 52) u108 108),(R u71 (R u65 Z233 65) 71)⟩,⟨(R u86 Z1114 86),Z4819,(R u86 Z1114 86),(R u86 Z1114 86)⟩,⟨Z1955,(R Z5515 u50 50),Z1955,Z1955⟩,⟨Z2757,(R Z6888 u74 74),Z2757,Z2757⟩⟩,⟨⟨Z453,(R (R Z4167 u50 50) u84 84),Z453,Z453⟩,⟨(R Z1363 u28 28),Z4954,(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨Z2077,Z5601,Z2077,Z2077⟩,⟨(R u57 Z2945 57),(R Z7068 u74 74),(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨Z657,Z4442,Z657,Z657⟩,⟨(R (R Z1631 u28 28) u64 64),(R Z5045 u50 50),(R (R Z1631 u28 28) u64 64),(R (R Z1631 u28 28) u64 64)⟩,⟨(R Z2344 u125 125),Z5723,(R Z2344 u125 125),(R Z2344 u125 125)⟩,⟨Z3427,(R Z7285 u52 52),Z3427,Z3427⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3759,(R Z7603 u52 52),(R u65 Z31 65)⟩,⟨Z864,Z4699,Z864,Z864⟩,⟨Z1825,(R Z5437 u50 50),Z1825,Z1825⟩,⟨(R Z2612 u122 122),Z6759,(R Z2612 u122 122),(R Z2612 u122 122)⟩⟩,⟨⟨(R u71 Z319 71),Z4014,(R (R (R Z7813 u44 44) u52 52) u108 108),(R u71 Z319 71)⟩,⟨(R u7 Z1146 7),Z4840,(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z1977,Z5537,Z1977,Z1977⟩,⟨(R u126 Z2815 126),Z6919,(R u126 Z2815 126),(R u126 Z2815 126)⟩⟩,⟨⟨Z523,Z4334,Z523,Z523⟩,⟨(R u90 Z1423 90),Z4972,(R u90 Z1423 90),(R u90 Z1423 90)⟩,⟨(R u121 Z2119 121),Z5620,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R (R (R (R Z3094 u28 28) u44 44) u58 58) u64 64),(R (R (R Z7141 u44 44) u74 74) u108 108),(R (R (R (R Z3094 u28 28) u44 44) u58 58) u64 64),(R (R (R (R Z3094 u28 28) u44 44) u58 58) u64 64)⟩⟩,⟨⟨(R u7 Z707 7),Z4478,(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R u65 Z1694 65),(R Z5105 u84 84),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2402,Z5765,Z2402,Z2402⟩,⟨Z3498,Z7337,Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3818,(R (R Z7669 u44 44) u108 108),(R u65 Z68 65)⟩,⟨Z932,Z4744,Z932,Z932⟩,⟨Z1867,Z5468,Z1867,Z1867⟩,⟨Z2658,Z6813,Z2658,Z2658⟩⟩,⟨⟨(R u7 Z336 7),Z4071,(R (R (R Z7851 u44 44) u52 52) u108 108),(R u7 Z336 7)⟩,⟨(R Z1206 u22 22),Z4876,(R Z1206 u22 22),(R Z1206 u22 22)⟩,⟨(R u71 Z2019 71),Z5556,(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨Z2858,(R (R Z6978 u44 44) u108 108),Z2858,Z2858⟩⟩,⟨⟨(R (R Z570 u28 28) u44 44),Z4372,(R (R Z570 u28 28) u44 44),(R (R Z570 u28 28) u44 44)⟩,⟨Z1484,Z4992,Z1484,Z1484⟩,⟨(R (R (R Z2188 u74 74) u108 108) u122 122),(R Z5641 u50 50),(R (R (R Z2188 u74 74) u108 108) u122 122),(R (R (R Z2188 u74 74) u108 108) u122 122)⟩,⟨Z3318,Z7195,Z3318,Z3318⟩⟩,⟨⟨(R u71 Z746 71),Z4542,(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1740,(R Z5125 u84 84),Z1740,Z1740⟩,⟨(R u127 Z2441 127),Z5793,(R u127 Z2441 127),(R u127 Z2441 127)⟩,⟨Z3572,(R Z7413 u28 28),Z3572,Z3572⟩⟩⟩,⟨⟨⟨Z164,Z3854,(R (R (R Z7728 u44 44) u52 52) u108 108),Z164⟩,⟨(R (R Z996 u28 28) u52 52),(R Z4763 u84 84),(R (R Z996 u28 28) u52 52),(R (R Z996 u28 28) u52 52)⟩,⟨Z1921,Z5492,Z1921,Z1921⟩,⟨Z2713,Z6858,Z2713,Z2713⟩⟩,⟨⟨(R u71 Z368 71),Z4112,(R u71 Z368 71),(R u71 Z368 71)⟩,⟨(R u121 (R u90 Z1270 90) 121),Z4901,(R u121 (R u90 Z1270 90) 121),(R u121 (R u90 Z1270 90) 121)⟩,⟨Z2057,Z5578,Z2057,Z2057⟩,⟨Z2908,(R (R Z7027 u44 44) u108 108),Z2908,Z2908⟩⟩,⟨⟨Z626,Z4414,Z626,Z626⟩,⟨(R Z1579 u63 63),(R Z5023 u50 50),(R Z1579 u63 63),(R Z1579 u63 63)⟩,⟨Z2306,Z5678,Z2306,Z2306⟩,⟨Z3375,(R (R (R Z7253 u28 28) u44 44) u108 108),Z3375,Z3375⟩⟩,⟨⟨Z788,Z4610,Z788,Z788⟩,⟨Z1760,(R Z5155 u84 84),Z1760,Z1760⟩,⟨(R (R Z2503 u108 108) u128 128),(R Z5823 u50 50),(R (R Z2503 u108 108) u128 128),(R (R Z2503 u108 108) u128 128)⟩,⟨Z3632,Z7454,Z3632,Z3632⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3721,(R Z7520 u52 52),(R u1 Z18 1)⟩,⟨(R u1 Z814 1),(R Z4674 u50 50),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1802,Z5421,Z1802,Z1802⟩,⟨Z2556,Z6715,Z2556,Z2556⟩⟩,⟨⟨(R Z270 u22 22),Z3975,(R (R Z7772 u44 44) u108 108),(R Z270 u22 22)⟩,⟨(R (R u86 Z1123 86) u94 94),Z4823,(R (R u86 Z1123 86) u94 94),(R (R u86 Z1123 86) u94 94)⟩,⟨Z1962,Z5519,Z1962,Z1962⟩,⟨(R Z2766 u125 125),(R Z6894 u74 74),(R Z2766 u125 125),(R Z2766 u125 125)⟩⟩,⟨⟨Z462,(R Z4174 u84 84),Z462,Z462⟩,⟨Z1370,Z4958,Z1370,Z1370⟩,⟨Z2081,Z5606,Z2081,Z2081⟩,⟨(R u121 Z2961 121),(R Z7073 u74 74),(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R u30 Z664 30),(R Z4448 u50 50),(R u30 Z664 30),(R u30 Z664 30)⟩,⟨Z1649,Z5054,Z1649,Z1649⟩,⟨(R u126 Z2377 126),(R Z5738 u50 50),(R u126 Z2377 126),(R u126 Z2377 126)⟩,⟨Z3437,(R Z7290 u52 52),Z3437,Z3437⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3763,(R (R Z7614 u44 44) u108 108),(R u1 Z36 1)⟩,⟨(R (R (R Z889 u22 22) u26 26) u50 50),Z4714,(R (R (R Z889 u22 22) u26 26) u50 50),(R (R (R Z889 u22 22) u26 26) u50 50)⟩,⟨(R (R Z1844 u44 44) u52 52),Z5441,(R (R Z1844 u44 44) u52 52),(R (R Z1844 u44 44) u52 52)⟩,⟨Z2632,Z6764,Z2632,Z2632⟩⟩,⟨⟨(R u71 Z324 71),(R Z4026 u50 50),(R (R Z7823 u44 44) u108 108),(R u71 Z324 71)⟩,⟨(R u71 Z1163 71),Z4847,(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R u7 Z1987 7),Z5543,(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨Z2826,Z6926,Z2826,Z2826⟩⟩,⟨⟨Z540,(R Z4346 u50 50),Z540,Z540⟩,⟨Z1430,Z4976,Z1430,Z1430⟩,⟨(R u121 Z2126 121),Z5625,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R (R (R (R Z3120 u108 108) u122 122) u123 123) u128 128),(R (R (R Z7154 u44 44) u74 74) u108 108),(R (R (R (R Z3120 u108 108) u122 122) u123 123) u128 128),(R (R (R (R Z3120 u108 108) u122 122) u123 123) u128 128)⟩⟩,⟨⟨(R u7 Z716 7),(R Z4492 u50 50),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R u65 Z1701 65),(R (R Z5109 u50 50) u84 84),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨Z2408,Z5772,Z2408,Z2408⟩,⟨Z3509,(R (R Z7366 u44 44) u108 108),Z3509,Z3509⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3825,(R (R (R Z7693 u28 28) u44 44) u108 108),(R u7 (R u1 Z89 1) 7)⟩,⟨Z958,Z4748,Z958,Z958⟩,⟨Z1871,Z5473,Z1871,Z1871⟩,⟨(R Z2664 u123 123),(R (R Z6825 u44 44) u108 108),(R Z2664 u123 123),(R Z2664 u123 123)⟩⟩,⟨⟨(R u7 Z340 7),Z4082,(R u7 Z340 7),(R u7 Z340 7)⟩,⟨Z1217,(R Z4883 u50 50),Z1217,Z1217⟩,⟨Z2030,Z5562,Z2030,Z2030⟩,⟨(R u127 Z2865 127),(R Z6995 u28 28),(R u127 Z2865 127),(R u127 Z2865 127)⟩⟩,⟨⟨Z578,Z4386,Z578,Z578⟩,⟨(R (R Z1496 u94 94) u125 125),Z5003,(R (R Z1496 u94 94) u125 125),(R (R Z1496 u94 94) u125 125)⟩,⟨(R Z2210 u44 44),Z5648,(R Z2210 u44 44),(R Z2210 u44 44)⟩,⟨Z3325,Z7216,Z3325,Z3325⟩⟩,⟨⟨Z758,(R Z4566 u50 50),Z758,Z758⟩,⟨Z1746,(R Z5139 u84 84),Z1746,Z1746⟩,⟨Z2449,Z5800,Z2449,Z2449⟩,⟨Z3595,(R Z7421 u52 52),Z3595,Z3595⟩⟩⟩,⟨⟨⟨Z189,Z3861,(R Z7742 u28 28),Z189⟩,⟨(R u86 Z1051 86),Z4799,(R u86 Z1051 86),(R u86 Z1051 86)⟩,⟨Z1925,(R Z5497 u50 50),Z1925,Z1925⟩,⟨(R Z2717 u84 84),(R (R Z6865 u44 44) u108 108),(R Z2717 u84 84),(R Z2717 u84 84)⟩⟩,⟨⟨Z387,(R Z4132 u84 84),Z387,Z387⟩,⟨(R u121 Z1277 121),(R Z4909 u84 84),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2062,Z5587,Z2062,Z2062⟩,⟨Z2916,(R Z7036 u52 52),Z2916,Z2916⟩⟩,⟨⟨Z632,Z4423,Z632,Z632⟩,⟨(R u127 Z1586 127),Z5029,(R u127 Z1586 127),(R u127 Z1586 127)⟩,⟨(R (R Z2319 u46 46) u61 61),(R Z5693 u50 50),(R (R Z2319 u46 46) u61 61),(R (R Z2319 u46 46) u61 61)⟩,⟨Z3384,Z7265,Z3384,Z3384⟩⟩,⟨⟨Z795,Z4622,Z795,Z795⟩,⟨Z1764,(R Z5162 u84 84),Z1764,Z1764⟩,⟨Z2507,Z5833,Z2507,Z2507⟩,⟨Z3649,(R Z7466 u52 52),Z3649,Z3649⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3737,(R (R (R Z7562 u44 44) u52 52) u108 108),(R u65 Z22 65)⟩,⟨(R u65 Z843 65),(R Z4681 u50 50),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1813,(R Z5425 u50 50),Z1813,Z1813⟩,⟨Z2598,Z6726,Z2598,Z2598⟩⟩,⟨⟨(R u86 Z289 86),Z3990,(R (R Z7787 u44 44) u108 108),(R u86 Z289 86)⟩,⟨(R (R u86 Z1128 86) u94 94),Z4831,(R (R u86 Z1128 86) u94 94),(R (R u86 Z1128 86) u94 94)⟩,⟨Z1968,(R Z5526 u50 50),Z1968,Z1968⟩,⟨(R Z2771 u125 125),Z6901,(R Z2771 u125 125),(R Z2771 u125 125)⟩⟩,⟨⟨Z499,(R Z4182 u84 84),Z499,Z499⟩,⟨Z1378,Z4962,Z1378,Z1378⟩,⟨(R u57 Z2089 57),(R Z5611 u50 50),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u57 Z3020 57),(R (R Z7080 u52 52) u74 74),(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨Z687,Z4455,Z687,Z687⟩,⟨(R (R Z1656 u94 94) u128 128),(R (R Z5096 u50 50) u84 84),(R (R Z1656 u94 94) u128 128),(R (R Z1656 u94 94) u128 128)⟩,⟨(R u126 Z2386 126),Z5748,(R u126 Z2386 126),(R u126 Z2386 126)⟩,⟨Z3446,Z7295,Z3446,Z3446⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3786,(R (R Z7627 u44 44) u108 108),(R u1 Z40 1)⟩,⟨(R u90 (R u86 Z907 86) 90),(R Z4733 u84 84),(R u90 (R u86 Z907 86) 90),(R u90 (R u86 Z907 86) 90)⟩,⟨Z1850,Z5451,Z1850,Z1850⟩,⟨Z2640,Z6782,Z2640,Z2640⟩⟩,⟨⟨(R u71 Z328 71),Z4042,(R (R Z7829 u44 44) u108 108),(R u71 Z328 71)⟩,⟨(R u71 Z1171 71),Z4857,(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R u7 Z1996 7),Z5547,(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨Z2838,Z6934,Z2838,Z2838⟩⟩,⟨⟨Z545,Z4353,Z545,Z545⟩,⟨(R Z1445 u84 84),Z4981,(R Z1445 u84 84),(R Z1445 u84 84)⟩,⟨(R (R (R Z2157 u44 44) u46 46) u58 58),Z5630,(R (R (R Z2157 u44 44) u46 46) u58 58),(R (R (R Z2157 u44 44) u46 46) u58 58)⟩,⟨(R (R u126 (R (R (R Z3210 u94 94) u122 122) u125 125) 126) u128 128),(R (R Z7165 u52 52) u74 74),(R (R u126 (R (R (R Z3210 u94 94) u122 122) u125 125) 126) u128 128),(R (R u126 (R (R (R Z3210 u94 94) u122 122) u125 125) 126) u128 128)⟩⟩,⟨⟨(R u7 Z723 7),Z4506,(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1712,(R Z5113 u84 84),Z1712,Z1712⟩,⟨(R u127 Z2430 127),(R Z5777 u50 50),(R u127 Z2430 127),(R u127 Z2430 127)⟩,⟨Z3517,(R (R Z7379 u44 44) u108 108),Z3517,Z3517⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3829,(R Z7703 u52 52),(R u71 (R u65 Z115 65) 71)⟩,⟨(R Z968 u84 84),(R Z4755 u84 84),(R Z968 u84 84),(R Z968 u84 84)⟩,⟨Z1900,Z5478,Z1900,Z1900⟩,⟨Z2695,Z6836,Z2695,Z2695⟩⟩,⟨⟨(R u7 Z344 7),Z4092,(R u7 Z344 7),(R u7 Z344 7)⟩,⟨Z1228,Z4887,Z1228,Z1228⟩,⟨Z2041,Z5567,Z2041,Z2041⟩,⟨Z2874,(R (R Z7005 u44 44) u108 108),Z2874,Z2874⟩⟩,⟨⟨(R (R Z594 u74 74) u108 108),(R Z4397 u50 50),(R (R Z594 u74 74) u108 108),(R (R Z594 u74 74) u108 108)⟩,⟨(R u62 (R u30 Z1510 30) 62),Z5012,(R u62 (R u30 Z1510 30) 62),(R u62 (R u30 Z1510 30) 62)⟩,⟨Z2228,(R Z5657 u50 50),Z2228,Z2228⟩,⟨Z3339,Z7224,Z3339,Z3339⟩⟩,⟨⟨Z774,Z4578,Z774,Z774⟩,⟨Z1752,(R Z5145 u84 84),Z1752,Z1752⟩,⟨(R (R (R Z2477 u44 44) u46 46) u64 64),(R Z5805 u50 50),(R (R (R Z2477 u44 44) u46 46) u64 64),(R (R (R Z2477 u44 44) u46 46) u64 64)⟩,⟨Z3603,Z7437,Z3603,Z3603⟩⟩⟩,⟨⟨⟨Z194,Z3866,(R (R (R Z7750 u28 28) u44 44) u108 108),Z194⟩,⟨(R u86 Z1058 86),Z4809,(R u86 Z1058 86),(R u86 Z1058 86)⟩,⟨(R (R Z1945 u46 46) u54 54),Z5503,(R (R Z1945 u46 46) u54 54),(R (R Z1945 u46 46) u54 54)⟩,⟨Z2735,(R (R Z6874 u44 44) u108 108),Z2735,Z2735⟩⟩,⟨⟨(R u1 Z402 1),(R Z4142 u84 84),(R u1 Z402 1),(R u1 Z402 1)⟩,⟨(R (R (R u90 Z1336 90) u94 94) u122 122),(R Z4914 u84 84),(R (R (R u90 Z1336 90) u94 94) u122 122),(R (R (R u90 Z1336 90) u94 94) u122 122)⟩,⟨Z2069,Z5591,Z2069,Z2069⟩,⟨(R Z2925 u128 128),(R (R (R Z7049 u44 44) u74 74) u108 108),(R Z2925 u128 128),(R Z2925 u128 128)⟩⟩,⟨⟨Z647,Z4428,Z647,Z647⟩,⟨(R u127 Z1594 127),(R Z5036 u50 50),(R u127 Z1594 127),(R u127 Z1594 127)⟩,⟨Z2323,Z5703,Z2323,Z2323⟩,⟨Z3390,(R Z7270 u52 52),Z3390,Z3390⟩⟩,⟨⟨Z799,Z4631,Z799,Z799⟩,⟨Z1773,(R Z5170 u84 84),Z1773,Z1773⟩,⟨(R u57 Z2524 57),(R Z5840 u50 50),(R u57 Z2524 57),(R u57 Z2524 57)⟩,⟨Z3656,Z7474,Z3656,Z3656⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3708,(R (R Z7485 u44 44) u108 108),(R u1 Z5 1)⟩,⟨Z804,(R Z4652 u50 50),Z804,Z804⟩,⟨Z1790,(R (R Z5179 u50 50) u84 84),Z1790,Z1790⟩,⟨(R u121 Z2541 121),(R Z5854 u50 50),(R u121 Z2541 121),(R u121 Z2541 121)⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),Z3899,(R (R (R Z7759 u28 28) u44 44) u108 108),(R u71 (R u65 Z221 65) 71)⟩,⟨(R u86 Z1106 86),Z4816,(R u86 Z1106 86),(R u86 Z1106 86)⟩,⟨Z1952,Z5511,Z1952,Z1952⟩,⟨(R (R Z2744 u54 54) u61 61),(R (R Z6880 u44 44) u108 108),(R (R Z2744 u54 54) u61 61),(R (R Z2744 u54 54) u61 61)⟩⟩,⟨⟨(R u65 Z431 65),(R Z4158 u84 84),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1355,(R Z4919 u84 84),Z1355,Z1355⟩,⟨Z2074,Z5598,Z2074,Z2074⟩,⟨(R u57 Z2939 57),(R Z7059 u74 74),(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨Z653,Z4435,Z653,Z653⟩,⟨Z1606,(R Z5042 u50 50),Z1606,Z1606⟩,⟨Z2336,Z5715,Z2336,Z2336⟩,⟨Z3422,(R (R Z7279 u44 44) u108 108),Z3422,Z3422⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3756,(R Z7592 u28 28),(R u65 Z28 65)⟩,⟨(R u65 Z853 65),Z4695,(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1818,Z5433,Z1818,Z1818⟩,⟨(R Z2608 u122 122),(R (R (R Z6744 u44 44) u74 74) u108 108),(R Z2608 u122 122),(R Z2608 u122 122)⟩⟩,⟨⟨Z295,Z4002,(R (R Z7808 u44 44) u108 108),Z295⟩,⟨(R u7 Z1139 7),Z4836,(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨Z1974,Z5534,Z1974,Z1974⟩,⟨(R u126 Z2809 126),(R (R Z6913 u44 44) u108 108),(R u126 Z2809 126),(R u126 Z2809 126)⟩⟩,⟨⟨Z514,Z4326,Z514,Z514⟩,⟨(R Z1392 u123 123),Z4969,(R Z1392 u123 123),(R Z1392 u123 123)⟩,⟨(R u121 Z2112 121),Z5617,(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨(R u57 Z3034 57),(R (R Z7126 u52 52) u74 74),(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨(R (R Z703 u74 74) u94 94),Z4464,(R (R Z703 u74 74) u94 94),(R (R Z703 u74 74) u94 94)⟩,⟨(R u1 Z1672 1),(R Z5102 u84 84),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R u126 Z2394 126),Z5759,(R u126 Z2394 126),(R u126 Z2394 126)⟩,⟨Z3489,Z7327,Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3806,(R (R Z7650 u28 28) u52 52),(R u65 Z64 65)⟩,⟨Z922,Z4741,Z922,Z922⟩,⟨Z1863,Z5461,Z1863,Z1863⟩,⟨Z2651,(R (R Z6802 u44 44) u108 108),Z2651,Z2651⟩⟩,⟨⟨(R u71 Z333 71),Z4066,(R (R (R Z7844 u44 44) u52 52) u108 108),(R u71 Z333 71)⟩,⟨Z1200,Z4866,Z1200,Z1200⟩,⟨(R u71 Z2013 71),(R Z5553 u50 50),(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨Z2854,Z6965,Z2854,Z2854⟩⟩,⟨⟨Z557,Z4360,Z557,Z557⟩,⟨(R u30 Z1455 30),Z4987,(R u30 Z1455 30),(R u30 Z1455 30)⟩,⟨(R (R (R Z2185 u74 74) u108 108) u122 122),(R Z5638 u50 50),(R (R (R Z2185 u74 74) u108 108) u122 122),(R (R (R Z2185 u74 74) u108 108) u122 122)⟩,⟨(R (R u127 (R Z3261 u125 125) 127) u128 128),Z7183,(R (R u127 (R Z3261 u125 125) 127) u128 128),(R (R u127 (R Z3261 u125 125) 127) u128 128)⟩⟩,⟨⟨(R u71 Z740 71),(R Z4531 u50 50),(R u71 Z740 71),(R u71 Z740 71)⟩,⟨Z1730,(R (R Z5121 u50 50) u84 84),Z1730,Z1730⟩,⟨Z2438,(R Z5790 u50 50),Z2438,Z2438⟩,⟨Z3546,Z7404,Z3546,Z3546⟩⟩⟩,⟨⟨⟨Z161,Z3835,(R (R Z7719 u44 44) u108 108),Z161⟩,⟨(R (R Z992 u28 28) u52 52),(R Z4760 u84 84),(R (R Z992 u28 28) u52 52),(R (R Z992 u28 28) u52 52)⟩,⟨Z1914,Z5486,Z1914,Z1914⟩,⟨Z2704,(R (R Z6852 u44 44) u108 108),Z2704,Z2704⟩⟩,⟨⟨(R u71 Z365 71),Z4102,(R u71 Z365 71),(R u71 Z365 71)⟩,⟨(R u57 Z1251 57),Z4895,(R u57 Z1251 57),(R u57 Z1251 57)⟩,⟨Z2047,(R Z5573 u50 50),Z2047,Z2047⟩,⟨(R (R Z2902 u54 54) u64 64),(R Z7020 u52 52),(R (R Z2902 u54 54) u64 64),(R (R Z2902 u54 54) u64 64)⟩⟩,⟨⟨Z599,Z4408,Z599,Z599⟩,⟨Z1564,Z5019,Z1564,Z1564⟩,⟨(R (R Z2240 u108 108) u123 123),Z5669,(R (R Z2240 u108 108) u123 123),(R (R Z2240 u108 108) u123 123)⟩,⟨Z3357,(R Z7246 u52 52),Z3357,Z3357⟩⟩,⟨⟨Z780,(R Z4598 u50 50),Z780,Z780⟩,⟨Z1757,(R Z5152 u84 84),Z1757,Z1757⟩,⟨Z2489,Z5814,Z2489,Z2489⟩,⟨Z3618,(R Z7448 u28 28),Z3618,Z3618⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3715,(R Z7499 u52 52),(R u1 Z14 1)⟩,⟨Z808,Z4662,Z808,Z808⟩,⟨Z1796,(R Z5190 u84 84),Z1796,Z1796⟩,⟨(R u121 Z2548 121),(R Z5860 u50 50),(R u121 Z2548 121),(R u121 Z2548 121)⟩⟩,⟨⟨Z247,Z3939,(R (R (R Z7765 u28 28) u44 44) u108 108),Z247⟩,⟨(R u86 Z1115 86),(R Z4820 u50 50),(R u86 Z1115 86),(R u86 Z1115 86)⟩,⟨Z1956,Z5516,Z1956,Z1956⟩,⟨Z2758,(R Z6889 u74 74),Z2758,Z2758⟩⟩,⟨⟨Z455,(R (R Z4168 u50 50) u84 84),Z455,Z455⟩,⟨(R Z1364 u28 28),Z4955,(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨Z2078,(R Z5602 u50 50),Z2078,Z2078⟩,⟨(R u57 Z2946 57),(R Z7069 u74 74),(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨(R u30 Z658 30),(R Z4445 u50 50),(R u30 Z658 30),(R u30 Z658 30)⟩,⟨Z1637,Z5048,Z1637,Z1637⟩,⟨(R Z2345 u125 125),(R Z5726 u50 50),(R Z2345 u125 125),(R Z2345 u125 125)⟩,⟨Z3428,(R (R Z7287 u44 44) u108 108),Z3428,Z3428⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3760,(R (R Z7608 u44 44) u108 108),(R u65 Z32 65)⟩,⟨(R (R Z885 u22 22) u26 26),Z4700,(R (R Z885 u22 22) u26 26),(R (R Z885 u22 22) u26 26)⟩,⟨Z1831,Z5438,Z1831,Z1831⟩,⟨Z2613,(R (R Z6760 u44 44) u108 108),Z2613,Z2613⟩⟩,⟨⟨(R u71 Z320 71),Z4018,(R (R Z7814 u44 44) u108 108),(R u71 Z320 71)⟩,⟨(R u7 Z1148 7),Z4842,(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u7 Z1981 7),Z5539,(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R u126 (R u86 Z2816 86) 126),Z6920,(R u126 (R u86 Z2816 86) 126),(R u126 (R u86 Z2816 86) 126)⟩⟩,⟨⟨Z531,Z4338,Z531,Z531⟩,⟨(R u90 Z1424 90),(R Z4973 u50 50),(R u90 Z1424 90),(R u90 Z1424 90)⟩,⟨(R u121 Z2121 121),Z5621,(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨(R (R (R (R (R Z3097 u28 28) u44 44) u52 52) u58 58) u64 64),(R Z7146 u74 74),(R (R (R (R (R Z3097 u28 28) u44 44) u52 52) u58 58) u64 64),(R (R (R (R (R Z3097 u28 28) u44 44) u52 52) u58 58) u64 64)⟩⟩,⟨⟨(R u7 Z710 7),Z4482,(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R u65 Z1695 65),(R Z5106 u84 84),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨Z2403,Z5766,Z2403,Z2403⟩,⟨Z3500,(R (R (R Z7358 u28 28) u44 44) u108 108),Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3821,(R (R Z7674 u44 44) u108 108),(R u65 Z71 65)⟩,⟨Z935,(R Z4745 u50 50),Z935,Z935⟩,⟨(R Z1868 u108 108),Z5469,(R Z1868 u108 108),(R Z1868 u108 108)⟩,⟨(R Z2660 u123 123),(R (R Z6814 u44 44) u108 108),(R Z2660 u123 123),(R Z2660 u123 123)⟩⟩,⟨⟨(R u7 Z337 7),Z4072,(R u7 Z337 7),(R u7 Z337 7)⟩,⟨Z1207,(R Z4877 u50 50),Z1207,Z1207⟩,⟨(R u71 Z2021 71),Z5557,(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R u127 Z2859 127),(R Z6982 u28 28),(R u127 Z2859 127),(R u127 Z2859 127)⟩⟩,⟨⟨(R (R Z571 u28 28) u44 44),Z4374,(R (R Z571 u28 28) u44 44),(R (R Z571 u28 28) u44 44)⟩,⟨Z1485,(R Z4996 u50 50),Z1485,Z1485⟩,⟨Z2189,Z5644,Z2189,Z2189⟩,⟨Z3319,(R (R Z7198 u44 44) u108 108),Z3319,Z3319⟩⟩,⟨⟨(R u71 Z748 71),Z4546,(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1741,(R Z5127 u84 84),Z1741,Z1741⟩,⟨(R u127 Z2443 127),Z5794,(R u127 Z2443 127),(R u127 Z2443 127)⟩,⟨Z3574,Z7416,Z3574,Z3574⟩⟩⟩,⟨⟨⟨Z180,Z3858,(R (R Z7729 u44 44) u108 108),Z180⟩,⟨Z1023,(R Z4764 u84 84),Z1023,Z1023⟩,⟨Z1922,(R Z5494 u50 50),Z1922,Z1922⟩,⟨(R Z2714 u84 84),(R (R Z6859 u44 44) u108 108),(R Z2714 u84 84),(R Z2714 u84 84)⟩⟩,⟨⟨(R u71 Z369 71),Z4114,(R u71 Z369 71),(R u71 Z369 71)⟩,⟨(R u121 (R u90 Z1271 90) 121),(R Z4906 u84 84),(R u121 (R u90 Z1271 90) 121),(R u121 (R u90 Z1271 90) 121)⟩,⟨Z2058,Z5579,Z2058,Z2058⟩,⟨Z2910,(R Z7029 u52 52),Z2910,Z2910⟩⟩,⟨⟨Z628,Z4416,Z628,Z628⟩,⟨Z1581,Z5024,Z1581,Z1581⟩,⟨Z2310,(R Z5681 u50 50),Z2310,Z2310⟩,⟨Z3376,(R (R Z7255 u28 28) u52 52),Z3376,Z3376⟩⟩,⟨⟨Z790,Z4612,Z790,Z790⟩,⟨Z1761,(R Z5157 u84 84),Z1761,Z1761⟩,⟨(R Z2504 u128 128),(R Z5824 u50 50),(R Z2504 u128 128),(R Z2504 u128 128)⟩,⟨Z3642,(R (R Z7457 u44 44) u108 108),Z3642,Z3642⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3722,Z7547,(R u65 Z19 65)⟩,⟨(R u1 Z817 1),(R Z4675 u50 50),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1803,Z5422,Z1803,Z1803⟩,⟨Z2589,Z6716,Z2589,Z2589⟩⟩,⟨⟨(R u86 Z285 86),Z3976,Z7777,(R u86 Z285 86)⟩,⟨(R (R u86 Z1124 86) u94 94),Z4824,(R (R u86 Z1124 86) u94 94),(R (R u86 Z1124 86) u94 94)⟩,⟨Z1963,Z5521,Z1963,Z1963⟩,⟨(R Z2767 u125 125),(R Z6895 u74 74),(R Z2767 u125 125),(R Z2767 u125 125)⟩⟩,⟨⟨(R Z464 u26 26),(R Z4176 u84 84),(R Z464 u26 26),(R Z464 u26 26)⟩,⟨Z1372,Z4959,Z1372,Z1372⟩,⟨Z2082,Z5608,Z2082,Z2082⟩,⟨(R u121 Z2962 121),(R Z7075 u74 74),(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R u30 Z669 30),Z4450,(R u30 Z669 30),(R u30 Z669 30)⟩,⟨(R Z1653 u94 94),(R Z5088 u84 84),(R Z1653 u94 94),(R Z1653 u94 94)⟩,⟨(R u126 Z2380 126),(R Z5739 u50 50),(R u126 Z2380 126),(R u126 Z2380 126)⟩,⟨Z3439,(R Z7292 u52 52),Z3439,Z3439⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3764,(R (R Z7619 u44 44) u108 108),(R u1 Z37 1)⟩,⟨(R u90 (R u86 Z895 86) 90),Z4716,(R u90 (R u86 Z895 86) 90),(R u90 (R u86 Z895 86) 90)⟩,⟨Z1845,Z5445,Z1845,Z1845⟩,⟨(R Z2634 u52 52),(R (R Z6775 u44 44) u108 108),(R Z2634 u52 52),(R Z2634 u52 52)⟩⟩,⟨⟨(R u71 Z325 71),Z4030,(R Z7825 u52 52),(R u71 Z325 71)⟩,⟨(R u71 Z1165 71),Z4852,(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R u7 Z1990 7),Z5544,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨Z2828,(R (R Z6928 u44 44) u108 108),Z2828,Z2828⟩⟩,⟨⟨Z541,(R Z4348 u50 50),Z541,Z541⟩,⟨(R u90 Z1432 90),Z4977,(R u90 Z1432 90),(R u90 Z1432 90)⟩,⟨(R u121 Z2128 121),(R Z5626 u50 50),(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R (R (R Z3121 u108 108) u122 122) u123 123),(R Z7158 u74 74),(R (R (R Z3121 u108 108) u122 122) u123 123),(R (R (R Z3121 u108 108) u122 122) u123 123)⟩⟩,⟨⟨(R u7 Z719 7),Z4494,(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R u65 Z1703 65),(R Z5110 u84 84),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2423,(R Z5774 u50 50),Z2423,Z2423⟩,⟨Z3510,Z7370,Z3510,Z3510⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3826,(R (R Z7695 u28 28) u52 52),(R u7 (R u1 Z99 1) 7)⟩,⟨(R Z964 u84 84),Z4749,(R Z964 u84 84),(R Z964 u84 84)⟩,⟨Z1873,(R Z5475 u50 50),Z1873,Z1873⟩,⟨(R Z2665 u123 123),(R Z6827 u52 52),(R Z2665 u123 123),(R Z2665 u123 123)⟩⟩,⟨⟨(R u7 Z341 7),Z4086,(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R u86 Z1222 86),Z4884,(R u86 Z1222 86),(R u86 Z1222 86)⟩,⟨Z2035,Z5563,Z2035,Z2035⟩,⟨(R u127 Z2866 127),(R Z6996 u28 28),(R u127 Z2866 127),(R u127 Z2866 127)⟩⟩,⟨⟨Z580,Z4392,Z580,Z580⟩,⟨(R (R Z1497 u94 94) u125 125),(R Z5006 u50 50),(R (R Z1497 u94 94) u125 125),(R (R Z1497 u94 94) u125 125)⟩,⟨(R Z2212 u44 44),Z5650,(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨Z3326,(R Z7217 u28 28),Z3326,Z3326⟩⟩,⟨⟨Z765,(R Z4568 u50 50),Z765,Z765⟩,⟨Z1749,(R Z5140 u84 84),Z1749,Z1749⟩,⟨Z2454,(R Z5802 u50 50),Z2454,Z2454⟩,⟨Z3596,Z7427,Z3596,Z3596⟩⟩⟩,⟨⟨⟨(R Z190 u84 84),Z3862,(R Z7743 u28 28),(R Z190 u84 84)⟩,⟨(R u86 Z1053 86),Z4801,(R u86 Z1053 86),(R u86 Z1053 86)⟩,⟨Z1928,Z5499,Z1928,Z1928⟩,⟨(R Z2718 u84 84),(R Z6867 u52 52),(R Z2718 u84 84),(R Z2718 u84 84)⟩⟩,⟨⟨(R u1 Z389 1),(R Z4134 u84 84),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u121 Z1279 121),(R Z4911 u84 84),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2064,Z5588,Z2064,Z2064⟩,⟨Z2917,(R Z7037 u74 74),Z2917,Z2917⟩⟩,⟨⟨Z635,Z4425,Z635,Z635⟩,⟨(R u127 Z1588 127),(R Z5030 u50 50),(R u127 Z1588 127),(R u127 Z1588 127)⟩,⟨(R (R Z2320 u46 46) u61 61),(R Z5694 u50 50),(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,⟨Z3385,Z7266,Z3385,Z3385⟩⟩,⟨⟨Z796,(R Z4625 u50 50),Z796,Z796⟩,⟨Z1765,(R Z5163 u84 84),Z1765,Z1765⟩,⟨(R u57 Z2518 57),Z5835,(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3651,Z7469,Z3651,Z3651⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3738,(R Z7576 u52 52),(R u65 Z23 65)⟩,⟨(R u65 Z845 65),(R Z4682 u50 50),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1814,Z5427,Z1814,Z1814⟩,⟨Z2599,(R (R Z6727 u44 44) u108 108),Z2599,Z2599⟩⟩,⟨⟨(R u86 Z290 86),Z3992,(R (R (R Z7792 u44 44) u52 52) u108 108),(R u86 Z290 86)⟩,⟨Z1129,(R Z4832 u50 50),Z1129,Z1129⟩,⟨Z1969,Z5529,Z1969,Z1969⟩,⟨(R u126 Z2800 126),Z6902,(R u126 Z2800 126),(R u126 Z2800 126)⟩⟩,⟨⟨Z500,Z4314,Z500,Z500⟩,⟨Z1379,Z4963,Z1379,Z1379⟩,⟨(R u57 Z2091 57),Z5612,(R u57 Z2091 57),(R u57 Z2091 57)⟩,⟨(R u57 Z3021 57),(R (R (R Z7103 u44 44) u74 74) u108 108),(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨Z693,Z4456,Z693,Z693⟩,⟨(R (R Z1658 u94 94) u128 128),(R Z5097 u84 84),(R (R Z1658 u94 94) u128 128),(R (R Z1658 u94 94) u128 128)⟩,⟨(R u126 Z2388 126),Z5750,(R u126 Z2388 126),(R u126 Z2388 126)⟩,⟨Z3469,Z7298,Z3469,Z3469⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3787,(R (R (R Z7628 u44 44) u52 52) u108 108),(R u1 Z41 1)⟩,⟨(R u90 (R u86 Z908 86) 90),Z4737,(R u90 (R u86 Z908 86) 90),(R u90 (R u86 Z908 86) 90)⟩,⟨Z1854,Z5452,Z1854,Z1854⟩,⟨Z2642,(R Z6783 u28 28),Z2642,Z2642⟩⟩,⟨⟨(R u71 Z329 71),Z4044,(R (R Z7837 u44 44) u108 108),(R u71 Z329 71)⟩,⟨(R u71 Z1172 71),Z4861,(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R u7 Z1997 7),Z5548,(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R Z2850 u63 63),Z6937,(R Z2850 u63 63),(R Z2850 u63 63)⟩⟩,⟨⟨Z546,Z4354,Z546,Z546⟩,⟨Z1447,Z4982,Z1447,Z1447⟩,⟨(R (R (R Z2159 u44 44) u46 46) u58 58),(R Z5632 u50 50),(R (R (R Z2159 u44 44) u46 46) u58 58),(R (R (R Z2159 u44 44) u46 46) u58 58)⟩,⟨(R u127 Z3257 127),(R (R (R (R Z7168 u44 44) u52 52) u74 74) u108 108),(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨(R u7 Z725 7),Z4518,(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1713,(R Z5115 u84 84),Z1713,Z1713⟩,⟨Z2432,Z5779,Z2432,Z2432⟩,⟨Z3519,(R (R Z7384 u44 44) u108 108),Z3519,Z3519⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3830,(R (R Z7708 u44 44) u108 108),(R u71 (R u65 Z125 65) 71)⟩,⟨Z971,(R Z4756 u84 84),Z971,Z971⟩,⟨Z1902,Z5479,Z1902,Z1902⟩,⟨Z2697,(R Z6837 u52 52),Z2697,Z2697⟩⟩,⟨⟨(R u71 Z361 71),(R Z4097 u50 50),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R Z1233 u84 84),(R Z4889 u50 50),(R Z1233 u84 84),(R Z1233 u84 84)⟩,⟨Z2042,Z5568,Z2042,Z2042⟩,⟨Z2878,Z7009,Z2878,Z2878⟩⟩,⟨⟨(R (R Z595 u74 74) u108 108),(R Z4398 u50 50),(R (R Z595 u74 74) u108 108),(R (R Z595 u74 74) u108 108)⟩,⟨(R u62 (R u30 Z1516 30) 62),Z5014,(R u62 (R u30 Z1516 30) 62),(R u62 (R u30 Z1516 30) 62)⟩,⟨Z2233,Z5661,Z2233,Z2233⟩,⟨Z3351,(R Z7225 u52 52),Z3351,Z3351⟩⟩,⟨⟨Z776,Z4582,Z776,Z776⟩,⟨Z1753,(R Z5146 u84 84),Z1753,Z1753⟩,⟨(R (R Z2479 u44 44) u64 64),Z5808,(R (R Z2479 u44 44) u64 64),(R (R Z2479 u44 44) u64 64)⟩,⟨Z3606,(R (R Z7440 u44 44) u108 108),Z3606,Z3606⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z3868,(R (R Z7752 u28 28) u52 52),(R u7 (R u1 Z195 1) 7)⟩,⟨Z1067,Z4810,Z1067,Z1067⟩,⟨(R (R Z1948 u46 46) u54 54),Z5504,(R (R Z1948 u46 46) u54 54),(R (R Z1948 u46 46) u54 54)⟩,⟨Z2738,Z6875,Z2738,Z2738⟩⟩,⟨⟨(R u65 Z424 65),(R Z4146 u84 84),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R (R (R u90 (R Z1337 u74 74) 90) u94 94) u122 122),(R (R Z4915 u50 50) u84 84),(R (R (R u90 (R Z1337 u74 74) 90) u94 94) u122 122),(R (R (R u90 (R Z1337 u74 74) 90) u94 94) u122 122)⟩,⟨Z2070,(R Z5592 u50 50),Z2070,Z2070⟩,⟨(R Z2926 u128 128),(R (R Z7051 u52 52) u74 74),(R Z2926 u128 128),(R Z2926 u128 128)⟩⟩,⟨⟨Z649,Z4429,Z649,Z649⟩,⟨(R u127 Z1595 127),Z5037,(R u127 Z1595 127),(R u127 Z1595 127)⟩,⟨Z2325,Z5705,Z2325,Z2325⟩,⟨Z3413,Z7273,Z3413,Z3413⟩⟩,⟨⟨Z800,Z4638,Z800,Z800⟩,⟨Z1779,(R (R Z5172 u50 50) u84 84),Z1779,Z1779⟩,⟨(R u57 Z2525 57),(R Z5841 u50 50),(R u57 Z2525 57),(R u57 Z2525 57)⟩,⟨Z3672,(R (R Z7479 u44 44) u108 108),Z3672,Z3672⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3710,(R Z7488 u52 52),(R u1 Z6 1)⟩,⟨Z805,Z4654,Z805,Z805⟩,⟨Z1791,(R (R Z5180 u50 50) u84 84),Z1791,Z1791⟩,⟨(R u121 Z2542 121),(R Z5855 u50 50),(R u121 Z2542 121),(R u121 Z2542 121)⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),(R Z3903 u84 84),(R (R Z7761 u28 28) u52 52),(R u71 (R u65 Z231 65) 71)⟩,⟨(R u86 Z1108 86),Z4817,(R u86 Z1108 86),(R u86 Z1108 86)⟩,⟨Z1953,Z5512,Z1953,Z1953⟩,⟨Z2748,(R Z6884 u74 74),Z2748,Z2748⟩⟩,⟨⟨(R Z436 u74 74),(R Z4162 u84 84),(R Z436 u74 74),(R Z436 u74 74)⟩,⟨Z1358,Z4952,Z1358,Z1358⟩,⟨Z2075,Z5599,Z2075,Z2075⟩,⟨(R u57 Z2940 57),(R Z7061 u74 74),(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨Z654,Z4438,Z654,Z654⟩,⟨Z1614,(R Z5043 u50 50),Z1614,Z1614⟩,⟨Z2339,(R Z5719 u50 50),Z2339,Z2339⟩,⟨Z3424,(R Z7281 u52 52),Z3424,Z3424⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3757,(R (R (R Z7593 u28 28) u44 44) u108 108),(R u65 Z29 65)⟩,⟨(R u65 Z854 65),Z4696,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1819,Z5434,Z1819,Z1819⟩,⟨(R Z2610 u122 122),(R (R Z6746 u52 52) u74 74),(R Z2610 u122 122),(R Z2610 u122 122)⟩⟩,⟨⟨(R u7 Z317 7),Z4006,(R Z7810 u52 52),(R u7 Z317 7)⟩,⟨(R u7 Z1141 7),Z4838,(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z1975,Z5535,Z1975,Z1975⟩,⟨(R u126 Z2812 126),(R Z6915 u52 52),(R u126 Z2812 126),(R u126 Z2812 126)⟩⟩,⟨⟨Z515,Z4328,Z515,Z515⟩,⟨(R Z1393 u123 123),Z4970,(R Z1393 u123 123),(R Z1393 u123 123)⟩,⟨(R u121 Z2115 121),Z5618,(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨Z3071,(R (R (R (R Z7133 u28 28) u44 44) u74 74) u108 108),Z3071,Z3071⟩⟩,⟨⟨(R (R Z704 u74 74) u94 94),Z4470,(R (R Z704 u74 74) u94 94),(R (R Z704 u74 74) u94 94)⟩,⟨(R u65 Z1689 65),(R Z5103 u84 84),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2396,(R Z5762 u50 50),Z2396,Z2396⟩,⟨Z3491,(R (R Z7328 u44 44) u108 108),Z3491,Z3491⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3808,(R (R Z7663 u44 44) u108 108),(R u65 Z65 65)⟩,⟨Z926,Z4742,Z926,Z926⟩,⟨(R Z1865 u108 108),Z5462,(R Z1865 u108 108),(R Z1865 u108 108)⟩,⟨Z2652,(R Z6804 u52 52),Z2652,Z2652⟩⟩,⟨⟨Z334,Z4068,(R (R Z7845 u44 44) u108 108),Z334⟩,⟨(R Z1203 u22 22),(R Z4870 u50 50),(R Z1203 u22 22),(R Z1203 u22 22)⟩,⟨(R u71 Z2016 71),Z5554,(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R u127 Z2856 127),(R (R Z6967 u44 44) u108 108),(R u127 Z2856 127),(R u127 Z2856 127)⟩⟩,⟨⟨(R Z568 u44 44),Z4362,(R Z568 u44 44),(R Z568 u44 44)⟩,⟨Z1461,Z4988,Z1461,Z1461⟩,⟨(R (R (R Z2186 u74 74) u108 108) u122 122),(R Z5639 u50 50),(R (R (R Z2186 u74 74) u108 108) u122 122),(R (R (R Z2186 u74 74) u108 108) u122 122)⟩,⟨(R u127 (R (R Z3263 u123 123) u125 125) 127),(R Z7186 u52 52),(R u127 (R (R Z3263 u123 123) u125 125) 127),(R u127 (R (R Z3263 u123 123) u125 125) 127)⟩⟩,⟨⟨(R u71 Z742 71),(R Z4532 u50 50),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R Z1735 u50 50),(R Z5123 u84 84),(R Z1735 u50 50),(R Z1735 u50 50)⟩,⟨(R u127 Z2439 127),Z5791,(R u127 Z2439 127),(R u127 Z2439 127)⟩,⟨Z3547,(R (R Z7407 u44 44) u108 108),Z3547,Z3547⟩⟩⟩,⟨⟨⟨Z162,Z3837,(R (R Z7723 u44 44) u108 108),Z162⟩,⟨(R (R Z994 u28 28) u52 52),(R Z4761 u84 84),(R (R Z994 u28 28) u52 52),(R (R Z994 u28 28) u52 52)⟩,⟨Z1919,(R Z5488 u50 50),Z1919,Z1919⟩,⟨Z2706,(R Z6854 u52 52),Z2706,Z2706⟩⟩,⟨⟨(R u71 Z366 71),Z4103,(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R u121 (R u90 Z1265 90) 121),Z4896,(R u121 (R u90 Z1265 90) 121),(R u121 (R u90 Z1265 90) 121)⟩,⟨Z2048,(R Z5574 u50 50),Z2048,Z2048⟩,⟨(R (R (R Z2904 u52 52) u54 54) u64 64),(R (R Z7023 u44 44) u108 108),(R (R (R Z2904 u52 52) u54 54) u64 64),(R (R (R Z2904 u52 52) u54 54) u64 64)⟩⟩,⟨⟨Z609,Z4410,Z609,Z609⟩,⟨Z1574,Z5021,Z1574,Z1574⟩,⟨(R Z2241 u123 123),Z5670,(R Z2241 u123 123),(R Z2241 u123 123)⟩,⟨Z3372,(R Z7248 u28 28),Z3372,Z3372⟩⟩,⟨⟨Z785,Z4602,Z785,Z785⟩,⟨Z1758,(R Z5153 u84 84),Z1758,Z1758⟩,⟨Z2495,(R Z5817 u50 50),Z2495,Z2495⟩,⟨Z3619,(R (R (R Z7449 u28 28) u44 44) u108 108),Z3619,Z3619⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3716,(R Z7512 u28 28),(R u1 Z15 1)⟩,⟨Z809,Z4666,Z809,Z809⟩,⟨Z1797,Z5418,Z1797,Z1797⟩,⟨(R u121 Z2550 121),Z5869,(R u121 Z2550 121),(R u121 Z2550 121)⟩⟩,⟨⟨(R Z268 u22 22),Z3955,(R (R Z7768 u28 28) u52 52),(R Z268 u22 22)⟩,⟨(R u86 Z1118 86),Z4821,(R u86 Z1118 86),(R u86 Z1118 86)⟩,⟨Z1957,Z5517,Z1957,Z1957⟩,⟨Z2761,(R Z6892 u74 74),Z2761,Z2761⟩⟩,⟨⟨Z458,(R Z4170 u84 84),Z458,Z458⟩,⟨(R Z1365 u28 28),Z4956,(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨Z2079,Z5604,Z2079,Z2079⟩,⟨(R u57 Z2947 57),(R Z7070 u74 74),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u30 Z660 30),(R Z4446 u50 50),(R u30 Z660 30),(R u30 Z660 30)⟩,⟨Z1638,Z5049,Z1638,Z1638⟩,⟨(R Z2346 u125 125),(R Z5732 u50 50),(R Z2346 u125 125),(R Z2346 u125 125)⟩,⟨Z3430,(R (R (R Z7288 u44 44) u52 52) u108 108),Z3430,Z3430⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3761,(R Z7610 u52 52),(R u65 Z33 65)⟩,⟨(R (R Z887 u22 22) u50 50),Z4702,(R (R Z887 u22 22) u50 50),(R (R Z887 u22 22) u50 50)⟩,⟨(R (R Z1839 u44 44) u52 52),Z5439,(R (R Z1839 u44 44) u52 52),(R (R Z1839 u44 44) u52 52)⟩,⟨Z2625,Z6761,Z2625,Z2625⟩⟩,⟨⟨(R u71 Z321 71),Z4022,(R (R Z7819 u44 44) u108 108),(R u71 Z321 71)⟩,⟨(R u71 Z1158 71),(R Z4843 u50 50),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R u7 Z1984 7),Z5540,(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R u126 (R u86 Z2818 86) 126),Z6923,(R u126 (R u86 Z2818 86) 126),(R u126 (R u86 Z2818 86) 126)⟩⟩,⟨⟨Z532,Z4340,Z532,Z532⟩,⟨Z1426,Z4974,Z1426,Z1426⟩,⟨(R u121 Z2123 121),Z5622,(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R (R (R (R Z3118 u108 108) u122 122) u123 123) u128 128),(R Z7147 u74 74),(R (R (R (R Z3118 u108 108) u122 122) u123 123) u128 128),(R (R (R (R Z3118 u108 108) u122 122) u123 123) u128 128)⟩⟩,⟨⟨(R u7 Z713 7),Z4486,(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R u65 Z1698 65),(R Z5107 u84 84),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2405,(R Z5768 u50 50),Z2405,Z2405⟩,⟨Z3501,(R (R Z7360 u28 28) u52 52),Z3501,Z3501⟩⟩⟩,⟨⟨⟨(R Z87 u74 74),Z3823,(R (R (R Z7683 u44 44) u52 52) u108 108),(R Z87 u74 74)⟩,⟨Z938,Z4746,Z938,Z938⟩,⟨(R Z1869 u108 108),Z5470,(R Z1869 u108 108),(R Z1869 u108 108)⟩,⟨(R Z2661 u123 123),Z6815,(R Z2661 u123 123),(R Z2661 u123 123)⟩⟩,⟨⟨(R u7 Z338 7),Z4074,(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R u86 Z1210 86),Z4880,(R u86 Z1210 86),(R u86 Z1210 86)⟩,⟨(R u71 Z2022 71),Z5559,(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R u127 Z2860 127),Z6985,(R u127 Z2860 127),(R u127 Z2860 127)⟩⟩,⟨⟨(R (R Z572 u28 28) u44 44),Z4380,(R (R Z572 u28 28) u44 44),(R (R Z572 u28 28) u44 44)⟩,⟨Z1487,Z5000,Z1487,Z1487⟩,⟨Z2207,Z5645,Z2207,Z2207⟩,⟨Z3321,(R Z7200 u52 52),Z3321,Z3321⟩⟩,⟨⟨(R u71 Z749 71),Z4548,(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1743,(R (R Z5132 u50 50) u84 84),Z1743,Z1743⟩,⟨(R u127 Z2444 127),(R Z5796 u50 50),(R u127 Z2444 127),(R u127 Z2444 127)⟩,⟨Z3575,Z7417,Z3575,Z3575⟩⟩⟩,⟨⟨⟨Z185,Z3859,(R (R (R Z7737 u28 28) u44 44) u108 108),Z185⟩,⟨(R Z1044 u22 22),(R Z4765 u84 84),(R Z1044 u22 22),(R Z1044 u22 22)⟩,⟨Z1923,(R Z5495 u50 50),Z1923,Z1923⟩,⟨(R Z2715 u84 84),(R Z6861 u52 52),(R Z2715 u84 84),(R Z2715 u84 84)⟩⟩,⟨⟨(R u71 Z370 71),Z4116,(R u71 Z370 71),(R u71 Z370 71)⟩,⟨(R u121 Z1274 121),(R Z4907 u84 84),(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨Z2059,Z5582,Z2059,Z2059⟩,⟨Z2911,(R (R Z7031 u44 44) u108 108),Z2911,Z2911⟩⟩,⟨⟨Z629,Z4421,Z629,Z629⟩,⟨Z1582,Z5026,Z1582,Z1582⟩,⟨(R (R Z2316 u46 46) u61 61),(R Z5687 u50 50),(R (R Z2316 u46 46) u61 61),(R (R Z2316 u46 46) u61 61)⟩,⟨Z3378,(R (R Z7261 u44 44) u108 108),Z3378,Z3378⟩⟩,⟨⟨Z791,Z4614,Z791,Z791⟩,⟨Z1762,(R (R Z5159 u50 50) u84 84),Z1762,Z1762⟩,⟨(R (R Z2505 u108 108) u128 128),(R Z5825 u50 50),(R (R Z2505 u108 108) u128 128),(R (R Z2505 u108 108) u128 128)⟩,⟨Z3645,Z7461,Z3645,Z3645⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3733,(R (R Z7548 u44 44) u108 108),(R u65 Z20 65)⟩,⟨(R u1 Z823 1),(R Z4676 u50 50),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1805,Z5423,Z1805,Z1805⟩,⟨Z2590,Z6723,Z2590,Z2590⟩⟩,⟨⟨(R u86 Z287 86),(R Z3978 u84 84),(R (R Z7778 u44 44) u108 108),(R u86 Z287 86)⟩,⟨(R (R u86 Z1126 86) u94 94),Z4826,(R (R u86 Z1126 86) u94 94),(R (R u86 Z1126 86) u94 94)⟩,⟨Z1965,Z5524,Z1965,Z1965⟩,⟨(R Z2769 u125 125),(R Z6896 u74 74),(R Z2769 u125 125),(R Z2769 u125 125)⟩⟩,⟨⟨(R Z466 u26 26),(R Z4178 u84 84),(R Z466 u26 26),(R Z466 u26 26)⟩,⟨Z1373,(R Z4960 u50 50),Z1373,Z1373⟩,⟨Z2083,Z5609,Z2083,Z2083⟩,⟨(R u121 Z2963 121),(R Z7076 u74 74),(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨Z680,Z4451,Z680,Z680⟩,⟨(R (R Z1654 u94 94) u128 128),(R Z5091 u84 84),(R (R Z1654 u94 94) u128 128),(R (R Z1654 u94 94) u128 128)⟩,⟨(R u126 Z2382 126),(R Z5740 u50 50),(R u126 Z2382 126),(R u126 Z2382 126)⟩,⟨Z3441,Z7293,Z3441,Z3441⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3773,(R Z7621 u52 52),(R u1 Z38 1)⟩,⟨(R u86 Z897 86),Z4722,(R u86 Z897 86),(R u86 Z897 86)⟩,⟨Z1847,(R Z5448 u50 50),Z1847,Z1847⟩,⟨(R Z2635 u52 52),Z6779,(R Z2635 u52 52),(R Z2635 u52 52)⟩⟩,⟨⟨(R u71 Z326 71),Z4034,(R (R Z7827 u44 44) u108 108),(R u71 Z326 71)⟩,⟨(R u71 Z1167 71),(R Z4853 u50 50),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R u7 Z1992 7),(R Z5545 u50 50),(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨Z2829,Z6932,Z2829,Z2829⟩⟩,⟨⟨Z543,Z4350,Z543,Z543⟩,⟨(R u90 Z1433 90),Z4979,(R u90 Z1433 90),(R u90 Z1433 90)⟩,⟨Z2131,Z5628,Z2131,Z2131⟩,⟨(R (R (R Z3123 u108 108) u122 122) u128 128),(R (R (R Z7159 u44 44) u74 74) u108 108),(R (R (R Z3123 u108 108) u122 122) u128 128),(R (R (R Z3123 u108 108) u122 122) u128 128)⟩⟩,⟨⟨(R u7 Z720 7),Z4495,(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R u65 Z1704 65),(R Z5111 u84 84),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R Z2427 u63 63),(R Z5775 u50 50),(R Z2427 u63 63),(R Z2427 u63 63)⟩,⟨Z3512,(R (R Z7373 u44 44) u108 108),Z3512,Z3512⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3827,Z7698,(R u7 (R u1 Z100 1) 7)⟩,⟨(R Z966 u84 84),(R Z4753 u84 84),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨Z1879,Z5476,Z1879,Z1879⟩,⟨Z2693,(R Z6829 u28 28),Z2693,Z2693⟩⟩,⟨⟨(R u7 Z342 7),Z4088,(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R u86 Z1223 86),Z4885,(R u86 Z1223 86),(R u86 Z1223 86)⟩,⟨Z2036,Z5564,Z2036,Z2036⟩,⟨(R u127 Z2868 127),(R (R (R Z6997 u28 28) u44 44) u108 108),(R u127 Z2868 127),(R u127 Z2868 127)⟩⟩,⟨⟨Z589,Z4394,Z589,Z589⟩,⟨(R (R Z1498 u94 94) u125 125),Z5007,(R (R Z1498 u94 94) u125 125),(R (R Z1498 u94 94) u125 125)⟩,⟨(R Z2213 u44 44),Z5653,(R Z2213 u44 44),(R Z2213 u44 44)⟩,⟨Z3335,Z7222,Z3335,Z3335⟩⟩,⟨⟨Z770,Z4570,Z770,Z770⟩,⟨Z1750,(R Z5141 u84 84),Z1750,Z1750⟩,⟨Z2463,(R Z5803 u50 50),Z2463,Z2463⟩,⟨Z3598,(R (R Z7430 u44 44) u108 108),Z3598,Z3598⟩⟩⟩,⟨⟨⟨(R Z191 u84 84),Z3863,(R (R (R Z7744 u28 28) u44 44) u108 108),(R Z191 u84 84)⟩,⟨(R u86 Z1054 86),Z4806,(R u86 Z1054 86),(R u86 Z1054 86)⟩,⟨Z1931,Z5500,Z1931,Z1931⟩,⟨Z2719,Z6869,Z2719,Z2719⟩⟩,⟨⟨(R u1 Z392 1),(R Z4136 u84 84),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u121 Z1280 121),(R Z4912 u84 84),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2067,Z5589,Z2067,Z2067⟩,⟨Z2920,(R Z7038 u74 74),Z2920,Z2920⟩⟩,⟨⟨Z644,Z4426,Z644,Z644⟩,⟨(R u127 Z1589 127),Z5031,(R u127 Z1589 127),(R u127 Z1589 127)⟩,⟨(R Z2321 u61 61),(R Z5695 u50 50),(R Z2321 u61 61),(R Z2321 u61 61)⟩,⟨Z3386,Z7267,Z3386,Z3386⟩⟩,⟨⟨Z797,(R Z4627 u50 50),Z797,Z797⟩,⟨Z1767,(R (R Z5166 u50 50) u84 84),Z1767,Z1767⟩,⟨(R u57 Z2521 57),(R Z5838 u50 50),(R u57 Z2521 57),(R u57 Z2521 57)⟩,⟨Z3653,(R (R Z7470 u44 44) u108 108),Z3653,Z3653⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3739,(R Z7578 u28 28),(R u65 Z25 65)⟩,⟨(R u65 Z847 65),(R Z4683 u50 50),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1815,Z5428,Z1815,Z1815⟩,⟨Z2602,(R Z6732 u74 74),Z2602,Z2602⟩⟩,⟨⟨Z291,Z3994,(R (R Z7799 u44 44) u108 108),Z291⟩,⟨(R u7 Z1132 7),Z4833,(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z1971,Z5530,Z1971,Z1971⟩,⟨(R u126 Z2803 126),Z6909,(R u126 Z2803 126),(R u126 Z2803 126)⟩⟩,⟨⟨Z503,Z4316,Z503,Z503⟩,⟨(R Z1389 u123 123),Z4964,(R Z1389 u123 123),(R Z1389 u123 123)⟩,⟨(R u57 Z2093 57),Z5613,(R u57 Z2093 57),(R u57 Z2093 57)⟩,⟨(R u57 Z3022 57),(R (R Z7105 u52 52) u74 74),(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨(R (R Z699 u74 74) u94 94),Z4458,(R (R Z699 u74 74) u94 94),(R (R Z699 u74 74) u94 94)⟩,⟨Z1659,(R Z5098 u84 84),Z1659,Z1659⟩,⟨(R u126 Z2390 126),(R Z5755 u50 50),(R u126 Z2390 126),(R u126 Z2390 126)⟩,⟨Z3470,Z7300,Z3470,Z3470⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3789,Z7636,(R u1 Z42 1)⟩,⟨(R u86 Z909 86),Z4738,(R u86 Z909 86),(R u86 Z909 86)⟩,⟨Z1856,(R Z5458 u50 50),Z1856,Z1856⟩,⟨Z2645,(R (R Z6789 u44 44) u108 108),Z2645,Z2645⟩⟩,⟨⟨(R u71 Z330 71),(R Z4050 u84 84),(R (R (R Z7838 u44 44) u52 52) u108 108),(R u71 Z330 71)⟩,⟨(R u71 Z1174 71),(R Z4862 u50 50),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R u71 Z2007 71),Z5549,(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨(R Z2851 u63 63),Z6939,(R Z2851 u63 63),(R Z2851 u63 63)⟩⟩,⟨⟨Z547,Z4355,Z547,Z547⟩,⟨(R u30 Z1449 30),Z4984,(R u30 Z1449 30),(R u30 Z1449 30)⟩,⟨(R (R (R Z2162 u44 44) u46 46) u58 58),Z5634,(R (R (R Z2162 u44 44) u46 46) u58 58),(R (R (R Z2162 u44 44) u46 46) u58 58)⟩,⟨(R (R u127 (R (R Z3258 u123 123) u125 125) 127) u128 128),(R (R Z7172 u52 52) u74 74),(R (R u127 (R (R Z3258 u123 123) u125 125) 127) u128 128),(R (R u127 (R (R Z3258 u123 123) u125 125) 127) u128 128)⟩⟩,⟨⟨(R u71 Z733 71),Z4526,(R u71 Z733 71),(R u71 Z733 71)⟩,⟨Z1714,(R Z5117 u84 84),Z1714,Z1714⟩,⟨(R u127 Z2433 127),Z5783,(R u127 Z2433 127),(R u127 Z2433 127)⟩,⟨Z3521,(R (R (R Z7393 u44 44) u52 52) u108 108),Z3521,Z3521⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3831,Z7713,(R u71 (R u65 Z126 65) 71)⟩,⟨Z973,(R Z4757 u84 84),Z973,Z973⟩,⟨Z1903,(R Z5482 u50 50),Z1903,Z1903⟩,⟨Z2698,(R Z6839 u28 28),Z2698,Z2698⟩⟩,⟨⟨(R u71 Z362 71),(R Z4098 u50 50),(R u71 Z362 71),(R u71 Z362 71)⟩,⟨Z1235,(R Z4890 u50 50),Z1235,Z1235⟩,⟨Z2043,Z5569,Z2043,Z2043⟩,⟨Z2888,(R Z7014 u52 52),Z2888,Z2888⟩⟩,⟨⟨(R (R Z596 u74 74) u108 108),(R Z4399 u50 50),(R (R Z596 u74 74) u108 108),(R (R Z596 u74 74) u108 108)⟩,⟨(R u30 (R (R Z1521 u22 22) u26 26) 30),(R Z5015 u50 50),(R u30 (R (R Z1521 u22 22) u26 26) 30),(R u30 (R (R Z1521 u22 22) u26 26) 30)⟩,⟨(R (R Z2236 u108 108) u123 123),Z5665,(R (R Z2236 u108 108) u123 123),(R (R Z2236 u108 108) u123 123)⟩,⟨Z3352,(R (R Z7234 u44 44) u108 108),Z3352,Z3352⟩⟩,⟨⟨Z777,Z4584,Z777,Z777⟩,⟨Z1754,(R Z5148 u84 84),Z1754,Z1754⟩,⟨(R (R (R Z2480 u44 44) u46 46) u64 64),Z5809,(R (R (R Z2480 u44 44) u46 46) u64 64),(R (R (R Z2480 u44 44) u46 46) u64 64)⟩,⟨Z3611,(R Z7442 u52 52),Z3611,Z3611⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),Z3875,(R Z7754 u28 28),(R u7 (R u1 Z205 1) 7)⟩,⟨Z1075,Z4813,Z1075,Z1075⟩,⟨(R (R Z1949 u46 46) u54 54),Z5506,(R (R Z1949 u46 46) u54 54),(R (R Z1949 u46 46) u54 54)⟩,⟨(R (R Z2740 u54 54) u61 61),(R Z6876 u52 52),(R (R Z2740 u54 54) u61 61),(R (R Z2740 u54 54) u61 61)⟩⟩,⟨⟨(R u65 Z427 65),(R Z4150 u84 84),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R (R (R u90 (R Z1339 u74 74) 90) u94 94) u122 122),(R Z4916 u84 84),(R (R (R u90 (R Z1339 u74 74) 90) u94 94) u122 122),(R (R (R u90 (R Z1339 u74 74) 90) u94 94) u122 122)⟩,⟨Z2071,Z5594,Z2071,Z2071⟩,⟨(R Z2928 u128 128),(R Z7054 u74 74),(R Z2928 u128 128),(R Z2928 u128 128)⟩⟩,⟨⟨Z650,Z4430,Z650,Z650⟩,⟨(R u127 Z1597 127),Z5038,(R u127 Z1597 127),(R u127 Z1597 127)⟩,⟨Z2330,(R Z5711 u50 50),Z2330,Z2330⟩,⟨Z3415,(R (R Z7274 u44 44) u108 108),Z3415,Z3415⟩⟩,⟨⟨Z801,Z4642,Z801,Z801⟩,⟨Z1782,(R Z5175 u84 84),Z1782,Z1782⟩,⟨(R Z2530 u50 50),Z5848,(R Z2530 u50 50),(R Z2530 u50 50)⟩,⟨Z3675,(R Z7481 u52 52),Z3675,Z3675⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3712,(R Z7491 u28 28),(R u1 Z7 1)⟩,⟨Z806,Z4655,Z806,Z806⟩,⟨Z1793,(R (R Z5181 u50 50) u84 84),Z1793,Z1793⟩,⟨(R u121 Z2544 121),(R Z5857 u50 50),(R u121 Z2544 121),(R u121 Z2544 121)⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),Z3915,(R (R (R Z7763 u28 28) u44 44) u108 108),(R u71 (R u65 Z232 65) 71)⟩,⟨(R u86 Z1109 86),Z4818,(R u86 Z1109 86),(R u86 Z1109 86)⟩,⟨Z1954,Z5514,Z1954,Z1954⟩,⟨Z2749,(R Z6887 u74 74),Z2749,Z2749⟩⟩,⟨⟨Z444,(R (R Z4166 u50 50) u84 84),Z444,Z444⟩,⟨(R Z1362 u28 28),Z4953,(R Z1362 u28 28),(R Z1362 u28 28)⟩,⟨Z2076,Z5600,Z2076,Z2076⟩,⟨(R u57 Z2941 57),(R (R (R Z7064 u44 44) u74 74) u108 108),(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨(R u30 Z655 30),Z4440,(R u30 Z655 30),(R u30 Z655 30)⟩,⟨(R u30 Z1620 30),(R Z5044 u50 50),(R u30 Z1620 30),(R u30 Z1620 30)⟩,⟨(R Z2342 u125 125),Z5722,(R Z2342 u125 125),(R Z2342 u125 125)⟩,⟨Z3425,(R (R Z7283 u44 44) u108 108),Z3425,Z3425⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3758,(R (R Z7595 u28 28) u52 52),(R u65 Z30 65)⟩,⟨(R u65 Z856 65),Z4698,(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1822,Z5436,Z1822,Z1822⟩,⟨(R Z2611 u122 122),(R Z6754 u28 28),(R Z2611 u122 122),(R Z2611 u122 122)⟩⟩,⟨⟨(R u71 Z318 71),Z4010,(R (R Z7812 u44 44) u108 108),(R u71 Z318 71)⟩,⟨(R u7 Z1143 7),Z4839,(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨Z1976,(R Z5536 u50 50),Z1976,Z1976⟩,⟨(R u126 (R u86 Z2813 86) 126),Z6918,(R u126 (R u86 Z2813 86) 126),(R u126 (R u86 Z2813 86) 126)⟩⟩,⟨⟨Z519,Z4330,Z519,Z519⟩,⟨(R u90 Z1421 90),Z4971,(R u90 Z1421 90),(R u90 Z1421 90)⟩,⟨(R u121 Z2117 121),(R Z5619 u50 50),(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R (R (R (R Z3092 u44 44) u52 52) u58 58) u64 64),(R (R (R Z7135 u28 28) u52 52) u74 74),(R (R (R (R Z3092 u44 44) u52 52) u58 58) u64 64),(R (R (R (R Z3092 u44 44) u52 52) u58 58) u64 64)⟩⟩,⟨⟨Z705,Z4474,Z705,Z705⟩,⟨(R u65 Z1692 65),(R Z5104 u84 84),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2401,Z5764,Z2401,Z2401⟩,⟨Z3495,(R Z7330 u52 52),Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3809,Z7668,(R u65 Z67 65)⟩,⟨Z928,Z4743,Z928,Z928⟩,⟨(R Z1866 u108 108),(R Z5467 u50 50),(R Z1866 u108 108),(R Z1866 u108 108)⟩,⟨Z2655,(R Z6808 u28 28),Z2655,Z2655⟩⟩,⟨⟨(R u7 Z335 7),Z4069,(R (R (R Z7849 u44 44) u52 52) u108 108),(R u7 Z335 7)⟩,⟨(R Z1205 u22 22),Z4874,(R Z1205 u22 22),(R Z1205 u22 22)⟩,⟨(R u71 Z2018 71),Z5555,(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨Z2857,Z6976,Z2857,Z2857⟩⟩,⟨⟨(R (R Z569 u28 28) u44 44),Z4364,(R (R Z569 u28 28) u44 44),(R (R Z569 u28 28) u44 44)⟩,⟨(R Z1473 u61 61),Z4989,(R Z1473 u61 61),(R Z1473 u61 61)⟩,⟨(R (R Z2187 u74 74) u122 122),(R Z5640 u50 50),(R (R Z2187 u74 74) u122 122),(R (R Z2187 u74 74) u122 122)⟩,⟨Z3317,(R Z7192 u28 28),Z3317,Z3317⟩⟩,⟨⟨(R u71 Z745 71),Z4535,(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1739,(R Z5124 u84 84),Z1739,Z1739⟩,⟨Z2440,Z5792,Z2440,Z2440⟩,⟨Z3550,Z7412,Z3550,Z3550⟩⟩⟩,⟨⟨⟨Z163,Z3839,(R (R Z7727 u44 44) u108 108),Z163⟩,⟨(R (R Z995 u28 28) u52 52),(R (R Z4762 u50 50) u84 84),(R (R Z995 u28 28) u52 52),(R (R Z995 u28 28) u52 52)⟩,⟨Z1920,Z5490,Z1920,Z1920⟩,⟨Z2709,Z6857,Z2709,Z2709⟩⟩,⟨⟨(R u71 Z367 71),Z4110,(R u71 Z367 71),(R u71 Z367 71)⟩,⟨(R u121 (R u90 Z1268 90) 121),Z4899,(R u121 (R u90 Z1268 90) 121),(R u121 (R u90 Z1268 90) 121)⟩,⟨Z2050,(R Z5575 u50 50),Z2050,Z2050⟩,⟨Z2905,(R Z7025 u52 52),Z2905,Z2905⟩⟩,⟨⟨Z620,Z4412,Z620,Z620⟩,⟨(R Z1577 u63 63),Z5022,(R Z1577 u63 63),(R Z1577 u63 63)⟩,⟨Z2295,(R Z5674 u50 50),Z2295,Z2295⟩,⟨Z3373,(R Z7252 u28 28),Z3373,Z3373⟩⟩,⟨⟨Z787,Z4603,Z787,Z787⟩,⟨Z1759,(R Z5154 u84 84),Z1759,Z1759⟩,⟨(R (R Z2501 u108 108) u128 128),Z5821,(R (R Z2501 u108 108) u128 128),(R (R Z2501 u108 108) u128 128)⟩,⟨Z3620,(R (R Z7451 u28 28) u52 52),Z3620,Z3620⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3719,(R (R Z7518 u44 44) u108 108),(R u1 Z17 1)⟩,⟨Z810,Z4668,Z810,Z810⟩,⟨Z1799,Z5420,Z1799,Z1799⟩,⟨(R u121 Z2551 121),(R Z6713 u74 74),(R u121 Z2551 121),(R u121 Z2551 121)⟩⟩,⟨⟨Z269,Z3974,Z7769,Z269⟩,⟨(R u86 Z1121 86),Z4822,(R u86 Z1121 86),(R u86 Z1121 86)⟩,⟨Z1961,Z5518,Z1961,Z1961⟩,⟨Z2764,(R Z6893 u74 74),Z2764,Z2764⟩⟩,⟨⟨(R Z461 u26 26),(R Z4172 u84 84),(R Z461 u26 26),(R Z461 u26 26)⟩,⟨(R Z1366 u28 28),Z4957,(R Z1366 u28 28),(R Z1366 u28 28)⟩,⟨Z2080,Z5605,Z2080,Z2080⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R Z7072 u28 28) u74 74),(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩⟩,⟨⟨Z663,(R Z4447 u50 50),Z663,Z663⟩,⟨Z1640,Z5052,Z1640,Z1640⟩,⟨(R Z2347 u125 125),Z5736,(R Z2347 u125 125),(R Z2347 u125 125)⟩,⟨Z3434,(R (R Z7289 u44 44) u108 108),Z3434,Z3434⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3762,Z7613,(R u65 Z34 65)⟩,⟨(R (R Z888 u26 26) u50 50),Z4710,(R (R Z888 u26 26) u50 50),(R (R Z888 u26 26) u50 50)⟩,⟨(R (R Z1843 u44 44) u52 52),Z5440,(R (R Z1843 u44 44) u52 52),(R (R Z1843 u44 44) u52 52)⟩,⟨Z2629,(R Z6762 u52 52),Z2629,Z2629⟩⟩,⟨⟨(R u71 Z322 71),Z4024,(R Z7821 u52 52),(R u71 Z322 71)⟩,⟨(R u71 Z1161 71),Z4846,(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R u7 Z1986 7),Z5542,(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨Z2825,Z6925,Z2825,Z2825⟩⟩,⟨⟨Z535,Z4342,Z535,Z535⟩,⟨Z1427,Z4975,Z1427,Z1427⟩,⟨(R u121 Z2125 121),Z5623,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R (R (R Z3119 u122 122) u123 123) u128 128),(R (R (R Z7148 u44 44) u74 74) u108 108),(R (R (R Z3119 u122 122) u123 123) u128 128),(R (R (R Z3119 u122 122) u123 123) u128 128)⟩⟩,⟨⟨(R u7 Z714 7),(R Z4490 u50 50),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R u65 Z1700 65),(R Z5108 u84 84),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2406,Z5770,Z2406,Z2406⟩,⟨Z3505,Z7365,Z3505,Z3505⟩⟩⟩,⟨⟨⟨Z88,Z3824,(R Z7692 u28 28),Z88⟩,⟨Z940,Z4747,Z940,Z940⟩,⟨(R Z1870 u108 108),Z5471,(R Z1870 u108 108),(R Z1870 u108 108)⟩,⟨(R Z2663 u123 123),(R Z6816 u52 52),(R Z2663 u123 123),(R Z2663 u123 123)⟩⟩,⟨⟨(R u7 Z339 7),Z4078,(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R u86 Z1212 86),Z4881,(R u86 Z1212 86),(R u86 Z1212 86)⟩,⟨(R u71 Z2023 71),(R Z5560 u50 50),(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R u127 Z2862 127),(R Z6993 u28 28),(R u127 Z2862 127),(R u127 Z2862 127)⟩⟩,⟨⟨Z577,Z4382,Z577,Z577⟩,⟨(R (R Z1495 u94 94) u125 125),Z5002,(R (R Z1495 u94 94) u125 125),(R (R Z1495 u94 94) u125 125)⟩,⟨Z2209,Z5647,Z2209,Z2209⟩,⟨Z3323,(R (R Z7211 u44 44) u108 108),Z3323,Z3323⟩⟩,⟨⟨(R u71 Z751 71),Z4554,(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1744,(R Z5138 u84 84),Z1744,Z1744⟩,⟨(R u127 Z2446 127),Z5797,(R u127 Z2446 127),(R u127 Z2446 127)⟩,⟨Z3579,(R (R Z7419 u44 44) u108 108),Z3579,Z3579⟩⟩⟩,⟨⟨⟨(R Z188 u84 84),Z3860,(R (R Z7739 u28 28) u52 52),(R Z188 u84 84)⟩,⟨(R Z1046 u22 22),(R Z4766 u84 84),(R Z1046 u22 22),(R Z1046 u22 22)⟩,⟨Z1924,(R Z5496 u50 50),Z1924,Z1924⟩,⟨(R Z2716 u84 84),Z6864,(R Z2716 u84 84),(R Z2716 u84 84)⟩⟩,⟨⟨Z386,(R Z4130 u84 84),Z386,Z386⟩,⟨(R u121 Z1276 121),(R Z4908 u84 84),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2061,Z5584,Z2061,Z2061⟩,⟨Z2914,(R (R (R Z7032 u44 44) u52 52) u108 108),Z2914,Z2914⟩⟩,⟨⟨Z631,Z4422,Z631,Z631⟩,⟨(R u127 Z1583 127),Z5027,(R u127 Z1583 127),(R u127 Z1583 127)⟩,⟨(R (R Z2318 u46 46) u61 61),Z5691,(R (R Z2318 u46 46) u61 61),(R (R Z2318 u46 46) u61 61)⟩,⟨Z3382,(R Z7263 u52 52),Z3382,Z3382⟩⟩,⟨⟨Z794,Z4616,Z794,Z794⟩,⟨Z1763,(R Z5161 u84 84),Z1763,Z1763⟩,⟨(R (R Z2506 u108 108) u128 128),(R Z5826 u50 50),(R (R Z2506 u108 108) u128 128),(R (R Z2506 u108 108) u128 128)⟩,⟨Z3647,(R (R Z7464 u44 44) u108 108),Z3647,Z3647⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3735,(R (R Z7557 u44 44) u108 108),(R u65 Z21 65)⟩,⟨(R u65 Z840 65),(R Z4680 u50 50),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1808,Z5424,Z1808,Z1808⟩,⟨Z2596,Z6725,Z2596,Z2596⟩⟩,⟨⟨Z288,(R Z3980 u84 84),(R (R Z7783 u44 44) u108 108),Z288⟩,⟨(R (R u86 Z1127 86) u94 94),Z4827,(R (R u86 Z1127 86) u94 94),(R (R u86 Z1127 86) u94 94)⟩,⟨Z1966,Z5525,Z1966,Z1966⟩,⟨(R Z2770 u125 125),(R (R (R Z6897 u44 44) u74 74) u108 108),(R Z2770 u125 125),(R Z2770 u125 125)⟩⟩,⟨⟨Z493,(R Z4180 u84 84),Z493,Z493⟩,⟨Z1375,Z4961,Z1375,Z1375⟩,⟨(R u57 Z2086 57),Z5610,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R (R (R (R u121 Z2964 121) u122 122) u123 123) u125 125),(R (R (R Z7078 u44 44) u74 74) u108 108),(R (R (R (R u121 Z2964 121) u122 122) u123 123) u125 125),(R (R (R (R u121 Z2964 121) u122 122) u123 123) u125 125)⟩⟩,⟨⟨Z682,Z4453,Z682,Z682⟩,⟨(R (R Z1655 u94 94) u128 128),(R Z5093 u84 84),(R (R Z1655 u94 94) u128 128),(R (R Z1655 u94 94) u128 128)⟩,⟨(R u126 Z2384 126),(R Z5741 u50 50),(R u126 Z2384 126),(R u126 Z2384 126)⟩,⟨Z3445,Z7294,Z3445,Z3445⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3784,(R (R Z7623 u44 44) u108 108),(R u1 Z39 1)⟩,⟨(R u90 Z899 90),Z4724,(R u90 Z899 90),(R u90 Z899 90)⟩,⟨Z1848,Z5450,Z1848,Z1848⟩,⟨(R Z2637 u52 52),Z6780,(R Z2637 u52 52),(R Z2637 u52 52)⟩⟩,⟨⟨(R u71 Z327 71),Z4038,(R (R (R Z7828 u44 44) u52 52) u108 108),(R u71 Z327 71)⟩,⟨(R u71 Z1169 71),Z4856,(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R u7 Z1995 7),Z5546,(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨Z2832,Z6933,Z2832,Z2832⟩⟩,⟨⟨Z544,Z4351,Z544,Z544⟩,⟨(R u90 Z1436 90),Z4980,(R u90 Z1436 90),(R u90 Z1436 90)⟩,⟨Z2136,Z5629,Z2136,Z2136⟩,⟨(R u126 Z3207 126),(R (R (R Z7163 u44 44) u74 74) u108 108),(R u126 Z3207 126),(R u126 Z3207 126)⟩⟩,⟨⟨(R u7 Z722 7),Z4502,(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1706,(R Z5112 u84 84),Z1706,Z1706⟩,⟨Z2428,(R Z5776 u50 50),Z2428,Z2428⟩,⟨Z3515,Z7378,Z3515,Z3515⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3828,(R (R Z7701 u44 44) u108 108),(R u7 (R u1 Z101 1) 7)⟩,⟨(R Z967 u84 84),(R Z4754 u84 84),(R Z967 u84 84),(R Z967 u84 84)⟩,⟨Z1899,Z5477,Z1899,Z1899⟩,⟨Z2694,(R (R Z6835 u44 44) u108 108),Z2694,Z2694⟩⟩,⟨⟨(R u7 Z343 7),Z4090,(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R u86 Z1224 86),Z4886,(R u86 Z1224 86),(R u86 Z1224 86)⟩,⟨Z2038,(R Z5566 u50 50),Z2038,Z2038⟩,⟨(R u127 Z2869 127),(R (R Z6999 u28 28) u52 52),(R u127 Z2869 127),(R u127 Z2869 127)⟩⟩,⟨⟨(R Z593 u74 74),Z4396,(R Z593 u74 74),(R Z593 u74 74)⟩,⟨(R u62 (R u30 Z1504 30) 62),Z5010,(R u62 (R u30 Z1504 30) 62),(R u62 (R u30 Z1504 30) 62)⟩,⟨Z2226,Z5656,Z2226,Z2226⟩,⟨Z3337,(R (R Z7223 u44 44) u108 108),Z3337,Z3337⟩⟩,⟨⟨Z771,Z4571,Z771,Z771⟩,⟨Z1751,(R (R Z5142 u50 50) u84 84),Z1751,Z1751⟩,⟨(R (R (R Z2475 u44 44) u46 46) u64 64),(R Z5804 u50 50),(R (R (R Z2475 u44 44) u46 46) u64 64),(R (R (R Z2475 u44 44) u46 46) u64 64)⟩,⟨Z3599,(R Z7434 u28 28),Z3599,Z3599⟩⟩⟩,⟨⟨⟨(R Z192 u84 84),Z3864,(R (R Z7746 u28 28) u52 52),(R Z192 u84 84)⟩,⟨(R u86 Z1056 86),(R Z4807 u50 50),(R u86 Z1056 86),(R u86 Z1056 86)⟩,⟨Z1937,Z5501,Z1937,Z1937⟩,⟨Z2731,(R (R Z6870 u44 44) u108 108),Z2731,Z2731⟩⟩,⟨⟨(R u1 Z398 1),(R Z4138 u84 84),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u90 Z1316 90),(R Z4913 u84 84),(R u90 Z1316 90),(R u90 Z1316 90)⟩,⟨Z2068,Z5590,Z2068,Z2068⟩,⟨Z2923,(R (R Z7043 u28 28) u74 74),Z2923,Z2923⟩⟩,⟨⟨Z646,Z4427,Z646,Z646⟩,⟨(R u127 Z1592 127),Z5033,(R u127 Z1592 127),(R u127 Z1592 127)⟩,⟨Z2322,(R Z5696 u50 50),Z2322,Z2322⟩,⟨Z3388,(R (R Z7268 u44 44) u108 108),Z3388,Z3388⟩⟩,⟨⟨Z798,(R Z4628 u50 50),Z798,Z798⟩,⟨Z1770,(R Z5169 u84 84),Z1770,Z1770⟩,⟨(R u57 Z2522 57),(R Z5839 u50 50),(R u57 Z2522 57),(R u57 Z2522 57)⟩,⟨Z3654,(R Z7472 u52 52),Z3654,Z3654⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3741,(R (R Z7584 u44 44) u108 108),(R u65 Z26 65)⟩,⟨(R u65 Z849 65),(R Z4684 u50 50),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1816,Z5429,Z1816,Z1816⟩,⟨Z2605,(R Z6733 u74 74),Z2605,Z2605⟩⟩,⟨⟨(R u86 Z292 86),Z3996,(R Z7801 u52 52),(R u86 Z292 86)⟩,⟨(R u7 Z1135 7),Z4834,(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z1972,Z5532,Z1972,Z1972⟩,⟨(R u126 Z2806 126),Z6911,(R u126 Z2806 126),(R u126 Z2806 126)⟩⟩,⟨⟨Z509,Z4318,Z509,Z509⟩,⟨(R Z1390 u123 123),Z4967,(R Z1390 u123 123),(R Z1390 u123 123)⟩,⟨(R u57 Z2095 57),Z5614,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u57 Z3032 57),(R (R (R Z7114 u44 44) u74 74) u108 108),(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨(R (R Z701 u74 74) u94 94),Z4460,(R (R Z701 u74 74) u94 94),(R (R Z701 u74 74) u94 94)⟩,⟨(R u1 Z1663 1),(R Z5099 u84 84),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u126 Z2391 126),Z5757,(R u126 Z2391 126),(R u126 Z2391 126)⟩,⟨Z3471,(R (R Z7303 u44 44) u108 108),Z3471,Z3471⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3803,(R Z7641 u52 52),(R u1 Z44 1)⟩,⟨(R u90 Z910 90),Z4739,(R u90 Z910 90),(R u90 Z910 90)⟩,⟨Z1857,Z5459,Z1857,Z1857⟩,⟨Z2646,(R Z6791 u52 52),Z2646,Z2646⟩⟩,⟨⟨(R u71 Z331 71),Z4062,(R Z7842 u52 52),(R u71 Z331 71)⟩,⟨(R u71 Z1175 71),Z4864,(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R u71 Z2010 71),Z5551,(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨Z2852,Z6940,Z2852,Z2852⟩⟩,⟨⟨Z548,Z4356,Z548,Z548⟩,⟨(R u30 Z1450 30),(R Z4985 u50 50),(R u30 Z1450 30),(R u30 Z1450 30)⟩,⟨Z2167,Z5635,Z2167,Z2167⟩,⟨(R (R u127 (R (R Z3259 u123 123) u125 125) 127) u128 128),Z7173,(R (R u127 (R (R Z3259 u123 123) u125 125) 127) u128 128),(R (R u127 (R (R Z3259 u123 123) u125 125) 127) u128 128)⟩⟩,⟨⟨(R u71 Z736 71),(R Z4529 u50 50),(R u71 Z736 71),(R u71 Z736 71)⟩,⟨Z1717,(R Z5118 u84 84),Z1717,Z1717⟩,⟨(R u127 Z2435 127),Z5784,(R u127 Z2435 127),(R u127 Z2435 127)⟩,⟨Z3524,Z7398,Z3524,Z3524⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3832,(R (R Z7714 u44 44) u108 108),(R u71 (R u65 Z127 65) 71)⟩,⟨Z976,(R Z4758 u84 84),Z976,Z976⟩,⟨Z1905,Z5484,Z1905,Z1905⟩,⟨Z2700,(R (R (R Z6844 u28 28) u44 44) u108 108),Z2700,Z2700⟩⟩,⟨⟨(R u71 Z363 71),(R Z4099 u50 50),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R u57 Z1248 57),(R Z4891 u50 50),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2044,Z5570,Z2044,Z2044⟩,⟨(R (R (R Z2899 u52 52) u54 54) u64 64),Z7017,(R (R (R Z2899 u52 52) u54 54) u64 64),(R (R (R Z2899 u52 52) u54 54) u64 64)⟩⟩,⟨⟨(R Z597 u108 108),(R Z4400 u50 50),(R Z597 u108 108),(R Z597 u108 108)⟩,⟨Z1553,Z5016,Z1553,Z1553⟩,⟨(R (R Z2238 u108 108) u123 123),(R Z5666 u50 50),(R (R Z2238 u108 108) u123 123),(R (R Z2238 u108 108) u123 123)⟩,⟨Z3353,Z7241,Z3353,Z3353⟩⟩,⟨⟨Z778,Z4590,Z778,Z778⟩,⟨Z1755,(R Z5149 u84 84),Z1755,Z1755⟩,⟨Z2482,Z5811,Z2482,Z2482⟩,⟨Z3613,(R Z7444 u28 28),Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),Z3881,(R (R (R Z7755 u28 28) u44 44) u108 108),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u86 Z1103 86),Z4814,(R u86 Z1103 86),(R u86 Z1103 86)⟩,⟨(R (R Z1950 u46 46) u54 54),Z5509,(R (R Z1950 u46 46) u54 54),(R (R Z1950 u46 46) u54 54)⟩,⟨(R (R Z2741 u54 54) u61 61),(R (R Z6878 u44 44) u108 108),(R (R Z2741 u54 54) u61 61),(R (R Z2741 u54 54) u61 61)⟩⟩,⟨⟨(R u65 Z428 65),(R Z4154 u84 84),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R (R (R u90 (R Z1340 u74 74) 90) u94 94) u122 122),(R Z4917 u84 84),(R (R (R u90 (R Z1340 u74 74) 90) u94 94) u122 122),(R (R (R u90 (R Z1340 u74 74) 90) u94 94) u122 122)⟩,⟨Z2072,Z5595,Z2072,Z2072⟩,⟨(R Z2929 u128 128),(R Z7055 u74 74),(R Z2929 u128 128),(R Z2929 u128 128)⟩⟩,⟨⟨Z651,Z4431,Z651,Z651⟩,⟨(R u127 Z1598 127),Z5039,(R u127 Z1598 127),(R u127 Z1598 127)⟩,⟨Z2332,Z5713,Z2332,Z2332⟩,⟨Z3417,(R Z7276 u52 52),Z3417,Z3417⟩⟩,⟨⟨Z802,Z4644,Z802,Z802⟩,⟨Z1787,(R Z5176 u84 84),Z1787,Z1787⟩,⟨(R u121 Z2535 121),Z5850,(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3677,(R (R Z7483 u44 44) u108 108),Z3677,Z3677⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p35038 ok35038)
