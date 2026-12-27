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
private def s41331 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3342663) (lf 828747003898052630) (lf 90117)) (node (lf 106113677910169) (lf 963882479503720524) (lf 106113677910169) (lf 106113677910169)) (node (lf 117111747289283) (lf 1053942375476805672) (lf 117111747289283) (lf 117111747289283)) (node (lf 14967038159) (lf 9150620998433449492552) (lf 14967038159) (lf 14967038159))) (node (node (lf 106507) (lf 3482023) (lf 104463939911706) (lf 106507)) (node (lf 10994520702000933650442) (lf 6715317487938654404632) (lf 10994520702000933650442) (lf 10994520702000933650442)) (node (lf 99739700883462732043010058) (lf 7822257256844736544822) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 131957033582792) (lf 8855491115348650704982) (lf 131957033582792) (lf 131957033582792))) (node (node (lf 5570224147) (lf 918820095219302428) (lf 8781442903887011250214) (lf 5570224147)) (node (lf 1466419) (lf 7822338305145354944536) (lf 1466419) (lf 1466419)) (node (lf 62128917192783) (lf 7527136375461634375738) (lf 62128917192783) (lf 62128917192783)) (node (lf 132507057660081) (lf 127555697967112) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 120407194837147) (lf 918836587625283642) (lf 7305793463174249873470) (lf 120407194837147)) (node (lf 532539) (lf 8855274910680699322396) (lf 532539) (lf 532539)) (node (lf 47834326425623) (lf 8043699256020504772672) (lf 47834326425623) (lf 47834326425623)) (node (lf 3244303) (lf 936849886958714892) (lf 3244303) (lf 3244303)))) (node (node (node (lf 1597575) (lf 3490133) (lf 93468555034646) (lf 1597575)) (node (lf 8265006124671624773776) (lf 1008922874092453972) (lf 8265006124671624773776) (lf 8265006124671624773776)) (node (lf 98530627489893313900199942) (lf 954868679756480552) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 1013431976714698912) (lf 9150548943038434689100) (lf 1013431976714698912) (lf 1013431976714698912))) (node (node (lf 13758505101) (lf 3187075) (lf 7674593220167616217120) (lf 13758505101)) (node (lf 15906250917) (lf 918817891967893528) (lf 15906250917) (lf 15906250917)) (node (lf 44535388921869) (lf 8855301946572114755638) (lf 44535388921869) (lf 44535388921869)) (node (lf 131407411962027) (lf 9150666050922397696102) (lf 131407411962027) (lf 131407411962027))) (node (node (lf 10182981046451145187332) (lf 100064886702120) (lf 7305703380186586021930) (lf 10182981046451145187332)) (node (lf 1458340) (lf 8265123213309972791320) (lf 1458340) (lf 1458340)) (node (lf 123709085556937) (lf 8855337977568157040698) (lf 123709085556937) (lf 123709085556937)) (node (lf 1728691) (lf 675616911396077580) (lf 1728691) (lf 1728691))) (node (node (lf 1946378261) (lf 1080966174479351866) (lf 15570862148) (lf 1946378261)) (node (lf 12819325111) (lf 8265042150715703230492) (lf 12819325111) (lf 12819325111)) (node (lf 50033349713947) (lf 8634040102376557953088) (lf 50033349713947) (lf 50033349713947)) (node (lf 3490073) (lf 130851279847436) (lf 3490073) (lf 3490073)))) (node (node (node (lf 4630814725) (lf 3408225) (lf 1044942875756363798) (lf 4630814725)) (node (lf 1351717) (lf 1053959969609433174) (lf 1351717) (lf 1351717)) (node (lf 8486466157489772093574) (lf 1035940071326973992) (lf 8486466157489772093574) (lf 8486466157489772093574)) (node (lf 23891558468) (lf 8043744303011894837332) (lf 23891558468) (lf 23891558468))) (node (node (lf 1433735) (lf 83572212170776) (lf 7305793446681575456800) (lf 1433735)) (node (lf 4228243495) (lf 8633895965198249279512) (lf 4228243495) (lf 4228243495)) (node (lf 114912724033677) (lf 8633995060882726027318) (lf 114912724033677) (lf 114912724033677)) (node (lf 62129856929871) (lf 6124994647185017716744) (lf 62129856929871) (lf 62129856929871))) (node (node (lf 118208171532435) (lf 128651921014824) (lf 104465416306736) (lf 118208171532435)) (node (lf 105015642841239) (lf 864776894657396764) (lf 105015642841239) (lf 105015642841239)) (node (lf 1728595) (lf 9150539925943575281722) (lf 1728595) (lf 1728595)) (node (lf 16712007864) (lf 1044917586317459468) (lf 16712007864) (lf 16712007864))) (node (node (lf 4228128799) (lf 1035933476472012864) (lf 15571075166) (lf 4228128799)) (node (lf 106115624272032) (lf 8486457122796149047324) (lf 106115624272032) (lf 106115624272032)) (node (lf 999920078253801626) (lf 9150666030031676768320) (lf 999920078253801626) (lf 999920078253801626)) (node (lf 3424553) (lf 792721498568917012) (lf 3424553) (lf 3424553)))) (node (node (node (lf 1630343) (lf 3539303) (lf 6272613645666841002010) (lf 1630343)) (node (lf 127005875298467) (lf 1117015861950873696) (lf 127005875298467) (lf 127005875298467)) (node (lf 128107132035269) (lf 1008926169741606952) (lf 128107132035269) (lf 128107132035269)) (node (lf 128108608413863) (lf 8855473099850629562452) (lf 128108608413863) (lf 128108608413863))) (node (node (lf 5436219409) (lf 1053925884748972056) (lf 91270471270436) (lf 5436219409)) (node (lf 35737416572945) (lf 7822284261949826400280) (lf 35737416572945) (lf 35737416572945)) (node (lf 6375989323) (lf 8265123229802647207990) (lf 6375989323) (lf 6375989323)) (node (lf 16040943791) (lf 90169080578056) (lf 16040943791) (lf 16040943791))) (node (node (lf 101715631349911) (lf 981884783653765174) (lf 127556101013566) (lf 101715631349911)) (node (lf 1116998273120780440) (lf 7896026204447548293148) (lf 1116998273120780440) (lf 1116998273120780440)) (node (lf 14698569875) (lf 8855473085556978401338) (lf 14698569875) (lf 14698569875)) (node (lf 3326211) (lf 7453205258689818394636) (lf 3326211) (lf 3326211))) (node (node (lf 14966579351) (lf 954873077803057163) (lf 14966579351) (lf 14966579351)) (node (lf 15235375299) (lf 8634085118581622439964) (lf 15235375299) (lf 15235375299)) (node (lf 53332690034767) (lf 8043744296414825070664) (lf 53332690034767) (lf 53332690034767)) (node (lf 3522875) (lf 12751192084) (lf 3522875) (lf 3522875))))) (node (node (node (node (lf 286731) (lf 3195211) (lf 828750302432985110) (lf 286731)) (node (lf 106113677893785) (lf 1035940073810214988) (lf 106113677893785) (lf 106113677893785)) (node (lf 954875284611965122) (lf 900822184887795752) (lf 954875284611965122) (lf 954875284611965122)) (node (lf 53332689952801) (lf 7896161338824648720460) (lf 53332689952801) (lf 53332689952801))) (node (node (lf 1155211) (lf 3424627) (lf 7674737332057157451802) (lf 1155211)) (node (lf 12550758563) (lf 7526974227183351070744) (lf 12550758563) (lf 12550758563)) (node (lf 129206375243971) (lf 8486340043499488362550) (lf 129206375243971) (lf 129206375243971)) (node (lf 1925227) (lf 8855446081551400173658) (lf 1925227) (lf 1925227))) (node (node (lf 14161207443) (lf 963856091224653852) (lf 127555698212902) (lf 14161207443)) (node (lf 1499315) (lf 8855355973274968883224) (lf 1499315) (lf 1499315)) (node (lf 62128917192781) (lf 8265006138411358617658) (lf 62128917192781) (lf 62128917192781)) (node (lf 1085498367919390896) (lf 107761266884616) (lf 1085498367919390896) (lf 1085498367919390896))) (node (node (lf 102815008776339) (lf 954865384912748602) (lf 108864402407486) (lf 102815008776339)) (node (lf 1564735) (lf 7822284264148849655836) (lf 1564735) (lf 1564735)) (node (lf 122609976631495) (lf 8855355995265201438784) (lf 122609976631495) (lf 122609976631495)) (node (lf 3178773) (lf 104463000387596) (lf 3178773) (lf 3178773)))) (node (node (node (lf 1335443) (lf 3424599) (lf 1044931880639922198) (lf 1335443)) (node (lf 2885984291) (lf 1053958870366240852) (lf 2885984291) (lf 2885984291)) (node (lf 98531217821735768159698950) (lf 1053947873035026472) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 843875) (lf 8855419052257054507084) (lf 843875) (lf 843875))) (node (node (lf 13758603405) (lf 83571943604235) (lf 93469226123296) (lf 13758603405)) (node (lf 129754184630436) (lf 1008889885857480728) (lf 129754184630436) (lf 129754184630436)) (node (lf 1495239061920104460) (lf 7896107283534492270646) (lf 1495239061920104460) (lf 1495239061920104460)) (node (lf 1071986469458690218) (lf 5903588682303826657288) (lf 1071986469458690218) (lf 1071986469458690218))) (node (node (lf 30238650343447) (lf 109960223064104) (lf 107763548586026) (lf 30238650343447)) (node (lf 34638307581975) (lf 8486511163792654336024) (lf 34638307581975) (lf 34638307581975)) (node (lf 123709085556881) (lf 8043699252721969889338) (lf 123709085556881) (lf 123709085556881)) (node (lf 8121147447) (lf 855760899175251980) (lf 8121147447) (lf 8121147447))) (node (node (lf 88521223397517) (lf 1116994971498381370) (lf 1044949476047454278) (lf 88521223397517)) (node (lf 12819292319) (lf 9150485866255372320796) (lf 12819292319) (lf 12819292319)) (node (lf 1558295504352788506) (lf 8486484164185122619456) (lf 1558295504352788506) (lf 1558295504352788506)) (node (lf 3277083) (lf 101165136265236) (lf 3277083) (lf 3277083)))) (node (node (node (lf 11074117765) (lf 3514795) (lf 7674755344256643710998) (lf 11074117765)) (node (lf 1351843) (lf 1117010364661170262) (lf 1351843) (lf 1351843)) (node (lf 40136939708425) (lf 963886874261880872) (lf 40136939708425) (lf 40136939708425)) (node (lf 1892455) (lf 8855401042256591503444) (lf 1892455) (lf 1892455))) (node (node (lf 1695919) (lf 837753102903230488) (lf 7674737335355692335136) (lf 1695919)) (node (lf 11879702695) (lf 7379535382582227583000) (lf 11879702695) (lf 11879702695)) (node (lf 8707854109071898132676) (lf 8043735279319965663286) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 13503521126143398363182) (lf 8781325793804024987656) (lf 13503521126143398363182) (lf 13503521126143398363182))) (node (node (lf 7896026202252887867526) (lf 136348502523944) (lf 108863462883376) (lf 7896026202252887867526)) (node (lf 828762948696850582) (lf 963856087935942684) (lf 828762948696850582) (lf 828762948696850582)) (node (lf 6107619411) (lf 8855401027962940342330) (lf 6107619411) (lf 6107619411)) (node (lf 1949918) (lf 7010456379322219577356) (lf 1949918) (lf 1949918))) (node (node (lf 6375596059) (lf 1053947873035026443) (lf 6375596059) (lf 6375596059)) (node (lf 4765294659) (lf 8043744272225569259548) (lf 4765294659) (lf 4765294659)) (node (lf 14832853205) (lf 8265060189303468556360) (lf 14832853205) (lf 14832853205)) (node (lf 3195179) (lf 891800691847462932) (lf 3195179) (lf 3195179)))) (node (node (node (lf 79790579942186610048679940) (lf 3457387) (lf 7305631313796454940698) (lf 79790579942186610048679940)) (node (lf 1035927981531652230) (lf 1053968765970890854) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 1044949476249747652) (lf 1053965465221333032) (lf 1044949476249747652) (lf 1044949476249747652)) (node (lf 131407143297191) (lf 9150666041026793046100) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 14026940557) (lf 85770966990876) (lf 1044931881579446308) (lf 14026940557)) (node (lf 11215908654132681310224) (lf 8486367048604578218008) (lf 11215908654132681310224) (lf 11215908654132681310224)) (node (lf 14027448523) (lf 9150566945342316298294) (lf 14027448523) (lf 14027448523)) (node (lf 1974385) (lf 91268592222216) (lf 1974385) (lf 1974385))) (node (node (lf 87971199107208) (lf 1035927979182309430) (lf 127556503666756) (lf 87971199107208)) (node (lf 3959840795) (lf 8633895967397272535068) (lf 3959840795) (lf 3959840795)) (node (lf 186922681647172) (lf 9150666026733141884986) (lf 186922681647172) (lf 186922681647172)) (node (lf 3547567) (lf 90169349013516) (lf 3547567) (lf 3547567))) (node (node (lf 53330676293663) (lf 981894679258415176) (lf 53330676293663) (lf 53330676293663)) (node (lf 46734143692867) (lf 8855473069064303984668) (lf 46734143692867) (lf 46734143692867)) (node (lf 12913153249393756520478) (lf 9150548940839411433544) (lf 12913153249393756520478) (lf 12913153249393756520478)) (node (lf 3350935) (lf 127556502716436) (lf 3350935) (lf 3350935))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3457357) (lf 828752501456273430) (lf 77978150488493595035746308)) (node (lf 123708011454621) (lf 1117004865827602439) (lf 123708011454621) (lf 123708011454621)) (node (lf 954875284410613892) (lf 981886979388424232) (lf 954875284410613892) (lf 954875284410613892)) (node (lf 1585320401457250336) (lf 8634031101774372962380) (lf 1585320401457250336) (lf 1585320401457250336))) (node (node (lf 1155085) (lf 3252619) (lf 6125057710773940551712) (lf 1155085)) (node (lf 8633913991695749628042) (lf 8264843990133075312664) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 129207314768067) (lf 7379562420672666271798) (lf 129207314768067) (lf 129207314768067)) (node (lf 1630363545429098538) (lf 9150666044325327929434) (lf 1630363545429098538) (lf 1630363545429098538))) (node (node (lf 46730922074131) (lf 1035913685262712860) (lf 7674737338654227218470) (lf 46730922074131)) (node (lf 12550856883) (lf 8634031073187070640152) (lf 12550856883) (lf 12550856883)) (node (lf 101553310987325458780586000) (lf 9150449853951027707962) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 974931) (lf 7674755336560062316552) (lf 974931) (lf 974931))) (node (node (lf 8043618172539944263818) (lf 981886982677020730) (lf 15570812990) (lf 8043618172539944263818)) (node (lf 11732417495893935505438) (lf 8486367050803601473564) (lf 11732417495893935505438) (lf 11732417495893935505438)) (node (lf 122060220809366) (lf 8265096213702441074752) (lf 122060220809366) (lf 122060220809366)) (node (lf 3211543) (lf 7674737324360576057356) (lf 3211543) (lf 3211543)))) (node (node (node (lf 872488965) (lf 3391835) (lf 12349259798) (lf 872488965)) (node (lf 11476967587) (lf 1080980468130512980) (lf 11476967587) (lf 11476967587)) (node (lf 118211393167559) (lf 954873077803057192) (lf 118211393167559) (lf 118211393167559)) (node (lf 7181492323) (lf 8855446073854818779212) (lf 7181492323) (lf 7181492323))) (node (node (lf 1187975) (lf 102263909990407) (lf 855785095008075808) (lf 1187975)) (node (lf 1433647) (lf 1116976278524985368) (lf 1433647) (lf 1433647)) (node (lf 121510062301387) (lf 8633977046484216512566) (lf 121510062301387) (lf 121510062301387)) (node (lf 16175177963) (lf 76974940848136) (lf 16175177963) (lf 16175177963))) (node (node (lf 47832447049751) (lf 116557292929064) (lf 1044943976610185258) (lf 47832447049751)) (node (lf 11437512784544503578646) (lf 8634112137980363456536) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 132505178546321) (lf 8855355991966666555450) (lf 132505178546321) (lf 132505178546321)) (node (lf 2039929) (lf 9395404812) (lf 2039929) (lf 2039929))) (node (node (lf 87971467575436) (lf 918839886428602432) (lf 1044949476315889738) (lf 87971467575436)) (node (lf 4362477601) (lf 8265060165114212745244) (lf 4362477601) (lf 4362477601)) (node (lf 122610379350171) (lf 8634085138372831739968) (lf 122610379350171) (lf 122610379350171)) (node (lf 3277089) (lf 747682203089190932) (lf 3277089) (lf 3277089)))) (node (node (node (lf 1105927) (lf 3424613) (lf 1044949472826228758) (lf 1105927)) (node (lf 30239724216359) (lf 1053962168901124186) (lf 30239724216359) (lf 30239724216359)) (node (lf 1477224663142154248) (lf 1053958868151468072) (lf 1477224663142154248) (lf 1477224663142154248)) (node (lf 13208400242012121219142) (lf 8634058127770183745620) (lf 13208400242012121219142) (lf 13208400242012121219142))) (node (node (lf 2214731789) (lf 918817895927611416) (lf 114359947362336) (lf 2214731789)) (node (lf 12819226795) (lf 8043618169236979400728) (lf 12819226795) (lf 12819226795)) (node (lf 8707854107422429315212) (lf 8855392018564662329398) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 132507192090831) (lf 6051252706886319079432) (lf 132507192090831) (lf 132507192090831))) (node (node (lf 18143619768341) (lf 864791193073483830) (lf 1044946176036126768) (lf 18143619768341)) (node (lf 12416639129) (lf 1053928081825529884) (lf 12416639129) (lf 12416639129)) (node (lf 14430150867) (lf 8634058113476532584506) (lf 14430150867) (lf 14430150867)) (node (lf 15973728446) (lf 84671790792716) (lf 15973728446) (lf 15973728446))) (node (node (lf 10805829787) (lf 1116998269764829248) (lf 10805829787) (lf 10805829787)) (node (lf 13356277955) (lf 8855401011470265925660) (lf 13356277955) (lf 13356277955)) (node (lf 15101305037) (lf 9150503904843137646664) (lf 15101305037) (lf 15101305037)) (node (lf 3211569) (lf 11006148628) (lf 3211569) (lf 3211569)))) (node (node (node (lf 110511187370117) (lf 3244399) (lf 7231871359099246788634) (lf 110511187370117)) (node (lf 26940786663433) (lf 1117019160485757030) (lf 26940786663433) (lf 26940786663433)) (node (lf 1044949476249747592) (lf 1080990361923141672) (lf 1044949476249747592) (lf 1044949476249747592)) (node (lf 1071984270166769830) (lf 9150566962934502342742) (lf 1071984270166769830) (lf 1071984270166769830))) (node (node (lf 11879587985) (lf 837755296490422283) (lf 114360215797796) (lf 11879587985)) (node (lf 12953460911) (lf 7527172385566955733016) (lf 12953460911) (lf 12953460911)) (node (lf 13893198023) (lf 9150593966940080570422) (lf 13893198023) (lf 13893198023)) (node (lf 202317723467824) (lf 828759097586614280) (lf 202317723467824) (lf 202317723467824))) (node (node (lf 101165808427144) (lf 1053942377691824182) (lf 13557497930) (lf 101165808427144)) (node (lf 11584834533905444192282) (lf 7379535384781250838556) (lf 11584834533905444192282) (lf 11584834533905444192282)) (node (lf 121510330785989) (lf 8043681241621995257920) (lf 121510330785989) (lf 121510330785989)) (node (lf 3293449) (lf 1044926382410612748) (lf 3293449) (lf 3293449))) (node (node (lf 53328528744465) (lf 1053952273296474184) (lf 53328528744465) (lf 53328528744465)) (node (lf 5167980613) (lf 9150666010240467468316) (lf 5167980613) (lf 5167980613)) (node (lf 123710025162959) (lf 8855419050058031251528) (lf 123710025162959) (lf 123710025162959)) (node (lf 3522881) (lf 13556596756) (lf 3522881) (lf 3522881))))) (node (node (node (node (lf 1335429) (lf 3375445) (lf 7453232285785140805654) (lf 1335429)) (node (lf 123708011454609) (lf 963886877550231636) (lf 123708011454609) (lf 123708011454609)) (node (lf 47834058006599) (lf 1080966172666970152) (lf 47834058006599) (lf 47834058006599)) (node (lf 123710025113761) (lf 8265105227498765598796) (lf 123710025113761) (lf 123710025113761))) (node (node (lf 9887797112474035109892) (lf 3449251) (lf 6494001599448057430048) (lf 9887797112474035109892)) (node (lf 11476967565) (lf 9150287705672744402968) (lf 11476967565) (lf 11476967565)) (node (lf 8634058123378647646346) (lf 8043645207327418089526) (lf 8634058123378647646346) (lf 8634058123378647646346)) (node (lf 131407546245323) (lf 8855491120846208843872) (lf 131407546245323) (lf 131407546245323))) (node (node (lf 10182728842672787832836) (lf 1080949681804935196) (lf 114360350015526) (lf 10182728842672787832836)) (node (lf 12550824083) (lf 8486466127796380549144) (lf 12550824083) (lf 12550824083)) (node (lf 132505178595533) (lf 8043681238323460374586) (lf 132505178595533) (lf 132505178595533)) (node (lf 679987) (lf 1044949471886704648) (lf 679987) (lf 679987))) (node (node (lf 18143888236565) (lf 1035930175722176523) (lf 1044946177378304068) (lf 18143888236565)) (node (lf 12953575611) (lf 7527172387765978988572) (lf 12953575611) (lf 12953575611)) (node (lf 1794139) (lf 9150539929242110165056) (lf 1794139) (lf 1794139)) (node (lf 3326231) (lf 114358605185036) (lf 3326231) (lf 3326231)))) (node (node (node (lf 1409392645) (lf 3211615) (lf 7305793441184017317910) (lf 1409392645)) (node (lf 12013854883) (lf 981902375839809622) (lf 12013854883) (lf 12013854883)) (node (lf 127008023044291) (lf 954875276826345512) (lf 127008023044291) (lf 127008023044291)) (node (lf 15772442819) (lf 9150621000632472748108) (lf 15772442819) (lf 15772442819))) (node (node (lf 1302667) (lf 702645113813434392) (lf 127555698163744) (lf 1302667)) (node (lf 7449485359) (lf 7527091320773662916632) (lf 7449485359) (lf 7449485359)) (node (lf 130305886871749) (lf 7896125297933001785398) (lf 130305886871749) (lf 130305886871749)) (node (lf 1974509) (lf 720650709317615624) (lf 1974509) (lf 1974509))) (node (node (lf 87421443301523) (lf 119856096297000) (lf 909828291610361904) (lf 87421443301523)) (node (lf 105015777091751) (lf 9150638986443679940632) (lf 105015777091751) (lf 105015777091751)) (node (lf 8855378520966094717072) (lf 8265096210403906191418) (lf 8855378520966094717072) (lf 8855378520966094717072)) (node (lf 3080313) (lf 7231799293808627335180) (lf 3080313) (lf 3080313))) (node (node (lf 120957017759884) (lf 981890280943468608) (lf 1071984268219891786) (lf 120957017759884)) (node (lf 106115691323553) (lf 9150503880653881835548) (lf 106115691323553) (lf 106115691323553)) (node (lf 122610245001371) (lf 8855473088855513284672) (lf 122610245001371) (lf 122610245001371)) (node (lf 3211559) (lf 10334978068) (lf 3211559) (lf 3211559)))) (node (node (node (lf 581639) (lf 3359079) (lf 1044957169407737878) (lf 581639)) (node (lf 88858040197222780681601030) (lf 1035951068658057312) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 110514274869385) (lf 1008923970718318632) (lf 110514274869385) (lf 110514274869385)) (node (lf 128108608643271) (lf 8634085149367948017748) (lf 128108608643271) (lf 128108608643271))) (node (node (lf 3288473609) (lf 981868290710913048) (lf 130852622024736) (lf 3288473609)) (node (lf 16040583343) (lf 8855274908481676066840) (lf 16040583343) (lf 16040583343)) (node (lf 5436465223) (lf 8486466144289054965814) (lf 5436465223) (lf 5436465223)) (node (lf 16175194319) (lf 7674566185375712411656) (lf 16175194319) (lf 16175194319))) (node (node (lf 1261025489527685140) (lf 918834388870463542) (lf 130853695766576) (lf 1261025489527685140)) (node (lf 136901614297241) (lf 7084369465202851627036) (lf 136901614297241) (lf 136901614297241)) (node (lf 14698602707) (lf 8634085135074296856634) (lf 14698602707) (lf 14698602707)) (node (lf 3227907) (lf 6493974566855176880140) (lf 3227907) (lf 3227907))) (node (node (lf 10671579287) (lf 918844280247222283) (lf 10671579287) (lf 10671579287)) (node (lf 13624729795) (lf 8634058096983858167836) (lf 13624729795) (lf 13624729795)) (node (lf 14832738461) (lf 8486457146985404858440) (lf 14832738461) (lf 14832738461)) (node (lf 3408183) (lf 11408850964) (lf 3408183) (lf 3408183)))) (node (node (node (lf 900799099506311300) (lf 3375473) (lf 1044931880908357658) (lf 900799099506311300)) (node (lf 1333088032240467976) (lf 1117021359777448042) (lf 1333088032240467976) (lf 1333088032240467976)) (node (lf 58829174317131) (lf 1117024657037197352) (lf 58829174317131) (lf 58829174317131)) (node (lf 136904835915977) (lf 9150593984532266614870) (lf 136904835915977) (lf 136904835915977))) (node (node (lf 1204243) (lf 900805696441352220) (lf 828759099599880230) (lf 1204243)) (node (lf 16174817457) (lf 8265042148516679974936) (lf 16174817457) (lf 16174817457)) (node (lf 16040714439) (lf 8855491097756464660534) (lf 16040714439) (lf 16040714439)) (node (lf 132507192074417) (lf 8781442887394336833544) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 50031738707987) (lf 1116992772475125814) (lf 14899675230) (lf 50031738707987)) (node (lf 104466155454634) (lf 8043618171436002656284) (lf 104466155454634) (lf 104466155454634)) (node (lf 120960574963908) (lf 8855337980866691924032) (lf 120960574963908) (lf 120960574963908)) (node (lf 3260685) (lf 96766418878476) (lf 3260685) (lf 3260685))) (node (node (lf 87046200935750735069642768) (lf 1117002668079775816) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (node (lf 5704818693) (lf 954863182198259752) (lf 5704818693) (lf 5704818693)) (node (lf 14967070935) (lf 8855446071655795523656) (lf 14967070935) (lf 14967070935)) (node (lf 3211591) (lf 1900564) (lf 3211591) (lf 3211591)))))) (node (node (node (node (node (lf 155653) (lf 3408201) (lf 7674539171474529533974) (lf 155653)) (node (lf 123705863954585) (lf 1008918475777507404) (lf 123705863954585) (lf 123705863954585)) (node (lf 117111747322053) (lf 1080963973643681832) (lf 117111747322053) (lf 117111747322053)) (node (lf 14967038111) (lf 8855491107652069310536) (lf 14967038111) (lf 14967038111))) (node (node (lf 221195) (lf 3506545) (lf 7305793443383040573466) (lf 221195)) (node (lf 10994736874783047434250) (lf 6862891440528599253016) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 99740291179273090748661770) (lf 7896044233139708969014) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 136355080093896) (lf 9150639020528540401750) (lf 136355080093896) (lf 136355080093896))) (node (node (lf 5570256915) (lf 954848888546885639) (lf 882806693175001126) (lf 5570256915)) (node (lf 3959873587) (lf 8265060162915189489688) (lf 3959873587) (lf 3959873587)) (node (lf 53331750395977) (lf 7822284280641524072506) (lf 53331750395977) (lf 53331750395977)) (node (lf 132506789224625) (lf 104462731952136) (lf 132506789224625) (lf 132506789224625))) (node (node (lf 102814874558611) (lf 918836587893719098) (lf 107764890763326) (lf 102814874558611)) (node (lf 483357) (lf 9150422815860589019164) (lf 483357) (lf 483357)) (node (lf 52232641372183) (lf 8265060184905422045248) (lf 52232641372183) (lf 52232641372183)) (node (lf 3260687) (lf 12349177868) (lf 3260687) (lf 3260687)))) (node (node (node (lf 1204363) (lf 3539285) (lf 7305703369191469744150) (lf 1204363)) (node (lf 8265006124671624741008) (lf 1035944471588290644) (lf 8265006124671624741008) (lf 8265006124671624741008)) (node (lf 98531217785703672605851654) (lf 963875879145439272) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 123709957996704) (lf 8265123241897275113548) (lf 123709957996704) (lf 123709957996704))) (node (node (lf 10537246853) (lf 3219847) (lf 91270202834976) (lf 10537246853)) (node (lf 15906250893) (lf 954846689523728408) (lf 15906250893) (lf 15906250893)) (node (lf 42336231399437) (lf 9150449851752004452406) (lf 42336231399437) (lf 42336231399437)) (node (lf 131407411765419) (lf 9150666053121420951658) (lf 131407411765419) (lf 131407411765419))) (node (node (lf 1237015) (lf 102263641554984) (lf 1044931881982099498) (lf 1237015)) (node (lf 1507492) (lf 8634058094784834912280) (lf 1507492) (lf 1507492)) (node (lf 132505178579145) (lf 9150485882748046737466) (lf 132505178579145) (lf 132505178579145)) (node (lf 15168323762) (lf 738667307118788620) (lf 15168323762) (lf 15168323762))) (node (node (lf 18143888187405) (lf 1116994970222804999) (lf 130855037943876) (lf 18143888187405)) (node (lf 12819325103) (lf 8486403079600620503068) (lf 12819325103) (lf 12819325103)) (node (lf 1558297154224275530) (lf 8855401031261475225664) (lf 1558297154224275530) (lf 1558297154224275530)) (node (lf 3522841) (lf 1071984264059142156) (lf 3522841) (lf 3522841)))) (node (node (node (lf 9463472261) (lf 3440993) (lf 7674737329858134196246) (lf 9463472261)) (node (lf 2751766563) (lf 1080981567373705302) (lf 2751766563) (lf 2751766563)) (node (lf 8486466157489704943750) (lf 1053954470104891432) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 23891558436) (lf 8265105231896812109908) (lf 23891558436) (lf 23891558436))) (node (node (lf 1695879) (lf 819738704125280280) (lf 7674728328156437577760) (lf 1695879)) (node (lf 7449468967) (lf 8855256894083166552088) (lf 7449468967) (lf 7449468967)) (node (lf 121510062301325) (lf 8855355989767643299894) (lf 121510062301325) (lf 121510062301325)) (node (lf 62129856929839) (lf 828744803935240200) (lf 62129856929839) (lf 62129856929839))) (node (node (lf 118209782145171) (lf 128652189450280) (lf 1044939578966261808) (lf 118209782145171)) (node (lf 105015642742935) (lf 900805692213231644) (lf 105015642742935) (lf 105015642742935)) (node (lf 5839167571) (lf 8043744288718243676218) (lf 5839167571) (lf 5839167571)) (node (lf 1941725) (lf 6051225687487578062860) (lf 1941725) (lf 1941725))) (node (node (lf 6375612447) (lf 1035933474257109003) (lf 15973810286) (lf 6375612447)) (node (lf 106115624206496) (lf 8634031075386093895708) (lf 106115624206496) (lf 106115624206496)) (node (lf 990912328639266970) (lf 7822338331533634011208) (lf 990912328639266970) (lf 990912328639266970)) (node (lf 3457321) (lf 101165807435796) (lf 3457321) (lf 3457321)))) (node (node (node (lf 1122313) (lf 3359083) (lf 6493974574551758274586) (lf 1122313)) (node (lf 819750800901554310) (lf 1117015862219309152) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 114912455598217) (lf 1080983764853276712) (lf 114912455598217) (lf 114912455598217)) (node (lf 131407143526599) (lf 9150621005030519259220) (lf 131407143526599) (lf 131407143526599))) (node (node (lf 9731940489) (lf 1080947482513244184) (lf 1044926384021225508) (lf 9731940489)) (node (lf 62126769446953) (lf 7896071238244798824472) (lf 62126769446953) (lf 62126769446953)) (node (lf 6375989319) (lf 8486484158687564480566) (lf 6375989319) (lf 6375989319)) (node (lf 16040911055) (lf 1044925282630533128) (lf 16040911055) (lf 16040911055))) (node (node (lf 101715094462601) (lf 1008906381149601846) (lf 909834889216999492) (lf 101715094462601)) (node (lf 1531963) (lf 8043600157037493141532) (lf 1531963) (lf 1531963)) (node (lf 8043744303020015894674) (lf 9150620990736868098106) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 3350935) (lf 7674566187574735667212) (lf 3350935) (lf 3350935))) (node (node (lf 14966841503) (lf 954873081494143048) (lf 14966841503) (lf 14966841503)) (node (lf 8338874188302428700867) (lf 8855446047466539712540) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 53332690034719) (lf 8265105225299742343240) (lf 53332690034719) (lf 53332690034719)) (node (lf 3326269) (lf 909834881834975252) (lf 3326269) (lf 3326269))))) (node (node (node (node (lf 548875) (lf 3244363) (lf 7305631311597431685142) (lf 548875)) (node (lf 123705863938201) (lf 1053954470104891403) (lf 123705863938201) (lf 123705863938201)) (node (lf 7822338331541218279556) (lf 918836583665713192) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 193520556818512) (lf 8043735291414593568844) (lf 193520556818512) (lf 193520556818512))) (node (node (lf 1269899) (lf 3473779) (lf 111061009776666) (lf 1269899)) (node (lf 15771984035) (lf 7822122132363240767512) (lf 15771984035) (lf 15771984035)) (node (lf 129207314784459) (lf 8633913996089433210934) (lf 129207314784459) (lf 129207314784459)) (node (lf 61030076604459) (lf 9150593986731289870426) (lf 61030076604459) (lf 61030076604459))) (node (node (lf 12013756563) (lf 963856091493089308) (lf 7453367402570055188518) (lf 12013756563)) (node (lf 1532083) (lf 9150503878454858579992) (lf 1532083) (lf 1532083)) (node (lf 62128917192777) (lf 8486367067296275890234) (lf 62128917192777) (lf 62128917192777)) (node (lf 1085498367650955440) (lf 1044942874816839688) (lf 1085498367650955440) (lf 1085498367650955440))) (node (node (lf 120409073868947) (lf 963872583899070522) (lf 111063425695806) (lf 120409073868947)) (node (lf 35738356244535) (lf 7896071240443822080028) (lf 35738356244535) (lf 35738356244535)) (node (lf 122609976631447) (lf 9150503900445091135552) (lf 122609976631447) (lf 122609976631447)) (node (lf 3195157) (lf 7305793435686459179020) (lf 3195157) (lf 3195157)))) (node (node (node (lf 1597587) (lf 3473751) (lf 855785094336987158) (lf 1597587)) (node (lf 2886000675) (lf 1080980466318344199) (lf 2886000675) (lf 2886000675)) (node (lf 113812943986883) (lf 1080969471201902632) (lf 113812943986883) (lf 113812943986883)) (node (lf 876643) (lf 9150566957436944203852) (lf 876643) (lf 876643))) (node (node (lf 7526974222789667537028) (lf 85770966892555) (lf 7305703374689027883040) (lf 7526974222789667537028)) (node (lf 129754184630412) (lf 1035911484024356888) (lf 129754184630412) (lf 129754184630412)) (node (lf 1495237412451287052) (lf 8043681236124437119030) (lf 1495237412451287052) (lf 1495237412451287052)) (node (lf 1071986469458493610) (lf 7231754255613330292744) (lf 1071986469458493610) (lf 1071986469458493610))) (node (node (lf 47830836387863) (lf 112155286634503) (lf 1044942877098541098) (lf 47830836387863)) (node (lf 65424633159703) (lf 8634085116382599184408) (lf 65424633159703) (lf 65424633159703)) (node (lf 132505178579089) (lf 8265060181606887161914) (lf 132505178579089) (lf 132505178579089)) (node (lf 7986798679) (lf 882782497342128140) (lf 7986798679) (lf 7986798679))) (node (node (lf 121506840682651) (lf 900825487650652224) (lf 122059079008326) (lf 121506840682651)) (node (lf 7084410014100092207262) (lf 7822338307344378200092) (lf 7084410014100092207262) (lf 7084410014100092207262)) (node (lf 12765570287405265141786) (lf 8855419045659984740416) (lf 12765570287405265141786) (lf 12765570287405265141786)) (node (lf 3178785) (lf 10066509844) (lf 3178785) (lf 3178785)))) (node (node (node (lf 13221601413) (lf 3539297) (lf 111060741341206) (lf 13221601413)) (node (lf 1351813) (lf 1008926172358901850) (lf 1351813) (lf 1351813)) (node (lf 44535120453641) (lf 981901273039798312) (lf 44535120453641) (lf 44535120453641)) (node (lf 61029808365639) (lf 9150548947436481200212) (lf 61029808365639) (lf 61029808365639))) (node (node (lf 7600842271574581133446) (lf 864774700399067160) (lf 108862389141536) (lf 7600842271574581133446)) (node (lf 12819243183) (lf 7527109335172172431384) (lf 12819243183) (lf 12819243183)) (node (lf 8117504253868195217548) (lf 8265096208204882935862) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 13503516619794991923246) (lf 5903651732698609958920) (lf 13503516619794991923246) (lf 13503516619794991923246))) (node (node (lf 7896026205551489900678) (lf 136348770959400) (lf 1044943977012838448) (lf 7896026205551489900678)) (node (lf 855785096552431766) (lf 981870486713860124) (lf 855785096552431766) (lf 855785096552431766)) (node (lf 5839151123) (lf 9150548933142830039098) (lf 5839151123) (lf 5839151123)) (node (lf 1949886) (lf 7231817308207136849932) (lf 1949886) (lf 1949886))) (node (node (lf 4228112407) (lf 1053947875249963072) (lf 4228112407) (lf 4228112407)) (node (lf 5033730115) (lf 8265105201110486532124) (lf 5033730115) (lf 5033730115)) (node (lf 14832853197) (lf 8486421118188385828936) (lf 14832853197) (lf 14832853197)) (node (lf 3244331) (lf 909815090625380372) (lf 3244331) (lf 3244331)))) (node (node (node (lf 79791760533807327459983364) (lf 3506539) (lf 87971265249306) (lf 79791760533807327459983364)) (node (lf 8486322024707295297670) (lf 1080990363466727526) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 936859236700815496) (lf 1080987063388209192) (lf 936859236700815496) (lf 936859236700815496)) (node (lf 1071984270166999238) (lf 8486484176279750525014) (lf 1071984270166999238) (lf 1071984270166999238))) (node (node (lf 10805715081) (lf 819740903148535836) (lf 909828290805055524) (lf 10805715081)) (node (lf 11216124826914795094032) (lf 8633941001194523066392) (lf 11216124826914795094032) (lf 11216124826914795094032)) (node (lf 14027448519) (lf 8486511180285328752694) (lf 14027448519) (lf 14027448519)) (node (lf 62129856716849) (lf 1044926382142177288) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 101165808427158) (lf 1053942375476805639) (lf 13289062470) (lf 101165808427158)) (node (lf 3959775259) (lf 8855256896282189807644) (lf 3959775259) (lf 3959775259)) (node (lf 186922681647124) (lf 7527172407557188288576) (lf 186922681647124) (lf 186922681647124)) (node (lf 3178761) (lf 1044925282898968588) (lf 3178761) (lf 3178761))) (node (node (lf 35736342732825) (lf 1008916276754251848) (lf 35736342732825) (lf 35736342732825)) (node (lf 5167947843) (lf 9150620974244193681436) (lf 5167947843) (lf 5167947843)) (node (lf 12913153249393488019486) (lf 8265123239698251857992) (lf 12913153249393488019486) (lf 12913153249393488019486)) (node (lf 3408193) (lf 909835981346619412) (lf 3408193) (lf 3408193))))) (node (node (node (node (lf 1106053) (lf 3490125) (lf 90170020102166) (lf 1106053)) (node (lf 106113677861009) (lf 1117004866834595916) (lf 106113677861009) (lf 106113677861009)) (node (lf 954875284611965060) (lf 1008908577555300392) (lf 954875284611965060) (lf 954875284611965060)) (node (lf 193520556703776) (lf 8855392030659290234956) (lf 193520556703776) (lf 193520556703776))) (node (node (lf 9887580933094851559428) (lf 3375481) (lf 6493992592248802672672) (lf 9887580933094851559428)) (node (lf 11879669925) (lf 8486204919017992585240) (lf 11879669925) (lf 11879669925)) (node (lf 8043708269824413548682) (lf 7527136373262611120182) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 1630363545428901930) (lf 8634112177562782056544) (lf 1630363545428901930) (lf 1630363545428901930))) (node (node (lf 46731190509587) (lf 1035913683047514123) (lf 108862791794726) (lf 46731190509587)) (node (lf 12282388643) (lf 8855392002071987912728) (lf 12282388643) (lf 12282388643)) (node (lf 101553901283135817486237712) (lf 7527172404258653405242) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 974899) (lf 111059801817096) (lf 974899) (lf 974899))) (node (node (lf 8043618171440365453450) (lf 1008908580172857402) (lf 108864805060676) (lf 8043618171440365453450)) (node (lf 11732412989545260630046) (lf 8633941003393546321948) (lf 11732412989545260630046) (lf 11732412989545260630046)) (node (lf 118211594469526) (lf 8486457142587358347328) (lf 118211594469526) (lf 118211594469526)) (node (lf 3227927) (lf 108861046964236) (lf 3227927) (lf 3227927)))) (node (node (node (lf 1409359877) (lf 3440987) (lf 127555698081814) (lf 1409359877)) (node (lf 12013838499) (lf 1117009264881107028) (lf 12013838499) (lf 12013838499)) (node (lf 127007486189767) (lf 981894675969933352) (lf 127007486189767) (lf 127007486189767)) (node (lf 15772475619) (lf 9150593979034708475980) (lf 15772475619) (lf 15772475619))) (node (node (lf 1302673) (lf 117656804573195) (lf 891813892027105312) (lf 1302673)) (node (lf 3288719403) (lf 6863008534118911098904) (lf 3288719403) (lf 3288719403)) (node (lf 130306155323595) (lf 8855337975369133785142) (lf 130306155323595) (lf 130306155323595)) (node (lf 15906726093) (lf 1044912088490803208) (lf 15906726093) (lf 15906726093))) (node (node (lf 84022336846697872777953286) (lf 117656804573224) (lf 111062083518506) (lf 84022336846697872777953286)) (node (lf 11437512780695877238806) (lf 8855473066865280729112) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 132506252353681) (lf 9150503897146556252218) (lf 132506252353681) (lf 132506252353681)) (node (lf 25233924214) (lf 5682272791614206427148) (lf 25233924214) (lf 25233924214))) (node (node (lf 120957017759898) (lf 954868683179196480) (lf 122059347443786) (lf 120957017759898)) (node (lf 1441187619047604256) (lf 8486421093999130017820) (lf 1441187619047604256) (lf 1441187619047604256)) (node (lf 121510733373595) (lf 8855446067257749012544) (lf 121510733373595) (lf 121510733373595)) (node (lf 3195173) (lf 765696601867108372) (lf 3195173) (lf 3195173)))) (node (node (node (lf 73735) (lf 3457381) (lf 122055857782806) (lf 73735)) (node (lf 56628540153895) (lf 1080983766396960858) (lf 56628540153895) (lf 56628540153895)) (node (lf 1477224663142137864) (lf 1080980466318344232) (lf 1477224663142137864) (lf 1477224663142137864)) (node (lf 13208400242012121219110) (lf 8855419056655101018196) (lf 13208400242012121219110) (lf 13208400242012121219110))) (node (node (lf 3288473613) (lf 954846692946640920) (lf 1044949473497317408) (lf 3288473613)) (node (lf 16040452267) (lf 8264979098121896673304) (lf 16040452267) (lf 16040452267)) (node (lf 8707854109071898083468) (lf 9150539923744552026166) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 16175194343) (lf 6125039683181291503624) (lf 16175194343) (lf 16175194343))) (node (node (lf 13745439023113) (lf 864791193341919286) (lf 114361021104176) (lf 13745439023113)) (node (lf 16711622839) (lf 1080949679992406044) (lf 16711622839) (lf 16711622839)) (node (lf 14698586323) (lf 8855419042361449857082) (lf 14698586323) (lf 14698586323)) (node (lf 3162371) (lf 6051252709085342334988) (lf 3162371) (lf 3162371))) (node (node (lf 10805829783) (lf 1116998270033264704) (lf 10805829783) (lf 10805829783)) (node (lf 13624713411) (lf 9150548916650155622428) (lf 13624713411) (lf 13624713411)) (node (lf 15101304989) (lf 7896161336625625464904) (lf 15101304989) (lf 15101304989)) (node (lf 3244337) (lf 882796790993436692) (lf 3244337) (lf 3244337)))) (node (node (node (lf 110511187435657) (lf 3285391) (lf 7674593216869081333786) (lf 110511187435657)) (node (lf 26940786647049) (lf 1117019160754192486) (lf 26940786647049) (lf 26940786647049)) (node (lf 1044949476249731208) (lf 1117019159478976552) (lf 1044949476249731208) (lf 1044949476249731208)) (node (lf 1071983720075411622) (lf 8486511197877514797142) (lf 1071983720075411622) (lf 1071983720075411622))) (node (node (lf 14027071633) (lf 837755301926486044) (lf 1044949473765752868) (lf 14027071633)) (node (lf 16174686383) (lf 7822320290746845429784) (lf 16174686383) (lf 16174686383)) (node (lf 14966972619) (lf 8634112154473037873206) (lf 14966972619) (lf 14966972619)) (node (lf 132507192107241) (lf 96766150443016) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 1269787) (lf 1080963975187660854) (lf 127556906319946) (lf 1269787)) (node (lf 105015911276715) (lf 7527109337371195686940) (lf 105015911276715) (lf 105015911276715)) (node (lf 120960574963908) (lf 8265042170506912530496) (lf 120960574963908) (lf 120960574963908)) (node (lf 3178765) (lf 7453250294686092181516) (lf 3178765) (lf 3178765))) (node (node (lf 53330676293657) (lf 1080973870792310856) (lf 53330676293657) (lf 53330676293657)) (node (lf 5704851525) (lf 837769590141796392) (lf 5704851525) (lf 5704851525)) (node (lf 15101321431) (lf 9150566955237920948296) (lf 15101321431) (lf 15101321431)) (node (lf 3547567) (lf 13959299092) (lf 3547567) (lf 3547567))))) (node (node (node (node (lf 1597573) (lf 3391829) (lf 91269531746326) (lf 1597573)) (node (lf 7084274890716363292816) (lf 963886874261880843) (lf 7084274890716363292816) (lf 7084274890716363292816)) (node (lf 56630687899719) (lf 1116994970222805032) (lf 56630687899719) (lf 56630687899719)) (node (lf 123709890896033) (lf 8486466156383682871372) (lf 123709890896033) (lf 123709890896033))) (node (node (lf 9731940485) (lf 3473785) (lf 828753601639006240) (lf 9731940485)) (node (lf 15906201765) (lf 837753097467265048) (lf 15906201765) (lf 15906201765)) (node (lf 8634058124478159274122) (lf 8265006136212335362102) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 131407546245291) (lf 9150639026026098540640) (lf 131407546245291) (lf 131407546245291))) (node (node (lf 83418980732527781374738436) (lf 1116978478555529244) (lf 1044949473899970598) (lf 83418980732527781374738436)) (node (lf 12416606373) (lf 8634040080386325397528) (lf 12416606373) (lf 12416606373)) (node (lf 123709085573321) (lf 8265042167208377647162) (lf 123709085573321) (lf 123709085573321)) (node (lf 1666396739890462770) (lf 122054918258696) (lf 1666396739890462770) (lf 1666396739890462770))) (node (node (lf 18143888236557) (lf 1035930178205564986) (lf 114362363281476) (lf 18143888236557)) (node (lf 12953575607) (lf 7822320292945868685340) (lf 12953575607) (lf 12953575607)) (node (lf 52232909905995) (lf 8043744292016778559552) (lf 52232909905995) (lf 52232909905995)) (node (lf 3375385) (lf 1044949472155140108) (lf 3375385) (lf 3375385)))) (node (node (node (lf 2483134469) (lf 3318163) (lf 7453367393773962166294) (lf 2483134469)) (node (lf 15235080355) (lf 1008923973335646294) (lf 15235080355) (lf 15235080355)) (node (lf 7896134315035445444742) (lf 963882476215304232) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 15772442787) (lf 8855491109851092566092) (lf 15772442787) (lf 15772442787))) (node (node (lf 1433739) (lf 702645106632753163) (lf 7305766425083811184672) (lf 1433739)) (node (lf 3154468903) (lf 7822239225953552613400) (lf 3154468903) (lf 3154468903)) (node (lf 112713566560397) (lf 8043699250522946633782) (lf 112713566560397) (lf 112713566560397)) (node (lf 1941709) (lf 101164196724744) (lf 1941709) (lf 1941709))) (node (node (lf 118207768879251) (lf 123154362794024) (lf 12349472816) (lf 118207768879251)) (node (lf 105015777091735) (lf 9150666008041444212760) (lf 105015777091735) (lf 105015777091735)) (node (lf 8855446076609906966672) (lf 8486457139288823463994) (lf 8855446076609906966672) (lf 8855446076609906966672)) (node (lf 2040040) (lf 7453160222693544607756) (lf 2040040) (lf 2040040))) (node (node (lf 1302559) (lf 981890281211904064) (lf 122059750096976) (lf 1302559)) (node (lf 106115288670369) (lf 7896161312436369653788) (lf 106115288670369) (lf 106115288670369)) (node (lf 120410684874907) (lf 9150620994035402981440) (lf 120410684874907) (lf 120410684874907)) (node (lf 3227943) (lf 738678302235164692) (lf 3227943) (lf 3227943)))) (node (node (node (lf 1122439) (lf 3408231) (lf 1071984264730230806) (lf 1122439)) (node (lf 88859811084653856798556166) (lf 1035951066443415563) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 128107132035271) (lf 1053959967663112232) (lf 128107132035271) (lf 128107132035271)) (node (lf 128108608643239) (lf 8855446078252865290324) (lf 128108608643239) (lf 128108608643239))) (node (node (lf 5435957257) (lf 1008889888475185176) (lf 1071984265401319456) (lf 5435957257)) (node (lf 1450033) (lf 9150422813661565763608) (lf 1450033) (lf 1450033)) (node (lf 6376005711) (lf 8634040096878999814198) (lf 6376005711) (lf 6376005711)) (node (lf 16175194287) (lf 87970057289736) (lf 16175194287) (lf 16175194287))) (node (node (lf 1261021641035644936) (lf 954863185621057590) (lf 1044957171152568368) (lf 1261021641035644936)) (node (lf 12953526425) (lf 7379517370382741323804) (lf 12953526425) (lf 12953526425)) (node (lf 14430134467) (lf 8855446063959214129210) (lf 14430134467) (lf 14430134467)) (node (lf 3260675) (lf 7010483400919983849484) (lf 3260675) (lf 3260675))) (node (node (lf 12819095707) (lf 918844284475113544) (lf 12819095707) (lf 12819095707)) (node (lf 14161600707) (lf 8855419025868775440412) (lf 14161600707) (lf 14161600707)) (node (lf 8265136760400524181660) (lf 8634031099575349706824) (lf 8265136760400524181660) (lf 8265136760400524181660)) (node (lf 3424567) (lf 11811553300) (lf 3424567) (lf 3424567)))) (node (node (node (lf 900803497552822404) (lf 3408241) (lf 12349292570) (lf 900803497552822404)) (node (lf 1333091880732508168) (lf 1117024658043895920) (lf 1333091880732508168) (lf 1333091880732508168)) (node (lf 58829040083011) (lf 7084387493895012302902) (lf 58829040083011) (lf 58829040083011)) (node (lf 136905372803273) (lf 8634112172065223917654) (lf 136905372803273) (lf 136905372803273))) (node (node (lf 1543675923) (lf 900805692213133323) (lf 7305703377987562766374) (lf 1543675923)) (node (lf 16174686353) (lf 8633977029991542095896) (lf 16174686353) (lf 16174686353)) (node (lf 16040845519) (lf 9150639002936354357302) (lf 16040845519) (lf 16040845519)) (node (lf 132507191877809) (lf 855785093397463048) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 85231410240267290920763402) (lf 864793392365174842) (lf 1900728) (lf 85231410240267290920763402)) (node (lf 104466155454618) (lf 8264979100320919928860) (lf 104466155454618) (lf 104466155454618)) (node (lf 14765695172) (lf 9150485886046581620800) (lf 14765695172) (lf 14765695172)) (node (lf 3293453) (lf 1044931879968833548) (lf 3293453) (lf 3293453))) (node (node (lf 88521357631641) (lf 954875276826345479) (lf 88521357631641) (lf 88521357631641)) (node (lf 97926090784102505085681668) (lf 963870381587218472) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 122610245099679) (lf 9150593976835685220424) (lf 122610245099679) (lf 122610245099679)) (node (lf 3227975) (lf 15972810772) (lf 3227975) (lf 3227975)))))) (node (node (node (node (node (lf 286725) (lf 3457353) (lf 84672461881366) (lf 286725)) (node (lf 123708011454623) (lf 1035940073541779532) (lf 123708011454623) (lf 123708011454623)) (node (lf 117111478853765) (lf 1116992771199516712) (lf 117111478853765) (lf 117111478853765)) (node (lf 8265145767599913156766) (lf 9150639012831959007304) (lf 8265145767599913156766) (lf 8265145767599913156766))) (node (node (lf 352267) (lf 3359091) (lf 107762474844186) (lf 352267)) (node (lf 12550791339) (lf 7084252369413516525592) (lf 12550791339) (lf 12550791339)) (node (lf 129206509478091) (lf 8043618185729653817398) (lf 129206509478091) (lf 129206509478091)) (node (lf 1117024664621465800) (lf 9150666042126304673878) (lf 1117024664621465800) (lf 1117024664621465800))) (node (node (lf 10403111059) (lf 954848891969896476) (lf 909828290939273254) (lf 10403111059)) (node (lf 3691405347) (lf 8486421091800106762264) (lf 3691405347) (lf 3691405347)) (node (lf 62127843418185) (lf 7896071256936496496698) (lf 62127843418185) (lf 62127843418185)) (node (lf 1085498367919587536) (lf 7453367386077380771848) (lf 1085498367919587536) (lf 1085498367919587536))) (node (node (lf 120407060603027) (lf 954865381221548039) (lf 1044942878440718398) (lf 120407060603027)) (node (lf 532509) (lf 7379562406379015110684) (lf 532509) (lf 532509)) (node (lf 12618104422856248672326) (lf 8486421113790339317824) (lf 12618104422856248672326) (lf 12618104422856248672326)) (node (lf 3293455) (lf 127555697999884) (lf 3293455) (lf 3293455)))) (node (node (node (lf 1335435) (lf 3359063) (lf 7453277321781414592534) (lf 1335435)) (node (lf 8265006124671490523280) (lf 1035944469373550603) (lf 8265006124671490523280) (lf 8265006124671490523280)) (node (lf 98531217821732469624815622) (lf 981890277923356712) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 123709823778976) (lf 8486484170782192386124) (lf 123709823778976) (lf 123709823778976))) (node (node (lf 112710479093893) (lf 3416479) (lf 1044926383752790048) (lf 112710479093893)) (node (lf 15906152589) (lf 963853888912687128) (lf 15906152589) (lf 15906152589)) (node (lf 44535388872717) (lf 7527172402059630149686) (lf 44535388872717) (lf 44535388872717)) (node (lf 129207851638955) (lf 630578715964833800) (lf 129207851638955) (lf 129207851638955))) (node (node (lf 30238247673875) (lf 102263909990440) (lf 12349423658) (lf 30238247673875)) (node (lf 1499191) (lf 8855419023669752184856) (lf 1499191) (lf 1499191)) (node (lf 114912724066449) (lf 7822338323837052616762) (lf 114912724066449) (lf 114912724066449)) (node (lf 8121147495) (lf 747674506507747340) (lf 8121147495) (lf 8121147495))) (node (node (lf 2214830101) (lf 1116994971229945914) (lf 1044946177512521798) (lf 2214830101)) (node (lf 12819325087) (lf 8633977032190565351452) (lf 12819325087) (lf 12819325087)) (node (lf 1558297154224275482) (lf 9150548936441364922432) (lf 1558297154224275482) (lf 1558297154224275482)) (node (lf 3162395) (lf 693636807732150292) (lf 3162395) (lf 3162395)))) (node (node (node (lf 11074084997) (lf 3473761) (lf 108861718052886) (lf 11074084997)) (node (lf 2751766533) (lf 1080981567642140758) (lf 2751766533) (lf 2751766533)) (node (lf 1646665) (lf 1080976068271767592) (lf 1646665) (lf 1646665)) (node (lf 195719646969892) (lf 8486466160781729382484) (lf 195719646969892) (lf 195719646969892))) (node (node (lf 1433759) (lf 819738704393715736) (lf 107762877497376) (lf 1433759)) (node (lf 7449600047) (lf 9150404799263056248856) (lf 7449600047) (lf 7449600047)) (node (lf 121509793800333) (lf 9150503894947532996662) (lf 121509793800333) (lf 121509793800333)) (node (lf 62129856897103) (lf 82472499068936) (lf 62129856897103) (lf 62129856897103))) (node (node (lf 6715326495144419672198) (lf 131950455947304) (lf 107763951239216) (lf 6715326495144419672198)) (node (lf 855785096552530086) (lf 918820090991149084) (lf 855785096552530086) (lf 855785096552530086)) (node (lf 6107603027) (lf 8265105217603160948794) (lf 6107603027) (lf 6107603027)) (node (lf 1933532) (lf 6125012663782550487052) (lf 1933532) (lf 1933532))) (node (node (lf 2080595991) (lf 1053947873035026439) (lf 2080595991) (lf 2080595991)) (node (lf 106115221553312) (lf 8855392004271011168284) (lf 106115221553312) (lf 106115221553312)) (node (lf 999919527894007962) (lf 7896125307828606435400) (lf 999919527894007962) (lf 999919527894007962)) (node (lf 3522857) (lf 855771894291628052) (lf 3522857) (lf 3522857)))) (node (node (node (lf 22541666230281) (lf 3391851) (lf 7010483408616565243930) (lf 22541666230281)) (node (lf 1035923583015338118) (lf 1053968765702455398) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 128106595131529) (lf 1117012562409111592) (lf 128106595131529) (lf 128106595131529)) (node (lf 131407143526567) (lf 8855491114249139077204) (lf 131407143526567) (lf 131407143526567))) (node (node (lf 10805715085) (lf 1116976279532273688) (lf 828759099465662500) (lf 10805715085)) (node (lf 62125695639569) (lf 8043645190834743672856) (lf 62125695639569) (lf 62125695639569)) (node (lf 7449731143) (lf 8634058111277509328950) (lf 7449731143) (lf 7449731143)) (node (lf 16040911023) (lf 828753600028393480) (lf 16040911023) (lf 16040911023))) (node (node (lf 101715631349897) (lf 1035927978913873974) (lf 936856486981271620) (lf 101715631349897)) (node (lf 4228341803) (lf 8264961085922410414108) (lf 4228341803) (lf 4228341803)) (node (lf 1744981) (lf 8855491099955487916090) (lf 1744981) (lf 1744981)) (node (lf 3482023) (lf 87970325725196) (lf 3482023) (lf 3482023))) (node (node (lf 1318945) (lf 963880280480464968) (lf 1318945) (lf 1318945)) (node (lf 1613893) (lf 9150593952646429409308) (lf 1613893) (lf 1613893)) (node (lf 53332690001999) (lf 8486466154184659615816) (lf 53332690001999) (lf 53332690001999)) (node (lf 3162431) (lf 936856480001851412) (lf 3162431) (lf 3162431))))) (node (node (node (node (lf 286739) (lf 3260747) (lf 87970996813846) (lf 286739)) (node (lf 106113677893777) (lf 1053954472319729740) (lf 106113677893777) (lf 106113677893777)) (node (lf 918844288368394372) (lf 954865381221548072) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 193520556818464) (lf 8265096220299510841420) (lf 193520556818464) (lf 193520556818464))) (node (node (lf 1400971) (lf 3506547) (lf 1044949473094664218) (lf 1400971)) (node (lf 15772115115) (lf 7895909108658213191704) (lf 15772115115) (lf 15772115115)) (node (lf 120410416439491) (lf 8855274924974350483510) (lf 120410416439491) (lf 120410416439491)) (node (lf 58830516477995) (lf 9150621008329054142554) (lf 58830516477995) (lf 58830516477995))) (node (node (lf 14161240211) (lf 981870489734168604) (lf 107763280150566) (lf 14161240211)) (node (lf 1466531) (lf 8265096191712208519192) (lf 1466531) (lf 1466531)) (node (lf 53331750363153) (lf 8633941019886220738618) (lf 53331750363153) (lf 53331750363153)) (node (lf 1085497268139327664) (lf 108860778528776) (lf 1085497268139327664) (lf 1085497268139327664))) (node (node (lf 6862900449933387776138) (lf 963872584167505978) (lf 114361960628286) (lf 6862900449933387776138)) (node (lf 34638576148527) (lf 8043645193033766928412) (lf 34638576148527) (lf 34638576148527)) (node (lf 122609976533143) (lf 7896161332227578953792) (lf 122609976533143) (lf 122609976533143)) (node (lf 3227925) (lf 107761535320076) (lf 3227925) (lf 3227925)))) (node (node (node (lf 1597603) (lf 3490135) (lf 882806692101259286) (lf 1597603)) (node (lf 6644097059) (lf 1080980467862077524) (lf 6644097059) (lf 6644097059)) (node (lf 118210990497987) (lf 1116998268757737512) (lf 118210990497987) (lf 118210990497987)) (node (lf 811075) (lf 8486511192379956658252) (lf 811075) (lf 811075))) (node (node (lf 81605370723245044590002182) (lf 9060024331) (lf 96767761055776) (lf 81605370723245044590002182)) (node (lf 129753781928076) (lf 1053925882802274328) (lf 129753781928076) (lf 129753781928076)) (node (lf 1495239061920055308) (lf 8265042165009354391606) (lf 1495239061920055308) (lf 1495239061920055308)) (node (lf 1062978719843958954) (lf 7453115184498247565320) (lf 1062978719843958954) (lf 1062978719843958954))) (node (node (lf 47832447000599) (lf 112159246352424) (lf 7674737340853250474026) (lf 47832447000599)) (node (lf 11437260579116744491030) (lf 8855446045267516456984) (lf 11437260579116744491030) (lf 11437260579116744491030)) (node (lf 132506252353737) (lf 8486421110491804434490) (lf 132506252353737) (lf 132506252353737)) (node (lf 7986798647) (lf 909804095509004300) (lf 7986798647) (lf 7986798647))) (node (node (lf 121506572230797) (lf 900825487919087680) (lf 15570878534) (lf 121506572230797)) (node (lf 1581121) (lf 7896125283639350624284) (lf 1581121) (lf 1581121)) (node (lf 122610379350227) (lf 9150566950839874437184) (lf 122610379350227) (lf 122610379350227)) (node (lf 3211553) (lf 127553415331860) (lf 3211553) (lf 3211553)))) (node (node (node (lf 13221798021) (lf 3375461) (lf 1044946174291296278) (lf 13221798021)) (node (lf 1368103) (lf 1035947767908483083) (lf 1368103) (lf 1368103)) (node (lf 44535120437257) (lf 1008922871206674472) (lf 44535120437257) (lf 44535120437257)) (node (lf 56631493189671) (lf 8265123246295321624660) (lf 56631493189671) (lf 56631493189671))) (node (node (lf 1187857) (lf 864774700667502616) (lf 1044943975939096608) (lf 1187857)) (node (lf 16040468655) (lf 7822257240352062128152) (lf 16040468655) (lf 16040468655)) (node (lf 8707800064226900869260) (lf 8486457137089800208438) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 132507192090855) (lf 6493947543058389352456) (lf 132507192090855) (lf 132507192090855))) (node (node (lf 7896026205551422750854) (lf 837769595309211702) (lf 111062486171696) (lf 7896026205551422750854)) (node (lf 855784546461073558) (lf 1008892084880736284) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 6107586627) (lf 8265123232001670463546) (lf 6107586627) (lf 6107586627)) (node (lf 1818814) (lf 7305604284502109274124) (lf 1818814) (lf 1818814))) (node (node (lf 6375596055) (lf 1080969472745799744) (lf 6375596055) (lf 6375596055)) (node (lf 5570601027) (lf 8486466129995403804700) (lf 5570601027) (lf 5570601027)) (node (lf 14832853149) (lf 8633995070778330677320) (lf 14832853149) (lf 14832853149)) (node (lf 3309867) (lf 10737680404) (lf 3309867) (lf 3309867)))) (node (node (node (lf 79791760605864921497911300) (lf 3539307) (lf 1044923084815204378) (lf 79791760605864921497911300)) (node (lf 26940786663461) (lf 1080990361923141643) (lf 26940786663461) (lf 26940786663461)) (node (lf 8560226109437932765320) (lf 1117015860944044072) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 1071984270166999206) (lf 8634058128869695373398) (lf 1071984270166999206) (lf 1071984270166999206))) (node (node (lf 11879456905) (lf 819740903416971292) (lf 7674737337554715590692) (lf 11879456905)) (node (lf 11216124835161333678096) (lf 8855301930079440338968) (lf 11216124835161333678096) (lf 11216124835161333678096)) (node (lf 14966989007) (lf 8634085132875273601078) (lf 14966989007) (lf 14966989007)) (node (lf 202317723713616) (lf 6494019600652427411464) (lf 202317723713616) (lf 202317723713616))) (node (node (lf 101165338640520) (lf 1053942377423388726) (lf 127556637884486) (lf 101165338640520)) (node (lf 34638576050203) (lf 9150404801462079504412) (lf 34638576050203) (lf 34638576050203)) (node (lf 1531270608053633044) (lf 7822320312737077985344) (lf 1531270608053633044) (lf 1531270608053633044)) (node (lf 3211529) (lf 7231871351402665394188) (lf 3211529) (lf 3211529))) (node (node (lf 53328528777241) (lf 1035937874518523976) (lf 53328528777241) (lf 53328528777241)) (node (lf 5704818755) (lf 8855491083462813499420) (lf 5704818755) (lf 5704818755)) (node (lf 123710025195735) (lf 8486484168583169130568) (lf 123710025195735) (lf 123710025195735)) (node (lf 3440961) (lf 13288128532) (lf 3440961) (lf 3440961))))) (node (node (node (node (lf 1138821) (lf 3178833) (lf 6494001593950499291158) (lf 1138821)) (node (lf 123705863905425) (lf 1117004865827602443) (lf 123705863905425) (lf 123705863905425)) (node (lf 1630279) (lf 1035930175722176552) (lf 1630279) (lf 1630279)) (node (lf 123710025212113) (lf 9150539935839179931724) (lf 123710025212113) (lf 123710025212113))) (node (node (lf 81000833945388945089052676) (lf 3408249) (lf 7305649331493499338784) (lf 81000833945388945089052676)) (node (lf 11879669901) (lf 8633778871607937433624) (lf 11879669901) (lf 11879669901)) (node (lf 8634004080183119200394) (lf 7822284278442500816950) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 1630361895557480490) (lf 8855473106447699329120) (lf 1630361895557480490) (lf 1630361895557480490))) (node (node (lf 46731190542357) (lf 1053928084040663068) (lf 111061815083046) (lf 46731190542357)) (node (lf 12282388627) (lf 9150539907251877609496) (lf 12282388627) (lf 12282388627)) (node (lf 114912858317001) (lf 7822320309438543102010) (lf 114912858317001) (lf 114912858317001)) (node (lf 811091) (lf 114358336749576) (lf 811091) (lf 811091))) (node (node (lf 8043618172539877081226) (lf 1008908580441292858) (lf 1044943978355015748) (lf 8043618172539877081226)) (node (lf 106115691405487) (lf 8855301932278463594524) (lf 106115691405487) (lf 106115691405487)) (node (lf 122060220711062) (lf 8634031095177303195712) (lf 122060220711062) (lf 122060220711062)) (node (lf 3277079) (lf 1044943974596919308) (lf 3277079) (lf 3277079)))) (node (node (node (lf 2483101701) (lf 3473755) (lf 104463671476246) (lf 2483101701)) (node (lf 15235063971) (lf 1117009265149542484) (lf 15235063971) (lf 15235063971)) (node (lf 127008023060679) (lf 1053952271081603112) (lf 127008023060679) (lf 127008023060679)) (node (lf 15504007363) (lf 8634112166567665778764) (lf 15504007363) (lf 15504007363))) (node (node (lf 1433745) (lf 123154362793995) (lf 909828290536620064) (lf 1433745)) (node (lf 3288719399) (lf 7084369463003828371480) (lf 3288719399) (lf 3288719399)) (node (lf 114912724082829) (lf 9150485880549023481910) (lf 114912724082829) (lf 114912724082829)) (node (lf 1941739) (lf 675614712372822024) (lf 1941739) (lf 1941739))) (node (node (lf 84023517438318590189256710) (lf 117657073008680) (lf 1044949474168406058) (lf 84023517438318590189256710)) (node (lf 11437512784544503480342) (lf 9150620972045170425880) (lf 11437512784544503480342) (lf 11437512784544503480342)) (node (lf 8855446076609906966728) (lf 7896161328929044070458) (lf 8855446076609906966728) (lf 8855446076609906966728)) (node (lf 25233924214) (lf 5903633720499123699724) (lf 25233924214) (lf 25233924214))) (node (node (lf 990879889489084556) (lf 954868679756480523) (lf 15570911306) (lf 990879889489084556)) (node (lf 106115691389105) (lf 8633995046589074866204) (lf 106115691389105) (lf 106115691389105)) (node (lf 122610245066955) (lf 9150593972437638709312) (lf 122610245066955) (lf 122610245066955)) (node (lf 3227941) (lf 855768595756695572) (lf 3227941) (lf 3227941)))) (node (node (node (lf 188423) (lf 3506533) (lf 15570485270) (lf 188423)) (node (lf 30239724199971) (lf 1117012563415990362) (lf 30239724199971) (lf 30239724199971)) (node (lf 114912455614661) (lf 1117009263874179112) (lf 114912455614661) (lf 114912455614661)) (node (lf 13208400238163494748198) (lf 9150566961834990714964) (lf 13208400238163494748198) (lf 13208400238163494748198))) (node (node (lf 5435957261) (lf 954846689523597323) (lf 122056528871456) (lf 5435957261)) (node (lf 12819226791) (lf 8486340027006813945880) (lf 12819226791) (lf 12819226791)) (node (lf 1695823) (lf 8043744286519220420662) (lf 1695823) (lf 1695823)) (node (lf 132507192058063) (lf 6493974564656153624584) (lf 132507192058063) (lf 132507192058063))) (node (node (lf 18143619768329) (lf 900819990092513334) (lf 122057602613296) (lf 18143619768329)) (node (lf 106115288719513) (lf 1116978477548240924) (lf 106115288719513) (lf 106115288719513)) (node (lf 14295916739) (lf 9150566947541339553850) (lf 14295916739) (lf 14295916739)) (node (lf 3187075) (lf 6125039685380314759180) (lf 3187075) (lf 3187075))) (node (node (lf 12819112095) (lf 918844280247222279) (lf 12819112095) (lf 12819112095)) (node (lf 14161584323) (lf 8265123215508996046876) (lf 14161584323) (lf 14161584323)) (node (lf 14832804045) (lf 8043735289215570313288) (lf 14832804045) (lf 14832804045)) (node (lf 3309873) (lf 11140382740) (lf 3309873) (lf 3309873)))) (node (node (node (lf 684626317392527492) (lf 3309935) (lf 91269800181786) (lf 684626317392527492)) (node (lf 10920688686960707141640) (lf 1080992562489983082) (lf 10920688686960707141640) (lf 10920688686960707141640)) (node (lf 1663051) (lf 1080992560946429992) (lf 1663051) (lf 1663051)) (node (lf 136905372803303) (lf 8634085150467459645526) (lf 136905372803303) (lf 136905372803303))) (node (node (lf 14027202705) (lf 864776899690758172) (lf 15570599972) (lf 14027202705)) (node (lf 132504104607919) (lf 7896107267041817853976) (lf 132504104607919) (lf 132504104607919)) (node (lf 16040714443) (lf 8855473083357955145782) (lf 16040714443) (lf 16040714443)) (node (lf 132507192107217) (lf 8191147077034557440008) (lf 132507192107217) (lf 132507192107217))) (node (node (lf 50031738724379) (lf 1080963975456096310) (lf 13960151120) (lf 50031738724379)) (node (lf 105015911276699) (lf 7822257242551085383708) (lf 105015911276699) (lf 105015911276699)) (node (lf 14765695186) (lf 8486403099391829803072) (lf 14765695186) (lf 14765695186)) (node (lf 3195149) (lf 93467883945996) (lf 3195149) (lf 3195149))) (node (node (lf 53330676293649) (lf 1080973871060746312) (lf 53330676293649) (lf 53330676293649)) (node (lf 5704884293) (lf 900819985864507432) (lf 5704884293) (lf 5704884293)) (node (lf 15101321423) (lf 8486511190180933402696) (lf 15101321423) (lf 15101321423)) (node (lf 3178821) (lf 127557308121108) (lf 3178821) (lf 3178821))))) (node (node (node (node (lf 1204359) (lf 3424597) (lf 1044926383081701398) (lf 1204359)) (node (lf 8264866511433774596240) (lf 1008922873824018516) (lf 8264866511433774596240) (lf 8264866511433774596240)) (node (lf 56630687883331) (lf 900825483422728232) (lf 56630687883331) (lf 56630687883331)) (node (lf 123709958095056) (lf 8634040108973627719756) (lf 123709958095056) (lf 123709958095056))) (node (node (lf 10537279629) (lf 3506553) (lf 7231871362397781671968) (lf 10537279629)) (node (lf 15906201741) (lf 864774695634141208) (lf 15906201741) (lf 15906201741)) (node (lf 1679437) (lf 8486367065097252634678) (lf 1679437) (lf 1679437)) (node (lf 130307900137643) (lf 9150666047623862812768) (lf 130307900137643) (lf 130307900137643))) (node (node (lf 10182981044251920580612) (lf 1116978478823964700) (lf 122056931524646) (lf 10182981044251920580612)) (node (lf 12349489316) (lf 8855401009271242670104) (lf 12349489316) (lf 12349489316)) (node (lf 132505178595529) (lf 8486403096093294919738) (lf 132505178595529) (lf 132505178595529)) (node (lf 1859795) (lf 15570370568) (lf 1859795) (lf 1859795))) (node (node (lf 2214830107) (lf 1053944576715079738) (lf 1044949475913236548) (lf 2214830107)) (node (lf 12953575599) (lf 7896107269240841109532) (lf 12953575599) (lf 12953575599)) (node (lf 52232909905947) (lf 8265105220901695832128) (lf 52232909905947) (lf 52232909905947)) (node (lf 3408153) (lf 122055186694156) (lf 3408153) (lf 3408153)))) (node (node (node (lf 4630618117) (lf 3342687) (lf 7674728322658879438870) (lf 4630618117)) (node (lf 12013887651) (lf 1035945571099918422) (lf 12013887651) (lf 12013887651)) (node (lf 8486430125394151096454) (lf 981896874993221672) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 1053968771877191842) (lf 9150639015030982262860) (lf 1053968771877191842) (lf 1053968771877191842))) (node (node (lf 1695883) (lf 702645114081869848) (lf 104464342564896) (lf 1695883)) (node (lf 4228243499) (lf 7896026202248525037592) (lf 4228243499) (lf 4228243499)) (node (lf 121510062301381) (lf 8265060179407863906358) (lf 121510062301381) (lf 121510062301381)) (node (lf 1957999) (lf 9126969352) (lf 1957999) (lf 1957999))) (node (node (lf 118209782161559) (lf 126452897726504) (lf 127555698294832) (lf 118209782161559)) (node (lf 101717107859607) (lf 819740897712603164) (lf 101717107859607) (lf 101717107859607)) (node (lf 8855446076609906933904) (lf 8634031091878768312378) (lf 8855446076609906933904) (lf 8855446076609906933904)) (node (lf 16712007864) (lf 7674521151578461880332) (lf 16712007864) (lf 16712007864))) (node (node (lf 2214846491) (lf 1008911878707740736) (lf 15570960464) (lf 2214846491)) (node (lf 869299194036617376) (lf 8043735265026314502172) (lf 869299194036617376) (lf 869299194036617376)) (node (lf 999920078253867210) (lf 8855491103254022799424) (lf 999920078253867210) (lf 999920078253867210)) (node (lf 3309863) (lf 747685501624123412) (lf 3309863) (lf 3309863)))) (node (node (node (lf 1237127) (lf 3424615) (lf 6051252716781923729434) (lf 1237127)) (node (lf 88859811120682653817520134) (lf 1053965467167572064) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 114912455614601) (lf 1080981565829988392) (lf 114912455614601) (lf 114912455614601)) (node (lf 131407277777095) (lf 9150593983432754987092) (lf 131407277777095) (lf 131407277777095))) (node (node (lf 3288604689) (lf 1008889888743620632) (lf 828753601907441700) (lf 3288604689)) (node (lf 35737416622121) (lf 7379562404179991855128) (lf 35737416622121) (lf 35737416622121)) (node (lf 7449747535) (lf 8855401025763917086774) (lf 7449747535) (lf 7449747535)) (node (lf 16040943847) (lf 1044923083607244808) (lf 16040943847) (lf 16040943847))) (node (node (lf 1261025489527685128) (lf 963870384875814966) (lf 909831590682116158) (lf 1261025489527685128)) (node (lf 16711688377) (lf 7527091322972686172188) (lf 16711688377) (lf 16711688377)) (node (lf 14430134419) (lf 9150593969139103825978) (lf 14430134419) (lf 14430134419)) (node (lf 3293443) (lf 7231844329804901122060) (lf 3293443) (lf 3293443))) (node (node (lf 14966579355) (lf 954873077803057159) (lf 14966579355) (lf 14966579355)) (node (lf 15235342531) (lf 9150566931048665137180) (lf 15235342531) (lf 15235342531)) (node (lf 1826911) (lf 8855392028460266979400) (lf 1826911) (lf 1826911)) (node (lf 3522871) (lf 127555160375316) (lf 3522871) (lf 3522871)))) (node (node (node (lf 900803498022609030) (lf 3441009) (lf 127555698114586) (lf 900803498022609030)) (node (lf 1333091880732491784) (lf 1117024658312331376) (lf 1333091880732491784) (lf 1333091880732491784)) (node (lf 58829979623499) (lf 7379535399074901999670) (lf 58829979623499) (lf 58829979623499)) (node (lf 1117024664621465800) (lf 8855473100950141190230) (lf 1117024664621465800) (lf 1117024664621465800))) (node (node (lf 1812111379) (lf 900805696709787676) (lf 96768163708966) (lf 1812111379)) (node (lf 132504104607889) (lf 8855337958876459368472) (lf 132504104607889) (lf 132504104607889)) (node (lf 8781650092566125297862) (lf 9150666024534118629430) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 132507057856721) (lf 909828288926007304) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 87421711769747) (lf 900822189115768890) (lf 15973417070) (lf 87421711769747)) (node (lf 104466155389082) (lf 8486340029205837201436) (lf 104466155389082) (lf 104466155389082)) (node (lf 1761367) (lf 7822338327135587500096) (lf 1761367) (lf 1761367)) (node (lf 3162383) (lf 882806691430170636) (lf 3162383) (lf 3162383))) (node (node (lf 106113677910173) (lf 954875280248963148) (lf 106113677910173) (lf 106113677910173)) (node (lf 112713432342723) (lf 981884780365135912) (lf 112713432342723) (lf 112713432342723)) (node (lf 14967070927) (lf 8634112164368642523208) (lf 14967070927) (lf 14967070927)) (node (lf 3260743) (lf 130857453862932) (lf 3260743) (lf 3260743)))))) (node (node (node (node (node (lf 548869) (lf 3490121) (lf 1044919786011836438) (lf 548869)) (node (lf 88521223381137) (lf 1035940071326973963) (lf 88521223381137) (lf 88521223381137)) (node (lf 117111747289221) (lf 864793387331960872) (lf 117111747289221) (lf 117111747289221)) (node (lf 1843297) (lf 9150666034429723279432) (lf 1843297) (lf 1843297))) (node (node (lf 614411) (lf 3391859) (lf 1044942876024799258) (lf 614411)) (node (lf 15772016811) (lf 7379400274593406222360) (lf 15772016811) (lf 15772016811)) (node (lf 120410282221763) (lf 8264979114614571089974) (lf 120410282221763) (lf 120410282221763)) (node (lf 136355549880520) (lf 8486511200076538052698) (lf 136355549880520) (lf 136355549880520))) (node (node (lf 12013723795) (lf 954848888546885643) (lf 12349390886) (lf 12013723795)) (node (lf 3691405331) (lf 8633995044390051610648) (lf 3691405331) (lf 3691405331)) (node (lf 44535388905489) (lf 8043645209526441345082) (lf 44535388905489) (lf 44535388905489)) (node (lf 1085498367919587504) (lf 7674728314962298044424) (lf 1085498367919587504) (lf 1085498367919587504))) (node (node (lf 120409073885339) (lf 954865384644313146) (lf 7674737351848366751806) (lf 120409073885339)) (node (lf 173727132631068) (lf 7527136358968959959068) (lf 173727132631068) (lf 173727132631068)) (node (lf 12618104422856248672278) (lf 8633995066380284166208) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 3326223) (lf 7453340366678639755276) (lf 3326223) (lf 3326223)))) (node (node (node (lf 1597579) (lf 3408215) (lf 96767089967126) (lf 1597579)) (node (lf 2617548835) (lf 1053958870097805396) (lf 2617548835) (lf 2617548835)) (node (lf 98531217821735768226848774) (lf 1008911876090232872) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 1859683) (lf 8634058123372137234508) (lf 1859683) (lf 1859683))) (node (node (lf 13758472325) (lf 3383707) (lf 7305676353091263610912) (lf 13758472325)) (node (lf 96768433094796) (lf 981868287690604568) (lf 96768433094796) (lf 96768433094796)) (node (lf 1495239061920104516) (lf 7822320307239519846454) (lf 1495239061920104516) (lf 1495239061920104516)) (node (lf 1071986469458690250) (lf 5682227753418909384712) (lf 1071986469458690250) (lf 1071986469458690250))) (node (node (lf 47830433718291) (lf 105562176487464) (lf 127555698245674) (lf 47830433718291)) (node (lf 30239992635415) (lf 9150566928849641881624) (lf 30239992635415) (lf 30239992635415)) (node (lf 132506252353741) (lf 7896125300132025040954) (lf 132506252353741) (lf 132506252353741)) (node (lf 8121147479) (lf 765688905285664780) (lf 8121147479) (lf 8121147479))) (node (node (lf 1946329101) (lf 1116994970222805003) (lf 114362497499206) (lf 1946329101)) (node (lf 12819292335) (lf 8855337961075482624028) (lf 12819292335) (lf 12819292335)) (node (lf 1558297154224209946) (lf 8265123235300205346880) (lf 1558297154224209946) (lf 1558297154224209946)) (node (lf 3244315) (lf 720658405899026452) (lf 3244315) (lf 3244315)))) (node (node (node (lf 13221568645) (lf 3490145) (lf 1044943975268007958) (lf 13221568645)) (node (lf 1315073083908046852) (lf 1117010364392734806) (lf 1315073083908046852) (lf 1315073083908046852)) (node (lf 44535120453701) (lf 1117004865827602472) (lf 44535120453701) (lf 44535120453701)) (node (lf 23891312676) (lf 8634040113371674230868) (lf 23891312676) (lf 23891312676))) (node (node (lf 1695903) (lf 837753102634795032) (lf 1044942876427452448) (lf 1695903)) (node (lf 11879702699) (lf 7084387477402337886232) (lf 11879702699) (lf 11879702699)) (node (lf 130305886822541) (lf 7896161326730020814902) (lf 130305886822541) (lf 130305886822541)) (node (lf 61030076833839) (lf 1044917586049024008) (lf 61030076833839) (lf 61030076833839))) (node (node (lf 7895918115861830975622) (lf 131950724382760) (lf 7674737344151785357360) (lf 7895918115861830975622)) (node (lf 855785096552530070) (lf 954848888546983964) (lf 855785096552530070) (lf 855785096552530070)) (node (lf 5704933395) (lf 8634040099078023069754) (lf 5704933395) (lf 5704933395)) (node (lf 16040845503) (lf 6272586616372495335436) (lf 16040845503) (lf 16040845503))) (node (node (lf 4228112411) (lf 1053947874981527616) (lf 4228112411) (lf 4228112411)) (node (lf 1597507) (lf 9150539909450900865052) (lf 1597507) (lf 1597507)) (node (lf 15101305051) (lf 8043699260418551283784) (lf 15101305051) (lf 15101305051)) (node (lf 3162411) (lf 882793492458504212) (lf 3162411) (lf 3162411)))) (node (node (node (lf 40134926082057) (lf 3441003) (lf 7231844337501482516506) (lf 40134926082057)) (node (lf 1035927981061849222) (lf 1053968763756265483) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 128107132035209) (lf 1035951066443415592) (lf 128107132035209) (lf 128107132035209)) (node (lf 127008828350631) (lf 9150639019429028773972) (lf 127008828350631) (lf 127008828350631))) (node (node (lf 11879456909) (lf 1116976279800709144) (lf 96768029491236) (lf 11879456909)) (node (lf 62126769446929) (lf 8265006119719660945432) (lf 62126769446929) (lf 62126769446929)) (node (lf 7449862223) (lf 8855419040162426601526) (lf 7449862223) (lf 7449862223)) (node (lf 8855513644349823500462) (lf 7305658325498614562824) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 828750302635278472) (lf 1035927976698888203) (lf 13154844740) (lf 828750302635278472)) (node (lf 4228341787) (lf 8486322014807327686684) (lf 4228341787) (lf 4228341787)) (node (lf 46734814781461) (lf 9150639005135377612858) (lf 46734814781461) (lf 46734814781461)) (node (lf 3514795) (lf 828752500785184780) (lf 3514795) (lf 3514795))) (node (node (lf 53328528793625) (lf 981894678989979720) (lf 53328528793625) (lf 53328528793625)) (node (lf 42336097181763) (lf 8634112140179386712092) (lf 42336097181763) (lf 42336097181763)) (node (lf 105784551419033653416149022) (lf 8634040106774604464200) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (node (lf 3309887) (lf 13153894420) (lf 3309887) (lf 3309887))))) (node (node (node (node (lf 548899) (lf 3342667) (lf 1044923084546768918) (lf 548899)) (node (lf 123705863938193) (lf 1080976069815566412) (lf 123705863938193) (lf 123705863938193)) (node (lf 954873085387358340) (lf 963872580610506792) (lf 954873085387358340) (lf 954873085387358340)) (node (lf 1585320401457250336) (lf 8486457149184428113996) (lf 1585320401457250336) (lf 1585320401457250336))) (node (node (lf 1663115) (lf 3539315) (lf 15570518042) (lf 1663115)) (node (lf 129205167022243) (lf 8043483061248158040088) (lf 129205167022243) (lf 129205167022243)) (node (lf 129206509461699) (lf 9150422830154240180278) (lf 129206509461699) (lf 129206509461699)) (node (lf 1630363545429098570) (lf 9150639022727563657306) (lf 1630363545429098570) (lf 1630363545429098570))) (node (node (lf 945853788618670227) (lf 981870490002604060) (lf 1044942876830105638) (lf 945853788618670227)) (node (lf 1466515) (lf 8486457120597125791768) (lf 1466515) (lf 1466515)) (node (lf 62128917192721) (lf 8855301948771138011194) (lf 62128917192721) (lf 62128917192721)) (node (lf 974947) (lf 1044943974328483848) (lf 974947) (lf 974947))) (node (node (lf 8043492070650799079562) (lf 981886982408585274) (lf 1044949475510583358) (lf 8043492070650799079562)) (node (lf 96111964126363120197550110) (lf 8265006121918684200988) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 122060220809414) (lf 8043735284817523802176) (lf 122060220809414) (lf 122060220809414)) (node (lf 3162391) (lf 1044942875085275148) (lf 3162391) (lf 3162391)))) (node (node (node (lf 7158066364012550996100) (lf 3359067) (lf 909828289865531414) (lf 7158066364012550996100)) (node (lf 11208532131) (lf 1080980466318344203) (lf 11208532131) (lf 11208532131)) (node (lf 127007083520195) (lf 918844280247222312) (lf 127007083520195) (lf 127007083520195)) (node (lf 811043) (lf 8634085144969901506636) (lf 811043) (lf 811043))) (node (node (lf 1187979) (lf 100064618266635) (lf 1044931881311010848) (lf 1187979)) (node (lf 129754184581260) (lf 1080947480969150488) (lf 129754184581260) (lf 129754184581260)) (node (lf 114912724082885) (lf 8486403093894271664182) (lf 114912724082885) (lf 114912724082885)) (node (lf 1071985919098699946) (lf 7674476113383164837896) (lf 1071985919098699946) (lf 1071985919098699946))) (node (node (lf 47832446984211) (lf 112155286634507) (lf 108863060230186) (lf 47832446984211)) (node (lf 11437512784544503578662) (lf 9150593950447406153752) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 123709085524113) (lf 8633995063081749282874) (lf 123709085524113) (lf 123709085524113)) (node (lf 7986667575) (lf 936825693675880460) (lf 7986667575) (lf 7986667575))) (node (node (lf 121506840682637) (lf 918839886160166976) (lf 130855172161606) (lf 121506840682637)) (node (lf 35738356162593) (lf 8043699236229295472668) (lf 35738356162593) (lf 35738356162593)) (node (lf 122610379350219) (lf 8486511185782886891584) (lf 122610379350219) (lf 122610379350219)) (node (lf 3244321) (lf 738675003700232212) (lf 3244321) (lf 3244321)))) (node (node (node (lf 882795696314450053) (lf 3391845) (lf 114359276273686) (lf 882795696314450053)) (node (lf 30239321546787) (lf 1053962168632688730) (lf 30239321546787) (lf 30239321546787)) (node (lf 1477224663142154308) (lf 1035944469373550632) (lf 1477224663142154308) (lf 1477224663142154308)) (node (lf 61029808136231) (lf 8486484175180238897236) (lf 61029808136231) (lf 61029808136231))) (node (node (lf 1140957193) (lf 900803497418096664) (lf 111061412429856) (lf 1140957193)) (node (lf 11745452199) (lf 7896044216647034552344) (lf 11745452199) (lf 11745452199)) (node (lf 8707854109071898132620) (lf 8634031089679745056822) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 16175194347) (lf 84671522357256) (lf 16175194347) (lf 16175194347))) (node (node (lf 1253401) (lf 837769595577647158) (lf 8191264192615101841456) (lf 1253401)) (node (lf 12953526455) (lf 1035913683047612444) (lf 12953526455) (lf 12953526455)) (node (lf 6107586579) (lf 8486484160886587736122) (lf 6107586579) (lf 6107586579)) (node (lf 15973728446) (lf 7453178237092054122508) (lf 15973728446) (lf 15973728446))) (node (node (lf 6375858207) (lf 1080969473014235200) (lf 6375858207) (lf 6375858207)) (node (lf 5033746499) (lf 8634040082585348653084) (lf 5033746499) (lf 5033746499)) (node (lf 15101305045) (lf 8855355999663247949896) (lf 15101305045) (lf 15101305045)) (node (lf 3178801) (lf 127554086502420) (lf 3178801) (lf 3178801)))) (node (node (node (lf 110510650499205) (lf 3162479) (lf 90170288537626) (lf 110510650499205)) (node (lf 22542605918217) (lf 1080990363735162982) (lf 22542605918217) (lf 22542605918217)) (node (lf 1044945627757707400) (lf 1053968763756265512) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 1044962122311188646) (lf 8855419057754612645974) (lf 1044962122311188646) (lf 1044962122311188646))) (node (node (lf 14026940553) (lf 837755296490422279) (lf 1044943976207532068) (lf 14026940553)) (node (lf 91882494649641645491159056) (lf 9150449835259330035736) (lf 91882494649641645491159056) (lf 91882494649641645491159056)) (node (lf 16040730831) (lf 8855446061760190873654) (lf 16040730831) (lf 16040730831)) (node (lf 202317723713584) (lf 93467615510536) (lf 202317723713584) (lf 202317723713584))) (node (node (lf 828750302635278472) (lf 1053942375476805643) (lf 936859785516154954) (lf 828750302635278472)) (node (lf 32439015923739) (lf 7084387479601361141788) (lf 32439015923739) (lf 32439015923739)) (node (lf 186922681532436) (lf 7896107289032050409536) (lf 186922681532436) (lf 186922681532436)) (node (lf 3227913) (lf 91268860657676) (lf 3227913) (lf 3227913))) (node (node (lf 53330676293661) (lf 1053952273028038728) (lf 53330676293661) (lf 53330676293661)) (node (lf 46734412161093) (lf 9150638988642703196188) (lf 46734412161093) (lf 46734412161093)) (node (lf 15101321435) (lf 8634058121173113978952) (lf 15101321435) (lf 15101321435)) (node (lf 3506497) (lf 936859778536783892) (lf 3506497) (lf 3506497))))) (node (node (node (node (lf 1204357) (lf 3244369) (lf 828753600967917590) (lf 1204357)) (node (lf 123708011454617) (lf 1117004867103031372) (lf 123708011454617) (lf 123708011454617)) (node (lf 47833655337027) (lf 1053944574500093992) (lf 47833655337027) (lf 47833655337027)) (node (lf 123710025212065) (lf 8043744298613848326220) (lf 123710025212065) (lf 123710025212065))) (node (node (lf 9887797105876965343236) (lf 3424633) (lf 90170691190816) (lf 9887797105876965343236)) (node (lf 15906250923) (lf 8855139800492854706200) (lf 15906250923) (lf 15906250923)) (node (lf 8634058124478226456714) (lf 7896071254737473241142) (lf 8634058124478226456714) (lf 8634058124478226456714)) (node (lf 131407546245347) (lf 9150621011627589025888) (lf 131407546245347) (lf 131407546245347))) (node (node (lf 46730922074117) (lf 1080949681536499740) (lf 1044946175365038118) (lf 46730922074117)) (node (lf 12550824099) (lf 8265105198911463276568) (lf 12550824099) (lf 12550824099)) (node (lf 123709085573325) (lf 7896107285733515526202) (lf 123709085573325) (lf 123709085573325)) (node (lf 811059) (lf 8191291192222633558024) (lf 811059) (lf 811059))) (node (node (lf 1286173) (lf 1035930177937129530) (lf 111063828348996) (lf 1286173)) (node (lf 106115691405471) (lf 9150449837458353291292) (lf 106115691405471) (lf 106115691405471)) (node (lf 999917328870719638) (lf 8855392024062220468288) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 3293463) (lf 1044946173620207628) (lf 3293463) (lf 3293463)))) (node (node (node (lf 4630585349) (lf 3490139) (lf 1044939577221431318) (lf 4630585349)) (node (lf 11476983971) (lf 981902375571374166) (lf 11476983971) (lf 11476983971)) (node (lf 127007486173379) (lf 1117002666804314152) (lf 127007486173379) (lf 127007486173379)) (node (lf 15504007331) (lf 8855473095452583051340) (lf 15504007331) (lf 15504007331))) (node (node (lf 1695889) (lf 126452897726475) (lf 12349341728) (lf 1695889)) (node (lf 4228259887) (lf 7379517368183718068248) (lf 4228259887) (lf 4228259887)) (node (lf 121509793849541) (lf 7822338321638029361206) (lf 121509793849541) (lf 121509793849541)) (node (lf 16175177933) (lf 693629111150739464) (lf 16175177933) (lf 16175177933))) (node (node (lf 84023517546408279781031942) (lf 119855827861544) (lf 15570649130) (lf 84023517546408279781031942)) (node (lf 101717107957911) (lf 8855491081263790243864) (lf 101717107957911) (lf 101717107957911)) (node (lf 8265082710607389065360) (lf 8043735281518988918842) (lf 8265082710607389065360) (lf 8265082710607389065360)) (node (lf 25233924214) (lf 828744804203675660) (lf 25233924214) (lf 25233924214))) (node (node (lf 120956816408716) (lf 963875882433953856) (lf 1044957172897398858) (lf 120956816408716)) (node (lf 106115691389089) (lf 8855355975473992138780) (lf 106115691389089) (lf 106115691389089)) (node (lf 122610245066907) (lf 8634112159970596012096) (lf 122610245066907) (lf 122610245066907)) (node (lf 3162407) (lf 882790193923571732) (lf 3162407) (lf 3162407)))) (node (node (node (lf 319495) (lf 3539301) (lf 130851950936086) (lf 319495)) (node (lf 56628540137507) (lf 1117012563684425818) (lf 56628540137507) (lf 56628540137507)) (node (lf 128106595147973) (lf 981902372551442472) (lf 128106595147973) (lf 128106595147973)) (node (lf 131407277777123) (lf 8486511196778003169364) (lf 131407277777123) (lf 131407277777123))) (node (node (lf 2214731785) (lf 963853892201398296) (lf 15570567200) (lf 2214731785)) (node (lf 16040452263) (lf 8633913979596758794264) (lf 16040452263) (lf 16040452263)) (node (lf 5436465227) (lf 8265105215404137693238) (lf 5436465227) (lf 5436465227)) (node (lf 132507192058031) (lf 828750301493461000) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 18143619751945) (lf 918834388602028086) (lf 15570698288) (lf 18143619751945)) (node (lf 136902151184567) (lf 6863008536317934354460) (lf 136902151184567) (lf 136902151184567)) (node (lf 14295916691) (lf 8486511182484352008250) (lf 14295916691) (lf 14295916691)) (node (lf 3195139) (lf 6272613637970259607564) (lf 3195139) (lf 3195139))) (node (node (lf 14966595743) (lf 918844284206678088) (lf 14966595743) (lf 14966595743)) (node (lf 15235326147) (lf 8486484144393913319452) (lf 15235326147) (lf 15235326147)) (node (lf 14832803997) (lf 8265096218100487585864) (lf 14832803997) (lf 14832803997)) (node (lf 3359031) (lf 127554489204756) (lf 3359031) (lf 3359031)))) (node (node (node (lf 7379382255801213173892) (lf 3342703) (lf 1044926383350136858) (lf 7379382255801213173892)) (node (lf 1333091880732508196) (lf 1117021359509012586) (lf 1333091880732508196) (lf 1333091880732508196)) (node (lf 50033081294923) (lf 1117021358502264872) (lf 50033081294923) (lf 50033081294923)) (node (lf 132506789404873) (lf 8855446079352376918102) (lf 132506789404873) (lf 132506789404873))) (node (node (lf 7674638256168252833928) (lf 900805692213133319) (lf 7231889380094826070054) (lf 7674638256168252833928)) (node (lf 12953460881) (lf 8043681219631762702360) (lf 12953460881) (lf 12953460881)) (node (lf 14966972615) (lf 9150620988537844842550) (lf 14966972615) (lf 14966972615)) (node (lf 132507192074449) (lf 1044931879700398088) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 50031738740763) (lf 1116992772206690358) (lf 127557308973136) (lf 50031738740763)) (node (lf 105015911211163) (lf 7896044218846057807900) (lf 105015911211163) (lf 105015911211163)) (node (lf 14295908548) (lf 8633977051981774651456) (lf 14295908548) (lf 14295908548)) (node (lf 3244301) (lf 7305703363693911605260) (lf 3244301) (lf 3244301))) (node (node (lf 87045020344130017658339344) (lf 1117002667811340360) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (node (lf 5167947781) (lf 918834384642424872) (lf 5167947781) (lf 5167947781)) (node (lf 15101321375) (lf 8634085142770878251080) (lf 15101321375) (lf 15101321375)) (node (lf 3162439) (lf 14898937876) (lf 3162439) (lf 3162439))))) (node (node (node (node (lf 1335431) (lf 3473749) (lf 828755799991205910) (lf 1335431)) (node (lf 8265006124671624773784) (lf 1008922871206674443) (lf 8265006124671624773784) (lf 8265006124671624773784)) (node (lf 56630687948871) (lf 918839882200645672) (lf 56630687948871) (lf 56630687948871)) (node (lf 123709958095008) (lf 8855401037858544992332) (lf 123709958095008) (lf 123709958095008))) (node (node (lf 112710479126669) (lf 3539321) (lf 7305658338692754096160) (lf 112710479126669)) (node (lf 11879620749) (lf 900803493189976088) (lf 11879620749) (lf 11879620749)) (node (lf 44535388921925) (lf 8633941017687197483062) (lf 44535388921925) (lf 44535388921925)) (node (lf 131407411962059) (lf 9150639029324633423974) (lf 131407411962059) (lf 131407411962059))) (node (node (lf 10182981046450943836164) (lf 100064618266664) (lf 15570616358) (lf 10182981046450943836164)) (node (lf 1507506) (lf 9150548914451132366872) (lf 1507506) (lf 1507506)) (node (lf 132506252353743) (lf 8633977048683239768122) (lf 132506252353743) (lf 132506252353743)) (node (lf 1859763) (lf 130851011411976) (lf 1859763) (lf 1859763))) (node (node (lf 15944730714125) (lf 1080966174210916410) (lf 122058944790596) (lf 15944730714125)) (node (lf 12953575583) (lf 8043681221830785957916) (lf 12953575583) (lf 12953575583)) (node (lf 52232909840411) (lf 8486466149786613104704) (lf 52232909840411) (lf 52232909840411)) (node (lf 3473689) (lf 15570403340) (lf 3473689) (lf 3473689)))) (node (node (node (lf 4630683653) (lf 3375457) (lf 107762206408726) (lf 4630683653)) (node (lf 15235113123) (lf 1035945568885194763) (lf 15235113123) (lf 15235113123)) (node (lf 8486466154191170060422) (lf 1008918473160097832) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 6644342821) (lf 9150666036628746534988) (lf 6644342821) (lf 6644342821))) (node (node (lf 1302663) (lf 83571943735320) (lf 1044939577892519968) (lf 1302663)) (node (lf 7449468971) (lf 8264961083723387158552) (lf 7449468971) (lf 7449468971)) (node (lf 130306155323589) (lf 8486421108292781178934) (lf 130306155323589) (lf 130306155323589)) (node (lf 62129856929895) (lf 127552475791368) (lf 62129856929895) (lf 62129856929895))) (node (node (lf 100615985488019) (lf 126453166161960) (lf 7305766433879904206896) (lf 100615985488019)) (node (lf 105015642841255) (lf 837755296490520604) (lf 105015642841255) (lf 105015642841255)) (node (lf 8855446076609772716176) (lf 8855392020763685584954) (lf 8855446076609772716176) (lf 8855446076609772716176)) (node (lf 2039992) (lf 82472767504396) (lf 2039992) (lf 2039992))) (node (node (lf 2214846487) (lf 1035933474257108999) (lf 1071984268622544976) (lf 2214846487)) (node (lf 106115624272048) (lf 8265096193911231774748) (lf 106115624272048) (lf 106115624272048)) (node (lf 999920078253867162) (lf 9150639008433912496192) (lf 999920078253867162) (lf 999920078253867162)) (node (lf 3408169) (lf 765699900402040852) (lf 3408169) (lf 3408169)))) (node (node (node (lf 1368199) (lf 3457383) (lf 6125039693076896153626) (lf 1368199)) (node (lf 88859811120685952352403462) (lf 1080987064931844192) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 128106595147913) (lf 1117010363385823272) (lf 128106595147913) (lf 128106595147913)) (node (lf 131407277777063) (lf 8634112170965712289876) (lf 131407277777063) (lf 131407277777063))) (node (node (lf 5436088337) (lf 1035911486239457304) (lf 7305658340891777351716) (lf 5436088337)) (node (lf 62125695688745) (lf 7527136356769936703512) (lf 62125695688745) (lf 62125695688745)) (node (lf 5302214727) (lf 9150548930943806783542) (lf 5302214727) (lf 5302214727)) (node (lf 16040943823) (lf 828752500516749320) (lf 16040943823) (lf 16040943823))) (node (node (lf 1261025489527668744) (lf 981884783385329718) (lf 12752191550) (lf 1261025489527668744)) (node (lf 16711622809) (lf 7822239228152575868956) (lf 16711622809) (lf 16711622809)) (node (lf 14698569923) (lf 8634112156672061128762) (lf 14698569923) (lf 14698569923)) (node (lf 3318163) (lf 7305631306099873546252) (lf 3318163) (lf 3318163))) (node (node (lf 12819095703) (lf 954873081225707592) (lf 12819095703) (lf 12819095703)) (node (lf 14161633475) (lf 8486511165991677591580) (lf 14161633475) (lf 14161633475)) (node (lf 53332690034775) (lf 9150539933640156676168) (lf 53332690034775) (lf 53332690034775)) (node (lf 3506491) (lf 1507348) (lf 3506491) (lf 3506491)))) (node (node (node (lf 1138699) (lf 3457393) (lf 7674701303260138422298) (lf 1138699)) (node (lf 1400875) (lf 702645107438092312) (lf 1400875) (lf 1400875)) (node (lf 58829979639883) (lf 7527109351664846848054) (lf 58829979639883) (lf 58829979639883)) (node (lf 136355549880550) (lf 9150621006130030886998) (lf 136355549880550) (lf 136355549880550))) (node (node (lf 1812127763) (lf 918820094950866972) (lf 1044931881713664038) (lf 1812127763)) (node (lf 1080969475564880016) (lf 9150485864056349065240) (lf 1080969475564880016) (lf 1080969475564880016)) (node (lf 1712209) (lf 7379562422871689527354) (lf 1712209) (lf 1712209)) (node (lf 132507057856689) (lf 12349145096) (lf 132507057856689) (lf 132507057856689))) (node (node (lf 102815008792731) (lf 900822189384204346) (lf 130857454469230) (lf 102815008792731)) (node (lf 102816283967642) (lf 8633913981795782049820) (lf 102816283967642) (lf 102816283967642)) (node (lf 52232641470487) (lf 7896125303430559924288) (lf 52232641470487) (lf 52232641470487)) (node (lf 3211535) (lf 909828289194442764) (lf 3211535) (lf 3211535))) (node (node (lf 123705863954589) (lf 954875276826345483) (lf 123705863954589) (lf 123705863954589)) (node (lf 117111478853827) (lf 1008906378532012072) (lf 117111478853827) (lf 117111478853827)) (node (lf 14967070879) (lf 8855473093253559795784) (lf 14967070879) (lf 14967070879)) (node (lf 3293511) (lf 5903651740395191353366) (lf 3293511) (lf 3293511)))))))
set_option maxRecDepth 524288 in
private def p41331 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1e28e8c08b23a1063e045818e831b022c0c641938116064a21fc061087d110603084408877018421d520f87b2483a8fcc04523f109ae02f826aa5fb0b6495647af8f5e07da97dc05d03a605840a252cfa59e01a297cc08301fa06640bd52d18c7200ba952c0d925a24a927e5c0d925493d8635d82a88f2f1e5c0cd81991e591e5e7b0819f1f950e4e3cb87e70725110e0308442a5ef1ad415552f58d9e1d3a979c0f30a711f9e41d87e6a27344e41388efca5e34414194902e901f1fa44075221808a48823d2c8a10f494bbe07d815102654bb60158410a5d715d420852e9886a164a8f4c04723d11e0e02d804500f102b63c180aca5cf011490252e581ea4b8e27680ca8ec71d8c04b52e181d206e23fbc7f70ed520263fc88a31011125e0478496a5bf0bec06552dd81e20872949c0ad252604d224dc08f09354a9e0e38083254d0036194800ca54f03fc19492a6a5b702dc17f52d98062025a40ac76f0f95144e40a85128f0f1e1c05652778b064a9a3bec77d0159229693b825a910f2294443871aa53b08c415752878e060bfa938c05304de00d403447bd8ede1f4a3b8c0c5017e49c2006c0530ee220ec3de8259001a0014943477180a61dc43cb929ca513004405692890ead1f3641d87cca517023494552d78df247d2400c7e910014b5637c82fe8ec71d8c056477f8efe02b2969c03300a6035c0cc806b25a31e2c08c52cfa55207da947c22f251d4b3602980cf012601ac965c76f0eed0a061b68280a59315242ef85a4a573017c95c52c7810a0a02962c2770f86226a961c7cd10761dea960c24106414afe16482628f8722043e152bd86b62b0295dc54524c51d9e3b38820a5730b2493852b78a7e1832418c8a510614ad635e866ca567116c29c48979132225a3c2c78501594ac61a783c09037229440d52af84220f0a3c5c78b11461db2956c4ef01954aae02e81df067605123e3c8a10f8d1eee44887baa5531ebc3b7c8910edd4a9602b827125494a9e02a80ad252604da952c03300d11dd64518774a53f190c93dc71b24f621323e4c08500ae08ac94f82830f731ee445187c8a54708441e247b780ae4a7a3b1c77d11421dca3afc0d305d51d5640080ad0ec61e1a003c7b70f7a1d543af876b0ffe001a3c0c7810159001e003806ca54302b421187810ff722443fd529f8456096a94ec069000604ca176c2ed01594a6e049929985d24a5e3ba88a30fa14a5627480ca8fab1f54056479391221e4a949c79311221e023eac7830f2a04ca176c78505da1d7c3ea4007800e108a3c7c8a10f1d4a460349275815a49d43b5528f85aa017c19c82628f5321cc3d45283a5061eda946c8a10f6d01d602d8074a51708c414847f791421fda944c8a30efd20363d4887310191eae06e81f7015a49d43d5419181160642943c13300d24a163c7928391421daa940c1f724ff04643d6927d91461e2a93dc8a7110949e63af87bc90cb229443252778f7a02b43af8784832b022c0828194a4eb22843be527380be0b54938c22f04c501ee02d807a90ff017c16a822f04c91d963b2887e88c7011c231526f81160652936c6d30e9549ae20187dd8baa15ca3b4c7690fb949a611c823b0e45499e09682532035499633c873aa4c715ac39bc8210e6e1d9e3b3889ca4c307b4306525f813e134a92ec7250e65496e395841b0b094966184831ea4af0d4c39f525586ae1cfa929d211005d49463068543108620742b5524f8aa215d23ebc8a70fad4936185835f063d492e33d8704a493182c40d88a51081491e2a892458bae15d2921c35b063d4906185831ea47f172c3a2523d825a0cc2444c8890e3548ee2958708903b226440e47a18ece1e8291cc0671d891f7e41b88490fbd48de40c882f914e20ba91ac6750e7548ce33d873aa463169438d883311322222917c819104b229c412522da4561c8a17ac2fd05ea032a915c029005618f23fac72f025a161a1fdc5450a9e0fec00887f511421d4a264c6b30b96122c26452298e66182c29fc8971132210a29ac535016e14fa913c5430ad108ce119823106fd48961cc837aa44716342c4810ea443016c0768074a43f174410f821d03aa0efa8f9c3d923e51f9604784f107b2126a3e7c0b3016e164c3024391856e0bb41c887cf11421f9290ec0b7018e087290dc593240d1ff63fe879590e61e5290cc43d242f1964391521586160c72909c0bd018600ba908c233046a1c8a907c06109e210ea906c4fb0195482e2e884cea4131c742c8520783ae1812902c0eb00b6059403a52038ba2134a112c0b1017e088210fc2250166087a900c6bb0e8947fe30c91fd89da14f28fdc2ff018a08828fcc05b01da01e28fbc05b08ca01e28fac0f107760bfa8f9c08f09e2124a8f8c61b0e8947be30a8744a3db075c10e86170e89479e04783d323cd47ae275806108aa0f4421e446380b603bc2318078a3d3016c077846300ed479e25784e90925479635d91e38bb21d128f0c47d0d251cd639a864323bf2254427c8a5109d477635d91db8ba21d128ecc47d0b51475e28d852f019547563938736a3a70d6439f51d1821a063a8e7c71d0cde19ac16b8262a39b1ca439b4d0f9a1e0e041c28b809a1f2e541c18d0ea39715542ab802e84d708dc167826aa393177c2a485a2889f140c22751c784a609da8e2c5050a1638ca227c41b089d) (q (ReplayFast.packedGroup 6 0x28942ee85410a9228fc2c7861d23d615ca408c083010e171c2e78a4d0ffe28923f0c2f907851c6614686a886e34eb43a28083010e0214408886d10d61f844098837140e29342d385a90ffe177438c8a250e9a175c1c4891306e20e149dc4a07810e02042e485cb144a4f04503481190224ed45334a6d86160c82408d3ad0e8a020c043808114da244c2eb85cd0bb228945268a070ffe20d440893c187ea12aa536ca6d070a270a536ca6d133326641cc93bca77f204441a53bd851a4eae185837894db4eb4041808701020e0c48985d70b9a17645128a4d140e1ffc41a8811275612a453684ff0d9e4eee17c8708a75b4eb435c8a6ca75b4eb49db53ab810e02049d553b993320e644e153b7a76a1ad453353b5810e021493c53ad810e020443588130d764eb29d9c30b07321d343a5837905a613ec37353b18e664ebe44b8866a75b281c9d5c5090951259e96488330fbf225c39945ab8106021c04287490e9617742f785f307120e6c1cc8a4d147e259c4cc854906060dc43ef85aaa75313b429980caa4f318ac34a47ff8a8a16a2004c0570ffe1fec93c87810012096a9d3c08901ca032a9d2c5cb0b854e8e329885f0fc51eb60fb87ad01254e8602580aaa73f125c24d83d324051fde21187f700d91f9e0eb80f325c51e3e01c805501a21f9c43a878f0ee51f9e0d18092871f18cc35342b7856e0ebc3c287e7071d00f606984a3007a1d8a9cec5d303714e6e01b844908461fdc0355399a2924e5e2249144a72b0b2c1da9286a727010c0555391859a1bec27786e6a71f022c2fa85ef019600740c7538d8ab216f29c5c1d9020a06329c4c6bb09a14e1e2db91d0a70b024c3d681f8a707042c185818ca3ef03b402391f6a703072c1948132a6ff15642e385ed0b794df606a803d094a025a9bdc18d032204342de52d18c764b429bcc6630e454dde37d82fea6eb18f439153738bae1d129b8d2ff03614dbe2f9861c866f0cdc9b6c3dd07b61c8a9b5c80108414bc626181af01554576978915ca6d30f5c2055367835e1d129b2c4eb08794d8e42e88330b454d8636c8748a6bf0184065535d86120c72943c0f5250d4d6e27b8442a16b0ee485a535988ae10f29abc05d03be032a9aac61904454d4e2f9874ca6a307840a2534f8d661ab29a6c6b323c54d2e36f8748a6931ab448a534789ba1dfa9a2c6b126871b3c355534189861d12380c7010e894cfe0648536a67b078c1d5533b8baa1d1299cc6b70e89071e1b681c702f54cde17f93358d720ab2999c39701954cc615086ad265f1c7c18f532d8596078c972532b8d6e478a906c1e324194ca631986aca64f154493552fd83be017497e5325828e00ac21d47ad8eea1eb2991c3d7081d483616c920ca64320bc41f860aa63f17542ba47b58f6a1dda98ec4eb08751e563ca875aa63713ac29b53198dfa1d1298bc2a50e894c561e8840aa62700b420645138efa144a93fd27f03f14c46185837e9fe33fc40a9904aa5b34b640a2530f808a01d2986c3ab05b21d22845c33b21154c2e2758442a6131ad415453078a5a1c32982c5230e194bbe3598744a5b3041c18f52d3905a22123d2c82f0b451de607f81bd0eee1dcc3bc87930f4a1ec4099817b03ee0c941b183ad07554b3e04987770f1a0462966c1bd033200cc96752a787a2103294dc7690e35487e1e8840ea43303cc10e51fb8ba208821ebc3d707aa1c8a845d2ab0296041c1bf88a787560b64452c5f30e911ed63da824691230ad413680d300762242451c0f30a6d22861f7856891330db4845489181024a6a3b1c0810ec5153602b88a487f715341fd488f80c24862003c059000d0a060428280911b0b04953488b81fa4b4a444c081259922062ec921e90ef03c48fd4875837e4bba439c08125b11f2615d87c880db014c036406980a601a2035c05300d505ee041817a84b3015c12c40978102025a04cc08101310a0e0428282884b0164212442380b2108a049c0810125120e043848288430164210442980b210a2213c059084d097602b825c84bf015c12f425b80ae096a09bc055026d04d602a8134826701540994481810e120204ac081012921be28484a690bb2264444485191322172414c89910511f6e44c87da8f8322643e04849913221423acc8910eb11ed644887b48f1b22443c6477d91421df23a9c8a10ea51fce450886e8fe31fcc3f847e18fe61f823e2c7f30f891e8e3f987a2908f21244234837909220da416c8491059208642488209027212440948079092201a434c88110d1217e440885e90232204408480591022012429c88110a51d86453876090c7229c4314859914e21623f4c7e910ed20f63f4883c907720ec43a47b190e61ec23abc8a30ead1ece45187b28e37223c38d4885911a1c6a3f1c88b0e351d86442871a870f1f8c1c340118ec200423aec75d00211d6e3ad80108eb31d6400847578eae00423a9c75300214b3e06b8053259d4c0e02981bd01b2055c138803303324b3a980c2d10d9e0e6414852f9837a4be297fc0e3008601d295fc05f257d47fe07991fe8927023c249426380be098a24ac08f09291266047849884cf017c133426580be0992134c05f04d10a460468290887b018421e414580ba05120a5c05d0295053602e814c80ef016c03b407d80b601f2055c0890155052602e8148828f01740a3407980b6) (ReplayFast.packedGroup 6 0x17042e18a490bba15042a98a35200648be397812d022a161c917856aa0ff25ec044808d01161d0c15583bb036141ce2a2856aa0070d6c4734fff8aa6170a7e2c383123a25e405e80bb015e022404680250116098c4bd87430bb2174ca2782ab142e298c53e853b076a142483f90730652400a4bdc089011606da47ad46106523e947ff81a31e65226605c8023028a3f141ad897b113223d439f83831239519632b8722a8c30224045905f1f62068c7a250618d720aaa7dac8530c813ece12990769e8f0224046808b1e8e41840d18fb2921f0aac05d946091eb25ec44c890f1f6a0e0c47a5461815e0bfa47ac3890e86022404688ed0e520e2c47a874b0d7a0aaca2782db12325146a0d87329f6b22644bd81231f6a51a4476544f8e86022404682f905554f7e047808b28a14d0e047808d2685449638f8320a10318ac3215065870623b27e2c89912f63ed41c088f49f6b0e0c4bd4f5b8112022c794cf291f69243e05c8023029a45c444c897b024641944b0890f06063d6c1c494669eb73d6c7e2946d28c13f16044808d06da3dd40cf8fd89eb702248408fe1033e3e22794cf291f8a067c7ad508181164202832c0b90046053444c897b017644941d5906526a602e4057822128d5419639483030246419447a838b28c941960118175289e51827dacfb520c94496011889912f6048c044808b27be4bec7c19124a8db008ca27d2fb289d44964769469071244929efc89912f64f7ca35c8ed02ea51829efc0b900460514091835b27bd5186044808b28c23ee29efd3df28d30c0ca33c72928cb0cc4399889f8ed2227aa31d1f90789518683581a31ea1517e2f9861ea8bb14f42675171811e022c2ac85c2936300c403592cb10e522664bd8023017205148b889b11132008c05c81450176022404583ab28b708240d848999132516610483c0936302240458743036d2266047808d01160c7c3a2871f0bb217343568381136226ec4e5847d226622648c554578112022c2e9820b03694496046808b20f644941b6915ea2e302240458161036125ee011897b11e6022404581b125f6022404581b70e8617642e6898313220c7c047808d0e3e1ab44ce847d22e125ee4bd944ea8a71b3c384544f8112022c7c1497b804602e40a28161029a02ec1ad83ab12f6514c0f7944e9f6b3ed40d18f489e5306640cd8f28a8a70224a298fcd28ab067c7b25453811641aaa28c5590bf21712a27d35313293e0e7ef907b033e3e0aa26c2cf046e0992a25cc3907e230c211fc23d047e1c8aa24d1c90bbe511e41888410c1951161178264a6b30f449ac47818582073c3c04f87893e12947c35443a33e1824862544183b60ddc0c6543f81e250f60ea80caa87703c4a1cc1d7019550de8b3844d22e950d627c8440a86703ac9875431808a01daa17d1c3223e193c8d6542d8c561cd2a15c6472853477c399541d80ba5072977c55925dd509e3158644a84b01349915423a82a032c045837ea8430fd41f989d69e57128424f8f2a8e271c4c1b0541b8dde4d7e3b2889a8e27506c185871328360754111821b0ba61cfc1bf808b03064bec9af4ffb9fe23fec0a990570d1640827fdcfd90d163feaa0fc6af0d66124a9afc3a30be61d2430e859509de4d7a389c1d50446086c2e9808d0be61d2430e92fd0e26507603085948e27075411194150be6165419ac4f90e910cb619687130669506e0ea83ab114e02d4111417b838a03fc0bd541985960eaaa0bd2cb0125505604682d10195504e16a8262a82317340db540f8e4250362f98590a817042c93754098eae1db2949c0552525205640a92c6a80f08ac9635405809a00baa01c6350e45500617b86bb01420aaa9ffc1d9020a05329fec4f708814f6e27893daa7f7076c1bb82d107554fe613f8378a7ef0a9419053f58bb202a40dc53f381560aaa9ebc2170b9e4f5a9f8cb75070a340a9f7c6290c854fb62a1856aa7d72164426529f8c524a7a9f4c5d30c3d4f9e0ab8f02a7cb173c3a253e38b9e15ca9f0c5590b7d4f7e1c483c0a4d7154c93553dd8d621d129edc3d908794f66282919aa7af189430f83c5265a0f02209c84910cd1026204801b08254f561af873ea7a70d6c39f53d18b92154c2ba53cf9036213c32087150ad14f362a98578a7970d6c19153c9830e06da9e3c5510aed4f162968624a78704f41a353c1851a0dfa9dcc5cb091616f29dbc5cd25dd4eb6420860aa5df061c2df52df8a7e1cca533c89d0e65296e44a873293872104421881b112e15ac3888732933315a41f281b909a6079427f86129227154c2de46998e1e1cca349c6bd0e9116ae2e3874486e30dc43a28699106a21a49db43718d260dc452d85d312260dc452d83850b56270a349c699106a21a41b88a5b0d7a1a4c53392df0ba6244c1c283831332270a96fc699106a21a435e869314ce3dce35a8744949b17449774693810e02143494a2585e64b7a408c6db019507fe10781ff01951a6634c837114b6204445bc6b90e8921b644b91cc8d370b64373469986e2296c408886d149a17bc34c85c10e9a1d2416c8a2503b60b641b88a5b116e01fc0438081010a1b7c06587450d363dcc07493a70c411a661b88a5b0bde1a628f5c6e7147f0b643a64a258dce281e277861c8d331d343a482d909ea1b9c34c874490db0dc452d88110106021c3ff85a70b52))) (q (ReplayFast.packedGroup 6 0x1e248cc7250e5229149a988a50be60b6448c8cb319ce358464686e3075226844cf80cb1a1e07fc67ac09d2739339e52287290e4a4d4c45289190be632cc67382d907420e9467a897512e6328437180cb070a2dac04e81ff0371339e2e98d0f07422dac1c28ca09967266c1cc8c8c923329149a9872906c60e0c48c85d316d60e6c6874919a4020e0452293530e522464661839b1b1124663948a4526a60e0441d8dab0706246445282d90be61c94388870f19ce219c40e861f03aa273c4508cb2939f1874a0e91d69233273c91e8918996732cc1cd8d789b5733441cd8d9699cf229435e85f319ce36ac4cd9003216945762e883ab019608642948620a1d703cc30f50b599ea1b7467c4da389ea1a7c1f08494948b1c9c3948cdd148a39bc2f7874d13360e848758da2948b1c94393872919ba42d46d18a45074243ae1c08d489d0307fc5344a458e4e1c443948725216a368c73e8cdd0e9a1d2c2fb85f50d7a1b9436e83811a920c447408599148a290c1bc837b04fe05cc8758e1f23b2478489cc869106943ae065852901421aec9cf920aa16b337473e839b133617dc3a586e50bea291452180cb04324ac26d5cce726a6229416c86bd139a36e44e78ca10dc61b741d480cb1b7a1a3c23e84751b12174429480a10d76133a673c8a50d7a4d4c673839b1b7236ac36e937f216a36f2673c8a50d7a33d467386dd26fe33e485ac4750d1d40be02e805b042e05a2816c05f04ca0094065501f912a213c3205011860605d49184fa58da61d227c1c5510e453d9e237930b08e53cde2aa840c9dfb0fcc539c62b0c8129a62e98620933b0d4492c499b87361d324c6c3f10c8126260ea941493070fcc9e7496990f61bc24a7c7430365252e409885492870c3c190493f8d7e18c434749258d7602a415548f3802e4bb223dc08f011a4ca2195c7970e7e51bc33f80bb004a098ca378797065625d44a3847914dd0caea378797011e0224046847b065623cc35a86ad05560ab4355862705b6090435e86ef1162190a479c93f017a02ec4a186e70d7e45fa195c96928de1e5c05e80bb011e0234195912722e61ccc44a884f11e61b9c534868b22fd23ce0478089011a1ad435682ad0c4e0904321432b81760094131946f0f2e02f423c832b11e61b9a195c0bb004a098c23c832b22fd23ce1958089011a1ad415582ad05b6090437793ef1163212443e432b811e023435e86bf065625c223dc0bb004a098c3cb8a7312f2252c23cc25322110cae35a86aa80ff249403f8241129e023c046832b133a1ad435586ad0d7a189c319864313362134396825310b2194a195c92500fe090447988c9129e1e5c44c8089011a18ac321885710a61f1444d8479093a1aec15582db04ee09f4128824f00ca0cac80f8f37258e4b0c439432b929e1e5c1958733290511e604788990f2e253c47988c9017600941318925015e005403a8479004e260c23e89911f4a262420883f5205a4f7c096898c88f340bc8828efd22ba44e40aa90b480ff23cc46488b1129e1e5c44c80bb015e023c044807f002a0234012808b055a1d0c35d86b504c6249403a8983133a11e418e87210b86264423e910504de3bf223cd0eb21ba3d9c8088edf08f611e4128824f025204940678031251123ce3cb80890116516c7c188f2a9071cfc4d4548187ca15daa2dc0890116516aa3fc217078140f608a93ec9e7b1b9c3a44f39a07a3cf424f8f38a07b1284251903ca8fb1bdc29e547b804a098aa3cc721063d05ae10b816aa8ef085c1e254758a4218929a1c6b1268551ce1fa8640a8e30fd4a36c885269320842b4507f90422212832c47d23913e1e2ec84ce9eb70fd42b44f35912a4732799c8950e713c9e31986dd0d5d298e35e890187121d2a3cbc89906ba298c3cb890120fe4192790c6bd0e9524067908f270176009413183bb076a0b6c83f8f350d761ad41c18729011e02240458901122a1ccc31588951136213c3b286410de212947c383671e653cd6394808f0112023415682410e66225442788f50c86420431393489e4f02ec012826307760ed4a3789750112022c0d8891911eb3c9c7ad836d11e93c86044808d05560a9c3a186b5048225ec790872920c93c863998895109e42041c189148f2f0d74531894f0e52296c44c835d14c6253c83f88f30e5202ec044808d004a022c4278263124a1ccc44d87c30eca1e5c120946d05560b6c1da83bb04ee3d6c47a83291e4206640cf8f34a8df022404682f920c151b635a908113391e5e83f88f3011e022404682a7055a0b6c1da83bb05f21ad479388f5134226743cb868b0ddd51ae3a182aaa823022404585d7036d48f6044808b24793d26044808b28213d1e2e38f469077173c92747858d9220ec3c24f239f76066c7914f339e663d141948f4891eb022404588f51eb525a6394872512d151860968fbf822a3eaa776c26f04da3bb27abc72106413d1e047808b0bde1702793c08d1e8e3c9c0cd819f1f7d3c9e7a38089011a3c9c0cc8f56a89f05d47d9523d8ba608440da51718bba1d32801c47d0d1d3ffe23e85a29f4f177c8294fa5811e022c2e48ffe9e433e94790819b1f4d3f16397923c94c7226405c80af13523f1483f891d02ea295c80185c70b92298c51a835b11ce087408a81ed1f99400e4d488991f8a41fc48e817514ae25e4047808b22e2) (q (ReplayFast.packedGroup 6 0x1e62a66d4cd0e8909661138258a9831be47884fed8e42165a459d4c1088a00840098fed0ba2173c20588b28ecf1d9c2b44feda9aa530422280c3016214dc25e88b380c2016c75e8fed08923f9a001c4e300a207342c188b301b209c415a877d25261dac0018068a983016c75e94d5088a530422494eb1fcd535603094d529b63fb2a68c06129a245ac22591749d9753bc76554f188924682a77c44b237953b606180b123421c0c90085388f6f0aec3db54eb8e8a53a606180b1097e52cc29c54e7897e1d12a72c1cb00191f462e8840a8f671ecc3e854e38dba1d2a788c0c101620bfa757cf1109463aba985c187261527f6a1083f113f9538620d8ef514755376224844b088a030c058805f2342466c886853d0e0653749cb54df80c2017c88954dd84e224eaa6dc44b1fe5536639994d78ec2224aa6ac05b1d79534e0f28168a9a3016c77f54cf8e3a164aa4ed49d1dd5533637f8686a99718a432054c985820032a63d19b28b6468aa62c445018602c48de94950a79530e03091aca97752843a254ad8baa493a834c0210026103a7a6cf4d20d2067c7af4f4d834606647a64eb7a976030c05f94b923561814222850b1d6e018422691932986172c1ac94ad0e89530e0108013081952eea5d94b91d6e018402e94c302a64112a61ceb7298301847f654bf82aa3eaa7e4c06100ba402c0a98fc8a95b1adca568a7b297b18ac80f8738a97752e42268eb7088a01840108013297652f42079192a97b030c030805d00b615448d5816927a2486aa5dc44d1d6e142c1ac88e50e72225444d884f10be238ca5e88df0da652eaa5ec7250c521954322826f117d52ee030805f0ce6189c32054b99d6e52de02d80611e1952d635d80a909a53adea5a83591d6e111434354b588963b2e02d8f1c9d6f111c225805b1d6e3c2275cc3cf09013ade0108013088a103c22294b3018602fc8d58ef51d4e18123c2c05f00b63ba40288f1f115a0b0c3c24ea78b921d12752cea71d723a940cd8eb69d4f3a9c754819f1d953a9e0d181991d4d52ce01080130d6e1032a4cd49912c552c6a04806a8fef003c00287f6a95b1adc3598a74a9530be41e254998a1625caa4bc129024a4a2286cc3570e7942f61ae873c86b3528ca5693d506b213fc06080bf0162018402e805b04464e6ca4b88bf123e24a4a53949f08e219ec80690d505fe251419490ad0dd642f43a390d8a92f4e6c05f93d50162088ca4c94ad00ba1ceca5888cf292e52a2a58c0c10162017433d867905fe52c4a538271204e055485654b18162030417f805f1196524ca5988e2a93352b49ea80c1017e02c402f805b1dd21cfc39d835d04463b6ca4b867b0cf20bfc779835329265264a58949ea95b4f541ac873f06ba0d4c05f80b10446017c02e805b296e3b147748edb295a52d2a5bc06100be112ca5b9113296b52d491a9492a357018402d8f1b089646aaa5bc06100ba112c8228155219552d646d850b11c552ce17190fca7370d4ca4150df87924e6a773c06100be016c77390df04e643eaa58ca6b05c627021acc73f06be0d62a57c26d04de3bca456c06100b63c7c3278f0c85d71ef41754359a9460d6439f94af00be0d4ca5888ad2232447c46d88cb017e02c4111805f214607bc45c88bf0186030494390fd05c6238c91993f50a6d22b645f80c10162524c138923505fe455c4569152a963230c030805f00ba016c7628f151dd20ca4a498f03115a1d1c33854af817e528ca55c0b10446017402d94ab1d8a3b6ca56c1511d7952ae05f80b104460174a55815502ae3eaaa55c05d295340340a98fcca94f017c02e805b1dd2406c0aa90a2a9470d7439f4ef580c201742a88592915b030c05892350cf214f21acc73f06ba017482991bb25aa02fc0588359044643540aa805f223a0304a5388be86b301848d5805f223a017482991bb1dea4b5439f80c100a20d64a5388ad123e04c409794a30e921cec9bb867908c2455449e919f056a036412b841f083a00dc94454a380c246ac77a94a3246a24a420d893ca94f09c48e0928722a952964b18a5904a624eaa49c8bf2926230a96ac05b1e353bd602f911d00ba01842ca89330e7e1d3477a94a50e761d2406080b104e24b548aa54a580ba01842ca83b512663c5e13891549deb1cec3a6874900ba01842ca873f00b63c5ca2d86f7272a19e45218ef5126628f41718253136e0d5c4ae54a3818602c429e91ba9d8705447614fc39f863ea60aa81571f513f0e7e181532011528606180b10a7a1adc29b5499a932094ca4fc93b03e6249aa4ec26d1ded526e2e68187036552664b181f312a13eb60aa81571f59525e4f588cf03e626aa85fc329217d5256030805f0da619c2a49c25311bd524625e8744a91f1d142eb85d908154dde06080b126ed45ce8b98edca91b17343a2548b80be01741d08311069943ce02f805b1e32446c13790f2a913237c467841b11ad521e45f8933025a247a872c27104de4392a42c271117d520e02f805d28fb0c241a453ad93064eb2a2dc0c3016251f21a5c05f00ba0e6c1a553298d461a943354007800e096a985c31106f54bb62e681b8a563010c0718076a463006c0108027005a482e8e58576a3c313e421e517f8c661aba8b9d0af04e2429285ac5b724dd400e93482629b570edc1bc4ce78ab632ce1f08722948b16e48f949a181c6) (ReplayFast.packedGroup 6 0x2fc00e81cd038a46ac767948b0bde49ba41ec7ef088a016c00685e71e2a111c78483e90fa23e4c26c80c1017e02c446188af0416408c30e938f1de61d1c76781c510791fbe222805b001a179c78a84471e120fa43e884d900be3ba406080bf01620ca4781861d0e8e1fbc9c78ecf0106408c0e2883d1de5408e222805b001a179c78a84471e120fa43e88a671d96402e06088aba9f61d1241ec05b1e3e038437587848fdf3e4c02d85e71e2a003402f8ee906523c0c1f48445088e3c243e8861d0be61d1c030820b291219cc83485078e3a15d21f4ca67001a179c765850d116603ec7c9805b1e2a13643f784471e12030c06080bf016201441108197107a0fa4781850720160c941d58363115602b494987a90afa160c96a817b240e061c76748ab80b6179c4558f14a017299c00685e71d96016c78a84471e1222cc07d8f9309b21fbc28380bf0162088441e850d00a21f54455c1cd2971143602f805b1dd2030415a82c31de64b5c78f450780b6143428380d514063ac408d88aa87d3016c05f80b10fde088441e805f1dd201441c482c10652072c81c87d50a1a141c1f48a02907b02040418eb103523b3a3f7c05f00b63ba402883bb076e3bcc78182b501c20ca40e587d511520d5445745e79f26299c00688b3088a179c3f7835b20451fbe00680b111663e4c2f38445018614dc08d94ba8ef7211c3f745e781f602fc058805b003a004c3038619283a3c6c0e684e30b061dec46b8799041620f448485e70b32063c767819f0b3e3ac478984b501553e4e02d8a67001a22cc22280bf0162053c0a88edb20163c242238f151e3a3e4c111861b0c3215eca0e8f1b0b060fcc50c4f93a0463e4c8f85023818602fc0588537294253d2805c05b1166054476d814f00be3ba45338445017e02c4010801320163c54811821d04460edc7818329291e40e6222805f00ba1d0c83494b30aea5264390834ca0471114010801323ba1032805d4e923e253a406180b10efb524429b42558072020407d81bf012a03443bb87730f261d643be82550265299e02d8a671dfd3e2ea7480c30162130429b8f4d8fa21d12533d4d1001a11248b384450042004ca74949108191dee0e6858302690036030916b001a52dc030877b229211147a688b3296e00cc533815301f6537c3e3cfcb0eda49f47c5440b8162008400980ab0816065c3e344af8042004c25791e727a2102a7c5d0690aca04727a6c061235a0034a5b80611e9a111406180b11f161bf47e4c6bb0a713e4e1ae94f29f1747c43bd844529423e2c1db8061088a030c05f80b10e8a47c429b85d9043a053c9cc80d900c2017c02e9045222646247c8c271056a53927c5c445018602c48f883e90a6d1dee3bd80c129f6530a7afd195089a46a23bdc0610ef646b41dd80c1250e11140308021002610347a6d193089a469a3bdc3bb07d3046c3a243e78396532208dc0bf016217648fd400da96e22cc030805f07d242cc84f8f8b21560034151811b053e425413780b1002602ac030844501861d1449685d30a6e24ec28190c882370a8c0308745098613141f3400d80c200cc7af80cf001a046c3bb809282370034030805d201603ec02f909f1f9200cc222878d0f26046c9c0856521764334834939507cf430422690c8801b01847af80cf00ba402c07d805f213e3f2401980bf003a065c7a6818d06c61dec85d81cb05820034137909505260f9a3bdc01d017e06341b1806128820f9e853805f00c2427c11582bb019e020422280510042004c96387cb0f9a1d643bd8873093a0f9c20690c09f1752dc1f4806100be427c1388fc900b601740b488be8f8f159408d43e987d23adca5b87c71166055c06b803314ce03ec0df927e9d6f181c75b4a6780c2017482243e987d201848d348158bae102a3e3c3e9296e22cc0ab80d7017e018402f805d003a065c0d1819914ce44448218f91211206fc0c683630f8e0a7c14a90ed225a49c411382bb10291f1e00e80bf031a0d8c02e80612086017c88891471f163f2c138800d0ed6461c3e39441280e44b2533c8b3032e52dc2268a67034601847c980b1002602ac35d80bf003a48fc0c74f8b80c2007415a82c1057644fca20912094cf06640cb80610162004c7a6908301561314455c4c70e8920b67e582b524e91de62c2882d14cd0fa6a5b88b302ae035c0198445018602fc0588061003a53e429b853d093a537c9a095070baa17642e584bd031e3d3445589050ef20fa47c58777012a3e543818f7704e223a27c5c15701ae00cc030805d00a21dbc0348fcb1f16411c38190229f171e4c07d8875049e1d623bcc0c1017e018402e8f8b2072420c04a80fb0ef21ddc8c087932701541e24e806126321c040ab80331f2a452c04a92cb1f954d0606180b1088a52849a08536a9f352dc45995092a0e055c02d8445018602c402e816911724fd42e994f8aa1352dc459815700ba016c9ce950902d222e2a84c8b3296e541c0d180611f25541e0cb815700c202c400980ab0982464c0588013015613042e8805d00b605a42bd83f311a53ade3048eb6812b068c04a5505810a08ac3ab409581a202523e8c0210026173c3e8550391361ccaa80c6dd0ce553fe2ea94fd8aa215e2a7dc6ff23e953e645b853893fb11144fe54f7a6be1bb2a7ad1e3043953ce37e8686a9b7226c39c54d5907a)))) (q (q (ReplayFast.packedGroup 6 0x50fe27a8708a83f10d48345083a10605baa0bc01f01820a42a03c6130a7f14fc39c53f18a7e184a9cbc73727d94e4e1f99226a0ff18a483f538f89fe1c229c3c5210c394e160e880caa6ef0fcca155341800223e2982c00113bd4bc639387dea5df08dc16782909fef3f347f986091fed4b5e06893848f03015c3c052d583ba4e3a860c0f121813d7e27f8f5e8efb1ad43be52cd8076025a952c0572a094a4ea7891aca4ff082c9f4527d859650fa917c543245d49d635b9304857b055c9664281857a0a02445c157111522260188888a35717348d547d189ae1f4220bc1dd082d49c62ec94b4a3f7173497749a181ca4bc243ac05510e921ce0678872915307744544043808626828f3c1dd270d46ae0c385c0a30f061c2df872106fd460627d82d30195451e284860aa27f0ddc1e14a69842229a2896c22f04c544861cc874aa2230e6c3a550ed90f61bba164c2c904d1433642787bea193005c015840f295a1032860c3bb044142ee1178266a16b4db49b250b38e3e19ba855d41f0d51429e378935f0e71001e06c8006a13f4a140354713876e1c4a84ac3bb0f214226185837a884b0f24212508382e2052a3fbc4f505a61a8c37340078fee001a834c5590bf2163a821c5f927c140e69f8838107062e22811c38107062e2a80fc3f5284d102e205945520d5402e2e785749f272c241fa8b129f1703d407886229ebf112c7af4f5181da0bfa7a6c29306fd3b2e78e94ef23593ade76e8eb31d8e1e3c75f4a6787ea0fcc61748b39cc60fd471c47b180621ec2457c647115722c437748a9821a42d241ec0e3272520b606a84dd0ec5205639183d70fdf18dc01747d587a24c723e8c3cb093e12023e3c65d23c11ec6067941700d11e2e08292aa8243103420884450aca01ac3c581208f5b1ae417f479181e2086c11182ff0f0b174c45b477d851a0aa2364c07d00f602dc00d843a8c231c9431485e7a03e1cca006c53b08d5000606180b100ba111400680010bce1124225903f209e53a43be8001001a22cc222805d0bce112481f805b0896413c7c58f3f0c2205a480681a302ae4e7445c4611888a179c02e844b209e112481f94e923e1179e02e805b1d8914362ec81b8896b0c2419044af835202aa08ec1350f2249f408e44198a8a15a220bc5b9031d0fa60d1829581a21eb212ac4c32631000e2b18722800322cc07d8a67001a111402f805d00b6000401984490896054c12a80031d9644648cd87d1052a05a480587c722a50a562228255001a000422584490006466c3e88ecb1166299c0608625052a22ac8a9429580be44640a9948480070954459800102a6003402e805b000605a414a83e9082e17cc46b441784aa22cc0008153001a016c02e800302d20a541f4861511521124222805f00a2106420b910d29da43149cb80d7037e20b220bc00d04aa22cc000815300b601740018169052a0fa422294e923dd102e0d181991ea10fa6222800d0892467ca748f4c852b17742c1941d11ad000e14a82550c32507430d88b30002054c0068449088a017c886919f29da000c9cb429584aa186c22294ea84ab22cc0008153001a299c12a82950bba160ca0e809511ad0a560068255088a000422488b302a6112c01980fb14ce02fc058805f00ba016c1ac88e502d20a5476591192336102c11083e9032e533495291528817017c88c83bb22a609c44a443e9817e02c401080130442046c40a429586b2111422480c3016214dca50874500be046c25e83b706aa44348c1832912ed0956222800d0002030c05883e90a6e14f412a94dd097a4c64006825500021114a6e844b0042004ca628a5929c2103a12ac445018602c41f48537093a003400088b302a6112c02f80510e722274423829529e2447c2578f8b236a3e7c26f83cf04aa184a14ac0c3016211141f4853d0dd222cc0008153001a112c224805f0e060a549cb910d298e3f2c15a84e50c9e1dac3f986c8852b00340008739113a211c22280c301620fa429b849d1166054c22580bf00be01447c584bd20d24f449278605052a105c2c18419223a3e7412a861087d30004006844b089211148cd83e91dea41a21f4c00d0002112c224919b088a030c05f82950b0646ec30293d120d10a56459800102a60034225805d00b628ec46b873902d222740f281f9908e184a099c5f30b2902561af8a46800322cc07d800d088a017402d8f9300023b6c0b481bf0266136420c84df1e2a235c09a8f131dea1e4425788d30eea3c241f7803f11a2025425a8eb082673e4c02d88b300ba00040b488a91db6017c7748a67001a111409983291e060a540fc8f1c852b016c02e81691db600342228f15088e3adc78488db0fa218920fcc1bf00be016c77480fb018602c402893951de60ad406e80ad25261ec42c192d503f214f4a2d86e90f0907e606080bf0162016c30381f9032e06649c78ece826722a40df805b00be3ba407d844500a221d43c881330faa037c06880dd1e2a3ac47798f8b1e120f2401f9505052a3bba099c05f00b63ba415a82c105863bcc7818f1f076a4ddca608eca80033e4c533800d1166111402d85e71d963c5422384d91e1214341f487d10fde22bc00081cb107a3c0a000c0fb00b6014409987d50f220204043800124fa3ac478984bb081522be02d80c101c222ac779483d907a0fa402d85e71e2a) (q (ReplayFast.packedGroup 6 0x4b4818568d874249b2b45c3e50c2159fe1fa967ead1317cc7d2420f8be6083c9a9568787324d4ab14c2110ba6189293fd6290831083e2e9873f24fe187c1078712ad0b174c3a2568390b61942b40c3a502fe0deab3fc3f31ba159de1fa9676acfb0e8cb3dc6db0e9559e62a195dcacef0fcc6e356758a8a15247255673874655f41bc56718a52145c0655139a2724762b37c2f5078959b634791390b4d59ae39187ef8c6a1fbab34c18706f5599e2ee874eaccb10042bc5663ac92190a804c12d20115986393872919a9589633b9624acbf177423a85a2acbb1af4338565b8ab6500ab2cc7292855595e31587292aa229b2b2ad4c70831594e3698fa50e0e4cb43825651905e5672b27d6390e715936536964b848258eab24c85329b5591e9958cc0ac8b090453656438c021d22b20c30b2b9d53e6a7c960cac7758ec39c563f8d7a1a42b1ec6d90c0958ee8ef9080ac732254b1bc84f25824202b1ac825112558ce31592c10e6958c6af29426ac5f1b6c17a962daae2032a80fd4c7203d557e2a4955f0b4958ae42b87c5238d58a6a639426a77f4efc25347a58f4a2132b13c47d0ffd589621a867091570b8c4559080ac47298c3775543aa8616a2b10c8310b49587e3a6961dabfa1812b0dc4f70e9158660b981b2900f201c42a56178c52221aa23d447239158562eb94fcac270b8c377561184820c72b07c153204d58363158690ac1704b4033815d0c2658263d1884aa19b4204866827cac0f22c437853ad8a164eb20fcc88303e607e2b02c5452a95580e07581b8ac0318c439686bf2bff094c32955fd8e9657ee27d874c9e7b181479e55f982c206caafbc84f14e5557eaaf8586886318042188594abeb13cc30254eb89ea32cc24d45158a2a53aa3ffc7ff2be744e434755f188621b9aaf7c3a30e960b4c9d555e9abd215b2ac7c1870b9a563aaf6c3d7081957ae2ef860caac71524ab155e9903e214c53955638bbe558c96455e78c56190c96495e5905e2132af1d36d088557861fa84192bbf531c32355dd87ea553aaedc25321f9576616b900292cf1c9c4b355d7818e14da3b3c5430ecd575620d91acaba71af4ad355d185c6429aae7c361063d57360848148ab9756f430555c981e6088c063853a8fbf1f7c43e86ecab8f156c21683e2ab8b4d7c3785321a642168aae1c4f3092d57062ad8722ab7f0c2c1ae831ea4930fbc2819249083156f64238882ab7714242818ddcab73012c0db55b78a92177c3fa55b58bba549aad9c3e5083121e642c8878ab6308bc33755af89e61252ad6c3ef244d56ae36c851d0e0956a611487590f964b1aad3c5dd0e915696ac485a28e6f1ca439b55a38bba3e92ad0c17303611cde39b84188eb71ea43ad559f87de1062acec5450b4947ee2fc91fa8ecf1d9c39c559b8e521c9464e5599a9ae4972666c7290e4a3332acbce8b0a8a3972a2ec089011e02bc05e945c919f00044674609a37a435c30491c0ab2b0c5c1bc525f81e6497aac9c4972a7313cca9c55918c621afc348558faafe0decac6c1d50365562e1bd837d011a0c5aac4c5dd296d561e045808d06f9561605b8604862f0c5c18c802eab07081c0dc80e302d1325e3948727192d06d611181b4ab030e641e0557f836606dc0728222aaef142423e957689a7134c268557d85a61d2aabdc7270e52335aabcc0c90c0955de2ef9321239155d623e8e38aae7175c2bd5571841a0f0aab7c66f0cda55b627c843aaad705cc2d4556986220e841bd556786220e841bc55658ad2207443e53f1a7e21ccaab1c83310521fd224cc3d3093155862a8858eaabf20a4419555d828a165aaadc6b726755566281860aaaaf0f942bc53bb8d724eeaaaac6bd05b61c22aa9d42914e555461208734aa9f4d24539554d8a86552e1f98efd26934d2442a55498a8639c292fc5d924bd48de1fa9236aa8f098c339553d89d254f2aa2c04d081d550e0b9954184fe0dfaa9fc3f5279d54f62938496aa77219c42493eeaa7313d43a4551daa3a2152a9bc70b0ce218dc95f5535874a1d32a99c859112554c631487250e6954be44a925c8b7716ec391552d90461e8c0af552b825a208c3d18158aa5310d42c7524b8a46492aa93c7490d7a1a3a255c4ab129629caa92c6bd0e11461e2e6918699670f7c65955238c4e1c8aa90c0490155547e07480aaaa3b20842b7551b8cee19c2a8cc3e10c7950fe274943eaa2f15840c585beaa2b0fd4308551387421d32a88c6750cd5543e1ec84f1092946268c69189088e460aa86c469008e11c2a85c37f06f2076c0c7550581665412a84c4e90a79134e24d84e909a5541e0f78a94a5bf4b7c3065505831e02dc015849aa9f717542038578a9f3219c4248a72a9eb00044fb49ab800226aaa79c00113dd53c61638290a9df266439c54ed90d249e2a75c525019553a62ad802ea9cb13fc93854e183f6032aa6fc3a10ea126662ec8895113a206c4238998a9bb289438454d189fe1bb2a66c6310e4a5362a64c56d298f208442a54c582ea1ffa9d8c725276224faa61c55d005d530638e858ea9770764082818ea97303cc29e54b787321d32a5ac18f06f5339e673849aa967219443d86eca93303d417f549183de2fbaa47c02f063252262ae8722a46f15143ff92370ad152162ae81430b2d516e9e78894a86f50dc77f483f905e20faa2ac1152575) (ReplayFast.packedGroup 6 0xae43a587490bba17bc2fb8ce50a9216142c385a50b46137c1e7812b0c961b2c43887e90ff61e1c21180cd088a14e2325c8250b0a25c44b6925b0c9632c43b091d706d20e8c64552bdae925d949728ac1257a0d7c67d56358dca1d2a95ed749257a327cbb797530bba4d4c66d85ef19ca1524b1a8cf90e4e13fc60082e32b8b57143995635a6a6336c296926d196233cc92d963524b95d4e95e8c9f140e5d4abb7d2bd193e281cbb79753aea6187abb9c2d925fa1b9c21a8594aedf4af464f976f12e225b42fb80cb07465dc2acfc8951036567cbb9861eab3f171c2e78ce52b3e333abb9c97112da17dc9d4967d2ee30e04645576f95824b94ba4853319f213fc1af8cfb2ec7574460052bda57a4b92ba6c24104fe0a9a972d7491582281c4b8896d2e9a5db49728cb10a365d8c1e0576da6a622941cf839d09de032c07a83c4aed74e443a752e595821cfc66d8445140e5d34ac08c8b2e9225c44b692e519e6106cbb5976308820ef48d687030d095dae50385f50c3e5da62e9976787062da2972d2e52ec65d962fa973aa5cb1d2c3a683bd0dca17dc9725763873e5d0c0779082ae9b5d245038c9f2e9a42dc8bd8703076244eabb0d65324d95d3639f8cfb193e281cba6887d112e1ccc3938cdb28be5d4e2e9975aae9b327cba484ff19f25d4c3785749940e1894560974d06b65d244528a0712e225b41e0839f078a188c84185f501da5d1abacc14d2e9f0c3c18f5749ae924f5467d5749ae924d4c66d8a070c4a188c2e385cf0ba617442ee8ce5199e2da466085492e9e206c41884190ad616942d18199093e4342ba7c72714b55d2650387470c4558860ea82d90c3a4ab607992ac940f281cba48b68940f58843a6874905b25d3c4b8896d140e07faba9c2e318015d26b10874d03aa1d2416c97492e9e25c44b697531582085450380caaea7065c0a7975304355d26b1097490e9958864b8896d0bea5884bac8c9f04325d1ab10d76119f617cc66d85ef19ca15242fa85dd12e225b4b108c9f2ec622541c2883116d207fc2d2838102e6322c1d1828506f95d8e8ea8cdaac435d8467d85f319b617bc67285490bea17dc2ee897112da086410883b701962da4bae91d5191622540ba9620aec31cfcbac975f86ba327abaec74b05a659cc1be810b031d5d66bac975b870a2da2bacc5f512e225b4baa81feaeaf09043235755870257bc645575381e61872ba8c2192e85204636c8810ae9f185c3a697492e9b174c5b4974b870a327aba4c21116d20e641c18c8aae8f5d0c3a5874d07825d161df943b859a50eaba1c39f073a032aba0c39d0e960b34957573f84320f0ab9ec5ef0c415cee2778748ae7307bc30657379fbe3bfc0a99030ae6b011c03d41b5811602240da44d18112023c26857338116023c2e15293a5263c72b98c143299d5cbe8bc858322d55cb61899488a8070c5c01781830aba500ab95c21127395ca627485368daf1b3436b8290ae4f074493757258162030c29b5723805e060cac557218ab60f8aa01c13b021d4f8687a8f1d04de447a7e1c2ad055e0bcc1484ed78612500a761c5ed27c13aee7e18ed71d863aeab8fc6cd0d5106d605780b903695c4e0479712ae3b078c1bd571b830606dab63c1852d8d5c662ac8722abaf02ccaeb571783b2051ab68c30f2da15c561db9088ad2b07640828144a29b14dc384511d83b649ba78bcf1b1e2e4472738ce712d2a3a0a88ad1151e2609c48a6571387a600baa5fd70b1f9a52fc75e5711989a094c72b570f81f604d2b86c2f9055d5c2e9818ec502ae4032981c15102a63b6a842d0c5221a3c248a28fe726064212b84c1bd05d95c1e17c82a907865c161688290ae070f7c24954e980ba077c08494e902995c0677f913b04e2441ab7fc4f708795bf61848344ad9b17342b081852cea56bc2e156758b9a5b342df8495030a484aaa4d6752a923952b7dc1810b7d5be6a1f8496ade31c34b788706a1f343e47f056f7862a0c7ab7ac3130e45439618a8722a1bb00cc0354ef187a20c5276fcef11dbe439486e56f382121c8a18ac30d061e00ba189c31306295b862ac96cc9de35b8477856f189de14da18ac315005d5bbe2768536a1f743ec2c19014addb000449456eb85ae0992b74c1f32dcf140c30956e586460c841848360adc7250c190830d005d5b86139826d1dc95b7e0c081fb03655b76780913d04e24422b6dc55d062a1c8ab6cc5d7239615d2b6bc1b9036e07ec9374f8781523e1a87cd03502a63c0a778d0f921ca3bc2b6ac5431a85538605b80c70445081e10394e0ada717649c456d1a4de06c2b67cf1d11123e7ab66c5cd0b795b2e11181b0ad93041c2c956c38a065b0a67ac1ff19ea032ab63c5610b7d5b1616682fead870fbc8cd56c1813a0aaa999c39526655afe04e82f705555af6009802100b60184208846aad774edc8d596b98abe1252b5bc0130042016c030841108dd5ad62598744ad674ffc0b456b1885a11c2b57c59326a2163ab56cd6f192204b456e550d88e2543403a56ab993e2bac0968da0ad5318ac4c656a78d0e45eab51c27f2d455a960c385c2ac6358c48ec56a388ea1a5237ac61d0dea1d22b50c61d0c4a17d40ff569f87a210fab4ec51f0a66508ab4dc62b0d1d5a661cc8378ad2f14b4238569588fa3882a2dd45b0e715a4e2a285431cdd5a462a18c56ad1f))) (q (ReplayFast.packedGroup 6 0x3b9e427886527de297e52f960c943b02c4030805b002611acb5e83e529f21d1413f85d727e5280e172800113d64eec29182e514061ae42368a590c521c9405880130c221cd41fa8241143a1d14b8685d70155297e120827f0551292e2368a590e4a296c00089eb08da296417280b10026219452f86b905f2205c93a86bd0d9e280c52e86310d221a3c13f847d05520aac52593170b9a02aa52fc46d14b21c94399889b10be26f41728a5f0d7a1b3c52e86310ca6236ca524a5f85ca1ae42368a590e4a1ccc44987d711361f0c4de870705b6236c4b194a5238e0904480832f14770c0419048dba9160e044c948178d720be438347fb825a4072236c2e5000227ac1a4c67729290b963fd82e50e762982172c34912c600044f587fb14be3bb435e806100b61ca4399915911361d9437786ed05c613fc4de846d06b60f9446d942b05ca14421a4ca5f1dda1af402f805d27360c24530881706911fee51d8eed0d7a297c00089eb0cf229843fd933112c5205e1a792cd13791fee52f8a3b000227ac33c8a611dda1af43948733112a226c42787650dde0b8c4de915906b6236c17291210a230b6c120826d1dcd0b9652f8eed0d7a1ca4399889b0eca1bb437782e5112a21940008a3b0c9222d426c93470792108c3fd88170dba144452e849f2d354d1e16f82e50e521ccc44987d7112a213ca1586410486091413687170c5a20ac199515994be3bb435e873311361d9437782db112a213c51d805f00b63b7c1209121a1021b7452e4a3b94b228ec5308eed018603049cd89630e5a52941ac85dd0e9a0e2437386bd016218a4329885b10c2213c3b493ef065e09041808303063a264c1ae82ff0ef928ee52f8a591dda1af4392873311361d9451d9613137928ee52f8a590e4a3bb439988930fae226c3b2885f0d7a4b944b194a50ca61c5c197838914760efc16d86ee94773bb452c87250e66226c42f86bd112a4b94a52865311261f5c4b18717065e0ccc38a883114760d6c46d4a3b8712258c0968a3b0e9a17742fc8a4b0b4a05cc844836713253bb6a4b91591dda2964392873311261f5c8888963294a240419783032242264a38cc6b50e313bb652f805f00c2456445a805b00a219cc88886270e3e18cc4b1874b14ba1ca41c483990e661cd4aa98993282e225444d88930482091418187650fae0c74197888728ce0edc1da826d04a209bc77683cd02023b5485386ef254a06fc06f9346a2b3017c03091590ce2297c00089eb0cf22984a3a935f12c5525e53095a706b1456652f89bd14b202c406082ff05c6017c87e82e300c245243279158a8eb297c4de82e30162030417f873100be0c94a3a8a5d292e529433f90fea92f018402f86330ce551d639489bd000227acae884ff00c2016ca0dd553279b0f94235535fa6be522c888938793260e044de535f8d7a4cc696689bd25cb0d3c1a552cd8e720b8ca0d52bd8cd25baa92dc351063d494e2e8938684b7054412d508b8d625c7a761c0a92da528fe2e89474940f1734b52497181a64b324b6c5c71d8525ae2e696c690e317249e6412180660482415c055292d0ade0e082b68fd3077c84544cd85264cc2265c4cd0e86132a12dc1bf2e1d01a6226803700d50016034800504b5192e02292528a530bdc17880ca8a2f171cb9e44518a2e114495e8a0712e225b431286230b8e173c2e985dd0be617dc2fa8ce5199e2da466d80cb0a9204542b58819105e16940ba8c8b2e960e6417b83c28a2f114450380c508ee17bc28b87470c4a174cbae97691915145e2288a070e960e8c64597690c49114628b8c9f2eaa114223bca3f0e9111462288cc112da25c4b3885f70a2e327c23b874c8a2f4af42288cc10a4232c43258cdb0a52145c0a7897112da5d0c3a5874d0bee032c3728cf30882300403e841b00ce3c32325c45119821744503945e88a313fc95e814f12e25d9422893530be6229416c87e91962192c67c86e7105633ec39f873b0cba16542c7855d255520ae45286bd0dda21ec43e881b112e1ccc41d87111142333a325c9712eca1144452935312da14ccba1882b102111de1d2977088a35d9466d84770a5a32c422886f70da633cc22095d488ef11dc67c84ff0d7a25ac3258cfb10e233cca7b925c90e31b94438496baeca127495e814f0a7202cc077814b12d525be376935f23a925ae50394bf257921c6bb2897112da14bc8eb85f70e9a5d0c415c3a52ee2327a3f4c52f0a5a4d4c2f997728c9714b4bb292650e7e11dc37397552ebd114623b88a519b6281c95e864b19f61c9c22885f70c3e171c2e785d319ca333ca2a8b6888a332c450392bd2eca229466d864b19f61c9c27f814f02961fa43a7926d0bba17bc679844119ca106c2a490cb208a16140aa882b100a11423f4c5332eca281c4b8896d2e86327cacf91d48c971d2430a93190e7511debb2864b0e961d242fb8871257a053c45287490bee052cbb2849d140e1fa423b487192e225b429791d72e865d5464f47e98c92336c65885390882106c07790cb1e1a055482244778e924af40a788a50bee052c24e97650bde125c672897112da1d2c9968cdb12de25ac6799265196214e460080cd01de019c91c8f1f1de63c4c09582b908ee1e1c3f486ca8c9733e44528cdb2eca127427f92bd12de25ac67d87270e66225444d889310621d9441286ed0de2) (q (ReplayFast.packedGroup 6 0x2cbab25c2d520054f661ef85b509353cd679a9259157d3cd646e93d916561b741c784750c661aa4b258ae70e921d143a585dd0b5e0e645908ad31e6a5e3641883830b462a442a285d71619592e1c0828d15a54f669ec8abf2c964d729ecc62b27b2214c321824106454f663949502a4d30e641df48dd8d761f7446e93d924d2499459752699606237458683f524d21d9c58b5313a79e296a934d313086a5e3459586330dba49a43a5578da6262c0c46e8b0d07ea1d0c539884d10c65e443a4874d0b2e5e340ef802b0c6a57041a08144af2317742fc978f8f4a2c82934c435067f1c8c3399269067d5e363448b030d7a1b8cb4d849508fa2c842fc85bcaa4f18ac23e8a730f4a21342ee88632a4d4f665818b0d07ea2cb457c853508124f62989c5411606237458683f50d6a553c59548dda626237402887210e8615ec190804d0492472aaa8c6dd0cd54c4e3a18574a44700649894a458d0e467219fc2d5067e098a3eec8dd00a2291438e922307ca1f74bb087430d6e2c0c1fa857916191f7691183e5148a1c7433b8af907e20fcc58187dd1619488e5228633165629cc429889b246a1ce45974edf85aa0ce48014a459f4a237402886b92ec219d433b8b2f1dbe2c0c52290e92aa22caa522c05111ba1ae4bb086771dbe19d49368fa503c61b4c51287092dde228c05a80e92f1a2cac8759331051a0a2c5698a4507022b9a522c6b92ec219dc3698fa5222252a4b869547049629141ec920f0636488c017578d96062cbcaa8caf907e252f276fc05111ba1ae4bb08aa90cea2cbc33b926d1f4a078c369978d165618acbc78a250e1214ac065807d2e860b541d38abf06c21ca4aa88edeaf1f1ae43698fa509da13cc9dd8f8715ce0e14548578d8d721b7487593311f4a49b424281e3282a289491d52b5849a4ad2bc5c30d06395e2628286f0af0f11348a2572dae5a00babc2c6672e615e0e1cd899b22220f041df943b89f650eab8ec6dd0e9157eeb038646a93b180c3a650e989f613cc1c750e383ba5c7282cc6dd0cd93b8e2ac970283ef094c0fb47b38f66527477147b38f6609c413790e88f67438c13990fe839307140e49058856709b4775424781b20acc114803504e60ba43d98246a8531d24996874aa3731c9c2ef9228a34b171c2e9818e8f4b151431583f50c8211f43d24fffa8523bf22ddc5491ffd105e2dd837e86fb1ad4146837d06f21c7c08584170d59422e319908aa22f175c2bc50eb8d9a0e3a7a2c1a303323d123c3c1c101be1e1a833d5fb0dcd0b4e169829094971cb41298a4a9f8f13ac2204fbdae861d327dcc5d50af53ec6875861c9ebb445c8d2864f23713d2e7a5819f03323d727a5cf4b0346419a792cfb11e49066e7988fb903363f327dbcfb703363f1a7d8cfb103363ef2bc0c1a3033e41b2a3dd47b01955dfe1388f70aefb09c480d4fa99f523bfabbdd02702aa3bcabbcc02708195dde33795d90cd501ae0df815500d55dd639886868fab1d1c339445588aa1f52bb9c0b3018e14e2bb7c10902995d5600b9754aedb07740c6576983c2052abb2cb0b2ebf38840968cc4aeab00ac206575388c618928f4d1e90c495d2e35a9684ae2f2f7c54981f317210b3e5b28b4d04a62f7a11bc237059e098a2a6d12d008a02d403a4105820a5c5a03bc0eb0445003e0a581490166005c03b400b89e20f6422140098012108c005800f0a995d26ba481f303de2a32ba4cae303da2e2a273c4e709ba182ab9ec05500ae0cca3e8c6ed0fa25a6ab09c6b905511e56199961300aa1e52b8fc5c70bde16fab70c2d704d15b4e0ef814aad8f0b6c37856a5a3ae188ab38c2170be65db431142eb81b20bac03655af8e3a16fc2e183e12b5d584e1978333039604d2aeac4f30925569e3908590ab3f14141f894f98dda22c432054f7893e1bb2a59c6330cd950fe8e585728da350fc36886a6a94b15742c95497869e4962a3ac34f26b9297e315885310d2297c3215467a9661a3aa0bc04d2e2550262fc96e0a7e70174ac58105005d001e15a8006a52b074404580f325294e6e9348266a5c703bc02d81e325c54e1e26f83cf08414d7e0e9816104394d1e3678706a6631b3c35452cd9036200a954c0d900d949d642385dd0c19456611181f32243018402e900d0b06432a86ac3b70e99427e06b88750066427a776c6330e313b7617f8ede94c3055486a4a5da44e264c3094a5980c201742ca895c943b03ec2a58586940705d496449eb8186030435a86b90dcd26f608080fb0ad525ce4b9850912ad07de181832e80d7035c0fb92a900d5264e1f284ff08d5258e224919c927709049f7490180c2017446dc5590bf2165a45ac15302a23b72236c3010ec10b96a04806c80a324ec172805114c2000491989ea80a311b452c8725140626f4399889b11261f0c3eb805105b6236c4b194a5238e292c1208a6d13250146028948b14064e1a028ca1d120211b452c8725140626f439988930fae258ca52889b10be000431486550ca6139444a87c3109e22d4028832f065a0c0418383052582191413c8277079200dc16e82e1105652c2525c30307160cba50ec2e508da29643928733112a1af435c8ee70d9e2972501c2e51496280c37b86bd05f21ae42368a59000227ac3148725017e02c43678a5d1dce216c32994a506960e6ca458355143a0f0ca0b89250439) (ReplayFast.packedGroup 6 0xe145b14355aa260d1e1c2838116f10d1637186e50e4e1ca41a28a51149e39b467285f326a60ea41a343458dc61b9435e87290e22263c1a285f310764d4c1aa896112be332464c839f2d0e5d448ae8621197613fc1f795650dd90d569a985f313360ea44dd89b9068f3ec40654345931e1c9c3948cd51b360c2439386e30e52335451b8a39133617dc37280cb04320e6c1a283550a520ef21a2c727147228dc3948cd5133617dc1cd8991068e0d140a38665002e00acbec49918e4e1ca41a78cd4931f1b9435e87270e521c3c1c0898f26a633546a183110e72225443293f90d21263e3938729131e33541d08d42931f1d1c30e87290d7a13fc376887b109e20ec4c783a11dfa33224c7cc85131e26441d492ad28bd338e39387250e52338a735c7270e4a1ca436e8ce399c63a1c73585f31336544c6d483811a9d607648c8e88a873023c2799438a407148490155f583ba57d2c0dc2f9077d6066be7844d1e19605e0f9860c9f931ae47e454f98c5253e29dfc47d277e16eaba2d7cb2e8a032ac0ac0f523f9604e35f86ecb023100c7dc580f8d6a1a9ac06c18306fe0a640d8580ba23e0ca482a580986425d5e1f297569eb7150c7ad58078d6a0a34356580584960c8292fc02f2396100488b44cf8162497c0799417099d3e1e35d8f86a87b0b64a1e580380b65b62c00c04b2e2551061bb944124de1734bea57ff816a098abfec3d108755fee20a846aaff30c6ca0257f78a725fcc90057f5846e4ae415656c5a92e4ae23e4c68b0f914a0e37c96c484bb097401a9282afaf0f44beb57f38a72174429e57f18d6a0aba3fec16300e904de09b87fd270d5fbe3328722afdb116c98e52a984e24aa2bf5c6fb0a795fa611f8290884f160c21357e789f2110a211c1df02990f2e26b83cb09050f3e1e78422afcb4db421e56f3820e5bca941d28300d950161eb9404afc707840a357e183aa1e42befc46700f95f7627a86a30fee125c2d988b6a7b313cc9ec57db84da1f22becc1092de910a632783c909ca10a2bebc4570f8d5f5604e81b8afa7032c40893612fa313b438457cfaf9e3c24225919aaf9f111c2248f14af9b4974a998feeadf709cc87a4fef8c5219527f2c4b70e893cbe2e696fa9e573cac7f24f2d9e5a3fbc2518f2e9e5b129424f8f2ca57b13e495e8669005a110abe5c5f526c15f2602684109363033c4d841398272043aa59c6cd29655f1e164823721155f161bf81db06f15ef61018622af77186c451577f8406187a759cf7b2efe3aca7b8c1dd0b62064275bcfdd22e63adc7b882712f793dc6bdd8f70af8303a426196eeaf7f5f04bdf50bfa01e42fc85257c38e3e0c6c186830f07c6013c01757c1af8207cc0f68b40af83309c0f58b4caf7f2aa454e81ef14fd3f767ee8ebf04e23f5abdecf7b0f1e40a2bddc78f20395ee6085818caf6f0e141c08b70af6b0d746b64f0b8896111c78557b381da01f2bd8c5d304164f12bd7c5090c255eb62a281150ad557ce04693448337102c0cd53358112023499a517fa3e21c32858c34f07360d1a831c0b9015e022404596caa0c3022404692f6a0bb11f4af985a2a057023c046917e9f831c7c3354fbb811202348304fafa16205548154f599f823d640cf90629e473c8c7d74f539ea641740cf8fbaaf57022404581b1017202bc1af82230ba625eabd4d69704413d560cf8f54af4f4c44195555186a61cf23c3c8010f0d4c46046808b26211ee631995508f6f1ee43db57a58ab217129d2c02b0abe4e94bb685bcab17562c1449594ab1700bc0c5958aa27f44fc15557a381ce02aabd0c5f90e915e7e1fa8a72af3b01b4965d2cb10e550c623a969a8f7b03aca1842ef81b209c47e582b50f7a0bba12ec22704de0972430c86106595e6e256894b0c8d21863b48860af2f0d9c2d2562d8a5258b2bcac2110c3d49ee93d8640a82b078ca0a44c189824e82034c0db00d15e3e3009360ae8b14ccba2578d81d21c32071c0e901c611c2ba2c2150c4959b623e966cabff19b433984350d0d57f635a86330d51569639695fea9ef5b841648706a0674424819832922c13cd60eb94b696430e64afe874d0e965d14ac04ae78d7e53dc49f48dd813a0aba3eec1e30c091b2e59086dd165618ac35e86cb2b4a2c343ee8b2d15523cd446e835d15ce0b8c377887b109e19041c283f51522478c5814b218e921774ad28b0d11ba2c84573874507022b4c7768b2b070a2a448f185cd2f1e2c0a590d7950d97569458686cb157e3cd446e8b2f06c247343a2889511365e5c3a587490732177456983831522478c2e68b0316421e94bc68b2b08ea0e3abcbc7650fba2cb446e86bd0dba1bbc595963f85b6297aad2c6cb157e3cd446e95a50aa25e5c5978361239a22549b9886515220e0c569830b07324eac14687230e9609fc59586272c7d5e66b6496aeab4b2c5c3658abf1e6a2374bcb8b2f06c247343a288951d4e4dcc2ea883116422a44581854907062b4c1cc94b72b4a0df423e8b2aaf2f23749b98a912f2a0e14573579586ba3cd2365cf350d9609041a9834f2dc95e4e3939396ac9319cc3f9c3390e951b2e5548f3506a60d3c5978ae72c761f7459682e30c92592432386430e1e1ccc44d87c30eca09f413b86ef0de2036c03482c309ba1dac3f986caaf2317149c5859684730b54939826304720c7279acf350e7e))))) (q (q (q (ReplayFast.packedGroup 6 0x628633b8eb8b13f1b741c7483fab3a20fcb9c589d83aa5272c4dc0eb0f056266189802f0c763e0abbcc0152ef15b9e5cf96e7175d625e2f9874d28be62560ea875ab12709c4533589196aa0b8c5f8588f850e1aaac46c71f0e3a050c087588b8c223582c44c0ef00e95bfeb7f94ceb10f187c0b081d330fd621603084711355620e8f997030b2562067d581631d791d8e25084d70ec561fe7d8821b0c3d5f7e07797deb0fb043c3f757cd8e4a5f32c3dc2ff054d61e67e79877916a403ac3ad7b9245a0632293c5270e1961ce2ac85f920864e2c2c855078e9a076c3ad4b2baa0e36c45f081eb165561c65968aed03de2a5ac37ca87170a07cc5d0583d9b4616f2bf5c6cf2f415f0639097e8866b180419a4107820e108a8ddc71f0e4208fc97782d30cd946ce8d991bb1f3a3c6c783c4a11361170e78385c28217042c0c947798e4e15242ef8778a77f177c28493beaf5703ccc1e442789c6109a9d2c35d2f55121e24393a4ad9b1c947f742b384e60aca9aac1d726a91b4635886d0aca700a4b664eb9aca649b226fc4df1d710f2e24f83caaebb03d4bf5413d8c0e04f2b86c6bb247d5c1e30a97c0a96719d4a5956658baa599282cc63320b1584e17c9612a6631ac4998524b8d725c32875c6b72495076635890ea832b07640ca44c181d213027e1c3a32eb9192e02d864a8fd31ae4b8342b78d723f0a06ec0dd056d1e2e3c587e8ad9b005cb6646f58e861bd2b29d4952ca555f61ce957cadbf1734b6f55358bfe54d2c36c3d107b615e2c35c0e5274112be07284aeabeb16e4afa58698ba21892be7c04b07a612ec20651a7af9e469c8c958678b9e1872c25c629309561969608646aa0f541c0f681f31725541ea838aeaa6270fd498954078a7e498234cd5591082210c42788970d3226321d8c3b1280d618e2ea9200922717e42e490692a1e244ac30c2db09fe1bc2403c807089d531e3148f5b298e51cac2fc5cd116d617635c9372b0b70e2cc215859822a3f32c2bc72f083618a412986548b6f1c84a5b85b724490d560968354abe31d34a94858f073a57c2c2ac20d0789614e39681f6b0a30e240fb584f8da6444295bd2b723a961362fe9360b09760ec9135849a59228760ce95ea8f5f150c393873325be2254449889d1036209442393ed244e161c50e860b007e06fc0a881198232037c3c687aeb08f01cc04e80f6b08b10142bb5831b0624eeac21c3031f89474e2e7984323a6051c084900ab0875dbc2ba56198a8a58642d25841886a5582bcac11524c55b1e2e9979482575b1c1e241278256049c944583f8c525692c1ec4ef287960eea638640b0330454bc951a7b032469ac1cc5ef0e913ebe7d885390c393bee7d78efaafd713bcbf558378bfe1d22c1ac0cb0bfa4d2a2fdc5fb1e5d60ce36e86b5071d60c68f787452f820abac17cee30e4560b638396dd289a1b3497746378c6618dc148582b81e2088ac14d0692f425f5c438582784a660960968332a137536c134901785aa1d2a772d09b202e0554772513988fa44e434758238d9e1a9ac10c62928e5607e4188841034a1832c0ec2412a615f669fc874caec30c0c44356a58bf215649dc566190fa2144ad255e98c521cac38d5565ae86527440854db8cbe5b82a25c5f5288f1b8c3a453f987820efca1d874a9de301847784f07831a064c0ee85bc9e0b3c1c2508f04a0773ce481d53c3a6da10ea9cbc2d52679299e533944aa6af1b3c88852c586b649023add30d0e99071e04182290eb6071a956c4e909254a4622d931aa2c301240db515d80a609c415a9290a24f02d41d550ab815e02e4110509987ea57a22f8c5f10c46424e2758594a1230d6c10b94a89dab1ae47534ed38bbe07b4a234ed1a6da10fa736c301258121be6508c9b10de324a245c48b268939ae33a97609c8339047358ed504de4262735c27304da3b4a720d0931da209c48484d9b808a01ea6a1c1e324d9338e35a828d0559335628486ec947346943a249cf8d6e476a4ddc6cf0e95264639982e3258925863668eec92731ae417c870c91431cbc9cb43bd8c66006c00c867304c608dc06490aa86db0c241a893c2827b04f445287270e5233543a5839b1b360e841c08d4286ab1ce40ac87a111390d0e8b0912706da41f209ecce30da66074735813d0e52338435e8343292e369a1a2c24b14d90d0ea6d87650dde0b8c630413d8dc61b943948345027a25844af9661195617cc9a984350b2a163c0ef93570aba475c5288144827b1af437286e30da60d141aa83bd0be64d4ca89813d0702346209ec3ad086a52142ca941d027a0d0c95588a126ae0bfc00a893900ea5c02450c0af0a5e3a041a343bd8d7a1b94371834506aa1c9c39c889b0eca1bbc1718c5686ab1c9c394835519aa28dc51c8d9b0736266c2fb80cb132208641e043558e4e1ca438885f310764d4c4508e4113360ea44dd89b91ae2475c4e78e810ba20d541de4e41a6a617cc4b0895f195632641cf97512d49294610a8622914333244cd8d8e86ab0fd49a985f30ad2207c528876512c2257c64c86ed2ea213fc31143458d7a1c9c3948711068a174c2e785d106aa0ef428286ed10f6206c72085f314a222846644e418e4e1c444508e4094a3544c4cd8a4f9a0e263e1c18b8c877b385c6c08cbb07364d4a1aac3450ba61c9c39483bd06aa17cc1c28bc8877b) (q (ReplayFast.packedGroup 6 0x132632490570e4a1ccc44d8765112a206c2ee84c9235e0142264c6e90182030c37385dd19aa177c4d789b92772154c4d9922707ca534426450578bba018402e8595136e018402e9056a35f01844d5805d0b2a26dc392873311361d9444a881b00b61bb427f846b0c3a0f942e792271365415e8d7858320ad45f61398ee8a1b726ac296805b0cf6621282dc5cf27893f060c38fc1278263245034fc18e421534147837e9e33154c8e84b218732561c5904f0b8e4e1ca44ae49639e163c644b191a88daf1b8c339464ba3f251f40b344598e3e1c8433795d91f810d0e921871f0e420d6c92c93cb248249142bb85750e8617542668343011a02bc05d889922fa400c195816d23ee19bc22c8782899b016c9054343a796490c39085770aea17541ad9241248a0c3c9e881932016192c9e9905b21b6505c36b87430e3e1a1c1a186a7099a1b7ca1e4343a41a0efc1498342a41b3d7c8be91f9077205c28bec3c530d60aaa7afc2d12f811b5ea54981b0dae084cbd58f0fadde1d2236bd4a930d61b5a325c35b24b2490403f864b205e4f5a325d2430e42192c2bb4f0b9ebe3c2c78746998d32344c2848d208d33140c2858d308c9745f41ad924124b201fc92193d327960904187871f0e42416c1f2804d1de2192c01083ff2cca1a6460d8d231a66140cbcd8091241a45d236bc2f90d7224e49dd82ab0dae1a0a906c53508c60be4a54981b0d720aacbd5982d067e1a0a34cc35b24824f2c82d925924861c84187807f009a192c1ff83e504821a64b2c8c7c8d3345f41ad92412796416c92c92430e420c3c03f804d0c96599477883e50482596463f942b0d321c9c2ee858f1905192e017864b241701740b6517da2fa0f949e5824106b6490492c93d31aba191c429889b239a321a8bed24322671c842bb50dbb08a5bdc1ff920aa0b70c349214879ac0221e4377504d8d7e62fc376504987525272823d5652e861d2a44fc38b03ee227c92e503ba41a50e43534f5394e6104e209969a9e47078c3a4419983323c8a7a1c08b270906667a981a303323d0a81bd0d31f361e3c7fa500f8b8e173c2b14f4f9f1e431c3c7904089e313c4771920e81bb46848d68447237901e602280dd045e01e44ce8d9a810f02040438f4e8b6b16d42799702826f160c09b4ffd88fa48da7d1c0d501be3d927a0c6b9260d3cee2e7857a80b30f2402c4f39ab825cb202cc05909ca4a823ccc4b12d6903763cc90bb133a037276bc5491b1d1e6606e899d0f3121d6393942c8f3308bc13192732c691e1e391854d8ac21532335d2e90ab6530a332c20b0ba606ca2a6c55f005d13762d785b903650f4e8be86eb22750ebe069803901f90c4e1ef8ed681bb0f4c0228075016a511407780dd075e0c4c947874a884f1c74c3e43d386264a3c0228075016a51141e7c65f0e950bb679c903b05da3cea1d7c66908d10c4e92c854c85db129482440dd88ca0372042c085010e44ca06ec46305da0374828846331a245da06ec2ed01ba0b5c896925931a2415206ec045045e037426e8313088a1164176842721760ebc22c8fc1063d0ebe85d8649045e098c158927309b2016497398d1201e413481b80870f0e0f3a189c22f07a60c4c1d7823704c642ec06495fd092a12ec25c82aa875f08bc02280dd81ba0eba189c3d3008a016c1179713011e1164b7582d70cca44b4b7a83130ac253ac994866a89bb3ff495c4427a08e63448b642ed85da435c973917a875f0ebc13242ed88b21114022805b1e820bb41928fa3289a03743328ff910ea1e6440091ad0c92023426e842707a61a8cb7a93d923813e8e22c8f4105da3e8c7fec99d24413e8e22c8f4105da3e8ca22866b01b9137626c84dc8cd75114022822f00b62674184807525fe02bc15583d72fde1aec8e5841081bb116402280dd0cd61d0c35d871d0c6a4baa7d1c4591e820bb402283af816a267403a42ed81be06fc02a822f046e4ae4131927305620b5c8ab91ad226e46448e184d9010a0ebc37582ec9e83118c8de44dd879e46d206ec4591f4619ac3198463064a50cc4ce925924424bfc94798d105564bbc1b190d71ffa4144823903720523d0426e8059010203727fecff90f1e3e7a7d1c3251ffa50cc4ce925921b64bfcc688fa30f1e416aa19c99d286563460b1833d0a99633ea4c80c91011621e2e385590e7e17b4c438590b19b18940eb861cb19718c435f905cac431d34b10861ea74313149d058c989220c5ac63d807051a1ad49e097c50e8a16cc31dd1d10e450a2e35a863b05161aa297bc28d25ed63160c597b98ac2043a8c0c08d23010dd60ed83752f71630e2258006b18302cc063853ca87b0efc1e28213287962fe24f868eb17b1c94aa953afa4ba4ebcac856ffadfe4822bffc05500ae407203cd7ff00f162ee5339168b173011c20858b78ab21642967c67d22f5067e0ef814481fb03f40cf92cea8771d2ca1d874ca8fb07541dc82cb28fa0eaa3aac1bd0ea94e1e9c381b0b16b06c40dc85cd223962cebdc810b017e172c2438314a70f4bb40ca480981ea14f226fc4df10124e1a9fcc99b07360d3c9fc58b187ea5474a3944d381521aec26958af8a9205d489c58ada1d21812c55c629131962a62f7874cb14f0fcca3658a583260644a5d810d0056031c21e8596b147058410f529783ba06424b8c5090de11d7e4b892970ebd) (ReplayFast.packedGroup 6 0x50aa112d5731e7608924c0c9df0e52132408d8241012a018402f8931145a0b8c4d794510e6a1af43138672920b0f94438411b8992046c04a8981070a24124c0c11b017e02c402e805b02d20884488cf5720150ebe3909244823702542648a6d06421c849228381130d025604a8911023629b4264899309920b8c1c0899e823724444ef83af012a0b6c08d8a6d140a19dc39484c9262629644c08381132d2606394889f23ca260252cc99309912816264805f00b61ecc4c9c3811245244608d89112f6224441d789df0236090439480510e662274423856500ba016c4c9816903ca184c27f96bc93271ae444a884f00a2018402d8523015211ac4cc83e50e2a1912488c24113be0ebc3948731012a046c0cb814f0002016c8e68895122201444c9942d2a7e29d450780a92d9e415c33f499384821324171942b2a7e0ec41f294e51259244652e811a875f02541d7864c91ff14ecb5e47ed81521dee35d82ae8c9b2704264835f14ca29ea1d7c9fd1dba025408d856513be053c4a486b90c9a19dc5388253075e478cb5e43af8d72017c291931908c2284c9b381ab07ea3db483883af1fa51936030805b0042004c238846f0a46104204ac0951dba046c4ef805d00b61fb40b4877b1292065c0a78001018202c402f805b0c9a1eb41a48a7126ce094c7b788891dd11fb604a8edd13be046c3bd894900c2017402d8a470b2a5ec40b480c300c201741a4890114e2486c3908321048223fc3f687c1238d23fe0f284c907660e241c589a50d721d140d590888ef7159439489fd03ca082c0288733113a211c30984ff26565af204ac0950236277c06080b105fe1936264806100be017402d816903ca082c028914921fa409c2c183290c1a1dec1d940958992018402f805d0c9a0254a678edd14f623fc53892e90ce61c8435e894906420904455905714ed23fe3268edd1e2e277a04ac095138119364ef872902361934521891111fe28f2488c9df0e52018402d86111326571247fc06100b6415c52095c509fe506a39bc3e52aa51936394806100ba016c2ca8a590bba017402d920d00a1046e4ef806100ba016c47f87290236281448485950bba24042f9890d00a21cdc4c99228823723fc4ef91cd112a150c77d872902363c44264806100be01748a490fd204e0ca419385832282221c8aa83850c4e19343a3867312213bee264811b140a23a4171891691ff046c4ef89c111fe0d7c77d8f17818202c402f894905fe576a77dca7b09922996171894891ff270447f835f14e123fe47f8679123628161c284c891ff1594030805b08e23ed429096b682373b7447f8f1713be3bec47f872900c2017402d90db0cee2814291846b07ca554c0b48a6502364f7286dc0bf0162018402e805b2f5205a247fcefb13821324030805b070a23fc1af852312364f343084fb5844a27f27cec6cd2a353c5e1a48a709df712742b2805d00b65af4296822502d13b9e12990a293bf277c264838511d53b761af89c093bf277c52ec05b00ba2966105816893bf277c4fec05b00ba05a24efc05103ca277c52c85dd06b225dc29f860c93bf27040f2805113be0d7c4bb49df80c2016c8ea8895113a206c42395eb12be4f4452e895a93a3184446f90572aa623824e6c81f0c523ed24e3c385117127064d584cd099249041c088c69373240452a49b787163bea4d7c2412a62288a4d5c05d00b65cda4a8d479222d249e8af805f0652441a288d42113fa277a264c9ab12a21324288867f124d1326264873e92a32544493c51109920304058805f00b6249c17f96dc92a326bc264867913a2520c4a887290e6a18ac82b89c6935f144426480c10162017c02d82411dba249a288c51113820d244d545118a2226bc26480c1017e48549ae83ab0e9526ce29187088a230904a988510935f26bc4a884c9290526be36789c70c621af426480b100be249c23c95a525061bcc2f3cee710b514462f389aa899326ac26489cd0a22179e91989d08a23144402889ab099227341a489c1018602fc05880130d72179c4d98ef526763a9c9b989b70c0a26bc4dc80ab2372177c30884a51f39179e4d584c9139a0d244e0925d112a206c030805b2a7e26bc291970d08d656cc4dc4511935613244e683491382016c296862921b62744392806108d60f942f344c9924e144406086e901620bfc26488cb80be016c78b45118a22274490589b70e4e1ccc4498825112a206c42784c9135646bc2f789b9119626cc805872130123cea465c5490e4e018402e805b24c6489c2c383e508d618640b49303119546be288920b0992030c05f80510c0a27444db87270e6622744239147135e225440d89ab00ba016c93591af241b534c96f520b8a22274426489ab00c2016c48089b9283a17cc0288ef513661ce444a889d1036211c20c89930c15144626483590a2226dc430c5f3283914464d592651382017c02e835306be254493388ca8993249c28889c10c52177426489d1283a26dc3a486bd0e9a0e241a9835f12a2232c09695a504a62182288c9ab099249944e844c98bba13244e09057138e1a4c288505780c2017c760c6332a01144649385dd0c56415c02f805d00b61c9c39a945104e609b428885831d8147de32790448993574c26451af936e02fc30380b10446232c02e805b13665c2c9f644c98bba132482bd41d136d))) (q (ReplayFast.packedGroup 6 0x19fc53d83250c92097c11696629327046c4e0809506b202fc02e805b297e0c6c48b80b10436174c0db8987a7ee1d124c0c359012a007c06080bf00ba016ca5f879112de017c44b827102a63f524b7c05d00b63bcc3efd60f1fb5046e00f80951382030405f805b0fbe3b8408d896f1de51f7e4c0801f012a270406080bf04e21f7c4b7d09512dd26061ac801f012a030405f805f294e43843c8811b21f925be48b80130f5a03047889287278a416c494c5d12d79245e1ac80bf012a52aa47cc05d00b652fa009c359012a02fc058805d00b6004c11194be80271eb404a8001018202fc058801d0026245c78892870f0a1e4447c86250ba24694055819a922f007c04a805b122e0d6400084c9017e02c477982e313e61e1410d88f903d63b6a48bc359003e225c0a98fdb003e017c1388fd4912f017c02e977d204d1f7e00f805f21ce09bc87e47ad86b2030404a87df017e1e443d68fcf00ba016cc3b47ad89920d640f9805103d61eb435c968513024d023efc7ad0d720d6400f80010992017c02d8897260e1c348f8917303d65a1447c47ad86b2007c00080c10162018402f805b05fe1f7c3d689f31fba225c48b917323e211c248bc05d00b605440ab8ec6919745cc0d18eb2912f0d6400f8095099202fc058805f00b6014411181f322e51eb6264801f05c6017c02d80c101620bfc3d647df8d6a1aec00f805f00b6030405882ff0f66090400084c90fbe0b8c4f98a752102214c44d873b14f647545218ef52d6d1f7e02d80c1003e02c417f805f0f5b3f741ac805d00b63bdc0a9902886b3007c04a84c901860304058805f00b600841ac87ad0fbe1ecc120829b0d721ad435d88e311c2125417188ab22a21a2c89147df8992007c04a88cf0fbe19ec47182e30cf2237c06080b106b21eb402f805b13d61ad447086bf115644041378ef886b31f7c04a88cf0992225c46b88cb00a20d642ef874511b217344e348cb812a270446787df112e235c00f84c900c2017c02e92652466232c78888e305c643ec1a994929197025446787df003e48cc78888cb012a233c3a291ef0ba2173cb5e4897a83a3bd42ee835923de4774b5e47df938202541b0948b118e0e04264476ba51a1dac954468f89b21082326c7210af10e2e81e88ea803f007c26489c100020e2c49e80950c9a0d84a4589928c9b19e4494425da0ae250200fc64d07160254000806100be017402d88970ce21af482b866f299e261c00f8471119e27cc4f294f30e4e50b482a911f1e3a514409680d904b9007e4c3806100ba017c44b864d0cde533c313871d20ae19c435e800100b613fc3ef899f003e1a3c4f28a4108de1bb41f295f710f51a3e27f896e803f025400080bf01620084009801f13e6290c53a891723aa448444a82230436219429096750d1e283c23e8a52933f1f7c8e0491783ca025426488e303e607ac02893e9122d1f7e27f806100be225c3388747112e19344c3894500c2017402f866f299e42cc1a68f0b0ce21af43ef498780c2017402f88970cde533c38e873b012a0004058805b13ee23945238471133e261c9aa94be930f1cec04a88e5017e02c402e805b20a6261c78d822314c1267e39d809511ca132405f80b1130e456402849878e76016c030800113ee11c4290900b2d6d225e1c5893c8c9b0e2c04a8001099202fc058806100ba016c32694950e7627b446f8a7108e2260427f8051044607ccb8586131086270c44b8a2323aa3bd451e464d927a19dcb76438b930e19344a496ed012a132405f80b1117e0e2c8f2821b11d228fc0f583590bba5074890893287175bb433d89450992025445f89c10c92030c0608021003e0d4c48f838b128218f437384950d7e0e04491830b0e461504536872d0c52017402d82410c864a7c426885910c6194cb06832704fe3fec764438b923e030405882ff012a132405f801d0026267c10d88e901564bdc491818d07560e2c794499f8d6a030c058974b0a764dccb5e49878c9a1cec4a4498180c2016cb4b464da4ba2274423864d130e26024cbc5dd2839261eb45806100b65bb44a2846b09fe14b4028949f0c25260604a88be915b017c02d88ad1dd125f6030805f00ba47dc80d464d800224a492e8895109e18a432083e50dd21cc4324806100b619fc237411b80be016c139826d1dd102564e083511382000404a811b06be27da112c2e3238d046e000809512aa132439887290c9a046c04a8225000219344aa87290e66225444d884f0f8625f416d80011252090414991c7210227b484589ee92fb000404a892900be016c9f0422580020254494864d12aa1ca4264873112fa046e3998895109e089400084c904821a0c84089ef12c2046a4bec6b900022554394805f00b61ecc1208733112a213c840934713dd193604a800113e625543948731029e132406080b100c2017c02d89290d0e0bfc17187b3229643fc77b95c50482136412980db21be50aa112ca6d02370e044be40958236090404a814f1382132406080b10042004c1af8981129228cc4fe9811044a0f944c382ff14f619347ed8647070a215c42787c510f609f437880db0241261e05f80b10d72261a4c0c11b048202544ef87291302265c3998895109e420451389af00c2017c7ce49978d7202fc05889fd130f4f949b982209303277c394811b048226044fe822507ca) (q (ReplayFast.packedGroup 6 0x13244aa8051239a226c42f8895109e030c05889f30a7a1a1c15989ef0d2609049f7905713d91a4e87985092676275a159c7290002018402f805b285a580415989ed2cba51422dfc0510002008426489550e52528435a86bb0d7253cc4eb868713e650b4284824121e50e2e00080210992255439480c30162017c02d85cf0e8a22dc35a86bb118e3f2434394f313ae554c315873504821ecc87982a30693127c2528f9685bb079496f85dd11be0c7a060d02f002502561c688cf0043030402888e1071a008404a91d5113a211c16e83490bae172445c88d9143a259a1a4c38d05ba025401080c100a2475444a881b0e4e238406180b100c2016c469922707ca11ac23784ff245246e42ee88d90e92172c4c042dd812a0084060805109920e348ea889d108e225440d88e105ba0d2429f895f12b617341c5453f80ba04b48188693112d0d2602880bf0162175c2e4821d121a07b4890926085bb475444e88471126209400983ad0bbe152493087f50f5e23ac2eb895a812b00842be84c9071a23840608051018602fc02e88e512ee04b404a8a550c0a3e9a04ac8e50b9217345198095123500860108a4705ba246c2df87ac85bb00845238ef51466240452a8545071a23940608051099225dc470874300be017402d85d914260b7440f881910361d9441787d71082270429f834914e2094c77288d10e5a177446148d18026168c305847d14ee26ec36783b5271d230e00994b70e9a61444d2453f942601444d78a7a85bb00845098a471dea28cc1fa82dc804313241c688e10042235c4618ef51202234c46c91cd112a206c20c853f0bb20fd4468453f917216fc493402191c2030400980c3017e267c01085d71dea181448494b70706262a010c0c100a2267c26488e10026030c02f805d00b600844c985d9092614fc4ae8f0b146e280450c91cd2576225444e970b1036211cb9b81e508320eec309849f222914fe47089930bb2030402884c91386256c4af853f12ca177446f85d912ae0c8412095e092cb255c3058973069254544b249c3a39a227442388f991f2270600981e50c1a177446f874d076e0c7a4dcc89d108e226c3b289afa28e574c66a499381820e3405f80b11325267e1c688e1018202fc05885cd1327087447c438d871a004a4c0c6f70a75238e2a1976091c3238c47080c100a202fc05884cd132653f44a8821d1301264e4719483099a017402d83e52e6e2394461872913a12606030805d00b63aec438846b11ca235c46c84ff23711936326832092df0c843909116929b04b417648e391c2238c47f4929a7a2181247fc3210e4215d2471c8e10af6090447080c100260f949e8924f292e0d6c47180bf01861814009874d076e23e2471c8e51e1650aa470c0c10162030c3a288b70d7623fa46fc06100ba3fb2463c0c300421ad435d84948f5b0e0c4d245bf817e0074480818f12de004a1c6c35b099908b61818251071a0cba060c0c1116e14b435c93e51251046e98087e08183004c060834f2906030608d80c111d6004c108805d00b608b43d68ebb118508b6009811b018223ac2e9822d06974c5cb95422d8236030447580130422017c02d822d05b60f0c3d9867f2d8e018402f8747224a19ca116c0130422174c3a2822d05464e72116c05f00b63904009805d00b60d6cbbd88c2818308b408d8197002603040588383129a0c2ca5b92d524490c9e08a98b0845b08b4009834b023649041c1894c845b0d3c009411b80260c9c1ad8327045a046c43088e511ae473439488951136224c3b287d711c617bc46c854911c21af446388df0e96004c1c483990b7d231e009806100be19cc3a5862707325d8446348e1a39a226c42f88951062218446b898120ae23842dd91dd11a12606c1f88de91c7238c3a486bd00261d341db94d10c45046e19280130bba5b1c08d88b90e9a0e64493c383118d16fe0fb88c68237507408d422d8b7e08b4009814f0162018402d88f9042218648f6846b07ca218452391cd23be264a349c01300ba016c31045bf864e004c02e805b0d2508b6192832700265b1ca0e85bf148e04b411685cf0c3e0eec44bc05d00b6225c76245bfa83a004c02e805b0b7e1a4e0968ec5112e18861dd94be8b7f1ca452191cd112a206c31098670b7d18868e6889b0eca13fc34986ec8b7f286400980bf003a29a448481152f5a498c51b85410b8e16fc3108745031a0edc9d587d5853629b2193c981135621843d688e3239a224c44d87650e520c94030805f00ba235c4cf89af11a6150c818910722d60c9c49394930b061d848bc86270fa926be00985cf0c4a13fc095499f8026017c02e805b2e0240c41dc8926932729cc35a8a4093031eb402e805b2e6e23924b7c3992111245e1f9862930764e4a456c6290a8651b23d6c01300ba016c10b816e89934b94009435986165a62170c6bd1eb90b765199227083226e4523425f8bb61d12116c91b12ee15f4519811b012a239208dc013017e016c10b835b2105025602e9460803f177493040138f5a0d6400f80950992030405f80b100ba016c0098917297e086c3c8896f05c61e144c0811b0cf25a1453589eb1159046e4e08095003e1eb408d805b13023af402e8359297e02fc058821b132606a47588039032e1324060879112de0b8404987770f76017c77482e3122e1e1416e824106c2) (ReplayFast.packedGroup 6 0xdbe315847d0a8a0fd47fe8f5b28da207c1b794ec91d311f47a948618d462184472c3811ad9218602f86cf10c218cc0ec926d11c347cc45f833e90c321841c086a291b3000435886cf0e0a030c9a18749265a26ea351c05f1a46346468a854507ea1a8c68f95dd1a291a8e68c8d150832208444e925d239a347463e863303b20c240bcc8bf0e45017e0bc805f1a260e04a518d6a8b430004bec839f2e8e14a4c2a405f80be05e42d086a311b1237e2a1954e91b30e04a518d70917321742ee83031336329a351c17911be0da46ee89e308fa017c2d0959307020e0c45c8d6d17361cf434086a30a6a23646eb48df80be05e446f85a08d470004a2586a291bf0e04a518d7691b314248b745a19a3e168468a417980be05e46e38dd11a2637346e1854511af18ac4ed83811ad621b4652872911a75d8452d486d80024fe23dcc303299905e602f87b91a2a00046ea8ddb1bbe0e046b6862b13c60e0c5cd93f9194e0c0c39481790a92374c46b86bd10da234a46bcddd1baa376c23e8749114a570c29a8dd70a121a1c8d848d388fa3774a33966d09fe56ec2ee8a691bad21b600089e31ada4fe4653847d06d649e4436886682f318ac23e87e3110a21a441b927906d647620bbc17702f24a223dcc00100be1a4c3dc89e91be60e046b893f911a322a465547b980be1a4c1c087b907ea549c00089f11c0a4fe4467ccb111531ca498946a38d465d0467a80b303ba3ef23dcc5452bba35da351c5d3042206ca349cd1f0b4334641b4c5452bb9017e1b485a100be5c7431988a903ba502c39145a18f72168433e8369032a102434986a31bba0e041c18f731736174c0d681ab0a6a375c284919d20a23fd47cd90d307ee03ec0a880d1037e4a02351c3f50d4637b4700965528e61c3c98948c7acaa532a351c3f52996214c44d965524ba37ca1b4c6a3117e60cc02f83690f731a1c3dc48c3aa7e3cca3dcc7b923e660ca45fd7030b6a4d2a430cd7b2a2a35d2349c6931a291a8e7b987430d46218245cc3812f69218602f8860912f05d4096900090c33dcc3a183690d4718cc36e989f0e961a768f9833e86d30da42d0cdc71ba2344c6e18dcb0a8a18a439283811ad6497444a9761292e32921b4c67d1ee61a7468a8dd9070235b41b491f31bb237741c18b9b0ba614d46eb8509211a46a41b58367226a463c351839b237e09ac327911a86d3377c6ea86290e4a37741c18b9b0ba614d46eb8509236242342d083692b311a7633e840907ea421c34e88970a8a0fd443048979c0e54546ff48618d2605d444b88611746174c29a8df50a124672430c62929962184426489787ea225c1c08d74912f532c1c088531af6226c92e486186d20d9c3b091850e4a1cb41cd8cb48f5b375434ecdf32a2a37b2349cd232a2a3472310c5f32c4222922dfc62924f514fe18c813b318914461298c348717171c1c544cdacfe377a264d1ab291a1a748c343df80024b421c6c5c9071700042f78f472c4260e216ec5f9316d0ace36e8eec85030d1404a425d8a1253e2114c3a30dc21d2a0b7c6392ba9030e3589346818356f466a4037806e035ca5840bf830606c2058c2890bb202a405883d507be4e22058c0012e460ddc0db40958002461c9db82890a990186b9381b880bf1a0439d405d867208da02dc377032100ee01d822901264b0c140405187725f8200ed6f3028d004e7828eaa8003004c000835d0e7e0006000838d117e0074009805d00b61884b9b402186b651fa00ec0012dda00840008949012a004c00e805f069e0d6c48f88bf239a225444e881b108e014427f80c30162018402d846f07ca02fc49884030a761844a4a893c817f017402d856f0c260794b85405f8002017402d84cd2e6e22fa00ec05109fe017402d8461003a0b7402f88bf02de07949f8405f80a2017402d8fa927e100760288013069e02fc399889d108e007443889372372182c4cb8932803b004c1a780bf0e6622744238895103601441ad88bf00ba016c498801d1266521c30993ed02ae3b12010c0011292004c04a84ff04ba0084296852108c203044a2892d117e26ac1a780bf0e66225444d87650dda017ca9f893080bf1af4000806100be4f8c77a871d290e19cc4be893c84bb5bb412e886112650976030805b23aa2254427881b08de0f9491389310b9e1d1435a8a73128102560008021012a0acc2648013071614441a780bf2aa60972288c38b00264a8c16e88e9285609041c1921512451326000893d0c220e2e030805b27990b76a4180be85670e340008021012a018402d846b056624c41f2801d0ece24ca00ec01d12610ace1f28ef512661c9c8ea9553112a250442794cb20ae24f200ec01d0a8a240449b401d80a2132405f8013003a0b741e240bf8e52247a00ec90109921ce448f88bf126e225439492bb022a206c41888e90ad200742ee85a32b3a4b7c914817303ca127c0d985d9125900760098901017e00743a694b7076e49bc0d985d92a7e24b204ac00112910086b768001804253d40108095000213244aa872905664c148e6889510360e2c028853f2682174c3a286b50d7653cc28895528a7f40f4bd689e513ce4dfc2e388c70e890e2e04a8021000213244aa91cd113a211c000853f11f22792159c38b0b7e004c01080b105660be499d96f12e4a1a0c36993ba85670084000838b0b7e)))) (q (q (ReplayFast.packedGroup 6 0x1adc3679343091622c4c1b8287144a48ecc1a435788420d5c02f86f330be0e0c5cd46f38842017c4ae86f311ae25f42ac85f90e9a3e941cf987512be17124bec8d70de62574210835728de0e0c5d48b99173a2e9443685431eb61c9c3158b5b10320c0c3b048d792ba108402f93431162235c00097eb26861ac436793bb102e575c451853701d226ecb37924b251e25de3418973b13e18cc4b2d20f0ce5235e00093430bde171c97a88d70a665d0a4afd50f20d125761ab86f312b70e041c18b849163000406480b7018e60d2379c05f30be108637994a3116210841ab495786765b4a458c8b129461bca4a4d37b0b8122c61ab88b1070235e2458c35700be22c42f7894892ab35ac7ad8d6e92930e046b68d6b126635ca458c35700be1d2435e838b07020e0c6b68d6b1ae62e141fa85cd0e8a1ad46bb862b0c8222c466a494587ea150caa78d76926f000405493f524e23b0c94a81b691cb18acbb048d78bde1872379c05f2e1a239446b8ddd1b86377c49b8dd713c621b465387290de5235e20489370a6a235c4a0cdd11c0e13346fd85091489235e472835700be0e0c46189db173221b42e68745194a1ad43948dcd0e66235c44a854310ca3714bd094090d7a50c2472c35711ca0d5c1c0893d9ad6230c6bd49378716017a493ca731c0923e6000944b1f791bce4dc873286af017c493891f124e23e41ab8d150812344c1fa8001181225fc1ae873d10da5f6433a8c7d1a3a094c11c910286af249c47c805f0de60d5c68946f39a2a33fca9f885b0716346c604893d0e9224dc63e95510de65234bdb493daa7e21042ee85f92e72345c5b885430b9a57749ee8d1e926f1d247d286bd307e3472493c8f92946249a499c3f512634f3c496c84110f626ba493c3571a42345402f84091a260e2c29a8d1b0a120fd48cd491f8d6e48fa48dc309278523e602f970d11f124361f294e50c2523e66918d151186344a41fc5df107d23ae1c18ba891c30004a3782f90d6e1b3c384852b0a325d0c4dd48d385220b4c168874a90d702a476181b708ea55aa349c8b70d6e1b3c46c86930e1212c40ec86828d27000417d86831f4a49b40ec908b09e6505202fc05f29461a4a433c5df10ce41cc9288819033a5942433c1a1303e567202fc05f10ce34541c191e51735219e349805f10ce21ac1c191e51751233e2fa8a6890d7017c3498867070621ac45cd1e5173d21ae02f94970a8a0e0c43588b90e520e0c8f28ba50c56234a45cd1e516b521ae2a283830d66478c5ad87290e66225441897610c522e8cc4f965f2e39219e6918d190a8a219c68f897f10da31f439491e516e250b49318241022a4f2c564486792fe21b463e87290d66478c8ed8b711a36498c3998115034a225456492df109e4f2c2ee82412e3a4fbc68e48618d7602a4156469380be108434947ad8eca58fc37744218d761082349c05f06af1aec1ab44e3a4e23b0c3f680f52a1110861c0838323c62e121abccff23c65eda02fc00100be138c3d688eb084237346e389db1a26370c349835719491a4e2a2869311f2372a349c8b90c561cb443586bd119e1d22210c4e300be1eb447595930d26375468a8ddb0c56218486c899b222219d42ee86bd1bb24174388842090c3000423e8c3113c6329c43085410a92374cbc79047016a400c470825306ba4412430c00108fa278c43088668d270004271805f0f5a23acac984090d2624344f4891b06af0d5cbc1491b80021a4c4868def0c5630cc4f483f5195623e46f6891b04a6532c2a08543109a4e6c6f0885922165e3c82395a5016a1a2cbf490f6921b0fd41b4890d24aa32c2486c545123637f447cc67521792186318886091d71b3c358934313761d241cf839d1ee64eec46885db09da0d742d047ad8f5a344c1c08d6a91a30004be593a929b91eb63d688d091c348d46ec48d191ca3452433cdd90d7239aa430c3030e5a21749b188672b691eb6271805f0f5a1a4c4758369070235da3d6c6cf13761d240f1816f05a2495c1d5416fa68a05bc99844e380be138c6e38dd11a26370c2a287ad1ad622e443086d31f4a1a8c8888dcd194a1ca4467c62b0ec2213484082410d720be4c184861917215146e88dcb0c521c944308dcd10d61af488887b9194922e64ed830310da3292435c85d0ec2219c426960d210209fc25448619ba2372c39286290a8a4d5c65297612a5d1eb61c08d128d4749b4369863311c20762271c05f0d46218427186d31f4a49b4888839d0d1e1eb46ea88d11be51eb6000926d073a0e7c7d285dd0da644443d68ddb13c6377c653847d0c560c0c39493630a92374cbc7904705ea1ae49dd80e924964a2c15547ad925a1b4c8888369119d1a3e358863303b243a48f9890d0925138e3d6891f124e377c6ec8725084223e2254c2412c2510860008ddb0c5611f44ee89e313c20eb435e86d911d25a6c24b83eb07ee219c435884910a2204c9f786510ca6089c45c85490a9e374c0089047100202cc17e84210d1e138c254966d02ea2e6c448962f0e8e453a45cc8b920b9249e493892d86d23812493c5452bba54546fe49238d06030a48fc6cf11f1246e31483030e5a49ea486c02d2a8d2426a7b890184a6447a47cc683102d2186351886111d70e046b848618d46017c43088e511d63e942ee83810f4a35da475c3f5070235ec6bb98bd1ae9) (q (ReplayFast.packedGroup 6 0x207c4298d6b07ea00044d697cb2cfa0c2c4ed93c30196532c29989e11ae91bd6000805f00ba1a3c3f897cb2cfa4c449ea89db139e032c4f285f3114a5a24a898f8b0dea621c35e86cf13ae27bc6178dcb194a37342f3c6290bce56924f7c3f513d618a4a65884d10b227b455b95a5153d27b608a89e893d737b41b48dfc93d318a4c5849d79732275c5cf49e593260004be593112cfa276c065853306164f0c4f089cf070a27924f3c253221927965cc94c71745278636986752a225544a9b49dd90ca216a3f8d67d0ba61cec98c931111611a3e02e805f0fe21e145c289cf135a35ac1fa89dd15ba0a046b78955309620646ba882f0da63e94936967d307217741d08d710b761a3c6bb49dd9ad60fd408a856f103e214c4ee8d6f2d12532c6ba49ddb09635d47d2926d0bba0e849178c90850300041404927924e2706367828d02de1d224b0c385173a2e64393931291070e849a947f180ba273c3c2805d00be0e1445b8ba91732171c1fa8b9f0c2210645d1881f12c2214c5398ba4850317cc9a988a5074a20442998a50849b0004185978f0be64d4cb3e83a52d3a2944a11405d80ba35b4140836d1bba017c126924d1bae47946e18af303e630c4271c50905c61bc444188472f5d093602f84e31bba377c02f899d194e29b43438c310e520904a98873513223764315824d20b2376a271cddd1bbe375c57981f30e72225444e884f108e5ebc6e180a909c6376c1598ce3303a3762271ca7321020f9412084e2850301741408d6d06db0e145cd428180ba35b402f836d249a017c6ee85d32402278c61882e30fe217bc14047f1ae96376c4ed8dc311ae5a146ea959308fa2bcc6e9925714da329c0a582a1025a40921b6c05f06da170610585d30e8a29b42b6c2a527390db602f85d30e8a09ce9208a6d0536559c1b0405d80be0db402e8d790ada35cc2e093d5170a2b744998d6b03da045435d970d183a35c4839881f1046206c42987650f46210493085dd0e921af437787ad02be35dc13982b327de35d22e0c05d0ada17046bc47919aee0da46b845c19ae647944998d6a8adb01741b6805f0b8215b48ee8d6a8adb4f5456e83f50ada207c429879114e635da2b6cb85022a4fb42b68d6f0a8a621c6b845c180be174c46b92011ade35ac2a195dd2e9635da02ec5c112ba0db49ea83850b82017410f89dd00be61bc543970d168622e417187f113c241ca3f8c81f10461d943f889c093c30c2c5368d9b215a5c2ca5d8f4c93bb170402e836d081214d49ea838513b9277e171897093bb087cc378b9917420fd428490c293b70c2c4e8c3a521c61d324aec385174d01768ee805c8c430004310405d8b8225742e0838500b91e46185879080bb0db402f830b13a2621c5cf805d13af0da45d249d187ea2e742a192272bba207c5d288530f23631c31394728b83017c8f285c100020c2c6e789f5068a05e470183691be2061c2e695af06fe0a243c345c186da017c2e091e508121e4202ec99f0e7e1cec340971d0dba18ccaea874b0e461abc2c4805d0ce5267e31c95c08f230c2cb40924d2bde47940bc879123f6267c6e48dcd15e230bc0f982e32c6e1fac43d89c1ac460eca4cfc933130337dc1b48dea8f23495c0a589811b9237146528af1185e04b40f982e3204e1e44806498187ea24cc81f8de315f204b4656417980020d14988830b0d6a0a349e08fc103060f7c0bc86ac8de70fd457845c18002017c18596812bde4c442e985c10bea1bca2e0c00100be4c442e049419b8a379c1b48de0927b0b8c87648d78be6544c10745c18ba658843a4436d930224f46b98941170a170402f88d719220e841b68687043e2b740f690d691af017c49e8941061635ec46b85c10e521ccc44a883113820c2cb52828d278235c4a5d97c502e615142d291d1031e177401587492e3a47842cb493d928225f44c089410b82017c1c2893d16b60e841b689978d0e087cc3790d6927b250402f830b11ae1ca449e85cb13820a349e08a6d2f8a09048e895232cc524f690088d791ae24f24c0d1dd0b82017c2f9951311ae35ec6b588a91921235e4a089811186235a4a0c9410bb2174c4d289410b82017c2ec88c313b60c2c4af964f1b99257e000834506160a349e09567035a060c671924107be0924ae0940306c125068f2895f081214d44a0805f11863dccb268dcc93170f7c38c495fa402170445285f326de13bc7d745c180be17044cf898b12be172c4c0899713a20e146b988671ae1274618592f110661c9c5d08b9f13824b240b993c0938f07bc4e1d5eb25e2210a4c5c99f132e17042e8898b133f17042ec85d3133d170690085c093831ccc44a96371aee0e145d245c18b8227044afc9a5127a257c4c949c18b8247944cfc9a5133e26ae4618dc4933f017c185899f0e4e230c39996391b99269629a84091281267e02f80010e4e4c4418588c30e66372444a834527824f3c7e0817312ce59da2e0d2010b82262c4cbcd6f13270e145ce498b92be26066bd897d870a2ea24afc727262625766b588d7870a2e622e0d2010b8122c600096a08b83000402f830b26221d14b4086b50b82512cb3986f383fe5f5406545c1881219f42e08dd11b9a372cb1b952e8b830fd48d04421aa1e12542cb802b0289017e4ae94a300bd0d5e2f7971f2d72170202fc05f0842247c1ab448b8002) (ReplayFast.packedGroup 6 0x5a54343823720aa464488f8329196a2d6c55b9819195101ae035805f258a0172035c06b02f2017c02e812f296e17e42ed8359065f1f543a2406b80be01741cc806b06b65162035c40900be01741cc812f296e1d2ca4e819700be01741cc9587075a21b41ac908914f65a54343820d2ae203b48d0905521ae3c741fc806a825f05e44d2805f00ba0e64ac3886d06b242240828687046e46444619055025e447a0bcd1dd00ba017c1cc958710da0084844969506b2102434382372342447c8c8905507ea04be1948ca4817f174c458405d825e35b426480bf00ba017c1978dd706da370c4ed967d13c6493457981f30d7205e4522948d1bb637646ea847d2892374cbc780cb10a6027415582af04fe0904a9d9278817f04bc6b680bf065f47941b640bf825e13246eb805f00ba35b46ef832f112a20c46e1838517361ae405f8719291a374c6ed90651ba9132602e812f1ada1e141b6432fa39a4974653968d1bb104be09784c900ba017c99c85cb1ae21a3c2888b8513b659f46b989ad10ce0cbc6b744c9825e35ac02f805d0d1e132428886f51ade1c644a24511a3ca617c6b58d7106d227046bb44c9825e35ec02e805f0616230c6b584c9112a58dc3498d76899349748e68d752d1a3242097c05f00ba59f498889db0a224ce42e5812f065f5e3c065852b0d6e4c44185885301421c2415792f729d6092c99184ca825f1a3c02e84c90a22017c8f293390b96276cb0f838907424c4435b8a4506161c641c2812e82634b049f7412f91f623dc5d08b9d16862e8c45c8b5b174a150c314872d04a6177caa7963707da0fe43ec88271082216c196832f0b0a57ac3298131025e0c1420f81f50d8e4a22288c68f00ba132402f85110a261bd6bc789db26220c2c35c88b710a629142ed85f92fd61564bd0874d0e46368cbd283770552092431e8691a6da41a2289d78f23f649344ed93112cfa032c066830b0dd21ae40bc8853013a291415782ab048209fc37a894113b227545788dcb1b9a371c0f9862927de58dc426884110c6605c30986910bc2178c363851292830fd44f586290c8a213442a88631042211c20c8def15ee1a44ae998168deb26046e445118d1e132402e805f0a220e1438c8b9d173259e45d245118812017c4ed86f52cfa48d413489db249a052c35c8179291a25042a18af50a2230bc57892671b9514461fa95dd13d614448864af5994a57746584001800240ea54fc001287d29ee000918094ef00047a14a7580025d1a3c3c0010f0d1536000854c884f00042134a7180022c82535c0012c4129960008f388cd700043354a61800250f252ec0013131296e000943a94b30004bd54a5580025f62529c0011d011fbe00087ee94a30004b354a4780024392522c0011cd5290e0009744948300048234a3d8002600251bc001280928ce00097f8945b0004a0b4a278002497a512c0012fa5288e000962c943b0004ac54a1980025f0a509c001291d283e0008fbc940b0004a144a01800256524fec00128f514a6000852893ef0004ba149f580025d424f9c0012ce127c600096f69023000440849ef80025c8a4f2c0012805081e000820693c30004b8949d780024cca4d5c0012db10c56000831493270004b4e498980025b8a4b0c00119e91456000851492bf0004b37431780020c5a40ac0011029249e000898891af0004a1148a1800249f2429c0011449203600093a683ff00040ff47e780021f9a17ac00105e9032e00080ca8fe300048eb402f800200ba3c8c0012395171600091ce899313248f2897d00ba132402f83850616593c3f844c98d1e132402e805f0f220004988830b2cfa5e3c35c88b70bb617e42ac97a11f4a1d3439183a52846368c51285c506ee0aac341978c8f23017c02e84c923f61e442668df30832207c42989268f23132405fc00100ba5e3c02f93112cfa0c2cb4080cb23f6102435c88b7068a289404e895f2df20abc155824104921e441039403036202fc9b697210ab605cc1bb966b2a62189c3a6874b1b9637b46fe85dd0d7a59b23c8c00100ba017c18596812f1e4c4451286b92cfa032c04e82af04920904155834500f61e4479c86272cc51e46204823706c2459cb808a668e331b3c38c828d0e3e4d141bf95f50e91132602e84c90d6e478c4c984c900ba1adc8f1897d00be017426487270f211fc635b91e30d262e923c8c6b723c60c2c1c286932c662e92264c68f0812017402f84c90f220e144b08ba88f2326743c889ab1bd11e4602f8a6d04820c2c1b185430f2237446e48ca50e4e4bc48ea88a11066210c44a942d1036373491386b1291a371c4b395eb0bbe168c8dc92f9101a0f2a3c8c3f51eb6207c42998648993132410f87911bc65d246e283f521891e463c88dd1173260645784791843e0fd4862838530dd132618596810dea13246f48af51bc6371465481f307ea1ca430892df2b46379237ac3a12a264c2cb1e874a89930c2cb40814b0dea37446e48af1194a4bc40f9812d108657ac306903f201a59dc2ee94e109925aea37ac3f51eb640fc410881b113a210437a85dd23aa37ecc0b8afe8deb3e948cf8583232611047e3920f29c2466c8d59197288637ac23e89c11bed1a3e02e805f0d1e1bd43f888a511ae273cc4386cf0f2235aa3f8c68f27aa477437a8add00be01743478785170a04546b785430ad6))) (q (ReplayFast.packedGroup 6 0x7f42a880b512462e94bf484a9285925f6135805d30ba0e0c5ad451186a225fc4368c7d0fea346c2888b7106a209ac02e8343159207b48e6889d108e498430986b905f2177427f870d1f4a1a0a491c6a312450d461a88d7b04d60174c2e897c91fb173c4cb435193722e6c47e835115b9265e4cb89ac93732e6c47e89b893f301343c849b9a6220c2c135805d30ba60144dc8a6d133a09041248791070a2d6c39495230e6926e61c2895a935b59f452149978bee5dfa4c8cfa51a8662b24adc26b00ba617454348fd91fa256c1c28d7a92b7256c47e8197029e1fd410f826b00ba265c6b981ed13223b546b8830b2f1e1ae499d8d6b138235dc673847d219d26466b98d6f256e270c2ee8d712a2654d44c84997870a23f24adc8fd032e256a47ec7f5029e09ac02e985d17522e1410f986f174223f45ad91cd113a211cbdb86b90c1a184c99d8ea7061617745cc96e71f4a57ac5d18b9d0c221544391849f0e92368c86748fd8e725edc44e92752a251326264900a8feb09ac02e85858b9e22da27dc72f0bbe15243fa882710625d848e4862b0c5211d45d2983317450e360ba956284d70e34a51826a89c7094c83b938b203909ae1c6805d068609ac2888ba715fa381c1c6805d0706348419783991bf245c4a03436d8c5207de39681f684d7138c1c1838d0a2201741358d2313f22bfc1cc830b06b221b41979089300a0a143438c37046e32d46fd969500f607b43a69033217e438c90e90c1101a3acc0d38fdc84d70e34288805d0b0a0e64ac3830b211209ac3a696350e96438c8f384fb01961c8cc02832f0c6a28741b6426b871a0e64ac3886d06b219f447e83590732561c436826b21125a54c05919092bb419c3a5432f86b2173c19748fd84fe32bc9d7828d196116162718383071a0174564897f10da31f43948733113a211c34385851a3607b430998630d3116161c6897f10da31f4564805d0b9e20ec3a28d170d6a04b42c282411286052482a45c3909a218cb0644e38a2223f45d4838d10da2d6c3948733112a2194271839906b209fc2e1874b0d7a1b74b068ba48b8709fc5d19591051a2e92271c511175223f41c6886d16b61ca4543873300ba138c5d089b915e907de0fb8a632b49138e47e886d16b62dc418187290e66224c3eb889510ca173c41d874524022e7435a8b991f8a2e94a1683650c5649e4120888708ea11f44a185410b862e7a1c6c5111736138c4ae873b0d021cfc1af8add24ae276c185805d170a26b4c0282b3071a087c6b981ed1322154452890c9278d2646b56814b20190e366bb873f06be495c4d685cf10760e341be92012d5a474c6b895c3181235aa4aec4e31af62e6c4ae8351a48229b41a88241192254c43948d750e6a0acc3158d7692bb138c6bd8511170a2e6c02e8add12ba087c6b981ed15ed257618585cf107630c43a28d6f1ae247542a488951062219490086b51ad635dc8ec847d0c5605ccaa0869489c7257439f835f09c52576288895d0a222e6c271924106a229b41208687070a2ea45ad8b430e520b8ca988735132251445d186272569138e288895d0a22265c1c2805d30de138c5d0499780ba14444cb83851076173c47e837d0bee474c1c68b9d0e8a2a1c92b8b5b025a2e7c90086b51732564c5d28c0988fa412a4cbc51118120e144cb4c098a222e6c02e830b070a3022618d5350bde61fa604c5cf0e8a20ec5d48b9d23aa2254418886524021ad45cc838b174a2e7c23e92790a92550a5cdc51112b52c862e4987295ef1a1c86b44e39686138c57ad86317312ade0f19579075529c62bc864d0aae1554125868e92b75edc4ad8cfe94d7074c0a54a41816e031c10d4a27854606e24f5c6010195128e25189eb0942127c7be49eba2c612947bf401380263abc24f84a51d59128e7c0916f094645924f1c5f70d8d276688e926f13ab17dc3a644c7898e49124d2c601288d131e2eb87450aa6155c03084c72ae5018603081b68f9f175c9e885750af6155c2aa840d0f9e012c0304981a23a5274937494592f6032c0ff92e1017d25068268a72927724ec53648fb8bae02a40db818312f60d145368249144d23de2eb88ff2ae6402c45cc04d1e6d22c6c3092708fab0e9cb1a47cfab7210320fdc17102da07ec0a646f581525b5a363c6e70ea11a4e07382fe8d1f092401745859a4658ec68f4137839a03ec09b451383b65632288c05d00d74914390806b0641132639095ce86fb29ac3a4406ba822175c8f2824b049257b454f405f818e1b9a02ec05f00ba56fc02f805d00d60df402f805d099201ae02f805d14e20d6c02e805f0a2252dc2ee806b2d0e375c6ef8af3280e1ce45cd889d23ca211c289451180ba017c962806b0a22374a289cdd71bba017402f8dc32b12451a288c06b15e6017c02e83992b0e1a1c4369089194e04b4b4a905480d7017c02e806b0a220df61be839924da422496286830a2607443f0451387320be41e1821d01e624e2288c05f00ba01ac264c39924da1a0c35c87e123e224e21bec2f902f107f6bc78a4082f30e64ac383c32ae207f4408874a80d7017c02e92c500d504be1cc961d296d01ae035817900be01741cc958723ca04bca5b874b293a18042fc8fc301960db61cc830b211252ec0c791e70f9e00a4015872306fa4de431e412f80be017403591e50732561c43683592112) (q (ReplayFast.packedGroup 6 0x171c45b49e1a4e227847c350238e62590280cc6b9016a0becbe082a8a0030904b7248b198424c4c60f47ed91621fb2573cae72aa53ff6015897e9ff74c4c6974ff59186389a7dec6bb1f793fb62e986209fa71afc66a4fcf9ae210b418a49eb8c0627aa7e4c12d001d3f0ea16862b2aa63f0612083e510c13ef635f87ac801f41540a5800f03a63fe478e815721ad137e26f86509f6b0e141c08b56928318c44a04fa994da34ba5cac6bd0712599a529cb9503e62f8a18ccf4714a504e618c813892471adc49147f5a6221fd244fc725113d35eea088d7a80b7076c02d4f9d8b9a4f227afc5d711fd121e2e58486899f0c24858437381e64d521a0c02b2ca5021e0418086824f0dcc7af41078682041a02ac055024d027e04f84ce94331c8450c42e580a60b927cdc0d922b93e5e0ed94409f17011cc014f81818a3f0a7bfc31930193df6ac393f2800f09c40034a1dab0e2872500d58714013db62bf914690c32184b518ec29e875d3c0a44b9ba0462e6c7a14f5d9ffe1c44aa54f539ea60e141c08a8288db18ac236490d870235647948ad711864f3c0f9890d1a5d3d5663d838316b13d4e5428383158d3d165c783831a113d0e8118d0488db150c23696369e731c9c3948c970702320a79bcf11262640e2799cd87070234ba794cd3d07023652788cf111a020e0c5c34f2596fe34341c18b929e2f34fc1c08d969dbb1ccc44a884f2aa6260cb548edd070235f25bfc38507022dfa788c38507022dca785cbab070a35f2782cbb526262f0a77dd3530be6229c0ef95a68f9f172c2ac85f90f9e410a77cd19b228a1bac8d14d218e423484b8f4ef783fe06ca77ac3f307e22c02776d8052bd93b9621a85512d5d3b761f983f11a490296052804e92a35d5c4a84ba18fde2e82764cd7906413aee12095570c8d143604f850c9d5b1c84b328eac9d5f1524bb04eada9f60c52755c3a50746235a740ce47025a2c42739d8950e9939ae2028e038f22402a700c46f311211a26ffcc4b2b6e31226fec74b0c0227da6fcc54528d937de64e838516cd28e61528a38812b1734a4d93c903ca028c30685dd012937d62a197611129132610585d328bd0d2e2eb84c9069623fa529c5ef28961d243728a5287b700b41ed85c49be705242ab900a9be310d46b8831e9bdf1ca45fd4ded8be64d4c1db86229bd70864b1a80ca9bbb146c6ee869a9bcf085c0b84de5aed60f0a6f1c51b0a5e27dc47c85f72c6a1fc26f0c4ed2e751a6e9a9869b11493776297843526a617cc45292fd0b293376393872919b90bae15a82ea9ba70c2c6e94ddb83be1d326ecc6030e91026e125809b055d37562388473085e104261ac6b9186a584a6e9c85305265f126e8ce73025a2ca24afd78f03fa02cc106895e9b9f56049348f3525b9372e7928f451eaa417a2fdc5fb0bf21d6a6e3c42b09f937161d2949c9b8708c46b74cd98e4a33626d1c375063d35ee4a8831f1af310141ff83149aeb17ec2ac896b2ab935ce015855b2d5d35c639097989593078c0ef85948e17147438583b505ea08e45644d6f861a0c826b5d5b10b89350e219860499b31c9c3948cd89a2b171c68a4d23986a0aa221dd56f087603241314d218bde347e1ba874c9a3b03a4155418981d2548209cc1890271080e1018168830327640c085ef0eb53466109895e9a2f29043114d158e3a17bcc1e98389a2717d40654cffafce4d6c3a443118742559ca26831099eb14a4b9f4caf87a255ba656cb41180e05d46124cab86761d32654c07302d10e9e1d3967a994f17e49c64ca5816a032429d4c2f894630ba648c631315d31f60f292ec89f313e4a864c37ae2e07ac0f78b28986b54841554c33902e24e452c981a8a3314ac28c80ca986302dc063822093ab0ea44ea4c0980f211ba5d3d22b2db52e96429870c974715442cb45fb8ab217ea5d0c7910e452e7e2ad98b8973b0ea41d3851c97370e145bb451d8a3a14c40654b99840e032c4299846970b04148444b719d9601725add223146d2bde00b80a331692bd635c809b04960ab2333c71d0cce165a56ec7430e0d2b2636a84330ce1298e9b6846e9373174c05f861f0bee1fc2188c31113720dea521c3112ad20e844dcc105069926b61d0930a932f0614bdc498ba90a1fba4bfc55b14a125f678e93e12df64afc8ab43d387a645d24b2c1ed2f5d1fd618583452782060c4c545278d6e149a3e7d6950b21131e11b866c871f131c3e7435192ca0e3a135c5df2021017602e94a306a101761a8925700ba09ac76a835127aa2e6c1a8826b00ba22dc91a85d513821fd4bc7873b0aa20c2c391922b2d5e4db444747f59736276c1a8826b173659f402e923504d222dc2ea89c12b2661740a587f5070a35c46ba8c1d192235dcb568d6b04a611f480c47f58fea2e7a4adcfa5156e49b227dc6050eb512a636789bb0e92078c1d582d102dd0d46135835100ba13ec254492385fa48ea475c5df0a924042254c4a91a4609ac02e985d11d51fd65cc8ba316b62e945ce8a871686144623e812d04a64062254c26b06a212a402e84fb8d724f941cc87e130ba22dc936955b0686487434197bb127112a625484fb04d6017476a83831a3113ee254826b00ba617476a8b9e89530d44a4b826b06a251bc288897d07061ca4135835100ba1ae499d82f90fea0d0cc2e85110b322e844ad84fb173a) (ReplayFast.packedGroup 6 0x361c6d085e51b621ca447b88fa8bcb01c40818dbd139227140cb8729121a053c399889b113a1d9442385e51b0e1aec3d645e5af5e14248a38cd503861bc42f282b90f55040e038810323ca361a47dd3131b291eb6054838f1b2a0ec62a18998820701c4c2e88c31b2901c603886bb020623ec48183b12cae52b481c87290e66226c1c283811a1e3b747ff87ad0d7e0174a0f8b7c87630ec403848fb91f6040c038890323ca52b4b8690391dbb1ca41a38a4f8a8a2e6247dc10300e252b41a2830b26221adcbc788b71b8a3b74991885307fa1314c5088fb0555240e0818071076252b448183b10e521ccc44a884f210209045cc854514da293c2e5987297331ccc44a862b17313b76b86978f06163714b3e8ce70196146405084ca9733221c18096369593142c02e45b987ca16e2126c5f3049a02e4bde852d159109362f9824d0eb52b26be5968926a617cc140930d1df65f945644a39a9d216522f6d37f0bda1564a87858e9207595c81c48fb8512237631e8a128a9714745cc44dda66a214c46e80ca80e301c43948733112a50b4120854b14da3cda038c1030e5201c2027c3230642013c390871f061e13744c440718e662254427890d248e18ac320908107ca0904191832114da1c8438f830f1dba017426e804f1312023404480af01764cdc153404f814601c402744dd885a164c2c783e325f61374ae1486184164fd20bfca6d02fe060c51c454b94762182081c10323ba3c5c394854b0e662254449838511f611b49898bac91f7152c78b810311f60e2c3948733112a21941c283811e162eec4818bbd0c56554ca16854908fa221c1f583f7060e071a78bc103121a082c2e981b3273a3c5c2e9905fa62e0c8418781809e2f24342e0810391f6040cb2b87290e66224c44a903908da2e6a55bc967239246e40b9847509fe0dfc14c84ca879b222c13e410382060ec6394857e820723ec39481032cae3cda15fc5db116d040e82f96570a960e0447d872920ba040c1d88f1682071ca42a58733112a21941c0942d2aa6224c3eb824106420c04315888711f641741868197056e22dc0d681af0205071e9da969b24f20afcad441038d720f34180973d0082090483282a902062adc3a486f90df61822081c74b0d7a1be4b06908f2322040c0e3506585a6049c3a5505facae152c47d87290702617c78b83b120bb34e482bd3131a550ec61c08733112622541d890470a1211b469346d7884e10cc36b505385320dfa1f0c3410a9a281c3c383e1005d3f0e2e7920091ef50443f688f69f831e442ba48fb8e5222c21c7d81111f60e3a7b6d4111ebb55cc9228f5f07fe01342ab8ed79afe00ba75ac50907630ec4ae24d219a421c8a6c6c62b109e221c84083012c2135fe124898892ab18ac93d454b8a961ca4399889512aa2e6c6b6c30b2c6d255639488b10e521ccc44a884f11264204236824114da40e2458c733112a213c8408e6d10c318ac427888714e61504a4047ed9e7639ac12489108b7309043f6454b8e521ccc44a884f0a96243410588610b724fd44aa45b98a96243410587290e6622542dc8893147e213c430872908da35fa2dcc90d0a961ca43998895109e218443285b91f8622c22dcc7290e6622544279081048229cc1f2862b1b1a226c42f94570ba6082c9e28d9703664ffc0b480710642308439083010e3e0c54b0088871b2615242178d8f07c611642dc84670c452186ab983e514e5152e394905310c2152c2bf8733112a255640d884f11623d744aa48b19afa5aa46b648618e521ccc44a8865109e3644989862b14e642047e08d828a971ca42bf854a8f1302a4a77457f8e6622544328fc28a971114829890d0e521ccc44a884f112618ac840824106420c043b08d7f08da3b5c3948733112a213c53990810082224c6bf846d0c56090419083010ec2152c0cb8865276a22c412183cd0fae5cf43a98789023e35f41878323113a211c0a785cd2dbe05342bf8063116e62047b688609aff35fca9f8d8c8aff1ca43998895109e29cc31588932102090419083010ec20f343eb973d008221949da889d108e065c236854b1afa1d4c3c4811f116e2184bd79147006e15fc75a50538e521cde39b957291d30fd447450239de235c2800c6212622625a486d001121a327c8119770921b243480090231e492546756831e921b415c82987290e662254427873106c2254482e873106c2400482f80a90d7622744238895279e260c1f2805d2406243282fc0a90bb231447948e65242a0d14b8d95d1049213fc4f0505d8e620d843948733112a213c4a890010e521ccc44a873106c24174a9f92411e654176800873106c24904794505b98a254fc62150578f0a617482990010e521ccc44e8847112a1cc41b0890da4822432829d00120a636f4394873311361d9444a884f0e620d844a88d952a7e4f3c4c18d8707ca35dc35d80a90fda480c1208db10c861c54a775053a0021ca439883610e66225442789511b2a54fc9958d8692a3254419150018c561cc48009662a0a307ac5294b2996521424582443988725aba81dcaa326262a82430c733112a213c53983e521020904315886510c240ea825c2ad29e20aba823cd250a1234e278bc3811e2e4c4c6985043981a4c4c605503b9b2e4c4c6c44fdf822a3f7a819c303304d40be1c08a9aa04b49cc11b93aa9f0f)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x199238ac747067d1c469e9835b17de4904332c3831acd16e66678c5104a6397a2b7c3b10b7215ba2fdc35b1bcd16e69e9835b2d4d15fe1f995df272515be1d894a316722fbc7028c7700ce1a1c78e92b11b3601f47fc8f9f064202cc07593832f01137e7a1968e89934874a5c449596a20e0c60b415f8a1607b403381150c2658240af43b1876236fa227d66119a90ec69ea83b11b7a113c6d88b2b043e125485b8353193e30a4c088d870a12434465290d70cf236dc1348ee6892b113c10f8b2b15d62e4cc2c8d94889f2bac1d88b9324ca36dc92b91dd1b0e27b46ca883b1b6e327c61482532d5637cc80d909b20a90ec69ea8aeb076235dc6de8b93089e361c2828c2900ce12546ca9257107630a457596ab1be6415491c97df209d12561f7811508a64b342b7444fa3ba0ec69ea8b931656087c1c18d0d06162bac6bb9805185201ec0338eda854b4ec482686bf09bd09364ea85c7049a17bcc1c894909ea12541ab802b031909361d098a8812b360c1fa8d90809f013c04a8c9f2eb605fe04a804f08a2013c04a8ced054a336c9238ccf049a33040bf8cf90d761ce43c4889511361c543b285b8854b013c04a8ced0e4e1ccc1268cc10d7602a41c783b1199d0936027809502fe33e46768c9f0a125d8a0bfc095009e591c027809502fe491c4618cce839b47ec2fd417f812a013c66d87270e66225440d817f1962073466795ad2c8d073604a804f19b605fc6588ced2c8e1c9c399889d108e226c40285032ab246e42ee8ce510e23e941f2844f19e505fe393804f012a1ccc44a884f02fe333c92295730e4260220bfc7270e66225440d922707ca05fc291927082ff013c04a813d91863302089d01901560ada04ac113012a013c48681cd027a1744800413d899205fc332813d070a2d7459e979f049a22944278b6b0d7a24f209ec7110c56324c5ac88a50716426435e813d034244e20e6c1cd23ba02520e6c113009e0a940bf8727192e0e145b0417f8e66554c44a884f02fe07341c283f516b90a960898095009e243410585d3037215fc79c9685054a29b22bfc62b0e66554c39a88950482213c536817f070207341fa8c7e82ff324cbcf8c94822702540278fc311ee1704988817e812b025402781130e722254427857f19360e048409645190d15fe39c8895109e07342bf8d6d0b8115fe35d87890e2215fa0e6cc950702073484047378e4e11b2089c095295a0e3c0894665992a0e145af45c19f6a3d5204ac095009e170433283850e2f2d744618b5e8ccb324c4618c948b830254027890d022615449e893c707ca17047da9311061629b412486111bee3bb451b813b25d117061f2895319263d5464c8a730c220c2c23e8855193a3bb440988a910dd044e02781131f6a0e145368b61048221d2089cc971161025602780950702044cb268330879b213c84043319902230c63f41cd848229b46404113a822175c538810387ca52f204acc93118632549238c970e6d013e04a86bb23b6013a038c08d00d30224487404f809e01c40348b7f00d201c404a804f02060e145e18be106160d1498887290e66225441893cf07ca29b412082490e6a189c3c38bd9156e2f3cae08a1282070d1498880950baa29b41248fc080d32434038804f012a2e4c6d889c913962714394814f1e4a0c2c6148733112a226c449889d109e206c3e187d7108e040c6ca93cf07f20fb41e681a5022629b430992df0482136c39a87170c5e1d5c3ac876d00d209f413c80e104a21dfc3c081cd06610f366ca856b0e2a591432141038baa60245384095820601c402787290e66225404a8385109e2ed45e183f50c8e09045368b7e812b0e143948733112a213c5bf8915012905fe2e78a7120161fb445c8910820701c46c380710e524c4c6ca804f1726272c3998895109e0e0c6868095868a29b4185824930ca1e44a40404fa3ca01c404a890d009e040c3948733112a19941c08d2f030e389c41885d3121a082c47b8e112c32177430f4095809e243410585d328be040c3948733112a243402780710cca0e04105939d103623dc04a817f1eb6351a0bfc5c1121902560bf8d3c809f01c41e6890d012a491c7088a0d0e521ccc44a884f13064f3c6e683e5009e0904124824b0c86189c799830b2b8227921e6c095121a01c43949313248e1ca43998895109e3ca49238a2914da0c2c1a2824104924fbc4f28ffd1cbd02563d5810300e21eb470e87290e66225440d8e2f27da4e4c6e68543141a159444e884711361f0c4308e35115238ec82d82e31e6602545368ff50482259c1e689c291531ae4c5048618e521ccc44a86292a625d841208fa88f5b22a43d5c7290e66227442388951062213c03887ab145239647088e470f5a025479447ad9ca247248dc8f29093e17923d5c729020601c42eb941130ba29c41f287ab1c5e38ec621942b048257447648ac88f57175ca088a7107ca617439481030e66225442780710f5661941c0830b1ab11eae2eb8a7107ca040c03887290e66225442783811d6a35942f2c30b30c9040e03885e50206174c4e58620820701c448685e5248e36540818dbd139227140cb8729029e36c43998895113622743b288470386361c35d80a913321c542dcc84f279e16e432141c38a123354bd791470de2139c15c81c30f551796038890d1b4217946d8886100e2) (q (ReplayFast.packedGroup 6 0x255ca5f82e987860924125868313ea0e541e183970496092453c93bb0daa195ca3288d705d2474482980f694f30f0c1cb86b9075a272428c8a29a27e10244a949f58d720174b8288f7055627244e5d1a70cba4eea4e4c2552a3d24a617c800e923752a400749198c5662ba083c35b020e0f023e9c48700b9108ea378c32882712c4b94416d86b605b4100c413064505560aa8ee882db0d6c191835b08460f14100925902d9108e1ad96c524b2490418f830f08461f4c1e04155a21a113488c410392523ba2007c9190206055400788051b361b2403e834f064229b46b78459016a02dc076829104ce1b9c8ab90f5226e50bcbed911e9233003c0aa88050edf0d74343435586b61dbc191415586b60c8c3b7800f82060eb4458891928ea35bc4878f1d076225f45568c0118b6003c0aa815b06a9246608188b1075a09044878f1d22f60d3c1d88ff902b62bec58d8b110e4e4dda48ac15b1ff1243ea51868691630d6ca4b81710fa708040b6d75902d9192e5888b232bc22c1a211c4230c951a3695c9273077d12fe1d683b08207243c08192b11b3601f45368d6f016a03b414882a6890f468478e9293089a3f1c8de420587a23b2a0adc153001d040e3e9890f020601742439475040a415425f815b121e1f4c87a8d6f1e3a0eb48d09293089a483c8de91b509d60e2c9e18301061641947fc913702a6091c3468739214e225448c8914890f121c02e8f1d23424a4c22691bd263a13ac013891b27860c6c8ee97f714aa299c07a92732db912fe20491db0ba212fc4584915910e5a4c5894487a3ba1022081c15b121e1f4c02e81031e3a4684949844d237a14d4c6084c91f8e4c74275932521ae14f482a8155278603a418584871229271625e92009333113498e91bc92a7066c8428a8715160fbc544493da73209c4494d10d0892444a48ad8c109fe0644365819b151a46e454747d3aeea056a3ddc0b5018a08723b7c35b08250ba6988830b0f0d001606c82b505d21f4c3b787bb0009243e1ad815b2eea45ea486c96300b9240e275880891f719748d34413b136518a0b3c4132101041e18f810702cd23de2049201098a51aa019c03300623cc2345ceef1e3e1a2c78948b9809a0c8a458c61d1d9613dcbfe486f869e4c443cb48618e3a35aa425d3c309ee1872411d1771e0211348b447ad8e921d2c1cf87ac90330d3c4c48a6d0f2d20166cd83228f5b13dc49447ab9b365cd43d1d13306411e7e9498ecb0a6a12fc99d479d9e0245dc225916c8bf70f8c18a415fa7fa50d43a4415b8bf6056ca51815f1bd22ea46ef8aff022a1e741a78205196a04b47d5479d9bbe2bfc7ef8ba8840b052cbb480b3018e0814bfb86228f37392c0968cd282bf528c1e4834f0d0e057a3c4d6d30ccb5da43a643d3988e11f4632415f87a61994aa6815f17a51996aa68b1e87a72c547258fc919a50f26a5196a6833b216440c415f822a0fcca8e8efc82b706741a7835d02b637a45d48ddf1bf62bfc65a81ed207a0454a95415b86ba0f4c1a786650f360f0c16d878902be0d741a783c9165e2f9463684db207a045403388230f46056a1e4c50b22e20f223c4cbc7162a39740f687888f370d3c1ae83d303ca1e24aa6815e8f132c5472e8e4b19a63154285960a8e2358240ae466587a6255c1cc86650e22057e58f8e7917a6057c62f47118e222f9454c8b6d16aa142c096904f24725f7c00747118e222cbc26d8fbe8e231c440af838318351c461c18ada8ccb2f1c1c18d4087a731e47038e9d16762fc47428e6900ce07b408a952d2079067638883d3033a0f04078821d03af075c3a6419d8e221cfc1cf839b1b460ee40a5907b216e40c43c48665033a2ea23c4cb1f1cf207b45e9466589b6142c8ba8665302a13acb9744db965e04b467843d3877e0f1489d839d073e487410e866501d645d41e98eff0e8e1b9c8bd91790c92197c32e84db2e02441cc61916a8e231cfc59d8a7d1d0a21b47a1968f19f917ee388835b28ee17ec8fc83228e234f4c1ad873522ea1c446fd8e5d2a9a39e2388cac90e211cd66f086648e23525c9628e0719fa3a147348d690a861cbc181862b314d199640494b9078915be339833f25721c8418e43c9ab961bc21d8c3b10ade0cbe38894a317de0cbc00f83c9069e1cd4b4a8a79278e35e491286648e6b2fbc2a88593086a4ecc332401f8e22528c1e4834f065e29e400f87351d35007ea518e670e22528c59c8bef03da04541e4832f0f12048c0ac8fcd0f460edc425801f0e991e265f783831ace0c2ca5b92252766479c974477f81e614ea1e4d4970e22528c53c832f07921cd645285f326a63774af8839f0c4615740a28431886227d21e4c71129460f2226fd44b1bc61894c6683b71bd50cbe38894a316723a0c53c886d19f604b45f787351cce137c53c886d0b9e33ec397838b06fa3a3c19785dd2abe05d46b344df8e22528c59c8bef1d0629e44368cfb0e6a399c3bf84de8e6b48bc2ee87348f030b3437344df96723a0c53c886d09be33ea362d44b1bc629544fa862487932fbc6e78664858b18a412981ed0f3a1e7c3cd87a3109e217c3eb884b27de532cad2865506660cb49308613048a090c1e482c50d8a0c1c0e7850f25111dfe38894a3069e33ec5f7877f1ace0c2c1ac89d114da04bc14d8ea68eff2ce474d8e83071a4f447474735a96e) (ReplayFast.packedGroup 6 0x575ca05811b067e00b4ab884128237174c2ec85d7075a19849488881041a299c842402d8e3e1c844378a19067e06bc1e1400f801e0d0c3d5802c8093255c087402d80921d04026802d001e046c2ba855508a9046e0078049080200b42ea9223102e24e417c84ef098251acbdd811a8e83003c7ab87410ae91e7e46b87bb04c51d06016804908021d0c02e879f1d960f443a0479f8982492a3b7c8b51d8d15ce907953d12c501260078049080215cc02e85550b090126024886f005a10043a187679d721f4a3a0d31d2ada1c12263c6cd098e422a364c555009a1156aad840c88030124200831b005a21bc1ae800f08aa22dc02686830baa15c4baa881488ab003c024835d0d0615ec0248401001e173c2bb802d0e3a1152357c6f72fda19ca22ad26d0da61eb4947867288030124357800f1eae15d4024835d0d0600b4007955b08020d0c1a787430b9e0c8438f84550ece1d04beb87ac88ab11543644767a57e536c38447418da619ca364c6f72bae19cc48d88d688031e8c007402d80ba003c0248401005a0d743648235045e1a1c3a092230baa55bcb4f94e71d951d06024835d08021a1c01685848d93012420086af805a006440c4585a3424a4c4cc8f1c890f27dc6f2443b97ee04b461d440188020172203cafd15e2142457c4401801e0124243876f10de10040268791201615d42ea92a70f3d10060078049090e1dbc43789431eae10ecb4f8ecb080200bc80584070a6910060078049090e1dbc21d969f1d963d5c200900b0a6910ee024876f069e161400d83210e3e10ec22c4585809221bc4a184870ede0d3c01783d108b20c820ccc19904de372a243c04910de003c2438127002e006c2bb8fb90af6403c29a84d1888e0172243c76f0093003c1a1880500910d561aa8b2d0a0a2c0a024c0490645091e34187d28093012416b8247063e0c3c186873f145a07643418423884652a2223d1a11e3a11348de42d78e7e5a9a024c323001e0b5c2c280490d021d0496742f18f3a017216bc249001e0d0c16b82f90d7252a4c0d81d50f76487410e880d01e60aac980870885af0124125800f0d021f4cb4f805d1d9614d435d85d5080251744f841278f2215da024c24b0492003c1a1804905ae51bc35c94a930361e4421193e503aa1ae43dd921d043a203407982ab0e12049ca3242d78092092c124800f05ae0bc435d97790f22402c02482d705e2092c35d840d07a214d439f868716e10d56281850b16110bc6125873f0d0e525c920831f2376116415580891de10b5e00782d70e8651e42bc42d7801e4f94125824905ae1cfc343882300b90b5e00785350baa134454f404984920bc40248247292e0c7c131871f195e1162123c00f28f215da024c2f914f1003e007804300920d546cd924a8093003c02183ad048e366c40297350d9201f4a3a8d6f06ba0c8405a80b301d603b4077805d0d0e098c9c190f500923e7c8ab819b1121091e1aa800e82b7471471f8e692d863a72024d113221a111c88c400f801e01240ad82d70185056e458800f0092091c16b848706ba056a243c6b10d5d091e4588049048e35bca5482d70786255ca3a88d7110229b4a5f848685af0be402442478092003c12382d706ba0eec0adc6cf27ba1ac438480f323e2056c34142d7848e22c4024800f0d621abc024800f05261cfc16b46af877e075437f9452848f012400786cf001e0124123835d0d5e0f0c94786b112ed1abe0078049048e0d7414982d6879349b434142d7a1161a0a123c6b1078a1be418f82930e3e1aa20adc6b10d9a0764209870880930eb4024947502b635bca51890f1e3a25f487a82d721ae0f241db83bb2322455c1239137046e447c357832914d64152357cbf5180a2fe45fd83f30ecd0b5e0ad890f009235bca3a897d1ff224540d28a7e82b74f2c024c2d700921abc53e9241292e4094543830b1b560edc1dd815a922b245478e415b8532447c78e90551ff23e7c8ab919102b6034c7c84a8792ae2e1253ed2c505ad1abe16b95bf0d0d0b5e48783c906b601241dd834f001e017478e91571ff2056c2438271223e42ec11b912d0c660b5c3dd86af149a483c2049292890f2a6c1c18a7e8093243c85e800f07920d3c1ad831b0482017478e90d71ff2056c53e81a31f3e012414c8a87090e1ad435644878c664c8c2434a87a41e5f3c9494a7d95322a04545872926ed29e639f86869453094c6e548d7a57e504c1e14881910252bc770827121cd220687e917d21c11fa61da874a872b52fc4a9416d9bea1cca007c16d072a35bc00796130d72492c3f488b711024eec53682d291031bfc8f888d68fd3003c1ca8d6f0fd20e643f0439582da366c1ca43b9a52601721cac3b9072a05b400782f91272092412586b9110222da3efc9f504e21f7a4facfd502a6406a48dc6fd0dfd0ee61dc839502da003c124824b0d72528c341874511024eec32e891b06364c8c494d1a700b9246e1df924113e922068f889a101e61bfc90e87bb28d614dc0e882912e2a220237fd1f124310ee61ca816d001e0bf41dc86ff0df20e5e8f6874e872b05b4007891b10de0e5449483c312ae4a3ca5f83c31272092412586b9116e205c16c84ef072e5c1415584c32a3d0e5e35c83ad072e275c28c80e91451235e26195d68dab5e1c8a94395801e24a41e1816d12360d74437831b251e))) (q (ReplayFast.packedGroup 6 0x533ca6096952e0e06c206cc535000a0d6c1a7800f09d203640e083d9087a543c84586a5098d0706007834f06b6001429a83b901b313a477193190b9a124c8f9802b2d5d001600281d9057a0b0c4e280d9076a0eec1a786bb05ee48049d097f5237a435c8c88f1d1f3e447c8da8fa30382014c01882c10ec5127e43783d2858712e47f242bd81b2134400280d9077213ac1da800f057a1c049a98808857b13ac00280f510de003c0fe97f283b30364002800f03b20b0c204804d0aa220ec17c85350f5601720ecc0d9000a0ed41dd835b069e003c1d6832114da0c346b881d908124f44085908f12fa435c7fc82bd1e390f4e17e81fc83b3017422380f503b10b0e06c84d101b200141da800f01ea0ee40ecd353263506660cc8ea482f30f4c63b40d9800a0ed41ae868324da1a1a002c0d9000a0b0c0ec817906360d6c00794ad00ba1e7c2649425088d036600283b7058607640bc886f06b60d3c007857d0a4e1adc38687450f76487429584b1225a1f9c9af8a771e3a455c8c8911f236a470482a908f01b213844464005800a0f0a1f3cfad30f100161a7817924e60b0c0ec800f075a52b41f380170056103c02e8f1d22ae3fe488f90d7088e4a4c138815726ca192400243e786b6003c0bc834f24e60b0c2be92ab297e3c748ab8ff9223e435c82a8fcb037e127a161c35d0d0e1a0c3a0835d0d0e07641ad86b70e8a1a0c0bc831b001e0f0c1f38709058619743a3855d255616521f3c35d0d0e076443783e7001d0e567659315088d07660ec83950f3e003a24fd2852e1d0e560ec800f1076102424f805d088e05e40c4834f06b6003c0ec83c324e6127c43787e90492139418d83ad0bda0e54b4a883b08123fe486b8f1d02ae254a1cad7730be214e407483950aba043cb438190872b20ec1d69687072913962728938872b102488e83948fd3127c0bc800f03b220ec204834f07860c6c437835b0492092c02e84470a661ad48f787e9255653a4015936529821c8a3f4d2090b2a57049b245338c661b4228fc8cb1fb9141681d8ab089cb14cc28f8c3513ae5c1224fc1d9001e0d74282868683b30d6c0ec87e9093e4874451893905d1127e3f481d902f20d3c1d6849f21760bbe17490d71e3a3fe48ab911f0dd2055c177449f8fd2076417486d3102d0ba629a84f083b30d6c0ec921d114605e418d886f06ba003c34186870492092c9dd86570da10b0e3a194650e1107660ec817906360904437835b06ba0d3c00783ad0d061a1c37483c324e62064204824904961ae417488b70da252fc2ed86270cae1964a6096950e1216bcb8396ef210a066c04380cd14ce127c081893d00ae3c7c7678ef31e1a3b6c16184e52e1120660bc831b10de2064439d75516b52066007817906ba076418d824b0d0e15442bc87430d06519438492110786272415583992e09127eb318ba883b30d6c3f4849f243a228c0ec84f18812134224fc7e902f20c6c1a7800f03b2102424f90bb223e3c748ab98932341127e3198723098e218429a858909e246d48d08609237a111c24f8dc883b305e418d835d03b2003a368d48912fe00ba0ecc6830d0e076431986d1305d047607d811c900b3cb47958fe28fd305e400787bd86361eb677693c68f5715dc9538eca8e2b18cc7c144ab8e2a165a0bcc17923ba12aa3cfc3b726a512ae1ae84ab0d0e05e41ad834f001e20ec1908409061e01743cf821925f6111c8ff90930a7112ae1ad8179001e0c8418784ab0f3e1ae48bf479f87864aaca074505ad121a0a255c00f06ba1a0cb448178879311f42554179869e003c190835b06ba05e44378d71061a12741d6879f11020f24778804b097a1a1c7cf8f1d22ae447c0678873056a4a6225ec6b70e8a12f438697d70e110f261ae835b06420d3c186879f110201741d683c90d0e111c7fc8f1d0992630486b9383057a423a1e4c35d06b605e44378321069e0c3c00786b70e8a14141e187bb25f60f24ad387e70e19141695585052b4e1d1c56e47678056103a364c68709a1141635b868300ba0f9c47d870887cf14ac0fe437586ea140c2858c4486eb31ac2828c3e82f30c84186830f06b60d3c0bc840906ea1e7c1e18881243a4bec53388a31e123f9c8cd9183207e443406d815307cd0dd62048721075a0edc1ba8edf210a22045334179869e003c190835b1ae21c8443785750aee1d0c778804b055d003e3648179001e0c8c8fc83c504121ef2364c179001e0d6c6cd807b00fa010c5368017041a03b4c5a83c282f3528c00791e5001e05e4357c41308125de49118f5f13f215d2211d61b278505e60bc91e5001d05e6007817908465b1cb1484ed0a7203a4b95442382f214d4268868702f305e400784230d5e3d7c36485748d5f05e499c8408884705e400784138bae1764204417982f222da083c209020d10060d594be82f305e4211841302f305e4200800f0bb2496418f868d0e3e1cfc341805d286e1bdc38186af0ce60f1421b97ba82f30d7434181790983272c02e4179801e17642e987030dee0d7420085cd0e861304124824b02f21d9cab883c30a6e2684064829105551d9e2e985d90e865c14b5f8f0e8e830edc93644c193221a0a200c3230802104e3a1886f0ecd100619194a3001e1d0c341805d0236469c32e87e90e11046e190871f0e4229b4a5186830ba617642e686f70e06) (q (ReplayFast.packedGroup 6 0x13a65f58e7f1d1a280c74b440b8116022405780b9123a086c20544cd89d21332203c6cf080e26ea4c8cd631a9634cca638d4092ff39fc7318f5b1c710eee1dd8e3e88f7398c318847a922f36ec6c58da5298e36620adc40900ba14d40ad48f597d62f4c48b8bc691935f8c3a648c5918a22f447a88c892fb543c6ba497795b6358c6998d4113da2e0a4b5cca31b76362c6cc8d111b5a257e1fa86290e5a0c0c6fc49578aba48b24a9cf4b1f6e3cc2491c923158925461c08d4092472b6c1818922919f17bc4b58721119d24e632294270c523a7a491cac516162cd458f8b150e5a246e314854328e124567e39292921f2cec5858b35163e2c9c5978b390a92177cc65490d87ea58c2481c3811a65017e0a5874f018a017a47fc5f7075519969a8866491f73a6c72e95972bb923de1d5895c91af0e141c08b82919f0604b8f48cb85a21aa43558639092522e62ae858b0ccb4aac3a6448992ae19920eec19103b607743a643fd8642262438f848907fa571a2ffc5ff1e5d22d63a58407a67a1d221aac355080d22c67588f3f02a63cc2001c3d7000522467d780c730fd2236a99873290df11bc1dc45af8b5e1d22411ce371cfa3d6c73048198c52194a2dfc54507ea16fa40bc6dd2e3a4e5c3a548099a6e4c4c69447e98bf20b746ed875a8fcf0c0c31494d68f5718a43b1479f9a7e1b242b5479da6262dccbca8aca8edf34c49898d3e8ec71514a6c47419a160e0c5c8473587ea5324a3947159b7e0e046b347058436188a277d0f909dd1c0621a8d708de71d0c47f46d5886a35c438a4013900a004c0a982ec898f131c81c46c9970234fc08a8ad88993132459d468d9b7e0e145f745398a72199a1f3c3e70ede3afa226d0c521a2113476d415b82b613a48cd467da86a3f1c382466f8de62bca333d8cd04361892328d36d2426578a30fcaef07022b6a2f8c6290ca24fac32145ed9b820e046b4456f8e8e29ec1bc452ba1c65ef2293c5092f3513c672e8e690a123852277cf89231a462c7838f0289d30fc41f98e1489cb171ca8b44c999fa04b474244c791863c42260c1d325b112f633e9190897327dc3f888ce896358ec732448f8c7229d436f848f301d127e36f9642892317e4bd0854d2f4a124434f8a4688f72f1c72a8d411c2a62bc725444789124d3a1ecc42f07ae302433743d3a55a47cc23443bf9c7e3a844f48e6887770fd473442f18cce1b42177c53b1ba90ba65f883831ad10b5e5f88e85167633f46b48e9d071a3a42007d7e7272211aa000c001001e0d6c6cd807d008602d40768a6d057b0c843908201854e0abc35a97e8801f08040004005a6da164a000c001000a003c15e946f12bd0b0e191824b13e100b60168446857b001416b4001a92e0004002800f057a0b0c7dd83c5043207f2161c2f905790b061878144857b0004002800f0e7e0bbc8ee868d0d0e0af4b6e883b081262ea15ec005001e000439f82ef0d0e477417b82a127ca102402e88230a7213bc4524001800a1cfc0004213959a07b45ba41d9967a0e0c5f94001a92e000208dc47b0a65000608d81d904263eec0078001097a00141e282bd27b607f429580e509950af6007811b03b2001410983bf1f760b047d2421385f2076608d81d9057a0004002831f0382084a15ec08d011251ac15e42138e6a1b220ecc0010586046c002890303b20c7c0e086c883b30054044808f243e132a000c2c30236001400782e90002084c1df81d905831d1c4918dfc84270b0c174800107a6003a000c2c305d20b04002800f05e200041e291ff03b1000616182e905821a14002811b24820c7c187830d0d760bc402e800f0e425abc38f896314aa23dc1e2839d20ca084c00081d885e31a1417898152eba1d22178c00505e10bbe002832285d3005401380af017a51bcbfb8687081e2432160c00505820c7c0078721061e5abc174821303f90ba622c871f078a0f0437c856e8583001416042c38236001400785d526720b0c15e831f038253fa161c11b000a0b0cbd389508587175499c82c18d0e116418f42bd8d76517211cc68708b1046ea4b80050e7e046a102c53514ce0dd48cd4171842605c208dc11b0a6a001411c868524820c7c195805d040a07044114205800a08e408d8685040a017211cc00502360c7c3438459063e14d402e882311725de477842058a6a1e720cfc747033e2e8a0ecc31f0e42163a0e0c8b91de1046e17c8005078a046c109800f28de07f208dc005077e0f140ea821d015e21b400283bf078a075410e80af001e046c45c9023063d046e0078005077e0f140ea87bb25b24874451880d04725c0416e9883286e30ba06cc6d51de500b6102840e800b00b48f28004805b00b41dd800501b2104c513874481b3001401680d90776174c312861f01ea1c04276853881b300b41ae800f000a585424f868705d100b600286af000a003c923802d09e20d74343802d09821a0a016c00f000a21bc7f6800510de0d741a7800f005a55c41e1931b2dde53042ca92fb0052005c18786d100ba1a0c949402d801e001492395d7069e0eb41db802d01b24c6c074811b24e60bba08dc005064229b497696d081b30ee4016c3b701b214d4002835d001e4c6434186f70dfa00b4948865901d2046c18d9489036244fcc5a411b800a046c29a402d876e00141ad834f001e00b419092730ce6) (ReplayFast.packedGroup 6 0x1af41458267223d1fee6928d3f1a72084cbd747e7815a1fec3f3885d91b25524395838317ba2d545f28bd317d62db42ef862906065d8442e87d910665e5cc29498f8e5655247318e5d178e334c7258a7d1ca923665c18d551a9635744338d408fcf02b43fd87e7131e23641d688e199b21ccc44a88e107062c8c3148b6f2ec22d945b18b3516c12dbe2a2854317912c8e5ef8bcd166a2f5a470c383177a2d7c5dd8b231781236666c8733112a40e466c8b9b0b820e042a197610c521d023f3c7fb015a1ad445b86cf0bb6238446c86830a461f9a4c7c7fb015a336433f898f149b1ccc44a889d1062211c51d83ad16b62cbc5264b5b96f22dec5bb8b358bbe1eba597c5452da92936399889d108e498cbca81a1034a29341ad831f021641f2526cad315a257ac5674a3b9a6e34d45ba98491a71263e0568cd90e66225481c89770c5254c41208b9b0a8628ec443497796fa0e1468547fb815a29343fd898f065600844bb8923924627b66698cf716da33144f68ac496372c6c58a492386061cacaa4892316362cbc7158bb91c7241fcbd64b2f86060fd493d8629164b0e0c5f54b1b8e56398c7258c550f3657a412987690665263e4f487fb949a02b466c87fb131e07a454c4b11a626085a54cc21715234c4c1c18b5c842f0e0c5af40218002085c010835b28ee0e741cf85290fe217d43114a8398a63174a638c7083d30c0c399889503d20e0c9898733112a278c5d989a78a8a585a0f4c30307062ef45dd81e91781208e40d88231ca62c8c724498f99b229344c783011347202439988951346151498988870c5234b24d1cd3b03d234d24c7ccd9149a202466c8733149a04c42a292430f3904c644a884f026234ea477c71f080e0a1c99847fb949a02b426347e78e12107e179840685730ae4399889b112622743b287d7104a211c20f42cf99b21f9c3998895112622744188825108e1072162c17b0f5207d413a82c502ea2a4416787fb17950b1683b900704a6374213acd571a8a2b4c12987fa82b31cac602827518c902b635a8ea70d6a4f94056872b13d20004195834316060b2433f82d702b20b1447788f187062db2477c4e306060e0c5e98beb1532152431488eba5a656da271c38317b90b167458c6d17ca33c474b84db02ea138a0acc72b1ac6306c6478b831aaa352c4d389a31aba2b6c0f6812d2ac60b140d0815884eb31cc62f8b550c5223aa056c6b527ca02b41d6800106560d0c5819863059219fc13a88bb8f521f9c45d838316d62d843e18b5c91770e0c5b147e7990a32346418c7f0f8714248dc47a9990e1e9e1c18b6484eb618c66c93e504ea0ae439988951136224c44e88310eca1f5c4128847083a0c0cb9e841f883e0e0c3bc95b717a22f345d68cd530a62e548a34779952e22ec0e18a88883f0c0c1c18a8f17ae609c5e4441d860a10745bb95b715051076c248acf1a4e25946a4430595a234a45bc89651aa50ae63998893104a0ae4182838314fe56dc5a4430587062d2a15ccc11181e56dc54d427582f6336439988930fae09d4181838315220b3cc128bca84eb24046ab41f597aa0e0c6a6417b98260e0c5a640ad8d6a4f942e08cd90fce33643998895015a0c0c0bd838107062e2c5c881e98a92585a0bdc381131d02b666c8b110e662274423889510622c6c0568b6f30923412056ccd90e66224c412889b10be1f0c44a838511e223bc5bb8b7d0a92177c4e189670ef256dc3148253110e161c0f281f503d203fc0bd841f083a2a0cad2830502461e9c3d481690eb202b40318245057209d258dc3471a0d2c4666c8733112a224c3eb8b1116360e046d78d9d164718a47574b1b9b4e292c7434b119a12271e1c28b7a8fcf1f9c5888c11180e303c4e38b3e96232c441c08cad12ce308a588c38118491f9e6308c1318b2319c92e85490fcd2c0e4dd86cf15ff0e741cf851d27752bf61b0917a8e572bf466f872b19ed2bf6396872f1cfd2bee60d838316a909ae6368c73180a306c62f8c5516aa31dc63286310a8609aa57cd3ef12fd1eee33f917a85930b2413482d50f752bce1fa8e2094ef29dc5dc4af198ea314c2368c5c95df09a4b709016959331546238c73298e317a11dc267046e08ec9984ab7987e4c4c6264a9f9816303460a94c7181d29f6314826a94f705948f8846a94f3524474d4a7797ba2fbc2dd8bd294d72ee45f78bd32cf22f1a52acb0b16762ac459a8ac5165e291e35f8631089d1eee3dd83c2871b3a6c1c68b3894533a7c67d8bef145231da23dc47b1ccd278e9898bae877f04541df40c7818a031c1cf89e2944f399423e8e128f3f1e7c5898b2515b2531454b479f99b2289c3cf8e492f5a2f423cfc5490f3e16a40ba8b5316d640cc5f44a279cde394c81e8bda871b359c7418cfb17de0e34747405fada65da402f4a0383223dc406280c7073e1b1a4fcc3b7240e1d32060c0c12f5d272672e83f51c6525b64e48d9883b74d4c4b681db114d250e4a18ee493e302e47f649c5938a1b2a4f4c8d7172e0e0c68848ff8dba57f4b8e874b050e23fa4aacca31b4a36b46df872f0a9225521abd44b06ad27166788e791aba36d439789c49207240c6c549d79946362c6d28d111b5a36fc6cc836f8e5e0dba1abc5ef0b8e541c1ab44db89b639e24e5c79b162927261c28bc6938b616c2a189a186064a6a4ccc9511b31)))) (q (q (ReplayFast.packedGroup 6 0x42441cb86bd0f3e21743268cd908a20c0c456c7331136224c42f87d70b7260fc9898e3490bb33643f3885d0b9218ac446830317ee2cf45fd98af17f9223652f87e290bb313c6248b471872324462547e798a2310c63794c718b51e7e66c82c58e66226c52f81e99ff634f20cec05f058a06740f489070d7648fc42e41e993225c3446c419d858a1cac05681e902b20cac02f91dd018e008425f819d124617bc2e3894908ea27b4181879f115a18c473f88b311bd1e7e7318e690c6324fc4ee9600833b358c6478b831a9635046b48adb2c02067481e42c58fce02b402f815903d218c41628cd9111a1e7c3998383112a224c2368b608f3f017c0f480ad0c62056416287e70f3e223666c873311360e0c10b885f178258045e247e7815a18c402f815903d20b14bb380ad00be07a43188159058a0c9c3cfccd9075a238c35d923f11c10c9e1c18bc2858b336433f82c5064e1e7c24ac331092a0d6c1678479118634b2193c67f19b20c9c3cfd70d14990b161628d3c8c6302b402f815903d20cac010863123ba33643cf88e315311e7e056805f03d205648ee832b004218c43f3838b0f3d1f9e66c83831e091ee68e695332c011e7e66c82170e66226c42f879f2c022dda3cfccd90e66224c3eb88951062206c7298a270f3d16e62dc8e81066518c68ee8cd9064e0b1424a8c8316ae2acc2a19794892b1ccc44a889b10be1254a9f8d2c892b18c4b0086c9316234c2162c88d05890c9e69e8d2f1abe531c6a342c59a7e3204b008d3a83d32bec056805f19b207a43998895112622744188847058a1aec91f8327092a0e0c5a3846d169112561c18b50864f304c6078b3f30923042162ccd90e66226c3b282c51832304c60b8c151fa6302a0f4c1d902b24774056805f0656008424a80c719b22a7c31581e90bde171c4a4847516e61ee45a78c41064e2aaa3dcc7b90a864ec462e45c98a8a5a422cccc0d167e2a6c59797948b03352c6b38d412cf234ca288cc1b070230b20acc0ad0217013c4f4405f815a042c02f88b70d72556c9f285c90a220cac1a182f9072e1af40ac84db09d2337c67b8b6d19f633146488ce889d3136c1c685e714be20d427444db9ac6323c2f38d6682b331b40ac8c1a80bf02b4085867f0b0227a41d6834330c60b2402f8afb0b32194c1d88a55164a18a4129901d09b6132435f844f2ebd194e6b18d671aba35a45238d328b3323c464745818a220cac3294511821627a2167c26721765e2a15cc25317d60e146dd410b815a013c66c832b0686618c32982c902161ae476a82f92df20ae41cb86bd059e14442c0859904ea193652f950284eb2b046728b6904ea336a2cccce119da335c5b2891919791606399889b10be297cc1f838317cd1446399889b14be1252167c2a5059e321c6418b57156609d464242cf859e473444d889314be20946a88d472b6e2b5a1cbc6b900024eec5c58531072e1f82167cd4d1ab22b4c6ab8d450a2234aa15cd6d30296074c3f042a59826303c59f8a9b182209d60f689c2821702b4027832b0ca619fc66c986304ea042c3998383112a226c5b48b5d16d62d9c42788650eca2502085ccd9009e0d0cc318275058a0b2402f97ff000211141d683030e66225444d8893113a213c3b287d7108e042c2cc85c9054a19341c18bb30ef22fa45e691471f8a2e5466a42a5854a0e0c5ef42a58e66226c3b2885f112a2194427862904a6532cbb096cd203a160473a82a51ced042e027805f05920eb415c810b0326280c19085571d750b16399889b0eca22544328383092a2d3c5a98ae716890ae6bff8cd905720b1213ac04f0686017cc3182c919b2246c3a182cf04ea322c6438b571912323463f87e7156509d61a19863152209d43998895113a213c4239863068619346b08ad516fa2594696464d8aa6532c75d83e50c992a466098c17182a2cfc60c8a9b0fce302a167c2cf0f5209d4609491b809e0d0cc31805f05921d147538a03059e0b123f3c6bf03da0302329c7ed0001122e3f88624815b194c9a186cf13762e2c05689e8847731cc62f8c551236311a056c6530fce26ec056848b19b208ec5bf8a9116212e2e57f8000952333645484b11962232da5c2cbf911862fda5bfc38919b2238c5bf4b81a6261ccc61d8c41112a150cb0b4b7f96e61ccc44987d730a62dde1c18bc096e70e0c5a3423b815a194c3f3848b16ee230c5b9833119b208ec3999313112a302c6938d2d1036094c81e8b71113e3c425bbc0ad0d6a1f9c2d5865309160cc411d86cf181a34ec69a8d3904a6475444e884720724eec44f84ff0426184a44fc35b220d194e44f86530fce02b4b868907920e0e0c5e98beb298e2ee2456cea11d0a0eec456490787062f1a44fc7e7015a194cb8689908ca702b43f38653113e5c3466c8a98913f194c66c80ad0fce227cb8688e38e6622541c1953f175a2ecc31488e2913f1ad42d5970d06061ccc44987d72e7a2274423889b0eca0e0c5a38bab177e2eec5e08907178a227c12998250385194e05687e70ca65c341984653815a1f9c66c87330ca62ddc44a953f2e1a2dca5bbc0ad0fce194c66c8733112a5c345bb97932a7e349a5bbc11519b21ccc44a867f16e22ddc19181a10496069c0d2907d1f0a12bc85c4b7786b6131a5b8d53f1595194e66c87331136217c33f8c0d1a76094c314865314fb) (q (ReplayFast.packedGroup 6 0x3fe4f480ff00be013c31986dd102e57fa07fc9e91a1e071407f867f0b82013c8e687411136094c42f8a7d307d03fe027805f01fe5a94a568347207217041c083850a8a1ca48e68b7d112654c43148e6d0ec103fe0e280ff0b820b8c39495c5070a3c441c0850916f503fe02786b500be15f430388a526a617cc41d81db23ba1b8498681dd016606ec0ef867f05fe348c3fb81c501fe1d047889515207103fe171913d2052456c83c915106c203fc2cf814f0bd2535409a41c580fe04666038383168101fe1c08385167d017e02f807f1f4a49b436988b703c602b41d5946f072d02b635c80b505e60b4469182ab09861c2203fc05f00fe02b408c81f52e1a16041c18a6a82d72bcc7254119a7a202b6056807f00be05acaa488d907020e0c4f48bdd17ca2f4c5b68bc70432177c181872f17de18acaa78887110a0fe44138841104220dc2c395b72bd6182c2b5959d137a071408c423baa923a3c72a95dd1c55086635a86dd313e5c743a584f3073e18120b5c0ad00fe017c23d88d713d20d0cc3183b105ae05ac1c184e317ca2f4cabb8bb882d72e0c6a58d5d1aaa2b6c699847d1da502b602f91dd054a02b47a385ef06ae23e4000852f043102b6056807f2a92017c8ee82a513d212fc0b581c787062f745e38369177105ae6a095dd1a6504ae63b8c0518be3154632836f188d02b603f805f0b9e27a4000812b135202b2095c05f23ba04ac0ee85cf00020d0c0568789149225e448e879714ae225c473412b8aa63454690407f848a071cb86807f025633743998895112608ec1c1876e825709140e3970d02d601fc095833106a30e0c38b412b809e1ca4399889b113a1d94423812b070609ac19388c30a862eb2193cbab135e2efa095c733113a211c44d8765060e0c9c3fd8d25208e34e41ad97af03ca04aa193c73311262254461846d1a5d091602f81c703eb1ad436e989f0b5e1d120e3c16b00fe071c02781f506b60c9c1a88383048a2da45b087270e66363444a435186a2321a193c04f075a07d41ad87290e66225420e8383048a36341938be1179e2cd45ec441d8e521ccc44e8847112a20c451d8b2f16b6498c6c681a51ab235444e18d4683eb013c1d681f50f520d441c18b6316c22cd45af435199023214641886716ad07d63948733112a224c44e881b1062209442381f507060c0c12287610c562f8454a8bcf2b6e2f620fac72914762cbc2b58b5b1732045456b41c782d6017c31986b50dba1aa411b83510ce610cc3a487dd0e9505ae02f81f5000205ac7a38de3043105ae02f81f5038e00841ad889902d5071e02f82a500fe47740e38383048a09ac54c872716c109ae39487331e0a239444a424596de2eec2a48bbc838f477413583070e4e1ccc44a8893038e11442368c80838f1c9c0f48809285a554c12281c6860f34d44618d26838f2194315854908da221c4c28d25060e11f41f581c6854b477431986b50dba5c74c4f85ab0e9616d434e41f591fe013a03fc05f27a211ec0279863068601fc0fa8cdd0e662254449889d1062209442388bb054a10741c18a9717b656dc5e842a59ab60e0c5f141f5854a22ec8e681f5112a226c449889d10621d94412884709be10741c189af1759137e6a28383179507d63938733113a211c44988250fae226c3b288951062013c1d681f5083a0e0c181973d0ef256dcc218baf07123c8466a41f58e4e1ccc44988250fae226c3b286cb03ea04b42a485870bba1d243a686bd07121bbcc21832d1ab209b4a1642a5854a0e0c5a28b4d16922d4c3e18b4a89b718ac757447b8c661ad436e989f0d5208dc82c83510ce6115c438981123e501fe2e793e50d6a013c00083430f1202b43cb807f070623b445e968f12150e3649088c12d1e24d2162c7271bdd08662f78517043223e2135c5990e4e303a11dcbc517a211b45f6419d99ba2c249898b1282e301cc0b8416d89e660ca0accc13167e501c54d40ad89be1b1202fc0ad00be0564195819d0d720be41cb86bd0db223840b6847b0476136c135891f071a263c52f84e9103e1932135c72b04d6334c66f8cfb2cf23312135c30304d6297c2f3881f12fd09ae7338e831d3e150c162423b8e5609ac6028c1b2e1a0c0c11d447b82da1cac056805f02b2067419582f9072e1b6447086bd0d7247747c3954904ea136c23d852314be18ac40f87e30606193666f8b6d207a2b12291c4511d3e0c0c162c2530c524e8a13acc4718ca31dc4748c5482db0564195819d05f20e5c36c88e10d7a1ae41d6805f015a3364326816d058a1ccc44d8523123e1e7c52f827519d91e7e66c873311261f5c44d885f112a206c52f830319b216e4c1f8b231cf640f4598452399b21ccc44d852314be04f609e8cce8a47336418187331136297c66c88ac858b336419582f9072e1af435c80010a461e7c162891f165e2e621cbcb8b072e0d6cc0d479f85f21ae41958c811a7634d443a82530bce090435e9613072e08dc44f45239a7a357c64588c30e6634bc44d852310be4eec35e983e82db19340568cd902b2067417c86b90002017c0b6862b0f3e2dcc42e891f0a4617249dd86bd111a0c0c0ec48e186b6298242eccd9170a0c0c5c0479f981a304c6078b3f1186219c605891f182105b666c8c51182e31bc62d8c010c5205b2326c0ad19b206740ac82f90d720cac02f91dd1f0e) (ReplayFast.packedGroup 6 0x14c40ac81352802007c048805f02160b5c15f41598d62514a09acdc311a5046e6998d631836323c6aa8d6704a611f4882410b803e017c41d810b002a02bc05c80bb11324d0ca3790ab00ea013c1b083ab13a626a44bc89b711cd042e00f805f0aa220ecbc7810b1f4a49b436986032c96046c1b083ab1be202d416581350e12556cb7741358aa21d0c9978f830ce607042bc411b80020bd433b8add249d042e00f805f0aa202440008b0301fe07f417e80010aa222dc1cb8af52c2651ac7e7824901ca1c8c4ab802f07860f740cf4091803e024408540ff847e234a048c40713761b3c05688b6803f017c07f80010122007c1ad824500be03fc000809102e2007e02f80ff0002024421a81d9003e02bc05c88990f2e087418f83c10e421c7c255401f80be03fc0008091086a007c3e78099134a1c0410c860313d604d421a86dd0d660ef4145811a826b1aec294940101424a744694099873a58d2048c0ff01220d6c3dd409181fe017c19582d70592007c09a81dd00024c9c04882e90e722254449881b0fae071c33f809917d22d4c0ac8b6a8133206c1c181c6812303fc02f832b05ae0b2400f813503ba0004993826b085a19fc14181a103be0e0c0fa809101322d8c5b38725042718a4109953081331ce444987d70e520c0c10b83050e72224c3eb83030e525cf444a881b093a516c0ac83f907da0dc45f38bd720e61d8c08886270c5e18fc3ac877701320cbc125802f062a5222197c3fd014e3daa09ad6a5026909ae33f805f01fe000400f932706560b5c16481dd0506068413581df0706024639c889b01223ef45b340918e520c0c10b8091064f18ac3b1428385062c94314832707062f745aa8b6d0a8a1cb4bb087d902b10c9e5e38cd318aa513c72a42839ac6306c6478b831a822b6c12981151fad09ae02f80ff06560b5c000801f264e077433f82c9093a11142be81a103be0e0c39c8895109e0a0c5b1826b16cd0a0e39c88930fae1ca4181821705060c160ac8a9285071ca439c88930fae08b4181973d112a206ca2d815907f20fb41b88bd720e61d8c088862f0c7e00443ae875910021f343bb842505060264877913105323e5210bcb4f0f562d2a0efcccd0e66224c10b87d707062d1c0ac8bc083430b240ef82c90e72068444a8b7d16f2213c135c7250c524fbc109ce6d0ec5068639c88951136206c42f81a115665eb464241a190360774394821304d651548398ad503423eca135cad11a9a353ca0386292ba65692109cc1128aa2a6a0fac2491add077e6068d3b16ea34e45668213190211e41299407214a177486a41c79aa634fc364907281831514181872d04a64e8a048cbd70f722d8a00fc0ff0002017c06081df283e0ba407f805f03be024400080c1086a07640fa826b134a35cc2499833038e007a160d7c9064109ae5c18d5d1a8234cc56d81ed2a7e2104bd741df81fe0304048805f03ea077c1b38383176e230c5e241f580020d6c0fa8245913251e497441f5800205c64d2835b02e1077e02f80ff0182000421a81df048a07d42fc9528848b17144308d6e83bf03fc000805f018210d40fa85590bf25e842cb874d28ca077c16041f58122017c07f8001018210d40ec85db0e8a07d41a887290e66226c44e83830eca211c19389e30a8a1ad413541f5800210d40ec8331239a227442381f484331d34a608595073e52240a241f58e521fec3ce90570a8a0c120ecc5f305ae22642ca409180be03fc06089a5000220ec2a8834330824ba436a924f1dca250c3808913278e180c44c874300520904a4483e511a614a415586270122598c19781d91c7e0f2474841d983b20e0c5f28527177107666ae85271a65030607f805f065619fc06081d903b607d47348bf1077e2cea0fac0ff00be0cac16b867f03b2076c16480c115f607d41a38b2511e20c0c396838317ba2f1c2df8bb883b3030433f805f0aa22c849cd81dd03b23a847488cfd1ad22fc4a278c7883b303fc02f8b21018215449cd834306560b5c33f81d903ea23c4592867f120107d66b18c8f170635746998adb04a607b428486532236429424f877e83b3077460d8b55188e31b46328ab103da14240ba906d211a627490c40c180be03fc0ec80c103ea1ce444987d706ce0dbc2fc874d07120914c29821886df017c07f832b05ae19fc0ec80c106ce076c39c88930fae07d416481dd048a19fc1c1815917d10d9e69888c31a7d030602f80ff065619fc0ec81db01820d1e2fc81350e9a0e7c16e938b028a00a400b849083b700041ad8171093e180419a8de10e9257c42348b9f08e105c60b88a74818303fc02f867f03b20cac16b85db0e8a077416480c10d6a0d1c19881db07062d9a1a3c729239a2254449889d109e1f5c4238347070605647828bc12f3e2eca1a3c7fb092a07a2060c32b01820b5e00088a526a617cc16c839f0fe237b431189f3098210c2122c38316d508661c18be883eb30641c18b5283b718a40fa87a707062d8c5b481db16b907d66458c85190e31fc0edc6bf08fa1424a3341d98002154419593c71af21c8c190862702f70904b31415984a6614c1b39076818307640ee872902f603041c18b4f16962d1431491cd0a1248a484788950b3a5d82060cb3f1816056454d85dd03da1d2435e80c0838b11f431841358ab217e4bd0874d05b21b9c19a84f52f21))) (q (ReplayFast.packedGroup 6 0x230c3928cbe84274c4c65f8213197509ae66889af196d09a667587250439076e19581db0e5215f41958733112a226c449889d109e206c418885f0eca1f5c4238269060608b4b9e836d06e209ac1419313160a38943b1907308321514315862f0c5a045c0888e350eb2127c40582a324520f2c2d142a38bba178c2f08a0f019a4a22141ce61135e383a135ce57262638b2134c001088a0eb41b38245135e34b46928253307e532c1f697cd070e139c9b542458e52417211fc10b170a0c0c3948733156e07040ecd31318821eac61e41c1913a211c44d876518a626bc61c410780be007c0838131a48608241ad93cb061e0f041e2829f3169041e08381f50042017c00f819719b21ccc44a83ad0262070410e81d9262608e665c8b35197507660ec8cc9196e1f0c663421d99964c4c65e41c199b21ccc44a88930fae2274423889b0eca217c4278303045a05c40f881c103b107c6181931303e2386c3d58e1683e3150c3d797610bbe18a471241c18fae5cf40e181c11c8a382450d8253307e54c4a6597af07d60fdc19984e7048607c441541c391aa070c58041c1904a1f5c09695b70666094c727417182e24c4c71687ab1c4505c65868e432e226092098ccd90e660eb440489a3060e0c040988b3520ad041e66c802103ea017c1958001003e2a7c39981c1112a2e141818171042e0d6c08382c300e6123a10bcb8519b21ccc4498825156e14145c08dfe82e320c43f3862b2ec217240b88c4f1896166c9d841f580be007c00085d7249e33641958a7107ca35e419082412855008602f8001003e48f401080c78132378ca258a690bee2582010c01f00be05fcb42923d1fda174c10880c700421e1433f81c103bf4e7498b82a325fe1ecc957839d04d1076666c882319a107065418c44818f017c00f923d2d0a084400086e90d6a031c9ce809d05464abc1ce84b882ff0d0c1a541719892314461c85bb1895046e35f847d28cd017e00f805f26561ae43c2985d02e205fc0e08fa524da256c0f1978f075602ec05a82cb023507064b58381033f34cc6a08d5506d2359a0b8c05f0382007a085cbf30e52410a080c2f30df222d202fc01f0216017c08081710bb225ec054838f0dea06dc00b802b061e04340ca89890e46090431984d307ca55149749549033e3664aa78dbe833f25441c0871524fe35520b8c01f021604040cf805f03b214440b881df1b8236b46c58db51b3236fc284847d07ea129c4a5979e83bf17b417183810e2a34cc6ae8d410a12581cbcf41718c661ad40b841d980be007c0858101033e491ca0885d708f629c41f285ed03b23444651830312a907661c087151a6635746aa93bf1a95068663c8c4718da319462f93bf18ed067e2e9820b273a417c0d941718dba205cc4f91f30ce5040602f801f021604042ec819f1b7636b46888ca30c520c0c39681711b321514442927b106e0f94435419f871e067c6b48cfd18f23a447508e6914961cb42a286291341067e2ec897b0dea005c0158989048206840cf83811ac5067e17193ef10ae0e043e291c7191d040602f801f020236ec6d68d111946362c314872d060605c46cc854528e105c66518d11060636ec39686291b5a274c92385d71b4a152453883e524f5040602f801f0202067c0d085ed05c625441c08d331ac635741fa8170833f50442eb8a7107ca17b40d082e3070234cc6b18d5d02e31424b0394ca8203007c08585d30416515c0dc81b301464c5c4c4802b13b1017e00f804f269a013c00f805f0c661b7440b867323e63c9ca71989f05a20eac3a1851280bf017c085814f003e05c40cf959b0e66225444987d703b2077c4618d931a0632546c786112a6218a4129830307d60fdc1219761066604044da85490f29077e6498d851b0235f46808303134d076660f88c31841067e33f804f07020d9c198872920860b8cae29451208e1af414582670e524c4c4808d2c82e3053c0cb92472822175c66c81710e6629c41f2819f0c2236e20cfc89d108e226c3b2861106e226fc6c281c31b5d05c69238cd9009e175ca088a7107020f943998895109e622c0b882e32b8a514435e828b033e1a6420289aa833f532c6ab41718c22305202fc05f009d042e00f8361033e4cac0ec906302163e94936895b134a180c1d580b50596088c08d894f28160c7a08dc6d302e1042e085801f02fe067c995836130ba0b3c4b581df2f1e125c1c0811a83bf25ac1c0858083b3007c3c2819f803e0d840cf85d903b2418c05482c3005601820ecd1dd033f007c04881c7021605fc1b0819f20c6056c0ec82c3086a35ca0ecc9990e2a240caa495dc833f007c04881c7021605fc0cf89d70216007c0bf81d9070226a20ecc10b0122512c00f85d3038e05fc1b082c30c6a0764343842f06fa17dc4b096350dca0b5433941d98c6a0f6c3918459085e0f442669168825704ac60d41c786c235eca0885d72b9e0b0cc36823883834cac25441a18702306a0cfd35313e2229a085c36102164d0c35886cf058623bc31c8cb30d4d042e1b080910c661b7440b9059205619cc343842f0585024633f8afc80bf5d2c00fc05f003e042c048978f28de07f41ad80b31a3105c6c50914c8217007c02f978f021615642fc97eb1f4a1d340b8891f073e61d421097a482e3017c3f4810b803e0244a3780910002007c02f81fd05fa) (q (ReplayFast.packedGroup 6 0x13e2083d11f0b9a09b4138917b21ea3c7498b92e725d9034eb70911f0d7a3364399889b0eca224c44a8b8515e20ca43768ab722f6464427f8747076e1822063ca71080a0ffc76b40c180ca004400f8f4701820c641ab8de3000103060088f470bde019400f80c100020844534852f0a36121a060c01f00220d84467831e80cb007c008805f8d6a523202cce5d1d3639e44e488de8083295459c403da7a20042010d4090bf225f2008c01f00be04c400f91e500be0004032801128de22a2008c01f00be008400880c700ca05b40cf803d146a047c50b403d8132000406080d3023e33145088a151c5638fc7198e3d16160c0c2a2862b2a9e0fe41f6812b1c4226942d087012c6e210443d803d00821af43a4874b0bba27ac1da85a3013a041a020c62b02ce519c3ff86ef0486140428782df02ed00f621a80990c92111423f80410e921d2c2ee89eb076a182c30680cd013a079c01e86c300b21bac4168f76807b1bbc16f803d1f41010604c86bd0dde0b6c02087472ae227aa095c72f11d5047e08f836911f654fc4968ea2823f05fc74840d3813239542788e5d1c2a39a4733862b08fa519c35e87490e9617741cf80d3134a27ac294820d013a041cad085a6820f18ac4198835109221a4840974d0d29034eaa493208183311c62a8c6506d231da032c01f00be004401080c700020cac032832b0256067c06086b905f2047c0838e39198a034c71e4107820e15141fa954f0ad2273474f411f85f21ae46698e631cce034e2f386bd15fe1d2a060c12b033e034c71c8cc51c5638fc70a8e3d0c561afc06040d3833e041c04983f506d23a6c4988ea28127334c7348e63038a399a032c001032e15942eb924f26e66174538890f0cfe0f946bc840507fe06841908d7f048242ec1509317005e3e2c3238fdd1d6603e442b80390f8a047c3c6877701260194069827c818f008406381c30215031e00f805f0d6a4dcc010801100020cac581812b027a06bc71c8cc51c56385431483030e5a151438d88870ed2031a0d7c05f0022008400f86b526e600041958b03035e07041fa88c71d2e54fc4968ea08383017c0088021003e1ad49b9800106562c0c09e812b0cfe2c5466984f11cba39a4731830304a618a422786bd0516099c884911b194a070424f874b0e9214ec1db92e3013a429477593871f5907066699549163506be7488e5502ff24cc745413d9ad234cc6ae89331a8104ae6028c1b188e3154632895f18e5041e6748e8d1caa54fc3ec80c790b60db2020c43504310086008805f0002007cb42923d1fda05fc35a812b018e017c00f96850f0a174c108867f03bd004600f91e500be000400f8107013204c4008946f24da1b4c33b839f0e15004600f805f020e05b400081af086a070c008813d0e7222546b896368023008408381af03861ca4399889d108e224c3eb889b0eca2254432805f003e05b44d28497000210d42be8649088a010446193cf07f20fb40e081d9060608b4b9e81e92c764ed45cc82430a8a159c2a38e290eae00443fc880f084a1f4427384811fd507a64618733112a20c471d8e27141a282c58392bb0a8a1d8c088862f0546004491485a3101e140424141d983d2293c69441c19886293c61e40418e521ccc44a81c103b234944fd8e0b13fe3844315963b2aa65d84020824307f507663948733113a211c44987d711361d9444a8865106226bc1b38a2b145e394c73284b1146208b4513862b2aa6010412192792ec20fac1b5854f0546169a010c05f0042007c0b681d91996230c65e41d98042041c365805f003e05b40d781c30afa1ca439c8245112a0c0c0ec953f1c460c9c71741d98e521ce444987d706065cf444a88651062213c6268e5b1c1a393450f8e590c5658ec539847d2ec2010412183eb24f25a6c2a7875706ca0dac360883928d2169c09485ea8387017c0008435134a60cc6b98492835f008400f805f020e05b40858739112a226c449889d0eca211c0d7813d038609ac46187371971070eabd821c835f1ce444e8847112620943eb889b0eca22541d681970e5206bc10483032e7a070c46181d91c3a293c70b41d99186065c23687af0bbe389a0e1c3ad03b2070c4d78e092b6e382a0ecce49162656dc72941af8e5209140d7953f1c3211b471741af9c86393426d8e5882e331344618c3e82db3db4000410b8dba5c743a5816d0fb9041e02f8001003e0cac0fa810702e25e3c0fe8b03016a02cc085813d0c56076cb31410b803e017c083832b02e207f417e9571071202d40008b0301665e3c0ec810b03ea1ca43998895109e06bc394873311261f5c44a884f0606614c0f888c31c4a0c9c71a41f18426397a0d7c21303d105c600f805f020e07d40108cd900020cac399889510620eb40cb8171043a06bc4618238835f332465b8cc71606177c2dd813c82e333640ec800106561ccc44988250fae2254427889b075a065c0b88209060607c435c88b716060be42dc908114be090435e924b15fe06bc3f04209901208245b888c32b6e349a104cd352b6e2b320b8c245060605c20ecc20906b652a2085c02103ea2e14394810b0606017c000832b020e007c10b978f03fa2c0c05a80b30e66225442781d918a2084e84081db8d72090426e410783ea017c010801f032e19fc083823f03b61ce444d889d0eca211c134826b0426) (ReplayFast.packedGroup 6 0x92c01088b724da3e94b3e88a913a201942ed87911dda15da010c00700220acc027830b14da092c124902524820d84988809101c6038405185db02b61a3406087e5085e10cc01780d30cda1c7409c8605047600848cc91b71392177c0b540d3a6f204341bf829b0e89030602782410ce21af406040a381c2053c536830b2622512c4e88f810196033410a80a30fe201cc6ea40a3aa92090402e84cd2786431c7f480a31f1e00e40d180fd01a5038e536824b04924c443c8857714da092412593110f220c2c5d081391c06053c15983e51dda068422285750e863e0408f86e326f21814065874d019a01cc2388a59025603d407182aa825729b414c829306ee3f7475980390a3e03f45cb989111123b3208fc6711a861d22048c00700220acc027830b14da0904920836101225524346823b210218ac426882f10c60084aa1869481831a3411d81670043008423e80c0820f170c84040e186164c4447982c107aa2052048c30b056629b4125824926222e8470187910aea04e439194650aee1d0c31383e51f021d242ee8605016e0bfc691827f0d1a1904426882f10c61a54010838514ed019635c874711a100460038011068a4c44536824900ca22dc04885db0f2203842bb8a6d04920d1498888b70bb61e4435c81072b560ffc6e9802f0e0e1c3409c85311021041e1858eec81c3001c5368249068a4c4445b85db0f22270418586830aee0ffc00f40999c7a33142f38e388123001c03289c1009e1ae45368011262223f4048809900ba102433e84cd232a03848cc96f923f215ca070ce7108363a34aba8e9e81331ae49888f412b56374a048c0072622004403288fd1382013c536824906164904341809101324db44e0852d2a921ae412097e70e123d340b980d3070a362c6df8dad121a3662069cbdd17722f1c4868bee81330c2c296852b0d724c4453d846b0c4601cc2fa856f1ba61c22048c8f3146501960038a6d0482019404c85db1ee6013c0488917159201041fa80c1870a2ee204cc065000e0c2c33f8a6d217649040088099009e0304063803d01a60384083802b0856047c039845d1d5614aca5a411f88e614bc755837b2976080c0c741079ece4d6c0b2845d0c450386185846f08d201cc28d8eab27560a144ae40d380ba0e1447a40c798ee09d463c86bf18e5030618588f309320b0420483d10182542c5369241029e0c2c988828505360a4c14c80c708c60594039852b1a26188a063c6071fba3acc238803923e21fc48b9851f03764b5a060c17904ea0b846394099861629b4988828d27821ad49de97c5031e0e8c01588f30132017421f80a325ee3d44a4c8962814720f40c4896281331fc423483d301275f9c3554065800e29b4124824100220d149888e030f220194a408091809e068401e8939109a1a341c2885917e22db4b008bea80cb4c445368249068a380c185828d27821ad49de94bb0746019443b8f5102d101961558059907a12bc0b440419caa024c70a403d809e36ec6e08dbf194618c4010cd8b1b7e11f46d64011ac82001e003970d0021007e9089374800f0084008801f000e04c40e64021803e001c09880111e92173445b803d00420194027804102b6016404c80910492092c2a6802f0fde10bcbbb4099803e001c09880110b9a22dc01e806500820164027815b2dbe00840a68f492b060244124824b0a9a00bc3f7842f00de07ec232807907c619cc24686e50195024600f800700221734b6f813100420534ac188b7007a01940208059009e056c7a483210e421c7c186809105fe0b2cb1a40918eb603fc2fe82a70196028c3729635005e10bc19f4059809e16041c089168083007c00381310022173410588cf130e4e72010cf490b9a00ac1878185058657e44cb40098dc21b7c06540078022007c0328021003e004403283410b9a22dc06080910002031c0038009002a009c044808f015e02f450b8797082214ec2514009800e030400f80110b9a01941a080910002031c0a488b700b2002482a84c9139624ccbb24009803e004403280910082047c37185a10132195c03783210e425f042ff8529019602741534007803e00442e680650682024402080990e8a05240038025002a02bcb99879704c601d4390838d2e020a8418e400780ca030400f80110b9a0d040488001018e010404c8149116e047c35e86e30b421ce444a889b112622743b287a1000e415400480d319ba04ac0ce40d38d7a000437786ed05b6041c27f8237257a44b415392ff08e100261628af10a0a002437640078d7a17341a08001018e19240a4865729b61974003806f01a633740ce80e1025704ac9898e3b08da387a095ce49025a3342070d01b202609bc762815d25fe31f2069c6ef05b6220497f82bc80df0924125831b0f0d001e000834102920b1457885050dda5144003800982e2142421d400781c2111480d9045056a1364004800703763b1406592ff00de481497640c7a822031a048c0410182007c0088065068205242e688b706c2071c0278715120617b44cc862b20622714aee953f0a8662c42848841163e054430940418182007c0088065068205242e688b70cfe0244000832b018e415408f80d300820164264879b12665d7a08fc5cd0e921d2c2fe85a113ee0edcbea40d38682052482a80010b9a22dcb7080d3020e455c17b87812722))))) (q (q (q (ReplayFast.packedGroup 6 0x481c01597e7013213bc8d981cf07223bcc8138fdb229200cc2c1811c813313bc06080b10132311a060d1150fbe3af47868ef31d8a3c6c09b81290721026604c80b1916202c478a84a11e2502c60198ff113ea12841759152813330f461f896718750196962874506165a64142828d0732489498880650132176c90e85b7031616c452886c681331d1430b94b680cb3cd49f28ea7025d0106557850915410046003830b262200440208321030e17341bf823322c21e1c2a68a070d4a47941f0404180225c34003924100ca013c018824101ba031c003931104960044124854d204a54d41858361013201044548a5101c2613402e84cd2786062c0878853127a058c7844041800e02c41d180990d7222dc01883610082092c12480112a6a0c2c98880c106fe062c9ff85b10b6600bc02c82ab05f643046e9881102d247e428e8dc68183019402780410162026435c88b70062001c8128241002254d413f829905260ddc0608a29020e1af4061868315b9030611080f32a4a0302058c099116e001c018824100ca00449d580b104fe1af4060c04f018102661b0803100ca013c02080dd000e4c44125801104921534185815b01322944070802b0316043c50e98a302c6013c185837f053203d47a6844506c2053c12080c7204a034c07180d109fe485c23540f5972e362c6cc83f512a5038e02780d301c60f341c2887b0de22fc2071cbef14f23d6204cc04100620d84032804f01ba001c185867f122e034c04c83a322ae21dc7a896b31e99034614c829302563dec06890ae8133090402780c7122e034c33f902506160dec9d593ff052640a44b690ff22860264194854319bd03769e880108083001c988803104960044124854d061617bc2d585c709ca16f414d802f091a0102063cc77188e315462f901f1eb5030ea9a93110e8a1c2428e83a3016342242d8874e81231bdc07b881080cb0044003830b27821ad40c58a6d04960192040c6cf01861c2428e868280cb001c1859311051a0f7c20b86ac80830de47d88eaa807b193cb8b403194da001a008c00706164c44008968106420244071804f00624cac45b803d0082590201ec0110062617435c88b7000e4cac185832101c609241a2902504825a04988837f06f205cc0c181ad074600bc15582db05f6374c408803d0fde10dc339403d809e552406e803d0a3a10ac032954908ea13f42ee823b0b4a20cc424881d15f10196027954900ca08ecaf085a9198a38e48e387c1106501967338e55210257942d44041b0ba1ae41428293008200f47d286d32fa21812020c6b90a3a152c36c8708807b104c34184cd234100c6008800706160c84124834501224094b409311007a1764054971b029a278402082850a2a1a1c57e958323fa00c2020c379124a0e8ca4c4031829e49049fa81650bb202a40db8249068a5c6c4f0830b2d024c44142829301620ddc49b8515040e205434384d5238212f488f8f9f22ae3c740e7808100623e6a01ec011000e0c2c19080e3009e02441248345204a0904b40931124820d8407a815b007a01041bf837903064ffc1d1802f0fde10bc33986e300c90106b408285053201047bf8183040e058436b4041805e1fbc21786730dc6081c30280cb03623e5c3a6403d809e55240638041007a03f445983f5077638f435f88aa8133090414d829301fa22cc1fa83bb1c7a1afc04c40fda69224e207ac249068a4c444d540e38492001c1a2830b26224f040c1802f07be32ccc034091800e00442e9830b06424c5c04840dd98ee311c62a890d18c90246b4285d304e6082c0dc4065840e32a4065401180ca001c536824100220c2c15986bb009e476c048837f2f8a474439180dd01c60dfc0b982b30d1a0e145f28bd32bce2f7206ec5d50a0d024635d91db14da092c124824106164c4413f829901220372071cb971b4a36b46cc88671b690376159954913a203743a4860509da13cc265896d0d1a0f94aa740dd8d7a0306083868c80cb001c5368011061601944e787190182001c536829305320a1413f801100ca556c4e78719009e552435b9025048249041b0809301ba36ec6df8ca31b32179caa586bd1366017206ed55b2a92273c38c86b7029e0c2c98880e3074a1464384870d0d7a1d1c408868301460374a758073088a132c1f291b3222a15a42cf881f14be3a3a071c71906f605cc79080dd8146041c5f78e8f1d0620fc74d40a3820e399a049cb55070a30b2032c00714da004418586bb23b6019404980a301830dfcbe2818f23a200ac00f40a3809e19fc35d829312da030406e8dbb1b82028c6df40dda2ae034e1c2989081832d546328c5f10ce31b2051cca30d7e179a049c011000e29b41258249262202462ea8fc080cb001c00886bb23b619fc536830b26220a349e093bd2f8a01940b983a30c4e18e404980c101ba024406986bb04820f9405187bf01ea0aac07182db1b76471c65140f58d76028425d80090d55038e15582db04ee0e1415c8b6c8123024461640dd800e0044146830b2f8a4f048e8931e81831aec049867f048203041f280d381a6145423440938016024a069c05d087e1f4c06e80ef0f05030666c8733112a028e4278644812331545aa8c6518be20fc6364065af8a18ea010d11f22ae0ad41b18f7d2322415419481cb07264e02008c00700220c2c9888a6d0492) (q (ReplayFast.packedGroup 6 0x275418483210492092ca4b987f0b2a48243a1833514ca1a6c04686ad23e604762fc82dd19564962083c00f000e0c247c18b210aa20c8411a810f020e4f1c1eb8a2d146e57cc00f4107800e041c007410fb11a050c0c883a90699041e1848321300a15445908f83292e4f1c1eb801f03ba623452e80fd815e02ec17f906081231be404840d191920d32018c08d011202bc05d987a804300c47b3401d804a009c31e400f800e0084ab38021000e525c18480d10e3a003c92c86bb0642021c8ed821f003a011a04cc6bb053e02845124047a97e3d4a00ec01d03c232aa016c023004e158a007c007292e02640039497005a087c18480d1001e0c84124824b0e3a154c2ab8ba103260224023402d800e0c24068800f0e3a525c1c589d503ba007404c83210492092c2ab8ba10b9e0224057857b043647a401640b19b36034a023c0af017201d400e802d833652fc45e400f81a21c742a08021000e525c1849259064209041258249005a003c02388b70d72176c043806f0ac2157c2d68fbb0ca210443a486fb08d6031a023c21f0cfe011c86b870f0c5230dcb8b891715d25e546c9400f8492092c38e8007061215542a985570f22194490980af0172181403a80b1266222dc7dd87490ae24a0c00787d28163092c00383090cfe02c429d950d1dd900b600394970132001c068871d13aa007418483210492092c92c9497064a15542ab85cf0f224f94909857b116e4c5c05780bb054200b433f821b205a0f9c75b88c081ef3d9c01ec045007903d625a800681c723cc00140e1875204fc1a640dda97e02240cd88bc81a70174343858481a3001c18487230c4e525c0088241008d021e97f8086818f01ec12340c387ae104400c863c8163001c184867f007a11bc0614099898e27a2043d221055501ce1eb82c080b302ccac24049994a5262023d66313d100f66cd803180ea02dc07795e308d100b602392052ea500860038309011a4964190823100420c441d09569150e0d3403c802d23ce0434a6f8a370cbe19a4437402d87420c241a683112fde1d2a010c00706120c8411888d3000e0c24190829b049608c4046949700421c7401682a50dba627c10f8313005e04247a994bf00f201ec82c845f0ce500b6143800706120c8414d8293011a00b44dd83a9010100b60038309064208c414382650496008438e82930532525c192867f005a087c86b911f1ff23e7c8ab97bf0f1e09c482a8f1d003a02cc03a402d800e0c2433f832104620a1c132808d049600842a6871d05360a4c14c832513aa47740ee801d117e021c1a686a70e8e1b7c00495e3019a447c7fc9157236a423c82a91c1235a03ec15a84e1039249da010c287000e0c24190829b0526092c118829924b20234a4b87230c6e1a8431c83df04ca00841c59837043e02043a4867f26b6435c88f8ff91f3e470c8d681a3007900863a581dd0091004600394972dc9001e003931106160044010802d258a0c7c190803106fe0de40c183a3068a092451b89e52cb6156c9b6800501624bec0b189eb013a5f54a3582fb293219fc8d396b100b9013e8f2853480630044010802d000e0c2c18f83212d024c441188285068a0a34149829913ca00acb2d855b26da0f5c002858f25f6058c30080310dce02442a583b8806306c41bb874a805b0044003802106165a04988924106c25a641cc94b72afa180451140218022001c01085f9296e59041a28a6d04920c2c988853f0d2200ba010c011000e0c2c988802106b20dfc1bc97c529760e8c0c79241002e0d84016978f0d72214c06582ab01420162016c0070616004401097c506fe47441ac924106c2063c015801700520de41d19003297602642be931106c600c402789570cd61a1c02e80c7081e25b41f9910f225641047f4822b05764b1c3e5879304b6431c0b28c31005900c6003802106b20c2c920836106fe5f1400891d10e460de41d194bb01324c4415980310b2205a44f5887701ca4bda010c007050a0a24146809900220c2c9888a6d04960a6403980211b8a5e3c45b8ce701a20f5c51b855d0276255c97480c7081d03469e385db012714642654021800e053c536829304960c2c144823700224c44049965b0da200bc38e80f902764ba4087868706ee0082016d4b90059031ea5687ac8127001c185828d258a013c53682930532092c1209241051208dc008931112ae00bc049855b2b82189c06381630009031e33f8fdd1d66190c42b81a70f8a2e5c5f58b6d3122471a039c00724820c2c146801106c200049128399293a5a540c791d125d2255a018c18f005652ec01896ff00e627aa061c68501830174949936509a10266008800706164c449a985f3074a02641a2838b00620a041bf85f326a62294146828901620cd49b6869b0cc6284a058ca390b1d0266008800726220b5cb204065a782255a018d1d129761642008c00706160044b4c839900625a04b34812f2d0a0a5c9574031800e004401891dd06165a64b8692c5073249045368293078648744fc4031800e0c2c00892252d320e64988803104960a6c149874507863cd403283970db2204467a80990bb616c4a5b4099800e4c44008803104960c2cb4c829b052649a41cc83c325ce019479a83971022033436c8cf5258a1bfc912800111525f74374829927fe05cc11b8445075a0d8c2b28ed5031e) (ReplayFast.packedGroup 6 0x5b941258249005e1b442ae81432e624ba490b8d9b00ba14d41ca400d803a000c003800f133a0c24006926d1f4a61741d480590c0a601403a80bd09ee13b4454805d26d2469a006c01d0006001c007899d0612003400a8027015e02f4a08802d058201d429d872301a6375432c846a801b001c0078003003a03d4040899d001a23cc01580b1004249643f98007001e000c00e80f50102267400688f3005602c4010824906120384048809d0e861d24469860509da021c27b846a813b03d40408007001e267400e800d11e600ac058800300420c24070824b048221b4abf810d020a1c8c313809d044601d4a5f96630c3d027602c874881230074085800280434964124824b10da267418486e30dca1b741698091004202cc03a82ee804323cc12580cb013a00843a1946b010e01246ea4021aafe5f5408692e70041024637286e328ca197c08680e12afe032c04e81b123ea51aa006c00f000e4964124824b10da0074001899d06121fbc0178a3726da0244b2486e30dca1b74169800c81234db41ec8128801b1a1c0068743010e11ac9438d1d0a750036077806101664bfc006408181ea092412589ab001d00f602c82ff05510086a32937908dd007600785d30006512c00387d513aa2512001c007001e267418480f5048202040019311074255a4b4089ad2ace0c444368173030609fca26823111060d3451b82850532048cb0a834504e60a4c532802f0c4e54649b68ec301821d2c3a688b70bba06ac00e870d0a3a04a200ec6bd0122018cb31803d014600740108dad2bc2362a010d81703e61c4200ec8fb1c65000e00780030bb2020407a8007133a525c00e824901524fd40db81d1044602d40788291124900768ee8003800e003c07a808100420e9ca22899d0612000c0148023002e00ac5d380e111a6617435c808711e6031c28e846b26b64d842214003800e525c00780f5010200843c283a7288a267418480dd0e8617342eb824b0492234c043801d00064124bc789810186214cb6080ca80071944001932310dd0076003800f133a03743a180f50102008412488d3010e092c2eb85cd292e1e141d3944506121a0c00190491302007438e8a650187022405796ca803b1c8c00f801d01864db428e846a8007034432880f70e46000c01680e281ef007406180e3973a11aa06ec8b7004100f658a8b271616589c59c40218cfe020407a8007001e2674a4b824b049200f43a185cd0bae234c0438069004248ac07a82490496001c184802f146e4db4437403d81ea09241258007292e038c33f8081001e26740da803d068248ac06e8020807b003c003899d01c6525c0da80f50492092c33f8309005e28dc9b68cb301ee502401e886e81ef003c003899d01c6525c0da80f504920c2451b824b005e4db433f806125fe21ba077d26f2afd038e04080f5000e003c18485d30496092498b85d312f606dc07189d90056043400f40e39a2a1e1a040c00701020a34ab3408181ea003c00380e3074e4cac9ee89bb0d624d0c36785cd07521d24040829302dd038e007934d001e017c0078007292e03f407a824904965d2c33f899d06120c9406e8f730042189c31c83df058203dcc468143093e05f40d681ab092605ec071807501de240c40282ed1e9e0d2481b40f781ea001c4ce830901ee031a071c1950c3e0f9ca708223035203cc24980131205008607a8007133a0c2453280e3018e008401e8a6281bb03d4124824b001e50444d540c187422572008d2930dee469a007c0070612496c00380112622003cab383a1061229b411880c1069a5134b2d824b14265e1401740c1aad252ec2fc951281270c24888899b099e162cbf74011800e00440498261001e0c24a4b92592dca0cf412580dd05e217e406040dd8126001c00794972dca496419c9353043e01e419e808b01b9030613082f114ca109c3018190812703d4007801101261b4cb128d9b1f4a22dc7b880070bf2613cb44821f24da092c12483092cb64964087833b01b9024e07a824b0022003c0038309023a10d404997190bf24f7c4c54093801e004408e8435000e525c07a82490496024c06081070612596c087808d011202bc05d80bd05fe01d415586bb0582003208ec007292e003c00880f50492092c0498107043e0904184965b0d0e435c08e8ff91656043cb1d840a820f525c184965b13aa17cc3ea91dd026a09340878089015e0bfca35987e8183001c0078309002203d412582492cb6525c06093d1021d03060468089015e02ec17f946b249d024e31986dd2bfd00460498011288a02ec117800f000e0c2443f96eb0ea217e406281910496299438e831f311a0cf4002802e81334bfcbef84ca8127003c0038309292e041c92c83210496092408f80c120920e9cbc788b70d7204ac09a8087023a176c673812f004e0f5c04c8092825f41240958957031a087c00f810f11720372095c99f26865fac08740c1823e001c18483210496041c007867f01824db41eb8e010253366c1dc40c1861204740948957064209241259497021e484c0468089015e02ec17f807505561aecbe4853b08e60302094c309064209241259497133e03f4087c02f021e299208fc00706120c84124824b24b2525c00789d526a617cc19d811f2f1e1654904936d14ca10f4057852d0e09047e0039259001e4d4c19d91dd0be6))) (q (ReplayFast.packedGroup 6 0x3408e800106c2005433a800d01c629b400786610cba014402e874b1e46506444091e50409014600a800f0cba1984907800106c20034190830f0292038c53693a50c92174c02e838b289606043a580610366014407280e1124e055444091e514ce037401e91a30f92465a007c00106c2005433a800d06421c7c39080e3274a003c02e91a70a6a02948f184b30bf5003e0008361001a0c8418780e314da4e942e9805d234e060407081b2801b00041b0873b001a0c6c0008361002a003c050805d1b3602c402683d7011502c691a8fb90a6a02a48d340a18002003c10f8361002a003418d8d9b246a017405094bf0292052cae6810f3182485c8d340a18002087c6cd8241246a092c99180a124021aecb8686cb0152469c09598cf3182130cba482ab2c3e4fec2bf819b151502a632e8422801f0034007900b1e761554026808bb0c6103201ecfd91dde054c810400f80020d8400a800d0636366c12092350c920174244838b28964f0c01e808b03ba0d8c81295ef13b63b040c780cb23a24774087950528ca003c8d3874b140a52fc9fd81030c9602a415d822b0d164b1c49e87b681533bbc8978449225100f6a2593c300ba366c12092350002092c8ee9323001e469ca5f818903362a2c2bf8a8c801f290400792f30215003e520861b2786469a006c00106c21cec53683210e42039c00080b106420c3c0a4830d0e420d8400a8a6d246a000400793d10de600f4a09800c807b58d43a5874d0dba0b4c01e400f80ba000410f8a6d246a52fc0549413001a1aec29a800e801b000407680ff001903b636e897281531b2c3a5874d0d7a1b742ee80a916262c74aa68b3681630c843908a6d0162039e97f807d016a03b410040b1800229b405894db022502c619089110002005453680fd289600041b0838b00ba0c34390923523ba02c4204959301fe04a40068743112217dc1d580b50a71003682582a901ce0032094d44b2c6a1d2c3a6865d0bee469c50c80e90195044e3a593970e91042e42591a680b3308460f8c2906d23092012c0c925b50056000836100b24e9402c80b92622000405d83ab0046052400a807b004a099c057821b01dd03f605780b9043602ec1d58023029203bea5f88c480b3042c02c985d0216044c02c932b08120c6c6cd805d01de03f409a87850dee523409c405982260c6c08580592ab621cc089805927a2042caad831b1b3648c479d843f00ba04dc077405982260c6ca128059150e044c18d8d9b2176042c0008129043e52fc02e80ef01fa3f1c37b8703020604acbdf893d1e123c3478f83f30c9e2c3a095d0c52196112476d405982260c6c0858059284a556c439405982260c6c6cd8001021604acaad93d11e76017402c80ee8257044c18d8d9b00020d84085812900ba03bc07e93190dee1d243a584ed03c618142e581308253044c18d8d9b0002042c02e8135025d044e0948f5f0252044c9e88a6d02560004c318059abae01643ad4137802204e2089c1290216618c3d186f30002488c5368321026e012c08997a302b104de157841f209504ae488812980ba042c094932b01c6102409b812b1f8e004494993190b9a04e63a4805980b25bba09bc10b0f0a04a209ac0ef0dfa03f2098c73b081204d498c812b82be469a094ca6d00ba00041b0810b116e1ae40948d6f06421c7c098873b026a057c09591a7098a12dcc1182b682571ae409541358812176c0af984d234e0044aeb8537224e1d2a098c10b0d7200048ee8409025f04c48d38011025d04c69fe84411f8e345a097d1ef0e9104ae12a8703055d04a635c92ff00fa0bec157411f8d4218f208ed1e50d5d0416c1580c50209038e97f807d01c629b419080b301d61734b68410f802e1d9a086ccb30925042e340810780021cec1b0410581e20bfa07ec91501dd03dea7094b881eb02d499f40ef9da2469a071d2ff2c0601f2007c21f297e0d5478a911921e2003c86840e186e6186c1be40dda05e2a72069d1eb0e91034655083f51545031ea6494ca81870fc440398aa8153142c30595bd0dd9028629a840901520d548cd40918d660a3467180a701420244044831714025f147558009090a1aaa060c6cf137637649ee80ad075502f620a85f081630acc47f40a99dea19ba051c01d0289027e11e9064813b0c246b8406f861601ba049d2570005024631c8446811b4f5400140538ba6251201bc053006d02062e98ef680f30eb461b405185960142037c08b316501a643d8cd4804f4fbc5d940218e8e16d4353401d8aba5b24391400f84de5efa006c2cb05fd001e3988003800e0c24007899d0006003498883a12ad2559c0c18345051227bc3f786d126da0f5c521801d00f212d200ec3a1079e21ba006c01d000e003c4ce800d0bb20084a4b81b48043003400780a90d76001c43685d9003a2674b7293f5036e09240e88223016a027c078810d124a4d34bf4400d803a001c007899d001a173445b8021004602e49ef802d028e133a010c00d000e21b4001800f133a4964b72806f04961fbc3198340801b00740018007001e003401083a72f1e3e9435c86a32092137412488d3004e1ae4bc789eb10a65b02010c00d003a000c003800f133a0084016834f0736024cb7e402d811a06d43a18068804f02e4045899d292e030a010c0070612003c001800d248e21b4b2d801d133a) (q (ReplayFast.packedGroup 6 0x578c079807308d504560758c2b0196300c0838aaf012631ac62e83811832276c096878903e64034a7093d10c0a3e9c6314107800e4f5463c40eb800e528c63c40cb800e495c63c40938006032c04680931806251c09a8c2b02ba041c0b785d1128e04d4615809318060234557815d18ba041c5a9925324ca28fc29085dd0bee086c91780eb18a63ab4201806081970e2c6318947026a30ac0498c03011a2abc0ae8c5d0a921cbc0838b53188a05c49328c710c52045462985cf06fa17742fa85f72022306418595ef09161fc406580eb00c20f947358641005221340c7882f06fe16ec1478c7482e302340498c03128e04d4615815d020e05be006873e82bb4d4c452873f0e76056c2f9814f02ba02c20b6c153213d05ae27592b2813303bc04c416987162762010c71d004102b616c80ac800b156c002416786123f3a0b1d2973149041e0858135128e058c601838b18c6000c7f68c5d0a9205a4105810702ce49943b480e118e257a405f83032bde30620b4c1691062058c601894700063fb462e872f0716318c2a485d302d649941be8a3f137231c42ee8c450c5216ecbb08c75045230620b5c1630006251c7f6810682d31f640b3c947026a058c0018fed18ba300c2e98c2b06be041c557837d30b617dc2fa8c19061659cc0ff848a82c70d4c001411587ea15144a394730e6a215408a882116a6489c2e9862118b9053e91983ad064a1cec39f835f029e318c9328c710c5231140b18c53248e05961c28b5282c751cc1fa9654829f2abc1c585f9039a60a48348c6b043e2d4c629845b022a3fda07fc00116860e1460e4035806a1dac07f41458e8e078ca0c8706827f5c1c15540c180060304a518d0881830eb404980071aba304c09d9233011a346c609800115a6019c0019257190e05140a383f302760304695953f029e1efc4018d5908a605a435884ff1aae094c0b0955504f504ee09d813e828b304c0008145246a04ea0a2c163190e355c609813f04a60d740a241639aae1cec0608d2b190e19ec6098d1b31562134000885930ae05946a240c18182346c35b89953142321c60980071aba030468d86b70cf624246ab40c1982603046ac970d1a9a618cb0281468183321c99580071aba059c6ab872d04a618a40b1885b0caa206435e90eb1a36000420d80c11a89058e0038d5d02ce48cc0b1414f90b61f640a38c87029e355c396825310321af46438d5704a6001c6ae874b06d2042c1c48d4d06be0cb4bd08ad3025a35120a7c007246a357209dc1691ab234246ad82e3070a2dec8f28d2b0276213c43d9789029d04ee31586410c865e7c1f2824112de04ea0b4c6dd0d6a18cc35482871169059e33a86b10d9a52ccbe38706829f499468d413f9a12042c1af8ad3029e04fc8f289c6829f05946ad8d0905c6321c6a2812d029e355c1298aef0f124054027801527a2587a0b2cd09248e271a09fcd2b1ab60b8c0a38c87075a355c1fa813102c2090435e86bf1ab21d2c45a86b5009e04fa0b1cd1b1aae213cc558d2b29960fccc31813a81231df404882db12e22b7a0b0d83f27d6532a0afc6191ce505760ae92ab021200ac3e3858e82bb1654ad3865d2169056e2e88620829b1154aa241478006495c09dc1351442053472d86b90006291409d8241028d037606e8748829b36441c08d3914da364462682e3070234e40018241029a055433c9241049609246eb8c4d000628841af831b020e2c342998067219a39620aac73b0005053609a8093028f000c085835f1b22332c62690bb2e22395c12581470292396c171814bac564fba0a4d2330005051e6268b0d1bae01ec0338ee8828b0b3c8834143a466000209dc13b1b2104fe16882a8827b1afc171887882770e045368d388273001c5584137961a07bc54540bb845e0cf48968771217602ec32d86d12ede1c8a09ad4a30005039e073987082630fd4b1594ca8207041c39e81030d0102c630e85d30c46495c046873b0e7e0034058858f0b2a157497d412fa232454c1388f14816302c43e3873f0056156c2c8816103a60cdc0a24129957e2ae42848ac2823b432c76d844b21a1044e9239257020e4902087c353020d042e39f8002820f0d7c00741038d6a57f411b897281ff0ad4136825881c7366c07140fd8e860ab415782c71ea103be232973481db053cb8b807903da36ba054d19101fe053c1a980ed01fa02a40778075002e1992077c14f01fa03bc22f8d7308ca4f1c04e80ed2d2a4224059814500521574391863d0e961fa434f86970132097a07fc353232219e407780fda7ce3f82077c14f00fa01ec0598017028a03b681a81511fc1039e52981ed20a236ca05cc0030e7629b4001832306420d7c187866501ce02e4390835d0cf2003c04e8591281a1f1c301874b018a088c03e94bf15ee3d4a05cc30d061e0d741af8315242602bc05c80bb274a086c03a89fd075603ba073c30f0e42000c1af80e70872003a073c679085e116206ec589111d031605a80b3075502c632e9434815305240a5801701661ff2052c1d503ad0056062801481434db467f408b87023032035cc3b1892316c1b48c5680c311ac30e84f72bc50146ba48b16809f5064165801581660bfa007c00d00d600041b0800f0636509439d800106c2005433a800f0636366c00693a500ba02a48d3804f2d0a03842b6400f820e) (ReplayFast.packedGroup 6 0xec39f835d043e495c007857d000a019c05c831b1b360064a5f80e70cca5a540148023002e157486494890a6602ec90b946529822cac77491a71e1a3c7c8fe8f091d9e015c21486c30d82033404187548077000c39f835d043e495c02097bf01fe004405c801980061cec92b873f001e0c6c6cd94bf0cca1574864921702550046001873b0d02001600186e90286042c1af83530022026c0aa867b0cea003c02e8aef2f1e006410f80052f7e02a401d90d1212e42b485182b500f6010cb9a8f65218a12943af407b823a4d64226403b8006042c1af8143013605541a9867b001e006410f80052f7e02a400886f70e9600ec45a80f505a23d8201dc01114d9006633d85f3114a1bdc05840058006055408583530022050c0028a6d02010016001810b06a6055433a8aef00220d7c0a1809b043e0014440800302160d4c1af81550cf6003c33a809b0022050c0218a6d0fd2058c0cd40058006042c1af81430136087c1a981550cf6003cbc7867515de0174008800501523904bef804300f601f4b9a815914da006400d80cd018a1fa40b188d3087a46247b2909720d600ec85440a98006055433d805d02160d4c1af81430e060404bd9811d0616030a002c00302160d4c1af81550cf6003c33a809b02865c5c05488bd15021ae445b81071656001435e86f90bcd02a6001810b06be050c04d835302aa19d4577867b001e0044056815114da1fa4080816311025f7c021807b00fa056400c8017019a031446986650152408479f901300764012056c00302160d4c0aa867515de00440568fd104da3f52056c00302160d4c0aa8011028629b40808fda813f02b461f409b8006004435c88b702160d4c995809b028629b41908407116a027c80c82a925061cea056c14718c20da463440118006042c1a9835f02860c6c056932b274a03540a4800f1b36030cbc7820f01b614dc45180e903721d0c5228107000a004402e40db8006042c1af81490636030c6cd892901ab042c18d8103000502b60858003022a02b2067c0cf01b6035475440cf9db2033c7b141158636040e1eb9233009a0532056c003015a48cc081411383d607b46c141038006042c1af83532d2a0c6c00780c311b607744ed94a5031d02b6085831b00060d4c1af80ad2cfa276c98890890292003c0618103132614640aa9319278e41a42ed410382160c6c001835f0292030c6cd8928815b000c91980ac81a704dc57040ad82160c6c001835306be050c6cd80c300ba469c39d801126321d2c05688b48187000c085835306be003cbc7936d246a10f2051d76d1a3d026e35c80b508ee0bcc36d87090e0e185433d96ee812717ccc4e94c10146165201cc50b130625a2000c09b007203041c58ad101262b342a280011ea65d2c8ee8ad72bba2b2a04dc0390182000c919873f24ca2b6456a804106a60d745598ac71ea604f4ba58ad6812700e4060800310761cfc087835d01963d4a01cc0390006528c7a9403981262b5c9a6800301262b5c01c86cf0e921774919805d01362b5456580c3159e5fac9238ad124922b3201ccad901362b540498ad7032e1ad48f2948d26e62b2c5688acd0a121514020862928e60fd4a7c8735109a215442786bd105e204c423887b0e9212b44ef85dd0072567430781bd0529026e0498ad700065c742ee923515b2026c56693ad01a5026e001809315ae49942eb86dd27ba495c92381028127024c04d8ad48127024c08940d3a4ca0172049c09315b218ac001926500ba567c4c686bd10aa1d2442385dd2ab1026e001809b15a2034c56785490bbe479456580c3319601749198ad881a7026c56891e515960da49238acc8137192434485cd01362b3c65385f92a7222dc0694113a3ca2b2a04dc5cd23ca22dc5658ad90a121afca6394f9120a2b32017c5cf1cd615ea002c8b70d721d2c3a481e3000a22d4a0c814505a21c2433d813e800b22dc3a195ef06161d2c3a481e30226003c4ab978f13d61994429809b0e120014b83802f04920aba089c7430cf61474ad58ba4820f48cc35c978f0d9e26ec3a48dd910a61c24b83946b25ee0b4420340d19e2a413c0a98ff2819750443f64093a46a000a020c003020e010455188c101263d7453f40418006032c53f8565020e044c55491e515420344a518a9d07022a6c075887b24664994003804115563354c0986bd0fea2ab2089d1dd07161cfc5508aa706ba0da454e8aad070a5d2c53f4107918201740008a9d070a0e0453f8a9b0006044c55183f301d6200c42089db2bde4794550810715525d2c7f68aad2a9a2a92083c3f30a06556449984530bba001c3d8936103b65e6a075c84f0bc9032e09c8093870a528c54e400daac25f5c3a44007812631ac0758c2b022a01740038b5303de041c557821f001a04d4c2c8c52801b03ac61580cb1806041c55780070126087c6358b5303de045462e800d0f12402209ac551263e0dd429a90d0800f04540038c79026a491c08783af063d04d60758c2b000e31e409a8aaf06be49041c08c18826b045402e809318d6314c0758c2b0196479462296e907de210440d9227083231740e68c62822b03ac61580cb1806001c63c8115029e4794075816518550456049800718f203ac0838c2b18d62abc0f980cb18061e2462e812d0702306408a89db0616403439d821f29c2088c03b867923ca)))) (q (q (ReplayFast.packedGroup 6 0x142401b860e807f087c11187f501890086001873f06ba0034ab9821f002e1cec00f80230012495c00c867915de18a401f81ed16b2113c35e86bf0e961d2459586b5004215da01fc73b2f5e00de2848841108a213c3b293ef12e2090413682db1c82119c8504023801a000c39d80190cf21cfc1ae9257193a24cc6c9957310e203b46d497af108620a4adb93c71b3d007e28481f913bd005e004800d00061cec00c86790e7e0d7400b8241003e0194574401f8006495c39f835d003e21f442887db0c520194011402587020002011cab503ee015a00fc50913be25c466a981305b61af457593090e961d2404882872679005e001873b0cf21cfc1ae80170a122ba417195fb07ea2c3c1c295731525005e28480030e7e0d7492b862927de213442b884f0fae21643e2887b13be25c466a9813156a0b6c35e8aeb04a61cb40fb82790caa0004031841514da4bdc3fa818908d5005633287890b1a05043ad4009801a006400a80030e7619e492b87890e7e199418789570d66157439181410056005c011969506ba4f044c4875b0b1a007c23587990a4a1454004988e803f1acc04c86a5010d005600180050e7e0d7400a803725fe007c012877a806f4bfc900922101f900ce856902702a23f6a012c0030e7e1cec04c953925fe0d7492b831b008a32cc03a80b32e1a1aec155849b051a13ea00fc0030e76495c00a801908be0264047809d1ae6529419080450d1d0056001873f06ba479410f8015297e010200ac0030e7e0d748f2821f001a495c39d80190cf22bbc0028015297e007c001873f06ba480416d873b0cf2495c1718ae9150a2ad4314872d04a600943ec885b2c023fbc0fb8415000211ac26192f715d50096427838327de5914000401f81ce014200ac0030032604439f835d23ca087ca5f86bb093a003492b873b0cf22bbc222800500e2007c01b80d3002a127401289b100663dbc7c68f3107da010a012cee91e123af47628eb1007e017a00ac0030e7e0d740028015004a5c3400c9257053e029c536832102ce13ea02fc1bf0f1e0fa412980788087127406b89b1111609bc86e876d00863cfc7b480fb05264a947ba4043853e029c190806f20dd00de76d90a3136209bc7b2829f212d007e10f90ad043e52fc06990271fb643f4779914502da03ec1f68253049e0dc401b401d91020102006c00324ae1cfc1ae873b003219e4006801d01de1e2400f94bf014a538411180b501ca010c033805f09f5019e00192570e7e0d7439d80190cf2003400e80ef0f12007ca5f80a529c2088c05a80e50086001408292f68087001479e8f9d11ed007e021801d07ca007c02080030e76006433c873f06ba2ba417191e5165257ec12080658702015e5368000803f010c020801d07ca000c39f835d24ae532c427887b003e2ad455f89df23ca2ae200fc04307ca532c42688590fae18a4020801d0032000c39d846124ae19e4577800504a607dc0008a6d23ca090400f91188087010400e8197001a000c39d80ef07ca495c00c867915de1cfc1ae8005163a2b0c5968b3304a64794584816129961af442688550e921f5c41088470bba015c7ad860b00022c4c3068fd51dd2037c1a283ff024100760019257001a1e2439d801901de19e4577873f06ba001410f94bf0082010c00e805195863b9c599401d8086007412080030e7603bc92b800d0f121cfc1ae821f297e010400c846107ca19e4002864710aa215c41087c521a2007cc088051244e2c3c55d822515c1014658c8abd044a2b8a021c0030e7e007418d83d7009a090439d80ef24ae00343c4835d043e52fc020801908c20f9433c8aef000a039c028864710aa20840219811003e04bc78a8ff3053e035c09081a31f31010e001873f06ba489c069401f8c8e215c3e28b290252094c0b086eb04ed0076001873b01de495c00687890e7e0d7410f94bf0082006433c8aef1102000c39d80ef24ae00343c4873f06ba087ca5f8a6d0002010400c867915de0014027874b06420b3418780a30d2606641c08a84801b0064001873b08ae0274190800300321cec22b809d20d2010c92b8d7307ca19e439f835d000a0904032801d0aa26044927800d003e164c3a18601024601ec35e8d0f00ce01f43238381109e307c0348c2680fb030460a825d1815019e033897702c222bc1718c7a80cf019c323884f10f60e046c28cd51b5d019e03385c080f71d2c46588b480cf0c0c129872d06661f6442793ee80cb000c39f9069013a495c4ed9311008e52940c782331465011e332969500c90076001873f0e76006422b809d00e609041ae90690086087c1f281dd008e157400e858f2402189c2ee84c51ea640e432188551042211c03380c107023d12033d817033610645c6405795862bb45258b32808f000c39f873b0032115c04e835d0086087c92b80ef0cca011a021d24723ca01ca00cc0030e760014340800324ae1cfc0078019248e038c1ae873b000a269402e80b90636509401d91a70a6a03dc286853c8077596c4d2865d01b900e600192570e7e52fc190830f0cc9006600180050e761a0401d80030e7e0d7492b800f000a269402e80190d9602e410f800f0636366c021942500721134c67853d016a44b476d90ad04e2428a01cc03901cd010ea5687bc80735094069803907e60b8c7f381a515090066001873b00ba) (q (ReplayFast.packedGroup 6 0x6e08580030012023439d8321061a0c3c1a980b90e421994a06810f0042002c0448445061605a400c835d071600142358cff00360f1c215801d2d0a020414e82b12e962204003804100d60164045803d010a03440118fd51fa23f6c7d58ebd025a00d2011c111022e008c17380251dd23b147708f13044e135c02a402593ea08ac1724023a04e054c779401d8006023439d80190156039401c801c8017002c51e846a80430c8400fc30b061a0a9cbf888d28033000c08583530012023457794db24ca2294007400980064f540044015800a0054af78f50802f1e24020806b187a25345fe4015800a3d4402782cd0e950036af78005277a2572004c015001200840608381002a002401080c100060034438957303ba1cfc1ae801724ae1cec00c867915de309c6d78b8f1b4e094c0ba90748013005c00180190012005400692570e7619e4577873f06ba007c6138daf012a279a00fc015003e0e04060401f80061cec00c8679002a007c011838517bd008e001873b003219e40068009002a051c011801724ae2bbc129910d07ea0e145d84023870a2d3200fc30b002a00240019257006e007c020803f013d007e01b8015028e005c00180190012001439d86790046216c00f82e31c623a54744983f06d21af43fa8e988047051c42780eb07ea24ec716401f802e0054004800d0006495c39d80190cf22bbc002801f1c62008c74a401f90f6005c00180190012005400692570e7619e457786ef0d7a1fd400f8e2d027a38ba00fc3f5221a094c74383691d25005e00180190012001400a873b0cf21cfc1ae925717fe33ac6778c9b197a0b8c00b814730420e04427813b10f60e143778b650d7a1afc3fa8cec802f000c92b80150e7e0d7464d800d2ae60e145b24015801a000c92b873f06ba001400b801f002a3344ab980211a1d005600f801700061cfc1ae8005002a2c4c57680210049005600f801700061cec00c86790e7e0d7400280151b72398401083811ac1005600280030e7e0d740068017003e00b40038253002900b607381f32ae6365a00fc005002e001c004800d0006495c39d80190cf22bbc39f835d003e32846c48db900470fd44f3401f802e00240028565000e003400192570e76006433c8aef003e07cc7c98b3313ce2b0a00fc01700120014003800d0006495c00f8cc312ea0fd486280430702323200fc017001200142b28007001a000c92b873b003219e4577873f06ba007c7c98b330702532c129872d0002213484e89db10b201dcae497fb1fdd007e00b8009000a001c00680030e76006433c801504a638dc53783f5070243140218d60802b0024006800324ae1cec00c867915de1cfc1ae8005214602940828077043e5724774802d08d61f7c0218014802f007c4998017001a000c39f835d00463084ab980210231008e00f8509002e000c00c80410e7619e492b8023189e18a41c08c0d06160e145a380371896046c628803f8d6a3dcc536828d2782021cb4a8400806f0c2c001873f06ba563a011c00d002e55cc03f8021801a0c2c9889805004209240934021801a1e8a00fc00d0012005c001873f06ba307c00f8c392ae60e145a2401f802e010400480030e7e0d7460f81f300321cec33c8c4124ae2fdc497892b001a111400f8257004243141fc83ed00460b9c01b82e50ea63b6c3b992ff012e3d9201bc73f01f20494332900c8047000c39f835d183e00141c090ad18160124af790d11ea21a4c2878edb2f3a3d92010c00324ae00245fb873b003219e4620872d125e003400284450e7e0d74052810500ee088cae480cd01ca11ac20a802307f20084779979d1ef100861fc82570e5a0104001925700423c5475886eb012e1ed42f840238c523be49e786bd2d05008639f83f907da4aa4172876d01f204943ba8665209e4df479f401f8012000c39f835d183e006400692570e7619e45778445000a428c01b910d014a01dc11182e707f23ba4072806d25963dba00bc00900061cec00c867924ae005c00f802103e600fa010c01f05c6005c004800d0006495c39d80190cf21cfc1ae8005007e00844ac838118fe0c2caf78043215a01247a8846b0142011ca5f4021800a000c39f835d24ae1cec00c867915de007c17180230012005c01f803704a2093c006838100420dc45048d2d061657bc02190c5215a0fe41f680491ea21a4c06790d108d61404050882b008e4032021d5ef13b60c2c004800d0006495c39d80190cf22bbc39f835d000a041403b94e12b922034440834508d64bdc12480a126da2372010c2530e5a008201fc2e3160a2ae41c0800114da09040a54023803e005c004800d0006495c0118cb72ae60e145ae4023803e0b8c00b8009001a000c92b873b003219e4577873f06ba00140118253006f428c08290fc8047383cab983851765007e00b80090006495c39d80190cf21cfc1ae8d851926094c396801f00430024006800324ae1cec00c867915de1cfc1ae80052146029408280772b9243f4440812f08d61bac12080bc803f000c39d80190cf21cfc1ae80170012361492b8c9304a62b7c5778113170e07947ea815102ae406c774969526e1005e4998021002e000c39d801f0046002492b80190cf22bbc39f835d192a18a422786bd0d7e1d2c3a48d950bba078c35a803f006e07b45c487f5291a0eac064807a806f) (ReplayFast.packedGroup 5 0x5c011824106ba0e2c0028019004a52fc00981e501e22e1c1d980d90fd601744278679004d009697392210065006601282e3003100965ed8bb72bc22f12010c0090216001c001808d0e763cec00b8023063609041ae8353071600143a6874b26a61af408786790142006c2358617244200cc00c82e3176e2fa45e28b6b07ea058200ccb87171257845c640178046042c003831b00060024046835d0716010400e80b5016602dc0298019297e4bfc91080250e46474400b92f70336008200bc10b00060024046873b004600640208007297e5f7c31198690636009439185b5003a02d405b80b300a60e2c97f85f301de3cec2ee835d06a6005c02c8385168e2d443d28b44804b00240858003011a1cec01180190082001ca5f97df0c4a4bfc91086230be60e2c6cd80ef1e760074a359869000a17743a18679016a02dc059805304820d741a98627004a22d497b939f002e01ac02c8643109a0e144178b510b762d12012c6a10dcd008e08580070636000c004808d0e760d741a987890cca04249a988a5005200ac3919465023e1e2a00cc009011a010400e80f301ca001c08592e7016e02bc12080030e760d4c1c58019114a056c04998830d7a1054beb865d00262fdc620872d0be10066004808d00820074079800702164b9c001873b015e0c6c0878679014211ac3f6801880432cfc1c08b40803f173c2e882c0803b042c003831b00060024046873b06a600743a185d30b9e007c08787890cf20064050930f297e11ac05286fe803f002400e85d10216000c046873b06a600142f993530e26188cbef816b297e163c0848664803b042c0018009011a0d4c00e93530e26517a00ec015000e000c004808d02161cec18d835d06a6043c3c486790032006cbef851b297e02940af821b2bde014a00dc62525ce018200cc3d723ba0b0200ac10b00060024046873b06ba20ec79d810f08c2032c3334007800e042c00180091076043c046873b06ba3d7c2e780150cce11843d140158012001c41d80030216043c005c0af0fd9001e001808d02160d741a98321000e4bfc00a801e800f000c0858009011a1cec190872106a60c3c332940d021e0c2c00c835d000e057c297803900822204001810b0e760d749ca92830e95001e0048003011a042c190830b06a60d740028007009e00c43a58a5b059a00e405f8f52800f00248ee80030e760064440800302160024046873b06421c841a9830f0cca5034087801b0042012c20883c707ca0c3405c800b01121114185816900320d741c58005000e0104a5f8e7330d65d2c2fa808111a601ac02c82b10116172401e808501a20e0401180c71829))) (q (q (ReplayFast.packedGroup 3 0x14340838b063602dc086801900e611ac05085f30d364824c034013a4422284a5f400b800a000c004808d02161cec00e86810716001c18d8023003200041ae835303ba03149a980a1001611ac97f92e70335002e004801d021602bc003831b07ae1fb4be440018216001c18d8009000201341eb840d2f92007c00580148003005c08580070482000c004808d06ba0d4c1c580051e76004c5458a8515022a5c5478a8905c60e04000836902622a541598a928027008c08580070636000c004808d0e760e2c00e80b7021a006400992ff01ca52fa00cd7df01e652fa009c02107120074004810b000e000c046873b1e76) (ReplayFast.packedGroup 2 0x2b7c57287ed2bc22b82006c0110017008c08580070636000c004808d0e760d4c932800f007604ca002c00300120e2c0858007003a02dc057808d0e76008c00c8001000a1a04005800d0026005c00a92ff25ce1894a35805b0335005e05980af201600bc78c8232802b0074011810b000e000c004808d0e76)) (q (ReplayFast.packedGroup 1 0x234006800b000e0c6c1ae83530002083c2e993a5019601cc00d931701c24e72000c00302160024046800d0016001c120835d071600040028385119a) (ReplayFast.packedGroup 0 0x124774001810b0012)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok41331 : (runProg 6 (evenMask 217) (s41331,get4 s41331 0) p41331).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.H4 := by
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
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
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
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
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
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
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
  have Z405 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z444 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z447 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z455 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z465 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z466 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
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
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z520 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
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
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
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
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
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
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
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
  have Z868 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z880 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z928 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z991 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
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
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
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
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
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
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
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
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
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
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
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
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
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
  have Z1718 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1731 := (m.upC 33 0 [37, 49, 1] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1739 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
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
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1803 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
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
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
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
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1877 := (m.upC 36 0 [37, 32, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1908 := (m.upC 36 1 [38, 32, 44] (by decide))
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
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2043 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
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
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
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
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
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
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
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
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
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
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2424 := (m.lowC 46 0 [47, 44, 42, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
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
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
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
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2570 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2625 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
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
  have Z2652 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2698 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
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
  have Z2746 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2748 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2749 := (m.upC 52 1 [53, 54, 20] (by decide))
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
  have Z2800 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2806 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2807 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2812 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2813 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2828 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2829 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2831 := (m.upC 54 0 [55, 50, 38] (by decide))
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
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2907 := (m.upC 55 1 [54, 53, 39] (by decide))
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
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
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
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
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
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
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
  have Z3975 := (m.poolC true [11, 13] [4] 0 0 (by decide))
  have Z3976 := (m.poolC true [11, 13] [4] 0 1 (by decide))
  have Z3978 := (m.poolC true [11, 19] [2] 1 0 (by decide))
  have Z3980 := (m.poolC true [11, 19] [4] 0 1 (by decide))
  have Z3990 := (m.poolC true [11, 26] [2] 1 0 (by decide))
  have Z3992 := (m.poolC true [11, 26] [4] 0 1 (by decide))
  have Z3994 := (m.poolC true [11, 28] [2] 1 0 (by decide))
  have Z3996 := (m.poolC true [11, 28] [4] 0 1 (by decide))
  have Z3998 := (m.poolC true [11, 31] [2] 1 0 (by decide))
  have Z4000 := (m.poolC true [11, 31] [4] 0 1 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4006 := (m.poolC true [11, 37] [2] 1 0 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4011 := (m.poolC true [11, 41] [4] 0 0 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4018 := (m.poolC true [11, 44] [2] 1 0 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4024 := (m.poolC true [11, 47] [4] 0 1 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4034 := (m.poolC true [11, 52] [2] 1 0 (by decide))
  have Z4038 := (m.poolC true [11, 55] [2] 1 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4044 := (m.poolC true [11, 59] [4] 0 1 (by decide))
  have Z4050 := (m.poolC true [13, 19] [2] 1 0 (by decide))
  have Z4062 := (m.poolC true [13, 26] [2] 1 0 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4065 := (m.poolC true [13, 28] [2] 0 0 (by decide))
  have Z4067 := (m.poolC true [13, 28] [4] 0 0 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4072 := (m.poolC true [13, 31] [4] 0 1 (by decide))
  have Z4073 := (m.poolC true [13, 35] [2] 0 0 (by decide))
  have Z4074 := (m.poolC true [13, 35] [2] 1 0 (by decide))
  have Z4075 := (m.poolC true [13, 35] [4] 0 0 (by decide))
  have Z4076 := (m.poolC true [13, 35] [4] 0 1 (by decide))
  have Z4078 := (m.poolC true [13, 37] [2] 1 0 (by decide))
  have Z4080 := (m.poolC true [13, 37] [4] 0 1 (by decide))
  have Z4081 := (m.poolC true [13, 41] [2] 0 0 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4083 := (m.poolC true [13, 41] [4] 0 0 (by decide))
  have Z4086 := (m.poolC true [13, 42] [2] 1 0 (by decide))
  have Z4088 := (m.poolC true [13, 42] [4] 0 1 (by decide))
  have Z4090 := (m.poolC true [13, 44] [2] 1 0 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4102 := (m.poolC true [13, 50] [2] 1 0 (by decide))
  have Z4103 := (m.poolC true [13, 50] [4] 0 0 (by decide))
  have Z4108 := (m.poolC true [13, 52] [4] 0 1 (by decide))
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
  have Z4145 := (m.poolC true [19, 37] [2] 0 0 (by decide))
  have Z4146 := (m.poolC true [19, 37] [2] 1 0 (by decide))
  have Z4147 := (m.poolC true [19, 37] [4] 0 0 (by decide))
  have Z4150 := (m.poolC true [19, 41] [2] 1 0 (by decide))
  have Z4154 := (m.poolC true [19, 42] [2] 1 0 (by decide))
  have Z4156 := (m.poolC true [19, 42] [4] 0 1 (by decide))
  have Z4158 := (m.poolC true [19, 44] [2] 1 0 (by decide))
  have Z4160 := (m.poolC true [19, 44] [4] 0 1 (by decide))
  have Z4162 := (m.poolC true [19, 47] [2] 1 0 (by decide))
  have Z4170 := (m.poolC true [19, 50] [2] 1 0 (by decide))
  have Z4172 := (m.poolC true [19, 50] [4] 0 1 (by decide))
  have Z4174 := (m.poolC true [19, 52] [2] 1 0 (by decide))
  have Z4176 := (m.poolC true [19, 52] [4] 0 1 (by decide))
  have Z4178 := (m.poolC true [19, 55] [2] 1 0 (by decide))
  have Z4180 := (m.poolC true [19, 55] [4] 0 1 (by decide))
  have Z4182 := (m.poolC true [19, 59] [2] 1 0 (by decide))
  have Z4184 := (m.poolC true [19, 59] [4] 0 1 (by decide))
  have Z4314 := (m.poolC true [26, 28] [2] 1 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4318 := (m.poolC true [26, 31] [2] 1 0 (by decide))
  have Z4320 := (m.poolC true [26, 31] [4] 0 1 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4326 := (m.poolC true [26, 37] [2] 1 0 (by decide))
  have Z4328 := (m.poolC true [26, 37] [4] 0 1 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4338 := (m.poolC true [26, 44] [2] 1 0 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4351 := (m.poolC true [26, 50] [4] 0 0 (by decide))
  have Z4352 := (m.poolC true [26, 50] [4] 0 1 (by decide))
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
  have Z4376 := (m.poolC true [28, 35] [4] 0 1 (by decide))
  have Z4378 := (m.poolC true [28, 37] [2] 1 0 (by decide))
  have Z4380 := (m.poolC true [28, 37] [4] 0 1 (by decide))
  have Z4381 := (m.poolC true [28, 41] [2] 0 0 (by decide))
  have Z4382 := (m.poolC true [28, 41] [2] 1 0 (by decide))
  have Z4384 := (m.poolC true [28, 41] [4] 0 1 (by decide))
  have Z4386 := (m.poolC true [28, 42] [2] 1 0 (by decide))
  have Z4388 := (m.poolC true [28, 42] [4] 0 1 (by decide))
  have Z4390 := (m.poolC true [28, 44] [2] 1 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4394 := (m.poolC true [28, 47] [2] 1 0 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4402 := (m.poolC true [28, 50] [2] 1 0 (by decide))
  have Z4403 := (m.poolC true [28, 50] [4] 0 0 (by decide))
  have Z4404 := (m.poolC true [28, 50] [4] 0 1 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4410 := (m.poolC true [28, 55] [2] 1 0 (by decide))
  have Z4412 := (m.poolC true [28, 55] [4] 0 1 (by decide))
  have Z4413 := (m.poolC true [28, 59] [2] 0 0 (by decide))
  have Z4414 := (m.poolC true [28, 59] [2] 1 0 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4424 := (m.poolC true [31, 35] [4] 0 1 (by decide))
  have Z4426 := (m.poolC true [31, 37] [2] 1 0 (by decide))
  have Z4428 := (m.poolC true [31, 37] [4] 0 1 (by decide))
  have Z4430 := (m.poolC true [31, 41] [2] 1 0 (by decide))
  have Z4431 := (m.poolC true [31, 41] [4] 0 0 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4438 := (m.poolC true [31, 44] [2] 1 0 (by decide))
  have Z4440 := (m.poolC true [31, 44] [4] 0 1 (by decide))
  have Z4442 := (m.poolC true [31, 47] [2] 1 0 (by decide))
  have Z4449 := (m.poolC true [31, 50] [2] 0 0 (by decide))
  have Z4450 := (m.poolC true [31, 50] [2] 1 0 (by decide))
  have Z4451 := (m.poolC true [31, 50] [4] 0 0 (by decide))
  have Z4453 := (m.poolC true [31, 52] [2] 0 0 (by decide))
  have Z4454 := (m.poolC true [31, 52] [2] 1 0 (by decide))
  have Z4455 := (m.poolC true [31, 52] [4] 0 0 (by decide))
  have Z4456 := (m.poolC true [31, 52] [4] 0 1 (by decide))
  have Z4458 := (m.poolC true [31, 55] [2] 1 0 (by decide))
  have Z4460 := (m.poolC true [31, 55] [4] 0 1 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4469 := (m.poolC true [35, 37] [2] 0 0 (by decide))
  have Z4470 := (m.poolC true [35, 37] [2] 1 0 (by decide))
  have Z4471 := (m.poolC true [35, 37] [4] 0 0 (by decide))
  have Z4472 := (m.poolC true [35, 37] [4] 0 1 (by decide))
  have Z4473 := (m.poolC true [35, 41] [2] 0 0 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4475 := (m.poolC true [35, 41] [4] 0 0 (by decide))
  have Z4476 := (m.poolC true [35, 41] [4] 0 1 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4482 := (m.poolC true [35, 44] [2] 1 0 (by decide))
  have Z4484 := (m.poolC true [35, 44] [4] 0 1 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4498 := (m.poolC true [35, 52] [2] 1 0 (by decide))
  have Z4500 := (m.poolC true [35, 52] [4] 0 1 (by decide))
  have Z4502 := (m.poolC true [35, 55] [2] 1 0 (by decide))
  have Z4504 := (m.poolC true [35, 55] [4] 0 1 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4508 := (m.poolC true [35, 59] [4] 0 1 (by decide))
  have Z4513 := (m.poolC true [37, 41] [2] 0 0 (by decide))
  have Z4514 := (m.poolC true [37, 41] [2] 1 0 (by decide))
  have Z4515 := (m.poolC true [37, 41] [4] 0 0 (by decide))
  have Z4518 := (m.poolC true [37, 42] [2] 1 0 (by decide))
  have Z4526 := (m.poolC true [37, 47] [2] 1 0 (by decide))
  have Z4534 := (m.poolC true [37, 50] [2] 1 0 (by decide))
  have Z4535 := (m.poolC true [37, 50] [4] 0 0 (by decide))
  have Z4536 := (m.poolC true [37, 50] [4] 0 1 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4540 := (m.poolC true [37, 52] [4] 0 1 (by decide))
  have Z4542 := (m.poolC true [37, 55] [2] 1 0 (by decide))
  have Z4545 := (m.poolC true [37, 59] [2] 0 0 (by decide))
  have Z4546 := (m.poolC true [37, 59] [2] 1 0 (by decide))
  have Z4547 := (m.poolC true [37, 59] [4] 0 0 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4555 := (m.poolC true [41, 42] [4] 0 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4563 := (m.poolC true [41, 47] [4] 0 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4571 := (m.poolC true [41, 50] [4] 0 0 (by decide))
  have Z4574 := (m.poolC true [41, 52] [2] 1 0 (by decide))
  have Z4576 := (m.poolC true [41, 52] [4] 0 1 (by decide))
  have Z4577 := (m.poolC true [41, 55] [2] 0 0 (by decide))
  have Z4578 := (m.poolC true [41, 55] [2] 1 0 (by decide))
  have Z4579 := (m.poolC true [41, 55] [4] 0 0 (by decide))
  have Z4580 := (m.poolC true [41, 55] [4] 0 1 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4592 := (m.poolC true [42, 44] [4] 0 1 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4603 := (m.poolC true [42, 50] [4] 0 0 (by decide))
  have Z4606 := (m.poolC true [42, 52] [2] 1 0 (by decide))
  have Z4610 := (m.poolC true [42, 55] [2] 1 0 (by decide))
  have Z4612 := (m.poolC true [42, 55] [4] 0 1 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4616 := (m.poolC true [42, 59] [4] 0 1 (by decide))
  have Z4622 := (m.poolC true [44, 47] [2] 1 0 (by decide))
  have Z4631 := (m.poolC true [44, 50] [4] 0 0 (by decide))
  have Z4634 := (m.poolC true [44, 52] [2] 1 0 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4638 := (m.poolC true [44, 55] [2] 1 0 (by decide))
  have Z4642 := (m.poolC true [44, 59] [2] 1 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4655 := (m.poolC true [47, 50] [4] 0 0 (by decide))
  have Z4658 := (m.poolC true [47, 52] [2] 1 0 (by decide))
  have Z4662 := (m.poolC true [47, 55] [2] 1 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4694 := (m.poolC true [50, 52] [2] 1 0 (by decide))
  have Z4695 := (m.poolC true [50, 52] [4] 0 0 (by decide))
  have Z4696 := (m.poolC true [50, 52] [4] 0 1 (by decide))
  have Z4698 := (m.poolC true [50, 55] [2] 1 0 (by decide))
  have Z4699 := (m.poolC true [50, 55] [4] 0 0 (by decide))
  have Z4700 := (m.poolC true [50, 55] [4] 0 1 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4710 := (m.poolC true [52, 55] [2] 1 0 (by decide))
  have Z4714 := (m.poolC true [52, 59] [2] 1 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4722 := (m.poolC true [55, 59] [2] 1 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z4733 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [11, 13, 52] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [11, 19, 44] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [11, 19, 50] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [11, 19, 52] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [11, 26, 52] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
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
  have Z4833 := (m.poolC true [11, 31, 50] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [11, 31, 52] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [11, 35, 52] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [11, 37, 50] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [11, 37, 52] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [11, 42, 50] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [11, 42, 52] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [11, 44, 52] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [11, 47, 52] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [11, 50, 52] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [11, 50, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [11, 52, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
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
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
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
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [13, 35, 52] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [13, 42, 52] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [13, 52, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [19, 26, 44] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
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
  have Z5123 := (m.poolC true [19, 31, 52] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [19, 35, 52] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [19, 37, 50] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [19, 37, 52] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [19, 41, 50] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [19, 41, 52] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [19, 42, 52] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [19, 47, 52] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [19, 50, 52] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [19, 52, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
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
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 52] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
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
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 35, 52] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 52] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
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
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 52] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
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
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [35, 42, 50] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [35, 44, 50] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [35, 52, 55] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [37, 42, 52] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [37, 50, 52] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [37, 52, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 52] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 52, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 52] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 52, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 12, 23] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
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
  have Z6836 := (m.poolC false [3, 23, 46] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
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
  have Z6884 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 43, 54] [] 0 0 (by decide))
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
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 36] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 43, 54] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [10, 12, 39] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 43] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [10, 12, 51] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 20, 27] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 20, 43] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 23, 36] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 27, 36] [] 0 0 (by decide))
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
  have Z7296 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [12, 17, 43] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [12, 18, 33] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [12, 18, 39] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [12, 18, 43] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [12, 18, 51] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [12, 23, 51] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 30, 39] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [12, 33, 43] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 36, 43] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 20, 34] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 20, 43] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 27, 36] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 36, 43] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 20, 33] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 23, 54] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 36, 43] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [20, 34, 43] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [20, 36, 43] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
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
  have Z7720 := (m.poolC false [23, 36, 46] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [23, 36, 51] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [23, 46, 51] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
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
  have Z7774 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 36, 43] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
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
  have Z7821 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [36, 43, 46] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [36, 46, 51] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [36, 51, 54] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  intro h28 h30 h44 h46 h50 h52 h54 h61 h64 h74 h84 h86 h90 h94 h108 h123 h127 h128
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := posOk (f:=f) (i:=30) ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mpr h30)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u50 := posOk (f:=f) (i:=50) ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mpr h50)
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
  have u114 := (R u50 Z2560 50)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u58 := (R u62 (R u30 Z3190 30) 62)
  have u63 := (R u127 Z3211 127)
  have u122 := (R u126 (R u121 (R u90 Z2998 90) 121) 126)
  have u125 := (R u127 (R u126 (R u121 Z3151 121) 126) 127)
  have good : Claims4 f s41331 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3651,(R Z7178 u28 28),(R u1 Z4 1)⟩,⟨Z790,Z4518,Z790,Z790⟩,⟨Z1743,(R Z5098 u84 84),Z1743,Z1743⟩,⟨(R u127 Z2444 127),Z5700,(R u127 Z2444 127),(R u127 Z2444 127)⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),Z3830,(R (R Z7366 u44 44) u108 108),(R u7 (R u1 Z195 1) 7)⟩,⟨(R Z1044 u22 22),Z4736,(R Z1044 u22 22),(R Z1044 u22 22)⟩,⟨Z1893,Z5421,Z1893,Z1893⟩,⟨(R (R Z2715 u84 84) u114 114),Z5811,(R (R Z2715 u84 84) u114 114),(R (R Z2715 u84 84) u114 114)⟩⟩,⟨⟨(R u1 Z402 1),Z4080,Z7587,(R u1 Z402 1)⟩,⟨Z1235,Z4849,Z1235,Z1235⟩,⟨Z2038,Z5510,Z2038,Z2038⟩,⟨Z2920,(R (R Z6846 u28 28) u52 52),Z2920,Z2920⟩⟩,⟨⟨Z629,Z4378,Z7769,Z629⟩,⟨(R u62 (R u30 Z1504 30) 62),Z4976,(R u62 (R u30 Z1504 30) 62),(R u62 (R u30 Z1504 30) 62)⟩,⟨Z2204,Z5600,Z2204,Z2204⟩,⟨Z3385,(R Z6996 u28 28),Z3385,Z3385⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3713,(R (R Z7234 u44 44) u108 108),(R u65 Z27 65)⟩,⟨Z808,Z4564,Z808,Z808⟩,⟨Z1787,(R Z5117 u84 84),Z1787,Z1787⟩,⟨(R Z2504 u128 128),Z5723,(R Z2504 u128 128),(R Z2504 u128 128)⟩⟩,⟨⟨(R u86 Z289 86),Z3866,Z7418,(R u86 Z289 86)⟩,⟨(R u86 Z1115 86),(R Z4757 u84 84),(R u86 Z1115 86),(R u86 Z1115 86)⟩,⟨Z1928,Z5440,Z1928,Z1928⟩,⟨Z2758,Z5866,Z2758,Z2758⟩⟩,⟨⟨(R Z466 u26 26),(R Z4132 u84 84),Z7636,(R Z466 u26 26)⟩,⟨(R (R (R u90 (R Z1339 u74 74) 90) u94 94) u122 122),Z4876,(R (R (R u90 (R Z1339 u74 74) 90) u94 94) u122 122),(R (R (R u90 (R Z1339 u74 74) 90) u94 94) u122 122)⟩,⟨Z2067,Z5529,Z2067,Z2067⟩,⟨(R u121 Z2963 121),(R Z6884 u74 74),(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R u30 Z658 30),Z4412,(R (R (R Z7813 u44 44) u52 52) u108 108),(R u30 Z658 30)⟩,⟨(R u127 Z1592 127),Z4995,(R u127 Z1592 127),(R u127 Z1592 127)⟩,⟨Z2313,Z5621,Z2313,Z2313⟩,⟨Z3437,(R (R Z7033 u44 44) u108 108),Z3437,Z3437⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3759,(R Z7270 u52 52),(R u1 Z45 1)⟩,⟨Z864,Z4606,Z864,Z864⟩,⟨Z1816,(R Z5143 u84 84),Z1816,Z1816⟩,⟨(R (R (R (R u50 Z2581 50) u52 52) u54 54) u58 58),Z5753,(R (R (R (R u50 Z2581 50) u52 52) u54 54) u58 58),(R (R (R (R u50 Z2581 50) u52 52) u54 54) u58 58)⟩⟩,⟨⟨(R u71 Z328 71),(R Z3980 u84 84),Z7461,(R u71 Z328 71)⟩,⟨(R u7 Z1146 7),Z4809,(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z1963,Z5460,Z1963,Z1963⟩,⟨Z2828,Z6751,Z2828,Z2828⟩⟩,⟨⟨Z532,(R Z4174 u84 84),(R (R Z7701 u44 44) u108 108),Z532⟩,⟨Z1379,(R Z4908 u84 84),Z1379,Z1379⟩,⟨Z2083,Z5549,Z2083,Z2083⟩,⟨(R (R (R Z3123 u108 108) u122 122) u128 128),(R Z6915 u52 52),(R (R (R Z3123 u108 108) u122 122) u128 128),(R (R (R Z3123 u108 108) u122 122) u128 128)⟩⟩,⟨⟨(R u7 Z713 7),Z4450,(R (R (R Z7849 u44 44) u52 52) u108 108),(R u7 Z713 7)⟩,⟨(R (R Z1655 u94 94) u128 128),Z5016,(R (R Z1655 u94 94) u128 128),(R (R Z1655 u94 94) u128 128)⟩,⟨(R Z2345 u125 125),Z5650,(R Z2345 u125 125),(R Z2345 u125 125)⟩,⟨Z3510,(R Z7071 u74 74),Z3510,Z3510⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3792,Z7295,(R u71 (R u65 Z127 65) 71)⟩,⟨Z958,Z4666,Z958,Z958⟩,⟨Z1856,(R Z5165 u84 84),Z1856,Z1856⟩,⟨Z2649,Z5780,Z2649,Z2649⟩⟩,⟨⟨(R u7 Z344 7),Z4034,(R (R Z7497 u44 44) u108 108),(R u7 Z344 7)⟩,⟨Z1199,Z4828,Z1199,Z1199⟩,⟨(R u7 Z1992 7),Z5481,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u127 Z2866 127),(R (R Z6802 u44 44) u108 108),(R u127 Z2866 127),(R u127 Z2866 127)⟩⟩,⟨⟨Z578,Z4340,(R (R Z7739 u28 28) u52 52),Z578⟩,⟨(R Z1445 u84 84),Z4957,(R Z1445 u84 84),(R Z1445 u84 84)⟩,⟨(R u121 Z2128 121),Z5578,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨Z3327,Z6940,Z3327,Z3327⟩⟩,⟨⟨(R u71 Z749 71),Z4475,(R u71 Z749 71),(R u71 Z749 71)⟩,⟨(R u65 Z1704 65),Z5038,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2403,Z5672,Z2403,Z2403⟩,⟨Z3596,(R (R (R Z7141 u44 44) u74 74) u108 108),Z3596,Z3596⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3663,(R Z7192 u28 28),(R u1 Z13 1)⟩,⟨Z796,Z4536,Z796,Z796⟩,⟨(R Z1759 u114 114),(R Z5103 u84 84),(R Z1759 u114 114),(R Z1759 u114 114)⟩,⟨Z2463,Z5708,Z2463,Z2463⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),Z3837,Z7378,(R u71 (R u65 Z221 65) 71)⟩,⟨(R u86 Z1054 86),Z4740,(R u86 Z1054 86),(R u86 Z1054 86)⟩,⟨Z1903,Z5426,Z1903,Z1903⟩,⟨Z2719,Z5820,Z2719,Z2719⟩⟩,⟨⟨(R u65 Z428 65),Z4086,(R (R Z7595 u28 28) u52 52),(R u65 Z428 65)⟩,⟨(R u121 (R u90 Z1265 90) 121),Z4856,(R u121 (R u90 Z1265 90) 121),(R u121 (R u90 Z1265 90) 121)⟩,⟨Z2044,Z5514,Z2044,Z2044⟩,⟨(R Z2928 u128 128),(R (R Z6859 u44 44) u108 108),(R Z2928 u128 128),(R Z2928 u128 128)⟩⟩,⟨⟨Z637,Z4384,(R (R Z7778 u44 44) u108 108),Z637⟩,⟨Z1553,Z4981,Z1553,Z1553⟩,⟨Z2226,Z5605,Z2226,Z2226⟩,⟨Z3412,(R (R Z7005 u44 44) u108 108),Z3412,Z3412⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3719,(R Z7246 u52 52),(R u65 Z31 65)⟩,⟨(R u1 Z817 1),Z4576,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1791,(R Z5123 u84 84),Z1791,Z1791⟩,⟨(R u57 (R u50 Z2509 50) 57),Z5729,(R u57 (R u50 Z2509 50) 57),(R u57 (R u50 Z2509 50) 57)⟩⟩,⟨⟨(R u86 Z293 86),Z3895,(R (R Z7430 u44 44) u108 108),(R u86 Z293 86)⟩,⟨(R (R u86 Z1124 86) u94 94),(R Z4761 u84 84),(R (R u86 Z1124 86) u94 94),(R (R u86 Z1124 86) u94 94)⟩,⟨(R (R Z1948 u46 46) u54 54),Z5445,(R (R Z1948 u46 46) u54 54),(R (R Z1948 u46 46) u54 54)⟩,⟨(R Z2767 u125 125),Z6716,(R Z2767 u125 125),(R Z2767 u125 125)⟩⟩,⟨⟨Z499,(R Z4142 u84 84),(R (R Z7663 u44 44) u108 108),Z499⟩,⟨Z1358,Z4884,Z1358,Z1358⟩,⟨Z2071,Z5534,Z2071,Z2071⟩,⟨(R u57 Z3022 57),(R Z6892 u74 74),(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨Z680,Z4416,(R Z7825 u52 52),Z680⟩,⟨(R u127 Z1598 127),Z5000,(R u127 Z1598 127),(R u127 Z1598 127)⟩,⟨(R (R Z2320 u46 46) u61 61),Z5627,(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,⟨Z3446,(R (R Z7043 u28 28) u74 74),Z3446,Z3446⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3763,Z7278,(R u65 Z67 65)⟩,⟨(R u90 (R u86 Z895 86) 90),Z4616,(R u90 (R u86 Z895 86) 90),(R u90 (R u86 Z895 86) 90)⟩,⟨Z1822,(R Z5148 u84 84),Z1822,Z1822⟩,⟨Z2613,Z5758,Z2613,Z2613⟩⟩,⟨⟨(R u71 Z332 71),Z3996,Z7469,(R u71 Z332 71)⟩,⟨(R u71 Z1161 71),Z4814,(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨Z1971,Z5465,Z1971,Z1971⟩,⟨(R Z2850 u63 63),Z6763,(R Z2850 u63 63),(R Z2850 u63 63)⟩⟩,⟨⟨Z543,(R Z4182 u84 84),(R (R Z7714 u44 44) u108 108),Z543⟩,⟨(R Z1391 u123 123),(R Z4912 u84 84),(R Z1391 u123 123),(R Z1391 u123 123)⟩,⟨(R u57 Z2095 57),Z5556,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R (R u127 (R (R Z3258 u123 123) u125 125) 127) u128 128),Z6923,(R (R u127 (R (R Z3258 u123 123) u125 125) 127) u128 128),(R (R u127 (R (R Z3258 u123 123) u125 125) 127) u128 128)⟩⟩,⟨⟨(R u7 Z720 7),Z4455,(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R u1 Z1663 1),Z5021,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u126 Z2380 126),Z5656,(R u126 Z2380 126),(R u126 Z2380 126)⟩,⟨Z3519,(R Z7075 u74 74),Z3519,Z3519⟩⟩⟩,⟨⟨⟨Z162,Z3806,Z7300,Z162⟩,⟨(R Z968 u84 84),Z4696,(R Z968 u84 84),(R Z968 u84 84)⟩,⟨(R Z1865 u108 108),(R Z5174 u84 84),(R Z1865 u108 108),(R Z1865 u108 108)⟩,⟨Z2658,Z5786,Z2658,Z2658⟩⟩,⟨⟨(R u71 Z364 71),(R Z4050 u84 84),(R Z7520 u52 52),(R u71 Z364 71)⟩,⟨(R Z1203 u22 22),Z4833,(R Z1203 u22 22),(R Z1203 u22 22)⟩,⟨(R u71 Z2007 71),Z5486,(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨Z2878,(R (R Z6814 u44 44) u108 108),Z2878,Z2878⟩⟩,⟨⟨(R (R Z594 u74 74) u108 108),Z4352,(R (R Z7746 u28 28) u52 52),(R (R Z594 u74 74) u108 108)⟩,⟨(R u30 Z1453 30),Z4962,(R u30 Z1453 30),(R u30 Z1453 30)⟩,⟨(R (R (R Z2157 u44 44) u46 46) u58 58),Z5584,(R (R (R Z2157 u44 44) u46 46) u58 58),(R (R (R Z2157 u44 44) u46 46) u58 58)⟩,⟨Z3339,(R (R Z6955 u44 44) u108 108),Z3339,Z3339⟩⟩,⟨⟨Z768,Z4484,Z768,Z768⟩,⟨Z1714,Z5048,Z1714,Z1714⟩,⟨(R Z2424 u63 63),Z5678,(R Z2424 u63 63),(R Z2424 u63 63)⟩,⟨Z3613,(R (R Z7150 u52 52) u74 74),Z3613,Z3613⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3675,(R Z7205 u28 28),(R u1 Z18 1)⟩,⟨Z800,Z4545,Z800,Z800⟩,⟨(R Z1763 u114 114),(R Z5107 u84 84),(R Z1763 u114 114),(R Z1763 u114 114)⟩,⟨(R (R Z2479 u44 44) u64 64),Z5713,(R (R Z2479 u44 44) u64 64),(R (R Z2479 u44 44) u64 64)⟩⟩,⟨⟨Z247,Z3854,Z7398,Z247⟩,⟨Z1075,Z4744,Z1075,Z1075⟩,⟨Z1914,Z5431,Z1914,Z1914⟩,⟨(R (R Z2741 u54 54) u61 61),Z5835,(R (R Z2741 u54 54) u61 61),(R (R Z2741 u54 54) u61 61)⟩⟩,⟨⟨Z444,Z4102,Z7613,Z444⟩,⟨(R u121 Z1274 121),Z4864,(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨Z2052,Z5519,Z2052,Z2052⟩,⟨(R u57 Z2940 57),Z6869,(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨Z649,Z4392,(R (R (R Z7792 u44 44) u52 52) u108 108),Z649⟩,⟨(R Z1577 u63 63),Z4986,(R Z1577 u63 63),(R Z1577 u63 63)⟩,⟨(R (R Z2238 u108 108) u123 123),Z5610,(R (R Z2238 u108 108) u123 123),(R (R Z2238 u108 108) u123 123)⟩,⟨Z3424,Z7017,Z3424,Z3424⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3735,(R (R (R Z7253 u28 28) u44 44) u108 108),(R u1 Z36 1)⟩,⟨(R u65 Z843 65),Z4580,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1796,(R Z5128 u84 84),Z1796,Z1796⟩,⟨(R u57 Z2518 57),Z5735,(R u57 Z2518 57),(R u57 Z2518 57)⟩⟩,⟨⟨(R u71 Z319 71),Z3918,(R Z7444 u28 28),(R u71 Z319 71)⟩,⟨Z1129,(R Z4766 u84 84),Z1129,Z1129⟩,⟨Z1952,Z5450,Z1952,Z1952⟩,⟨(R u126 Z2800 126),(R (R Z6727 u44 44) u108 108),(R u126 Z2800 126),(R u126 Z2800 126)⟩⟩,⟨⟨Z512,(R Z4150 u84 84),(R Z7671 u52 52),Z512⟩,⟨(R Z1364 u28 28),Z4894,(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨Z2075,Z5539,Z2075,Z2075⟩,⟨Z3071,(R (R (R Z6897 u44 44) u74 74) u108 108),Z3071,Z3071⟩⟩,⟨⟨(R (R Z699 u74 74) u94 94),Z4428,(R Z7835 u52 52),(R (R Z699 u74 74) u94 94)⟩,⟨(R u30 Z1620 30),Z5005,(R u30 Z1620 30),(R u30 Z1620 30)⟩,⟨Z2325,Z5634,Z2325,Z2325⟩,⟨Z3472,(R Z7055 u74 74),Z3472,Z3472⟩⟩⟩,⟨⟨⟨Z88,Z3778,(R Z7285 u52 52),Z88⟩,⟨Z922,Z4636,Z922,Z922⟩,⟨(R (R Z1843 u44 44) u52 52),(R Z5153 u84 84),(R (R Z1843 u44 44) u52 52),(R (R Z1843 u44 44) u52 52)⟩,⟨(R Z2634 u52 52),Z5764,(R Z2634 u52 52),(R Z2634 u52 52)⟩⟩,⟨⟨(R u7 Z336 7),Z4006,(R (R Z7479 u44 44) u108 108),(R u7 Z336 7)⟩,⟨(R u71 Z1169 71),Z4818,(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨Z1975,Z5470,Z1975,Z1975⟩,⟨Z2854,Z6779,Z2854,Z2854⟩⟩,⟨⟨Z547,Z4318,(R Z7721 u52 52),Z547⟩,⟨(R u90 Z1423 90),(R Z4917 u84 84),(R u90 Z1423 90),(R u90 Z1423 90)⟩,⟨(R u121 Z2112 121),Z5562,(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨(R u127 (R (R Z3263 u123 123) u125 125) 127),(R (R Z6928 u44 44) u108 108),(R u127 (R (R Z3263 u123 123) u125 125) 127),(R u127 (R (R Z3263 u123 123) u125 125) 127)⟩⟩,⟨⟨(R u71 Z733 71),Z4462,(R u71 Z733 71),(R u71 Z733 71)⟩,⟨(R u65 Z1689 65),Z5026,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u126 Z2388 126),Z5661,(R u126 Z2388 126),(R u126 Z2388 126)⟩,⟨Z3546,(R (R (R Z7091 u44 44) u74 74) u108 108),Z3546,Z3546⟩⟩⟩,⟨⟨⟨Z182,Z3821,Z7324,Z182⟩,⟨Z976,Z4702,Z976,Z976⟩,⟨(R Z1869 u108 108),(R Z5184 u84 84),(R Z1869 u108 108),(R Z1869 u108 108)⟩,⟨(R Z2664 u123 123),Z5794,(R Z2664 u123 123),(R Z2664 u123 123)⟩⟩,⟨⟨(R u71 Z368 71),Z4067,(R (R Z7557 u44 44) u108 108),(R u71 Z368 71)⟩,⟨(R u86 Z1210 86),Z4838,(R u86 Z1210 86),(R u86 Z1210 86)⟩,⟨(R u71 Z2016 71),Z5492,(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R (R (R Z2904 u52 52) u54 54) u64 64),(R Z6829 u28 28),(R (R (R Z2904 u52 52) u54 54) u64 64),(R (R (R Z2904 u52 52) u54 54) u64 64)⟩⟩,⟨⟨(R (R Z598 u74 74) u108 108),Z4356,(R (R (R Z7755 u28 28) u44 44) u108 108),(R (R Z598 u74 74) u108 108)⟩,⟨(R Z1473 u61 61),Z4967,(R Z1473 u61 61),(R Z1473 u61 61)⟩,⟨Z2167,Z5590,Z2167,Z2167⟩,⟨Z3357,(R Z6969 u52 52),Z3357,Z3357⟩⟩,⟨⟨Z776,Z4500,Z776,Z776⟩,⟨(R u50 Z1724 50),Z5054,(R u50 Z1724 50),(R u50 Z1724 50)⟩,⟨Z2432,Z5684,Z2432,Z2432⟩,⟨Z3619,(R (R (R Z7159 u44 44) u74 74) u108 108),Z3619,Z3619⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3707,Z7221,(R u65 Z22 65)⟩,⟨Z804,Z4554,Z804,Z804⟩,⟨Z1770,(R Z5112 u84 84),Z1770,Z1770⟩,⟨Z2489,Z5718,Z2489,Z2489⟩⟩,⟨⟨(R Z272 u22 22),Z3861,Z7412,(R Z272 u22 22)⟩,⟨(R u86 Z1108 86),Z4749,(R u86 Z1108 86),(R u86 Z1108 86)⟩,⟨Z1922,Z5435,Z1922,Z1922⟩,⟨Z2748,Z5847,Z2748,Z2748⟩⟩,⟨⟨(R Z461 u26 26),Z4112,(R (R Z7623 u44 44) u108 108),(R Z461 u26 26)⟩,⟨(R u121 Z1280 121),Z4871,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2059,Z5524,Z2059,Z2059⟩,⟨(R u57 Z2947 57),(R Z6876 u52 52),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨Z653,Z4403,(R Z7806 u52 52),Z653⟩,⟨(R u127 Z1583 127),Z4991,(R u127 Z1583 127),(R u127 Z1583 127)⟩,⟨Z2295,Z5615,Z2295,Z2295⟩,⟨Z3430,(R (R Z7027 u44 44) u108 108),Z3430,Z3430⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3752,Z7265,(R u1 Z40 1)⟩,⟨(R u65 Z851 65),Z4592,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1805,(R Z5138 u84 84),Z1805,Z1805⟩,⟨(R u121 Z2550 121),Z5745,(R u121 Z2550 121),(R u121 Z2550 121)⟩⟩,⟨⟨(R u71 Z324 71),Z3974,(R (R Z7451 u28 28) u52 52),(R u71 Z324 71)⟩,⟨(R u7 Z1139 7),Z4802,(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨Z1956,Z5455,Z1956,Z1956⟩,⟨(R u126 (R u86 Z2813 86) 126),(R Z6733 u74 74),(R u126 (R u86 Z2813 86) 126),(R u126 (R u86 Z2813 86) 126)⟩⟩,⟨⟨Z520,(R Z4160 u84 84),(R Z7691 u28 28),Z520⟩,⟨Z1372,Z4899,Z1372,Z1372⟩,⟨Z2079,Z5544,Z2079,Z2079⟩,⟨(R (R (R (R (R Z3097 u28 28) u44 44) u52 52) u58 58) u64 64),Z6909,(R (R (R (R (R Z3097 u28 28) u44 44) u52 52) u58 58) u64 64),(R (R (R (R (R Z3097 u28 28) u44 44) u52 52) u58 58) u64 64)⟩⟩,⟨⟨(R (R Z704 u74 74) u94 94),Z4438,(R Z7842 u52 52),(R (R Z704 u74 74) u94 94)⟩,⟨Z1640,Z5010,Z1640,Z1640⟩,⟨Z2336,Z5644,Z2336,Z2336⟩,⟨Z3500,(R (R (R Z7064 u44 44) u74 74) u108 108),Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3784,(R Z7290 u52 52),(R u7 (R u1 Z101 1) 7)⟩,⟨Z938,Z4654,Z938,Z938⟩,⟨Z1848,(R Z5158 u84 84),Z1848,Z1848⟩,⟨Z2642,Z5770,Z2642,Z2642⟩⟩,⟨⟨(R u7 Z340 7),Z4018,(R (R Z7485 u44 44) u108 108),(R u7 Z340 7)⟩,⟨(R u71 Z1175 71),Z4823,(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R u7 Z1984 7),Z5476,(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R u127 Z2859 127),Z6788,(R u127 Z2859 127),(R u127 Z2859 127)⟩⟩,⟨⟨(R (R Z569 u28 28) u44 44),Z4328,(R (R Z7729 u44 44) u108 108),(R (R Z569 u28 28) u44 44)⟩,⟨Z1430,Z4953,Z1430,Z1430⟩,⟨(R u121 Z2121 121),Z5568,(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨Z3321,Z6935,Z3321,Z3321⟩⟩,⟨⟨(R u71 Z742 71),Z4471,(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R u65 Z1698 65),Z5032,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u126 Z2394 126),Z5667,(R u126 Z2394 126),(R u126 Z2394 126)⟩,⟨Z3574,(R (R (R Z7114 u44 44) u74 74) u108 108),Z3574,Z3574⟩⟩⟩,⟨⟨⟨(R Z190 u84 84),Z3826,(R Z7351 u52 52),(R Z190 u84 84)⟩,⟨(R (R Z994 u28 28) u52 52),Z4716,(R (R Z994 u28 28) u52 52),(R (R Z994 u28 28) u52 52)⟩,⟨Z1874,(R Z5190 u84 84),Z1874,Z1874⟩,⟨Z2700,Z5800,Z2700,Z2700⟩⟩,⟨⟨Z387,Z4074,(R Z7578 u28 28),Z387⟩,⟨(R u86 Z1223 86),Z4842,(R u86 Z1223 86),(R u86 Z1223 86)⟩,⟨(R u71 Z2022 71),Z5503,(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨Z2911,Z6838,Z2911,Z2911⟩⟩,⟨⟨Z618,Z4364,(R (R (R Z7763 u28 28) u44 44) u108 108),Z618⟩,⟨(R (R Z1495 u94 94) u125 125),Z4971,(R (R Z1495 u94 94) u125 125),(R (R Z1495 u94 94) u125 125)⟩,⟨(R (R Z2187 u74 74) u122 122),Z5595,(R (R Z2187 u74 74) u122 122),(R (R Z2187 u74 74) u122 122)⟩,⟨Z3376,(R (R Z6988 u44 44) u108 108),Z3376,Z3376⟩⟩,⟨⟨Z780,Z4508,Z780,Z780⟩,⟨(R u50 Z1732 50),(R Z5092 u84 84),(R u50 Z1732 50),(R u50 Z1732 50)⟩,⟨(R u127 Z2439 127),Z5690,(R u127 Z2439 127),(R u127 Z2439 127)⟩,⟨Z3644,(R (R (R (R Z7168 u44 44) u52 52) u74 74) u108 108),Z3644,Z3644⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3653,Z7183,(R u1 Z5 1)⟩,⟨Z791,Z4526,Z791,Z791⟩,⟨Z1749,(R Z5099 u84 84),Z1749,Z1749⟩,⟨(R u127 Z2446 127),Z5702,(R u127 Z2446 127),(R u127 Z2446 127)⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),Z3831,Z7370,(R u7 (R u1 Z205 1) 7)⟩,⟨(R Z1046 u22 22),Z4737,(R Z1046 u22 22),(R Z1046 u22 22)⟩,⟨Z1894,Z5422,Z1894,Z1894⟩,⟨(R (R Z2716 u84 84) u114 114),Z5812,(R (R Z2716 u84 84) u114 114),(R (R Z2716 u84 84) u114 114)⟩⟩,⟨⟨(R u1 Z405 1),Z4081,(R Z7589 u28 28),(R u1 Z405 1)⟩,⟨(R u57 Z1248 57),Z4852,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2041,Z5511,Z2041,Z2041⟩,⟨Z2923,(R (R Z6852 u44 44) u108 108),Z2923,Z2923⟩⟩,⟨⟨Z631,Z4380,(R (R Z7772 u44 44) u108 108),Z631⟩,⟨(R u62 (R u30 Z1510 30) 62),Z4977,(R u62 (R u30 Z1510 30) 62),(R u62 (R u30 Z1510 30) 62)⟩,⟨Z2207,Z5601,Z2207,Z2207⟩,⟨Z3386,(R (R (R Z6997 u28 28) u44 44) u108 108),Z3386,Z3386⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3715,Z7241,(R u65 Z28 65)⟩,⟨Z809,Z4570,Z809,Z809⟩,⟨Z1788,(R Z5118 u84 84),Z1788,Z1788⟩,⟨(R (R Z2505 u108 108) u128 128),Z5725,(R (R Z2505 u108 108) u128 128),(R (R Z2505 u108 108) u128 128)⟩⟩,⟨⟨(R u86 Z290 86),Z3868,(R (R Z7419 u44 44) u108 108),(R u86 Z290 86)⟩,⟨(R u86 Z1118 86),(R Z4758 u84 84),(R u86 Z1118 86),(R u86 Z1118 86)⟩,⟨Z1931,Z5441,Z1931,Z1931⟩,⟨Z2761,Z5869,Z2761,Z2761⟩⟩,⟨⟨Z493,(R Z4134 u84 84),(R Z7641 u52 52),Z493⟩,⟨(R (R (R u90 (R Z1340 u74 74) 90) u94 94) u122 122),Z4879,(R (R (R u90 (R Z1340 u74 74) 90) u94 94) u122 122),(R (R (R u90 (R Z1340 u74 74) 90) u94 94) u122 122)⟩,⟨Z2068,Z5530,Z2068,Z2068⟩,⟨(R (R (R (R u121 Z2964 121) u122 122) u123 123) u125 125),(R Z6887 u74 74),(R (R (R (R u121 Z2964 121) u122 122) u123 123) u125 125),(R (R (R (R u121 Z2964 121) u122 122) u123 123) u125 125)⟩⟩,⟨⟨Z663,Z4413,(R (R Z7814 u44 44) u108 108),Z663⟩,⟨(R u127 Z1594 127),Z4997,(R u127 Z1594 127),(R u127 Z1594 127)⟩,⟨(R (R Z2316 u46 46) u61 61),Z5622,(R (R Z2316 u46 46) u61 61),(R (R Z2316 u46 46) u61 61)⟩,⟨Z3439,(R Z7036 u52 52),Z3439,Z3439⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3760,Z7273,(R u65 Z62 65)⟩,⟨(R u50 Z868 50),Z4610,(R u50 Z868 50),(R u50 Z868 50)⟩,⟨Z1817,(R Z5144 u84 84),Z1817,Z1817⟩,⟨(R (R (R (R u50 Z2582 50) u52 52) u54 54) u58 58),Z5754,(R (R (R (R u50 Z2582 50) u52 52) u54 54) u58 58),(R (R (R (R u50 Z2582 50) u52 52) u54 54) u58 58)⟩⟩,⟨⟨(R u71 Z329 71),Z3990,Z7463,(R u71 Z329 71)⟩,⟨(R u7 Z1148 7),Z4810,(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z1965,Z5461,Z1965,Z1965⟩,⟨Z2829,(R Z6754 u28 28),Z2829,Z2829⟩⟩,⟨⟨Z535,(R Z4176 u84 84),(R Z7703 u52 52),Z535⟩,⟨Z1384,(R Z4909 u84 84),Z1384,Z1384⟩,⟨(R u57 Z2086 57),Z5551,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u126 Z3207 126),Z6918,(R u126 Z3207 126),(R u126 Z3207 126)⟩⟩,⟨⟨(R u7 Z714 7),Z4451,(R (R (R Z7851 u44 44) u52 52) u108 108),(R u7 Z714 7)⟩,⟨(R (R Z1656 u94 94) u128 128),Z5017,(R (R Z1656 u94 94) u128 128),(R (R Z1656 u94 94) u128 128)⟩,⟨(R Z2346 u125 125),Z5653,(R Z2346 u125 125),(R Z2346 u125 125)⟩,⟨Z3512,(R (R Z7072 u28 28) u74 74),Z3512,Z3512⟩⟩⟩,⟨⟨⟨Z141,Z3801,Z7296,Z141⟩,⟨(R Z964 u84 84),Z4668,(R Z964 u84 84),(R Z964 u84 84)⟩,⟨Z1857,(R Z5169 u84 84),Z1857,Z1857⟩,⟨Z2651,Z5781,Z2651,Z2651⟩⟩,⟨⟨(R u71 Z361 71),Z4038,(R Z7499 u52 52),(R u71 Z361 71)⟩,⟨Z1200,Z4829,Z1200,Z1200⟩,⟨(R u7 Z1995 7),Z5483,(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u127 Z2868 127),(R Z6804 u52 52),(R u127 Z2868 127),(R u127 Z2868 127)⟩⟩,⟨⟨Z580,Z4342,(R Z7742 u28 28),Z580⟩,⟨Z1447,Z4958,Z1447,Z1447⟩,⟨Z2131,Z5579,Z2131,Z2131⟩,⟨Z3328,Z6941,Z3328,Z3328⟩⟩,⟨⟨(R u71 Z751 71),Z4476,(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1706,Z5039,Z1706,Z1706⟩,⟨Z2405,Z5673,Z2405,Z2405⟩,⟨Z3604,(R Z7146 u74 74),Z3604,Z3604⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3665,Z7195,(R u1 Z14 1)⟩,⟨Z797,Z4539,Z797,Z797⟩,⟨Z1760,(R Z5104 u84 84),Z1760,Z1760⟩,⟨(R (R (R Z2475 u44 44) u46 46) u64 64),Z5709,(R (R (R Z2475 u44 44) u46 46) u64 64),(R (R (R Z2475 u44 44) u46 46) u64 64)⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),Z3839,(R (R Z7384 u44 44) u108 108),(R u71 (R u65 Z231 65) 71)⟩,⟨(R u86 Z1056 86),Z4741,(R u86 Z1056 86),(R u86 Z1056 86)⟩,⟨Z1905,Z5427,Z1905,Z1905⟩,⟨Z2735,Z5821,Z2735,Z2735⟩⟩,⟨⟨(R u65 Z430 65),Z4088,Z7606,(R u65 Z430 65)⟩,⟨(R u121 (R u90 Z1268 90) 121),Z4857,(R u121 (R u90 Z1268 90) 121),(R u121 (R u90 Z1268 90) 121)⟩,⟨Z2047,Z5516,Z2047,Z2047⟩,⟨(R Z2929 u128 128),(R Z6861 u52 52),(R Z2929 u128 128),(R Z2929 u128 128)⟩⟩,⟨⟨Z644,Z4386,(R (R Z7783 u44 44) u108 108),Z644⟩,⟨Z1554,Z4982,Z1554,Z1554⟩,⟨Z2228,Z5606,Z2228,Z2228⟩,⟨Z3413,Z7009,Z3413,Z3413⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3721,(R Z7248 u28 28),(R u65 Z32 65)⟩,⟨(R u1 Z823 1),Z4577,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1792,(R Z5124 u84 84),Z1792,Z1792⟩,⟨(R u57 (R u50 Z2512 50) 57),Z5730,(R u57 (R u50 Z2512 50) 57),(R u57 (R u50 Z2512 50) 57)⟩⟩,⟨⟨Z295,Z3899,Z7437,Z295⟩,⟨(R (R u86 Z1126 86) u94 94),(R Z4763 u84 84),(R (R u86 Z1126 86) u94 94),(R (R u86 Z1126 86) u94 94)⟩,⟨(R (R Z1949 u46 46) u54 54),Z5446,(R (R Z1949 u46 46) u54 54),(R (R Z1949 u46 46) u54 54)⟩,⟨(R Z2769 u125 125),Z6723,(R Z2769 u125 125),(R Z2769 u125 125)⟩⟩,⟨⟨Z500,(R Z4145 u84 84),(R Z7665 u52 52),Z500⟩,⟨Z1361,Z4885,Z1361,Z1361⟩,⟨Z2072,Z5535,Z2072,Z2072⟩,⟨(R u57 Z3032 57),(R Z6893 u74 74),(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨Z682,Z4422,(R (R Z7827 u44 44) u108 108),Z682⟩,⟨Z1600,Z5002,Z1600,Z1600⟩,⟨(R Z2321 u61 61),Z5629,(R Z2321 u61 61),(R Z2321 u61 61)⟩,⟨Z3469,(R (R (R Z7049 u44 44) u74 74) u108 108),Z3469,Z3469⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3764,(R (R Z7279 u44 44) u108 108),(R u65 Z68 65)⟩,⟨(R u90 (R u86 Z907 86) 90),Z4622,(R u90 (R u86 Z907 86) 90),(R u90 (R u86 Z907 86) 90)⟩,⟨Z1825,(R Z5149 u84 84),Z1825,Z1825⟩,⟨Z2625,Z5759,Z2625,Z2625⟩⟩,⟨⟨(R u71 Z333 71),Z3998,(R (R Z7470 u44 44) u108 108),(R u71 Z333 71)⟩,⟨(R u71 Z1163 71),Z4815,(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨Z1972,Z5466,Z1972,Z1972⟩,⟨(R Z2851 u63 63),Z6764,(R Z2851 u63 63),(R Z2851 u63 63)⟩⟩,⟨⟨Z544,(R Z4184 u84 84),(R Z7716 u52 52),Z544⟩,⟨(R Z1392 u123 123),(R Z4913 u84 84),(R Z1392 u123 123),(R Z1392 u123 123)⟩,⟨(R u57 Z2099 57),Z5557,(R u57 Z2099 57),(R u57 Z2099 57)⟩,⟨(R (R u127 (R (R Z3259 u123 123) u125 125) 127) u128 128),Z6924,(R (R u127 (R (R Z3259 u123 123) u125 125) 127) u128 128),(R (R u127 (R (R Z3259 u123 123) u125 125) 127) u128 128)⟩⟩,⟨⟨(R u7 Z722 7),Z4456,(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R u1 Z1666 1),Z5022,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R u126 Z2382 126),Z5658,(R u126 Z2382 126),(R u126 Z2382 126)⟩,⟨Z3521,(R Z7076 u74 74),Z3521,Z3521⟩⟩⟩,⟨⟨⟨Z163,Z3808,(R (R Z7303 u44 44) u108 108),Z163⟩,⟨Z969,Z4698,Z969,Z969⟩,⟨(R Z1866 u108 108),(R Z5175 u84 84),(R Z1866 u108 108),(R Z1866 u108 108)⟩,⟨(R Z2660 u123 123),Z5791,(R Z2660 u123 123),(R Z2660 u123 123)⟩⟩,⟨⟨(R u71 Z365 71),Z4062,(R Z7525 u28 28),(R u71 Z365 71)⟩,⟨(R Z1205 u22 22),Z4834,(R Z1205 u22 22),(R Z1205 u22 22)⟩,⟨(R u71 Z2010 71),Z5489,(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨Z2888,(R Z6816 u52 52),Z2888,Z2888⟩⟩,⟨⟨(R (R Z595 u74 74) u108 108),Z4353,(R (R (R Z7750 u28 28) u44 44) u108 108),(R (R Z595 u74 74) u108 108)⟩,⟨(R u30 Z1455 30),Z4963,(R u30 Z1455 30),(R u30 Z1455 30)⟩,⟨(R (R (R Z2159 u44 44) u46 46) u58 58),Z5587,(R (R (R Z2159 u44 44) u46 46) u58 58),(R (R (R Z2159 u44 44) u46 46) u58 58)⟩,⟨Z3351,(R Z6957 u52 52),Z3351,Z3351⟩⟩,⟨⟨Z770,Z4486,Z770,Z770⟩,⟨(R u50 Z1718 50),Z5049,(R u50 Z1718 50),(R u50 Z1718 50)⟩,⟨(R Z2426 u63 63),Z5680,(R Z2426 u63 63),(R Z2426 u63 63)⟩,⟨Z3615,(R Z7152 u74 74),Z3615,Z3615⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3677,(R (R Z7211 u44 44) u108 108),(R u65 Z19 65)⟩,⟨Z801,Z4546,Z801,Z801⟩,⟨(R Z1764 u114 114),(R Z5108 u84 84),(R Z1764 u114 114),(R Z1764 u114 114)⟩,⟨(R (R (R Z2480 u44 44) u46 46) u64 64),Z5714,(R (R (R Z2480 u44 44) u46 46) u64 64),(R (R (R Z2480 u44 44) u46 46) u64 64)⟩⟩,⟨⟨(R Z268 u22 22),Z3858,Z7400,(R Z268 u22 22)⟩,⟨(R u86 Z1103 86),Z4746,(R u86 Z1103 86),(R u86 Z1103 86)⟩,⟨Z1919,Z5432,Z1919,Z1919⟩,⟨(R (R Z2743 u54 54) u61 61),Z5843,(R (R Z2743 u54 54) u61 61),(R (R Z2743 u54 54) u61 61)⟩⟩,⟨⟨Z447,Z4103,(R (R Z7614 u44 44) u108 108),Z447⟩,⟨(R u121 Z1276 121),Z4865,(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2053,Z5521,Z2053,Z2053⟩,⟨(R u57 Z2941 57),(R (R Z6870 u44 44) u108 108),(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨Z650,Z4394,(R (R Z7799 u44 44) u108 108),Z650⟩,⟨(R Z1579 u63 63),Z4987,(R Z1579 u63 63),(R Z1579 u63 63)⟩,⟨(R (R Z2239 u108 108) u123 123),Z5612,(R (R Z2239 u108 108) u123 123),(R (R Z2239 u108 108) u123 123)⟩,⟨Z3425,(R (R Z7018 u44 44) u108 108),Z3425,Z3425⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3737,(R (R Z7255 u28 28) u52 52),(R u1 Z37 1)⟩,⟨(R u65 Z845 65),Z4582,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1797,(R Z5130 u84 84),Z1797,Z1797⟩,⟨(R u121 Z2544 121),Z5736,(R u121 Z2544 121),(R u121 Z2544 121)⟩⟩,⟨⟨(R u71 Z320 71),Z3939,(R Z7446 u28 28),(R u71 Z320 71)⟩,⟨(R u7 Z1132 7),Z4799,(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z1953,Z5451,Z1953,Z1953⟩,⟨(R u126 Z2806 126),(R Z6729 u52 52),(R u126 Z2806 126),(R u126 Z2806 126)⟩⟩,⟨⟨Z514,(R Z4154 u84 84),(R (R Z7674 u44 44) u108 108),Z514⟩,⟨(R Z1365 u28 28),Z4895,(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨Z2076,Z5540,Z2076,Z2076⟩,⟨(R (R (R (R Z3092 u44 44) u52 52) u58 58) u64 64),Z6901,(R (R (R (R Z3092 u44 44) u52 52) u58 58) u64 64),(R (R (R (R Z3092 u44 44) u52 52) u58 58) u64 64)⟩⟩,⟨⟨(R (R Z701 u74 74) u94 94),Z4430,(R (R Z7837 u44 44) u108 108),(R (R Z701 u74 74) u94 94)⟩,⟨(R (R Z1631 u28 28) u64 64),Z5007,(R (R Z1631 u28 28) u64 64),(R (R Z1631 u28 28) u64 64)⟩,⟨Z2330,Z5635,Z2330,Z2330⟩,⟨Z3489,(R Z7056 u74 74),Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3780,(R (R Z7287 u44 44) u108 108),(R u7 (R u1 Z89 1) 7)⟩,⟨Z926,Z4638,Z926,Z926⟩,⟨(R (R Z1844 u44 44) u52 52),(R Z5154 u84 84),(R (R Z1844 u44 44) u52 52),(R (R Z1844 u44 44) u52 52)⟩,⟨(R Z2635 u52 52),Z5765,(R Z2635 u52 52),(R Z2635 u52 52)⟩⟩,⟨⟨(R u7 Z337 7),Z4010,(R Z7481 u52 52),(R u7 Z337 7)⟩,⟨(R u71 Z1171 71),Z4819,(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨Z1976,Z5471,Z1976,Z1976⟩,⟨(R u127 Z2856 127),Z6780,(R u127 Z2856 127),(R u127 Z2856 127)⟩⟩,⟨⟨Z548,Z4320,(R (R Z7723 u44 44) u108 108),Z548⟩,⟨(R u90 Z1424 90),(R Z4918 u84 84),(R u90 Z1424 90),(R u90 Z1424 90)⟩,⟨(R u121 Z2115 121),Z5563,(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨Z3317,Z6932,Z3317,Z3317⟩⟩,⟨⟨(R u71 Z736 71),Z4464,(R u71 Z736 71),(R u71 Z736 71)⟩,⟨(R u65 Z1692 65),Z5027,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u126 Z2390 126),Z5663,(R u126 Z2390 126),(R u126 Z2390 126)⟩,⟨Z3547,(R Z7099 u74 74),Z3547,Z3547⟩⟩⟩,⟨⟨⟨Z185,Z3823,Z7327,Z185⟩,⟨Z982,Z4704,Z982,Z982⟩,⟨(R Z1870 u108 108),(R Z5185 u84 84),(R Z1870 u108 108),(R Z1870 u108 108)⟩,⟨(R Z2665 u123 123),Z5797,(R Z2665 u123 123),(R Z2665 u123 123)⟩⟩,⟨⟨(R u71 Z369 71),Z4068,(R Z7559 u52 52),(R u71 Z369 71)⟩,⟨(R u86 Z1212 86),Z4839,(R u86 Z1212 86),(R u86 Z1212 86)⟩,⟨(R u71 Z2018 71),Z5499,(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨Z2905,(R (R Z6835 u44 44) u108 108),Z2905,Z2905⟩⟩,⟨⟨Z599,Z4358,(R (R Z7757 u28 28) u52 52),Z599⟩,⟨Z1484,Z4968,Z1484,Z1484⟩,⟨(R (R Z2183 u108 108) u122 122),Z5591,(R (R Z2183 u108 108) u122 122),(R (R Z2183 u108 108) u122 122)⟩,⟨Z3372,Z6976,Z3372,Z3372⟩⟩,⟨⟨Z777,Z4502,Z777,Z777⟩,⟨(R u50 Z1726 50),(R Z5088 u84 84),(R u50 Z1726 50),(R u50 Z1726 50)⟩,⟨(R u127 Z2433 127),Z5685,(R u127 Z2433 127),(R u127 Z2433 127)⟩,⟨Z3620,(R (R (R Z7163 u44 44) u74 74) u108 108),Z3620,Z3620⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3708,(R (R Z7223 u44 44) u108 108),(R u65 Z23 65)⟩,⟨Z805,Z4555,Z805,Z805⟩,⟨Z1773,(R Z5113 u84 84),Z1773,Z1773⟩,⟨Z2495,Z5720,Z2495,Z2495⟩⟩,⟨⟨(R u86 Z285 86),Z3862,(R Z7413 u28 28),(R u86 Z285 86)⟩,⟨(R u86 Z1109 86),(R Z4754 u84 84),(R u86 Z1109 86),(R u86 Z1109 86)⟩,⟨Z1923,Z5436,Z1923,Z1923⟩,⟨Z2749,Z5848,Z2749,Z2749⟩⟩,⟨⟨Z462,Z4114,(R Z7625 u52 52),Z462⟩,⟨(R u90 Z1316 90),Z4872,(R u90 Z1316 90),(R u90 Z1316 90)⟩,⟨Z2061,Z5525,Z2061,Z2061⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R Z6878 u44 44) u108 108),(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩⟩,⟨⟨Z654,Z4404,(R (R Z7808 u44 44) u108 108),Z654⟩,⟨(R u127 Z1586 127),Z4992,(R u127 Z1586 127),(R u127 Z1586 127)⟩,⟨Z2306,Z5617,Z2306,Z2306⟩,⟨Z3432,(R Z7029 u52 52),Z3432,Z3432⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3756,Z7266,(R u1 Z41 1)⟩,⟨(R u65 Z853 65),Z4594,(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1813,(R Z5139 u84 84),Z1813,Z1813⟩,⟨(R u121 Z2551 121),Z5747,(R u121 Z2551 121),(R u121 Z2551 121)⟩⟩,⟨⟨(R u71 Z325 71),Z3975,Z7454,(R u71 Z325 71)⟩,⟨(R u7 Z1141 7),Z4803,(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z1957,Z5456,Z1957,Z1957⟩,⟨(R u126 (R u86 Z2818 86) 126),(R (R Z6738 u28 28) u74 74),(R u126 (R u86 Z2818 86) 126),(R u126 (R u86 Z2818 86) 126)⟩⟩,⟨⟨Z523,(R Z4162 u84 84),(R (R (R Z7693 u28 28) u44 44) u108 108),Z523⟩,⟨Z1373,Z4901,Z1373,Z1373⟩,⟨Z2080,Z5546,Z2080,Z2080⟩,⟨(R (R (R (R Z3118 u108 108) u122 122) u123 123) u128 128),Z6911,(R (R (R (R Z3118 u108 108) u122 122) u123 123) u128 128),(R (R (R (R Z3118 u108 108) u122 122) u123 123) u128 128)⟩⟩,⟨⟨Z705,Z4440,(R (R Z7843 u44 44) u108 108),Z705⟩,⟨Z1649,Z5012,Z1649,Z1649⟩,⟨Z2339,Z5645,Z2339,Z2339⟩,⟨Z3501,(R Z7068 u74 74),Z3501,Z3501⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3786,(R Z7292 u52 52),(R u71 (R u65 Z115 65) 71)⟩,⟨Z940,Z4655,Z940,Z940⟩,⟨Z1850,(R Z5161 u84 84),Z1850,Z1850⟩,⟨Z2643,Z5771,Z2643,Z2643⟩⟩,⟨⟨(R u7 Z341 7),Z4022,(R Z7488 u52 52),(R u7 Z341 7)⟩,⟨Z1182,Z4824,Z1182,Z1182⟩,⟨(R u7 Z1986 7),Z5477,(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R u127 Z2860 127),(R (R Z6789 u44 44) u108 108),(R u127 Z2860 127),(R u127 Z2860 127)⟩⟩,⟨⟨(R (R Z570 u28 28) u44 44),Z4330,(R Z7730 u52 52),(R (R Z570 u28 28) u44 44)⟩,⟨(R u90 Z1432 90),Z4954,(R u90 Z1432 90),(R u90 Z1432 90)⟩,⟨(R u121 Z2123 121),Z5569,(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨Z3323,Z6937,Z3323,Z3323⟩⟩,⟨⟨(R u71 Z745 71),Z4472,(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R u65 Z1700 65),Z5033,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2396,Z5668,Z2396,Z2396⟩,⟨Z3575,(R (R (R Z7124 u44 44) u74 74) u108 108),Z3575,Z3575⟩⟩⟩,⟨⟨⟨(R Z191 u84 84),Z3827,(R (R (R Z7358 u28 28) u44 44) u108 108),(R Z191 u84 84)⟩,⟨(R (R Z995 u28 28) u52 52),Z4722,(R (R Z995 u28 28) u52 52),(R (R Z995 u28 28) u52 52)⟩,⟨Z1877,Z5418,Z1877,Z1877⟩,⟨Z2709,Z5807,Z2709,Z2709⟩⟩,⟨⟨(R u1 Z389 1),Z4075,Z7581,(R u1 Z389 1)⟩,⟨(R u86 Z1224 86),Z4845,(R u86 Z1224 86),(R u86 Z1224 86)⟩,⟨(R u71 Z2023 71),Z5504,(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨Z2914,(R Z6839 u28 28),Z2914,Z2914⟩⟩,⟨⟨Z620,Z4372,(R (R (R (R Z7764 u28 28) u44 44) u52 52) u108 108),Z620⟩,⟨(R (R Z1496 u94 94) u125 125),Z4972,(R (R Z1496 u94 94) u125 125),(R (R Z1496 u94 94) u125 125)⟩,⟨(R (R (R Z2188 u74 74) u108 108) u122 122),Z5596,(R (R (R Z2188 u74 74) u108 108) u122 122),(R (R (R Z2188 u74 74) u108 108) u122 122)⟩,⟨Z3378,(R Z6990 u52 52),Z3378,Z3378⟩⟩,⟨⟨Z785,Z4513,Z785,Z785⟩,⟨Z1734,(R Z5093 u84 84),Z1734,Z1734⟩,⟨Z2440,Z5691,Z2440,Z2440⟩,⟨Z3645,(R (R (R Z7169 u44 44) u74 74) u108 108),Z3645,Z3645⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3656,(R (R Z7184 u44 44) u108 108),(R u1 Z6 1)⟩,⟨Z794,Z4534,Z794,Z794⟩,⟨Z1753,(R Z5100 u84 84),Z1753,Z1753⟩,⟨Z2449,Z5703,Z2449,Z2449⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),Z3833,(R (R Z7373 u44 44) u108 108),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u86 Z1051 86),Z4738,(R u86 Z1051 86),(R u86 Z1051 86)⟩,⟨Z1900,Z5423,Z1900,Z1900⟩,⟨(R Z2717 u84 84),Z5814,(R Z2717 u84 84),(R Z2717 u84 84)⟩⟩,⟨⟨(R u65 Z424 65),Z4082,(R Z7591 u28 28),(R u65 Z424 65)⟩,⟨(R u57 Z1250 57),Z4854,(R u57 Z1250 57),(R u57 Z1250 57)⟩,⟨Z2042,Z5512,Z2042,Z2042⟩,⟨(R Z2925 u128 128),Z6857,(R Z2925 u128 128),(R Z2925 u128 128)⟩⟩,⟨⟨Z632,Z4381,(R Z7774 u52 52),Z632⟩,⟨(R u62 (R u30 Z1516 30) 62),Z4979,(R u62 (R u30 Z1516 30) 62),(R u62 (R u30 Z1516 30) 62)⟩,⟨(R Z2210 u44 44),Z5603,(R Z2210 u44 44),(R Z2210 u44 44)⟩,⟨Z3388,(R (R Z6999 u28 28) u52 52),Z3388,Z3388⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3716,Z7242,(R u65 Z29 65)⟩,⟨Z810,Z4571,Z810,Z810⟩,⟨Z1789,(R Z5119 u84 84),Z1789,Z1789⟩,⟨(R (R Z2506 u108 108) u128 128),Z5727,(R (R Z2506 u108 108) u128 128),(R (R Z2506 u108 108) u128 128)⟩⟩,⟨⟨Z291,Z3875,(R Z7421 u52 52),Z291⟩,⟨(R u86 Z1121 86),(R Z4759 u84 84),(R u86 Z1121 86),(R u86 Z1121 86)⟩,⟨Z1937,Z5443,Z1937,Z1937⟩,⟨Z2764,(R Z6713 u74 74),Z2764,Z2764⟩⟩,⟨⟨Z496,(R Z4136 u84 84),(R (R (R Z7648 u28 28) u44 44) u108 108),Z496⟩,⟨Z1341,Z4880,Z1341,Z1341⟩,⟨Z2069,Z5532,Z2069,Z2069⟩,⟨(R u57 Z3020 57),(R Z6888 u74 74),(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R u30 Z664 30),Z4414,(R Z7821 u52 52),(R u30 Z664 30)⟩,⟨(R u127 Z1595 127),Z4998,(R u127 Z1595 127),(R u127 Z1595 127)⟩,⟨(R (R Z2318 u46 46) u61 61),Z5623,(R (R Z2318 u46 46) u61 61),(R (R Z2318 u46 46) u61 61)⟩,⟨Z3441,(R Z7037 u74 74),Z3441,Z3441⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3761,(R (R Z7274 u44 44) u108 108),(R u65 Z64 65)⟩,⟨(R u50 Z880 50),Z4612,(R u50 Z880 50),(R u50 Z880 50)⟩,⟨Z1818,(R Z5145 u84 84),Z1818,Z1818⟩,⟨(R (R (R u50 Z2585 50) u54 54) u58 58),Z5756,(R (R (R u50 Z2585 50) u54 54) u58 58),(R (R (R u50 Z2585 50) u54 54) u58 58)⟩⟩,⟨⟨(R u71 Z330 71),Z3992,(R (R Z7464 u44 44) u108 108),(R u71 Z330 71)⟩,⟨(R u7 Z1149 7),Z4811,(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨Z1968,Z5462,Z1968,Z1968⟩,⟨Z2831,(R (R Z6760 u44 44) u108 108),Z2831,Z2831⟩⟩,⟨⟨Z540,(R Z4178 u84 84),(R (R Z7708 u44 44) u108 108),Z540⟩,⟨(R Z1389 u123 123),(R Z4910 u84 84),(R Z1389 u123 123),(R Z1389 u123 123)⟩,⟨(R u57 Z2089 57),Z5552,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R (R u126 (R (R (R Z3210 u94 94) u122 122) u125 125) 126) u128 128),Z6919,(R (R u126 (R (R (R Z3210 u94 94) u122 122) u125 125) 126) u128 128),(R (R u126 (R (R (R Z3210 u94 94) u122 122) u125 125) 126) u128 128)⟩⟩,⟨⟨(R u7 Z716 7),Z4453,(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R (R Z1658 u94 94) u128 128),Z5018,(R (R Z1658 u94 94) u128 128),(R (R Z1658 u94 94) u128 128)⟩,⟨(R Z2347 u125 125),Z5654,(R Z2347 u125 125),(R Z2347 u125 125)⟩,⟨Z3515,(R Z7073 u74 74),Z3515,Z3515⟩⟩⟩,⟨⟨⟨Z158,Z3803,Z7298,Z158⟩,⟨(R Z966 u84 84),Z4694,(R Z966 u84 84),(R Z966 u84 84)⟩,⟨Z1860,(R Z5170 u84 84),Z1860,Z1860⟩,⟨Z2652,Z5783,Z2652,Z2652⟩⟩,⟨⟨(R u71 Z362 71),Z4042,(R Z7512 u28 28),(R u71 Z362 71)⟩,⟨Z1201,Z4830,Z1201,Z1201⟩,⟨(R u7 Z1996 7),Z5484,(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u127 Z2869 127),(R Z6808 u28 28),(R u127 Z2869 127),(R u127 Z2869 127)⟩⟩,⟨⟨Z589,Z4350,(R Z7743 u28 28),Z589⟩,⟨(R u30 Z1449 30),Z4959,(R u30 Z1449 30),(R u30 Z1449 30)⟩,⟨Z2136,Z5581,Z2136,Z2136⟩,⟨Z3335,(R (R Z6942 u44 44) u108 108),Z3335,Z3335⟩⟩,⟨⟨Z758,Z4478,Z758,Z758⟩,⟨Z1712,Z5040,Z1712,Z1712⟩,⟨Z2406,Z5675,Z2406,Z2406⟩,⟨Z3606,(R Z7147 u74 74),Z3606,Z3606⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3666,(R (R Z7198 u44 44) u108 108),(R u1 Z15 1)⟩,⟨Z798,Z4540,Z798,Z798⟩,⟨(R Z1761 u114 114),(R Z5105 u84 84),(R Z1761 u114 114),(R Z1761 u114 114)⟩,⟨(R (R (R Z2477 u44 44) u46 46) u64 64),Z5710,(R (R (R Z2477 u44 44) u46 46) u64 64),(R (R (R Z2477 u44 44) u46 46) u64 64)⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),Z3840,(R Z7390 u52 52),(R u71 (R u65 Z232 65) 71)⟩,⟨(R u86 Z1058 86),Z4742,(R u86 Z1058 86),(R u86 Z1058 86)⟩,⟨Z1908,Z5428,Z1908,Z1908⟩,⟨Z2738,Z5830,Z2738,Z2738⟩⟩,⟨⟨(R u65 Z431 65),Z4090,(R (R Z7608 u44 44) u108 108),(R u65 Z431 65)⟩,⟨(R u121 (R u90 Z1270 90) 121),Z4861,(R u121 (R u90 Z1270 90) 121),(R u121 (R u90 Z1270 90) 121)⟩,⟨Z2048,Z5517,Z2048,Z2048⟩,⟨(R Z2930 u128 128),(R (R Z6865 u44 44) u108 108),(R Z2930 u128 128),(R Z2930 u128 128)⟩⟩,⟨⟨Z646,Z4388,(R (R Z7787 u44 44) u108 108),Z646⟩,⟨Z1564,Z4983,Z1564,Z1564⟩,⟨Z2233,Z5608,Z2233,Z2233⟩,⟨Z3415,(R (R Z7012 u44 44) u108 108),Z3415,Z3415⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3722,(R Z7249 u28 28),(R u65 Z33 65)⟩,⟨(R u1 Z827 1),Z4578,(R u1 Z827 1),(R u1 Z827 1)⟩,⟨Z1793,(R Z5125 u84 84),Z1793,Z1793⟩,⟨(R u57 (R u50 Z2515 50) 57),Z5733,(R u57 (R u50 Z2515 50) 57),(R u57 (R u50 Z2515 50) 57)⟩⟩,⟨⟨(R u7 Z317 7),(R Z3903 u84 84),(R (R Z7440 u44 44) u108 108),(R u7 Z317 7)⟩,⟨(R (R u86 Z1127 86) u94 94),(R Z4764 u84 84),(R (R u86 Z1127 86) u94 94),(R (R u86 Z1127 86) u94 94)⟩,⟨(R (R Z1950 u46 46) u54 54),Z5447,(R (R Z1950 u46 46) u54 54),(R (R Z1950 u46 46) u54 54)⟩,⟨(R Z2770 u125 125),Z6725,(R Z2770 u125 125),(R Z2770 u125 125)⟩⟩,⟨⟨Z503,(R Z4146 u84 84),Z7668,Z503⟩,⟨(R Z1362 u28 28),Z4886,(R Z1362 u28 28),(R Z1362 u28 28)⟩,⟨Z2073,Z5537,Z2073,Z2073⟩,⟨(R u57 Z3033 57),(R Z6895 u74 74),(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨Z687,Z4424,(R (R (R Z7828 u44 44) u52 52) u108 108),Z687⟩,⟨Z1606,Z5003,Z1606,Z1606⟩,⟨Z2322,Z5630,Z2322,Z2322⟩,⟨Z3470,(R (R Z7051 u52 52) u74 74),Z3470,Z3470⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3775,(R Z7281 u52 52),(R u65 Z71 65)⟩,⟨Z917,Z4631,Z917,Z917⟩,⟨Z1831,(R Z5150 u84 84),Z1831,Z1831⟩,⟨Z2629,Z5761,Z2629,Z2629⟩⟩,⟨⟨Z334,Z4000,(R Z7472 u52 52),Z334⟩,⟨(R u71 Z1165 71),Z4816,(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨Z1973,Z5468,Z1973,Z1973⟩,⟨Z2852,Z6768,Z2852,Z2852⟩⟩,⟨⟨Z545,Z4314,(R (R Z7719 u44 44) u108 108),Z545⟩,⟨(R Z1393 u123 123),(R Z4914 u84 84),(R Z1393 u123 123),(R Z1393 u123 123)⟩,⟨(R u57 Z2100 57),Z5559,(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨(R (R u127 (R (R Z3260 u123 123) u125 125) 127) u128 128),Z6925,(R (R u127 (R (R Z3260 u123 123) u125 125) 127) u128 128),(R (R u127 (R (R Z3260 u123 123) u125 125) 127) u128 128)⟩⟩,⟨⟨(R u7 Z723 7),Z4458,(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R u1 Z1668 1),Z5024,(R u1 Z1668 1),(R u1 Z1668 1)⟩,⟨(R u126 Z2384 126),Z5659,(R u126 Z2384 126),(R u126 Z2384 126)⟩,⟨Z3524,(R (R (R Z7078 u44 44) u74 74) u108 108),Z3524,Z3524⟩⟩⟩,⟨⟨⟨Z164,Z3809,(R Z7305 u52 52),Z164⟩,⟨Z971,Z4699,Z971,Z971⟩,⟨Z1867,(R Z5176 u84 84),Z1867,Z1867⟩,⟨(R Z2661 u123 123),Z5792,(R Z2661 u123 123),(R Z2661 u123 123)⟩⟩,⟨⟨(R u71 Z366 71),Z4064,Z7547,(R u71 Z366 71)⟩,⟨(R Z1206 u22 22),Z4835,(R Z1206 u22 22),(R Z1206 u22 22)⟩,⟨(R u71 Z2012 71),Z5490,(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨(R (R (R Z2899 u52 52) u54 54) u64 64),Z6818,(R (R (R Z2899 u52 52) u54 54) u64 64),(R (R (R Z2899 u52 52) u54 54) u64 64)⟩⟩,⟨⟨(R (R Z596 u74 74) u108 108),Z4354,(R (R Z7752 u28 28) u52 52),(R (R Z596 u74 74) u108 108)⟩,⟨Z1461,Z4964,Z1461,Z1461⟩,⟨(R (R Z2161 u46 46) u58 58),Z5588,(R (R Z2161 u46 46) u58 58),(R (R Z2161 u46 46) u58 58)⟩,⟨Z3352,Z6963,Z3352,Z3352⟩⟩,⟨⟨Z771,Z4494,Z771,Z771⟩,⟨(R u50 Z1720 50),Z5051,(R u50 Z1720 50),(R u50 Z1720 50)⟩,⟨Z2428,Z5682,Z2428,Z2428⟩,⟨Z3616,(R (R (R Z7154 u44 44) u74 74) u108 108),Z3616,Z3616⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3689,Z7216,(R u65 Z20 65)⟩,⟨Z802,Z4547,Z802,Z802⟩,⟨Z1765,(R Z5110 u84 84),Z1765,Z1765⟩,⟨Z2482,Z5715,Z2482,Z2482⟩⟩,⟨⟨Z269,Z3859,Z7404,Z269⟩,⟨(R u86 Z1105 86),Z4747,(R u86 Z1105 86),(R u86 Z1105 86)⟩,⟨Z1920,Z5433,Z1920,Z1920⟩,⟨(R (R Z2744 u54 54) u61 61),Z5844,(R (R Z2744 u54 54) u61 61),(R (R Z2744 u54 54) u61 61)⟩⟩,⟨⟨Z453,Z4108,(R (R Z7619 u44 44) u108 108),Z453⟩,⟨(R u121 Z1277 121),Z4866,(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2057,Z5522,Z2057,Z2057⟩,⟨(R u57 Z2945 57),(R (R Z6874 u44 44) u108 108),(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨Z651,Z4396,(R Z7801 u52 52),Z651⟩,⟨Z1581,Z4988,Z1581,Z1581⟩,⟨(R (R Z2240 u108 108) u123 123),Z5613,(R (R Z2240 u108 108) u123 123),(R (R Z2240 u108 108) u123 123)⟩,⟨Z3427,(R Z7020 u52 52),Z3427,Z3427⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3738,(R (R Z7261 u44 44) u108 108),(R u1 Z38 1)⟩,⟨(R u65 Z847 65),Z4584,(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1799,(R Z5134 u84 84),Z1799,Z1799⟩,⟨(R u121 Z2547 121),Z5743,(R u121 Z2547 121),(R u121 Z2547 121)⟩⟩,⟨⟨(R u71 Z321 71),Z3947,(R Z7447 u28 28),(R u71 Z321 71)⟩,⟨(R u7 Z1135 7),Z4800,(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z1954,Z5452,Z1954,Z1954⟩,⟨(R u126 (R u86 Z2807 86) 126),(R Z6731 u74 74),(R u126 (R u86 Z2807 86) 126),(R u126 (R u86 Z2807 86) 126)⟩⟩,⟨⟨Z515,(R Z4156 u84 84),(R Z7680 u52 52),Z515⟩,⟨(R Z1366 u28 28),Z4896,(R Z1366 u28 28),(R Z1366 u28 28)⟩,⟨Z2077,Z5542,Z2077,Z2077⟩,⟨(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64),Z6902,(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64),(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64)⟩⟩,⟨⟨(R Z702 u94 94),Z4431,(R (R (R Z7838 u44 44) u52 52) u108 108),(R Z702 u94 94)⟩,⟨Z1637,Z5008,Z1637,Z1637⟩,⟨Z2332,Z5636,Z2332,Z2332⟩,⟨Z3491,(R Z7059 u74 74),Z3491,Z3491⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3782,(R (R (R Z7288 u44 44) u52 52) u108 108),(R u7 (R u1 Z99 1) 7)⟩,⟨Z928,Z4642,Z928,Z928⟩,⟨Z1845,(R Z5155 u84 84),Z1845,Z1845⟩,⟨(R Z2637 u52 52),Z5766,(R Z2637 u52 52),(R Z2637 u52 52)⟩⟩,⟨⟨(R u7 Z338 7),Z4011,(R (R Z7483 u44 44) u108 108),(R u7 Z338 7)⟩,⟨(R u71 Z1172 71),Z4821,(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨Z1977,Z5473,Z1977,Z1977⟩,⟨Z2857,Z6782,Z2857,Z2857⟩⟩,⟨⟨Z551,Z4322,(R (R Z7727 u44 44) u108 108),Z551⟩,⟨Z1426,(R Z4919 u84 84),Z1426,Z1426⟩,⟨(R u121 Z2117 121),Z5564,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨Z3318,Z6933,Z3318,Z3318⟩⟩,⟨⟨(R u71 Z739 71),Z4469,(R u71 Z739 71),(R u71 Z739 71)⟩,⟨(R u65 Z1694 65),Z5029,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u126 Z2391 126),Z5664,(R u126 Z2391 126),(R u126 Z2391 126)⟩,⟨Z3550,(R (R (R Z7103 u44 44) u74 74) u108 108),Z3550,Z3550⟩⟩⟩,⟨⟨⟨(R Z188 u84 84),Z3824,(R (R Z7328 u44 44) u108 108),(R Z188 u84 84)⟩,⟨(R Z991 u28 28),Z4710,(R Z991 u28 28),(R Z991 u28 28)⟩,⟨Z1871,(R Z5187 u84 84),Z1871,Z1871⟩,⟨Z2697,Z5798,Z2697,Z2697⟩⟩,⟨⟨(R u71 Z370 71),Z4072,(R (R (R Z7562 u44 44) u52 52) u108 108),(R u71 Z370 71)⟩,⟨Z1217,Z4840,Z1217,Z1217⟩,⟨(R u71 Z2019 71),Z5500,(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨Z2907,Z6836,Z2907,Z2907⟩⟩,⟨⟨Z609,Z4360,(R (R (R Z7759 u28 28) u44 44) u108 108),Z609⟩,⟨Z1485,Z4969,Z1485,Z1485⟩,⟨(R (R (R Z2185 u74 74) u108 108) u122 122),Z5593,(R (R (R Z2185 u74 74) u108 108) u122 122),(R (R (R Z2185 u74 74) u108 108) u122 122)⟩,⟨Z3373,(R (R Z6978 u44 44) u108 108),Z3373,Z3373⟩⟩,⟨⟨Z778,Z4504,Z778,Z778⟩,⟨(R u50 Z1729 50),(R Z5090 u84 84),(R u50 Z1729 50),(R u50 Z1729 50)⟩,⟨(R u127 Z2435 127),Z5688,(R u127 Z2435 127),(R u127 Z2435 127)⟩,⟨Z3632,(R (R Z7165 u52 52) u74 74),Z3632,Z3632⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3710,(R Z7225 u52 52),(R u65 Z25 65)⟩,⟨Z806,Z4562,Z806,Z806⟩,⟨Z1779,(R Z5115 u84 84),Z1779,Z1779⟩,⟨(R (R Z2501 u108 108) u128 128),Z5721,(R (R Z2501 u108 108) u128 128),(R (R Z2501 u108 108) u128 128)⟩⟩,⟨⟨(R u86 Z287 86),Z3863,Z7415,(R u86 Z287 86)⟩,⟨(R u86 Z1112 86),(R Z4755 u84 84),(R u86 Z1112 86),(R u86 Z1112 86)⟩,⟨Z1924,Z5438,Z1924,Z1924⟩,⟨Z2755,Z5850,Z2755,Z2755⟩⟩,⟨⟨(R Z464 u26 26),Z4116,(R (R Z7627 u44 44) u108 108),(R Z464 u26 26)⟩,⟨(R (R (R u90 Z1336 90) u94 94) u122 122),Z4873,(R (R (R u90 Z1336 90) u94 94) u122 122),(R (R (R u90 Z1336 90) u94 94) u122 122)⟩,⟨Z2062,Z5527,Z2062,Z2062⟩,⟨(R u121 Z2961 121),(R (R (R Z6879 u44 44) u52 52) u108 108),(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R u30 Z655 30),Z4408,(R Z7810 u52 52),(R u30 Z655 30)⟩,⟨(R u127 Z1588 127),Z4993,(R u127 Z1588 127),(R u127 Z1588 127)⟩,⟨Z2308,Z5618,Z2308,Z2308⟩,⟨Z3433,(R (R Z7031 u44 44) u108 108),Z3433,Z3433⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3757,Z7267,(R u1 Z42 1)⟩,⟨(R u65 Z854 65),Z4602,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1814,(R Z5140 u84 84),Z1814,Z1814⟩,⟨(R Z2556 u114 114),Z5748,(R Z2556 u114 114),(R Z2556 u114 114)⟩⟩,⟨⟨(R u71 Z326 71),Z3976,(R (R Z7457 u44 44) u108 108),(R u71 Z326 71)⟩,⟨(R u7 Z1143 7),Z4804,(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨Z1961,Z5457,Z1961,Z1961⟩,⟨Z2825,(R (R (R Z6744 u44 44) u74 74) u108 108),Z2825,Z2825⟩⟩,⟨⟨Z529,(R Z4170 u84 84),(R (R Z7695 u28 28) u52 52),Z529⟩,⟨Z1375,(R Z4906 u84 84),Z1375,Z1375⟩,⟨Z2081,Z5547,Z2081,Z2081⟩,⟨(R (R (R Z3119 u122 122) u123 123) u128 128),Z6912,(R (R (R Z3119 u122 122) u123 123) u128 128),(R (R (R Z3119 u122 122) u123 123) u128 128)⟩⟩,⟨⟨(R u7 Z707 7),Z4442,(R (R (R Z7844 u44 44) u52 52) u108 108),(R u7 Z707 7)⟩,⟨(R Z1653 u94 94),Z5013,(R Z1653 u94 94),(R Z1653 u94 94)⟩,⟨(R Z2342 u125 125),Z5647,(R Z2342 u125 125),(R Z2342 u125 125)⟩,⟨Z3505,(R Z7069 u74 74),Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3787,Z7293,(R u71 (R u65 Z125 65) 71)⟩,⟨Z941,Z4658,Z941,Z941⟩,⟨Z1851,(R Z5162 u84 84),Z1851,Z1851⟩,⟨Z2645,Z5772,Z2645,Z2645⟩⟩,⟨⟨(R u7 Z342 7),Z4024,(R Z7491 u28 28),(R u7 Z342 7)⟩,⟨Z1187,Z4826,Z1187,Z1187⟩,⟨(R u7 Z1987 7),Z5478,(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R u127 Z2862 127),(R Z6791 u52 52),(R u127 Z2862 127),(R u127 Z2862 127)⟩⟩,⟨⟨(R (R Z571 u28 28) u44 44),Z4334,(R Z7735 u28 28),(R (R Z571 u28 28) u44 44)⟩,⟨(R u90 Z1433 90),Z4955,(R u90 Z1433 90),(R u90 Z1433 90)⟩,⟨(R u121 Z2125 121),Z5570,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨Z3325,Z6938,Z3325,Z3325⟩⟩,⟨⟨(R u71 Z746 71),Z4473,(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R u65 Z1701 65),Z5034,(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨Z2401,Z5669,Z2401,Z2401⟩,⟨Z3579,(R (R Z7126 u52 52) u74 74),Z3579,Z3579⟩⟩⟩,⟨⟨⟨(R Z192 u84 84),Z3828,(R (R Z7360 u28 28) u52 52),(R Z192 u84 84)⟩,⟨(R (R Z996 u28 28) u52 52),Z4724,(R (R Z996 u28 28) u52 52),(R (R Z996 u28 28) u52 52)⟩,⟨Z1879,Z5419,Z1879,Z1879⟩,⟨(R Z2713 u114 114),Z5808,(R Z2713 u114 114),(R Z2713 u114 114)⟩⟩,⟨⟨(R u1 Z392 1),Z4076,(R (R Z7584 u44 44) u108 108),(R u1 Z392 1)⟩,⟨Z1228,Z4846,Z1228,Z1228⟩,⟨Z2024,Z5506,Z2024,Z2024⟩,⟨Z2916,(R Z6842 u28 28),Z2916,Z2916⟩⟩,⟨⟨Z626,Z4374,(R (R (R Z7765 u28 28) u44 44) u108 108),Z626⟩,⟨(R (R Z1497 u94 94) u125 125),Z4974,(R (R Z1497 u94 94) u125 125),(R (R Z1497 u94 94) u125 125)⟩,⟨Z2189,Z5598,Z2189,Z2189⟩,⟨Z3382,(R Z6993 u28 28),Z3382,Z3382⟩⟩,⟨⟨Z787,Z4514,Z787,Z787⟩,⟨Z1739,(R Z5094 u84 84),Z1739,Z1739⟩,⟨(R u127 Z2441 127),Z5698,(R u127 Z2441 127),(R u127 Z2441 127)⟩,⟨Z3647,(R (R Z7172 u52 52) u74 74),Z3647,Z3647⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3658,(R Z7186 u52 52),(R u1 Z7 1)⟩,⟨Z795,Z4535,Z795,Z795⟩,⟨Z1756,(R Z5102 u84 84),Z1756,Z1756⟩,⟨Z2454,Z5705,Z2454,Z2454⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),Z3835,(R Z7375 u52 52),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u86 Z1053 86),Z4739,(R u86 Z1053 86),(R u86 Z1053 86)⟩,⟨Z1902,Z5424,Z1902,Z1902⟩,⟨(R (R Z2718 u84 84) u114 114),Z5818,(R (R Z2718 u84 84) u114 114),(R (R Z2718 u84 84) u114 114)⟩⟩,⟨⟨(R u65 Z427 65),Z4083,(R (R (R Z7593 u28 28) u44 44) u108 108),(R u65 Z427 65)⟩,⟨(R u57 Z1251 57),Z4855,(R u57 Z1251 57),(R u57 Z1251 57)⟩,⟨Z2043,Z5513,Z2043,Z2043⟩,⟨(R Z2926 u128 128),Z6858,(R Z2926 u128 128),(R Z2926 u128 128)⟩⟩,⟨⟨Z635,Z4382,Z7777,Z635⟩,⟨(R u30 (R (R Z1521 u22 22) u26 26) 30),Z4980,(R u30 (R (R Z1521 u22 22) u26 26) 30),(R u30 (R (R Z1521 u22 22) u26 26) 30)⟩,⟨(R Z2212 u44 44),Z5604,(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨Z3390,Z7003,Z3390,Z3390⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3718,(R (R Z7244 u44 44) u108 108),(R u65 Z30 65)⟩,⟨(R u1 Z814 1),Z4574,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1790,(R Z5120 u84 84),Z1790,Z1790⟩,⟨Z2507,Z5728,Z2507,Z2507⟩⟩,⟨⟨(R u86 Z292 86),Z3881,Z7427,(R u86 Z292 86)⟩,⟨(R (R u86 Z1123 86) u94 94),(R Z4760 u84 84),(R (R u86 Z1123 86) u94 94),(R (R u86 Z1123 86) u94 94)⟩,⟨(R (R Z1945 u46 46) u54 54),Z5444,(R (R Z1945 u46 46) u54 54),(R (R Z1945 u46 46) u54 54)⟩,⟨(R Z2766 u125 125),Z6715,(R Z2766 u125 125),(R Z2766 u125 125)⟩⟩,⟨⟨Z497,(R Z4138 u84 84),(R (R Z7650 u28 28) u52 52),Z497⟩,⟨Z1355,Z4881,Z1355,Z1355⟩,⟨Z2070,Z5533,Z2070,Z2070⟩,⟨(R u57 Z3021 57),(R Z6889 u74 74),(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨(R u30 Z669 30),Z4415,(R (R Z7823 u44 44) u108 108),(R u30 Z669 30)⟩,⟨(R u127 Z1597 127),Z4999,(R u127 Z1597 127),(R u127 Z1597 127)⟩,⟨(R (R Z2319 u46 46) u61 61),Z5625,(R (R Z2319 u46 46) u61 61),(R (R Z2319 u46 46) u61 61)⟩,⟨Z3445,(R Z7038 u74 74),Z3445,Z3445⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3762,(R Z7276 u52 52),(R u65 Z65 65)⟩,⟨(R (R Z885 u22 22) u26 26),Z4614,(R (R Z885 u22 22) u26 26),(R (R Z885 u22 22) u26 26)⟩,⟨Z1819,(R Z5146 u84 84),Z1819,Z1819⟩,⟨(R (R (R (R u50 Z2586 50) u52 52) u54 54) u58 58),Z5757,(R (R (R (R u50 Z2586 50) u52 52) u54 54) u58 58),(R (R (R (R u50 Z2586 50) u52 52) u54 54) u58 58)⟩⟩,⟨⟨(R u71 Z331 71),Z3994,(R Z7466 u52 52),(R u71 Z331 71)⟩,⟨(R u71 Z1158 71),Z4813,(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨Z1969,Z5464,Z1969,Z1969⟩,⟨Z2838,(R Z6762 u52 52),Z2838,Z2838⟩⟩,⟨⟨Z541,(R Z4180 u84 84),Z7713,Z541⟩,⟨(R Z1390 u123 123),(R Z4911 u84 84),(R Z1390 u123 123),(R Z1390 u123 123)⟩,⟨(R u57 Z2093 57),Z5555,(R u57 Z2093 57),(R u57 Z2093 57)⟩,⟨(R u127 Z3257 127),Z6920,(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨(R u7 Z719 7),Z4454,(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1659,Z5019,Z1659,Z1659⟩,⟨(R u126 Z2377 126),Z5655,(R u126 Z2377 126),(R u126 Z2377 126)⟩,⟨Z3517,(R Z7074 u74 74),Z3517,Z3517⟩⟩⟩,⟨⟨⟨Z161,Z3805,Z7299,Z161⟩,⟨(R Z967 u84 84),Z4695,(R Z967 u84 84),(R Z967 u84 84)⟩,⟨Z1863,(R Z5173 u84 84),Z1863,Z1863⟩,⟨Z2655,Z5784,Z2655,Z2655⟩⟩,⟨⟨(R u71 Z363 71),Z4044,(R (R Z7518 u44 44) u108 108),(R u71 Z363 71)⟩,⟨Z1202,Z4831,Z1202,Z1202⟩,⟨(R u7 Z1997 7),Z5485,(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨Z2874,Z6811,Z2874,Z2874⟩⟩,⟨⟨(R Z593 u74 74),Z4351,(R (R (R Z7744 u28 28) u44 44) u108 108),(R Z593 u74 74)⟩,⟨(R u30 Z1450 30),Z4961,(R u30 Z1450 30),(R u30 Z1450 30)⟩,⟨Z2145,Z5582,Z2145,Z2145⟩,⟨Z3337,(R Z6949 u28 28),Z3337,Z3337⟩⟩,⟨⟨Z765,Z4482,Z765,Z765⟩,⟨Z1713,Z5047,Z1713,Z1713⟩,⟨Z2423,Z5676,Z2423,Z2423⟩,⟨Z3611,(R (R (R Z7148 u44 44) u74 74) u108 108),Z3611,Z3611⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3670,(R Z7200 u52 52),(R u1 Z17 1)⟩,⟨Z799,Z4542,Z799,Z799⟩,⟨(R Z1762 u114 114),(R Z5106 u84 84),(R Z1762 u114 114),(R Z1762 u114 114)⟩,⟨(R (R Z2478 u46 46) u64 64),Z5712,(R (R Z2478 u46 46) u64 64),(R (R Z2478 u46 46) u64 64)⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),Z3841,(R (R (R Z7393 u44 44) u52 52) u108 108),(R u71 (R u65 Z233 65) 71)⟩,⟨Z1067,Z4743,Z1067,Z1067⟩,⟨Z1909,Z5429,Z1909,Z1909⟩,⟨(R (R Z2740 u54 54) u61 61),Z5833,(R (R Z2740 u54 54) u61 61),(R (R Z2740 u54 54) u61 61)⟩⟩,⟨⟨(R Z436 u74 74),Z4092,(R Z7610 u52 52),(R Z436 u74 74)⟩,⟨(R u121 (R u90 Z1271 90) 121),Z4863,(R u121 (R u90 Z1271 90) 121),(R u121 (R u90 Z1271 90) 121)⟩,⟨Z2050,Z5518,Z2050,Z2050⟩,⟨(R u57 Z2939 57),(R Z6867 u52 52),(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨Z647,Z4390,(R Z7789 u52 52),Z647⟩,⟨Z1574,Z4984,Z1574,Z1574⟩,⟨(R (R Z2236 u108 108) u123 123),Z5609,(R (R Z2236 u108 108) u123 123),(R (R Z2236 u108 108) u123 123)⟩,⟨Z3422,(R Z7014 u52 52),Z3422,Z3422⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3733,(R Z7251 u28 28),(R u65 Z34 65)⟩,⟨(R u65 Z840 65),Z4579,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1794,(R Z5127 u84 84),Z1794,Z1794⟩,⟨(R u57 (R u50 Z2516 50) 57),Z5734,(R u57 (R u50 Z2516 50) 57),(R u57 (R u50 Z2516 50) 57)⟩⟩,⟨⟨(R u71 Z318 71),Z3915,(R Z7442 u52 52),(R u71 Z318 71)⟩,⟨(R (R u86 Z1128 86) u94 94),(R Z4765 u84 84),(R (R u86 Z1128 86) u94 94),(R (R u86 Z1128 86) u94 94)⟩,⟨Z1951,Z5449,Z1951,Z1951⟩,⟨(R Z2771 u125 125),Z6726,(R Z2771 u125 125),(R Z2771 u125 125)⟩⟩,⟨⟨Z509,(R Z4147 u84 84),(R (R Z7669 u44 44) u108 108),Z509⟩,⟨(R Z1363 u28 28),Z4887,(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨Z2074,Z5538,Z2074,Z2074⟩,⟨(R u57 Z3034 57),(R Z6896 u74 74),(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨Z693,Z4426,(R (R Z7829 u44 44) u108 108),Z693⟩,⟨Z1614,Z5004,Z1614,Z1614⟩,⟨Z2323,Z5633,Z2323,Z2323⟩,⟨Z3471,(R Z7054 u74 74),Z3471,Z3471⟩⟩⟩,⟨⟨⟨(R Z87 u74 74),Z3776,(R (R Z7283 u44 44) u108 108),(R Z87 u74 74)⟩,⟨Z919,Z4634,Z919,Z919⟩,⟨(R (R Z1839 u44 44) u52 52),(R Z5152 u84 84),(R (R Z1839 u44 44) u52 52),(R (R Z1839 u44 44) u52 52)⟩,⟨Z2632,Z5763,Z2632,Z2632⟩⟩,⟨⟨(R u7 Z335 7),Z4002,(R (R Z7475 u44 44) u108 108),(R u7 Z335 7)⟩,⟨(R u71 Z1167 71),Z4817,(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨Z1974,Z5469,Z1974,Z1974⟩,⟨(R u127 Z2853 127),(R (R Z6775 u44 44) u108 108),(R u127 Z2853 127),(R u127 Z2853 127)⟩⟩,⟨⟨Z546,Z4316,Z7720,Z546⟩,⟨(R u90 Z1421 90),(R Z4916 u84 84),(R u90 Z1421 90),(R u90 Z1421 90)⟩,⟨(R u57 Z2102 57),Z5561,(R u57 Z2102 57),(R u57 Z2102 57)⟩,⟨(R (R u127 (R Z3261 u125 125) 127) u128 128),Z6926,(R (R u127 (R Z3261 u125 125) 127) u128 128),(R (R u127 (R Z3261 u125 125) 127) u128 128)⟩⟩,⟨⟨(R u7 Z725 7),Z4460,(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R u1 Z1672 1),Z5025,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R u126 Z2386 126),Z5660,(R u126 Z2386 126),(R u126 Z2386 126)⟩,⟨Z3545,(R (R Z7080 u52 52) u74 74),Z3545,Z3545⟩⟩⟩,⟨⟨⟨Z180,Z3818,(R (R Z7316 u44 44) u108 108),Z180⟩,⟨Z973,Z4700,Z973,Z973⟩,⟨(R Z1868 u108 108),(R Z5183 u84 84),(R Z1868 u108 108),(R Z1868 u108 108)⟩,⟨(R Z2663 u123 123),Z5793,(R Z2663 u123 123),(R Z2663 u123 123)⟩⟩,⟨⟨(R u71 Z367 71),Z4065,(R Z7550 u52 52),(R u71 Z367 71)⟩,⟨Z1207,Z4836,Z1207,Z1207⟩,⟨(R u71 Z2013 71),Z5491,(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨(R (R (R Z2900 u52 52) u54 54) u64 64),(R (R Z6825 u44 44) u108 108),(R (R (R Z2900 u52 52) u54 54) u64 64),(R (R (R Z2900 u52 52) u54 54) u64 64)⟩⟩,⟨⟨(R Z597 u108 108),Z4355,(R Z7754 u28 28),(R Z597 u108 108)⟩,⟨Z1464,Z4966,Z1464,Z1464⟩,⟨(R (R (R Z2162 u44 44) u46 46) u58 58),Z5589,(R (R (R Z2162 u44 44) u46 46) u58 58),(R (R (R Z2162 u44 44) u46 46) u58 58)⟩,⟨Z3353,(R (R Z6967 u44 44) u108 108),Z3353,Z3353⟩⟩,⟨⟨Z774,Z4498,Z774,Z774⟩,⟨Z1723,Z5052,Z1723,Z1723⟩,⟨(R u127 Z2430 127),Z5683,(R u127 Z2430 127),(R u127 Z2430 127)⟩,⟨Z3618,(R Z7158 u74 74),Z3618,Z3618⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3691,(R Z7217 u28 28),(R u65 Z21 65)⟩,⟨Z803,Z4548,Z803,Z803⟩,⟨Z1767,(R Z5111 u84 84),Z1767,Z1767⟩,⟨Z2484,Z5717,Z2484,Z2484⟩⟩,⟨⟨(R Z270 u22 22),Z3860,(R (R Z7407 u44 44) u108 108),(R Z270 u22 22)⟩,⟨(R u86 Z1106 86),Z4748,(R u86 Z1106 86),(R u86 Z1106 86)⟩,⟨Z1921,Z5434,Z1921,Z1921⟩,⟨Z2746,Z5845,Z2746,Z2746⟩⟩,⟨⟨Z455,Z4110,(R Z7621 u52 52),Z455⟩,⟨(R u121 Z1279 121),Z4869,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2058,Z5523,Z2058,Z2058⟩,⟨(R u57 Z2946 57),Z6875,(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨Z652,Z4402,(R (R Z7804 u44 44) u108 108),Z652⟩,⟨Z1582,Z4989,Z1582,Z1582⟩,⟨(R Z2241 u123 123),Z5614,(R Z2241 u123 123),(R Z2241 u123 123)⟩,⟨Z3428,(R Z7025 u52 52),Z3428,Z3428⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3739,(R Z7263 u52 52),(R u1 Z39 1)⟩,⟨(R u65 Z849 65),Z4590,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1803,(R Z5136 u84 84),Z1803,Z1803⟩,⟨(R u121 Z2548 121),Z5744,(R u121 Z2548 121),(R u121 Z2548 121)⟩⟩,⟨⟨(R u71 Z322 71),Z3955,(R (R (R Z7449 u28 28) u44 44) u108 108),(R u71 Z322 71)⟩,⟨(R u7 Z1137 7),Z4801,(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨Z1955,Z5454,Z1955,Z1955⟩,⟨(R u126 Z2812 126),(R Z6732 u74 74),(R u126 Z2812 126),(R u126 Z2812 126)⟩⟩,⟨⟨Z519,(R Z4158 u84 84),(R (R (R Z7683 u44 44) u52 52) u108 108),Z519⟩,⟨Z1370,Z4898,Z1370,Z1370⟩,⟨Z2078,Z5543,Z2078,Z2078⟩,⟨(R (R (R (R Z3094 u28 28) u44 44) u58 58) u64 64),(R Z6907 u28 28),(R (R (R (R Z3094 u28 28) u44 44) u58 58) u64 64),(R (R (R (R Z3094 u28 28) u44 44) u58 58) u64 64)⟩⟩,⟨⟨(R (R Z703 u74 74) u94 94),Z4434,(R Z7840 u52 52),(R (R Z703 u74 74) u94 94)⟩,⟨Z1638,Z5009,Z1638,Z1638⟩,⟨Z2334,Z5643,Z2334,Z2334⟩,⟨Z3498,(R Z7060 u74 74),Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3783,(R (R Z7289 u44 44) u108 108),(R u7 (R u1 Z100 1) 7)⟩,⟨Z932,Z4644,Z932,Z932⟩,⟨Z1847,(R Z5157 u84 84),Z1847,Z1847⟩,⟨Z2640,Z5769,Z2640,Z2640⟩⟩,⟨⟨(R u7 Z339 7),Z4014,(R (R (R Z7484 u44 44) u52 52) u108 108),(R u7 Z339 7)⟩,⟨(R u71 Z1174 71),Z4822,(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R u7 Z1981 7),Z5474,(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨Z2858,(R Z6783 u28 28),Z2858,Z2858⟩⟩,⟨⟨Z557,Z4326,(R (R (R Z7728 u44 44) u52 52) u108 108),Z557⟩,⟨Z1427,Z4952,Z1427,Z1427⟩,⟨(R u121 Z2119 121),Z5567,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨Z3319,Z6934,Z3319,Z3319⟩⟩,⟨⟨(R u71 Z740 71),Z4470,(R u71 Z740 71),(R u71 Z740 71)⟩,⟨(R u65 Z1695 65),Z5031,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R u126 Z2393 126),Z5665,(R u126 Z2393 126),(R u126 Z2393 126)⟩,⟨Z3572,(R (R Z7105 u52 52) u74 74),Z3572,Z3572⟩⟩⟩,⟨⟨⟨Z189,Z3825,(R Z7330 u52 52),Z189⟩,⟨(R (R Z992 u28 28) u52 52),Z4714,(R (R Z992 u28 28) u52 52),(R (R Z992 u28 28) u52 52)⟩,⟨Z1873,(R Z5188 u84 84),Z1873,Z1873⟩,⟨Z2698,Z5799,Z2698,Z2698⟩⟩,⟨⟨Z386,Z4073,Z7570,Z386⟩,⟨(R u86 Z1222 86),Z4841,(R u86 Z1222 86),(R u86 Z1222 86)⟩,⟨(R u71 Z2021 71),Z5501,(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨Z2910,(R Z6837 u52 52),Z2910,Z2910⟩⟩,⟨⟨Z615,Z4362,(R (R Z7761 u28 28) u52 52),Z615⟩,⟨Z1487,Z4970,Z1487,Z1487⟩,⟨(R (R (R Z2186 u74 74) u108 108) u122 122),Z5594,(R (R (R Z2186 u74 74) u108 108) u122 122),(R (R (R Z2186 u74 74) u108 108) u122 122)⟩,⟨Z3375,Z6985,Z3375,Z3375⟩⟩,⟨⟨Z779,Z4506,Z779,Z779⟩,⟨(R u50 Z1731 50),(R Z5091 u84 84),(R u50 Z1731 50),(R u50 Z1731 50)⟩,⟨(R u127 Z2437 127),Z5689,(R u127 Z2437 127),(R u127 Z2437 127)⟩,⟨Z3642,(R (R (R Z7167 u44 44) u74 74) u108 108),Z3642,Z3642⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3712,(R Z7228 u28 28),(R u65 Z26 65)⟩,⟨Z807,Z4563,Z807,Z807⟩,⟨Z1782,(R Z5116 u84 84),Z1782,Z1782⟩,⟨(R (R Z2503 u108 108) u128 128),Z5722,(R (R Z2503 u108 108) u128 128),(R (R Z2503 u108 108) u128 128)⟩⟩,⟨⟨Z288,Z3864,Z7416,Z288⟩,⟨(R u86 Z1114 86),(R Z4756 u84 84),(R u86 Z1114 86),(R u86 Z1114 86)⟩,⟨Z1925,Z5439,Z1925,Z1925⟩,⟨Z2757,Z5864,Z2757,Z2757⟩⟩,⟨⟨(R Z465 u26 26),(R Z4130 u84 84),(R (R (R Z7628 u44 44) u52 52) u108 108),(R Z465 u26 26)⟩,⟨(R (R (R u90 (R Z1337 u74 74) 90) u94 94) u122 122),Z4874,(R (R (R u90 (R Z1337 u74 74) 90) u94 94) u122 122),(R (R (R u90 (R Z1337 u74 74) 90) u94 94) u122 122)⟩,⟨Z2064,Z5528,Z2064,Z2064⟩,⟨(R u121 Z2962 121),(R (R Z6880 u44 44) u108 108),(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨Z657,Z4410,(R (R Z7812 u44 44) u108 108),Z657⟩,⟨(R u127 Z1589 127),Z4994,(R u127 Z1589 127),(R u127 Z1589 127)⟩,⟨Z2310,Z5620,Z2310,Z2310⟩,⟨Z3436,(R (R (R Z7032 u44 44) u52 52) u108 108),Z3436,Z3436⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3758,(R (R Z7268 u44 44) u108 108),(R u1 Z44 1)⟩,⟨(R u65 Z856 65),Z4603,(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1815,(R Z5141 u84 84),Z1815,Z1815⟩,⟨(R u50 Z2570 50),Z5750,(R u50 Z2570 50),(R u50 Z2570 50)⟩⟩,⟨⟨(R u71 Z327 71),(R Z3978 u84 84),(R Z7459 u52 52),(R u71 Z327 71)⟩,⟨(R u7 Z1145 7),Z4806,(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨Z1962,Z5459,Z1962,Z1962⟩,⟨Z2826,(R (R Z6746 u52 52) u74 74),Z2826,Z2826⟩⟩,⟨⟨Z531,(R Z4172 u84 84),Z7698,Z531⟩,⟨Z1378,(R Z4907 u84 84),Z1378,Z1378⟩,⟨Z2082,Z5548,Z2082,Z2082⟩,⟨(R (R (R (R Z3120 u108 108) u122 122) u123 123) u128 128),(R (R Z6913 u44 44) u108 108),(R (R (R (R Z3120 u108 108) u122 122) u123 123) u128 128),(R (R (R (R Z3120 u108 108) u122 122) u123 123) u128 128)⟩⟩,⟨⟨(R u7 Z710 7),Z4449,(R Z7848 u52 52),(R u7 Z710 7)⟩,⟨(R (R Z1654 u94 94) u128 128),Z5014,(R (R Z1654 u94 94) u128 128),(R (R Z1654 u94 94) u128 128)⟩,⟨(R Z2344 u125 125),Z5648,(R Z2344 u125 125),(R Z2344 u125 125)⟩,⟨Z3509,(R Z7070 u74 74),Z3509,Z3509⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3789,Z7294,(R u71 (R u65 Z126 65) 71)⟩,⟨Z943,Z4662,Z943,Z943⟩,⟨Z1854,(R Z5163 u84 84),Z1854,Z1854⟩,⟨Z2646,Z5779,Z2646,Z2646⟩⟩,⟨⟨(R u7 Z343 7),Z4030,Z7494,(R u7 Z343 7)⟩,⟨Z1189,Z4827,Z1189,Z1189⟩,⟨(R u7 Z1990 7),Z5479,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u127 Z2865 127),(R Z6796 u28 28),(R u127 Z2865 127),(R u127 Z2865 127)⟩⟩,⟨⟨(R (R Z572 u28 28) u44 44),Z4338,(R (R (R Z7737 u28 28) u44 44) u108 108),(R (R Z572 u28 28) u44 44)⟩,⟨(R u90 Z1436 90),Z4956,(R u90 Z1436 90),(R u90 Z1436 90)⟩,⟨(R u121 Z2126 121),Z5577,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨Z3326,Z6939,Z3326,Z3326⟩⟩,⟨⟨(R u71 Z748 71),Z4474,(R u71 Z748 71),(R u71 Z748 71)⟩,⟨(R u65 Z1703 65),Z5037,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2402,Z5670,Z2402,Z2402⟩,⟨Z3595,(R (R (R (R Z7133 u28 28) u44 44) u74 74) u108 108),Z3595,Z3595⟩⟩⟩,⟨⟨⟨Z194,Z3829,Z7365,Z194⟩,⟨Z1023,(R Z4733 u84 84),Z1023,Z1023⟩,⟨Z1885,Z5420,Z1885,Z1885⟩,⟨(R (R Z2714 u84 84) u114 114),Z5809,(R (R Z2714 u84 84) u114 114),(R (R Z2714 u84 84) u114 114)⟩⟩,⟨⟨(R u1 Z398 1),Z4078,(R Z7586 u52 52),(R u1 Z398 1)⟩,⟨(R Z1233 u84 84),Z4847,(R Z1233 u84 84),(R Z1233 u84 84)⟩,⟨Z2030,Z5509,Z2030,Z2030⟩,⟨Z2917,(R (R (R Z6844 u28 28) u44 44) u108 108),Z2917,Z2917⟩⟩,⟨⟨Z628,Z4376,(R (R Z7768 u28 28) u52 52),Z628⟩,⟨(R (R Z1498 u94 94) u125 125),Z4975,(R (R Z1498 u94 94) u125 125),(R (R Z1498 u94 94) u125 125)⟩,⟨Z2202,Z5599,Z2202,Z2202⟩,⟨Z3384,(R Z6995 u28 28),Z3384,Z3384⟩⟩,⟨⟨Z788,Z4515,Z788,Z788⟩,⟨Z1740,(R Z5095 u84 84),Z1740,Z1740⟩,⟨(R u127 Z2443 127),Z5699,(R u127 Z2443 127),(R u127 Z2443 127)⟩,⟨Z3649,Z7173,Z3649,Z3649⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p41331 ok41331)
