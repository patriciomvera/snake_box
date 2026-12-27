import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1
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
private def s36043 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 1053942377423388726) (lf 882806693040783396) (lf 155653)) (node (lf 55528088969221) (lf 7822284264148849655836) (lf 55528088969221) (lf 55528088969221)) (node (lf 44535388921869) (lf 8634031089679745056822) (lf 44535388921869) (lf 44535388921869)) (node (lf 3293449) (lf 8855473103149164445786) (lf 3293449) (lf 3293449))) (node (node (lf 1155211) (lf 1053958870366240852) (lf 1900606) (lf 1155211)) (node (lf 130303739076749) (lf 100062269456424) (lf 130303739076749) (lf 130303739076749)) (node (lf 186924762046546) (lf 963872581550260282) (lf 186924762046546) (lf 186924762046546)) (node (lf 3547567) (lf 6125039683181291503624) (lf 3547567) (lf 3547567))) (node (node (lf 1253523) (lf 1080947480969150488) (lf 1253523) (lf 1253523)) (node (lf 11437512780695877238806) (lf 1117012562409111592) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 15504007331) (lf 8855446067257749012544) (lf 15504007331) (lf 15504007331)) (node (lf 3506547) (lf 91268860657676) (lf 3506547) (lf 3506547))) (node (node (lf 10805813389) (lf 8634031073187070640152) (lf 10805813389) (lf 10805813389)) (node (lf 55531042054213) (lf 8634031084182186917932) (lf 55531042054213) (lf 55531042054213)) (node (lf 202317723467824) (lf 8634040108973627719756) (lf 202317723467824) (lf 202317723467824)) (node (lf 1053928081825431563) (lf 87971265249306) (lf 1053928081825431563) (lf 1053928081825431563)))) (node (node (node (lf 1597579) (lf 1035930178205564986) (lf 12349390886) (lf 1597579)) (node (lf 127005875298467) (lf 9150485866255372320796) (lf 127005875298467) (lf 127005875298467)) (node (lf 8117504253868195217548) (lf 8855446061760190873654) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 3473689) (lf 1117024657037197412) (lf 3473689) (lf 3473689))) (node (node (lf 7527046286980976582794) (lf 1117012563415990362) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 11745452199) (lf 1116994970222805032) (lf 11745452199) (lf 11745452199)) (node (lf 1558312547387064394) (lf 1053944574500438074) (lf 1558312547387064394) (lf 1558312547387064394)) (node (lf 3473749) (lf 1044926382142177288) (lf 3473749) (lf 3473749))) (node (node (lf 84022336846697872777953286) (lf 7379517368183718068248) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 1531963) (lf 6863008545114027376684) (lf 1531963) (lf 1531963)) (node (lf 15638257831) (lf 918844281857867848) (lf 15638257831) (lf 15638257831)) (node (lf 3473789) (lf 114358605185036) (lf 3473789) (lf 3473789))) (node (node (lf 1318945) (lf 9150593950447406153752) (lf 1318945) (lf 1318945)) (node (lf 56630151028807) (lf 1116987273641754668) (lf 56630151028807) (lf 56630151028807)) (node (lf 974899) (lf 8855473095452583051340) (lf 974899) (lf 974899)) (node (lf 112159514787880) (lf 12349292570) (lf 112159514787880) (lf 112159514787880)))) (node (node (node (lf 11074117765) (lf 1053947875249963072) (lf 1044942877098541098) (lf 11074117765)) (node (lf 58827831877675) (lf 8634085118581622439964) (lf 58827831877675) (lf 58827831877675)) (node (lf 123709085556937) (lf 8633941019886220738618) (lf 123709085556937) (lf 123709085556937)) (node (lf 3162407) (lf 101165808132128) (lf 3162407) (lf 3162407))) (node (node (lf 2214731789) (lf 1080990361923141643) (lf 2214731789) (lf 2214731789)) (node (lf 132503030849709) (lf 109957874253864) (lf 132503030849709) (lf 132503030849709)) (node (lf 15101304989) (lf 8633977051981774651456) (lf 15101304989) (lf 15101304989)) (node (lf 3490145) (lf 1044949471886704648) (lf 3490145) (lf 3490145))) (node (node (lf 10805780631) (lf 8486340027006813945880) (lf 10805780631) (lf 10805780631)) (node (lf 34638576148511) (lf 8855274919476792344620) (lf 34638576148511) (lf 34638576148511)) (node (lf 136355549880520) (lf 8486466154184659615816) (lf 136355549880520) (lf 136355549880520)) (node (lf 954846692946640920) (lf 828752501456273430) (lf 954846692946640920) (lf 954846692946640920))) (node (node (lf 106113677893785) (lf 918820090991149084) (lf 106113677893785) (lf 106113677893785)) (node (lf 44535120453641) (lf 7379562420672666271798) (lf 44535120453641) (lf 44535120453641)) (node (lf 8121147447) (lf 8634085149367948017748) (lf 8121147447) (lf 8121147447)) (node (lf 131950724382760) (lf 1044926383752790048) (lf 131950724382760) (lf 131950724382760)))) (node (node (node (lf 22541666230281) (lf 1080973871060746312) (lf 111063023042622) (lf 22541666230281)) (node (lf 1417261) (lf 954857684640038952) (lf 1417261) (lf 1417261)) (node (lf 5839167571) (lf 8265060181606887161914) (lf 5839167571) (lf 5839167571)) (node (lf 3359031) (lf 13154345028) (lf 3359031) (lf 3359031))) (node (node (lf 14027071633) (lf 8633778871607937433624) (lf 14027071633) (lf 14027071633)) (node (lf 1466515) (lf 1008922871206674472) (lf 1466515) (lf 1466515)) (node (lf 23623114784) (lf 8634031095177303195712) (lf 23623114784) (lf 23623114784)) (node (lf 3391851) (lf 6272586616372495335436) (lf 3391851) (lf 3391851))) (node (node (lf 120409073868947) (lf 900803495069286424) (lf 120409073868947) (lf 120409073868947)) (node (lf 5570601027) (lf 8486403088396713525292) (lf 5570601027) (lf 5570601027)) (node (lf 16175177933) (lf 1053952271081832520) (lf 16175177933) (lf 16175177933)) (node (lf 85771235426332) (lf 909828289865531414) (lf 85771235426332) (lf 85771235426332))) (node (node (lf 2885984291) (lf 7527091322972686172188) (lf 2885984291) (lf 2885984291)) (node (lf 1663051) (lf 8633977046484216512566) (lf 1663051) (lf 1663051)) (node (lf 25502367860) (lf 9150593984532266614870) (lf 25502367860) (lf 25502367860)) (node (lf 1116987274916986924) (lf 114359947362336) (lf 1116987274916986924) (lf 1116987274916986924))))) (node (node (node (node (lf 548899) (lf 1080963975456096310) (lf 108862657576996) (lf 548899)) (node (lf 11611185285) (lf 8633941003393546321948) (lf 11611185285) (lf 11611185285)) (node (lf 1495239061920104460) (lf 8486466144289054965814) (lf 1495239061920104460) (lf 1495239061920104460)) (node (lf 3260685) (lf 9150666044325327929434) (lf 3260685) (lf 3260685))) (node (node (lf 1155085) (lf 1008923973335646294) (lf 111063828348996) (lf 1155085)) (node (lf 1062944631225090188) (lf 1116992771199516712) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 14832804037) (lf 8265123232001670463546) (lf 14832804037) (lf 14832804037)) (node (lf 3227975) (lf 87970057289736) (lf 3227975) (lf 3227975))) (node (node (lf 1286297) (lf 7084324427007554584600) (lf 1286297) (lf 1286297)) (node (lf 101167352037526) (lf 1080987063388209192) (lf 101167352037526) (lf 101167352037526)) (node (lf 1603345245797105732) (lf 1080969471202197568) (lf 1603345245797105732) (lf 1603345245797105732)) (node (lf 3408249) (lf 1044928581433901068) (lf 3408249) (lf 3408249))) (node (node (lf 2214846491) (lf 963853889852588056) (lf 2214846491) (lf 2214846491)) (node (lf 112713432342723) (lf 8855401020266358947884) (lf 112713432342723) (lf 112713432342723)) (node (lf 16175145137) (lf 981896875664425036) (lf 16175145137) (lf 16175145137)) (node (lf 1116978478555529244) (lf 6493992588950267789338) (lf 1116978478555529244) (lf 1116978478555529244)))) (node (node (node (lf 7158066364012550996100) (lf 1116994971498381370) (lf 108862791794726) (lf 7158066364012550996100)) (node (lf 1035927981061849222) (lf 8265096193911231774748) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 8707854109071898083468) (lf 1080963973644058678) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 3375389) (lf 9127813128) (lf 3375389) (lf 3375389))) (node (node (lf 1187979) (lf 1035951066443415563) (lf 1187979) (lf 1187979)) (node (lf 26941189365801) (lf 981890277923356712) (lf 26941189365801) (lf 26941189365801)) (node (lf 14832853195) (lf 8855473085556978401338) (lf 14832853195) (lf 14832853195)) (node (lf 3424599) (lf 1044931879700398088) (lf 3424599) (lf 3424599))) (node (node (lf 118209782145171) (lf 8486322012608304431128) (lf 118209782145171) (lf 118209782145171)) (node (lf 11585104751532957909018) (lf 819749696892747820) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 127008828350631) (lf 9150503904843137646664) (lf 127008828350631) (lf 127008828350631)) (node (lf 102263909990407) (lf 828747003898052630) (lf 102263909990407) (lf 102263909990407))) (node (node (lf 53330676293661) (lf 1116976278525476888) (lf 53330676293661) (lf 53330676293661)) (node (lf 98531217785703672605851654) (lf 9150666019036560490540) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 811059) (lf 9150666036628746534988) (lf 811059) (lf 811059)) (node (lf 117657073008680) (lf 15570518042) (lf 117657073008680) (lf 117657073008680)))) (node (node (node (lf 13221798021) (lf 918844284206678088) (lf 101166881423408) (lf 13221798021)) (node (lf 102816082665643) (lf 1116978477548732444) (lf 102816082665643) (lf 102816082665643)) (node (lf 123709085556881) (lf 7822320309438543102010) (lf 123709085556881) (lf 123709085556881)) (node (lf 3408169) (lf 11141079078) (lf 3408169) (lf 3408169))) (node (node (lf 3288473609) (lf 1080992562489983082) (lf 3288473609) (lf 3288473609)) (node (lf 132503030833297) (lf 1117002666804314152) (lf 132503030833297) (lf 132503030833297)) (node (lf 8265136760400524181660) (lf 8043699256020504772672) (lf 8265136760400524181660) (lf 8265136760400524181660)) (node (lf 3391845) (lf 6051207673089068548108) (lf 3391845) (lf 3391845))) (node (node (lf 12416458905) (lf 7379562404179991855128) (lf 12416458905) (lf 12416458905)) (node (lf 175926223028256) (lf 7822284272944942678060) (lf 175926223028256) (lf 175926223028256)) (node (lf 1630370142498668586) (lf 8265123239698251857992) (lf 1630370142498668586) (lf 1630370142498668586)) (node (lf 1008889888743620632) (lf 7453232285785140805654) (lf 1008889888743620632) (lf 1008889888743620632))) (node (node (lf 123708011454621) (lf 1053928081825529884) (lf 123708011454621) (lf 123708011454621)) (node (lf 128107132035271) (lf 864791190724673590) (lf 128107132035271) (lf 128107132035271)) (node (lf 2039929) (lf 1080980466318475348) (lf 2039929) (lf 2039929)) (node (lf 819749699509993516) (lf 96767761055776) (lf 819749699509993516) (lf 819749699509993516)))) (node (node (node (lf 79791760605864921497911300) (lf 1035940071326973963) (lf 13154844740) (lf 79791760605864921497911300)) (node (lf 26941055082509) (lf 94564711235624) (lf 26941055082509) (lf 26941055082509)) (node (lf 14430150867) (lf 8855355991966666555450) (lf 14430150867) (lf 14430150867)) (node (lf 3359035) (lf 1900667) (lf 3359035) (lf 3359035))) (node (node (lf 1812127763) (lf 819738698689347608) (lf 1812127763) (lf 1812127763)) (node (lf 12550824099) (lf 1117009263874179112) (lf 12550824099) (lf 12550824099)) (node (lf 15101305041) (lf 8486466149786613104704) (lf 15101305041) (lf 15101305041)) (node (lf 3285391) (lf 6125039685380314759180) (lf 3285391) (lf 3285391))) (node (node (lf 8043618171440365453450) (lf 9150485864056349065240) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 14161584323) (lf 7822338316140471222316) (lf 14161584323) (lf 14161584323)) (node (lf 16175161575) (lf 8855473093253559795784) (lf 16175161575) (lf 16175161575)) (node (lf 819740903416971292) (lf 7453367393773962166294) (lf 819740903416971292) (lf 819740903416971292))) (node (node (lf 11476967587) (lf 8855256896282189807644) (lf 11476967587) (lf 11476967587)) (node (lf 58829979623499) (lf 7896125297933001785398) (lf 58829979623499) (lf 58829979623499)) (node (lf 3187075) (lf 8634112172065223917654) (lf 3187075) (lf 3187075)) (node (lf 918834388602028086) (lf 7305658340891777351716) (lf 918834388602028086) (lf 918834388602028086))))) (node (node (node (node (lf 1204357) (lf 900822189115768890) (lf 765703200279183398) (lf 1204357)) (node (lf 30239724216359) (lf 7822320292945868685340) (lf 30239724216359) (lf 30239724216359)) (node (lf 121510062301381) (lf 8265123229802647207990) (lf 121510062301381) (lf 121510062301381)) (node (lf 3244303) (lf 1117015860944076896) (lf 3244303) (lf 3244303))) (node (node (lf 95118293082253) (lf 1080981567373705302) (lf 111063962566726) (lf 95118293082253)) (node (lf 3288719399) (lf 954865381221548072) (lf 3288719399) (lf 3288719399)) (node (lf 65426780905495) (lf 8855419042361449857082) (lf 65426780905495) (lf 65426780905495)) (node (lf 3260747) (lf 828752500516749320) (lf 3260747) (lf 3260747))) (node (node (lf 1745053) (lf 8264916047727113371672) (lf 1745053) (lf 1745053)) (node (lf 16711622839) (lf 131948912345128) (lf 16711622839) (lf 16711622839)) (node (lf 1892455) (lf 9150620994035402981440) (lf 1892455) (lf 1892455)) (node (lf 3506553) (lf 882806691430170636) (lf 3506553) (lf 3506553))) (node (node (lf 4228112411) (lf 981868288362102808) (lf 4228112411) (lf 4228112411)) (node (lf 117111478853765) (lf 8634058105779951190060) (lf 117111478853765) (lf 117111478853765)) (node (lf 132507057660081) (lf 8486511192379956658252) (lf 132507057660081) (lf 132507057660081)) (node (lf 100064618266664) (lf 7231871359099246788634) (lf 100064618266664) (lf 100064618266664)))) (node (node (node (lf 2483134469) (lf 918839882200645643) (lf 15570616358) (lf 2483134469)) (node (lf 22542605918217) (lf 8265105201110486532124) (lf 22542605918217) (lf 22542605918217)) (node (lf 1712209) (lf 9150620988537844842550) (lf 1712209) (lf 1712209)) (node (lf 3490077) (lf 792716006044074006) (lf 3490077) (lf 3490077))) (node (node (lf 1302667) (lf 126450683117579) (lf 1302667) (lf 1302667)) (node (lf 62126769446957) (lf 1053947873035026472) (lf 62126769446957) (lf 62126769446957)) (node (lf 120410684874907) (lf 9150666026733141884986) (lf 120410684874907) (lf 120410684874907)) (node (lf 3440987) (lf 127555697967112) (lf 3440987) (lf 3440987))) (node (node (lf 7896026205551489900678) (lf 7084387477402337886232) (lf 7896026205551489900678) (lf 7896026205551489900678)) (node (lf 12550815898) (lf 7379535393577343860780) (lf 12550815898) (lf 12550815898)) (node (lf 132506789404873) (lf 954873078876897352) (lf 132506789404873) (lf 132506789404873)) (node (lf 83572212170776) (lf 1044919786011836438) (lf 83572212170776) (lf 83572212170776))) (node (node (lf 87046201075363972919820304) (lf 8855491081263790243864) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (node (lf 963880284776317062) (lf 7896044233139708969014) (lf 963880284776317062) (lf 963880284776317062)) (node (lf 1859763) (lf 9150548947436481200212) (lf 1859763) (lf 1859763)) (node (lf 123154631229480) (lf 90170691190816) (lf 123154631229480) (lf 123154631229480)))) (node (node (node (lf 319495) (lf 963880280480464968) (lf 107763951239216) (lf 319495)) (node (lf 102816082649251) (lf 8855491083462813499420) (lf 102816082649251) (lf 102816082649251)) (node (lf 132505178546321) (lf 900822186766958650) (lf 132505178546321) (lf 132505178546321)) (node (lf 3244331) (lf 96764875489328) (lf 3244331) (lf 3244331))) (node (node (lf 9731940489) (lf 1117024658043895920) (lf 9731940489) (lf 9731940489)) (node (lf 1080961229026328720) (lf 1008918473160097832) (lf 1080961229026328720) (lf 1080961229026328720)) (node (lf 15101255839) (lf 8633995066380284166208) (lf 15101255839) (lf 15101255839)) (node (lf 3539301) (lf 828744804203675660) (lf 3539301) (lf 3539301))) (node (node (lf 1269787) (lf 864774698050256920) (lf 1269787) (lf 1269787)) (node (lf 106115288670369) (lf 8633941012189639344172) (lf 106115288670369) (lf 106115288670369)) (node (lf 15772442827) (lf 8855419050058031251528) (lf 15772442827) (lf 15772442827)) (node (lf 1053925882802143239) (lf 828755799991205910) (lf 1053925882802143239) (lf 1053925882802143239))) (node (node (lf 7084274890716363292816) (lf 7527046286976412385308) (lf 7084274890716363292816) (lf 7084274890716363292816)) (node (lf 128106595131529) (lf 9150449851752004452406) (lf 128106595131529) (lf 128106595131529)) (node (lf 25233924212) (lf 8855491114249139077204) (lf 25233924212) (lf 25233924212)) (node (lf 900814492534374444) (lf 12349341728) (lf 900814492534374444) (lf 900814492534374444)))) (node (node (node (lf 900799099506311300) (lf 1117004867103031372) (lf 13557497930) (lf 900799099506311300)) (node (lf 1351106279510409228) (lf 837769590141796392) (lf 1351106279510409228) (lf 1351106279510409228)) (node (lf 14698602707) (lf 8265096210403906191418) (lf 14698602707) (lf 14698602707)) (node (lf 3506491) (lf 5682272789415183171592) (lf 3506491) (lf 3506491))) (node (node (lf 1269907) (lf 918817891967893528) (lf 1269907) (lf 1269907)) (node (lf 1466533) (lf 1035945568885194792) (lf 1466533) (lf 1466533)) (node (lf 123709823778976) (lf 981890278594658368) (lf 123709823778976) (lf 123709823778976)) (node (lf 3457393) (lf 87970325725196) (lf 3457393) (lf 3457393))) (node (node (lf 156132798865434) (lf 918817893578801176) (lf 156132798865434) (lf 156132798865434)) (node (lf 15235342531) (lf 918828888695078956) (lf 15235342531) (lf 15235342531)) (node (lf 1925351) (lf 9150666034429723279432) (lf 1925351) (lf 1925351)) (node (lf 918820094950866972) (lf 7674755344256643710998) (lf 918820094950866972) (lf 918820094950866972))) (node (node (lf 12013854883) (lf 8043618171436002656284) (lf 12013854883) (lf 12013854883)) (node (lf 129207314784459) (lf 8486421108292781178934) (lf 129207314784459) (lf 129207314784459)) (node (lf 3482023) (lf 9150639020528540401750) (lf 3482023) (lf 3482023)) (node (lf 963870384875814966) (lf 6494019616045590200356) (lf 963870384875814966) (lf 963870384875814966))))) (node (node (node (node (lf 1335431) (lf 963872583899070522) (lf 7305703377987562766374) (lf 1335431)) (node (lf 88859811084653856798556166) (lf 900805694092541980) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 130306155323533) (lf 9150566945342316298294) (lf 130306155323533) (lf 130306155323533)) (node (lf 3277079) (lf 9150666047623862812768) (lf 3277079) (lf 3277079))) (node (node (lf 112711552966797) (lf 119856096378970) (lf 15570911306) (lf 112711552966797)) (node (lf 4228243495) (lf 102261292744744) (lf 4228243495) (lf 4228243495)) (node (lf 14430134423) (lf 8634085135074296856634) (lf 14430134423) (lf 14430134423)) (node (lf 3244369) (lf 6272640657369000624136) (lf 3244369) (lf 3244369))) (node (node (lf 30238247673875) (lf 8855211858086892765208) (lf 30238247673875) (lf 30238247673875)) (node (lf 16711688377) (lf 1117019159478976552) (lf 16711688377) (lf 16711688377)) (node (lf 15638257891) (lf 7822338331533634011208) (lf 15638257891) (lf 15638257891)) (node (lf 3375485) (lf 9395748876) (lf 3375485) (lf 3375485))) (node (node (lf 1319071) (lf 1008889886126374936) (lf 1319071) (lf 1319071)) (node (lf 954873085387358340) (lf 8634085127377715462188) (lf 954873085387358340) (lf 954873085387358340)) (node (lf 958547) (lf 1035940071327170636) (lf 958547) (lf 958547)) (node (lf 109960223064104) (lf 6494019610548032061466) (lf 109960223064104) (lf 109960223064104)))) (node (node (node (lf 1122437) (lf 1008911878707740736) (lf 1044931881982099498) (lf 1122437)) (node (lf 1333088032240467976) (lf 8634058096983858167836) (lf 1333088032240467976) (lf 1333088032240467976)) (node (lf 62128917192781) (lf 7379562422871689527354) (lf 62128917192781) (lf 62128917192781)) (node (lf 3277089) (lf 909811794976522266) (lf 3277089) (lf 3277089))) (node (node (lf 1433759) (lf 136348502524004) (lf 1433759) (lf 1433759)) (node (lf 62126769446929) (lf 954873077803057192) (lf 62126769446929) (lf 62126769446929)) (node (lf 14832853197) (lf 8043681241621995257920) (lf 14832853197) (lf 14832853197)) (node (lf 3375457) (lf 108860778528776) (lf 3375457) (lf 3375457))) (node (node (lf 1261025489527685128) (lf 7896044216647034552344) (lf 1261025489527685128) (lf 1261025489527685128)) (node (lf 35738356244535) (lf 8043618180232095678508) (lf 35738356244535) (lf 35738356244535)) (node (lf 136355549880550) (lf 9150539933640156676168) (lf 136355549880550) (lf 136355549880550)) (node (lf 837753102903230488) (lf 1044923084546768918) (lf 837753102903230488) (lf 837753102903230488))) (node (node (lf 106113677910173) (lf 819740897712603164) (lf 106113677910173) (lf 106113677910173)) (node (lf 1035945575395639430) (lf 8486340043499488362550) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 958565) (lf 8855419056655101018196) (lf 958565) (lf 958565)) (node (lf 126450682626059) (lf 828753601639006240) (lf 126450682626059) (lf 126450682626059)))) (node (node (node (lf 1368199) (lf 109960491728968) (lf 7674755358550294872112) (lf 1368199)) (node (lf 8633859947400709554314) (lf 837764092583575592) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 1080978823225868432) (lf 9150485882748046737466) (lf 1080978823225868432) (lf 1080978823225868432)) (node (lf 3457325) (lf 127555160989744) (lf 3457325) (lf 3457325))) (node (node (lf 10805715081) (lf 7822122132363240767512) (lf 10805715081) (lf 10805715081)) (node (lf 3959873587) (lf 1080976068271767592) (lf 3959873587) (lf 3959873587)) (node (lf 1761439) (lf 8043735284817523802176) (lf 1761439) (lf 1761439)) (node (lf 3457383) (lf 82472767504396) (lf 3457383) (lf 3457383))) (node (node (lf 102815008792731) (lf 9150449835259330035736) (lf 102815008792731) (lf 102815008792731)) (node (lf 12953452704) (lf 7896107278036934131756) (lf 12953452704) (lf 12953452704)) (node (lf 1062978719843958954) (lf 8634085142770878251080) (lf 1062978719843958954) (lf 1062978719843958954)) (node (lf 1080947482781679640) (lf 96767089967126) (lf 1080947482781679640) (lf 1080947482781679640))) (node (node (lf 8265006124671624741008) (lf 9150359765465805717532) (lf 8265006124671624741008) (lf 8265006124671624741008)) (node (lf 8560226109437932765320) (lf 8043681236124437119030) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 16712007864) (lf 8855419057754612645974) (lf 16712007864) (lf 16712007864)) (node (lf 963864887586111532) (lf 7674728328156437577760) (lf 963864887586111532) (lf 963864887586111532)))) (node (node (node (lf 106507) (lf 116557561495636) (lf 13153894462) (lf 106507)) (node (lf 130303739125901) (lf 954863182198259752) (lf 130303739125901) (lf 130303739125901)) (node (lf 14698569875) (lf 8855392020763685584954) (lf 14698569875) (lf 14698569875)) (node (lf 3440961) (lf 6125012661583527231496) (lf 3440961) (lf 3440961))) (node (node (lf 12013723795) (lf 1008889885857480728) (lf 12013723795) (lf 12013723795)) (node (lf 34638307581975) (lf 1008926169741606952) (lf 34638307581975) (lf 34638307581975)) (node (lf 6778806339) (lf 9150566950839874437184) (lf 6778806339) (lf 6778806339)) (node (lf 3359091) (lf 90169349013516) (lf 3359091) (lf 3359091))) (node (node (lf 10805813403) (lf 9150503878454858579992) (lf 10805813403) (lf 10805813403)) (node (lf 1613893) (lf 8043735273822407524396) (lf 1613893) (lf 1613893)) (node (lf 1974385) (lf 8486457149184428113996) (lf 1974385) (lf 1974385)) (node (lf 85770967482396) (lf 6125039693076896153626) (lf 85770967482396) (lf 85770967482396))) (node (node (lf 8338730055520019054755) (lf 8633913981795782049820) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 1053962173263995018) (lf 8043735279319965663286) (lf 1053962173263995018) (lf 1053962173263995018)) (node (lf 3178761) (lf 8855446081551400173658) (lf 3178761) (lf 3178761)) (node (lf 100064618643510) (lf 828759099465662500) (lf 100064618643510) (lf 100064618643510)))))) (node (node (node (node (node (lf 286725) (lf 1053942375476805643) (lf 909828290805055524) (lf 286725)) (node (lf 10773096719422698307588) (lf 8265006121918684200988) (lf 10773096719422698307588) (lf 10773096719422698307588)) (node (lf 42336231399437) (lf 8855392018564662329398) (lf 42336231399437) (lf 42336231399437)) (node (lf 3178765) (lf 9150621008329054142554) (lf 3178765) (lf 3178765))) (node (node (lf 1269899) (lf 1080980468130512980) (lf 108864805060676) (lf 1269899)) (node (lf 792728653582860428) (lf 1035927976698888232) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 186924762046532) (lf 8634040099078023069754) (lf 186924762046532) (lf 186924762046532)) (node (lf 3227973) (lf 6493974564656153624584) (lf 3227973) (lf 3227973))) (node (node (lf 1286291) (lf 1116976278524985368) (lf 1286291) (lf 1286291)) (node (lf 101167352135846) (lf 123152013983784) (lf 101167352135846) (lf 101167352135846)) (node (lf 15772442819) (lf 9150593972437638709312) (lf 15772442819) (lf 15772442819)) (node (lf 3539315) (lf 1044926382410612748) (lf 3539315) (lf 3539315))) (node (node (lf 14832378013) (lf 8855392002071987912728) (lf 14832378013) (lf 14832378013)) (node (lf 55531042086981) (lf 8855392013067104190508) (lf 55531042086981) (lf 55531042086981)) (node (lf 16175177961) (lf 8855401037858544992332) (lf 16175177961) (lf 16175177961)) (node (lf 1053928084040663068) (lf 1044923084815204378) (lf 1053928084040663068) (lf 1053928084040663068)))) (node (node (node (lf 1335443) (lf 1053944576715079738) (lf 127555698212902) (lf 1335443)) (node (lf 127005875364007) (lf 8486421093999130017820) (lf 127005875364007) (lf 127005875364007)) (node (lf 8707800064226900869260) (lf 9150593966940080570422) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 3490073) (lf 9150639029324633423974) (lf 3490073) (lf 3490073))) (node (node (lf 7527046286980775231620) (lf 1117012563684425818) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 1433771) (lf 900825483422728232) (lf 1433771) (lf 1433771)) (node (lf 1558312547387064346) (lf 1080966172667314234) (lf 1558312547387064346) (lf 1558312547387064346)) (node (lf 3490133) (lf 93467615510536) (lf 3490133) (lf 3490133))) (node (node (lf 84023517438318590189256710) (lf 7527091320773662916632) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 34638576050203) (lf 7379517379178834346028) (lf 34638576050203) (lf 34638576050203)) (node (lf 128108608413863) (lf 8486421118188385828936) (lf 128108608413863) (lf 128108608413863)) (node (lf 3506557) (lf 15570403340) (lf 3506557) (lf 3506557))) (node (node (lf 53328528793625) (lf 1035911484024848408) (lf 53328528793625) (lf 53328528793625)) (node (lf 56630687899719) (lf 9150620983040286703660) (lf 56630687899719) (lf 56630687899719)) (node (lf 1007715) (lf 9150621000632472748108) (lf 1007715) (lf 1007715)) (node (lf 116557292929064) (lf 1044942876024799258) (lf 116557292929064) (lf 116557292929064)))) (node (node (node (lf 13221601413) (lf 1080969472745799744) (lf 111062083518506) (lf 13221601413)) (node (lf 90067113590792198824411146) (lf 8855446047466539712540) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 132505178579145) (lf 8855301948771138011194) (lf 132505178579145) (lf 132505178579145)) (node (lf 3211559) (lf 882793496149786656) (lf 3211559) (lf 3211559))) (node (node (lf 3288473613) (lf 1080990363735162982) (lf 3288473613) (lf 3288473613)) (node (lf 132504104607919) (lf 1035937872303685672) (lf 132504104607919) (lf 132504104607919)) (node (lf 14832804045) (lf 8855337980866691924032) (lf 14832804045) (lf 14832804045)) (node (lf 3514795) (lf 15570370568) (lf 3514795) (lf 3514795))) (node (node (lf 10268893321) (lf 8633913979596758794264) (lf 10268893321) (lf 10268893321)) (node (lf 1581121) (lf 9150422824656682041388) (lf 1581121) (lf 1581121)) (node (lf 1925227) (lf 8634040106774604464200) (lf 1925227) (lf 1925227)) (node (lf 963853892201398296) (lf 90170020102166) (lf 963853892201398296) (lf 963853892201398296))) (node (node (lf 123705863938201) (lf 954848888546983964) (lf 123705863938201) (lf 123705863938201)) (node (lf 44535120437257) (lf 7527136373262611120182) (lf 44535120437257) (lf 44535120437257)) (node (lf 7986798679) (lf 8855446078252865290324) (lf 7986798679) (lf 7986798679)) (node (lf 136348502523944) (lf 828755800662294560) (lf 136348502523944) (lf 136348502523944)))) (node (node (node (lf 40134926082057) (lf 1117002667811340360) (lf 1507390) (lf 40134926082057)) (node (lf 26941055131685) (lf 963864884028997672) (lf 26941055131685) (lf 26941055131685)) (node (lf 6107603027) (lf 918836585276473402) (lf 6107603027) (lf 6107603027)) (node (lf 3408183) (lf 13288562758) (lf 3408183) (lf 3408183))) (node (node (lf 14027202705) (lf 8855139800492854706200) (lf 14027202705) (lf 14027202705)) (node (lf 12550856883) (lf 116554944118824) (lf 12550856883) (lf 12550856883)) (node (lf 193520556703776) (lf 8855392024062220468288) (lf 193520556703776) (lf 193520556703776)) (node (lf 3441003) (lf 6493947545257412608012) (lf 3441003) (lf 3441003))) (node (node (lf 6862900449933387776138) (lf 8486403077401597247512) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 5033746499) (lf 8633977040986658373676) (lf 5033746499) (lf 5033746499)) (node (lf 16175177901) (lf 1080973869248708680) (lf 16175177901) (lf 16175177901)) (node (lf 774704906874748956) (lf 12349259798) (lf 774704906874748956) (lf 774704906874748956))) (node (node (lf 2886000675) (lf 8264961085922410414108) (lf 2886000675) (lf 2886000675)) (node (lf 50033081294923) (lf 8855337975369133785142) (lf 50033081294923) (lf 50033081294923)) (node (lf 1941725) (lf 1053959967663226966) (lf 1941725) (lf 1941725)) (node (lf 837769595577647158) (lf 15570567200) (lf 837769595577647158) (lf 837769595577647158))))) (node (node (node (node (lf 77978150488493595035746308) (lf 1116992772206690358) (lf 114360215797796) (lf 77978150488493595035746308)) (node (lf 94569074278532) (lf 8855301932278463594524) (lf 94569074278532) (lf 94569074278532)) (node (lf 114912724082885) (lf 8634040096878999814198) (lf 114912724082885) (lf 114912724082885)) (node (lf 3293453) (lf 1035951066443448416) (lf 3293453) (lf 3293453))) (node (node (lf 42334217805837) (lf 117656804687958) (lf 114362363281476) (lf 42334217805837)) (node (lf 1062946280693858444) (lf 864793387331960872) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 120960574963908) (lf 981886980059775034) (lf 120960574963908) (lf 120960574963908)) (node (lf 3293511) (lf 1044923083607244808) (lf 3293511) (lf 3293511))) (node (node (lf 1253509) (lf 7379472332187444281368) (lf 1253509) (lf 1253509)) (node (lf 100617260679318) (lf 1117015860944044072) (lf 100617260679318) (lf 100617260679318)) (node (lf 1603345245797105700) (lf 1116998268758032448) (lf 1603345245797105700) (lf 1603345245797105700)) (node (lf 3424633) (lf 792710504392294412) (lf 3424633) (lf 3424633))) (node (node (lf 2214846487) (lf 8634040080386325397528) (lf 2214846487) (lf 2214846487)) (node (lf 117111478853827) (lf 9150548925446248644652) (lf 117111478853827) (lf 117111478853827)) (node (lf 16174948529) (lf 8634058123372137234508) (lf 16174948529) (lf 16174948529)) (node (lf 1116978478823964700) (lf 738675005445144602) (lf 1116978478823964700) (lf 1116978478823964700)))) (node (node (node (lf 872488965) (lf 900825487650652224) (lf 111061815083046) (lf 872488965)) (node (lf 1035927981531652230) (lf 954848889621086236) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 5436465227) (lf 1116992771199893558) (lf 5436465227) (lf 5436465227)) (node (lf 3391773) (lf 720652914045222924) (lf 3391773) (lf 3391773))) (node (node (lf 1187975) (lf 1053965467167572064) (lf 1187975) (lf 1187975)) (node (lf 62125695688745) (lf 1008911876090232872) (lf 62125695688745) (lf 62125695688745)) (node (lf 14832853147) (lf 9150620990736868098106) (lf 14832853147) (lf 14832853147)) (node (lf 3490135) (lf 101164197068808) (lf 3490135) (lf 3490135))) (node (node (lf 6715326495144419672198) (lf 8633895965198249279512) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 11585104749883086422042) (lf 8486322023603420708908) (lf 11585104749883086422042) (lf 11585104749883086422042)) (node (lf 15503777959) (lf 7896161336625625464904) (lf 15503777959) (lf 15503777959)) (node (lf 123154362793995) (lf 693636810148102166) (lf 123154362793995) (lf 123154362793995))) (node (node (lf 35736342700049) (lf 8634112137980363456536) (lf 35736342700049) (lf 35736342700049)) (node (lf 127007083520195) (lf 7379535399074901999670) (lf 127007083520195) (lf 127007083520195)) (node (lf 679987) (lf 963886875201421396) (lf 679987) (lf 679987)) (node (lf 119855827861544) (lf 6125057710773940551712) (lf 119855827861544) (lf 119855827861544)))) (node (node (node (lf 1105927) (lf 918844284475113544) (lf 12349472816) (lf 1105927)) (node (lf 102815948431523) (lf 8634112140179386712092) (lf 102815948431523) (lf 102815948431523)) (node (lf 132505178579089) (lf 7896107285733515526202) (lf 132505178579089) (lf 132505178579089)) (node (lf 3457321) (lf 127554489901094) (lf 3457321) (lf 3457321))) (node (node (lf 5435957257) (lf 1080992562758418538) (lf 5435957257) (lf 5435957257)) (node (lf 132504104607889) (lf 954875276826345512) (lf 132504104607889) (lf 132504104607889)) (node (lf 15101288663) (lf 8265060184905422045248) (lf 15101288663) (lf 15101288663)) (node (lf 3424613) (lf 6124994649384040972300) (lf 3424613) (lf 3424613))) (node (node (lf 12416393353) (lf 7527136356769936703512) (lf 12416393353) (lf 12416393353)) (node (lf 1441187619047604256) (lf 7896071249239915102252) (lf 1441187619047604256) (lf 1441187619047604256)) (node (lf 13355992207350703931434) (lf 981894676641169480) (lf 13355992207350703931434) (lf 13355992207350703931434)) (node (lf 83571944226840) (lf 91269531746326) (lf 83571944226840) (lf 83571944226840))) (node (node (lf 106113677861009) (lf 1080949679992406044) (lf 106113677861009) (lf 106113677861009)) (node (lf 128106595147913) (lf 8486367065097252634678) (lf 128106595147913) (lf 128106595147913)) (node (lf 206716307161204) (lf 1117009263874310228) (lf 206716307161204) (lf 206716307161204)) (node (lf 837764098019508268) (lf 1044931881311010848) (lf 837764098019508268) (lf 837764098019508268)))) (node (node (node (lf 110511187435657) (lf 1035940073810214988) (lf 127556503666756) (lf 110511187435657)) (node (lf 1351106279510458404) (lf 1035922479140667432) (lf 1351106279510458404) (lf 1351106279510458404)) (node (lf 14698586323) (lf 9150503897146556252218) (lf 14698586323) (lf 14698586323)) (node (lf 3391803) (lf 5682227753418909384712) (lf 3391803) (lf 3391803))) (node (node (lf 5570224147) (lf 837753097467265048) (lf 5570224147) (lf 5570224147)) (node (lf 12550824083) (lf 981902372551442472) (lf 12550824083) (lf 12550824083)) (node (lf 15101304993) (lf 8634040102376557953088) (lf 15101304993) (lf 15101304993)) (node (lf 3375473) (lf 6272613637970259607564) (lf 3375473) (lf 3375473))) (node (node (lf 8043618172539877081226) (lf 7822338305145354944536) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 15235326147) (lf 7896125292435443646508) (lf 15235326147) (lf 15235326147)) (node (lf 1974507) (lf 9150620998433449492552) (lf 1974507) (lf 1974507)) (node (lf 837755301658050588) (lf 7674728322658879438870) (lf 837755301658050588) (lf 837755301658050588))) (node (node (lf 12013838499) (lf 9150404801462079504412) (lf 12013838499) (lf 12013838499)) (node (lf 99739700883462732043010058) (lf 8043699250522946633782) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 3195139) (lf 8855473100950141190230) (lf 3195139) (lf 3195139)) (node (lf 918834388870463542) (lf 7453232293481722200100) (lf 918834388870463542) (lf 918834388870463542))))) (node (node (node (node (lf 1335429) (lf 900822189384204346) (lf 7453250308979743342630) (lf 1335429)) (node (lf 56628540153895) (lf 7896107269240841109532) (lf 56628540153895) (lf 56628540153895)) (node (lf 130306155323589) (lf 981884781036519478) (lf 130306155323589) (lf 130306155323589)) (node (lf 3293455) (lf 8855473106447699329120) (lf 3293455) (lf 3293455))) (node (node (lf 112710479126669) (lf 1080981567642140758) (lf 114362497499206) (lf 112710479126669)) (node (lf 4228259887) (lf 963872580610506792) (lf 4228259887) (lf 4228259887)) (node (lf 1540295949585891398) (lf 9150566947541339553850) (lf 1540295949585891398) (lf 1540295949585891398)) (node (lf 3457357) (lf 7231862342004387381256) (lf 3457357) (lf 3457357))) (node (node (lf 1745029) (lf 774702705502683160) (lf 1745029) (lf 1745029)) (node (lf 136902151184567) (lf 136347495727144) (lf 136902151184567) (lf 136902151184567)) (node (lf 1612353544697692230) (lf 8855491103254022799424) (lf 1612353544697692230) (lf 1612353544697692230)) (node (lf 3539321) (lf 909828289194442764) (lf 3539321) (lf 3539321))) (node (node (lf 4228112407) (lf 8634058094784834912280) (lf 4228112407) (lf 4228112407)) (node (lf 954875284611965122) (lf 8855419034664868462636) (lf 954875284611965122) (lf 954875284611965122)) (node (lf 132506789224625) (lf 8634085144969901506636) (lf 132506789224625) (lf 132506789224625)) (node (lf 100064886702120) (lf 7453232287984164061210) (lf 100064886702120) (lf 100064886702120)))) (node (node (node (lf 4630618117) (lf 954868683179196480) (lf 828759099868315690) (lf 4630618117)) (node (lf 26940786663433) (lf 8634040082585348653084) (lf 26940786663433) (lf 26940786663433)) (node (lf 62128917192783) (lf 8855491097756464660534) (lf 62128917192783) (lf 62128917192783)) (node (lf 3522845) (lf 10067337238) (lf 3522845) (lf 3522845))) (node (node (lf 1433739) (lf 126453166162020) (lf 1433739) (lf 1433739)) (node (lf 35737416572945) (lf 1080969471201902632) (lf 35737416572945) (lf 35737416572945)) (node (lf 990912328639266970) (lf 7527172407557188288576) (lf 990912328639266970) (lf 990912328639266970)) (node (lf 3473755) (lf 9127313416) (lf 3473755) (lf 3473755))) (node (node (lf 7896026205551422750854) (lf 7379535382582227583000) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 12550750362) (lf 7527109346167288709164) (lf 12550750362) (lf 12550750362)) (node (lf 136904835915977) (lf 8486457146985404858440) (lf 136904835915977) (lf 136904835915977)) (node (lf 774702707851493400) (lf 6051252714582900473878) (lf 774702707851493400) (lf 774702707851493400))) (node (node (lf 87046201075363972919787536) (lf 9150638986443679940632) (lf 87046201075363972919787536) (lf 87046201075363972919787536)) (node (lf 1035937878814244998) (lf 8043618185729653817398) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 1728691) (lf 8265123246295321624660) (lf 1728691) (lf 1728691)) (node (lf 9060515880) (lf 1044925284241145888) (lf 9060515880) (lf 9060515880)))) (node (node (node (lf 581639) (lf 981894678989979720) (lf 1044942877501194288) (lf 581639)) (node (lf 129205167055019) (lf 9150638988642703196188) (lf 129205167055019) (lf 129205167055019)) (node (lf 132506252353681) (lf 8486403096093294919738) (lf 132506252353681) (lf 132506252353681)) (node (lf 3260715) (lf 11812118576) (lf 3260715) (lf 3260715))) (node (node (lf 10805715085) (lf 1117024658312331376) (lf 10805715085) (lf 10805715085)) (node (lf 1080969475564880016) (lf 112156897542184) (lf 1080969475564880016) (lf 1080969475564880016)) (node (lf 1843359) (lf 8855355995265201438784) (lf 1843359) (lf 1843359)) (node (lf 3359079) (lf 7231799293808627335180) (lf 3359079) (lf 3359079))) (node (node (lf 32437539397651) (lf 8486367048604578218008) (lf 32437539397651) (lf 32437539397651)) (node (lf 106115221553312) (lf 9150449846254446313516) (lf 106115221553312) (lf 106115221553312)) (node (lf 15772442795) (lf 9150566955237920948296) (lf 15772442795) (lf 15772442795)) (node (lf 1053925884748972056) (lf 93468555034646) (lf 1053925884748972056) (lf 1053925884748972056))) (node (node (lf 8264866511433774596240) (lf 7822194192156302082076) (lf 8264866511433774596240) (lf 8264866511433774596240)) (node (lf 128107132035209) (lf 7527172402059630149686) (lf 128107132035209) (lf 128107132035209)) (node (lf 2040040) (lf 9150639019429028773972) (lf 2040040) (lf 2040040)) (node (lf 900814492802809900) (lf 127555698163744) (lf 900814492802809900) (lf 900814492802809900)))) (node (node (node (lf 900803497552822404) (lf 963886877818667092) (lf 13960151120) (lf 900803497552822404)) (node (lf 97318390292645) (lf 864791188308672552) (lf 97318390292645) (lf 97318390292645)) (node (lf 14430134467) (lf 954865382295502906) (lf 14430134467) (lf 14430134467)) (node (lf 3522875) (lf 5903633718300100444168) (lf 3522875) (lf 3522875))) (node (node (lf 1466515) (lf 954846689523728408) (lf 1466515) (lf 1466515)) (node (lf 1515685) (lf 1053959967663112232) (lf 1515685) (lf 1515685)) (node (lf 1859683) (lf 8486484164185122619456) (lf 1859683) (lf 1859683)) (node (lf 3482023) (lf 6272631652368769122316) (lf 3482023) (lf 3482023))) (node (node (lf 1279039888305635340) (lf 8486421091800106762264) (lf 1279039888305635340) (lf 1279039888305635340)) (node (lf 14161633475) (lf 8633995055385167888428) (lf 14161633475) (lf 14161633475)) (node (lf 1925295) (lf 7896161338824648720460) (lf 1925295) (lf 1925295)) (node (lf 954848891969896476) (lf 111060741341206) (lf 954848891969896476) (lf 954848891969896476))) (node (node (lf 15235080355) (lf 8264979100320919928860) (lf 15235080355) (lf 15235080355)) (node (lf 129207314768067) (lf 8633995060882726027318) (lf 129207314768067) (lf 129207314768067)) (node (lf 3514795) (lf 9150666042126304673878) (lf 3514795) (lf 3514795)) (node (lf 981884783385329718) (lf 765702100767555620) (lf 981884783385329718) (lf 981884783385329718))))) (node (node (node (node (lf 1597575) (lf 963872584167505978) (lf 96768163708966) (lf 1597575)) (node (lf 88859811120682653817520134) (lf 8486403079600620503068) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 121509793800333) (lf 1008906378800791606) (lf 121509793800333) (lf 121509793800333)) (node (lf 3293463) (lf 1080990361923141732) (lf 3293463) (lf 3293463))) (node (node (lf 6346382602072256233604) (lf 1035947767908483083) (lf 15570960464) (lf 6346382602072256233604)) (node (lf 11879702699) (lf 1035930175722176552) (lf 11879702699) (lf 11879702699)) (node (lf 14430036119) (lf 8855446063959214129210) (lf 14430036119) (lf 14430036119)) (node (lf 3375445) (lf 828753600028393480) (lf 3375445) (lf 3375445))) (node (node (lf 30238650343447) (lf 9150359763266782461976) (lf 30238650343447) (lf 30238650343447)) (node (lf 16711622809) (lf 1080992560946429992) (lf 16711622809) (lf 16711622809)) (node (lf 128108608643271) (lf 7896125307828606435400) (lf 128108608643271) (lf 128108608643271)) (node (lf 3391869) (lf 107761535320076) (lf 3391869) (lf 3391869))) (node (node (lf 10671579287) (lf 8486511163792654336024) (lf 10671579287) (lf 10671579287)) (node (lf 954875284410613892) (lf 9150593961442522431532) (lf 954875284410613892) (lf 954875284410613892)) (node (lf 1007735) (lf 1053954470105088076) (lf 1007735) (lf 1007735)) (node (lf 112155286634503) (lf 7453250302382673575962) (lf 112155286634503) (lf 112155286634503)))) (node (node (node (lf 11074084997) (lf 105562176782400) (lf 12349423658) (lf 11074084997)) (node (lf 1333091880732508168) (lf 9150566931048665137180) (lf 1333091880732508168) (lf 1333091880732508168)) (node (lf 62128917192777) (lf 8043645209526441345082) (lf 62128917192777) (lf 62128917192777)) (node (lf 3359011) (lf 909811795379175450) (lf 3359011) (lf 3359011))) (node (node (lf 783713206245867654) (lf 136348770959460) (lf 783713206245867654) (lf 783713206245867654)) (node (lf 91880723694654925561987088) (lf 963880277192015912) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (node (lf 14832853149) (lf 8265042170506912530496) (lf 14832853149) (lf 14832853149)) (node (lf 3408225) (lf 1044943974328483848) (lf 3408225) (lf 3408225))) (node (node (lf 153933775577110) (lf 8043618169236979400728) (lf 153933775577110) (lf 153933775577110)) (node (lf 35738356211759) (lf 8264979109117012951084) (lf 35738356211759) (lf 35738356211759)) (node (lf 131957033582792) (lf 8043744296414825070664) (lf 131957033582792) (lf 131957033582792)) (node (lf 864774700399067160) (lf 6125057705276382412822) (lf 864774700399067160) (lf 864774700399067160))) (node (node (lf 123705863954589) (lf 837755296490520604) (lf 123705863954589) (lf 123705863954589)) (node (lf 1646665) (lf 8633913996089433210934) (lf 1646665) (lf 1646665)) (node (lf 958549) (lf 9150566961834990714964) (lf 958549) (lf 958549)) (node (lf 128651921014824) (lf 7453232291282698944544) (lf 128651921014824) (lf 128651921014824)))) (node (node (node (lf 1630343) (lf 1035937874518523976) (lf 111062486171696) (lf 1630343)) (node (lf 8633913991695816810634) (lf 864785690750451752) (lf 8633913991695816810634) (lf 8633913991695816810634)) (node (lf 1080987069898653840) (lf 7822338323837052616762) (lf 1080987069898653840) (lf 1080987069898653840)) (node (lf 3522861) (lf 1507451) (lf 3522861) (lf 3522861))) (node (node (lf 11879456905) (lf 8264843990133075312664) (lf 11879456905) (lf 11879456905)) (node (lf 1499315) (lf 1117004865827602472) (lf 1499315) (lf 1499315)) (node (lf 123159933796510) (lf 8265096213702441074752) (lf 123159933796510) (lf 123159933796510)) (node (lf 3506535) (lf 1044917586317459468) (lf 3506535) (lf 3506535))) (node (node (lf 102814874558611) (lf 7527172385566955733016) (lf 102814874558611) (lf 102814874558611)) (node (lf 106115221553312) (lf 8043681230626878980140) (lf 106115221553312) (lf 106115221553312)) (node (lf 16175177963) (lf 8855446071655795523656) (lf 16175177963) (lf 16175177963)) (node (lf 1116976279532273688) (lf 1044931880639922198) (lf 1116976279532273688) (lf 1116976279532273688))) (node (node (lf 8265006124671490523280) (lf 6863008536317934354460) (lf 8265006124671490523280) (lf 8265006124671490523280)) (node (lf 1044945627757707400) (lf 8265042165009354391606) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 1007723) (lf 9150566962934502342742) (lf 1007723) (lf 1007723)) (node (lf 1008900883591462956) (lf 107762877497376) (lf 1008900883591462956) (lf 1008900883591462956)))) (node (node (node (lf 221195) (lf 1035944471588290644) (lf 127556502716478) (lf 221195)) (node (lf 97318390243469) (lf 963870381587218472) (lf 97318390243469) (lf 97318390243469)) (node (lf 8043744303020015894674) (lf 9150539925943575281722) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 3473729) (lf 693629113566707720) (lf 3473729) (lf 3473729))) (node (node (lf 14161207443) (lf 83569594925080) (lf 14161207443) (lf 14161207443)) (node (lf 65424633159703) (lf 119853479051304) (lf 65424633159703) (lf 65424633159703)) (node (lf 7181492323) (lf 1008911876358930496) (lf 7181492323) (lf 7181492323)) (node (lf 3391859) (lf 1044925282898968588) (lf 3391859) (lf 3391859))) (node (node (lf 121506840682651) (lf 8043735262827291246616) (lf 121506840682651) (lf 121506840682651)) (node (lf 55531042021443) (lf 8265096202707324796972) (lf 55531042021443) (lf 55531042021443)) (node (lf 24696987728) (lf 8634031101774372962380) (lf 24696987728) (lf 24696987728)) (node (lf 85771235917852) (lf 828750302701420570) (lf 85771235917852) (lf 85771235917852))) (node (node (lf 1351717) (lf 9150422815860589019164) (lf 1351717) (lf 1351717)) (node (lf 1053962173196812426) (lf 8265096208204882935862) (lf 1053962173196812426) (lf 1053962173196812426)) (node (lf 3211529) (lf 9150593986731289870426) (lf 3211529) (lf 3211529)) (node (lf 100064887078966) (lf 792723698531827748) (lf 100064887078966) (lf 100064887078966)))))) (node (node (node (node (node (lf 548869) (lf 1053942377691824182) (lf 127555698196516) (lf 548869)) (node (lf 10773348921001831055364) (lf 864776897073512476) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 44535388872717) (lf 9150539923744552026166) (lf 44535388872717) (lf 44535388872717)) (node (lf 3195149) (lf 8855491117547673960538) (lf 3195149) (lf 3195149))) (node (node (lf 1400971) (lf 1117009264881107028) (lf 1044943978355015748) (lf 1400971)) (node (lf 1062946280693907620) (lf 1053942375476805672) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 14832804051) (lf 8855401027962940342330) (lf 14832804051) (lf 14832804051)) (node (lf 3162439) (lf 828750301493461000) (lf 3162439) (lf 3162439))) (node (node (lf 14295474323) (lf 6715389545532692463640) (lf 14295474323) (lf 14295474323)) (node (lf 101167352135830) (lf 1035951066443415592) (lf 101167352135830) (lf 101167352135830)) (node (lf 15772442787) (lf 1035933474257403968) (lf 15772442787) (lf 15772442787)) (node (lf 3252619) (lf 7453250294686092181516) (lf 3252619) (lf 3252619))) (node (node (lf 14832345229) (lf 9150539907251877609496) (lf 14832345229) (lf 14832345229)) (node (lf 55531042021381) (lf 9150539918246993887276) (lf 55531042021381) (lf 55531042021381)) (node (lf 16175177905) (lf 9150548943038434689100) (lf 16175177905) (lf 16175177905)) (node (lf 1080949681536499740) (lf 6125057707475405668378) (lf 1080949681536499740) (lf 1080949681536499740)))) (node (node (node (lf 1597587) (lf 1080966174479351866) (lf 11140579366) (lf 1597587)) (node (lf 819750800901554310) (lf 8633995046589074866204) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 8707854109071898132620) (lf 1035927976699265078) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 3522841) (lf 9150666050922397696102) (lf 3522841) (lf 3522841))) (node (node (lf 385055) (lf 123154362826848) (lf 385055) (lf 385055)) (node (lf 1433767) (lf 918839882200645672) (lf 1433767) (lf 1433767)) (node (lf 1558312547386998810) (lf 1116994970223149114) (lf 1558312547386998810) (lf 1558312547386998810)) (node (lf 3539285) (lf 828759097586614280) (lf 3539285) (lf 3539285))) (node (node (lf 84023517546408279781031942) (lf 8264961083723387158552) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 32439015923739) (lf 7822239236948668891180) (lf 32439015923739) (lf 32439015923739)) (node (lf 15504007367) (lf 8633995070778330677320) (lf 15504007367) (lf 15504007367)) (node (lf 3539325) (lf 6051225692985136201750) (lf 3539325) (lf 3539325))) (node (node (lf 35736342732825) (lf 1053925882802765848) (lf 35736342732825) (lf 35736342732825)) (node (lf 56630687883331) (lf 8855491092258906521644) (lf 56630687883331) (lf 56630687883331)) (node (lf 1007699) (lf 8855491109851092566092) (lf 1007699) (lf 1007699)) (node (lf 116557561364520) (lf 1044946174559731738) (lf 116557561364520) (lf 116557561364520)))) (node (node (node (lf 1351813) (lf 1116998269764829248) (lf 1044946175633473578) (lf 1351813)) (node (lf 90068884478223274941366282) (lf 9150593952646429409308) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 114912724066449) (lf 9150449853951027707962) (lf 114912724066449) (lf 114912724066449)) (node (lf 3227943) (lf 10738425888) (lf 3227943) (lf 3227943))) (node (node (lf 5435957261) (lf 1117019160485757030) (lf 5435957261) (lf 5435957261)) (node (lf 106114751766673) (lf 1053952271081603112) (lf 106114751766673) (lf 106114751766673)) (node (lf 14832803997) (lf 9150485886046581620800) (lf 14832803997) (lf 14832803997)) (node (lf 3539297) (lf 5682272791614206427148) (lf 3539297) (lf 3539297))) (node (node (lf 12416393367) (lf 8855274908481676066840) (lf 12416393367) (lf 12416393367)) (node (lf 35738356162593) (lf 7379562415175108132908) (lf 35738356162593) (lf 35738356162593)) (node (lf 1630370142498865226) (lf 8855401035659521736776) (lf 1630370142498865226) (lf 1630370142498865226)) (node (lf 981868290710913048) (lf 6272640665065582018582) (lf 981868290710913048) (lf 981868290710913048))) (node (node (lf 106113677893777) (lf 1008892084880736284) (lf 106113677893777) (lf 106113677893777)) (node (lf 1477224663142137864) (lf 7822284278442500816950) (lf 1477224663142137864) (lf 1477224663142137864)) (node (lf 7986798647) (lf 9150593983432754987092) (lf 7986798647) (lf 7986798647)) (node (lf 136348770959400) (lf 93469226123296) (lf 136348770959400) (lf 136348770959400)))) (node (node (node (lf 79790579942186610048679940) (lf 1117002668079775816) (lf 909834889216999492) (lf 79790579942186610048679940)) (node (lf 26941055131661) (lf 981879282806915112) (lf 26941055131661) (lf 26941055131661)) (node (lf 5704933395) (lf 8486421110491804434490) (lf 5704933395) (lf 5704933395)) (node (lf 3424567) (lf 13556949066) (lf 3424567) (lf 3424567))) (node (node (lf 7674638256168252833928) (lf 9150287705672744402968) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 12282388643) (lf 1053958868151468072) (lf 12282388643) (lf 12282388643)) (node (lf 193520556703776) (lf 9150539929242110165056) (lf 193520556703776) (lf 193520556703776)) (node (lf 3457387) (lf 828747003226963980) (lf 3457387) (lf 3457387))) (node (node (lf 8043492070650799079562) (lf 8633977029991542095896) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 13356277955) (lf 8855337969871575646252) (lf 13356277955) (lf 13356277955)) (node (lf 15906480301) (lf 1117002666804543560) (lf 15906480301) (lf 15906480301)) (node (lf 774704907143184412) (lf 127555698081814) (lf 774704907143184412) (lf 774704907143184412))) (node (node (lf 87650737709102135901454371) (lf 819740900799725596) (lf 87650737709102135901454371) (lf 87650737709102135901454371)) (node (lf 58829174317131) (lf 9150485880549023481910) (lf 58829174317131) (lf 58829174317131)) (node (lf 1933532) (lf 1080981565830103126) (lf 1933532) (lf 1933532)) (node (lf 864791193073483830) (lf 6272640672762163413028) (lf 864791193073483830) (lf 864791193073483830))))) (node (node (node (node (lf 1106053) (lf 1116992772475125814) (lf 1044949473765752868) (lf 1106053)) (node (lf 1368103) (lf 9150449837458353291292) (lf 1368103) (lf 1368103)) (node (lf 130306155323595) (lf 8855401025763917086774) (lf 130306155323595) (lf 130306155323595)) (node (lf 3162383) (lf 1053965465221365856) (lf 3162383) (lf 3162383))) (node (node (lf 80999653353768227677749252) (lf 1035945571099918422) (lf 1044949475913236548) (lf 80999653353768227677749252)) (node (lf 1433647) (lf 900822184887795752) (lf 1433647) (lf 1433647)) (node (lf 1761367) (lf 8486484160886587736122) (lf 1761367) (lf 1761367)) (node (lf 3408201) (lf 6272631650169745866760) (lf 3408201) (lf 3408201))) (node (node (lf 1745049) (lf 7527046284777389129752) (lf 1745049) (lf 1745049)) (node (lf 12953526455) (lf 126450683117608) (lf 12953526455) (lf 12953526455)) (node (lf 13134604253569890156580) (lf 8634112159970596012096) (lf 13134604253569890156580) (lf 13134604253569890156580)) (node (lf 3449251) (lf 96766418878476) (lf 3449251) (lf 3449251))) (node (node (lf 4228128799) (lf 9150548914451132366872) (lf 4228128799) (lf 4228128799)) (node (lf 117111747289283) (lf 8265123224305089069100) (lf 117111747289283) (lf 117111747289283)) (node (lf 132507057856721) (lf 9150566957436944203852) (lf 132507057856721) (lf 132507057856721)) (node (lf 94567060045864) (lf 90170288537626) (lf 94567060045864) (lf 94567060045864)))) (node (node (node (lf 2483101701) (lf 918839882200645639) (lf 114360350015526) (lf 2483101701)) (node (lf 8486322024707295297670) (lf 8634031075386093895708) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 5436465223) (lf 8634112154473037873206) (lf 5436465223) (lf 5436465223)) (node (lf 3440925) (lf 720652914447876108) (lf 3440925) (lf 3440925))) (node (node (lf 1302673) (lf 1080987064931844192) (lf 1302673) (lf 1302673)) (node (lf 35737416605737) (lf 105559827677224) (lf 35737416605737) (lf 35737416605737)) (node (lf 14698569883) (lf 8855491099955487916090) (lf 14698569883) (lf 14698569883)) (node (lf 3359067) (lf 909828288926007304) (lf 3359067) (lf 3359067))) (node (node (lf 7895918115861830975622) (lf 8855256894083166552088) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 102816351084699) (lf 8633895976193365557292) (lf 102816351084699) (lf 102816351084699)) (node (lf 1044962122311188646) (lf 8043735289215570313288) (lf 1044962122311188646) (lf 1044962122311188646)) (node (lf 136348502523915) (lf 7453178242589612261398) (lf 136348502523915) (lf 136348502523915))) (node (node (lf 53328528744465) (lf 8855473066865280729112) (lf 53328528744465) (lf 53328528744465)) (node (lf 127008023060679) (lf 7527109351664846848054) (lf 127008023060679) (lf 127008023060679)) (node (lf 111830139851395718072385586) (lf 8634040113371674230868) (lf 111830139851395718072385586) (lf 111830139851395718072385586)) (node (lf 119856096297000) (lf 6272631663363885400096) (lf 119856096297000) (lf 119856096297000)))) (node (node (node (lf 73735) (lf 954873081225707592) (lf 127555698294832) (lf 73735)) (node (lf 129204227498147) (lf 8855473069064303984668) (lf 129204227498147) (lf 129204227498147)) (node (lf 132506252353737) (lf 8043681238323460374586) (lf 132506252353737) (lf 132506252353737)) (node (lf 3522857) (lf 101166881873968) (lf 3522857) (lf 3522857))) (node (node (lf 3288604689) (lf 1117021359509012586) (lf 3288604689) (lf 3288604689)) (node (lf 864788446912544912) (lf 963882476215304232) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 1843419) (lf 918839883811356736) (lf 1843419) (lf 1843419)) (node (lf 3457381) (lf 6272568601973985820684) (lf 3457381) (lf 3457381))) (node (node (lf 101715631349897) (lf 7822284261949826400280) (lf 101715631349897) (lf 101715631349897)) (node (lf 1441187619047604256) (lf 864785693166534700) (lf 1441187619047604256) (lf 1441187619047604256)) (node (lf 15906726115) (lf 8486484168583169130568) (lf 15906726115) (lf 15906726115)) (node (lf 83572212662296) (lf 1044926383081701398) (lf 83572212662296) (lf 83572212662296))) (node (node (lf 123708011454617) (lf 1116978477548240924) (lf 123708011454617) (lf 123708011454617)) (node (lf 128107132035269) (lf 8633941017687197483062) (lf 128107132035269) (lf 128107132035269)) (node (lf 206716307161204) (lf 8855473099850629562452) (lf 206716307161204) (lf 206716307161204)) (node (lf 864785695515344940) (lf 101165807681568) (lf 864785695515344940) (lf 864785695515344940)))) (node (node (node (lf 684626317392527492) (lf 1080976070084001868) (lf 13289062470) (lf 684626317392527492)) (node (lf 1351106279510458380) (lf 1053936877918584872) (lf 1351106279510458380) (lf 1351106279510458380)) (node (lf 14295916739) (lf 7896161328929044070458) (lf 14295916739) (lf 14295916739)) (node (lf 3440955) (lf 5903588682303826657288) (lf 3440955) (lf 3440955))) (node (node (lf 5570256915) (lf 864774695634141208) (lf 5570256915) (lf 5570256915)) (node (lf 12416606373) (lf 1008923970718318632) (lf 12416606373) (lf 12416606373)) (node (lf 15101206689) (lf 9150548936441364922432) (lf 15101206689) (lf 15101206689)) (node (lf 3408241) (lf 828750301761896460) (lf 3408241) (lf 3408241))) (node (node (lf 1286173) (lf 8043699234030272217112) (lf 1286173) (lf 1286173)) (node (lf 13624729795) (lf 8043699245025388494892) (lf 13624729795) (lf 13624729795)) (node (lf 1974503) (lf 8855491107652069310536) (lf 1974503) (lf 1974503)) (node (lf 837755301926486044) (lf 107762206408726) (lf 837755301926486044) (lf 837755301926486044))) (node (node (lf 15235063971) (lf 7379535384781250838556) (lf 15235063971) (lf 15235063971)) (node (lf 120410282221763) (lf 8265060179407863906358) (lf 120410282221763) (lf 120410282221763)) (node (lf 3260675) (lf 9150621006130030886998) (lf 3260675) (lf 3260675)) (node (lf 954863185621057590) (lf 91270471270436) (lf 954863185621057590) (lf 954863185621057590))))) (node (node (node (node (lf 1597573) (lf 918836587893719098) (lf 1044928583178731558) (lf 1597573)) (node (lf 56628540137507) (lf 8043681221830785957916) (lf 56628540137507) (lf 56628540137507)) (node (lf 114912724033677) (lf 8634058111277509328950) (lf 114912724033677) (lf 114912724033677)) (node (lf 3162391) (lf 9150621011627589025888) (lf 3162391) (lf 3162391))) (node (node (lf 112711552868493) (lf 1117010364392734806) (lf 1044949476047454278) (lf 112711552868493)) (node (lf 3154468903) (lf 981886979388424232) (lf 3154468903) (lf 3154468903)) (node (lf 1540295949585891350) (lf 1008908577824047162) (lf 1540295949585891350) (lf 1540295949585891350)) (node (lf 3490125) (lf 90169080578056) (lf 3490125) (lf 3490125))) (node (node (lf 954848893111255172) (lf 8486276976612030644248) (lf 954848893111255172) (lf 954848893111255172)) (node (lf 136901614297241) (lf 1053968763756265512) (lf 136901614297241) (lf 136901614297241)) (node (lf 1612353544697692198) (lf 9150639008433912496192) (lf 1612353544697692198) (lf 1612353544697692198)) (node (lf 3187075) (lf 936849886958714892) (lf 3187075) (lf 3187075))) (node (node (lf 10805829787) (lf 8855419023669752184856) (lf 10805829787) (lf 10805829787)) (node (lf 7822338331541218279556) (lf 9150566939844758159404) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 1085497268139327664) (lf 8855446073854818779212) (lf 1085497268139327664) (lf 1085497268139327664)) (node (lf 102263909990440) (lf 91269800181786) (lf 102263909990440) (lf 102263909990440)))) (node (node (node (lf 4630814725) (lf 963875882433953856) (lf 792726997066711082) (lf 4630814725)) (node (lf 26940786647049) (lf 8855401011470265925660) (lf 26940786647049) (lf 26940786647049)) (node (lf 53331750395977) (lf 9150639002936354357302) (lf 53331750395977) (lf 53331750395977)) (node (lf 3211553) (lf 747682208390889498) (lf 3211553) (lf 3211553))) (node (node (lf 1302663) (lf 131950455947364) (lf 1302663) (lf 1302663)) (node (lf 62126769446953) (lf 1116998268757737512) (lf 62126769446953) (lf 62126769446953)) (node (lf 15101305051) (lf 7822320312737077985344) (lf 15101305051) (lf 15101305051)) (node (lf 3490139) (lf 107761266884616) (lf 3490139) (lf 3490139))) (node (node (lf 1253401) (lf 7527109335172172431384) (lf 1253401) (lf 1253401)) (node (lf 102816283967642) (lf 7822257251347178405932) (lf 102816283967642) (lf 102816283967642)) (node (lf 136905372803273) (lf 8634031099575349706824) (lf 136905372803273) (lf 136905372803273)) (node (lf 819738704125280280) (lf 6125039690877872898070) (lf 819738704125280280) (lf 819738704125280280))) (node (node (lf 87046201075363972785569808) (lf 9150666008041444212760) (lf 87046201075363972785569808) (lf 87046201075363972785569808)) (node (lf 8486466154191170060422) (lf 8264979114614571089974) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 15168323762) (lf 981901273710936148) (lf 15168323762) (lf 15168323762)) (node (lf 9328951336) (lf 6272640670563140157472) (lf 9328951336) (lf 9328951336)))) (node (node (node (lf 1122439) (lf 1008916276754251848) (lf 108863462883376) (lf 1122439)) (node (lf 129205167022243) (lf 9150666010240467468316) (lf 129205167022243) (lf 129205167022243)) (node (lf 1080987069898653896) (lf 8633977048683239768122) (lf 1080987069898653896) (lf 1080987069898653896)) (node (lf 3309867) (lf 11812167728) (lf 3309867) (lf 3309867))) (node (node (lf 11879456909) (lf 702645107438092312) (lf 11879456909) (lf 11879456909)) (node (lf 1080969475564863632) (lf 1035940071326973992) (lf 1080969475564863632) (lf 1080969475564863632)) (node (lf 1794263) (lf 9150503900445091135552) (lf 1794263) (lf 1794263)) (node (lf 3408231) (lf 7453160222693544607756) (lf 3408231) (lf 3408231))) (node (node (lf 50031738724379) (lf 8633941001194523066392) (lf 50031738724379) (lf 50031738724379)) (node (lf 12953518256) (lf 7527172396562072010796) (lf 12953518256) (lf 12953518256)) (node (lf 15772246187) (lf 1008916274405441608) (lf 15772246187) (lf 15772246187)) (node (lf 1053925885017407512) (lf 1044928582104989718) (lf 1053925885017407512) (lf 1053925885017407512))) (node (node (lf 8265006124671624773784) (lf 8264916049926136627228) (lf 8265006124671624773784) (lf 8265006124671624773784)) (node (lf 1044949476249747652) (lf 7822320307239519846454) (lf 1044949476249747652) (lf 1044949476249747652)) (node (lf 16712007864) (lf 9150666041026793046100) (lf 16712007864) (lf 16712007864)) (node (lf 954857688331354156) (lf 10737926176) (lf 954857688331354156) (lf 954857688331354156)))) (node (node (node (lf 900803498022609030) (lf 1008922873824018516) (lf 127557308973136) (lf 900803498022609030)) (node (lf 130304007577771) (lf 900819985864507432) (lf 130304007577771) (lf 130304007577771)) (node (lf 14430134419) (lf 8486457139288823463994) (lf 14430134419) (lf 14430134419)) (node (lf 3375425) (lf 82472499068936) (lf 3375425) (lf 3375425))) (node (node (lf 1728659) (lf 963853888912687128) (lf 1728659) (lf 1728659)) (node (lf 12349489316) (lf 1080981565829988392) (lf 12349489316) (lf 12349489316)) (node (lf 6913040483) (lf 8634058116775067467840) (lf 6913040483) (lf 6913040483)) (node (lf 3506545) (lf 828752500785184780) (lf 3506545) (lf 3506545))) (node (node (lf 156132597514252) (lf 8633995044390051610648) (lf 156132597514252) (lf 156132597514252)) (node (lf 15235375299) (lf 9150503889449974857772) (lf 15235375299) (lf 15235375299)) (node (lf 1892527) (lf 8265096220299510841420) (lf 1892527) (lf 1892527)) (node (lf 963856091224653852) (lf 114359276273686) (lf 963856091224653852) (lf 963856091224653852))) (node (node (lf 12013887651) (lf 837755299309240348) (lf 12013887651) (lf 12013887651)) (node (lf 981896882577490058) (lf 8855355989767643299894) (lf 981896882577490058) (lf 981896882577490058)) (node (lf 3547567) (lf 1008926170010091610) (lf 3547567) (lf 3547567)) (node (lf 981884783653765174) (lf 93469494558756) (lf 981884783653765174) (lf 981884783653765174))))) (node (node (node (node (lf 1204363) (lf 981886982677020730) (lf 1044931881713664038) (lf 1204363)) (node (lf 88859811120685952352403462) (lf 8633977032190565351452) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 130305886822541) (lf 8486511180285328752694) (lf 130305886822541) (lf 130305886822541)) (node (lf 3408153) (lf 1117019159478976612) (lf 3408153) (lf 3408153))) (node (node (lf 7526974222789667537028) (lf 1053962168901124186) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 11879702695) (lf 1053944574500093992) (lf 11879702695) (lf 11879702695)) (node (lf 118211594469526) (lf 9150593969139103825978) (lf 118211594469526) (lf 118211594469526)) (node (lf 3391829) (lf 7305658325498614562824) (lf 3391829) (lf 3391829))) (node (node (lf 47830836387863) (lf 6863008534118911098904) (lf 47830836387863) (lf 47830836387863)) (node (lf 136902151184537) (lf 1117021358502264872) (lf 136902151184537) (lf 136902151184537)) (node (lf 128108608643239) (lf 8043699260418551283784) (lf 128108608643239) (lf 128108608643239)) (node (lf 3416479) (lf 108861046964236) (lf 3416479) (lf 3416479))) (node (node (lf 1302683) (lf 8634085116382599184408) (lf 1302683) (lf 1302683)) (node (lf 954875284611965060) (lf 1053936877919043628) (lf 954875284611965060) (lf 954875284611965060)) (node (lf 974947) (lf 1080976068271964236) (lf 974947) (lf 974947)) (node (lf 112159246352424) (lf 96767358402586) (lf 112159246352424) (lf 112159246352424)))) (node (node (node (lf 13221568645) (lf 1035933476472012864) (lf 11409014826) (lf 13221568645)) (node (lf 1333091880732491784) (lf 1008892085149630492) (lf 1333091880732491784) (lf 1333091880732491784)) (node (lf 62128917192721) (lf 8265006138411358617658) (lf 62128917192721) (lf 62128917192721)) (node (lf 3195173) (lf 747685507328426016) (lf 3195173) (lf 3195173))) (node (node (lf 1187857) (lf 1053968763756265483) (lf 1187857) (lf 1187857)) (node (lf 91882494582086001678942224) (lf 981894675969933352) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (node (lf 15101305045) (lf 900825485301841984) (lf 15101305045) (lf 15101305045)) (node (lf 3440993) (lf 111059801817096) (lf 3440993) (lf 3440993))) (node (node (lf 153933305790472) (lf 8264979098121896673304) (lf 153933305790472) (lf 153933305790472)) (node (lf 35738356211743) (lf 837764095402262572) (lf 35738356211743) (lf 35738356211743)) (node (lf 136355080093896) (lf 8265105225299742343240) (lf 136355080093896) (lf 136355080093896)) (node (lf 900803497418096664) (lf 6272631657866327261206) (lf 900803497418096664) (lf 900803497418096664))) (node (node (lf 106113677910169) (lf 864776894657396764) (lf 106113677910169) (lf 106113677910169)) (node (lf 44535120453701) (lf 8855274924974350483510) (lf 44535120453701) (lf 44535120453701)) (node (lf 8121147495) (lf 1008922871475208276) (lf 8121147495) (lf 8121147495)) (node (lf 128652189450280) (lf 7674593220167616217120) (lf 128652189450280) (lf 128652189450280)))) (node (node (node (lf 1122313) (lf 1053952273028038728) (lf 114361021104176) (lf 1122313)) (node (lf 8633913990596238000266) (lf 900814488306286632) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 1080987069898621072) (lf 7896125300132025040954) (lf 1080987069898621072) (lf 1080987069898621072)) (node (lf 3211569) (lf 15570763893) (lf 3211569) (lf 3211569))) (node (node (lf 14026940553) (lf 702645111464624152) (lf 14026940553) (lf 14026940553)) (node (lf 1532083) (lf 963886874261880872) (lf 1532083) (lf 1532083)) (node (lf 1843297) (lf 954868680830386240) (lf 1843297) (lf 1843297)) (node (lf 3539303) (lf 6051225687487578062860) (lf 3539303) (lf 3539303))) (node (node (lf 120407060603027) (lf 7822320290746845429784) (lf 120407060603027) (lf 120407060603027)) (node (lf 4765294659) (lf 8265042159511796252716) (lf 4765294659) (lf 4765294659)) (node (lf 15906726093) (lf 9150593976835685220424) (lf 15906726093) (lf 15906726093)) (node (lf 1116976279800709144) (lf 101165136592918) (lf 1116976279800709144) (lf 1116976279800709144))) (node (node (lf 1335331) (lf 7084369465202851627036) (lf 1335331) (lf 1335331)) (node (lf 1044949476249747592) (lf 900819987743703094) (lf 1044949476249747592) (lf 1044949476249747592)) (node (lf 1007707) (lf 8486511197877514797142) (lf 1007707) (lf 1007707)) (node (lf 1035922479140667403) (lf 108862389141536) (lf 1035922479140667403) (lf 1035922479140667403)))) (node (node (node (lf 352267) (lf 1035944469373550603) (lf 13288128574) (lf 352267)) (node (lf 130304007577765) (lf 981884780365135912) (lf 130304007577765) (lf 130304007577765)) (node (lf 1744981) (lf 8043744288718243676218) (lf 1744981) (lf 1744981)) (node (lf 3506497) (lf 84671522357256) (lf 3506497) (lf 3506497))) (node (node (lf 12013756563) (lf 1035911484024356888) (lf 12013756563) (lf 12013756563)) (node (lf 11437512784544503578662) (lf 1053962166686400552) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 15772475619) (lf 8486511185782886891584) (lf 15772475619) (lf 15772475619)) (node (lf 3424627) (lf 6494001588452941152268) (lf 3424627) (lf 3424627))) (node (node (lf 10537361549) (lf 8265096191712208519192) (lf 10537361549) (lf 10537361549)) (node (lf 46734412161093) (lf 954857685714108460) (lf 46734412161093) (lf 46734412161093)) (node (lf 24696987696) (lf 8855392030659290234956) (lf 24696987696) (lf 24696987696)) (node (lf 1035913685262712860) (lf 720660606935629850) (lf 1035913685262712860) (lf 1035913685262712860))) (node (node (lf 55528088969251) (lf 7379562406379015110684) (lf 55528088969251) (lf 55528088969251)) (node (lf 1679437) (lf 954863183272247350) (lf 1679437) (lf 1679437)) (node (lf 3227913) (lf 1053962166686482522) (lf 3227913) (lf 3227913)) (node (lf 1035927978913873974) (lf 96768029491236) (lf 1035927978913873974) (lf 1035927978913873974)))))) (node (node (node (node (node (lf 286739) (lf 1080963975187660854) (lf 11006361636) (lf 286739)) (node (lf 11611185315) (lf 8486367050803601473564) (lf 11611185315) (lf 11611185315)) (node (lf 1495239061920104516) (lf 963870382527004726) (lf 1495239061920104516) (lf 1495239061920104516)) (node (lf 3244301) (lf 9150639022727563657306) (lf 3244301) (lf 3244301))) (node (node (lf 1663115) (lf 1117009265149542484) (lf 7674755369545411149892) (lf 1663115)) (node (lf 1062946280693907596) (lf 1080963973643681832) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 14295916741) (lf 9150548933142830039098) (lf 14295916741) (lf 14295916741)) (node (lf 3211591) (lf 7674566185375712411656) (lf 3211591) (lf 3211591))) (node (node (lf 1745043) (lf 6862963498122637312024) (lf 1745043) (lf 1745043)) (node (lf 828762948696850582) (lf 1053965465221333032) (lf 828762948696850582) (lf 828762948696850582)) (node (lf 1053968771877191842) (lf 1053947873035321408) (lf 1053968771877191842) (lf 1053968771877191842)) (node (lf 3375481) (lf 93467883945996) (lf 3375481) (lf 3375481))) (node (node (lf 990879889489084556) (lf 8265105198911463276568) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 97926090784102505085681668) (lf 963864884968865836) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 16175145169) (lf 8265123241897275113548) (lf 16175145169) (lf 16175145169)) (node (lf 1080949681804935196) (lf 6272631660065350516762) (lf 1080949681804935196) (lf 1080949681804935196)))) (node (node (node (lf 1597603) (lf 1116994971229945914) (lf 107763280150566) (lf 1597603)) (node (lf 1035923583015338118) (lf 9150503880653881835548) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 8707854107422429315212) (lf 1053942375477182518) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 3277083) (lf 9150666053121420951658) (lf 3277083) (lf 3277083))) (node (node (lf 81605370723245044590002182) (lf 1035951068658057312) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 1450033) (lf 954868679756480552) (lf 1450033) (lf 1450033)) (node (lf 12765696388194831515674) (lf 8634112156672061128762) (lf 12765696388194831515674) (lf 12765696388194831515674)) (node (lf 3359063) (lf 96766150443016) (lf 3359063) (lf 3359063))) (node (node (lf 118209782161559) (lf 819738701776470040) (lf 118209782161559) (lf 118209782161559)) (node (lf 11585104751532957909034) (lf 7896026213243641315372) (lf 11585104751532957909034) (lf 11585104751532957909034)) (node (lf 15504007335) (lf 8855355999663247949896) (lf 15504007335) (lf 15504007335)) (node (lf 3383707) (lf 6125012669280108625942) (lf 3383707) (lf 3383707))) (node (node (lf 53328528777241) (lf 1080947480969642008) (lf 53328528777241) (lf 53328528777241)) (node (lf 98530627489893313900199942) (lf 9150638997438796218412) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 811091) (lf 9150639015030982262860) (lf 811091) (lf 811091)) (node (lf 117656804573224) (lf 1044949473094664218) (lf 117656804573224) (lf 117656804573224)))) (node (node (node (lf 1613957) (lf 1116998270033264704) (lf 15570649130) (lf 1613957)) (node (lf 96218878664867) (lf 1053928081826021404) (lf 96218878664867) (lf 96218878664867)) (node (lf 132506252353741) (lf 7527172404258653405242) (lf 132506252353741) (lf 132506252353741)) (node (lf 3309863) (lf 792723702625468452) (lf 3309863) (lf 3309863))) (node (node (lf 2214731785) (lf 1117019160754192486) (lf 2214731785) (lf 2214731785)) (node (lf 132504104607917) (lf 1080973869248479272) (lf 132504104607917) (lf 132504104607917)) (node (lf 14832738461) (lf 7822338327135587500096) (lf 14832738461) (lf 14832738461)) (node (lf 3375461) (lf 5903633720499123699724) (lf 3375461) (lf 3375461))) (node (node (lf 10805780617) (lf 9150422813661565763608) (lf 10805780617) (lf 10805780617)) (node (lf 175926223028272) (lf 7527136367765052981292) (lf 175926223028272) (lf 175926223028272)) (node (lf 1630370142498865194) (lf 9150548940839411433544) (lf 1630370142498865194) (lf 1630370142498865194)) (node (lf 1008889888475185176) (lf 6494001593950499291158) (lf 1008889888475185176) (lf 1008889888475185176))) (node (node (lf 123705863938193) (lf 85768618180636) (lf 123705863938193) (lf 123705863938193)) (node (lf 128106595147973) (lf 8265006136212335362102) (lf 128106595147973) (lf 128106595147973)) (node (lf 7986667575) (lf 1053958868151599188) (lf 7986667575) (lf 7986667575)) (node (lf 819749699241558060) (lf 828759099197227040) (lf 819749699241558060) (lf 819749699241558060)))) (node (node (node (lf 79791760533807327459983364) (lf 1035940073541779532) (lf 936856486981271620) (lf 79791760533807327459983364)) (node (lf 24741897609229) (lf 1008900880973791272) (lf 24741897609229) (lf 24741897609229)) (node (lf 6107619411) (lf 8633995063081749282874) (lf 6107619411) (lf 6107619411)) (node (lf 3522871) (lf 13959651408) (lf 3522871) (lf 3522871))) (node (node (lf 1204243) (lf 774702701744554008) (lf 1204243) (lf 1204243)) (node (lf 12282388627) (lf 1080980466318344232) (lf 12282388627) (lf 12282388627)) (node (lf 193520556703776) (lf 8043744292016778559552) (lf 193520556703776) (lf 193520556703776)) (node (lf 3506539) (lf 693631312589963276) (lf 3506539) (lf 3506539))) (node (node (lf 8043618172539944263818) (lf 8855337958876459368472) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 13624713411) (lf 9150485875051465343020) (lf 13624713411) (lf 13624713411)) (node (lf 1080994218401956012) (lf 8634112164368642523208) (lf 1080994218401956012) (lf 1080994218401956012)) (node (lf 819740903148535836) (lf 10066837526) (lf 819740903148535836) (lf 819740903148535836))) (node (node (lf 11208532131) (lf 8633895967397272535068) (lf 11208532131) (lf 11208532131)) (node (lf 58829040083011) (lf 7822338321638029361206) (lf 58829040083011) (lf 58829040083011)) (node (lf 3162371) (lf 1117010363385938006) (lf 3162371) (lf 3162371)) (node (lf 900819990092513334) (lf 828753601907441700) (lf 900819990092513334) (lf 900819990092513334))))) (node (node (node (node (lf 1138821) (lf 864793392096739386) (lf 15570599972) (lf 1138821)) (node (lf 30239321546787) (lf 7527172387765978988572) (lf 30239321546787) (lf 30239321546787)) (node (lf 130305886871749) (lf 9150548930943806783542) (lf 130305886871749) (lf 130305886871749)) (node (lf 3211535) (lf 1080987063388242016) (lf 3211535) (lf 3211535))) (node (node (lf 81000834017446539126980612) (lf 1053959969609433174) (lf 15570862148) (lf 81000834017446539126980612)) (node (lf 3288719403) (lf 918836583665713192) (lf 3288719403) (lf 3288719403)) (node (lf 47834326425623) (lf 8634058113476532584506) (lf 47834326425623) (lf 47834326425623)) (node (lf 3244363) (lf 6493992579054663139336) (lf 3244363) (lf 3244363))) (node (node (lf 1286277) (lf 7822194189957278826520) (lf 1286277) (lf 1286277)) (node (lf 12416639129) (lf 128649974808616) (lf 12416639129) (lf 12416639129)) (node (lf 1603345245796859940) (lf 8855473088855513284672) (lf 1603345245796859940) (lf 1603345245796859940)) (node (lf 3473785) (lf 1044931879968833548) (lf 3473785) (lf 3473785))) (node (node (lf 2080595991) (lf 8265123213309972791320) (lf 2080595991) (lf 2080595991)) (node (lf 117111747322053) (lf 981879283478380588) (lf 117111747322053) (lf 117111747322053)) (node (lf 132507057856689) (lf 1008918473428697164) (lf 132507057856689) (lf 132507057856689)) (node (lf 94567328481320) (lf 6272640667264605274138) (lf 94567328481320) (lf 94567328481320)))) (node (node (node (lf 4630585349) (lf 918839886160166976) (lf 1044949473899970598) (lf 4630585349)) (node (lf 26940786663461) (lf 9150539909450900865052) (lf 26940786663461) (lf 26940786663461)) (node (lf 5302214727) (lf 8855473083357955145782) (lf 5302214727) (lf 5302214727)) (node (lf 3473693) (lf 127552745070604) (lf 3473693) (lf 3473693))) (node (node (lf 1433745) (lf 1117015861950873696) (lf 1433745) (lf 1433745)) (node (lf 62125695672361) (lf 1035933474257109032) (lf 62125695672361) (lf 62125695672361)) (node (lf 14698504347) (lf 9150639005135377612858) (lf 14698504347) (lf 14698504347)) (node (lf 3391835) (lf 12349145096) (lf 3391835) (lf 3391835))) (node (node (lf 7896026202252887867526) (lf 9150404799263056248856) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 12550815914) (lf 9150404810258172526636) (lf 12550815914) (lf 12550815914)) (node (lf 136905372803303) (lf 8265096218100487585864) (lf 136905372803303) (lf 136905372803303)) (node (lf 83571943735320) (lf 84672461881366) (lf 83571943735320) (lf 83571943735320))) (node (node (lf 53330676293657) (lf 9150620972045170425880) (lf 53330676293657) (lf 53330676293657)) (node (lf 127008023044291) (lf 7822257256844736544822) (lf 127008023044291) (lf 127008023044291)) (node (lf 1859795) (lf 8855401042256591503444) (lf 1859795) (lf 1859795)) (node (lf 123154362794024) (lf 6493992592248802672672) (lf 123154362794024) (lf 123154362794024)))) (node (node (node (lf 188423) (lf 954873081494143048) (lf 11811668016) (lf 188423)) (node (lf 129205167038635) (lf 9150620974244193681436) (lf 129205167038635) (lf 129205167038635)) (node (lf 123709085524113) (lf 8265042167208377647162) (lf 123709085524113) (lf 123709085524113)) (node (lf 3195179) (lf 101166881923120) (lf 3195179) (lf 3195179))) (node (node (lf 5436219409) (lf 1117021359777448042) (lf 5436219409) (lf 5436219409)) (node (lf 1080969475564880044) (lf 981896874993221672) (lf 1080969475564880044) (lf 1080969475564880044)) (node (lf 1843415) (lf 8486421113790339317824) (lf 1843415) (lf 1843415)) (node (lf 3506533) (lf 6493929530858903093260) (lf 3506533) (lf 3506533))) (node (node (lf 828750302635278472) (lf 8265006119719660945432) (lf 828750302635278472) (lf 828750302635278472)) (node (lf 175926222913568) (lf 8486367059599694495788) (lf 175926222913568) (lf 175926222913568)) (node (lf 15906726059) (lf 8634058121173113978952) (lf 15906726059) (lf 15906726059)) (node (lf 1035911486239457304) (lf 6494019608349008805910) (lf 1035911486239457304) (lf 1035911486239457304))) (node (node (lf 123708011454609) (lf 7379472334386467536924) (lf 123708011454609) (lf 123708011454609)) (node (lf 114912455598217) (lf 8855301946572114755638) (lf 114912455598217) (lf 114912455598217)) (node (lf 206716307161204) (lf 9150621005030519259220) (lf 206716307161204) (lf 206716307161204)) (node (lf 864785695783780396) (lf 909828290536620064) (lf 864785695783780396) (lf 864785695783780396)))) (node (node (node (lf 7379382255801213173892) (lf 1117004866834595916) (lf 936859785516154954) (lf 7379382255801213173892)) (node (lf 1351104630041640972) (lf 1116987273641295912) (lf 1351104630041640972) (lf 1351104630041640972)) (node (lf 14295916691) (lf 8043735281518988918842) (lf 14295916691) (lf 14295916691)) (node (lf 3473723) (lf 76974940848136) (lf 3473723) (lf 3473723))) (node (node (lf 1237139) (lf 900803493189976088) (lf 1237139) (lf 1237139)) (node (lf 1515699) (lf 117654455762984) (lf 1515699) (lf 1515699)) (node (lf 123709890896033) (lf 8265123235300205346880) (lf 123709890896033) (lf 123709890896033)) (node (lf 3441009) (lf 7674566187574735667212) (lf 3441009) (lf 3441009))) (node (node (lf 18143888236557) (lf 8265060162915189489688) (lf 18143888236557) (lf 18143888236557)) (node (lf 14161600707) (lf 8265060173910305767468) (lf 14161600707) (lf 14161600707)) (node (lf 1974447) (lf 9150639012831959007304) (lf 1974447) (lf 1974447)) (node (lf 900805696441352220) (lf 108861718052886) (lf 900805696441352220) (lf 900805696441352220))) (node (node (lf 11476983971) (lf 7822257242551085383708) (lf 11476983971) (lf 11476983971)) (node (lf 129206375243971) (lf 918834386253217846) (lf 129206375243971) (lf 129206375243971)) (node (lf 3318163) (lf 8855491115348650704982) (lf 3318163) (lf 3318163)) (node (lf 954863185889493046) (lf 1044926384021225508) (lf 954863185889493046) (lf 954863185889493046))))) (node (node (node (node (lf 1204359) (lf 954865384912748602) (lf 828759099599880230) (lf 1204359)) (node (lf 88858040197222780681601030) (lf 8265042150715703230492) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 121510062301325) (lf 8855419040162426601526) (lf 121510062301325) (lf 121510062301325)) (node (lf 3227927) (lf 9150639026026098540640) (lf 3227927) (lf 3227927))) (node (node (lf 112711552835717) (lf 1117010364661170262) (lf 15570878534) (lf 112711552835717)) (node (lf 4228243499) (lf 1008908577555300392) (lf 4228243499) (lf 4228243499)) (node (lf 14430134471) (lf 8486511182484352008250) (lf 14430134471) (lf 14430134471)) (node (lf 3539277) (lf 1044925282630533128) (lf 3539277) (lf 3539277))) (node (node (lf 1237015) (lf 8633850929201975492632) (lf 1237015) (lf 1237015)) (node (lf 12953526425) (lf 1080990361923141672) (lf 12953526425) (lf 12953526425)) (node (lf 13208400238163494748198) (lf 9150666030031676768320) (lf 13208400238163494748198) (lf 13208400238163494748198)) (node (lf 3219847) (lf 12349177868) (lf 3219847) (lf 3219847))) (node (node (lf 10805829783) (lf 9150566928849641881624) (lf 10805829783) (lf 10805829783)) (node (lf 918844288368394372) (lf 1008900881242652716) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 958563) (lf 9150593979034708475980) (lf 958563) (lf 958563)) (node (lf 105562176487464) (lf 1044926383350136858) (lf 105562176487464) (lf 105562176487464)))) (node (node (node (lf 9463472261) (lf 981890280943468608) (lf 96768432144426) (lf 9463472261)) (node (lf 1333091880732508196) (lf 9150548916650155622428) (lf 1333091880732508196) (lf 1333091880732508196)) (node (lf 62127843418185) (lf 9150666024534118629430) (lf 62127843418185) (lf 62127843418185)) (node (lf 3244321) (lf 765696606900404250) (lf 3244321) (lf 3244321))) (node (node (lf 1433735) (lf 131950724382820) (lf 1433735) (lf 1433735)) (node (lf 62125695639569) (lf 918844280247222312) (lf 62125695639569) (lf 62125695639569)) (node (lf 14832853205) (lf 7896107289032050409536) (lf 14832853205) (lf 14832853205)) (node (lf 3318163) (lf 1044942874816839688) (lf 3318163) (lf 3318163))) (node (node (lf 18143619768329) (lf 7822257240352062128152) (lf 18143619768329) (lf 18143619768329)) (node (lf 102816283967642) (lf 7896044227642150830124) (lf 102816283967642) (lf 102816283967642)) (node (lf 1117024664621465800) (lf 8855392028460266979400) (lf 1117024664621465800) (lf 1117024664621465800)) (node (lf 837753102634795032) (lf 87970996813846) (lf 837753102634795032) (lf 837753102634795032))) (node (node (lf 88521357631641) (lf 774704900767809564) (lf 88521357631641) (lf 88521357631641)) (node (lf 1035945575462789254) (lf 837769592960401462) (lf 1035945575462789254) (lf 1035945575462789254)) (node (lf 991349) (lf 8634058127770183745620) (lf 991349) (lf 991349)) (node (lf 126452897726504) (lf 6494001599448057430048) (lf 126452897726504) (lf 126452897726504)))) (node (node (node (lf 1237127) (lf 109960223293512) (lf 1044943977012838448) (lf 1237127)) (node (lf 6862972516324592599178) (lf 819749693805658152) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 1008921229187940496) (lf 8855337977568157040698) (lf 1008921229187940496) (lf 1008921229187940496)) (node (lf 3391789) (lf 127555160940592) (lf 3391789) (lf 3391789))) (node (node (lf 14026940557) (lf 7379400274593406222360) (lf 14026940557) (lf 14026940557)) (node (lf 1466419) (lf 1053954470104891432) (lf 1466419) (lf 1466419)) (node (lf 1794207) (lf 7896161332227578953792) (lf 1794207) (lf 1794207)) (node (lf 3424615) (lf 7674521151578461880332) (lf 3424615) (lf 3424615))) (node (node (lf 85232590831888008332066826) (lf 8855301930079440338968) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 12953518240) (lf 7822320301741961707564) (lf 12953518240) (lf 12953518240)) (node (lf 129207851638955) (lf 8486511190180933402696) (lf 129207851638955) (lf 129207851638955)) (node (lf 1080947482513244184) (lf 828759098526138390) (lf 1080947482513244184) (lf 1080947482513244184))) (node (node (lf 8265006124671624773776) (lf 8633850931400998748188) (lf 8265006124671624773776) (lf 8265006124671624773776)) (node (lf 936859236700815496) (lf 7896107283534492270646) (lf 936859236700815496) (lf 936859236700815496)) (node (lf 2039992) (lf 981902373222563926) (lf 2039992) (lf 2039992)) (node (lf 963864887317676076) (lf 127554086748192) (lf 963864887317676076) (lf 963864887317676076)))) (node (node (node (lf 1138699) (lf 1008922874092453972) (lf 1900728) (lf 1138699)) (node (lf 130303739125925) (lf 918834384642424872) (lf 130303739125925) (lf 130303739125925)) (node (lf 14698569923) (lf 8634031091878768312378) (lf 14698569923) (lf 14698569923)) (node (lf 3408193) (lf 1044917586049024008) (lf 3408193) (lf 3408193))) (node (node (lf 10403111059) (lf 981868287690604568) (lf 10403111059) (lf 10403111059)) (node (lf 1499191) (lf 1117010363385823272) (lf 1499191) (lf 1499191)) (node (lf 7181475939) (lf 8855419045659984740416) (lf 7181475939) (lf 7181475939)) (node (lf 3539313) (lf 738667308863750156) (lf 3539313) (lf 3539313))) (node (node (lf 156132798865420) (lf 8855355973274968883224) (lf 156132798865420) (lf 156132798865420)) (node (lf 8338874188302428700867) (lf 7896161321232462676012) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 131957100691630) (lf 954875277900152908) (lf 131957100691630) (lf 131957100691630)) (node (lf 981870489734168604) (lf 15570485270) (lf 981870489734168604) (lf 981870489734168604))) (node (node (lf 15235113123) (lf 8486340029205837201436) (lf 15235113123) (lf 15235113123)) (node (lf 1053954476615417994) (lf 9150503894947532996662) (lf 1053954476615417994) (lf 1053954476615417994)) (node (lf 3383707) (lf 8634085152666482901082) (lf 3383707) (lf 3383707)) (node (lf 1008906381149601846) (lf 1044928583044513828) (lf 1008906381149601846) (lf 1008906381149601846))))) (node (node (node (node (lf 1335435) (lf 102263910334522) (lf 909828290939273254) (lf 1335435)) (node (lf 127005338427555) (lf 8855337961075482624028) (lf 127005338427555) (lf 127005338427555)) (node (lf 8707854109071898132676) (lf 8634085132875273601078) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 3424537) (lf 1117021358502264932) (lf 3424537) (lf 3424537))) (node (node (lf 7527046280383705464964) (lf 1080983766665396314) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 1450159) (lf 1080966172666970152) (lf 1450159) (lf 1450159)) (node (lf 1794139) (lf 1035930175722520634) (lf 1794139) (lf 1794139)) (node (lf 3424597) (lf 91268592222216) (lf 3424597) (lf 3424597))) (node (node (lf 47832447000599) (lf 7084369463003828371480) (lf 47832447000599) (lf 47832447000599)) (node (lf 1116998273120780440) (lf 1117024657037197352) (lf 1116998273120780440) (lf 1116998273120780440)) (node (lf 15638257863) (lf 8265060189303468556360) (lf 15638257863) (lf 15638257863)) (node (lf 3441021) (lf 1044946173620207628) (lf 3441021) (lf 3441021))) (node (node (lf 1302679) (lf 8855446045267516456984) (lf 1302679) (lf 1302679)) (node (lf 1630279) (lf 1080958476085919788) (lf 1630279) (lf 1630279)) (node (lf 974931) (lf 1117004865827799116) (lf 974931) (lf 974931)) (node (lf 112155286634507) (lf 1044931880908357658) (lf 112155286634507) (lf 112155286634507)))) (node (node (node (lf 1155205) (lf 1053947874981527616) (lf 107763548586026) (lf 1155205)) (node (lf 1400875) (lf 8486511165991677591580) (lf 1400875) (lf 1400875)) (node (lf 101553310987325458780586000) (lf 8486367067296275890234) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 3227941) (lf 792721503602212896) (lf 3227941) (lf 3227941))) (node (node (lf 1140957193) (lf 1080990363466727526) (lf 1140957193) (lf 1140957193)) (node (lf 106114751783085) (lf 1008916274136809512) (lf 106114751783085) (lf 106114751783085)) (node (lf 15101305037) (lf 8486403099391829803072) (lf 15101305037) (lf 15101305037)) (node (lf 3473761) (lf 114358336749576) (lf 3473761) (lf 3473761))) (node (node (lf 153933775577096) (lf 837753100285984792) (lf 153933775577096) (lf 153933775577096)) (node (lf 34638576148527) (lf 8633913990591875072044) (lf 34638576148527) (lf 34638576148527)) (node (lf 1117024664621465800) (lf 963880278131654728) (lf 1117024664621465800) (lf 1117024664621465800)) (node (lf 918817895927611416) (lf 6493992586751244533782) (lf 918817895927611416) (lf 918817895927611416))) (node (node (lf 88521223381137) (lf 900805692213231644) (lf 88521223381137) (lf 88521223381137)) (node (lf 40136939708425) (lf 9150422830154240180278) (lf 40136939708425) (lf 40136939708425)) (node (lf 8121147479) (lf 8486511196778003169364) (lf 8121147479) (lf 8121147479)) (node (lf 131950455947304) (lf 91270202834976) (lf 131950455947304) (lf 131950455947304)))) (node (node (node (lf 22541666164741) (lf 1080973870792310856) (lf 15570698288) (lf 22541666164741)) (node (lf 8633913991695749628042) (lf 918828887084204072) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 1728595) (lf 8043699252721969889338) (lf 1728595) (lf 1728595)) (node (lf 3260721) (lf 15570763899) (lf 3260721) (lf 3260721))) (node (node (lf 11879587985) (lf 8486204919017992585240) (lf 11879587985) (lf 11879587985)) (node (lf 1466531) (lf 981901273039798312) (lf 1466531) (lf 1466531)) (node (lf 23623114832) (lf 8486457142587358347328) (lf 23623114832) (lf 23623114832)) (node (lf 3359083) (lf 6125012663782550487052) (lf 3359083) (lf 3359083))) (node (node (lf 120409073885339) (lf 8265042148516679974936) (lf 120409073885339) (lf 120409073885339)) (node (lf 5033730115) (lf 900814490185564204) (lf 5033730115) (lf 5033730115)) (node (lf 15906726061) (lf 1035937872303915080) (lf 15906726061) (lf 15906726061)) (node (lf 85770966990876) (lf 882806692101259286) (lf 85770966990876) (lf 85770966990876))) (node (node (lf 2617548835) (lf 7379517370382741323804) (lf 2617548835) (lf 2617548835)) (node (lf 1044949476249731208) (lf 8486403093894271664182) (lf 1044949476249731208) (lf 1044949476249731208)) (node (lf 1007675) (lf 8634085150467459645526) (lf 1007675) (lf 1007675)) (node (lf 1080958477897957420) (lf 111061412429856) (lf 1080958477897957420) (lf 1080958477897957420)))) (node (node (node (lf 614411) (lf 1053958870097805396) (lf 13959299134) (lf 614411)) (node (lf 130304007577741) (lf 1008906378532012072) (lf 130304007577741) (lf 130304007577741)) (node (lf 1531287650685304900) (lf 8265105217603160948794) (lf 1531287650685304900) (lf 1531287650685304900)) (node (lf 3522881) (lf 6051252706886319079432) (lf 3522881) (lf 3522881))) (node (node (lf 14161240211) (lf 1053925882802274328) (lf 14161240211) (lf 14161240211)) (node (lf 11437512784544503578646) (lf 1080983764853276712) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 15504007363) (lf 8634085138372831739968) (lf 15504007363) (lf 15504007363)) (node (lf 3473779) (lf 7453232280287582666764) (lf 3473779) (lf 3473779))) (node (node (lf 14832345243) (lf 954846690597830680) (lf 14832345243) (lf 14832345243)) (node (lf 55530505183301) (lf 8486457131592242069548) (lf 55530505183301) (lf 55530505183301)) (node (lf 202317723467824) (lf 9150539935839179931724) (lf 202317723467824) (lf 202317723467824)) (node (lf 1053928083772227612) (lf 7453205266386399789082) (lf 1053928083772227612) (lf 1053928083772227612))) (node (node (lf 55528357437477) (lf 7527136358968959959068) (lf 55528357437477) (lf 55528357437477)) (node (lf 44535388921925) (lf 8486457137089800208438) (lf 44535388921925) (lf 44535388921925)) (node (lf 3260681) (lf 1117012562409193562) (lf 3260681) (lf 3260681)) (node (lf 1035927979182309430) (lf 1044931881579446308) (lf 1035927979182309430) (lf 1035927979182309430)))))))
set_option maxRecDepth 524288 in
private def p36043 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1c9c36f46d38e4e1b4a31cc6e90c7117ae38b85ea8c7b1c5c31e45e18e4a178238dc7230bc11c6638d85e08e071c642f047018e42178237fc71f0bc116b638185ac8df31c042d6463b8dfe16b22f6c6f90b59079631d81e4801717b400545eb8bd6002a2f3c5e70015469e068803722d145f602c917ca30317748c05115810a4452886c0852219437607090dc81470204051409f8102027a112c05904490fde04383f684530164114422780b2089a115c0590455097e042825e84af021412b4259810a0962861c08521850976042825ca18b021486243b380b60eca095c057025504c602b81308267015c099407580aa01d204ec0810139026e040809a81430204050412f80ae04ba096c057025901c602a8070a153020c8544165810605920b1c08302c505a60418168876b016c1da43b780b60eda8b1c36d076108b602c822c8283065c02b814122c5469628180288cb31bcc32c51a381a6020404e809b216a074a8d0c5650509467e14980cd068a0aea1dcc05b077146762af8286a337038422c4f61a03e0be47b050fd807643f28ccc079018609a4018808ca32f00941cd519583ce082a8c9c3ad0939096e042825aa323119c865518f88c219028c6c0e3017517a62f4808e8d0b1a142fc518b8dee1a0433f834ea313021414d80ba87f3021c1fc5187859202ea37dc059053a02ea35bc3c3087d1846015808e814f029c30885fd00d1191e2fe86988c27184c10c461b8e3a1bec2d6461583d20a2a300c59305a501960268231005a0192000c137018e08cc1488000800f0c3c1824001809a000435b8647042e001c001861480030134300861b0001459e00580a722ce17aa341c7050d0517a62f480a68c1f183c0535185a2fe0d3a8c1c5fd0c0d460623384a2a2b701648ad424380fa090a335c2ad069d195638e866a8c170c3418245ef8caa1adc305427b8102035413d85eea2ff1c2c33c517d853a08922e6c5cd22f71784384871d0e35192e379864aa2f30c5c495406d815a02d403645cf8b6e118c2e745f38be61a8a8adc29d22b545de88284e08d5f1c743575175856a0d1a33ac6170ca119a633487270ce91c2e386870a8d3b1c7434e5173868e17de2fb8668a2db07241ac515f86b64576069915c8c9f091405391670c9d19163828644a18f18dc2fec7050bf9049602780a722da0492345c7270cd101be01c806e8c0b1c5c30246418b5a178486386f88c1b16b48af86c68bdf010404d45e98c1a1c5430142bd818609a415e40058c82191c2f485ef0bf21a2c00246898c22029a002c00500d104863828688800301940008120a2e3023415d916f8c0a1c5c32e406d807201b230bc7050c2d45b630b87050c21001600283a8a2bb02040c0915c8c4f1ba43135161a2c219028b5c7150c8145a602a806c8d0b1c5434251678e2e183a0b3c08302cd459605682cca2c703bc09546158242019430a91618e2a17e28afc7270df10fee04383fa8dc31c7437046138c8e029c2f7861282d7020c07b816aa2bb00fc04d515b83ce0892039c05500e51bc62be85f18be21bc21e7c03d079d4566041816aa2af0e3c333c4c3091517d62fa866683e307c40f985b4a227131c8895155823e084c7a551538a66174a2e7c4810d46173c2f9c5f30e2145460d384e08ceb19d41a4514f824e0c1a8a6c5bd0b95452e0aa8170a25744ac33451498b860e8c249513d8bc2138c89e871aa28f0c442eb45f78bee19d28a2c2b5173d450e1a482ff228319d4330c7270cc144fe34e913d8e3a1aea89dc4b90bc944e608f82fe8dfb1bf42d6462d8c5a1a7e386869e8d5b1ab43938628a26f047c09d513581c20d6a311c5f30c4544ce0318e74a2631ad43618670a25f1a6c896c7270d5944ae3938706a25314bc2e951278a6a174a892c4a3224716b4358870d0df9448634d86a78e4e1a9a88fc33106660ba412c511da23216d2161c2cb058602ea88dc5830bc9446601180250a0d445e2638093038e061a88ac1f705460962889c1c50126061a888c5c7221f047c24a510d85420962885c55d09720fc420f51098b96441e26f91058e161c3435e51038bc6122a880c5bb08c211fa87fc011004a0e520f5c1eb03d20cd287ec05501b601b287dc08706da0fea87cc0ad093a136a24dc19f0936136a037c05501b2051c03746198dd2186287bc3b321eb146c2da50f385ba0bd2878c5e10d961c3438f50ef83d643b60f685b48763016c1d850eb81ea11ea874c4bf0849439e0cc84da829b036402a814d00d943960a090e381de0452870c4bf0851076e05580b503ad07560ed80ad03a9437e2b285e4a1bb13b422e50db81be0d4416950d98202081c01443f5810e0fd286bc4ef0bc9435627485e4a1a706640e984eb89d617921e7c05501ba0f3c03850d18bc20d1c38d871d0ced433e2b290cd898e1792865c5dd07d2432625085e10d5a431e3938718a18b153c12dc2a304b5430e0f78256a18317741f48548a17f16dc2e6850b217b1c24364c71d0d9142ee2ee90b984d642de2f086590de61c8285ac565216712fc2f250b18bba0fa425350af889e02ea856c5b70b7e173a855c3150bad42a607f81648ba316dc2e850a78b6e17042e7446f88da11bc01450a585621602851c5df05b20ce4193422d83de0a8411650a18bba119c250509f842608da2e5c5b70b95427621b843b1b2d) (ReplayFast.packedGroup 6 0x168c28551ef803a02c48f7527d854207bc113527b95c62b2c1bf8ab8a4f30904381868b064d07d60fa81f70b6949de2da81f7066949d685086af24e71aec270527183ce089a937c0e308b5478e1b291e29f233e4c2018f908d1308c40ef82028c1f12fc20785e4874b037c0cc80ba843b41a41e19072824b03a40c7804f0c1e1a2409285eb0c8a0e9410e526d804a493c2378114a4d713dc85f52698a1e499e85e85ca86e311cc1b885b4a4cb13dc28652638b6e49868bd90a6a4bf0ac4868525d8afa496e2f8870ea4b313d427d8c26a4af1b0438d525581fa4562929c5eb0bf549460248028a49f13fc2da524d858a159404a8286a497066c07b8132a4931f7426f42d584fe035404f42cf85aa02bc167524786ae060c2f252458d9a490e27a850aa4831184240523f8da61b1a91ec4bd0bc948ee25e848aa47303c40b1523786220c1291ac46b22ad48ce235848aa463156c2f2522f86da0eca916c437211548ae36186e2873b03840ec4393872600541ce52298e0217c42c052278d461c6a912c31b0bad488e18b85d6a4431a7436485090b4e11fa90dc44d09e1486638086e50a9548560938304a413093c19a48c183920d5a45ec6310e3522c635d84de915344142e5489b8d461c442e5487d8d3e1202434c7090b951f7635d86bd0d3a1a5e38584810b3e172a32cc3790a11102636f870284db16742e5407984da1a5c359865900f201f420488bd0abe485445844098d2e1acc372921884db1024454826d11361c5625a85e484db1c5434b86b30dca09b490d47158bba1a5c35a8409115212f443e85bb0e3509b638a88c10bca09b42af87dc8f7312fc8b8426d8d2e1acc32c807900fa09b415787b88e2b1a5c35986e5081222a49048869097e1c528c3c2c1230d482603e856b218222f238ac6970e2a1aca71dc56f0175071e8bf83488377071c0dd80ba8e2b1b9490485e48d2f10244548697099a226a34bc07b00fe1292349c2c706b1152634586288813102445e85db00fe01f434986970e061b7c2a4469780f601fc03e85bb0b2e166443e854b096e1b9c44d86b5094d1a4e34b85e4895317842cd85ca88131a5c2f2807b00fe15ac4608693113612e425584a910d238ec71c871508111a4e03d807f0bba129435986b50d261c6c20485bb10d2130c43e521f849e487616e832e8d2f1a5c46092090ab61b7c45888bd0b72176c381521383d2096234bd2130d2e1024434855d243722f490cd2191161102603f807908111a5e45886970cb601e403e9219117a157c90ad2150fb9486603f807d240d484e03f80790dce1b9434a92130aba22f445885db0b721c0290bc2dd065e0a8c2bb521584de07fc3dc521390d2102621c8408a4230a9c0d08358a41f06a40b9520d8cda482e38585ca88a7114c05d520980fe01f42ad88b1117a481e27b854aa40b118c25352038102034c05d5201897212ca31dc5150db218ea8ffc043013947f61fc83fb06ce4382343c6050d0d1a161d4868500d147ee0cc80e1017547e601783bf07521a1403351f7877e41428fac083099a02ec00b8164a3e7066c07b8162a3e3159421350a9895a42a28f7c145025547b60628033080a023a8f5c2ef06d5469628291a48a4b14942da5061898a17921b7c37106de16d27b0cf6120c147a61b58394a3cf1b5c35884a0a3cb0b6c17a460181c618028f1c3c70765478627681d8a3bf067c09551dd8aba15628edd141068d476647f91d78aba43328eac0db235f00e48d751d3853e162416851d1882e17922c8c5910bc9473e26185e4a39b15842f251cb8ac60a228e4c5612199471e08a80f305e9471627e8558a38711a48ab51c186ba0e9a8dfc0ef02651c7e1b583988c331c7c303400b8c32002a8dec58d0bc90a0614085e4a377035c0c28417013946e619491b78d161c0a8dac027072d46ce877820aa36319cc2d651af829645a28d6c365077146ae077812aa35319fc2f051a3889a16528b8c55d0bc943de35586f8a1b344b425047278bea16b2392c36507311c8e07081d28e43178433f834886d70dac1b485b48e3f18fc101471d81b2051c01c91688e331c6c36084de8e0b030c01882690e091c5e07084568e2b1a5438d470d807e06048d1470580f245c22f4c0790bd1184e02886128dfb016c87b400580a60012379c10b21b11ade06586b68003062c000461180f21842034c04d00d1019e02680668a93176c2a4454b8bb6152a2a3c5db0a8d15162ed8544894b177425244a18bba1282286c5b90a19085e0288216811f01e4047424580fa09120abc07b02ad0ea602983a8811b01e404643a780a60e9a10dc05104350876028821c8433014410c4123809e048a1f5c07f07d51ba621c8406890716ec24144818b761202193c5df064d129e2ee84a689471774251432b8bbe0caa194c5df065111fe2dd847e8a1f16e428745098b721422285c5b90a151b5e38686fc8d971c3436b46a98e1a1aa2332c70d0cc9187e386861e8d871c3436546818e3a1c6232bc71d0cad18ae38e862a8c7f1c1431f45e78e2a179a33fc6810cfd19ce34086728cb71a0432d464d8d021932319c6810c65189634086248d831b0c36046b58d861ad2355c6c30d551a8e36186a28d2b1b0c34a46318d8618c2372c6f30dc91b6637986d88d271bcc34946cd8de61b322f6c7270bd9079639381e48dbf)) (q (ReplayFast.packedGroup 6 0x1dc0078085003e020c14485e30aca157c112879522d2205441183e505ea16cc259881d07d2407c1188eac87cb400c7f38ef51e823a441f383e50422083c08d8119017e00ac8b348258f961f8c193810d104a3b9c4144825903e205c04380810042003c0428083104a07ec14482f50bc615942af85b3096620541cd8823103a0e0c1f49064904b170441284f3217d38de2eb8828904b021c04285c124d242fc1c184f7102a208c2b285588f9738dc7858825064e1f8c3e5876d016602a400f8795055e08941688f579eae405c17c90489e1738dc77388290b6e1f8c85387090d02176c2b588229dcb07341ab4e3791323b9c1938f0b05b23e4471b8f7d11461f847f288710102020c04581551dc938de2618e3722e2233a71bc7e104823df44518e3702aa3f96088878a9f23226477387e11e160b642ef88870b763e447f287010dca3fc446782410a8e13dc45d4ffb8b8a13ec3204ff1810e02142ae855909e613f432085c5118d3f96043808308be118c90088a29f230c9c44c8ee70f8a21c444387e10042003c00f88bb0736082c1c181ff20013dae0ff850e9daf13d42dc86409da73dac76b83ff1da53dae20084031ed53e3e1b191669f0f10e438c4f2ba4ae1382785c899101a3b9e19385d69dbf11042784edd8706142273dc3830df31be4351847e9ce31a8c37c48cb898e109245bc38308fd22662ef886d8b6e1f2634087838e1217423accf170b9519b634e8480864f1db418c866d064e1e0c3ac929b0f911fbe3ee84e08eb31fbc15387590bbe1fd62db86f08f0f1bb42be47598166007c11287b110121ec40408085116e0bcc14487b10f820d442ef80a9010e020400780830bc615942af827d030e21b4465878709ee0c5c8b487590fea1b3428483790706220c7be889f02aa3b7c7c88e711cf51fd62db87008fdf020404282f305051ec60408085058e4aba3c1c3190cda1f8c19387cb1e56170495e8f7d103a17747c247698bc60a1a193c3190cda0c9c3b487e28ef7020404192c08ed31e542e0881f03fe4a02193cedd0f061db418c866d0fde1ec43b48261003e003c1058085064e07fc7f943278ff6170416c83268ed3098400f800f041602cc11280a9010a020c3b481ff062e1dec3fd9169257e22640aa8e711f1d1da6059801f044a02a4007808501063e1c89c8ff70ed2474c3fa814d1e151ec6130801f001e082c05982250bbe02c405480850ec21e4c3da82d91dce0cac0aa91390f5a12d425c831703a61ec2773c5b7236d3b7e7628edf05f23b9a76ec3190cda090476e857125321ffe2e085bd0ffd3b762ef8edc9f5b12d40e94f0b8166007c11280851fca3fc489c8e8d04661e4a77bc26704c63c2a3d8c081010a0c5c0ff87610f621cc43d081a701163baa779cef704ca3fea3c1c3190cda1fbc3c185e49dbb498c402489d83fe4a523fac081010a3bcc0b78fac8f074af47be80a9235e007c17980b3044a0204041929b0ed21e4c3fa81550f061fac045889d1db91e0e3c980b3003e089413080a90aba15843fd82d10f053e162db85cc9dc70204042808302aa022c7c28ee304c63b82735c1552549227676f82311cd50c9e90683268f0702140ff8f850f0609047f88e8d04663f923c1c89d0f054b0626081c9030d1fbe2ef81110fde1a5e2db871b0dfe1a8c34b47ef8b6e49843f751399fe63cf417c8fe49f170fa42504f7d810e020c25b8f7c9e4f171c89c466d8eda20a43368f270f1605544518f8b257f12dc95e4f8b90521db43368f270f160554451880d010e020c94384b3112e117c23588871f1644862e3811f092a448424052bd803a003c18b81149e4f0bcc79384c50976221c45192bb8b763d4e7a992b988c612027c5c3170eb93d4e2ef92269e4f203479387e10bbe020404181870382044444385bb1ea64a1c94288a29ea71d740408085112e047c76c8f4304ce3d4a7c4c4f704820fa42a54f85810202140418edd1f0e09947c44f7d88d612ca795c2f31e4f0204042808305060a241a88f258bc6061a73cc3e91f3519b61798f250cda1f140418e791f153c96336880d0166007c04182f3044a1f147928e7983fe22ea336c80d05b21f8433683171cf13c967c282f91e4939e63f0880d016602a4040800f010a007c041875d05e60a0c1a89169044a1f147388f791cf204dc7934e7185f239c41188f248cdb02a4040800f010a020c194866d0d860c5c3ae8e7b050e0a0c2af81fb11764a544674e7b86a23cac8b48f7d026e39ea95bc5190b694ad638092b38be215ea71bc5df010a020c1958e37236d4ac62af85e4a55f158c14352ad84820cac2a3866f8dca19ba378c6f10e014aae38092a98d9a1422953c1ff24854a961098f96a5471b942a3529f850e02cc94f52a181020a1c94fc0a905a54a7692e85caa537170494cc5b7252f177c2e644098812151a44ec15511394a5627b850aa4f3177c93c52938d02198a948c6550cc54a3e2fa8712a51b118c240928b8d464a2638890a6a37305548dc4fa188ba10923b6c01d016204ac0a28fa10ed94a1e043808308e212ca81dc02b00ce460c3084fa1810a020c7d0903b0646418a8f7c3390e413c5e2f984808edb3c5c3b6801d016204240954f17a3de050478b528588c621f643e86fea507489c23f4f178102020c7d08f1702de3f42940c5b70b961c2493fc6c90d02) (q (ReplayFast.packedGroup 6 0x4922464c3eb00aa3afa45ac3eb119222d2883c4f50a1122d645a83eb077613940558059220e117481682f3201608c43e15107a20e22d41f584e500b20bcc3e192dd046208d4816859320354b767f6900b0466164c7fe5107a20e016c84b5107877e423c1dd80ab07d6441c84d5249a57e1792883c457257e4832464d1070ba122d61f583bb0156016c8369073077e115c95f920d20d116863e192490f450fae96f80b525ba136c1dd843b07d6016c1e190830b4212e427288b50bc9168600d800d072d124e2d585a1092522d62b088c911a222d427b8ed10ba14b7e96e83c307d60eec02d801b001a420c9648398a5bb0fac02a805b1d714b6e2b2809908510fae96d84e507d60eec2a052db87824b5e02a8ec2a5a700242f243eb877a0f0402a92d31d690d8e1b183eaa5a7006c00683bb07320eec00480b5257b4b2426d8685896e1792004c01b001a15841cb40038012000c34248c98ac21574464524583fe4912952c2c706b5495e08881d28237046c08c9166a32f0c642ea44e5a596139245fc23104664b4c1a88ffc89cb489405a80ab00ae07648fc84e50e5e1e4496792af1e6e0be47ea44e5a3f202d491280ab03b222fc27285d70ba6495c39e92cf05e6465a92bc0b70156015c29a853305a6495c96782331eb204dc7e45257815602dc16980590e76495c96b8756917f139491280b7016a02ac02c80551d3e175c2e9831903b23a2494d85350a660b4c753831124ae4af445f92ae89cb489427285d706320c4405a80ab03b20eec02d805900ae015400d800d25ba39d475c8e9f1d120ef475a92db254a047c1cc811125921dd441a81a911114b7602d805907824b7481492dba5b644a492b52dd80b6015c1e08f6f026e3f7296dc74708761d5a96bc2b52035465e05b80ab046208cc7fe919705a547e61889142a0330ad41a74fe986ba47e2448c835056a224274ec05b00b2015474e8fe9046a40628cbd129224e465a45fc8bf056a20f2272c5d706361392962c22f04623a9a272d2cb0bae139402c831125ae4b14816903100b21cbc05b8601203608d496cc2f31fd94b1639780b70156495c119912905a6417c962905ca5af1cd402c805700aa39d496a8e9e89cb02d496580ab03b2175c02b805506224b3c2728e751d124a9496ac2f91d65139605a80ab03b24b3c27292af04620bcc96944e5a59e016c02b8f3705e64b4c11887af238a139424e92c90d76117c33687a2a5a7015c02a92d19e863a5409b8fb0a59f016402b80551d3e4b367a581371f7d4b2e18c85d6a593016c02b92c788d21272962c0ab225214cc22e52c38fee229c10987aea4af1cbc92b8734a583130c8b852bf815611742b08456a57b4a9410992af8f5e06bc3cb52ad845e3aa2952c7f7035e1f9294dc8550e7a06bc4154fd785f23f5a92bc2130e9d483620885e4a007400c74551fd897617928e9c05900ae0b8c185500d80b20154760902f046240328e2c72f0f4e047c3c851b780b2015474d9017046a3f9a7fcc23304623fe28cbc7e70426216a458c8151161450e02c8057061144e61488612800b001410c5125831e06448a150e9a2820d22824c5af0b6607e2347c25f0d070b8c198438788560ffc1f583870d061a3a801cfcb04663f02800c4ad22b13fc60f882249fcb11cc7c8c3750b693d8602383dd072d034606880709ebf071c2e84893899e224a7a8c18701e24562785c37507ed224e2df8893099a37626f7c7010dca1512338c671146b1ad425148938b7e16742cf85a10b8216f46f58893112230342db84d30aea15c405d8a35190a0b8c6f7849f112622441978331047e05447858d83216243047a0c6e50d653c2e05d84491e16096404a85651de93c2e011822106160c0c0a2812c946b37bc8658d831e1615945c48a3525593c2e2248def093e28d49568b89012a3bd68fe90e8946b05440aa911714693b9e02c8227003e02ea768c7090d921422756c5dd05b205548924e3789ee13ec6cc46ad8d5a05ca463c5830ba522ce23485b4904b0ee41ed4821807201ca40fc381103713dc284481786fe142240ac3812441202637685808fff178c0c3803f013d1fee1f88426880f13d428484070d2b1a5436747e389f615123e2c56501320a1a39cc011232d17be02180a287cf021c04291c485f70c9c2eb82fa846f1b44326823685f71f2c3d885390166007c11287cb0f620c9c17d88090f82090c46142fb8f961ec40438081010a0bec1f385ef0abe15643da8287051213cc15381fb0afa1ca61f2850a8bdf02cc2bb43e78ffe1f2c3d880b307ce172c38486c90aee021c04080850abe1564459828909e607ec28543e78166007c11287cb0f620c9c1218577010202142af87fb050e0a2415381fb0afa490c1f2c6c30ddd0bee059801f044a0c9c463880d0f8a090e109902280ef1e5403b81fb0f961f8c0438085103e090c411855f0ab213cc27e850b10421b1c2e282130da61452121c7cb103e1e5403b81fb104a1ce43f18261064e1db4040808509ee142c36886cd0c9a1c3c1f283fd0aca0a1c1538237047a0844107806105f63d4476882430bde184217dc7e3064e0bec2e58e3687cb207c043876d064e1f8c41287390166007c112800f1ec2008440a83e9103a3df440b839b07063d7c26a811f103501de41287390e521f8c3e583270eda02cc05480870102) (ReplayFast.packedGroup 6 0x3c5c2e853418dca481a99fc02322b1111622280baa67b11cc0145185a30a172a99dc6df0dd506de0db80baa6730dd41fd530388fe166635186ce8b2f4c0c2cb85990a964cde7a084a6a6071c0c90c912d26054cd612f802707f54cce1829331833603dc0b2532f81c211727f2cfe507f54cb645e8176a65713d495553298dc21bb42bd532789f64862992c0e305a54c8e87585b4a64300a4175920588ea16d2897c463240a44bc23f421d843a3aba35cd12d0d714c7e8df814ea63b490c64b531ba3520d2a882d1050ba14c6688284e6a62f13ec8d8489b9136490298ac6d70dc6152a989c381220139c627a8e70838f071c85352198bb64862988c2b524514c3e14d82d2a61b069c4a8530b80121dba426c00910994c262dc8f50a60f06a40b853058b7e482a96dc1ef0542097a8fac1a91a2d3d462ed84f724313bde2608f50870f0d7c1c34ef39dee3bca203c37f080d17fe0ce91f48bd710c42ff417b832a05ea10bc55f042d123e018848e80a301442f5406580ca425a3fdc4b90ff5448623091209e3b067478e4611898e4b6a07fc0bf0c2103460ce80fe806f00dc06850a9833a42a28ddc03f237544562a99114a1870a8486153038b4e129a980c2a301754bfe21c84dea5fb0a9c1ac52fb83ce089297cc2e306054bde14e822aa5eb07fc11c92430d921922979c1e704514bc62d8852ca5df160492d85d08007032400152ed86a2181a2aac2dd0661001615185550aed000e0018004a5d70e0c93252e9934e25dc1c189828bff0f042ff52e181b60b4a025cec30096425a96ec38307022ada96bcdcf0706368a969c50f20030f942be40ff81fe4002956c03901de050c08a51f783d2082a89cc19d247144362da836b21231404014508983de44327d6c2cd0ac60b4a0bdc17b1f5a0592303c0df03a2076416682d30bd3130474c4217849e0a12102c1df042e081431e8642874f0d742168405006647b42f48607023a04841d350858b7a13d4768ced10b9541b6231847ea0171aec273500983be44e2790c64304313c762578164882f105c8de4f1b88f616d2746c6c109cd22261a7867d89ce1b0433e468980ae3d8a322c617024518fe13486450c0e18fc344464584d20232307c2b1069d17fe84283c3212917ce2f2858f05a117ae03e81e30bd513a638785ca8923496c2bd400185f20002247c269011d0fae38785d08743077c10b43958482428a063c5f30ba101961df908e80970f0484d4009877602dc24783a100120f041df80650096031c845907309e24b4c86d40c787760f041df806525da02dc055908f0b264ba422c4065872a13a4845404b874200242478065077e0eec05b80ab00b2015c02580190bca4bac7b6908f204e47dc27691bd111203241488fdb08b242240c583fd0aca157420c842f04b23c6c96b903e80cb0efc1e083bb00b2015c025801b001a40b484590731eea417427885e505e6032411981490922402c1cb92c9005a0ff42b2841d1e4209a496e86448013123c1d0806525c2016c1dd80b700ae012c00d800d20da3dbc84983c30196420c1ca82f309e240240a4802d0922179400490db072e4b2482a83fd0c1e159420e829121223c7421592ac80cb016c84b83a100ae016c7b7848f09da3f7409b80c700b240a483683eb0bfe019474645ff80ae016c7b784ed1fba062c09b80c7016e17fc31c81b30686180482a834520f94bb62f292eb8156104c0048458a5d3437c16852d780564b5a973c4e925cb104c2f252e38f7e0ac43cb4e8d85e640221d0c48f00b6015474683a11d714ab613492dd0bd10e869568055077602dc02c80570096006c0068e751d3e3afc1de8eb5072a0bcc74a81df09e2052424885e50012436c1cb92c91d4e0ff420e8565019e0a441178e6f006209a41d092dd8e6604743eb43958036003424484bf07293a3602a8eaf091e3a3496e465d8c7a197296ec0ab077611642748055237a3b0a74cc5630bc93a3624792dd1d19191614881df04d20e862f4808f0742181c32282189d1b0bcc22383fd09da13a41dd80b70156016c02b80550096006475c8e751d123a5475a818b006a3b0c2f288890aca157420c8ebd05a20964737842f1d4e3a640608e8d0bd144e611791389d33016402a8291051e3a6296ec41321aa123a746c26504d23a3296bc2650bd1492605b80ab05a522d60af8682911302ac2c6840d08b1124600d800d0731123e92483eb09ca22bc96b848f07824b8c45392c9111216fc2e5870f0be215b42bd88ac891f4b5c92483eb09ca22bc2db805700aa39d471492dd090e4b8c45392c91112123c24885cb0e121b2445a85b50ae20b5c455861b09ee2292971c3a32592222296ec3bb0156015496e8eb509860ef422b8ebea5af0fac02a887525ae4b8c75a838111494b8e1f584e5115e21d41bc85d10e121a7424152d787d649241dd801b001a0e641df83c1077602ac02c908f2116409c22e859325ae47da924c3eb25c2016c02a8eb920da0bcc9249008a5c3016c02c9028a5af08cc3d7524984621eba45ac37909e6142445243eb89ba0fac45a9249116a4ab602a8eaea49301541798e9487d722d41f592d6919316bc24e45a1a55a3a821f5c0ab077622d4464845d0b260fac272924900b2015474f8ea7045e168296fc7890352211296ec0b5091611a423584daa4930eec05584570986)))) (q (q (ReplayFast.packedGroup 6 0x34246618cf728a7118c9ce4729996a33746718b4919c210ec27b8aa7284607fc3948580a88b2dfc951c70109ee4a8aa21d3f128892e9615a8ba4a85313ec9dcc5c504261452969c1ff25a512569dc8494a81325b420390cd0ac2174c2998576a7e7176c2dc938fa1e2206a9c1cf9107f5366e7a085449b13082c8778991804e11ea4b6c2a32439101e203867d85ba0c6490e942b03d20bd2203d45705ba0424203896d1b364e0c9bd8d4b13222bec5c78d89086a19f29c1c11119b9366e23e85bb07264e0c4d28d9b173a341c5878d6128320df473053838bb64164678496d880e25b49c1937b022236da9c1c96d0b72101c16e945720b24fca897c68d078925b620381090bb625b4897937b82be1552897c11112f525b62ed840702120b744b69087870651724b6c5b912da41660af8330880f515c2039059210e04446e350878b72515c20390590bba127c0849429210e44bc0888b80a25f16e437f86c3225e0dfc21a8f6b26f623fa897c96528322b12843c11119c141662ee81090b7641644d28b9d1a0e50645875059a72a4e327a8c1ff28a139962dc83e90bba1c0c7a8938f28a52dfe2ee8b7d15c650644bf4b7187d20e0c836912f0d42054437293830669101e24f83f90212515c5b885dd0222510c1f4840716fa3374571897f1cca5062203d0592252421c5ab840716fd421e2dc86ff26aa1b0c0ff927b103541661c98455059e5024843905906fe49ec69b82b51969506e1b5839696e316ec2ee946328362dc2a31c4630b764e74a25946296e317744b88ccd15a650645b854638bba32cc5aa895b28322ada9f2c38327c951861c1938ca8af449ca2b46b188ce1ac2a2fcb0f28322692a2ec4830d421b3440d4cf18b7633c2358c6b12301516e1b783b8a8b3009c23d81f4a8af159c2f2817f0aa951562dc9354a8a744b4a025451870641b4a27c5990a1d50a66c585dd285133c66788990a89b176c2dd90f125d533c657d8b8f283233c2a25c3832741512615794478426406aa22cdc719c22e044c0944115c925ee6da8b7919b22b7ca20897aa88725ac6638b69159635dca20c5b928314ace24092b30d4121f62dd887ca87f0a947f8543d83421382a1dd2411be550e62ed871aa85750ac90e543788c24faaa1ac3a3212d50ce2db9410818f031c6645431887248a2a17c2b525dd50b6381912d0aaa0544251467d835e19f4335542b854609624cac9950b7636e285dd421217550a65b98ad719a250644ba54279ba22e9468989b1163616eca0c542581c2116aa11c2b1055e2a9aa10c23f2439507e2dd85dd2509507690586ef0af54dae92d858099934dac2da4b93856248a24b6cacf16da25b4a0c8cc8932b2e4c57f8995283233daa0dc5bb27f71c0c896941327f550660d79379a6f21782a0bc4631e2d505623985b4a82705442aa541185621bc2a07d12d0945503636086f4a81710e421a8cc2a81310e421a8d36a80f119c888540587d212929f9cd8b27e6353c35d93aca8070de483653f7856215f29dbc5c508c618ea9d8c2e327624efc9db911527ed1bae36986eaa8030ac41578aaaa247448c85853ff824e4ec29fec46309454fee23190b0a7e71a7434085dd0b4a176c9f9847ea7f317742ed8df6a7ef12642da4597a7e235d46d98dc107d2165a9fac59f25054fce6c5837d1a9d4fc62ee85db1b6d2ffe2e085bd17fd4fbe1579228a7db0abc13553eb818e11fa9f4c2ad068d4f9e6fd84631b893e86040808701523e829f2c46125051cf6004873ca7c70bac19753e1803207e412880baa7bf020c19853dd89f6151a9edc3310666021417553d98106021419953d78d06056c34193b102b204b2175c2e905d600a29eac1d9030d447e1998085223d4f4e2ee85db1c0d4f462ee85db182912a638984a8a79f109c06b845ca23f447c1518332a7630b8c9d8830aa79b0cbc88a85b4a7971c0c89690b0a7930d9c1fb53c7838a0d629e2c45f09154f0e234848aa7830ec429653b785c60cbc198908902b2056c9db53bf85c60cba9c6c5dd27194ef634093bb8cee0d3a98cd3190b951ac635886a922214ee635486b09d8f047c76353b786164be418a812ca76b14042da53b381aa026a9d8d089065d4ebe2b091cea75b10d426f53ab847e48629d4c4b708d6122c1b393a7808e0e5a9d2cdbd16f64a9c57053a388ce2dda933d26710354e86981881aa73f11849cec3812606207a9cdc463273311846ed5397870644ba9cac383070234929c9c38325054e463618678a71f054411f8334a71b118c941538b870648829c4c1ff217d4e1e37193858d86490a9c1c23f240d4e0623085eca6c34d84367537f8da61c1a9bec5c50bd94dee0d7913ca6f319fc3355377896216d29bac0b903a14a0e2dd9282a6e714bc2ea53718d4a189409f536f834a19aa020c04101453e461b98f90a6db022c137536b88be12029b4c1a90e414d9e1538284a6cb08bc1a3536381ae02729b0c6a30905101e21a8406a6bf0e0c842535da44e120a9adc3d5007a0f729acc4670c814d5e0a884a4a6ab176c27b9353a1e2142a9a8c5db269f13dc6f7534d8c5a490299ac0af26694d2e0d481a513310416043846f09160d9c0828028a61b4c34502534983522382454c8a909c14d1e37186c310354d16004886290570024415513180122172195d13106554d0e2df85cc9e2f) (ReplayFast.packedGroup 6 0x2de459285c1214e21d438386a7099e2c949d1910f16ed4a2606384cf251151ae9f885b9222a4984601449585ba12526d6c3831b5916162c28358a857159c2f24495a8561252a21c1c9098213c23edc7db20d950ae26780c6a7f71a8ca214b7d96fa09c29e5c4c10bc94ec618c8356a72b1b542894e658c1a490a0acc159066136b61c08d289ae70e0c9fd4a35a486344224ad42b279612549eb85dd146a374c9c98da6946b50ac9e5849527ae28d224ac33102a235cc24a846308ce36b224ac0c7098217942b391272762177424a9395250512566d68c010212171c24a89809ae728d423184671cca35ca51ac33102a216e451a542ba7964e04a15945fa7a651ac6dd54598bb64f92a15c0c7098217944638566a7f70e0468e53a388c64e8a8c7c5c7231d4f5e23184671b614f2e9e58019016e096419753cb866205649ef80c712da4e24260817909e14f16151832ea713112405d5381899a031a7a0cf4121614d0e1bc83daa5a716dc9a1528982124f5a848c2c306b537de2a28f41094937d62ed93ca9bc716d46c7c4ff212133c69da8028972f0abc7ac4b8f86f24f125bfc5c112f52ca60248397004e082a4bdc4f727110fae1f5850a818f044406348758212243a2cbd3810d8d101e239924e818f165c20380c71b7a21d488f815f243a37d4a1581e921e60c349468c1a90eb2e5c70685db10ea37d467d85b72866383c9fd91c91b1d21d62db815f0d06498460d40c7880e21d416e921d285607dc06348758b2e21d488f815f1b6a054420382dd243a50ac0f481f721e60c345fe90a70e121abc2da845f094521d6203859710ea25ec594868302be505c5c74b299652429c384869d16fe4ae45c74b7f89aa49045c3497b880e165c43a85b712f6341c5bf8e530212517a5bfc15f16fe1a0c3519289184d2dfe26a92411bc525ee2db85db12f61a0c084815102be1734678859f146925ee2db85db28721a8c37f926112f64ae4609497b89aa4c14603487599ba371c2ed88751b6a16dc0848b7e90eb16dc0af868324c22ff2203c597080e372c2038e1f0b7650e435186b510ea37fc2aa815127f921d626a92411bcd165e2cb945909aa25ec9fc85b90aaa054443a92d31bed4d1e215916690eb13dc90e823f0b7210222cbd45909aa25ec9fc8dc110ea21dc5bd8597223e056485d91151b85165e4bd8cdb16f63704a2c84d50aaa48740a8823f0b2e47246e182b115c207fc5cf826a946b28d4a1c497ba8b24d1c4bd54778b3241b29ffc5d10e22188c09d5347a7fe4d1aa3ac1fb28dd0fae36683ea9c0b16e460a8e05214e49848e487090b4a362c34e88b6a88b305c8e48beaa8870e0c24153ff8d2e4f862d28f16a68f487411f855502a2101c26a93d30b72463470392d388c64a8e51a871aa31b16e495151158b721a0438193550dda1b7c2be8263231525eea2c84d505ba4f7c4bd911f02b24874a1593830546445411f9089003207a49f090bb038a05fc0be83590bca0a9c8c6856708420de49a38b811ba24b4c5725347a68e462a4bdd47528b213549f8947727fe4efc11f944312f651f42dc9444a8fb2d24553947b83fe51bea3785d0a8ef487411f84d527e216e4a3b92a3180151e636f918aa8ef16e426a93f124c151d6a2c840709aa36ec6e982dd223e054490e93cd047e117c8c58f41094551ce11f8546a8b3447c0ad815f243a5164a155471847e09aaa37d0bd252951b62df889aa8d7376c9f28d8ca8d31a9c3835467a5d64f44a2ec5b90f914bae2e0912f8b961c2434e84810b4a1a5a86cc109063d125608f8494a17715bc16193c70175361e1c183811a4d35d62cc92ea9733119c24a4b8d87062e3224ac49509452e361c08d1e96df1b44326909e8fb71664932467da1b21b1a203c4070cfa38349bd8df50fb604446de47db8bb616ec231942c8cfb19f43ed840719fe2e642dc8b0703fe0ab49bd90bb1bed1f6e3ed937b02224b2c16e84071aea2dbc16e8d750bb616e4a339127171a1c0473286cd103e347a5c6c5b91b0e2e423edc2dd27be51749658111098e47349bd85b9080e25b45c694670fb62dec231939d17222d741bc855502b205f4222912ea8cf176c2dc946726aa07fca088aaaa8cf51540ff8b08a8cb0ad48009294971b33bc5c68df90562400494a81ff15f1361e6c3837f1a912dbe5c68b7116dd35d66d98e651ae9518e1bc8b90a8bb4dec2aa815909b5515e99d918a8bab14bc18a85d4a6e70c449b95441808a4652a13c4c52785502621c913ca71f0ad42be52b38d0219dc307518b89ee151a5cfcb7d25292e462ed938e96fb196c36844078cfa042420349958bba176c5c84729a3161602203c11126f61ca4a048407219a15845be85bb256651044ca942708c6515c9ce8b9ea8af2d944b38ac7a8322b1aa20c5dd0bb638125cfc9a7173e506458852b3a812101c2aa92b316f944be7f284209ca717742ed8dfc916310ec4584b7d8e52101c866856127e22df46e48983170651045734b7da812101c86685610e524fc4167912f0b72394ca118b7ca25f44bc21d8b930af6243c746c6f5035e3a32897c95d16ae506455c4729a812101c86685610e52515c4aa8d071a262ac46608381102a018c21d912ea8af502420390cd0ac21ca42aa9457256748744b682dd098e09640fa8013004e117c9c1817d07324acc2188420a8af)) (q (ReplayFast.packedGroup 6 0xadc93687f686bb0c3492d8838856f22b493f800910aa14cc45788a50b82172c384870f0d9217c42be82b510724d7418b874702424c44100c2a703f608bc74e4121915a17042e5870f0be215ec2be82b70e121b84004927f0a221cac216820106ba0ea409086990ae210fc45583ff17d1080615582b70b82172c38386610e121b24934850903fa080411785a909f2046c180535d915a172c38785f10afa0a9c38486c924fe016402a8e9103f64c4694a8571115549fe93f84e5115d49fe45688a70b7a172c38785f124fe4e3c41c527f914e16f42e5870f0db2497496185150b461c2c2db86fea4db496c41c925d861a450a92dc5d1056a4972919c52b2915482e04c94849dbf12fc76f448f8976482a061c0c3091d1fee2ae87faa29312dc9195125804e49b231fc0bf0c7d0e9e02783a68237013c08d4ffb8bb63fea092c07b024943fe2dc8f2a8847062489244218846178c210402f878600bc033502b8b721a02804c5df182b16ec9ae48058b7249fa401c2c5057e02ea249c4bd09e10476401811c82ef011c87f8114823b04748a48493100a200427884b5097a130425f84cf09a6305460089e717e6302c05d846709021a6c352912d0c66128c250815102aa2eec8048bcd034a3f842008176a0130d64162911e900704748a484930172133460a829f09e213042758bbb06b22f3425e84c11802279c248c1a50c5904768a4811d17e611045f084cf1816112409a88051002134c05d8575185a0edc54280750746018c75c411d899e302c08e844d17c2161c2b68c2d076e50d208ecc33086204749888c35100630b4248914c900715d49e8411d98160ff42189149026a116405780ad017a038c06e8577026245246198be124b630d428883fd1006133460a83f90ba614846138a8506fe018c899902b1d4e3a7c1e2811d07c6402434686c90a1d496e2bd925b21594f46402880109a642ba988c44d186610c42eb8c27150a16e426693d12622532a8bcd1bd0ba54526a64892b22920c6c61a5149a9a645e45e684cf1816133460a8467229230cc2df8431150a0ad49b5d36b0b9545262678c0b089a15b45f08c2d229251a48a654d5856a43428bcd1792993124c1ab94d32992161c83b54c98bae30d42db94c90dda1bbc38585cb0b361a02a64cbcd29a610c461994c90b01534e49594d3244a30d2a69c4cf1816124c27884b5097a305460094cf88ce19b4a6754d187fe3f82a67c5bf10d1532615a8a848927124ca648c34a99b16dc34044938bae124ca65c319179913ae15193c5066603f40b24493899e302c2668c1508ce124c61981a109d6279c54282b5069e19dc35784a302a205542aa8bba89d704442498c33099a4f4460a8c010b7613aca088b2d0aca309ca308bf28db7231c2f24493899e302c2668c1527a2119ca648c352252449c6168be1184e170c92c83a30b72144c36a86db0c361aac24954c9899e302c2df85b7099a4f442e654c785620d2aa62c5df0d0118b623184810c5a452aa61c35706aa0a7c1d254c1839e0d62a5fc1a909c152f61458289057e097aa5dc03d00e54f56041808127a952e60418087096552de0328ec2825304a446442e585ca4812a5ac339068d0b9e1739158a967164c10e54b18052056c9ed54afa01e3b0c118903085830a2414582c104bd493e16d924e84d70904135533fa67e095a9eac0a901624f52a4fc087293d52b6803904f04d23c62783cf07206e3c341338ffc9e0f52b413182691e0d52b677c82651fe952ae08481d8a95302a405982cca94f11c42da54a585e641daa51c0ad08ad52860cd812ca2cb02e48b241e983d2097282dc19b01ee04aa815d02b1d7a08cc82d549f86ce00a2a4ecae1042636faa4dc2c7051552661b983f4a92f3abc8258233204152567ce83451f01524e16d8302a9230b6c2da426f848209ba0aec4bb08f205741fb84b2a7334f5c9cc8dba9ff3115c2ca4fe785ca16d274dc3651d493a4674d8e911ff23f9a07dc0fb0b69523e08180289d4b0b7c170802885cb0b94a474e9b9d363a92a47c2e7005152360048798a9170a941135489835e10d42734e9b846a08bc74d54878672071a80bceb1209a08cc81148cb8132232a752d0171ff23a9263ec46118f906fe07980f50b6906de0df81b6a90b131c8f8548381f21272a3ec43528f952060dd80bb01223bdaa3fc29f05a551f61be908aa8d7003400d805500b60e6c1eb5467801a006c02a805b07360f6aa22c29b05a150e61c08b90a7f7477c24e5381996e2f0408f8948a6af2f344aa811f19d54a262a09076a4c300243e8454b847e152a905c15f0965443e38e83d68a970f842a54e05986a37c408f89b29bb306ec2784bf986ca0ed25f4c4f70a891256088849496f311341ee4585839213042c285e496e3118c2308dd892f7047c7b1449585ba125243ac3ad07b5125643a84952702031c2bc9289239225ec5b88e050bba16e4a308be896e347242dc85db16f22dc45f4d2610dfe482c26785bf17d12de62bc85db0b724984a1c93fb288925ee94493810b724fc488791c912f616e493094390e022f9c35a86e507d2481c11f9357066925ee5bc8bf90b8225ec56f4875892a4e0443a928928cd436686c82f4a747176c9314ce788c6118467348758b724fc443a9289221f49846004875a51251ac43a4b2586f2421243ad289018e) (q (ReplayFast.packedGroup 6 0x26642b8857d133a25be15383a88e93520c9fd4361855e07fc85387090d920d82373c69d248113a647c856d133e0144186894f0622496c4d043618a16167494e405180a2175c4d0405180a2440a0bac1bf005103b62ee868080a31b9c4cc8051124a51d48f240518e92244449e899909ee176c2a1856d133e08f42dc851109d21b3440d850b03f600d417a82df00a2253c2f294bd0112061401f85e111b6471c319817502aa12dc4c7405185b2170419c85cb0e121c1c38986550c36198433f90a306520d8427c8e97051e078c07682b500a113a62e084e88dcf266427b87830d921b9c2854749933216e47f793548dcf07ec8794391a272480211ec9990b720e442ae899d28c6266411e89a107221594488855d133a13dc7f783ea847b0e442b289110aba26742b6899f1332174c2eb853311f2257c0ff82af252a1b44364864d0dda08f437383c320a20c6416746e78ada16044cf43918ada0e44373874922a626823a4c99912de0e444be83830e92261c2df8869a44221a23a4c749220715c44ce4749933225bc1c8897d09aa19f44c746e7933225bc4be8383133e257c22a839324590e461c8846b131e16cc22f896f0ada26643a481210226044423788db0ae226742b383e917d21b9c35a90b102a2055449e824b06690e463a4812122064ddc1c583911d4a041c88653778ada4ddc2a0896f0ada267c4af843708aa426a9bbd103008e440c8a9839706d60bbc2eb51b5802646d28b9c5412119431e01f80a29fdf07fc47c4f8ba2fa456c750c2df05e93a5e16d82dd124a52d449e42e585ca00a242ac19d0661197610988548b4319742d08e968cbb197411982311ffd19767f782352039033e06480cd019e3a1a15dc22f1d410786064828f03c200b41318235057619741014f1d85de0cd2757c5bf221119f623184f7070614241f4867c9d4712f473bc047091528fe2338f8a90734ddc19a43338abe093c199832f0b6203f478e85588cbf0fb41bb46398546097a31ac5c5042613e20d9d0a3067245ca0d8d005209a08bc81140c18b761a02033c11100cd02961198f4a80cf28fc41c80670c1206cc1a184dd014a098406094de831706c431c865e81830304018818a814b28fc41c80670c120294a6f46099d5e04dc7b140a5814a12f40d084f129b60f3426e8343147e06cc0d084bd09e220e403380a50062182413380e324363ddc09b94451d451826060818b811a182431c81b1031a062c7b340a5a18e019c41c81a1097a13c40d98a3f068613742fe863529a61c1413480a5139e08d41e68e76a9a706848ccc2f306b518d60608a3f1072019c0d9834309ba062c09b81b10c6a3aba863c1a1147e20e403384bd09e206cca6990c68c6b18d4179860523321c12a6fc2f30e09534e1dd94daa18f17f40d080c1068613741ad82f30e0a466405286090c7206c40c591328e0b431c74a40a5818246643828609014a18e40d845fd9eb204dc7534067a47a019c0d085fc8c6f00841cb45fd897a13c4a6d835b082606d602394d280cf0d0c26e81b3018206d431b85fd034212f42788a3f07760f340338ec29e5f03a40ab4839834206cc0608a3f0686137441c81b50c6e17f479794dd81de051418691de9e5f12f427885e506b6104ca6c83bb079a019c758483981de067c09a88389cfb07d412b44939cfa04dc79741b3834212f424981b307760d64a6dc5e5082653620d9c49302de05b451f81a1068612f426e923d021a041c1ab8359061a164407194db23be06caa6dc19d2472462490e80b704ea0b42a6cc59129af038c22c54d3a3d60e5a41cc4cf0259019e01580668367030473e8f2f0056062c09b88390365124e0d08492a997158c2b08b67011634a2194c2d9065146268c4921ca99306740b154a192f252166c2811f17ed28fe0d084bd079f0f3c2784a078abe4f2a46fca3f11be06bc503546993c627141098a3e854307bc150822481ef03dca504f2181b207621b6c36d077101460288f208327158c142400b8602064c027800aa86b0fc490053d1828a4dc6077812ea6bb0a941154127824e053a872c30f21c9485616d9214a1cb0b6c084920f021a011418290e506ad4a062dc92810b3a166c9a94f0b8b5e3c2c259419385fa0c040c98122a6534dc42415311886e0dfc1f2c57b07ca1422961c475093949fe29583daa41f0c348f243a989ee1b3437283a90a1518a616c920f067218a43458328a4db4ca42a25215861e4852934c5df034e44f2001c2910005094e1298249018d494e2b08565059d029e02680a6a3f307c4114478f810a0204141878ea18f04dc7a14e9d819201a2457c2d31d2122b60aa9180915702dc2af85630aed229e74c80c6914b201c21c87e890ab0b6417e4839a18e019a3fbc61b0cc60c023d7c37908620f5a3a3c3bf21191cae91f85168d33069479a4201a4a601a2090c7af024208044578009224e21522d4c5bd1f0913e616c833905f910fe36486e124860ea68c581fb047e0a12100c201114e16f42e5870f0db2048402c80570ad622ac27d851525860d7616d830a856f047c7a642018ada048615b81210ba622ba090c35d0fee002442a82b7115a229402d80550b82172c9ae870f0be215f42bd82b5086220e41ec831706f21d1c934812104010d76456805900ae47e416d88af06ba0c1a15bd27f115a002442a8533115e) (ReplayFast.packedGroup 6 0xe4423c8115008e00fc3fd464f80fa193a019c03329ea3b327a4c0df03b138c624e80ef27f52d86109811f06012976150832e8fa709540fc47d1aaba174c7a48b230bae0c6c410890b14ba14bc5b082130fa22d649e8811f1e8639d47a5823525ee3d623e8cf4916be14bc5b08b231c62297410985d706362d5c3e88013004e553c1cc8f3d23922d541c190268fa33d2429785d706360bbc3e987d10452452c081810f00524cf41b793faa297175c7a48b2314ba14bc5b082130636242c18c8b45139e06947df84cf03a93d268a58f492aba2d9452e813510420d0c16782b52aca2cc47538ffd0462406cab4c2a12439559615a8b230672413aaaec31123c9452e912890a9c6338c47a4d2cb168938c60888343229604344e7810702261f4c3e891470bae0bbc52e8f4916ca0b3c71884691bc6556e29d85d29c63242c0d282b5069e19fc591956516b24dc408f8e310bc13d2617791470222043448589cf022615842ad91292ab62d649b88f49283645227a4cb23023e29745b0821316aa2d8c5ad854907d22cc44b683f904563d228a5d23d2ab915260aa81a50672452c2a48328aabb04444e78b5d2aca1a145ad85d7063255745a25567890a1792ab2c5b916bd558e1f48f410a8955860aa8328aabf13d476e555baab6175aaaec1a90bba17843199541260e504c598555b88d21f4c3e88311020e043408982ef27f6378caacc36f076506d60da93c2aaaf16ecaaac5df1e5545068a082fcaaa7177c16c861aa86b0ad452e52dd8dde1b2c9dc4ff79fee16bca1a527b85860d626c3cd871a6e0dfc6be4f69826e39ba2d6c4f50b8616b27a7c4d91c753cf6290935c9d37016c74d4e939da63da2044d2dd24f62b4a019c08929ea3cf41348f4e806300ac01880331d2555461b783b0aa9f004c0118114a6eb02bc9ba527ba4f64b741be8ac0aa9b043c0818d8eaa97011c38f52dda5ba49ea050c0d301413ed61fd8420852f0c5c17a4145852e0a647da412ba7a2051426c812a9f1f01fc7c75549815202c40eb554784824f72aa2c5a30a114cf607a933ca21b197488693b899e30b6c9278cf0aa87158c3425541917a452aa9fc0f102c94d8e01f9362832b03c40ca8164aa7b034ca9dc03f013954e61b783b49f6f08fc14345f783aa3f421a5c339214617dc1a54fab804e3a0e15182569cff39fc7d58e8304623eda7d5c235045e3a0273fcfaf1cfe08cc7d547ff8ac61ffa008c0230022082aa9bc03b00e52df65be850aaa6b157c1278288aa6710e42bd55318ac242caa97c339034a071aa96c563058e1652a95c5c7113554a62d190beaa4f01149074f5f834a3d7aa92c30f23c9453e16d830f229d51060318eb09e130b6c907830d28820c0a77dcba9173610e45ba426584ca3c3c77d82631e11548e0ce915885cf0b8c173532d858e0d5275cd50107863ae2716c1af09c138ae7158e2d265954862b1856508b10f9627a83e4aa2b0164a8a551f81c61172a8ec6091fa122de23088b6aa37157c12785589fef0fc48ee48cb8aca232a079c2f501e600fc0c2809d09860452132c2652072099c7ff426584d209947fb4429897210a2a8cd50f25b5545e0578224aa2b079c205551389560592a3fc4592a22437a8b0c58928fd086e10d802d22c1544622c84bf08b9543e2af828aaa07038ca81550d8662097aa85c5290b69542629385b4aa0f154c2da550587920ec274ec2331d39540e14f80baa3830ef48e053c983ea097a053c0cb014d494600a83b081f703e407d5161a2c201a28cfc05501b602ea205c36b24a1067e0cf812c80eb0f4c03a418d88164f220c5d19f068a06340c547ff8ac21ffaa80d5011d6a0f048455501877a0efc75f54f38bb653caa7fc2f529fb011408a54fb868a3f12a7cc235201d53de27a8516a9eb53d413382631d9d53d676482651e7d53ce2ee85df191d48ce919852b004e0ee296bd2d71c3953c6024839aa07702fc81d5005a00a408c1188eb089df13bc38b54ef833a12ac0b34fd7938a53ba79ccf391fae3f024e2c9c5035e069c4de49c5955606944e254ef91f223b40d488d4a9db03f40b154eb81ba01d275bc3c1077a3adaa74c1a9229549e616c833924f1539e12090329047177c2ed8822a9cb176c89e54e38872139aa70c24129bf0ac40d9512b8e3618c40b84f05a14e44ac8514ee18482021c04080850106022c7828ee107d20554411481d8bba177c40e51cb810202148e5489391263e12a6dc5dd27aa131444394d38b764a12a41c081010a46726cdc3e91b361282a3ac55f07cd4d462dc93509f9b1a2c8514f5d9f9a04dc7ae4f8f885e3e3aa31c5df03524ef2a22c39b07b14f6e2ed8680a6ef009423b94c924014d9e9b3824b27c54d9e014816127b5085e127821726ab0a2499bc0d50139496e1c1881aa45b43f41ad5183934210e44bc517f80d203fe8c180fea2731ec43e54fe981963fa210dc1df0462086a886c5f50db9440e8bf914ca18318342844415882a47fa017c0cb005d3fbe6fb83e92182169c99b4df787d237da74bc24f04aa082a5cfc31929850cb619690a92799263e19c90a3068e08fc9b34987856a08f619c836080a326642b8899d0bb608f42b6899f11f201442dc8319129e0ad437844e9973e09aa1b0c5df21a108f627489250ada267c4cc88f91342429c1b0870f122217c42b6899f047a))))) (q (q (q (ReplayFast.packedGroup 6 0x2ac09a84cf03b120ce05a80ab026a076426787e5228639f43f8889b0fd91f9609a80b5015620bc08881d08f9b1f943e641c785f2071a417c05700aa54723e6c05700aa1f32415c05700aa053a3f2c5d7268a02d405587e503b207440888009109a450c41587e68fcb015c02c8309021a21342eb934500121f9c3f2882b8012429c384869d099e490442847e5816a02ac08481d68f9b053ca8e873c8f5f015c7b1906300b20be481047978f4e49043d1473b90561f3439d87af0a721e5a39dc73b0bad1f363e687978f5e1cec05b80ab00b201543cb82d3202d1f363e6873b0a66211441d91430fca170485f84f70ae220fa407c05900aa3a423e6c7af0e7602dc055805900aa07ec45787968f5f1ebc2b6883c8f5f1ebc3f2873b22851ebe2b5883f09f61cec0558059001a00643cb824304264ee48b08583236e1b5441d843f04151cee415873b10861ebc89388448f5f1e5c3d7873b108615b441e80b5229a1c24364883b254e1f342b1880f257a20ca407c82b0e76210c2b6883d0f2e453438486c910764a9c3e6869d00b601549c5882f088654041eb9403106d1ebe415873b108615b441e8055089a20ec27a9599108a16f402d83d706f23b4239dc797101e1cec42287af106a578c2668837299e0434419480f8e7621143d788350b7e172c38485b7063e474ca62880eabc71cec3d780b50242136c42288350b7e172c38886c125fe20bc384869d105648d4af147af8e762114415805b00aa135441b84cf02424b2441985d10e121c4434e86c120da1ebc26f473b89ca1cec26788348e7720ac8a9883d00b2015c188831b0fca455439d55e3906a490441955e180b2015c1ae831eabbf08d474f55999056113402a85352b31577625e921aab87057caeb92092b86123aaebc5b308f2095419a50958b724caa760d3d9298539f62df85c10fe11d1e2f18e7c8bd717ac7608747212950fe2338c0e9d7716c42d9943f0a593ade2a0852c9cfb15641518e7c8bd717ac75b8ebaab7756ec623843918ad56ee21a843b18d156e6a1486eb8dd615f2947d5bb0af545be8b7849c8cbb0ce432e928f229954662b580c697d3206c9158be884d75464141407f8cb609aa003c1e7007601fcadc95d7000e54da1ded08f212e0ef484d55db856a2ae2aecc4672545575e03f81432a6d57567e58f0f02de3e7a9cbc3e9272d574e15682b51751493e2dc85bb1b950b96a0a82e48d0f41e483e8f190d0e41fa03fc07f028601fc15292fb000f0b6c003504388ce33627b8c5b508f311e423b80289dab30dc68b833919613b4e1b9924e9d273b4c7498f711da901fe01d9169015e49c406e807f0a4214ac1ea4f71880a3dc203fc3d1294901f603e807f2085574658f8a6f05622ad2ae7c14301de01b409655cd8bae44a49e18469021a0c448f18e30ab97066427855c9890e43aaae3c4fb1b35443e90d844d221d57162ee932aa8e751cc9df51ff883647faae1c3f305d55706127832e852b330c50f81a91ab5078e0f1829504894676127919ca383430c1814687a3821a1c8f647d981020a0c3ec5301810a4c02adfcd231af20e046cc55bd815a1172addc3ff0a8956e6a8b807082eb015401c8174ab6f14dc83b4edb81163b6aadac5b300b61272ad9c30d298522f645e930696fb0ab40ff8b7ca6c30e0c9b08edcaac7119c0aa9562902f13d440b55b1849a07e28a0d141069156be1c086f8ab5b069c31655ab835256a60aa8668ab4f0554a7655a58b725312ad1c3392b4343a431a5291a9da4a4431a4669867219a4a7653fd8b724da28b7c36507650af621c85808187030c8b782bc8d734ff435c94be8c6f003c31b559f867219c2acec22724fa0a74141559b87662322338c15508c60ca63388328ab33016c1ee882aab2f11a4459851b093906460c8818f1ecd5656234923a80eb037403a559385a60a0aa76c3390651058ea76911d02c556460d48f2a93e706bc0d289f29483282467f8a41034a2672471c99f12ae06a447151f59c3247d452a557f91ae27f40d78a16a993532425940fd81fa05a2a9ed1d72afd04ae077812aa6ef0fb49bb5513a7b22e7a15dc235057547860cc91e086c710bc1b151c1885a4702a80c5652275064e1638192a937158ca4d4ea3830254f20cac1790329066e2348ea282d7066c0b5441581ae1052892c02122491be62dd86f8874f0ef41d342c18ac60b02254c5b7095144562ed9114820b13140825349897e13c2841c19d01e205fca894eb9aa023ae48414a09a692069c0d78a08a6934d244aa558f8b72518a98dc5df263521a61c18868ab1b44148a853ada75a1aec35e86c90e1609b440b53f5a7ea3e12444c1a91111562e26190deab130a9c21885808b3313d445b85991db9561e0da85d6914f12ec45355858b7248a2ac1c56320c1560619c8f26aaff433c063557d8b8e0e8c27a82130a2d55ee2dc9579856a4ef2abbc43b256955d608f93feaae7171432e50f1a1e24a9a8bbd177215955c61d683d6aadf01ac04880e4a35b0f7c8d683dca7234a9c9c8866aaadb08840fc4f2785b23c9aab5d1bf21565596077812ca6671a0c1719332a547055495154f58a82012a8dcc3790905452e27a93b8a16f0b648dc50938b7213d487888169d733ae48494f5d88d63b3602291b29d573d747554271811642dc13847fb8b7216ec698439187e2) (ReplayFast.packedGroup 6 0x215c2df926b1eee40c4761929d023e032410d41ab88621ca432c818d0f7e016c02b80590a5a2324978830b1cfa50720c6c05b00ae0164394809d0a5a23242b885d325e2071c0bc80090e7602ac02a88630eb61cb444a83db07ba06348f092cf0616202c179811f1e863d9c7b98f6f1e6e077c19e833b085e06ac3094729813a1eda32cc09d038e002439d805b00aa19642b685d310b61d3c46283dd0efe10c409081af09ce1af43ee870b10f642b4964888c8cb31edc298948c813b1e743b987c3291a071c05a80ab0a6a1ecc27a86590f1a027486781d11dbe139232cc7bf016e02ac16981c70e5e1cec02d805700aa4b8c3c285fd0e5219dc21886c90cb20f5a04ed48d0f6614d43df809d0fca1eea04ec0b701560b4c0bc800d0abe204404e82f3051520462af80ab140e116c830946a8fcb16e402d80550bb64f6c376857b08620f5c1bc932a8f3b1dcc2e987c28f0b1cec02b8055056217f430747738ee61eca3bfc05b00aa2de23b9d14d0e221b043b9877f164a016c02a948d0f7e0f5c218844d02424abc273477f838e1cba3b9c0090f32453438486c909ea14241bc85790b92144402d80550a720f6a3b5c05900aa08d41178e9e83af14e42d041c782f20c3c0bc800903ae071c18d8862838f1dcc0e3858903ae071c00487730fce17042e587090e1e1b2432588570ed60a9c004879903f6427c94a878510b51dae00481d70f32016402a94ae838f00240eb87730fce071c00487990e7649842e080b70032172c389867f27d20ce4408921d0ad609620e3c00903ae1e643b987e70b821724055800d0ac61dfc2e587090d921e741458109261602740e3876a8f3b00240fd88570a7a4a543c2c56910b91dfe00487e70b82016402a85a103f6215c2e587090d924a542b5885c8ee704340eb800910be1f9c39d8135016e02ac3cc82d3056a002442f87990b82172402d805900aa006c00683990a82414c82b901d1d524dac21682131fd11dc62ee86fe83af075c2ffc2f302f1076e1bc914883af02dc0ed80ab05a6075c2ff805900aa1dc42db85c90b82172c384810d0f464f6c2d0877f10fd1dc60eb8179021a0c6c44241db8e7604240eb810d0ee617fc41988850b82016402a87a30ee204840ed81a91cfe0a9c8c2477f8ae214e23bcc45b28d51d8e04c85650515075e08487630bfe429c389867f0ef2075c924873b00b2015c80d8f5905f20d1a3bcc76303ae17fc39d8779038e0484a95877f099e1e9a3bfc4cf1121071e39d805900ae13740d481db1f7e071c79b47798ebe0ad43c2476383ae17fc0bc876306361de405b80ab00b21f0c16994468ef3234439d82b50f851d8e0eb85ff02f21d8c18d88c48ec716ec3b18533249223443bc87c28efb38fc8d447798e760ad402c8057203639547ac82f929a91d8e23e805b00aa0f741ed843106f21d8c22094668ec705e4090848306361a7496f900a83af20cc0eb883d0bfe1df40eb87628ee354c441d476380b6015485387090d3a1d8c298886708861dc23b1c05b00aa46e41ed41d78efa17fc3b181d70e7601643bc844d088604840ed879d035220da3bcc05b00aa1dc61eb837910691daea98812083af1d8c419877d0bfe04d4004873b0156016c02c805510de110c2b088b90f86084c1eb81d72a6204840d493911d0240ec2f291ff1dd1075e05a80ab2a62075a3b1c8330f12016c02a877d0ee21de422185ff0b8a1cec8a687090d920f5c1bc875f24ce3dac32e877f0ec6487c3b5477d88fa0ff441d81210bfe05e43f2831b0efa211442188c4908b14c4a33477d80b601543c4877d106a14c49a148438e7620fe85387110d8252fa41ec56d118920ee226946a8fcb17fc0bc831b0b8a0ff423e805b00b20154a35844d0242076c17987e507b60de441a92df0f8620de1098fbe906b4a2c24147e5889a076c090805900aa164c3f28e7f0f8621a43d947e58e7606a496f88690ef117fe3f285ff0fe220cc40587cd8b7e1f32419c31b02f117fe3f2848d0bfd1f9639d812109ca202c08687ed0fba52fc08487668eeb441427045ff899e1fc20bcc5d702f217fc3f2875b0e8216dc96487430b7e20cc8a487750e8920ce2eb81790fca1d6c2ff874125921d0c2df83790e961fbe842874f0ae2499c3a947e5821a17fc8a187af0fd91f362db84cd0fe61dd62e585dd22f517fe0bc87cd0bae1cec02b80550eea1d6c2ff87e5029e06843f7846308c2228426588948fdf1fbc1a448198d4213d495447ef80b6015433b869d08fe0de41eb844110de0e0c45c47e58bae1dd40bc875b0212175c3ba81790eb6076c41545ff816a016402b830910160ce4413855502120544a9f878909aa22542ff8121269a4c1a2ffc0b7015617fa3bac1790fca1dd4090946d099e1d0a3f2c7750242450ca36810900aa015c0a787e50e7602dc05584cf0fe20ce440c85ff0aa91f9639d81a1069219e438585cb099e39f23bad1430fde51b439d8179034206a43ba882b0e6a429c384869d02f24ae426a87448eeb1d0c084877482f305e4417468986723aaa0bcc7e5026a1f342eb80b50156016c02b805503b205e44428689112a56d426582f5114247840fd846307ae0de423f944f11711a262eb81790d12047c8a1880a82f302d4055813503a205e40d0873b106620d42aa85c10b961c44311813b023e521c40c4835816a)) (q (ReplayFast.packedGroup 6 0x17e621788952592221426a92b9114110be0e3833f014a10bc3a18735259213543a08745214e1c2434e906d0bf2131c39f83830e9517e639a85c1038217e2217c1cd016a17fc21792c909b510be2ff80a50c26131c0e68121038e10bc3f687f3220a137c452856d0cb21ff2217c05700aa060c217951c8c270cfc00b800d022917fe0e3833f014a073405a80ab09aa12ec3f885ff03a610ba2ffc0b50156015c02a84bb03a6547219fc1c7013a0c5c02a8057029e068408681cd024217fc442833f112a490434e9272867f027418b810d0bfe2214405805500ae053c0d081cd0242138435d869d0902117c8c988c504260cfa2ffc09d062e015402b814f034204340e6812109c21af438590a70fba1fb2298c1a11151029629880a5039a048405a80ab021a184c9e1811103a617fa309c5312286029408681cd016a02ac02b805506f2184c92b951c8c271d2c3ad87350b821fba2ffc05b00ae0154a8e83d70eb61d0c2188eae8be7047c74945318a6217cc29c80a52592073405a84db08d60bbc95b45f3a23614c605281cd0156016c02c805507b60f741c7845b0a6216442d04531801a006474c820a814b02ac0e680b5014a14c40e9809d062e0734055800d003217cc2f2820b1d3217fa2f9c1cd0156027402c8055101e40142f982c70bca17fe2b287788be702dc05585f28a63029400b800d022a027402b8055062e053a19fc0592041006e00d855f0aca0fda0e0c0b5002e13540b28554814b14c405291430f5e202a052c531039a0484442809d067e07040d08351014a135445084e10d7605e634e92b8814b1d6c44a81c702f20292298c33f034207343ba8120867f04240e380b70156016c02a801b001a179419f85310eb61d042e085cb0e1217fc30982d10b2215842c794448c27433c3a5938b0e7d17fe1ac809c8bf34a6439b4531905e071c19f842f8bf2184a19fc80b0fda0cfca3687f0867f1354a0b87f2867748c406342fd85b2084419f82fc839b073419d8e99089a158c91e85fe86770734226833b039a113402d80550036003400c85e52a6248c4105877f0a62163c283880f28d60f5c17784870b69073604e81cd061a450c0e6c42f039a1d9c3fc809d03921ca426085e50abe433c3f48801099a1fcc33e81110fd91ca640387f9013a02dc055805900ae0154006801905a21f1c105835b055e07fc73f8f3f1d1e0c5c09b8734839b10bc0e687f9039a10bc394880b0e5a17942af88010e67176c436472d896a12f425f87f30fda1fa4231838327d519662de85ce839b196439681cd0e5205b400b800d022a016402a84bd0bca09f4a4b472d839a05b4217805b00ae005c00691e51016045496387cd0fe11ca63968729016e02ac168842f013a483c2f2880710161f1c3fc84bf055e16dc0ff87e91c8e09c2396c00d0032082a394c0b701560b44396809d061a02dc05582d1001a05b404d842f100e202c3e382af0e521fa40458f0c8e5b016402a800d0032082c74847298f8e1574400947b0ff11966186809c885f02743d78317085e1d5c3ad84cd0e8a429c38786d90e121abc2e084cf0e8619642b88753147e4a7439f82af097e437c39946598e9e4ee427a874a885f139404e87af026a02ac02d80550bf2184c0e484ed21a60f5c1bc84cf112a222c85390bd085d184e02c805700aa0bcc73f85fd0ed61c122fcc09d00ae01541a892cf05e622fc96a8e7489cb1ebc04e805900ae015427240a580ae01540528e7489cb047c73a8f4b05e622fa217c81b1ed6223c2af87d6867b060c95241cd813a015c02a81cd029d071e92e809c8357005c0068135022905e608f880a813b05e4179809d038e05e405b80b500aa06ac74a876b067a3a9a0d5c1ab013a071c0bc80b7016a08cc217833da5da0cf20d5c1ab013a071c05b80b500b24b3c7f686070ed6406a19ec5f909ca0cf405b92490c02486caee85ff897e51aa2fcc73b035604840d780b5038e02ac0ec809d00aa17e2272c1ab013a071c00480b50156015427281d9253617e674492cf0bfe08c47d844e5867a071c05b80b5002e003427285f9249218042f4860709e212f408a45f9813a071c02a85f909ca06ac004873b016a02ac75382b510be17a40e8876f034a3a222fcc1790bf20bcc21745f9813a05e402c876b04664b62052c05900ae02947ac44e5813a1cec0bc9261055a02ac05b82cd00aa0bcc753842f813a01647fe823120350cf604e8179016e02ac02c8055067a0b34272433d816e071c217809d016a181c19e85ff00b201547d98e8b04623f0219ec73b035606bc09081a5067a158c9e5877f261510be19e856303560274004873b00b2015421791a30b2a435c80181a527961dba272c2f30b4110be0d5809d038e1cec05a80ab00b2015409081d9035e400a19ec05900aa027405b80ab05a617fc2d041ab813a071c39d80b70156016402a800d00321d2c19e8fad035616840fd820b0ac6157c3ab94650ea506ae0d581c70e961cf404e873b0a6a14cc3ab874f056a10bc3999001254d10be0e3873d035614cc455833d835613940e3873d0bca435419dc4bf097a51aa0d5c179038e0c7c8e987370bbe21b43ad418da2d617e474e409d82f2002404e818d038e1edcaf085330f31063632c809d038e002402d805900ae015439485710a5a23240c681ab07ba1cf442f88512262) (q (ReplayFast.packedGroup 6 0x182604e886c8bff0024ad9426d81a209b46968d351a62153e1f4935086132e446a7426d8ff6034418487fb013a1c0437f86cd0e160e0c40d8edd04da35ba19fd0a717b90c266a582eb813a4a12076c67d1899034617580ed2ab613f4068819d24aa16d2076c57106120cfc07683830a9e35346b594771dba167443445f9a8ee441a2a7c383220e1b343879477229a354a298c023132113b69c5878285d715c417544e5813a0ad4868833906222f4a255c09d26550baeaad82ea885f055408f8f2885d715c417583099a3a34a468c86591a450bae1758309067f34cc69c831d8b7a10ba184c537072603b41c18fa3061212ac1c1833f02aa0c72255cd7126be35a218ec31d1436130422a8d5708724232226c5712ab510be04e8f848613354c9af8d4c85d715c4aad82d10ae2027418485710726027429b80ed05d60e0c8208fa3067e0c8c83d433f98b24d7c629431d813a4252184cd290b52348a175cd390b5234ca168c54f0bc9048627a90c081db02746b285a91abd02d61c1932a80af06a402b409d813a048407680b5099a229c90e855509563a6419642bb84262b1205ac0b50242027415d82dd26f6155485492b70ba50aee07692170139053e89f848081db048404e82dd20b20cc41978333065902d607685db016a34d42ed93e11add041669c8dad1ac902d609084cd00120aec09084b71efa11ac04e848b008e0d9c17580b502be49dc08240b58242043415d80b50bb60754722814f07e24ea215dc10d024212dc7be846b016a02742ed848f096613340ea81611c8a0b74089814f039b16d40e3c0092349053e5048d5880b3016430741218bba053c0908d530ba617742ed8d4f0ae214ea0e0c5a3056a1bac9dc414f8bba176c2b58d4e824317742ed8d4f024215ac6a841218b36177405a8cb9253a0ad455e40b5801202742ed859b0bba4f6405a84cd09a6353c0908d530ad615cc6a880bb253a073c97e40b58bba02d40908d530bb6353c6a4859b0ad6354494e85cb054e1c441ac86c1287904860049513013902d6004809d2a2602d4076c56b1cd215c429b40b58012135c26a809d27b2176c2cd8d5901da02d46b788a903420d64161853f1cd102d6004809d27b202d4a6140ed801213542ed84d7013a15b47608d6d01da35bc05ac31d0626176c4b28d4317c204c405a40ed8b3603b4908929c81f70024a8940ed8bb635648bb8d42816b047c719409d8bba177c626809d0bbe176c62a856b0bbe176c62a85dd189a02d405bc55d227502d62ef95bb09ba115473340aba81a54ca04ec4cd189d016633d85f127ed015e273940d214901562ee90c880370e3433340198012043ca47401781be4c3a006c0fb0259002604e80090632175c004c01b00121f0c397800d0242071c3c890a70e121c4434e8623002e1e9c8e2924102761e8c0d381110ebd005e006800900361cbc3e181c70f22429c38886c10b82005c05587a2802f048408891510ebd003600c801b00121cbc3e18055013a016402b800d0f46005c0d0835106121e4496495750f4d005e004800d0f4612f43e18055054e577427887bf08624bba006c09d00121f0c006830d0f2217042e784cd0f55003604e801b002e003423e811503920024417872e8157173c05a401b803602ac00487a70b7e172c384869d021a1e5a055c4cf013a0c5c090801b001202ac298882a8157071c05540a588c221f202dc3171dc90156004805b0f8602dc090843100ae015407680a503821cbc0a781a126310706090805700aa182498c40ed8242027418680ab221102de00487c3013a016c2188019089a1efc05b830d0156507205bc09d09da0d6a052d1430155016e00480190036016c02a83d7016e1e8c1bc80a5286e1e9a052c0a50f4502de1bc87b325921e9c2df90ad24ce1c243dd86c9220e15c43db40b589aa1eaa055c5c10f21029626a81c70f224a343d5401b80121f0a00cd48d001302949a280a50012071c3f385c100322134853870b0b6e1d642d286fe8033002405281c70fce16dc85387090036006434280ed10a5006e00d80b5013a029405580b7058e473c7fc81ab8ada14f205bc0a50012215c00d80b5038e1f9c09090a70e121b24055885f08ba150405b885d035607ec921857110b506ae8068439239e212205bc5c100b2015493582bb253902d60908009014a071c3f385c1257e157c2b285632262212442b854110be49ac21c81fb2019006e00480a5038e1f9c2e080ab00b2015425e85e500323a642af85650036548442b85412262212493384f7217e07ec2d0900d04fe0ffc2028f1e8033002405281c70fce498405a80b701560b44052805900aa003400c820b0a82168205ac0090ab6215c5bf9130814b029419f81c1016a06ac0e684b70e8a177496941cd867e06ac05a81c1039a048485687090d3a16fc02d80550e8244041bc83d7086244220d5c0b50382073409081c7215a1c4436087090d3a02940d5842f09ca49043f6442f8242131425b91510eed06ae85687110d821c1c353846722a24444a368767098a1fb205ac1c1091a0cfc05281cd016a136c3ad84b7097606aa0e0c42f112a0cfc3ad81cd02424b2426a8885114217e43c481c12b5a209a2fcc42f112a4b2444284d51142118c0e680a5098e21bc2fc869b0d3a44b435d85ff09420fa42b588cc8bff21bc09092ff11a1) (ReplayFast.packedGroup 6 0x1a7c36b92a70112441a3cec7fb013a1dcc69f4799813a35949698d3e8f2f12ec918478987062e34a5f8a0e8dc715ac1b046d79a4622dc6a043878d7638b21b0c77725960d8469b8d310dae18c4068849f0ff6027465a86e30dfe1b0c3c48d351036515401a83872a022d5a1c3cb9304820e1c9844789813a15c4699909506f215741f884b9279e442a1b0c77725961b5c3bb80d10ff61b8c1b08cc31ab654043cb43618eee175c37187890c621ddc1b08cbd13fa32ecad286bb063645444a443618dc618c43fd836101a2540436b47898dc61b5c3bb87fb219e1e246618d5b0f2f2d942eb87910636259a3c8c09d158d1e2636b863101a21fec04e87890f22178432d90cf168a43342ae8aa3198207fc12093ec8f231fec31886d70dc6433c1b0478d89ea170c7324361813a1a0435d86ed06c250442be8b5d068a13821b0c09d24be50d41b04789813a1c6c35192410f0b135469f46d78dae1e0e96587768daf18c436b87831a6e361c804478381a21fec04e84cd0d021bb43c1809d0ff6034436b84d50dfe1a7c3c28cb3116e32da3c2c6d701a2133426a87fb013a1bfc34f86810d761e1468f8e2d297e256c0848a0e8f0b22dc97f8d3c8f07346465a8d2f2bb60af236bc7fb0dae32f23bbc0d10ff61dac69c809d0dfe1a7c26a92411a8d1dce37f869f24811dae394809d28b91d2e6948d71020a357421c91728dc71334068433f813a1bfc38588590bfe0cfa36bc09d0e0217c43718d628c631b5c318800910262e7a318cc510c621fec068874b188e15b4629809d2a021dcc546474b989230e42668c4f27161aec26a94bf189627b423084bb289648c462a46318dae4b2c318474587061d06910873d8d764bfa318cc5701a21fec318809d187254043a5463198ae314462480d10726311c2668455189e10e41c1908a85d7158489d40d18e7a4b2c39e80d10c620bac6968c49196a472450881550ada34cc55c92910ed51c9e27a877685d71d143a0873d0c621fec17591470ada1c9c65c8a151a92353455e8bd90352568a3a7c21322811c9e231874f0e4e32fc5e089fd0eff13d42e28eac8e4f1c9c3bccd5717be56ac50d472788c6027427a872702aa1ddc5ed95ad244a24823bbc2d90b8a1dd68d894ec8e4f02744df89df05b21714393863485d70bac6264773a1e22cc23b7c09d1e551d1606891c90c611d06318953101a118c639e92cb0e8234dc65a80d1189234b43fd86310e8a2d5a3b5d14717a91d4e8ca83028e8b1d4c65a4631813a15942f290cf097e284438d8d2f0c6253a23a0c73d01a21fec3a087448ea70274a084741813a1d4c3a08d5119722d6c8a38bd90672497a3a0c76b0e82330c5b2914717c60ce493c8d6d0aba43343388a1e8e83118c04e92a30e8202744e7941113f91d063a090cd0aba1dbc5a2911519811dbe04e833924be2d8ca2a81fb0fa11d06231809d2546451c04e8bc128221d023b5c09d1ac632f4a088b5e8ea70274130856521661d4c65c87431a92451c3b3cbd90ebf0ce49b447538aca42cc8678753143e356cad6922512cd1d4e23190cf013a1d4c951875b813a27f44df8757867253523a9c565216609848a38bc10e822f6c0d495568e9f28646aa95ad244a25823a2cc571872027434086770e8a1d2ea088b308e8b159486790b313da313c0d4901915191d0e5ad90cf14291d0659190cf13bd1cf639e87fb0e7f0c7469c473d8e7a354c34bc09d0d2d1cf63fd82ea8e77159404c82888e6b1fec18e472f8be225bc2be4729813a21b46b246e38afa0ad456046d78ff6316418ec09d0f910c4e35192b884db0ad456440d180121fec068826d0e5e15ac18e8d251a3a212c6238d191a421b5c1898bd28daf118c36b87351a451b5e37184f70b8a1b5a18ec0d10e5e15ac18e8d2d18921ca469843138626530a39ac52f232d1cbe13680d10ff61cbc68e8d191a42118c2b58d250e761cd49b98d2280ff4a9c0ff82ad00fe1b4239dcc4717a61cdc8948d228e6f0b647fd4735813a1bfc361924303f65572397c26d01a21fec18e8d2d0ad634d439791291a651cbe6248cb52196119c69583e9013a1cbc855895d099e34bc0d78703264e1c84896832328091cbe6248cb5013a2f5437f86650c6a2ae2255c56d1a650c7613680d10ff60c742b584ab1a9e1cb61c18b9089570e0c33e84ab2252359a18ec56d1a96357c2b58d6109f60fa404e8dee84db0344136831c8dc7212c16c85ff17a51b5e04e86d70bda1b8c363918b252a08fc12081fb03262d5218ec56d1a520c746914729801234d427b884f1b36119c6958f4f015a37dc0aa90bb142117369ae84a1842640c2136c26d1a9634b46a98d73013a4fd2136c7fb013a173413694611a6a34e41f4871b0d6a12842cf8f84864b13dc1f4846307064e5c45b86f90d420c949a046eb87d22fa2136c0d10ff61bac69c826d0ad234ca375d4610b9b03443fd8d3108c615ac184d0cb1ac109b62de809d0b9903b6a4c85b481a3034413680ed188e349418492cb1965184e23181552572503c34d44e58012530a184cd211a4e1fec5c885d709ca0222076c0d10ff6184c0768d2d1ae60c2232cc461274103b6309854f01a209b407687fb1ada196404e85d7158a0ad4868831106722f8232cd2cb1981184e06887fb1a6235846a58463219503b662a8c5101da3122136c26d1a52)))) (q (q (ReplayFast.packedGroup 6 0x1e9e85384d50f1213249c6847f2462353c5ec85a728e51dce3fd809d1aaa564450c43eb8e8613541f58105271a354a1f5c7730c0e03443a1844d2a320424004844d01a20b740ac93d9230e158c2b780bb01220a2c10381fb050e043c03987a705ca13cc1f547a787260a8418f9069292e02223b9c607089a0344a8c80090e86034426a8d4b1a4211349ec856f05ba056405d85631d32461c048877307f20a2c6b083e905e641c23a1c44d0ff61f0c3a1844d0ac2181c86687fb013a51b43bbc7a71ab91d0e3bb844d0ff61d0c3e1c7d71a8d1d0e04e846127261f5c6944697916a136a303c44d0c0e32f434b9531099615ac3a18cb28d2f181c65b8461197a113424086a10d9a1a5c25f90df0ada2d1465f92a715451a5e303844d197a32dc23084810d421b346598383220e1fa2303c60701a2113434b87ef2a620e4c26787c2900f353433e8d66900313d49b047dd941e1f7450a47c3aa6215b43e18d411a3613d41c185090d9e1a8c23f8463099a34ea3e1c56f0ada54c491284cd0f861fe618893328f8708ac3e183830ff2248447789630ffb084c81347f9a242440440c8bde8c671b549dc460781a2113434b87ef143248944b081a50c0e18ca3f9d3b90a8a1fc637086d48c0f490435286250276045c08f860717b91fbe2b784c10ba646f49ec86308fd315b465f47d7813a1a0437f8709260a45342b68d408d2f1134a9887fb013a1c6c3518697020a11fc231873f899a354a396c4c10bd248c424a46f59aca02749698633899e34fa226c7fb089a34dc65a86330dea1cfc9128a11196a1cb44ae46f59a6e03440848d2f2a7a34644ae81af157210e415a85810dea1dbe36094e28e5b027434086770f5e2ae2319c44d01a2133c69587fb013a133469684672859181e16e9236889b1cb42268cbd0c0e32ec319922513fa25240d3809d21fd18ce2268607198632f431980d08e87330433e8cb88c6732eca9e87451965181e2268cbd01a21d0c5a28633070632cc85984cf0aba32dc66092410d421b3430392948c6718cc35086cd1ed62a8a3a1c743216a32ca3a1ccbd070618cc35086cd243e206c6604633a48211fc65b8463099632e2303c1ff15451136303844d0ff618cc6ad82950edd18ce3969225089a03443fd87430c651eee0d4860e8e87027434086770e86257c47781a920311d0e04e87be8c67181c22686330ff60274abf87432566273a3a1c2612a0226fc3eb87428c6718cc303844d0e5a0e4c22a92250f7602743fd86810dda1fa44ad895f11de1fb615a82bc8fd302743fd80d10f7f0694a09912a8f770754abf8a0f142e0e0c21c8fd88dc70b7442a46338c0e1eec396444d8c0e1cb406886e3143e358c9128967034a113485984cf0aba35146b6924109ee1a8435286e50c4a51cc89b8be2889b48944b38a1f1ac6349c3198d4509963544226867d1ad918ce0d292410d4a1894319817102a204ec341811f17c51b8e39686070ff61b8c25f90df099e02743408677244a1efc4858b930c1e1f9e21887e5834213c23dfc09d0d0219dc38d86a30f7e0694307924116b11efe04e871b0d46490450946e38ff61efc371869f2482133c68d47bf8c0e1cb43dd87fb013a0e0c3f2871b0dfe1a8c36184cf0f7d1f9639686070f760e0c06887fb013a1bfc34f921f099e2e448808d428fbb19f450e47bb943248944b0809d018219dc56087af856a1e460d2834e8c0f03443fd87af2a7a1eec3038d5b0212259c3ee879116c91f7600482dd1a4e218408780ed1ada19f46a8815f09763c2c19a824b1ee1181e39680d10f5e54f43dd83930c0e113406347cd8a065052303c2dd02b204244b6953d01da181c26a87cd156e34743ebc2b508c619b43c347cd8e8a1f1e6ac867d1a91181e8a381310f8e347c68d8bd312b62adc08f81af056a3d643038f368f8f0e0c3a28f6d1a7a257c08f8bda81db002408793d905ba157c12792092b86056c0e380ed0ab11eee068953d1ac635546908439021225840d794e30d7e17c456082b50afd1ebe39687af0f76451c068810909820d8426787fb013a1c6c37f86a30d861efc1c18d1b0f872f4c890895a8f7f44045ac8f6b15751eee50380d109820d8426787fb013a1c6c35184cd24821eca3dbcb5516b22c8c4858383023e3db23d9cd1b1a8619f469d47af899e34fc06882dd02121ecc3d78bdc8f67042489089608f5f0c443d5c68301ee0c12396c7fb013a1cb439ac7c919891cb639687830ff61cd46ae809d0f4f564451047858352027416e860f16ce0cbc127823f231a35ba3a5c54103aa55fc7f1431d8ff61e0c22a8393063a1d2a3b9c2dd02fe4822396c78301a254f43c1872d072611543b9874b09aa13b4a0b8d1c8ee735946b18cbd1aaa1dcc6904783899e1cb63d3872c8eef34fca368d648ee710e4a178ac08e5b18246a346e3813a1bfa318c0091bb10d8686f91d7092903463c180d1196a34c4318877706c21fec04e856d1a662ae437f86c30cca490c31a81fb2aba2f52068c0d109aa034437184b90f0a0d843fd856b0f4e1cb2371c0d109aa1e14318836101a21fec37187ab0ada1dcc65b8d431576350403f950116b11eae3fd83610eee1e1437191290f561cb668d872d1a851eae23087fb013a1bfc94186c307060224adf92a71d322d523c2c0d10f0a1e9e3fd8773813a1dca3d1c6ff0d86) (ReplayFast.packedGroup 6 0x3eba275c5b91872133c2668cb71972119c2e38ead09ee15c4660434984da32f42dc809d0e690a56234884c84db09b42eb831b0ff609b41f591470692315c14a8d5b12ce287c5f1844d0cd235140aa84d51aa10d26136914709d61fec1f5875b0f3a16e4ad283490cee0ce449087af14e913ae3fd83eb09d613543fc479d813a31443ce8c4e8eb727b450c89df0b721d6a3fdc7fb04d9201e2d9923a8ff7133426783eb228e1fe43fd8c5712ce287c5f185491aa11fee2dc87fb100e16e404e86ff2b4a199433b884f056a53543c883391241213e4778abb2b0229d2403c09d12662a340d295788ff727b446b89bf13be284c15a833923b656023fccc51143225846a5854917b909b61f587f30e5216e43048c591ae235741368a208fe7133426783eb0dea1f742dc809d0c1231646a395d91aa51f76267809d14424b4c50947c98a823f8a3e3c8931ae11ede04e85b90d021bb47c285bf27ee2d623d9c15508ce37d23d1c6091ae11e162dc809d0f921a046ae86770f091e760d490fe84db09b4a314789942e235c2268a128693027434086770692434414a82b51fad065e0cb81308f074f24143472d826e3f2411a8fb088073f6ca688fde8803100c396840107fe3c42396d065080a3c4a201cf1520de100c833471f89a6456236bc4d922b11a5e40580ec8c635624308460784824f7499d93f68b0b2d745918b59089a242a2a3c5fd1f9113ae6288cbd1aaa2f7469f8961089b0ce40d790e91e4d0fae0888090857715c412d40d5848206ca068c0d505a50246068809101f60aea18ec4d30586530441342bb81a2024415d831d01a202441f582bb81a2024442b831701a2113415d84cf1a5e34e44ae958d0ba22844388953d0d8213aa226c09101a206f415d844d1a5513ae6978d3725fe3462226c2bb12ba034404893d90a8217fc2aa8bd5023e416c7bb42bb81a2024415d8783063b0c742b682dd037a14f442a921d27b20b0c1ac856b03a60384057952d2a9e09621f5c4cd063a1554269953e863b161418e82c72a310c769ec8359278e06e441342bb81a202440de831d057603449ec953d07d6136426a84eb01760b7490e855526620594854832d21f2008c01285b50666149428343eb81a202449ec85ff243a155482d854105423ddc840903105f22f94a368bd6837b4f6490e831706aa0d5c14d81bd039602ea184c1cf09e10aee068809127b217fc02d921d0aaa416c15d84bf2166437c2ae90890a8240c48408f7705f218245f242bb8122034426793d90bfe016c2aa905b057648741c985410542423c81890811eee0e0c17c8bd2857734fc5ee8961023e15047bb40ed898218c2048c2bb196a0c246978d31089a03443fd809d012254f407640919a5e027404880edab222842048cd1915721b8c2b7884f013a04244ae941916ae158c076856d23fa34d46998d2d07d202ec3d38091050e0a2c11f81fb270e481a184c309057634c422683eb01a112ae27a844a87d71cb45088cb52a622ae468c856b1a6a13dc2258b571d3212d469687f907d20fac5ea444b81162df21f5c56d0fe634ca1c3c08b1de10c2622682bb1a721fec1848709013a1a02184d14d09550aee15d844d0ff6027418491cd09724a1465c4309857632f404e8cb30706305215dc44d0c0e0aec06886e3239a12e49ec856f01760e1ca9e856d0ff602741f586ff0d021b0c34f86bb0612112ca5f8a1b254e273a225d2b915790fae06886e3239a12e49ec856f01760e1ca9e87fb013a35545608a1916be06a49bc4387889615849ec82dd0f4e0254145919d2706082438f842086134ae46a442bb8c0e113406887fb05760c241c3856b09aa027434086bb0fba52fc1f5438789aa546408486e327b215bc05d856301da1e9c048856d05160a1c0fd823f07d6151c4ad8d1d08c619b41c345478706201c27a850d0d8e1b3c36f86a320da151c6a743eb8f8e347a184c7fb1aaa34841f584d50992352c918846306110fae56087fb013a042426a89611a960faca0c8b5e87d7348406886e327b215bc05d87fb0ac603b43d380910ada35841438d5f07d213ec9d542bb8c0e0fac22687fb0f3a0aec04e856d0dfe1a04361869f0d761b5c3c4910685770e4c06886e302121a5c098912905761edc3fd809d0f450aee2b7912904561b8c08481310ac603b48fe87b308c2217415d8ab712b6455469142bb8706512c40382bb204d21765e9944b17c1002600495d690b70024980485980123dc223cc00908f1215e0048ec085cb0024172485380124cf2428c0091b1d21360048de290970024aa64849801233c2422c00924f5210e0048f4e88170024205483d8012540a41dc00926cd20d60048fe690670024990482f80124622415c00927c5200e0048802904f002471d4813801252c20dbc009036d2046004949e901f0024752480b80124e223f7c0092901111600484448fd3002484847c3801244921d2c00907491e9e00491868eef002490141bb801206ea229c00908a51dce00491fa8587002416146f380121bca05dc00901751d0e00490ae80530024014446f801211ba1f5c3eb01a2181ca9e87fb013a1ddc068844d0c0e0faca9e87fb013a1bfc340870b0d7645343a194bf0ada286a3a1c56d1aad0fae3038743089a03443fd809d07d61dcc37f86810e061c2c34f86bb0dbe1e9c6ae94bf1441)) (q (ReplayFast.packedGroup 6 0xcaa048c091259605ca04ec1f504b902460b99147012209b40b181730a6e133435684b71d323df4235856f05ba48940898f5d1fe24ebc2da833103aa028c083958726e21f440a888510d3216e404e8aa319764e044a489fd03fe069c799409d813a1b6c39388bd03651c9e04e8a172832235a36dc09d157e56444df4699997a28646aa8d210c5f06a41c345858b724aaa161c2dd0dc60b0a29bc1630dc6024416e8111058754fc19841b39aae2afc69e8bdb12be084c08f869882c705cc8a381b3058605cc1368091244a14dc23584d709aa3d74098856d23f2058c65f8aa317824e045a2821303fe3cea0b1c09104da05cc29b84d50ada0b0c0d986db244a135c7ae862f0b72058c2b090cd0ad61c9c3a5858516ba355c03f8d5882c709b4048853709ae15ac25b846b0222058c9d484b28c5f04c461c8c4f17562a345988933189607fc15681af023e3ccc7a48f3e8a6f02440b992250db606cc161826d0ece14dc2b681110c5e1c9c65c873f178114de0b9826d0122174c29b84c32b9918be3b392250b7215b408887270c5e1ca42c2d463055a1612394cd571a921ca45ed453784da024416181b30db61d9c0b981110a6d1d9e2dc809d18722eac5468b3103fe0ab42f0864d213e15b462946db82e609b404884bd0db518be4df8abd02aa18ba19dcb6f254d06ce161826d02e632f46288b5f158206cc8a38bdc83670ab419c8347036619e412086651ac218d42b48d5e8587024413681730586550c19d474b8b72027455f8fd71e551cfe0aa873f0e5218ba393c9fd0f12277a19dc22d2b063a64261833b228e14de2dc809d0ada14dc2b5872719721d9c6a4472787f214dc2dc81550e7e1c9c2eb8469063647e40ea874b0ed64a441098cb3198232ec4a483e9034e3eea3b5c09d15461d7c55f474b8b722f045ed8bd314ea2f84a3181a928aa0fa41178fba8e4f05542dc862f0e521c9a39fc779197d1ca60aa85b925221dfc2338cb68e4f0274aec8bd68c5f16e404e8aa314ea2aec56184670e4d14de2dc809d13fa286c4df89df09df4a4c31a433b8b723134546856d18a61dc427a86c30d96142c0fd93b92aba2eaa161c7851ac232f4048826d2b0628641618d55035205cc2b18c51275e3a643428d211a960fe40aa83e90cd22f7485581d529de3dfa161c09104da08b625e8e9882e705cc29b84ef04da0244161856b223e1dac5b393af1a520cec510808b1aba15b46b5810d1e1248744b4905b17ca08b4564853d034e084c79c80a11e0513be136853709de02420b9c26d01224ebc0b943eb88ce3ab20b9c76b0e7e2d9c1f58a211a52022c3f98d5d18b235941368091021a25a439481a71aa605540b9862f0ad61b947c48d6e8e7f1dac62c8d650b72219429b826d01220274aa18563058e560c6a98a210d2615acaec8d47108611a405780d30f050b0e9ec84bd099a48c488f84d3058645b4a9f44ef8d263a642b693af0a7a13bca96472988d612dc9d4810729911bd61208f9a8c13090498a44a782aa119c3a5432b87d2119c0aa832b094d14de30480910a6e04344b446adab060cee262833a8c131ca413685b70a6e02743408709229a15b44b1453784da024429b86090dea1ab46b28cc505ba1cfc23485b509e64f342dc85630d0a473c6a98d290ad61e646b7473f9aba06942dc809d0e7e351c6ae85630ad61a148e78d6f1aa634a43cec3e924e91e661f492190eb708fc19746f58c121ab46ae8cc51aca16e404e86f50e7f2d9ca0c8ac88deb14dc30486ad1aba35942dc8c59198a09b4048809d1d3212dc6a9815511791ab613685b70a6e182404e871b0d021b04384914d0ada45446ab46098dea024426784bd0a6e09b474c86092a6248f4918873f198a532c0d284cd1ade34a46a38d5308ce0fa4a0986ad094d1cfe267873e8c131bd43ad84cd0a6e316430484cf1a8e2d9c1368d5308ce1e146b7874b2a6234a23c2c56b04d91d6e26786f50e7e09b23a5cf411f111cfe2dc87d6867f0554358426d84da4b2c19f473584263e5c8f98f4c8c13055439f433f8f46182404e833f0b721c04366873516ce2b240ff92a728aa35ac2b88d6e8e6b0cfc2dc809d0e0609b443285ff17ca1c042f88ac90e6a35ac2ba85710afa35bc1539455231a0d640fd823f03321ddc14147358da6452a13ac555243a12f42f284cd04ea06541ac453787d618245104349a8f21b1a19fcd650b6e0cfc136c09107d609b41a487350ba6330c65e85b913fa0274551853b0a6e2d1415781ff04e2515465992c1198114de2eb831b1292451c37182dd0ba602444fe85710a6e075465d81a70e9646acacb474ba70204c479b45379982175c18d9147097a133c26690df270255ac65c83f90a6e32ca39ac091021a0d2466283eb13fa252439a81d51976069c3e44735813a133c9698cb686930d24394c10d01210d261f5826d0692174c29d82dd0aaa42a495b453787d23dca1a4c3490f4513ae29b8fe2869309b41f583490e521e143a54349813a1f1c04883eb04da12f426785e50f321f742dc809d0dfe1c0438586e509d6498c3db8f850692157c2ce85bf28e6350a275c09d0f7e25a21a4cbe5215a2f5a136c26d244a0d22136c26d1292330c65e85b907d627f4048809d0692175c2e9914717822a8c29d84eb03aa32ec0d3913d281632cc26190df168a0b3c15781ff05e6) (q (ReplayFast.packedGroup 6 0x2cfa4ebc5c9063e43cc90e87d1808a47da3d7cf5f068e272415689d68caf17042e587090cae1f44a6646578e66172418f90f303f64a04683434d892a17042e587130cfe1c1c33087090e66195c1a68ac30f5e28745608a51158a5604a9784cf14652b1663b938b2a62319a528c7330b9217da3d7c7af067254bc1a382b514a11ebe4fc87af19592b0e54e952f13912b062e4831f0e661254318434d892a172418f90f304120d34546c11501e215522fbc31f0bed0d362e4831f0e66125432b90f30412081c0fd956927b218c4237834d151a25842e480910a8254dca204a8da5022c3a1a6c5c10b961c4c33f87110c4629040ea8a8d27fe04fc7dc823305f20d3232bc6570fa2498a32bc7330b82172c384869d0cae338492092b919d6135467a46578e6617042e587090b920c7c8798d070412081c0fd82dd10821b2408392430f123432318c563247a17de52085f6892b2b1431885c10b961c4c33f87090e6604445638657092a2b04561833919422cfc0ff880495874fa45d28346958329b458d8a9d056252d224ac49505ba0cc40af85cf1bf9195e2e4831f0e6617042e587090e2619fc3188ac523920444563865715862c3c5ce82ad27d20ce45608ca095871254561938b16e6319c19c93e8958f371c5728b81092a4fa419c8c76958b1ccc31885c9063e2b1c0888ac50aca4bac2e08ae51ba20ad48c281af21663702562c5c10b961c2c2db8ac50ee237f456b9262958b17042e587130cfe1c245618ac52716369415a9185068e06bc19c8d9318ce13042f290f304ee4872562c5c10b961c2c2db8ac50ee213346db4ac7ab061ccc2f48631239217042e5870b0b6e2b1456387711f0a37f456bd37b0d712b1e2e085cb0e221b04384938b1c5a364a562c5b71b821dc40d78db7290e4dec63b4ac395ca4e2c56b46318b821ccc3188b5115860b3c2e4831f0e662ac455d8d1295872b0c68346318e66341c3998ac51a2617042e5870f0be21c24364811119c24e2c9108cd106f218c40fd850b0b4e3c5a562c7331a0e1ccc2e08ac38b961c240888ce1271647246684ac1a1e648740fd9470957f06945054abd933610e44b94abb855e412a55cc11f14c52ade1d793fa802f1d8c00b873a954723cc43488f0951b07547eb8fd0947b219c1038018944335dc21c8dbc896b12d474c4a1f84263ee2408c6111022232a318c6310ec5287652389a52a5e32823dfc7bf0229286e650886918cd286626c80ba942f047c50a40f9825e04c492580f9004602e4a864a15a7a23dda509c5db0dfd282e50581af1485237646e934b261a33ea1b0c4c706c11f6604287d88cbb16f432e4a118b3654a21b4c3692b91057607091e0804b00940ae4a0f8b6e493a504c5df254510262ed84088c7f177caa042018b8a4432026c04d040100ae015863e80a7014c7c74a0585b653fa1d3c0c5074d27f62ed918c8b5b16e42d6421b8462086a10bc55f042d000e119800290774f6441d482ba7b220aa2a5c73b0a96482a46eca0511ba06bc51e49ed808e471a4efc4ff0a021a3a4e7ca2d248228ca0c5d07920a2062c7ed49bf87ee1e8a4c8c94910d925be1b58967808e0e6a4b2d4f310d9258e23493fa92c30e2c91d478990a21e224afd28708e221324aec4672aa50cb690e832d0aa9256e8218cd69293177c2cd85a50bb61d6463b4933834e50221c5c38b0d1d24862ef85db0ff638bc4fc808b18cd242e24588ef88da1a3a46bc1c9098203c40c348d188c61be2466c461118b554c384465fa572375a1c4c4ff07560e2423b865e917f452491a87a307160fda45eca6105622a9a45cc5c114f522be61385c11cb63e120e7c1cf0aea02ea455c5db0149229e26985750e8522962df85c118191ffe16e87fe914317042de8c2491370f741ef83ab07351ffe139832e8fd3377408f899a837302b40dc819d0ffd071642180ad038a1fa244ac4fb07d21822449c5df0bb62a722cfc59f1f09224642f8f848b3f167c2e085bd17fe2fc49c98c2490bf16f442f488f804a005408a488d98c6320451f8c8a91170eb4442c4691c6121fe1c186f890f7009423993fa90df214c71847498b661d22433c2f5021e203a432c2dd21e6484c1974863802253f2430c1a92635182616c860890bf16fc2e08c0890bb0b7c3474857a1e6043418f484f899a1c7a424ce9b1d75028e16c80a2906b072c3f447fb8bbe176c59f42e781ee0b9c185429da4fa0a723fcd3bf24fa1bca3f9c1bf02291f765b884808faf40f4a7d9036854b0a942bb47d18bbe176c62042a5854a0c2a14ec227053a0a123e4c0af08b51f1e937913508b51f0e46f81a50352266a19bd3bf21120cda3dfd119037d1ede00383da8f57009c00a820a8d73177c35c460b85b6182a3d1c46b096e1e66a6480f109651e2623785b48f0b11ac2da478388de20d23bcc451017506de0db80bb0f4e55ba3b5c3ab08f6542a009c013041200fc1604767802a1f0a3a5c04b01211a3e089868e85c70b8c3d543098e860c2405d473f81e205a2394c36f07b51a3e0838028866f0b8c18584d301ee04b419b80230d1d1c9e07684d30e851bce171868301ee0c2a36dc47910911ae62ed8ca08d5b055435c469985b60c3c37982f48a6f11cc426432b81e20452136cec3295e53e48be905e8367069ca714173888e4d220b1cf671d6604dc7ea40a38482) (ReplayFast.packedGroup 6 0x38842ed84f72b5d0acea8f932f06b509d627d820082cf16e4a1c413f827e111c13a84cf0b4e4b2c52982750ca20acc18689b31c2e069ca6e8e171c4e470c6d3843914a611a461a8b1d09aa127470383ad09b2388c90b91f909c6059c1098caf0d76055471a94c48ca34b2c13a8651099e385a328d2cb0ca2374a0a7c3ad093a117c0a791508ca3169c96589b305660c3413a812b14a6135470395ad195e0b7419892172152464a315c2f5008a438a310c529060d0ace965862a839f229c27895cb039d09d62d392cb136637c446785ff186a047c52991211ba6188415988cf0bfe48f461a85c7099a159c70382751732055465746218b4e4b2c46785ff0c4230d2322c29f0aed18ae46784e48c4326cc5298e171be2069c08f813b0c4a1b148a8461f827613d431086d9277116ae4d58c2d023e37a22d3d223119e13e618b84e489cf177c43e4447827e111c232d223062e4a22223c13f259626cc6b78b1d00c615044108ec2878b201c17a43a5887649a209fc13f1a29066e96e9532827f48940cd8d13074a33fc52081d5027e3f441888bcd15620f1466884391fc21f247f185331a1a08ac41b43c5a3864f449ab8f36827f0e940ea8a4119fe25540cd8d131fa20c44179954f179a2ac41e28cd10872538c7f086bd0f92187c992813f0e5a04ea1e2cd071f622ac40ff8fe316a214cc2b2829d106e34321d2c19b22a634348a383a519a2341c4008ce1078a108e25e85d308d24f0c1e38e30878b34345e68ab104264d5c9b88f4b1e7a3dda1d2c19b228e2f348a98d0d1a26210425f8edf26ea0e9486f8ab1045651245a8419ba44a108c6608d130336334421b9147099e2ac44aa935726e23ddc89980751ee9066e21184bf12aa3304683819b19c220541c0868d1562018c99487e70789066e25f8d131082451c0cd935726e2437c5a882cf172e2ac20cdc5d70ba6066c1778107052a14ea211cd071982344c67f843b244a33fc6608a4103aa139c35d881519c225546608113156201cc0318e88828f0e3c15990b5028d0d362238ef485ff1d8c39d829b2791078e665838319b5002e0058733023a002c3998c1f179a0bf44f38c270ba21c24315930702a21554ad28bba82af457404d844909e1054e5d78bb709da2eb2005c1530016498c2668e5280174e8c00581530b82172c3849263100a17740ab81ff099a2bf20abc4cd1329054e2e087510b961c4c33f800b2746055c0a981e3148e2e7470681a90cd62c3a0f1c5c10b961c24402810d03c607fc8978ae483c744bc5c041538b82002c06381530d723e120a9d3a30016031c2e085cb0e1220147c285df0ff607fc54e400b8e1a1594859800a8247020494f400b85fa09849d18157026a1d44005810d024617042e587070cc21c2434e8655107e370464c82d9067253b485184f905fe108c0a981e30ca249043224171835222a2091c5c10b961c1c33087090caa27e42ef82d9067253b485184f925a60bfc21180e903c619d4091400b8ea24e8c38682fd02ae0d3400585c10b961c2c38481711b821a742db86ff27f213549208dde82e317042e587090c5606a42aa815102e1002e5238a2d1392042c2e085cb0e0e1984384869d0d9248841c2837b145a1e0416e85c1026a273c95c9241090228e42d385ab08ca12e428581fd00160404109895f14951d469d185c1069a44bc670470da74617042e5870902ae043434e92630bba1c346bd8d8b09aa49046c0470da74617042e5870902ae043493185a30b6e531436487510e1a13342d185dd27e23b746fe475198ee3b74650470da746055c17e870d021a17042e587090ea2498c0ab877921e607ec50888ae8ef305249f08dc1035239123a8ca25148e4e2c516470da74633442e081571a0e04344348ce08caf118c462465384263c0a327c507106517de19c936509f106de3bc81b6828f110476f915d028e13342fb84208c6321a46304375804a11e4247885906ea00a230bc33922e917de87d83d68967339c4ad44958bb613dc2848b8f0bd90f8e2ed84f721810d360868156868f0ba4125832e85fb04240ab42b3897a48d48ab838f088211b4ae584f10e1a3ed2122c0c718e1055e3998157150a2f3449585d10e2619fc1228b2d0cd606bc08e8c1e848b1ccc0ab824511322eea122c73302ae24ac5428bcd0ba21c4c33f85c9063e09144f38791056a30cc8798555041218c419542458e66055c2e8870902223004613938b219e2fca0abc7330b920c7c2e085cb0e2619fc1a6895511fe055c48b82ad27d20ce44a1956910ca48742aa829b20b63d5a0abc733069a255447f85c10b961c4c33f87090caa172418f815711c209144a1833929da521c1a3815514820ad44c984b513610916399834d0b82172c384869d0566260412292b92a56264c265898a85671ccc1a685c9063e1d542e085cb0e121b2416e90f3022607ec1038107134a490c3c489aa848b172418f8733069a255447f85f702af09843a885c10b961c4c33f87070cc21c24357865502da12544a182d9067253b427c8f0505fa0bfc1a38423041e08fc12280e9054e0acc32886530f8a193c30b862712ea048c0ab83e3214112563aa85c10b961c2434e8111130243cc1038019134a4ae49c5899312ea12ec0af847707da12ca1a6c5c10b961c4c33f8733092a0d3432b87af0672275c56189f926de)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x10c00a87af11de199c02180150f5e23bc0218319002a48ec22a826c82f7044c177878881b70bcc021406584b20242021c015021a208402140498a7a256a021c043002a03cc918848901e6010c024856912b5012607980430bae05ea021c049241e0054021822d05ea019406d84bd0bca0b7c347838d0ace160c83b4065802a036c1e280498086019400a80db043a012425e8b2902ae09ea10ec0db043a22a40328015247616bc236923d0b064f044ad427b8ac21a141a6406580860054032804904160bc424390ec80cb005406d804300c908b69ec87ca80cb48ec23685af0bae3c242a088a927820ed40328090843b010c78440db8086005406d920f05ea43cc16f87cb0d1e09ec9d7821d06ca122404885e50b06012c2c8871706b5087683b827b002a02449d7810d045a087213dc01501b60bd416f8043241e43cc3e5868f04f60d941c692cb058b024422a94f48527246c5ca8b2f16862e2c19f89d884f7036c00a82f50b66199c22a89f884db150412cd08f1d860f0c84d40db81e600549d780431652096400a804312b6044c06d425981e600549d780430f560964024839684b3010c00a80f32292044c105825921ce0d6a12cc58f0bca1214877422d8b1a164ca51896906b503ce2eb928881b7465406d4043a65a010c29d91972b6d010e00a804302260bd499680f3097a42d411640f3802a010c089932d05ea03cc2f18565045b16cc90792cb0916150431b884881e70bd416f85b321e60434a5e80f3050a4f24419835281e7044c08682c5266e03cc86f4043802a096411680430a761764adb4259a65a010c10380150a76256c5fc8091009611542b282048087010c00a82070412021c08382f10f11081624482048087010c1aa42358a82065e34680908087081c00a82c704fa09ec021923d032e08d413e8209091210941cb83650e9508d622a8411040b0e347d0868e832f005413d819708aa024402582f12aa1065e261842680870b1c02141959e763d141338eca80df01bc4104015802a20840378014814342746d48dd528fa386200ac0a10ad600520bdc5690a7902861a188e1241e1194aa792cb118a3b0c136900f005a02847f1867506a2420482f829303c2411c150903102f60be40cb8f7682f7081453a8a8914f229ec1c094368143119496588c511c23b0caa7920f04da026e9b88f77026e23d4479946d1205010e2eb8540802b20fc410883f10c6553c11a801502f6026c16e832f0aaa0654021409b802a08d441f8863241e553c12c809b0b4202820c9ca571572239a04dc235107e218c907954f0326026c12cc56d0451064e31c8192832b54b4a4d91bb1d3105ee11a8863241e20fcaa789e7002a1a4ca57809b014302842ca85610726022484740a1907e08d4050839313624732050c83f002a0284048409b90c6005441f823505960244a57817b0096026c1b283b08137012c8b1908f01121084928809a82f716444aa80a189fe52da00ac83f2a9e05ec4e8801505ba0cc41978043832a09642668832802b27440bd883f10c6553c907823504ba27b41a8852313ae02444d58f0701a6028404d8417002a010c03845238452089429180b9106602444c99531131527b641f8863046a0d544f6859313f3087404849e7a2fa0d624ebc9d7258a3a541198ffc93af406caef8fec919b233453684fb14d527461ab83190a7a15b411a49cf808e27264478398936310440bb48cd94de298c52c8a5714c216dc42f88cd0b9526ae5348a6d02ce29820bdc83f10c6553c11a8193293626ac0698e990c721554078817a93571a4c11a486385e6218a4cad4b70121218e431907693170e4c75c4863907e262c43149938b1a25a24c5c83f04124b2c29e85190fe5260675c809092d3435c391495b90f2024241fc317107e41da4aac411072520fe18b883f06a924ae5378a6328da298241fc5890469201e41f8e9e846b08d44038820846b08d41a1880711c2483caa788c51d8641dc09f826d11fe2a145798a15026e55d248bc0470fe52386a5288c5a5961502403c8070a8208d41a185c9027d22be4c089a5132651444ba48a9a2b60d52453c343027d21e61db94b690cb0d9402544ff876e0ec427f80150fe508d6399823490830bbc664483fa04e0efc8144833815e02e40e9406f862e01ba403c31720ed1f9e2f5809081b7082c01381ed278101c61d88eb880df00e4037807101b60d6a316cb3316da27443168b688f8b1b2434e9295090221e2032c0651d611ebe18693d9064d1e060458ece8ef3159c9d984208be7240c57b8a890be62b6a346d0751d620f0c83544e7ab4a1e1a223cbb7222a2c8211ac44725961a346a38d3912d24904352862509ce0c34564937117ca047c09e954f05e63d0c11882351e9645f47ac44e79a72351c2308779140a03c4273868318b11de64b48d4726e225ec5f24751823e2bda396cde713521c3608f8c2a8d8b36c408f8c048d1b4b2c33a830d26e2150434686c50e1a3dda389cadb07d22c02386c70d02ce379a386c461023e4e7461546c5931a4e7c4d4468d930a36c450b8c048ceb4b2c94446718da61a6a335c9a1023e308a223c05b088d169e1208b8489c729246528c2b0ce237fa223d223062e0acc83984471aba37146f08461273a3842223c44708760242223d0e5037a35c461b8df31baa32c423085c705b2) (ReplayFast.packedGroup 6 0x19653e89b914fe29e447495ad14e1010e032801505b600ac0219215032f18ac182414187ce10d2021c1412b16010a0a0cf0900cb00ac1aa80650086072c0a0808501024f643e58769032d05060a08235005606d40228725056606aa0dac02b056606d20e5c043046a0504a8f81cb001e020404387250841072e01584e4836b00ac17a81b5035505060158355046a07b40a085230029050611a814105e207b40e5853f2a9626520a0c23503da072c015801505ea16cc0a0835b2a3e07820f6c00f004202a49ec87cb227251fc2a083990fcd072e00a802b058a072c17a8045115209640f6852d0b120d520e5c0150b660b849fd83570396210a162c01500560b14022825903da079c75b42c585ea150475d425985e2214c42681011c6108d6021802b002a130c8e68259032e08d49178365002a08d491784c3239a044c1d984c3071a1eac16291f1012a51fa1b2c4c3032e0bd408981b505660b1620f84210aca15743bc915e846b0ebc11a4197a7b2065c3e5423593be217445941978aca3e82021c02b0bae065c16d804306de0ecc00a802b032e549c021823521ca0a5616d87f30c56188211ac2db06de11a429283b283c314fc3a5404380860b120cbc02b0bae065a0bbc455011205dc845419783c2010c0cb853f0056043422a8015046a0b7416f82fb01221a3c44283650d1908d60cb95590086065c29f81d388aa1d2a0cbc02b032e005402184550226041c0e982f1052a18dc11a41d382264cdc0158f8b08aa005417a82df0a82074c802868f072e1e84043840084b3041c00a810d12c505060a0849c832f065c0f0c0430789074e1d78eba832f043401581d303c20b7c083810d0086115401580150d1e096429f888506ca065a12cc469156d07860838113021a010c22a802b002a0bd42a081d3052a4bcc80b809102ee426a0e9c0a90162074c1ad413188d23b32021c043058e3c2409841b5808e3a6a098c04300cb0b2c00a82c7045a210a021c3550057010c00a8131005642cc0f081c9098e13c4071806509a2132c41788d703690786021916d005506d68ac8f24805704c402184c7239a0c642a0802b0122547c12c8111021e21941cc402b8056010c08882ef2a9500ae18c81310086131c8e68541061a0d0c82f82f30a823b0c0b6900f03c202448238259054240c422e802b01263c8a098c0430262010c0da841706a21304212d4d909e1105e0da8319002a010ca13858d078b150421241b5808604c40218111036a105c18c81b50a7a147c4c041b5802a133c02193c708ad010e0da80430a6e122c3d78317078a00522c6c7af0a450f161778047139e041c1c68295078914de209920c80cb10648e840438916019402180150a6e1644267951e8a6f010c07187af002a210ca8845238596210a0dac0150a460e4c24481b48a47122c0328043002a038c267845689ff1c4c58e448b863214f42b6854088cb4b4411892cc886f43d4718443589fa1052213c8fb1546240a021c2f30085109622a84178726019220ad2050a6e00a2208c4fd1165010e021819d899e0052021c317033a011c4e4819d008e0c6417780430f5e0054083838d239e4ebc14a84130a820f161d9874a833b0c641ac819d265e06ae2a08064833b0d6418b88330632010c3d7856103561dcc2ca417782ee10d421d8ad882ef2c2421b8ad080870d6418b830d02820c64021954f02ee10944eb808920f23db481382f914ea29dc53f8a89275a2a02021c3590e2e0c340a08113020e005423482ef0f5e0c6414a853d22de019200ac043002a04244104043a596010c0238015022210440ce839901220d940258413219906762089077002a010c088810f05de47a2098c1110725026e76c8f691de1010e00a81110086042420a84c721be433409881c90ef62304a21830d26e210642248541030e3b0c7f182f3033a026c0c986fb295d04c620880650262104400a8415098e437c1e24131808656f420a80150212433420c8411098e437c90781312a3e064a20ac0150222010c20a81c9288611642a080e31d86423c8cc905f29f2022220ac04308aa0194208c0430a8105ee6b88d2908723572021c01502f6044402191cd072505ee021801500cf131426383928087010c033817b1d320f163d5834d012105ee00a80670222010c2f28091296e15848478089246652ba06dc0710121019e88d8043878a00540218091030652cc1ad4043a59614f43d78015098a12ec081884b05de161c0488eb906de3c6a00ac015021a208406d8015021a010c1868107025e10540bd80670f5e4ebc20884171d321a3c2f783650e9616440c9442593ce20cc1124417802a122420ac06702f60f162b6895a82f702440bd8067002a0f14208d3af23690f1600a80430f5e23bc0bd8107078a39dc8f58028878b0054244817a86a7240c3a88a8882f705ec03380150086009c16f831906a612148de807086a74ed429e417b80860c6400a87af0a7a041c0bd406780ce0242136c85b03f1019e00a806706a6122413692e52369064e791905f201e3b0c7bb826929f2064a136c06705be0d4c00a826d00962fe424393b486a7019c013826d069b0ec4a5b426d84da010a13dca77043b047c566406781220054089801500861ebc083821d04da00a41b2838d0096105402584551e4643740338fe284db0c642a0421d8122)) (q (ReplayFast.packedGroup 6 0xc12536c41f03aa53cc3ed888514da16e43818ad715921b7c715808b1b4631acaa38da696b3233c3c588290fc221c477088a296af2e2c0528b8496ab3f3438145a58bba177c2d2835718be1edc63741ab8f161d7441488471176228c0d281aa87eb0fd42ac4b51a4de0f7a5a2c38321292cfe6d48dd528c23822598cdff29a6372a596cb2d0b7229f2596ca250d0222149dd48d186ca342c5e88d1119aa33946228cf9070613d42e282d911a111d623a911c96530e0c2e284f511a1275639089d51da91ed650787b4931b26344974b25980a36c463d844d1b892c8e5df8c2b165e30647c48c34931b251c16c898c96430d946028dbb1b62373c6e58c7b161e4f5c44ac2d90ce616b2259c36516a62f446888cd519ca31142598cf91a2a17142dd8894961f30146e98b85072a31ea286c50d24ca13d4711498d925e25e44d7898d130a171443fc4f508c221fa563c1d516a628345e88ac719a92b5e4428f2b14892b267958b9a8c5f18bc4ac4ac799da20bc0458ec691032cbc4408b9a8d632fdc6c286b11b192b162ef9368958727ac51b89fb089a2912560cd9718d62fdc2268d8495732d4c5068bd119aa33b46228cf90146345254ec1a515392ade4ec8a53222a2922317c91b12f2239431789a0954747d41c3470d8e1a379a54ec9eb146e56044fd4a859c4e36a461b8df31752295470480a3196129f668588dd145929ee74c8563030a0a2a53ad3d3141e03cc27b86810dfe1c0c28986ed0d3e1b7c424928f1afd29c61f78dca8f3b345466a8ced105e340c3ce8cf894db367c6ff8de71c3e1e747084a519d464d8c2784513a12a144a31bc6371497177c2ed8cae8c6f283c2f0870113aa19cc36681af0c6e384470b925b1b891f6e3ed8d16948f2e9c77d94e517351f6e3ed8d0a8efb22143be4a398b721c82519ca49034a28b66ff8a49194a56a46154a25934223944e89368943b384470b8dc527ce512a50bc947136a246c497895929c226ca432c8651a15285664e83391845277e4ef87b094232dd45d18b8510022e82502c4630f6d1ec692f87b10e4127e621c888893db37fc6f389a90d6230aa4f3ccb1136a345c61b8df3089a38624f2c57304ad1ed668587b519c9277e4ea888513a127562f087210cfe183c5a18339165d21964328e1093a3251c19c892e8f631ec448d49c985ba48240be95349373085c01f953480033bc47868e6f1e023b640008f1893630dac78d49ab807e04522c1c5832795264ea798f84931f4dfc2e5498b87b626524c4c50726450dde23c83768cbf490432f43af875e1a3a4c0cda11bd622dc6e649698da61c0a454c1af115120fe7be883e8a2b13d428a412188c60e0c090496390da17742ef87bb220632324b0c9e5182622b46034863a9da218c85147bb8bbe177419e8b39187627c43dd8c888b3717742ef859b06ae256e637886918bd015e2ee85df067a2ce462f89f11876322421c805692ab3e1493185bd1771238623584b702221e6246bc46905de041c08981cc918b17742d2848118dd23064bf946d131122a60d289d4910b06bc0d28a4491032d0c48d844d171521964d48c2b194a11346f34863847e05447fb450f8a1e20bc0d78a4490934ae424183831b1920fe0e38784905f25642878a0c8fcf069402c47db9a2a44545a947c582aa38023dec6810bc219dc339898e8f6f0e0c9818edc8f6b344405a8cd48efb183c158877c8f6306944ec477998f6448464347518826159a3a3ce2124be342a253c9a91b9637fc6528a490922342a134c4a71369026e04d92d104d2151a018c0311df200b473743c39fb63f841e18e888143028429b908a8e4b113c2784717ab96074427844e38226138a22bc45720f11c4e6528241174118de31b8c6a8df725444a6894b1002254a349c0ad22b119d66ea80a51be50b46198832f02fe0b4231bccd517ee2dd41ca8da68a274fcc711450b89ea144c91f850a8b4f374c2d38c7a8c574564a5581868c5304249ea46218a063eac11a45efa9b6228a1f9c289030a17921bbc3f306ed17666e28dd5087235fa2c6c1550c510a169aa82848a6f14dc2c68dca8b2b53b46dd8155145d164e6e98da727ca37c22c8ce8323b916361be83811b3d14de1bf83811afd14b63a394c882f742740bd45258882157487045238b7216ec4bf450f834e069468144e388de2582268c4f50939129e61b811f1be512762dc93528917416c19844579d660efc83e4435a52a490c711441f936623944c68997128e26a44bc84a71235105e5178c7b170a35fc6dd86c50116055476243efa73621f21f3c50f24860e0c6d043c5931a26144d489af0b3225e21d7c3f30f450eaea2d83d68733138c6e543658bba177c649435b8b6208d440743578bba177c645433d8bba177c64842c59c4e515471042b39baa38243ed8e2084b31a743e28481110108d61f791dc81e703cc6d341ed87560dac3db852c83c336a47108e25100237520e5c3831ba9071652a8dd51c1232c44da95ad1c3103ce6e98e231002387a037ca551be626d461b8cb1067e382200ac06f0029010e141828b0abe4f22015c36f0939005600a8043005603cc784833d1d3106763d087b50f7a51343d24015808600ac00a819d01e61ec40e2419d81e60054116804300560712079c02b01e5010e0ce802b0bae010a0dac937034e27ba0d5c5b90c7d) (q (ReplayFast.packedGroup 6 0x3062444c2cf056a222462540a3814629ba2cbcbd11a2233b462282d90b8a13d42cb92a6982b0ab460a81a928c64e446554c15993a305470b475f965e2d0c4ec8b530ebe2e6a5becb7d16262bdc5508adb15d211842ef939296fb217c5be85cb0e121c443608c47297e2a945568869154d311e4e395a513752df65818ad110d22b8206ac9d9055a03525aacc231c2a4a4464e4b418016224c55a8b5514dd21865078b410e8e275443091f503fe0ad45a189d928c62e6a5a0c5df1cb20ad41568b4095372c2c5898ab5139a2a84ae8958e95272a3c54c8a91153616645494ac580162f4468894291a2928560058a4b13aa47d40d48a1529a922264448dd51daa32c470c85bb1589222615a8b7d035222241a785d9087219dc2dd94c518d52df65cd8c231c2a311c6cb451380162d7c005866f0702292c289477f87322e4c9cd8b7d19f228345e88d110efe3112628c4f51d592df60058b7918a20ab40ff8c4b28aa2df260ace1500fe3842225cc1516fa13dc0ff82ad09d2112c63540d593f627ac06a8a5298ab564464e4b7d96fa32ba051cb01163a273457b8a891542028c56d4b7d96fa30d2629cb7d195d31465808ae9139a2a24acf8aa0982b0d9451d8a27146e27ec52789eb14a64f5c1f485c318292df67038c3b1c452de66248a6e96ab2c745748a89154209042dd8b548b1b0d9467c8d0b156a2d4c5e88d1119da311423385b916f109c61b2858d1a162ad45a98a0d19aa16e40ff8271055e345a2c6c3650b1a16e42f089d50bea19cc0d48b7d139a27ec31a89ea96f307fc5bc4c4d90be168e2e58f850e1217742d185df06ae1b246378edd18bd312e51789fb13d616ec11e4c49965e2e8c5a189d918762e525e6cbcd195d311e109808b1df931066dd8c051b9e2ba463d8c3b82aa4a4261cca3b14a628fc51b49b5855e4a724d0c979136a240c4d7892f134230ce27d819a929316dc42f85cb0e16252437f4c2d90660d6219fc33f136530960fd856b16c1307e5808c191c06324c5ca8e070426090480a4c1589f61822609ccb11c1229541348c0d82aa3cc2604c98d13512ffe6e883e91af92fe60aa8f9296c32f94149841f16c62f8c19f8b610d8e4a525b0c66117f230647018c931bb60b642e28b6097f31b7c3538bf91f122fdca038d8497f32efca038c86867f32bc6f88c3514a60cfc7034be5a9e622425f1cb0115ee2a244e6833f15412f861b28de11bf6119c6118e15193a38445efc5c517bb0b6476b40ab8156538a5edc89117b317742ef8a9497af37141c18d9697ab21f44fe8dd296630fa47e74a7d86ca2cc21d2c09106ca29f42dc83a4869729247108ba10e2638446858ca5185606a4158834a97a7292c61b8df31c4e37544ef82d908c2171c27b91b0979b047452995a71c0d2ee6525871b0d46321c5a19313056202445dc93bc978332bc08e89b314a6152470345958b2a31ea3a3cba116e21d1a5dcc44103424d22560ccd5158225e25d5cdd503960b6437cc5c708c213dc37c4ba594962f4466a8ced188a33e468a8ce5064b171c1924a8588d63df49da868e946732bc4d98d151be230d42268e168f63292c50b8ab9150a28cc2dc87b0973f30a44d3811f1bc92e762ee85df127519ae3358de08d571c6c1f786ab180a26146d894071b752da6362898496bf31ec6028ce5170a37542d394de8cdf342c5af866f16d12e662fa85ac972f0d941f74b2599ca2c944c24989911e553c4c44b93941e292c63d8c0519ca169c5aa4b8f86ca283c6858ca51c3a372c6158b5f1c3e4e6c2e282d9262d2dc65b88d0a8b2b16546024b0f86ca1bfc5c7871a93a30d9438085e10d9a19cc4e84a35912e02944434863949e37b44568e0290c3283c38086cd146a283c38086cd161e1784339886310c2490c7124861a486293c6188ba31c2a0ce4158886090c730ac4318b64961f32ac9218ca4953b283c38086ff0bc217c434f867f0ce62e4454e8ced2482339254eca9d161e50ec5c981a924822e2c6078339298d2e4e9fb8b9a961f30144318b0e971f1a7c35a8a9d171e2e465179241146d2e3e5518f532482376a551cdb1115a36ea54ecc7b2482321a44ac3651c4a37cc6588dd51c4230dc4ef8461112927464e88a35946a342a4efca5519623b5461b95611c1127465be89d1248629221cccd0b16e20e624e8cb7d2486329461595a71bfd14969c286fe82af12fc1c7814702ae1492440c88116a5256668a8a53195e381c6e9849113651ec64ea87b10e0627443308a9c874b277c5068959188a340c1d28d1693bf28944ea89df157d1e663dc81468a6f29546d48aa317510fde1fb8798820b14dc08245a58b4616925c6ccab190e31ac652859918f52e066f68dcf116e368a5bfcde72482372a5beccab149e380cad38c308397072c6d44b7985b21e325b9c3651a1632945248c2b1bfe42dc5b8cca5067230aa5b6ca0f14961c0c38086df0d9a2da4286924325ad2da670f8e1d0e264f725b3cd9f1c3e32945248dff0e2605547f74b659a16387c6528c2b24f22e82389c7131c3d2d7e5af8c2a96c7367c70f8ca5149230ac6ff8ba10146379a5afce1f194a0e545d0437786ee00a25aec5dd0bbe30ea5adcd0b1a223354676859919c902861c9809108aa02822c6cd9f194a29246158e111bfe2e84045858c95af26fc7c887a28c5f07543174ac9833e) (ReplayFast.packedGroup 6 0x32744a381a7023e187a3d7c5b906ca1ebc4448c0f18322576aec89ea91131f6c206836505b220cc42e8889112b283451b8a4f08ce2e6431a4889881a1f6c41983eb8b7205543348d1107d633b2334c1a90cd120be0d4882e90bb16e458c8af7139a0fae27a83ea90670b647018a3b19f22c0410983390ff706a48a047db9a0637ec5858a4502aa2d523d7ccab15422efc4fd8c45193a084c0d4810d063e075417a92f31f711dfe08689ec8b6300cc2af84ab021a15ac2d8452d8a5a30422d8d58b10be16dc91e85b10b961c2438886c1298a19be2c686219276317c4f881b3192116c642f852d0b574a6464445978a5a2be22c8c85f253116362ee886c8a5b1774a2e451389ea2572255c85f021a172c38486af095625845db44ab8b6e174438487070d4e53146458c81280e24fa207c31f20ed10362068c0f0b8630c2206c5c50b8e37b21f8cc230b8a38521f3d3e707ce38521b6c40f06da10341ea43e78c1a4a9a1f1c0ad09b50ebe5c28b75165e2e8c5c58ba7070617141abc46107c5015e02b8b948697217c3d786b910661fea0d8cb2f174617145084057970a2dd433e8ba68067015c3e5803302d30bbc27240a386ae3e1202bc0330b66015c051800b02d206c425c9377297221741f341b1806616cc8fc8057014605a40d893af0b2d06c600582df04ba16cc3ed81b109724ddca5c885d01aa2d020d8c00b069616e43ed85391496307c5bc89d10e3607fc35a8aa115ee22b44e6416980ae54c401982e1099a05a4051800b05be097402b85b323f20b3c29c866f0b1a307c2dc8b7903622c8444a8ab705622ee40aa8f9e836300cc26680a30016163429c82cf05be09742d991f9161e0bc408681b126e2144c5e040a380ae00cc16f85b10ad618842c8808707e2217450780a312c60d942c6889528222de2051c7b900af00cc051805700160ebc1f3cb41141e22243bf43af80160bbc08685aa80af028c01985b323f20b842d8856b059e14e402b852d010e0bbc25583af07ce06c462b44ab85de14e462343af85be0eba02bc0a30ad6015c1388be081471334591800b16c62ae40518b7906ce0ab40ff84e909552c8e01984cd05be15ac4f282cf0a722c8c2c68b7905e2431c1324b23961e00cc2b58539059e13342d991f905e206c45ed4b0f85de00ca4a4cb0b15b62a844e68353887249a2019c03305ea01141a98949275e0bac0088d8895372c645448aa115ee2ba44e68b1d160213ec2308eac92930d4c01982f503f62a6c2b5894914962a72563c4611b092b0e5c285a726da35fa54eca0f0e361c0435186cd16fe490c5c04a9b80660bd41a987ab021a15ac4df8c24942b2c8c91592a692171c749164889982a2d923bfca0f1a162ad46228ce50bbe222206acb5f01aa16ec50a46ab8bbe02922d5c88103aa4dc48638ac10c5e2b1c561888501163bb21b3c00b186a34546298a5286a700cc0cac53920ed05ce6208a2e829331245a9403385e605cc0a482970e4a1dfc35582eb0ad60d9c86382f3052e4f4456b954f04ba00cc1a98195170a2dd45c59459174d06560ff81951fea09042d5419599562efc4a38195190d16ae5298df1186a26cc6d3808b023e3b221a9ce1d1bce30ac4d487130426047c7a2403386a62c7456d8b0b14de2a844e689030066022c12081a706a23baa1b3c6ab05d615ac17993d110be0d9c2e587090d921ebc35c85ab0ff71fec7c246b98d7221b23d7c8930b3d0d9e0a487af0d560bac2b584b711c226fc0138367121520ce0ff92808d5720cc9d78a0f0ad653cc5f286aa93db27b46ff8ca502aa2922430cbe3120516ae0ff92a71e864a542d548338ad625941498b63014607fc5b0477f82e6052417982970e4a4f4429c8f770ebe112c1a9475fa062403ca57822f23aa417a392d2f7185a08aa29bc7251351064e1a88833045616820a4c2f3063e052408681930a6e15842f284b90b2f15ac3bf4537941e0b3c29c853715362c3c4308a9d0bbe311229bc00b016e258a0c9ca0f218e064c29b85971686177c3af4597a18e064c5be856b0b2d12ae65589fb18d612ac6224b5b9c2229240d48d0a8b2f283c5c98a4b16ca30542cb45378ad6002a0c9ca0f059e14e42258b5b171a315c29b85df056a1d7c3a381ff1ffd05ce0b98192981b15ac4c4450d8706361218ec1ff181a14320b9c1730f5e0c72626ca3b011636325c7d22b1f11064e1798173052e005426681930f721e644c44a11965e2e8c5a195530daa50a2289c35314de2a841208f54882f2b9c3738af4832705cc266873f0a720bcc14b93d1218e064c5c785130b4a302450884172736120435086cd0e4a3dac606d2a725ad2e3e2d2886c8327431c29c8015022612f4259844b0326144a392ca491bfe32943868c0c8a270d4c56d8a6f1db627320c9d4af25ee064a259c71d0e4a45a2225c85f1cd23e120b9c31f029204342668a0f0a2605cc2b5800b09662e3c051844b16f1144e0868c4d0f723b7c2898090989b14e4167873f218e313444a858d16f20ac4aea8c4a98b30abc2be86ed0dde1b84365954728522efa0cac11f0426065260ac00b1496035460a875e8eff283c005877e9113165c5a943e78a72283c97981fb0082311c5ad8b8d0bbe1c043668c57111237541f38e2098af2ba456d8b191626166457b4c4790be397c7c2405790be015c7c246ad8d5a)))) (q (q (ReplayFast.packedGroup 6 0x12d41f58c05177e308c4f58bd10d66540435646b380163014607846114962fdc9c98c2a87d700cc07e81b3048e12d40058a4b0d6654040b987db07321c5416c83ea8e2b16ec4fd8c5518891ace005866b0e2a0ce45b88ce519aa33b4a2c8d148cd7321c6578ca518f6516463544b58016103485a84b502e64e642dd82bf06ce165c3358bbf13d62fdc60c8155272d19aea2582d798d6289c6d18cd51876363215fc00b14962c7458c8a891542273455a8b0109f60b640aa8774848f03f4005840d149606cc1218a0f04ea1a0436a86ed158a091c9c78c36848f002c525843518f616ec15f4243881a292c58e8b1915122a8457b8ae909f60b6423085bb0c8106ce07e80330366090c74c8563275e12dc123810d058e27b416b85f70c66303c61889eb186a2fdc60c92592ac518ce2fb833f056e0ea435988628bef32ac5df82b7195d0b5e42e8aa0848f00cc1218e99096e158c91e81b3081a03f452587db048e0d9c2cb85b90f5e13dc16b85f707d6303c9ac8c188bef32ac5df8c871926119c7fd459793a23292123caa110ba2c4a121c0fd0366292c01985390486091c1a1810d2b161c949b8846b09ce16e42cb8c2313d630dc497893317ed165e2dc8a4b027e26842cb8a4f1b4638544998e248b2f13d41098f4d0cd609a40cd94848a5b32ac64e8cb1111231aa273ce1f1c42384470e8c2b1866367a235cb13163e240c2dc8948848f1034123827508d6139c5df446b84ea16e452582bf086b16e434086ff0cc619dc36a86c3158a17dc21a42bf949632ac6578969285109d613a8ca4848f2c2c5448aa115ee2ad4226810d1205090e019824305f6091a121c033216a14e40d980fd1496090c15f82750b72043423584e7986e2f4415a84e688d70c7c9b88f6504d210fc1a89022887f08a49798ea086a3084c17c94d51a2109d670f8e1d18562dc413a42bf949632ac5df8caf194a50a42dc896884872c745508af7139a2c4c58f8adb09ee558c9888b01117e02420d9c03301fa002c17d810d048e06cc2b19543058e164412142b789ee10fc3194243856e0afc5da8bb113b6090c48e42bfa14e1c3c38383a90d4e323c641940712850ade64a8c8113ea24fc121c1a722ed06ce01980fd00160bec12385390b22002c08693712b161c9442f8351056e178c29681b3176a276c5de8bad057e24720d9c10d2b16165c41985cb0e221b04ac5810d048632a44a089f703663192121c46b2b16090c08394c9137e0bbc7c84597952e26ec54f88eb057e2a3a296c5970a5a20cc54b42b780160434ac5835126e21c942f2868529de165c15b4351992a328c63189f5127e0afe0d380aa848f562c0868015247a12f42b18a5109a614e408984e30966009c16f820711ca0afc14182470e8646b215fc2bf06a226363a184f081fb15ac07e489598561fee6028c31016a2fda38ac40d141e0b6438a85df081a0b643a7889512ba365c5138da319aa084c3fd495d87064e4c99584611bd922566e28a2f26d233923a7cb1915ee2ba443f8ada8e2b2c4c70e8b5b0e9e342a2c6ca7909da29da07ec95d112a1034019858d01fa1c5460286ab181d1c562af87152a021c6616c85df141e1c644c687010dfe1b3434f8b8109ea3b5c76e8ac6931b177c4c0c0a51bcd1c662ef8a0f1b8a176438c495d8066163407e88952a022e3244ac591006603f42c688952a02054a44ac03301fa163444a885f0b961c24a80946d19024e2c62e48db927e4e2c49a489590be172c38786d918e62a4463a82130a2906d662d8c7918e206d4a71458d81fa16343f4c3990e6b283c3379399081a0d9439a8a4f17ba27aa39ac3650e6a303caec8c188e6b10341b282d90e6a3b5c6f6473586ca103416c95d91dae380a35ac40d2732373c5178c0518a236ea1ccc8bb073213e44f6466f972e31ea2c6c0fd0b1a19bc42f85368cdf217c2e587090d3a1abc32f8db5145622b46d5458d81fa217c240c5cb0e121a742c6848108c631f22c6c58d18dd187e30f8c05186220045fb45b18b62261230fc2d9081a4e641b2898d0b62187c6c68da31ce24ae230fc2d90706430427a91211bd916c62068dcf1b622ba436285ad042617d418045ab881a372c5898e1d1bce30ac4d4821305b24904386869b0cc20c022d4ccd50eae2b6a0b9c17319c914de2e595a50e11144e34e85b7130236e42898dae8957177c2d48b0c85c32edc5d78869175903f6019855f247a16c42d982d705c247e4086958b0d0a04bc07e856b0a7212ac1b2840d0a6e01bc30f85b90e6a1ad41a98c0f12ba30c2255c5b105c200cc086812f0b6647e42af86850ad614e407e958b247a16dc42f84ab056e4a5c2cbc85f0b961c44360866e856f217c2cb852d0b5620cc3f4815511b651a415b8a308fd33e5c79882130fd120ce64b8c7f127a084c15b43eb90ba10344198895081a0faa42ec40d1512217458049d19bfe2c4c5248e1d185630ec685495d88ce3b5a3edc7db193916c6019855f0d0a16c2472c2f5040e1a3a2d8c0330abe48f42d88365081a1dfc2dc87af021a15acac587250a7201bc30f873506a61ad44ae8c0e8d6b16e41a982d910ba1ad451b8a4f11ca119c27a8961a1ee501a35ac5b906a61c6c35a88ad10c63614444c4f503350d4e51d899706a6363239acdfb161629146118e150cd6055439a461f99562a845df89fb190e) (ReplayFast.packedGroup 6 0x52415785930a9e312a2c9c05b085e143401984d502920abc1b2810d1659153e3ed817306ca06a42dd89d484e3016c217803309aa09c43ed450d859e2c2c5448aa1139a574455a83390352394498d442f8066135402d896283673e142ce85bd114212740ff8b2a82d31bfc3859263229a2a0a06aca9500df17744aa405b899e00ce019856d0366016c0b4806f01aa00cca808571149619ac254842f1c4230dc5d58df2885f12a4507868527e614342178461070616a45fb442f8a1a2f5c60282d90a9e10ba286c50d1b61153e2308f871afd12a62c98e1e873333946858cd527ca33b21a9c5bb0ead05a606a80330ae201bc0b481b3006615c4525805b06a616e41cc8a551c32345c76a9368828f051c4814399806606cc02d806f0ae2292c19283530b7212a40ed93f286a704344324325954227ec64e8cb1194a31140d4957a80df00cc06a81b300de19bc9cc8a0f073215c41a984f7064a382461b8a551be6171c7564325a73215c41a98365064a159424ac72f0e010d4e5298a091c0d0c969cc836528be164c504832486532a2435c89cc80df06cc01980d50ae2016c194877f0b7212541a1810d2b1604fc03783530a9e289c4bc81550d61153e2dc806f0a9e0d4e1a98dfa892b1dfc2dc83650bc21c0c339912d13be562c24a44a98b2a345224ac5b9092a12a42ca8c390d66055485894ed287d1ace58087571831165658e875718690ca60d9803301aa15c41b28caf19263294359958b18d5016e266805a864b28bc0e7c67d144d047658e8a8915ee2ba4580832515b5016e01980d50ae242d408e81b32732283c52581cf00b60ca44538595289630142d4c2d9085d165685a8d7f1b1a184c513442f8dfe164c36184f70c82171c6d88edd1b090ca65258bd3092a164c37f85e109ee1b0c33985951dba12a202dc0330e7e03542b890b507f2047450781b316e6387c5248dff1b3e016c0aa83e926e226a43868f2c839f292c63d94d31925047601980d5036642d42b884bd099a16a435a81cf023a382461b8a551be63b540aa846706510476266811c839f00cc266873f097a005408681cf26e2225c406878b064e228c217875c892b12545e845a98e7e0fe470f8ca5149237fc6cf88bb02aa0fa471c8fa516e6073c2a0449585b216e42d48a0d19da345467c85c709ee05542339122823b16e401980d50ae242d424a8c0f023a27ac60c87b317ed12560198571149616e437f86c30e0612f416c8715002a073c46788970b8e125238ac2d90b72292c38a85c715ee1d5c6764715949616e42f086730dfe1b0c38184bd0e2a12545e647158b72345467c84f70c82119c67646b9956a569c58046b5949632bc6498c6b0d670fa42dc934e836703540d986b52a021acc35c87330ce11ae62e08f850bbe176c24045a38b82168a35ac61f00651ace06a80330ae2002c0b4861e8d5b32545db89f518c624fc85381a70ede1c42319cf7d071645220b4cf7d2b1605a456b461f8ae2259207ec7930e6225ec3d440d5806615b407e81b30c3e03543198a4b06861a1409f853716ad1a164c08dca8c67283c5258b1d15122a8457b8ae9162613dc16c918e8c3f03f40d98990848716fc45c4065848601922fbc6131b19091e4528977130621a44d340d5806615b407e8033048e0ea40d98b4116be035462286ab19d916ae1209036895316a45fb43a98ae2002a19fc86d095219fc3dd424781fa00cc26682cf0ae2002c12d873f07d6091c149cba9196229547138d171c1209040aa82ad1f31091e0058b5f0b760fac525824716a62cbc3ab8b42848f002c5af85bb07d6292c16782af282228346228d15075233e207ec0330ada0cfc0d98a4b006603f41a187cb021a091c4f68861052604fc29bc4f7088f07fc24e40fd81fa06cc19f810d059e0c7c0ea89e71102285c0a382af0a1e3f1a0a3cb0b15122a8457b844d156903f601984bd01fa06cc19f810d04b6133439f83eb059e0c7c9b887b1028e1504609904d088e0abc5a144479826413415a83ed96a6345415794e687d70b3c5378b1d15422734ae88b01075309040aa8f98867f00cc2b680330366002c3e582470d720bac19f85370b7e2c9c605824113f90cfe5de844717750bae2e08992848f1a14470856702260fb44078a848487224c93141b38ae200ca07ec0150f96073a019c03301fa06cc12382430ac60b1c30f83eb141e292c38a85f70b561ab4175833f0d6a0ea431986a10d651ab620686ad180a303c61a945917ed1ab650782d90d5a0ea415b86a117011ab66e98df11c4611843564715881a292c5078b1315362a24550950105b21d3a359d241181d1ab610984f50c7517de2fb8ca48ce3309c60084ed17e5187e18b83548b2313dc27d8b0c8903286c63b4243836600cc1f58243180a303c6188c2b0b321cd4a808bf6848700cc0d983eb048612042c8856522761fa22c8c40d0e3112065c695010cdd090e1f580fd0486091c0d98033216a016c4538481141e16ac266861e896b1f8c3f89428890332ac5df8c8718f650a4338924087d703f40d982430066164442f83eb096a12043568152896b217c25a8481aa0212021f5c3eb18ed1ab62e587090e1e1b64a148c9f271631921f5c98f07d512d663b8ca118ce329c2cc8c8287d72ebca148c74848706cc07e824301fa224c4484247836603f4019800b048e)) (q (ReplayFast.packedGroup 6 0x2efc4fd81a9143d01be01984cf03aa0c7c234805b0e7e15ac00594f307f21f6c2cb85b900ee04ec0378a3b139a293c4f58a0d0c6a19943b8413b83ea18e203bcc4518d627ec6498caf03522cc2037c1d5105e3dec7e18e4102aa0c8c9b48cf880b700cc02d801500de470c0c98a0f09aa04ec04280810eda08b403b85712326159422f8289050e07ec153814f11063d4c44f414f8afa0964376413b80b613e4019805b002a01bc8e1813b027f003c00e8114827700cc02d80150326133c03791c309aa15d41a1813b0bbe09d414b857109b2286409f81cf029e048429b8b850c262e520a7c9cd0a6e2762090c12115d104ee019805b002a064c267806f2386135413a894713f6327463d8c93034e4ae435286250276045c0a742758066064c26a861e839f1594401924d012a185431c41959672173c59a419380b6064c18b8194832700cc26a85390066016c00a806f2386133c392873f039e283c1b28275074a0a5c27a8325032628ec4f5832988c60b642e28640832704840da84f504263e5c81181551bf6265c0d3849d1f8207ec0c94325945e30145748e6b1b7509d66558aa1177e27ec64e89470426069c8118fc105e6064e38e8192839f00cc02d84cf002a01bc8e18899039e174413a870902f227c213ac5d10e121a7495c893b2b1a32220e7c9ef18e2563449b41c5947627344f58a2f08c60b642e282130b7618ea0dac42f1845048658589032b5a2c02037c05b006601bc09084cf04ea06d426a81cf03890a5e1928a48839f016c01981b506ca048400a806f099e09d414b85710ca20ca451d8a2f039e2922194ca0f064a0ca437f86c310360d6c2fb8d7e86b70e0c21c926913090ca66cb857114390c967088dff1b9656b44d4429793f6327463d8c6b194a251c0d3938b0d76538a0dac05b00de04840198275036a17443848325141e531213ac015075a133c18b87c709aa13242f284f9001e00843b6822d0736464c1eb85b3052e09f438e9198836b00cc26a81210066226426781530d5a429c38886c10b8206d43ac863108c61882090c03300b601bc13a801480df01bc19481e100b600cc17d84cf0a720ca427c872500de0ea41ad84d50e7e0e9409089eb086b308c602842f983256b449743a59c0626bc6e78a4f2b5a3852090c2d90bbe283c2e282131f2e0e9451d8a2f1492048451343a58bbe0e921d4ca0f16322a845898adb15d2177c05a432980de14e4019846909aa47e439f83291c4a382461b8cb114aa39ac58f43298066135439f806f06ca11a48fc810d099e14e4194835b075230c44f58bf71856308c60c8155087216e427a92291f2e08bc24e43a98752368c70a8e1d087216e495a43a98a7212821d2c1551bf63e1c6c6435b977e14b465243298e7e2a844e68adb16162c0448181a7087205547c18fa709b21c8a192cc69194613b463c42d7938e270c27689c084e3374c6d38ba70b7605ee21c93ee82930fa425a40d594962c645448aa1163a2ba458084ff14de171427d85bb08c6182202dc05b01aa05241d48d168293016c06a80330ae2002c5258ed514aa38842dc9369099e386202dc0d5029215c4525817b00b62ad468a8d0b0b7214dc3808b530aca1cba02dc17b029200cc06a85711496016c19282d7141e1a042f086ed0ce64e3c13842d7821a470c18f81d50a8239747e98885144905ee01980d50ae205240bd8d151a1633549f9838306fe339413a8cc482f7052401980d50ae2292c267832502f6283c37f85950d860b5c3ab8bf71856496c60242d78bc219cc138c4d5065105ee01980d50292133c2b884d502f616e45ad8a2c82f7292c1928271056a1a04376858102f609d6086888a84e32a244e68b1316160ce49fe4169855e2d4a0a4c3a901ab00cc06a81491daa389461b8cb1163e345c10985c505b2133c8fa9140829303540a4803302d2133c13a8d0b188a34445e88ab50b72177c27a85c505b2190421a84d504e233e42318ce484eb00cc06a814902d2133c2b282d714960c941ad82750b7212542ca435b963a2c4c2dc849485af00cc0a48169099e035426a87db06ca165c2dc85e1064a19cc19482b504e2518c625416981aa05a45e88d110b8a2ad41098c450bbe00cc68584f50f6a569423486d50a2e04340b8c107073e4fea0b4c0d5006605a415a8171177e2fdc61585df0b7248a421c84cf184505c615a84cf09aa1f6c1b2859705ae10e4ac2416981aa00cc54489cd1542177c58985b90e061a2c26a86b881ab052401985b7001605a406a806f099e135413881711a1e2f3c6218d0919ee338c2de914d09ea195a0b8c35b185e27a461085bd02e10d6e2e085cb0e121c1c32a866106b60e9431a94ed0f8a29321d2c5c10b961c3c36c914b19510d6e70d865d194509c629c855f021a11a426191c3063e47e44108fa1202e4014104820704e61a3c1ad87cc82d305a401984d516ba16dc37f870b214e45345e5416981aa00cc15a84d50a7221b42ee85df1cb22ecc97b816880df00cc037886d09aa166a037c0d5006611a426a91f90a7209c444c806f176509c693181698bba177c7258213191903562db803309aa03542ef81688293016c21781491daa389461b8cb1163e345c8fa95a0829310bc019827109aa05246228cf9074a4aec67243a580661354217805b021a470c1d2414980b610bc286803309aa) (q (ReplayFast.packedGroup 6 0x4c520f4cb8f0639073e6ff8c191c0636ec0e5d38b00dd05ce6d38dd31c3e3d44703415382a605cc7138e21039607fc159417386ca283c0bd81730a6e09c20e4caa114de13fc58e8241208907166588cab18b232ba0a7c56b0066051c08880a30ae2283c1b2889502a6283c1b281c505b2053c0bd81c916ea2e145948ba2839307fc0e4945109a2368a0e4c5d927de37520bdce111c42367c0bd8ba0838b31ac63d8c93194a3d445a14179820604ba0a9c36515b62ba45808b1308c64e4a0a7ce091b1a37fc5ca8dfb08720abcac24147828e015c01993cb0392053a0a3c0a3028e2fdc0518b2f183200cc0888c0515123d4461541478066015c269877b0392211401993cb0ace00cc05184cf022205e416c814727320d942b88a0f02a616c460481c503fe44845c541c5a7320714a2891211b0907166ed878d1c0505e63bc894682a726a46e591211bcd051e574890322422bda051c0330146131c8b889648147054c2b681470066054c0888571014607a40e286710ba21c2438886c90d82206c0e7838302f22faa0f4c1470066044405181c517f613b45f641c582a615c417540a38ba21c4436081c50b82028a0dccae109da2b420a9c03300ae06e417d815310860b2c9e34153806606cc42f85cb0e1207a40a995a5180e51b45fe41e990be04242e587070d4e1c240f495a512b607d446d84ed280e31720facc6d280e24da0f4c69d0cbe25fc6da94071b5506e60d981470b46174438886c1038a06e40e781e909da16f45f841e98ba21c2434e886925722faa0e7cc0325fe2f9a0dccc1d0b7a06e20e2cc2918364bfc5f741b997f621a45f641b58b1a2a020d9c1110065051e02b803327961dec0a3857509a61fbc0cac571032715b42b341478066015c9e581c9029e00cc02b877b279607240a381b91089051e0198111028e064c26785d10e121a743ee885f1b92144c6014193899e217c2608193246212042e587090d921abc0d9888d113a06520d9ca9915222a3c33e8a948327328c6428c6918f21664654414780ae00cc9e581c9028e053e2698ef704fe45b20a3c03302222264267885f05c2133c54990a70e121a740a38b3d16662cd445b8b36828f133c42f89b48243370421c8d7a823b2b745728acb147e2b7a03bc4f508c6171416c8e7a80cb31ac63d8c93194a19f465740578066042402b856d00ca00cc17e805723920c7c08894f3087e23441fc81cf00ee283c34086ff0cc61a7c08e87fb0c6a04846e792d720d9047661586351c3901de5078b1915122ba45808b1d0b220ca202bc06529e600cc17e831f00ae044403b8a0f023a17bc0a78193147a101c23981468327285c5b281730326345455a853716a5064e0d789d482e7385c5cd85371615053e17e85ef063e2c9451988652732016c51e93a106f2482c1b98f91028f0bc417f411d8066019403b8111216a133c17e8b5f29e60fba03bc03300ae044403282fd29e60c7c50780770bde028408e814f10ce28f40f482cf0e8e2cfc0a38c4507da2ad20a7c3ad10f5051e31b8a16823b2c945198ac110ca4e64a2540778066044403282fd099e01dc5d28d0a80ef019401982fd0222133c03b8a0f023a234c414898710190476032805700664f2c2b384d30aea1fba03bd4f31542047458940658ad615c402b405b828e279c18f82cf1576220202bc539081d00ce019805b00ae01dc26a806480ef44e44218317015a20d2032c05b0ada015c0c9800b29e604340b985bb00ca0d9c2cb8077147627ec52789eb08c61cda03bc5bb00ee053c60c84632545053e16c85bb298a1c0c331868b0242118c0aa8ffb29da3442090ccf90c6a380a03bccab177e0304037c6d5229501962dd800b16322a2458085c508c60afa02bc03309aa016c2b6805b00ee44e403b806f00b600cc42184cf141e15aca79822d00ae4934032814f074a0a5c27a81c5024206cc0da92a70d8e1b4c8a58434836b246c5c295ad172906ce61183f117360b641f3414f968632ac5508bbf194a07d48a54065a9e6019417581b280af016c03b80330ad601bc50784cf0e4a0fe42648e99029e096406a83a5052e13d402b831d03fe1b1c36886df0cb609bc0da8a271f12294a0dad4f3158606d423182d926f909be7038c4d04dd096602d856b00de53cc2cf414f829e168c0a9407780de00cc18f819329e6002c0b984cf03aa1f6c03b83a5087e165c12c8a3b13d609d62318bde84b3075418f8121105e287c0da4077863e01dcaa78228845b553c31c41cf98d632ac5508bbf192632bc10983e9203d064e2b5805a80df016c01984cf032613540374193801e02a43b6856b227255248b4800b063e211c414880d0d121d72037c05b0ada016c019873f08d247e40378015238615ac1fc813b032609641cf8965029e073c4e68a4f13d6294c4ec8a4909f60d6a0e7c1cf045a30c45fb8c2b142a2cba116c1cf29e609d41928b75174e2e8c1168b94864b07fc19284f704820d6c6d18e0302aa39e21adc5c504261cac953432589a2388a13acd9f1c3a37fc70f871304260fa480941cf89fe2c0458e81cf14dd053e6358cab15422efc4fd8c93195e32940a78b4284b31d2423a93fa845b084c1f48bf883eb48fc95341cf82aa1bd20c9c84305963a643b480d306b1053e04583e9042607fc77f80411fd501be02d93af00dd01de6228cab1542) (ReplayFast.packedGroup 6 0x1eac088801921d643ba09ec53d20ed04be29e94ae82432ba40528af681fb374c0518dca81d70b749ec8113020e1e22051c3492529022e161800280b71d6c02d4065859e29bc4e68adb2ba2022c78740618bd60f64048405b80b6283466a8d1117a22d4c045865280b7016c5d48c371c4a0ab4109901c80b70ad47ad8e59203a395c85c8351165d015e841833080671f44197400380ae135401981090006015ca80805b0f96018417984e480c300cc02b806100b61f2c00a8003071215d4433884b05de16d426b84ad222602ea030c00300ae540401981090066000c8e48539294a00cc02b80032392016c00a8539097617941b6806105de41da030c03305ea000c8e480570a7201849b88f7707fa127c0b6909904b6411ca2d909706c61a443138065095a3ea40c88f2e80cb403c088920123f205f43af8f2304ce233202dc0610066000c8e480570016133402d4061800602dc02b4003806604240014053859e2c745378aa12ba216aa012c5730175000e02b84d50066015c02984bb1d3201940a381110006009400780210102021c0548871064e0e6c22d8400804b000c032803300ae12ec0298061004a04440978e99029e028c7bb826916d2528439e938b0e59028e032803300ae12ec0298061004a051c0888003029e028c2728a4b1d3219ac075812f0a323cf40a4815316d2210434e94a10e7a09a2075ca8915b62c4c57b8ae9163a0b641c186f8800700cc02b84bb00a601840128147014615d42f2812f0006007c00780a929720c9c11291690b6603f4a4b827d05e9000e029806100ca00cc02b84bb004a051c08880a30aea04bc74c84e50ba21c2438787110be2188c0018f77024203ac4528b9f02e6091a075c0150afa15ec15380eb08620a8491992fb0506469c1ee41218486105c213813d0af5000e370869d004a0444288812f0a323cf428f800302920484452824702a62e7c0b9c17310d21b9c6c141739b5e047c60141539e963d0c118822f1cea47547ac41218afa15ec15389d7234e0a0c11f88410242462c5104149840e0824176885880070054012812f0486105c213857b253a000c09ec13d087209ea09ec1b91605000e1dd8f4b1ede10b4001813c828f0194019805300c204440058a3310ca2b048438b2481470194019805700a60184012812f09763a6429c81111eee028c62b80d5029e09a427386c50e8a5212051c025025e3ddc25d8e9926ba028c075864520bd03ae818822f20ee0bcc80740a3a6ba40c40da82f921010186019805700bf157c8fe405380a6015c019805f0976064c2f2405f8ae2014e01980570146051c0a48a4b09aa04443358c0900a62fdc6028c2b186a51646074053941e103416c80531c46387496b8ded06ae373a029c2d9141e1034109815309f605cc1d784fb04260b645078241063a4bd40ff835b0d8e018402f84e903ca198436f85ed055255cc180920701d60d040294173941e372c6f3870d08c21fda0a9cda71c3e37c443f8dd2829f37147088e171bc22f5c32c4149828e028c019805700ca1e5c26a853902f2044450783c51cd23ddca42817b12ba1b120a3c0a30066015c26a811118ad03564d089b2814700cc02b80a30f2e13540d9834a8147015c26a806f8a72112a032c4cd00af00cc08480a300ae00cc03291c9098e433c8b887cb00de06cc0d89399141e0d940a3814901aa054c27b81730a6e2cbc5ca891b17160b640a741b18aea286488981030dad05ce53782410811054ea698e0682932a8463d8c93168632bc44e83130d9d051e5898ba11c4201de15786f080df028c0198065219e131c8b891c906ca0444507806f00ee03540a3814909ee0d9429b8b9508c606c20a4ca6f222a2c7a0a3ce23186a09d470340d595d22e1429b8dd280ef2a840e28b4280df2c4c70e8ba11c3e3164710406580ee15b40198057028e028c037807702220d9403280d5110e052443840d5941e03540a48bf71b1a36a46cf8da712f20b6423184f7029e361433686ed0aea15f415393c71431053e2e38960829305240a7867d143a4e2c39e8e26829f054c7044149941e38447c38e2081ab36ec6e585d91afe37546e984f707d249b203bc03300ae028c0a380d500de04441b2807700ca05242b182c7029e05cc6d18bf71b3e0adc6d34173941e073c231817307064e8423f88191c4505ce6158e1d1c3e0b642e284fb07d2479a0a7c2c70ac630146e58dcf056e374a0a4c07700ca283c1b281491b462fdc6c68d7f1b4e38dc10982d9276d052627381cf02920e0c33e8e170e82389a0a4cc051b9e05246e9406f8ae200cc06a855f20c2283c0a380a306ca15ac03b814f02e6368c5fb8d8d1afe367c27a82d90b8a118c30d806e82e7028c0a3803301aa157c830856b00ee05cc0fa8259070617e470a938b0e7a389212cc5391c2230ac70e8e21042610e4818909b0f9208aa0fac0a3028e00cc06a855f20c215ac03b8c051b9637146ea88891b9d05ce7048dff1b76054e3a28dfa829f32c46358c9d18f61d146524077941e0d945448aa115b62ba45808b1300ee2c6206ac0a3006604440a780d516ea2e145ca8ba70cfa2e8206ac14f0066051c08880a302a615b41b280d500ca283c0b981f51b462fdc6c68d7f1b3e38dc95385c505b2118c30641f582e6090450781cf07d207a46158e1d1b960b6427d85c508c6))))) (q (q (q (ReplayFast.packedGroup 6 0x55ca87828905364754992806482af223c00182db234e4d8c032d45b12ce14e41ef8152801b00f4aa7948b0006003416d805b81de0c2a006d0c70006483c01e8115007214e402d800d00c900f600182db02ae1d9c01e8107038a07ec179820706061a3c00380a9016251d4096860b03a254743a694550ea90716001920f05b6055c3b38113020e00f40da88510f0608840dcc19f061506d60428081015202ccac94157807a562c00182db036a000c16d803d02ae16d40898107037205ec0dec12d054906e62af81c7010a0a120dac2f306060c1493881b1817255920c8d1a723aa0a0a01ec11300060b6c01e813385e61d4a01ec00305b606443b3803d02662a140da825b036216bcab6868f036f02c426d41b58ae206420d8c00305b616d433393b522ae13f4a5d820501221504aa88751009504ce00182db03221d9c01e8f09036216bc2b8825b02660884ab681b385e60c0a099c1330d1d06c60c8803d00063c24089810705b616d49da884d09fa0974099419180063c2401e81d5059e044c08382db0a72055c8d981910cce455ca5d84eb20be3b0ca7c8fd682af14e4089800305b611b4243808b1042028a045c08b104900f6001811305b612f40d8803d02ae55440488541296e4b9c025403d807a12f42b8942a807b044c25e81b10006134c083812d099a0b6ca2d8539007a0da4236806a807b14e400182db28b648ec91e803d22ae104c3a541b189662082035c3db00d500f629c84bd0006044c16d85b524760c141b58397007a46b491e854d0ea106ae13285a10f1d04ce7be80830265064e00f80210a0d0646863819112422b5c4368a6c832316d40e3883f103a21b40d5417b817215da0bcc01d004211ea0b9c1f908dd0356412803b807603520a9c53d0122054ca75887882a70e4c29e83bd012104ce16781d5067e054c5b3841f0f3a0a4c2dc877d026505a65ba8da31b4e2b6c66a807f18d50566a79886d16b1053e39c89b0829b07544eb8fd712563ec47e282631f91052e29c82cf201e411c82f903104c608bc495413d812215041a6413396a62214523412fa34e04ba024c073009104be87e828681fb19dc3c840f38f924c92075d50929150356a9b808ba2d2037404540c19fae3f8a045d45b07a900f601e814d079d003654985df28ba12aa005c4d3001a0c2a001c08b0212000c90e80c10116000c9ec800b021e092c42982dd00320dbc08193fa8183022c005800305ba133c16880c68117002c26a808a814714fc035c091076652da020d20908e9002e00182dd008241640ac84db00060b74005804102b20cbc00a93d9098245b414d830880cf1a7435792b917fe1292020c00300820cb4a8082c28083000c005804100ce0b74197827305e60d52033c00305ba002c197804104960924198924b054206f400a93d90586135c319832b007e00e402384af10060d644eb87730be613342e887090d3a275c12182d7084e5634576924115c1010619680028067240421c88f08017000c16e93d900ce002c86c815f066a07ac022885908f2133424785572a7a0dd2005c06700665404005856d006604cc00187ff0066052c00193d90182002c2b18041026607ec06a80672ad2135c09e882700d64c7c0518ea31f6d030601980d50266082402087be8017000c0208191026607ec06a93d900660824033820708f20b74005884d02c20cc2005c00b025e139ca2a80f28147002c09780a31cd2053c035853c8147002c07e84a901463874615942901821b5206ac0330266019c00182dd27b2035417988e5071a452206ac03300ce12dc74c81910266081c020800b0006052c08680eb03aa14e47e9850f01a9052e1798132812b4684144809505a504ce00193d905ba43cc18f810b0202019c019883b08ee213490e82a10082002c42b80f90296135c09987a713ad04ce00580f9054214e43af405b859e075a019c00305ba00cc02d412f963a2b6c5898ae915ee35d445b405b80b615b400182dd14ba016c020800b0006215c879831f01f2052c09789d70266162c8d641338082002c001885721e60c7c0a580f913ae162402d406f8b0e0394413405b8082002c001885721e60c7c07c814b05ba0b3c52e89d68083019c00182dd008248242af8161016e26e410481728083019c05b800300ce135c16e816903f655a40088041026605e42ad817b00de15c4167853900b6315a037c57102f2156c0374191899a019a0bdc0671eba05a20bcc06702d20044022817380060b749ec8e97038e05ca0b4c06700060b74879831f02d20cba0b9c8390ab105a6001810b05ba4f6412a84792a0d054e56d8b1f139a2ad458595d113f1053e72a8e29046639220a3cba7171622ac5c24121aba6345c082d5d302d103e658e85db0241019e00182dd27b2022c0ac90d903f6053c0a38153001605cc8e48e992b0605e403383f9063e03e48388f63020a5284702944d16d105e690e8002820b367c6ff83e91c3d019eac18253036e15b4033853d020a423a0b9c08b00060b7486c8147040e043c0a7815927b205cc0818811065e094c22285410212103a0b9c08b00060b7486c814702a6002c0fd8159021204448df82f31ec652847028b69289a1cb20a9c2070006043c16e93d92412056c01481c71f22546a0a7c00301164f2c16e90d9028e09dc19741478006022c16e90d927b2) (ReplayFast.packedGroup 6 0x2a025c69d0d5e210408e400d80060034187804b27b21a0c8799333277e4be40b081e702161b6c93e40b5941e1c04366831d174602d45c240a190fa1c046e792451709012e025856d0006012c2b782db001a0c3c17a9271060501ae54e887d03fe372a032d4b70b0e3ae2029c08113ae0302025c003001a0c3c87282db00ca012c8a78407099e014c34c82f52a92001c093404b80ca000c00690e50096028402982070412043408086db0ae2021401080b32542208c2f1856507ee117c035405380060034032804b021a439418782db021646548fb83070ae2050c1678991292e014a075c2c50dda15f408295d08143012c0328003001a439416d80a1040e043408080f101d6088c003857104be03dc4c5836b29e254542b292a081ef1dacaa840f1801a000c086806505b603c42b8851d0b6a117ca798a0f10fa25943818a2f18f644b455140f1801a03ae001830f2925038ea4b819c8143012c006810d021646cc87587ab009501ae51a887d1f0a16fc4394065801a14e4001830f20ed012e0019525001b012c0018683001a0b6c078885509aa0592025c00d0006012c03580830ada0192041c2db0c161264a84406580d6000c16d800d0096088403280830412028496d82f3000e038c3f98115052a04a2071c22104460b6c20388b3099e1a3c294851d01524a842b2845b1ec20f640a5408380ca000c006804b00d6088416d8407241e06d48f2868f099e020c0c880e3007e011c13582890aca14842958b510295038e29387f28107000c11082230ae2097a032c00d09aa000c006804b00d6020c78490c30e7e15c426780648107000c78482cf00d6430c0258221001a0b6c20388b3099e1a3c098851d03aa020c04082650f1e1f3c3b287df056a5752050c55f028101ae035800305b606ca035c04b0ada000c05091e5241e01acaa7804b001a0b6c0da8571099e038c1d68639032203ac07b812909b2045428c883d26b503de00683ad122e15d499283d681d74684141896f2a76035c1eb40e383aa20842a08fe3295e3f5a050c04b0ada003426a804b0ae21cfc035954f04ba000c90780f700cb53cc50787010d9a0cfc25383eb00ca22744ac409d90da0282035c003241e012c00682db11661044280806b0226041c3c48081058206d2035c003241e0034267804b05b622cc28084690822101c04e81130d1e02a426a94a922d201bc03593af02b10306783878e80d715048e1806a80df02040d5406b867e2d62025c06b0096553ca45406b8096003400182db116611a40f980ea8097000c16d81b30096553c447814d0006003416d850700d65242025c14d0182003423481130276012c2b1958b0509012e0068003018213642b7814d05b622cc0c980bb022e038c8cf84cf09aa0c2c037849b00960f740484117829a000c00682db1166064c00182db001a133c26a80c1029a4ebc863920f03aa11a409d94f311664ce4037886d0c5e143c0e48fcb1f8208bc7d9406f8006030400682db0616045c0a693af218e483c26781d509aa53cc26c806f00ba25943178b670a1e16e409c86810c3905362b580c180060b6c0d980c0829720840e940138026071a060c003241e030207bc4cf0019036e8d380750841030600684cf01824792032c06516a50256a9b8994802702a4009406b89320c2a032cb9516862e14032891a807b02a4059801385a6520a006c003001a4f6416d87f90ece1a0c07b830b044203c40148047007215b409e852124fd003600182db001a0bcc0cb82f305b6041c564400d801a15bc01e954f002615b41134013801a15b401e8003001a0b6c03580132a023032009c56b0ac608b4009828480d701ac01e954f0006003416d814b012a158406d84430ad61efc4c48047007e10a206dc003241e20840a69165239a12e426d409580060b6c01e954f029601ac006856b111e259c001920f0ade0b6c3df8039029a516c16680e307ae054a035c00d0ada000c006803d05b6133460640658922276201ec00d275e00342b6800305b600342b58ad7020e15bc0328227003e009c0f88485090e00f4035406f8b1201ba035c2db15920f8c1dc91af223601aa01ec56f05b6134c01e945b08a6443c06d406580060b6c08381b880b705cc2da403d8e3a5774410400d80060b6c01e8065001a00f400182db241e055c02d822303624b6c0e2856501290716001803d001a055c02d82db03624b6c90782cf1322014c52581470d0a19d40ff81051ff906c644784fd07224c8a02dc1570006003401e954f05b615c40e281b10aca0a2404b805b022906c600182db007a553c0068571038a483c16781b1029a573c18541b180060b6c26995650615055e001920f001a00f444782db02ae283c2b881b1132211ac52583990cea178438d82b5245219fc35191830f222e420d8c4cd21d654220abc00305b60c2c077819e829706c412b400d807a000c16d800d00cb0bcc0cb400d807a553c001920f001a01942b291e5053a42cc060c1d50a721d7c0604065807a553ca458003241e00f4aa7806504ba052a032c003241e00f4aa789e50295003601e954f001a0194113959d015e54ea032c003001a4794907803d2a9e223c16d806502ae07140e791d501e6028e4b3853907be028a0e7c283007e1efa0e2c25f036306c41854157899a2622032c00323ca483c44782db0abe)) (q (ReplayFast.packedGroup 6 0x178c091400f800e002c006884b0006011416d84070032088451e82f32b6253ccab6823f021e040c426845f022225945ea8a7c800f002c2b6803b0016000c006810905b6001c0078021015204440bc896722d2116c2da813d1136146c1eb4007808a00ec0058003001a042416d85ff00be07ec10380610206212c179896f00320c0c033836f000e15042b883d700d601bc056845a80df04b41ce951c80d71694457806b28aa29c2035d46f1181019e1b781ed01290186088800c80bf000c2ff80450076002c006810905b60bd40888103021e212c42689b10a6211ec1b785750ae218e40c8898b0a820f5c300845b01ae0a0a025c00d0976002c00182db021e257a022c00d00060b6c035803b00063c2416d800d008a002c081810909764f54087884b0db60aecab64045801615b402280a90076116c00681110096042400791690016207401089672ae20272025c03b036d0116005856d00890126081800c808b000c784800b05b600f4203800d0222212c00c857104b655b40fd94f3141e1a044b280ea807b002c2b6800305b60034088800b0206043c426845f0a62000c78482cf001a044400585710c7253cc085810510fa169c81b403b8016000c006810905b6134c2ba803b27b21a0c45a93bf099e17fc2b682e702a2056c11f8ac90ae20834a84852703de1484295833708be043c85a878912de262c02e803d008a2104350869b0dca44b407b84a32316381a022cdbb1afe3fbc6e9403d8ba21c24387869d0096192c11d803d056a019c4208db8807b1abc34e88410946336201dc4cd007600349e5803d09820a0485a800b000615d426982db0fde3bdc00e80210152044438e896705e601140248875012254843464049801a4f2c01d855f007a07ec00584d30aea1fbc26082811dee044438e90b505e609f429080e2808b11ec18185b50a3a14a44c5403d801a00ec2f4800b000615d4269920f036a13343f7403b801615d4269800d007600f40088045099a4562022c045222e082c00f80ba807b13342678003001a134c16d810305ea04449e5800b0076157412d8f0924a615d438f9117235e02ec04081790b6a00f413287e10faa51b43ec403d8a3a014a01dc1952795002e00182db001600ec9df927d036500ee006803b219e01ba01dc00b00060b6c01d856f24e206ca01dc03b0016000c006810905b614e4024811112de00f4103808b00be178c0c286390ed204bc09180f300320dbc030405f80060034084800b0a72012408882db12de022c179805f09aa0c1426b956481170bcc00a890b0f8e0f7a02fc00d02220124005803d040e000c16d896f05e614e408493d500320dbc182816b0116136402f81030c56061c070871d00c1022eae7898a807b0034088800305b625bc08785390076002c0fd803d12ca2db202fd1a7131501260058003001a042416d810305e6133c564403b8ad600348eb800d021e0444001853905b625bc01d805f007b002c3d591b308e2012201dc00b05e60034037855f0076491c01e403b801601bc103800d021e04440818539038e00ea037c003001a002c16d806a8093002c001800d02120b6c06a80488077002c001800d02120b6c172814f0092022c01d872880d7043c099400b8006003408482db00161a0c9df87f902fe133c03580c71d32000c16d800d00164efc08487f9099e01ac129857680d74f6412a87cd0031002e0068111001601ac037856f14f6472c74c856307e60b2425d863902762864298406f80d6002c001920f001a01bc25d80a1002e1d8c17f873b01320a6c0c393250962232a050c0b5001a01bc25d853900d6002c00182db02220bd4907896f01423c2c0be80c123aa03cc4c5836f0145030614181f70c71028600182db0b6a529c23b80a0816b1334037c06b00160034001920f00de1d8c39d829b05a64c9499a88ca80df01ac006811112ca01ba035c56b001a002c02f800d00060b6c081810f0016483c0da81c70a72157c08087cd05ca093439d83f48017003400182db021e04449078109001604342b791c904b6045c4b7806b032602d425d91fd09ae135478580bb28b601240a3817d08a20f542c78f06816b283c52586ff14fa1a7c0b48849016a2ba2035c00d021a472400182db0222045c0058a4b0b6a117c06094a7028e01ac07c40c180060b6c2da845f021a045c00681112392002c52580c110fa03c208bc00d001604444c8410d801600340018111241e0b3c29c899120be041609095d080df29f453a81e0801715ac005800d00060b6c08781030222483c084806f09764f540e385b5294e11dc29c80a1016e0e6a050c003001a042416d810f01160122037c003241e0b3c006810f021214e4037800d00060b6c0888a0f021e040c0e385b508be04341b28a7d01420412086c00d0222042e2e887090d3a21b42ef88c4820b21f4574406f816201ba080c003001a042416d8111021e040c17a85b5136211ec024836f07b60f5406e91ae80170034001810f241e0424269800b020252a42c1806e82030034005856f09a6114c07640f79bce37fc70f8a3f1b3d03c66dd8dcb170a35fc63d81e91ba5030656d8b13163a512c574400b8006134c00682db021e040c9078109059e14e4037800b099e06f2037c085015202cc773916900dd002e26684cf05b6040c084810f038e16d408885312916) (q (ReplayFast.packedGroup 6 0x43348b880df04b63c1c20c841d07ad00c602c945b12de00c41eb808d01ae116a046c09b01be0226a87857681032b3456e8af110022bba00fc05903060604a2d801f219e45c405880de807f000429982ef000e00fc266810f05e60c6404a80eb011202040c087271dbe02bc04f8893011a02945728acb23222b7a046cacd15ba2bbc579867d15d502269e58103011a0f5c1bc896f219e02249298f0714d629a40068a58812b000429982ef000e00fc0818319109e4f2c9ae810f05e6025476f8f2505aa275a04ad3cb26ba040c0c0808d07ae25bc92989d680e313042594059859e433ca2d804392de03cc1eb403f878e0dbca8283aa80631f241d5401f92de0252003d3d105e6000429a85330632223caa78229027e0ee400f91d5235e469c03683d307a21c740ba80af247216bc27985070086095c2a880db00621334003805901461bec78387d7292a0c8c4834007800e3c1c06f40079e0e001c01f807111ba22a45a48b470b322d3a038cfe11fba3f6c79b8ef1028a0e9a01fcb77170e4d845b540318b4a00c478389151226243c5a2890c806300fc7838030807f1694783803f00e202945a481a513a5001e783800720fa41e47b38f19209e41fc14783a680e3100c316403f96ee2c9c5a58b8906a62cda00fc0010a66223c1dc93d105e60bbc29a8319003e01c41eb954f045200fc06086450aee18e43e491a1016903062b9860101f2543c05a403f83aa553c114888f01ee141c32285770c721fcc4eb87c9007e468406040f78ae618044eb80f701f34d8c8dd917081ef543c060c09b01bd01c6447954f04520de44b789170a0e0e448b8841b00e102d64eb8058816702b4169407189e616bc0ea84db017202b48b0804300e22e7402c8e7f0b0a237202ccfd700b1028e0038ef30145007e0008533111e0ee409f954f05de133487585b50a0e1ee44b783d7089e007a051c915120a0804483407193ae026c018c9b714ca296c52c854914ad007e26980248003005418f85d3002a0c7c060800105e60bbc00f8f3d01220444aa591291042005401889d702ee131c86790cd2a7a45c4aa88eb90832096c78380df11cd00c6088954b0206208400a93cb006201c420c90cf01124874046c84f02ba3c92044c4c122e2021412d885512da1a5a038c8210222552c01893cb09ba44a40b68571233611642b380bd04c2275c044818a8063554475c401f8002044400a831f01820bbcaa5912910420b3c86795510122535c75c400190420bcc0608015063e000400f80b3044a02a4042912905a6014a000c015063e174c00a831f01820bbc0388091000244a4083811310a21e1405181070226214441085b5090e147c75c4001802a0c7c06082ef05e64f440388107022621442da88ef0122559c24284872252208407b8001065e0d1c12882550ace02d4371880a8003041c08988510b6a11b4242848711de208400a80f909e2000422484d31016087c13640018b6a11b424284f107621e1439f88ef03ba121c410851114a2116405e857108ae3cf42b382610062275c403800101e20a6410c86430c0a18f4046820302de3e3207cc3b102ba3ae207bc01524a603da038c015063e030417782f300e103de212937521b501c6aa5888f2a9e44a4410801501ee07540488071076203c47eb951f08ba545c4eb40b59d7202d48b1842081ef223c26690eb256d03c67ed8fdd077e3a2206fca6714c6295c52d844d14b1030641080c1002a03c418f80df01ee12248bc40f781be0edc032c06501210306078809101be0bbc08980c1275e506a078c09101be03c48e4882107260edc03240f181be02444e7888f076a208403240d59e9202e406a40eb8b7216ec57140e394fe047c57640df8a7600542e9831e81ab037c16940c1aa723ae205ad15d2692431a058c25b1e0d028e1f1845c80b3239c47680591201028647488ed11d6235433488f8813f13045039171013d02761b483d6813302641569144813329a41588b10812f240447382b111d90256a1283d6811712f44c6408391e20e0c479406f88aa422a035c5df0bb6250a033c37f27e50186179951c8077093ca9a8097007620aa02fc39f0a15011617480448097177c3de4049834e2802022c5050fa500f68a380028077140c11a401b88da006a010d2250005007607d8002802f16e4ae2400f86861f0a006c5df2129002616e810f02be00240e6400b8b92000a003d0351fe608bc808400380060b6c0068109001600ec00393d90d064efc0ad800f021e092c4098851082a0dbc1b586f3002e042417188b507c646ba00bc5211315003e2b880c6800f00ec001800d0212001c263800f27aa437c784400f801a001c26391c90016000c16d85ff001e0264081810f109a008400b87630e7600740c3829b05a6257c349402182060b6c103801908163b4c905401d8132131c00b87630e76061c14d93250c22232c2588368801f0034001800b05b600742038049021e006442682210366000c0058221001d00760058003001a0b6c01e8103021e1b6c426822106060bcc007c2bb2091001e01d8003001a0424022800709763a64007801d01621354010812d0c15003e003800d0206012c00681030212067c001800b001a001c081810f0db608841ae4007801615b400380450076002c001800d0212003c010830d0106524a010c08527aa) (ReplayFast.packedGroup 6 0x2a5c06f9127192a2a5c00a8003021603bc02580df003a31849c5812081bf045c06f40ef952e00540779129022d042e00a8c3d152e313c188810b244a044449e81d513e6018c4108e848217313c64a804b07020c4416d954b20d103be0858bb5192e2a5c06f8213063203ba085c10b192e325409a85d3003a31845da8535152e313c40b86c7002a1b4cabe811d18fd00762b68bb5152e002c64e801d189e14d42e68c96803b2a5c0058c9d003a2cec0ff91290219007654b801d19325404644958b28a6012a00ecbb50ad2325c2e28213003a1b5428a401d801632742b491270039048636a8bb50242452c64b4121801644a464e4117992a000c08b92250bae04748a980a0822f30f464d82b52002045c02585090702454c627411789ee15c464c40df993630f415a8bb50b72325c051831b127a037c0908b3b022e54048678c8913e617749de4121826a047464d8c3d056a2ed463f811f026a325c109935d26e23d1c06a8f35022227ca08ec93d187a2ed454b8469022227cc0908c970b8a084c64a811d224e007436a817129ed0486894811d987a326c54b90190cf617c49c7411798c2012c5da8c970396325200ecc95189e04340ff8b3b192e1b2440b8c61220e0e04ac5801c821b2ed464b810d0d924c72086c2130c921c2411c914d00c63274085d225127904162f092290cfe10c43f2834e80af452c91f91068097000c8a3801d81ca04146e1856d1b7e36f400e8b7b009607ec02b41059b7a2b8466d82b517f600745bd85b9047a31c490f921d0afa370411f945680ff174c00140578006028c18d8cdb17f62b84979949d1b7e00745bd82091b7a015c03f8dc3056a03265b7924280ff449c001405795c225f4697807300c63a7a00ec05719b6032400e8c710bbe01fc6e28f850b7a15c46df40ef887e4082064cdc10bb601fc6e280c924c62fea064c05719b621dc2ff407f80ae4b2c66d4077a24e005202bc00300ee370c2e98ae1055a015c5fd82610a5e36f46df949d03fe08dc9d2407780ee2b8402b8bfb0bb637042b881c11b7d01de57080770b7236f202bc0571b860ac4001807f18e20d0c13082cf019217747278db3062a22d44be87e71451032603f8c710006015c6e183110191015e02b856b1b8101fe2ef807f1b8603bca198dc481df01fc6e182b10bbe0d0c1308311059e3934378407f8bbe000c57093731b7a36fc27a844680af000c02b80ef15c24dcc6de807f1b7d015e0778dc3020a015c6e241058562176c3fa40ef800603bc6e1854304c209145148c710bb60d0c085810512f903be2a18261048a28a42ed8343021a2b84156811712fa07540d280ef0f21045e2ed810d15c217546df8dbd09f6111a086cdc51f0a15b42de8dbe8217370c2ed831501930ac41a1826121e60b3c0fd8e4d019104160ea81a50c1e03be33b86810622390202bcdc305620904190834304c20b3c077404b99b62b840258c710bbe03dc3308635007a2fea025c057007a2fec00189c91b822b8466d804b1b86040615a95b880af144451490f305ba336c00193c52aba0c6c1158bfb12fa0754a4e81a51f7d012e66d955d17f616e42b18057009631c202bce9905ba015a01dc03b139226e2021c8e711da497c480402f805e191c02140fb87921bf207cc97d0352236207bc5b90e0503be16d8311238240ca072d2cb0005037e15781ff0675037611b92a68103020447140c9a84242e2060d13d068a15fa05cd02d20ba08cc75f40b5924a248c21c892c81673f7474483c11fc102c605180a586220282051c5d70005028618d8000813302646848aad055e2d3204fc291045e0e82044c0030112418a046caad035e2c0a044c311011a022409a91a723aa04448d780dd05e6174c04a83cb003e1234a568686811b174c0468089034204d403a84f1097a0f2c04f80390fe60c44464801e813f068409a807509e212f4956408d83424ec4046409587a252ea046c1a10119003e09a88df001e069c67e408d811a0c444e282f3012a46bc8ea80af0456413c803822f20490256188813502c603bc8ef408d862204d48408533000202240b182ef093210da044c1351041020650581a7157e3402038c8f711d602840aa88d480b316e49f994550e020de40fd86e50a95010e21583ff0d6d00c60188059121100fe05c80b2803f000429a853305de0bcc00393df003e47548d791a700da0f4c0578043020603b4044803e80b30ad41568918808700e45464025804a0ad41578b48804b2e0c1568ce2803f0bbc00393df27a20bcc00085350a660c649ae896d0dc6516c0388043003e040c012803f818e002426d402592da0bcc044817d030a016478e401fa8b601c40ea801f13ae3f5c47988f51c8a029200fd45b00e20754aa7888f0776275c7eb803f088a0f5c48b801f0836141c07280248087516c37182cf0086540426d40718e8603b41eb896f097e007a02cc2790bc900fe4eb808125a2151c7448f371f7e032408f821b150229e44008a76803f553c447896f122e45c4283400785e60bbc00085350a66001c081810f26ba516c00f91d5235e469c1e88071015202bc044857707c6071c1bb91fd218a07e200fc00727a20bcc1778001063200fc00f805911d623cc35588f480b314cc29a805926ba275a018c2af055a255a00fc5330a6a0164a2d935d13ae007c01884c7219e)))) (q (q (ReplayFast.packedGroup 6 0x55dc0488b9d09aa15c449c83b712820e8c73140438ad6250c0218935000601fc29a893f00ce0242021c0030ada25042b5894309f601ac004893f0b72111c37f85d3120e1b0c29a8e990122130c40f8936806700cc4a1856b008501569658930808701644838945008625040198943127e002495382af0d921bb415e805480b3010c4a080331286157c86791fd20c224d449d893708c624fc27a87b680ab475c49a4043800624fc8948945022224dc458806e806700cc0218940806724fc0018071128a015449a90cf120e00cc36486ed00b201be8a9809080b310ec2c082af00110156038894509ee000c8a993110121010e021893b00b224e4233893f00aa571c49a4059808624ec49f8055126a19f41f48937284e0de45f440438086135449c4055a19e241c88a91c91289010e25d893f0086241c8678e99126a251421c859907ca076c49b4043927e044449b8461222a512c4a291c9126900ce44e8008805f253c4928213133a26640198911005e04044cf402f842614449ae84fb0ac6015c9dc82b70daa1b7415385890b161b84326823b205e00bc2a24033855a07fc06e401588d202c2005d3a700dd00260058903259600540058903008655744748033001223ec2dc88ed00aa23fc2ed84f700b2178447380c70ce60e544754055802a475c0044043801223ec00a81fb28aa4762019c0a10046010c00192cb11da002447d801506c223ac47f803311e642cc867825b24a6239c04b82410c0e015481c88fd0a660242021c7b9001100ce0888014801323ec2dc88f101ca002447f85db0dfe1b0c00a811124b623ca004c8fb0142008c00a85b911da020c04b80090982133447b85dd020900260508083012e000c47688fb002a16e447c803301460c44474823d11d6010c2ee88f702060022021c02311da23ec2dc902b0182010a041c01511f615c42af88fd23fa418447b8083002d028600180bb002a4724050856d11f902ee00a85dd0bb623dc3cb88fe814323ec4789093224e0242038d1290005005600180a1012201c400a88f311f60e049f9856b11fd0286893807180064b2c0388fd703aa23b447c88d511f616e4722959080e3000c05d8023002a23ec2dc84cd11ee177437f86c30686002c48188f300aa02448a988fd2abe23c485a84bf012e041202ac8fb099a23dc2ee838102ce425447f857111f9005600589030bae015404888fb014a005405091290ba623fc47e85db2b9a424c26188f0802b01540528469062200542e984cf0a76135403882dd086d015647d800b1206449c011915311fa015447884c322ae437cab388e70aba445447f40bba59623b2050c0a1258223c2050c8fb0b7244a447e912701220ff440b95870d8612dc3b888f680ab15e402a88f5014223fc39888d70bad028602a88f500460ff427a80bb11f200cc1f2926d06f20fa405040bbab2a0de426586eb11ed015602a83fd004616e447c8033017623dc2ee92b4817745241bc83e48143452447b40558046133447b8467007b17742dc90950e0201542f883ff0af5008e05d8ab30142036c070810913961f0409081070226008c16e848b023a2bfc01e8af508d222cc426802b2b35047601182dd0242044c083800b163e03843e0878510a2556a011c0bb1566028454380db1202008c584810913962a7c22685490239048657385bb01c202440118b0901b602ec559810903aa272c0d48b11139e0e042418e43244d0426088812102122402090c0e10122008c5848ae70b7602ec55980a1150e06bc08b8a9f2a7a2b64a44837d0d761a74880906d023b2bd426a8afe822f177c8f740e181c2002c58f80a1150e02ec559811723862b9c26a941f15fd0386011800b163e02ec06d8ab3161224040d780a1150e4dc457a811f089a2a7c08e86e305ba3cdc2e981d503b23c84299953d28b603844b783d6823b02ec55980a1150e036c480802316122bd408f9371035e3cdc08881d481b7002c9128b1e8177002c9658b1e8143002c8a38b1e807b008c58481a909c21aec3579181115a05442aa8a9e8047000c01e80230b722c4201ec021007a133c06d80e5007a2a1c0108901099e2bd405085d722a63b7c22084d303a2448406c8ae705de0e3c1d54023899a2bfc3e0803d150e133c57a84670b8e02844e58ad901da454c58b8b1109ea281457384bd09a63ab454f82dd12da26343a180bb01b20eac1bc838b0a12008c3638165225a0cd451f8255163503b6010803d099e036e00085d6810b025406d4009a7b2002202ec05d08c9014e0428052805711cc01540a1814603943e0811d150e133457f85dd0006133c57a84670246070c050812122a617d40ae8b17162216b407682d912da2a7a091c1230d5e1f042678af5099a2bfc0938edf0e4e2b6451f85731635049e08e8003099e0282091c66302431f04072811d0006133c57a8a8709822acc18d80a1120256042698a9f05ba4f140dd898c823b0c440014117a24e2b6458882f70bae454c58b84f50636135457f81171612108c5028ae6822f449c26a8aff0bba2c448a98b1709ea2b642dc8a0515ce044423489cb26d20ce454f896d05ba4f341998576821b29a4aaf8a5e82171a0439080c18dda030204fc02d031a027a04bc031012d03be2b2876313560a2a06fca652572298200ec003003a4b2c61e401d868600f464a800b193a) (q (ReplayFast.packedGroup 6 0x174c000853326ba001c16789d700460024012800508724174a1287c9002900ae5348a610e8a297a012c0070006175c18c8037059e00148a385d3000214cc9ae809913ae008c02080190e8a22f200cca5f05622a9200ac4310006175c18c8037228e4d7416789d700a6174c095801f1432137c06b86bb01361b24530810d14d5001e0028003000200dc8a385d30a664d742eb83190796001c8d7806d015202bc00d802b003e005426a887b1c62006422f80450b4a00d404b8039004a21f4a114025804a00bc02081af14b500e6011802590fa009201ac0030bae0c648d780af228e01b42e980010a6602a41e5801b005600549ae801f10f6006402284d5000a1694177812b119207e499f81dd017a001c1e98037059e00b47fe80391f9202247ac901b20a2417482a8f9d05320be401a842d024900e600485230de24ba449689a700ae26b200dc0030bae00b42e980010a66452401b857711ae136a003c1991e41001600191470bae04ac00185d7000a174c8a3800700020f2c0428087005a006c015402f804602640208e4521fd00ae01c954f10de007a00dd1490036130c8b883fa800b000c01685d3000214cc01b80052292470c960817b09b5001600185d70632001c0ea802b05de0bcc7eb8037004600b42e980010a66451c09f801f000a00bc7e4803f008350045334005a4a6001201fc0eb1c8a3caa017c0ef234206fc2a984748057000c2eb8319000e00b48a385d3000214cc9ae802b005d00f62ee91a8805f0bcc8e7813f13ae001601b82cf007e0a7c41e80d108420014144402b8006175c18c9253228e174c000853326ba00a617989d6800f000c86785d70632475ca9e825b098e18a48669253005a04448a385d3000214cc9ae83bb05e60bbc081810f000e00ac03984d500523f940ee81f92092021427988c901f60104210828d030200bc01e89d7001100f64eb87050bfa124c04680cd007a142436786a3207e098c06f403d806a062403d803d1eea39d47b9842b014d00f60c4807b009e04dc0748ebf1d7a0d7c9a3402f9cfe00247ed92d11fc23cdc7448fdf00fa3e0401a842b031e029a016c003228e174c000853326ba175c18c83c705e60bbc0958047005a0e3c00f8e312586232408a90cf098e54f48eb862904b607e4429402d8006451c2eb812b05de0bcc00085d3079a0f1c04a83790a664d741dd8319006e25bc08884870912075471885b50bca13cc024802f007a010c15380cf1cfe00b407192d11d123efc055821d013d00b67398f351e6600b403481df0bf618f42a6820304c2159a021cfc90006175c18c8037008500f67eb88dd13ae14241539000805f000c2eb800105de25bc24485e5090e16d427985d3228e0444179809506f214cc9ae8319006e002401788dd0b7214244eb86c3059e157c5098a40805f002402480030bae0004177896f0912179424385b509e6174c8a383190222075417983cd012a0de4299935d006e00f473f8509054e0b3c36386c90abe1b4c376802f1fc20af405a8abd285225d2024c0030bae0004177896f091217942e991470632044417980950a664d7401b803100870b3c2af86448083475c00a403d934620dc493403183aa008c0408e7e8023271c5408aad160656ac57d400ba3be416c02080108003015400185d30122451c2eb80010016135441080370206010c28f8eb908aa4cbc22e90cd2a7a024ca918f24802b00dc2bb400b8006174c01b853b00e2000c2eb831903aa451c00085d3006e0244024805105e60bbc4108043086e101c07a80152a9e018c04088dd00b210ec01e838100160a9c077803080c70f0ca8f845d2a2e39fa024c0030ba6024403885d700c60c640ea914700020bbc4108043086e00547448eb511ba0e04024804a80e3000c2eb831903aa451c00085d31fae024402a82ef1042010c21b849701e10156001955b006f000c2bc807701460c6c188807100aa01fc29a852f000202449ae84cf03aa02847eb808301623f847d88fc91f7e0a44059803729763bc47ed8405018502ce05991e3078502c62c3807e814301fc2c4800301460c4403f852f26ba01c44eb800301460c6c03f85351041020e2c4807e80ab0154463800280e7135436b4055800601542e9406581062b4202ad1c901460bbc00185e5098a25bc087831b0a6a015403980648107012c57c8b030cfa2c1a038c2f3014500be017899a809306bc024406f80de032c0628e6c80df3a1c05f8eee80d706940d38cca80b303e44a6405580060dbc89483b280870bbc1b583110636552c9d393af002a10dc29d403d88762054404403380660074001803d128a449c076403d807a00cc00e80ed000500f6019801d099a24ec0019153127e2504021893908ce015449b8799007a24d202ac003006600740049153128224fc27a84cd173a2d142238935216a241a021c033099e0072019c003006601ac4a180550e061b4c021809122a6250449f80090a4a50a40fd955d1239010e019806b00862514abb80558b7224fa019c0030ba624fc0218945000616e402c8533128200240378033173a50c415a8054806713d40218945006601c449b87a322920f841bc86e90d2a1422038c043128a10e41c183e480df000c02c80090a66250449a8067016e2e72033c5b9000603dc29286d303f655748a5891c80b3010c4a285b90122) (ReplayFast.packedGroup 6 0x2c0118005005a000c8a385d3000214cc9ae85d70632367470d82131f7e409c0cc80d51e420764a1280b901a61014780400b8006175c18c800b001200540088745011a02aa008c00b0006175c18c9147002216e40178013003629e2017c0091fae06bc0888aa68027002c00885b9005a000c2eb831900262a9c0889149003226f4554863f1515004601680030bae0c648a38ae30222452400c80111531004e00a8439000e002c00185d70b72006c08b8a91002644f2015c2f30075009600185d7228e174c26a801e802725b416e87a500060c6401b85dd0bb62b7c572803b241208240a481610025006e00a8439005a002c8a4801917b244f200cd3d912da1b8c00d4015805a0014003800b006e000c00080090ba614cc2eb8319228e2b4c5528a770b7206bc00a8acb22922b3c2ee872106722a3c177832f054657042bb40158016002400280030bae0c6455281af00022b4c2dc85d30a662b548a38a770f3e1e6c016800704c20eec00a821500323f6c1c2837b004a0ae4015804d0bce3a2430191a7011e3bc2015c0e70232477c79b40258006451c53b85d706322a9401b823d1f922a3c079896d1fc24b84068843d1d1245fc77840198006451c0028a770ba600042998ad50b8a2b4c3cf802d000e00dc13083bb0bae0c640cc80d51e420764a1280bd01a60f5c1cf8025070a0064753917f1e1900661c282150b8a00240019147003239bc04786190a15009627a9221272900661c2837b1d3a01342fd80e7023218148ef8f7523da3b6200ac0050006175c18c8aa500022b4c0038261005a451c2e9853326ba0eec01b8fbf005e409c0cc8f2103b20ae41c28e9f01a601a407f8f008017001c00280030ba600042999147002a006400581af12e216e4018400b80320ad400a8007000a00b400191470ba60004299935d0bae0c6401b802b0b7600c401780250fd655545d682dd12da00d47e480f325c20f5c744945b04623ec40058060804b00dc00185d70632451c2e980010a664d7400c82b5000a0054017802504263662012c0370006175c18c91470ba60004299935d00320ad40158005000e00542dd8031005e0844107802d2aaa009403c886b18ca0b744b680351fb63f241c2837b01e64b84068806f1fc20f5c744843328b608c408d8fb100163cda01ac96d0dc60b740038005005a000c8a385d3000214cc9ae85d7063200dc06a8f2103aa50943bb89d7021e0f5c8ce820728b60dbc3274025842617140124031856a25cc4918971020208f44ba8033007607ec064402b8032005400380050006451c2e980010a664d742eb8319005625cc491897112d6084c08085b9022225d40ea8e3d130e487c033402b80320ad400a8005005a000c8a3802b17de2f9c2dc8111229227845f5803d0f2100ae00c82b5002a001400191470ba60004299935d0bae0c6401b802b042600be7df80d5203500ae15a8d991af216e408881d5144639148d48790803300540028003228e174c00085330bae0c646668ccf1786084c2e28019004b00140168003228e174c000853326ba175c18c80371f7e066406a8f21284a275c1eb81fb00bd006600185d3000214cc2eb8319002a001466791471786084c418894b105a3334016935d006e068403581ad034627fc0888cc7204e0e141bd802f205a10cc179812b00ba3fb47a58e9f03fa04648ea91670556406a00ac0050006451c2e980010a664d742eb8319006e10e400a8019004a00ac3a28bc9042640b4017c0f300ea00a2015c02b002a000c00c8025228e175c18c8bc511123372015c0150006174c00c8025228e0004299935d0bae0c6408881d500562f2446e88368057000c2eb83190222075400a85d3003200948a380010a664d7427a802b034e066c4ee402b8ba6538c21c86bb0d7e1b242f89243057a07ec11782a71cfe0f4c7de4025800e001401680030ba6000429985d70632451c6828bcb0b721d1466f81112292003c67994e30d761af4a6286a9187e501c16e8ce91166044c23482f3042e38c41a383710a0d006621c8e8d0fd9005600380030ba6000429985d70632451c01b801503f600944d18953125216e415a823d003200ca012c0030bae0c648a395330dde1994012892712a2040431a89a5007600ca012c003228e175c18c95330dde1b2c2dc84f5004a0ad401580330bbe50c2015c037003325b401d8576802b000c2e985330bae0c648a38019002a13d492186c70d921b4c37687ed004b4ee448f40199346254c3f688050dd900564938951056a0052003c0030bae0bcc0034015a13e0af432686f6800f000c2eb8319006e0b3c8a385d3000214cc9ae8007002a04440ea80310032009401580411fae3f22015c003228e175c01b83190ba60004299935d059e001c4eb40198006451c2eb8015006e0c642e980010a664d741678007022200c400289d703aa3f5c00c8fc8804b00dc00185d70632451c2e980010a664d741678007005a00540888031000a452486381d50872275c7eb8fc9013216e40128a5b14ca1774085402585620e1c4de4015804a001c00185d7063200dc1678005005a451c2e980010a664d744eb9051002a2c0c025838315a1005600191470ba60004299935d000e175c18c8037059e275c0048023004a3954002802b002a2b4c55281af0c1e40ac33b40158006175c18c8037228e))) (q (ReplayFast.packedGroup 5 0x8c16f8099001a004c4de40158002001c26780030146174c05285330152138c01383b9015a02bc04580d901a600dc86d844f097a13349588283068e027409d401385be0034008c5b9155e2aa45528a730b8613d42338ead2b8e2a2c0228ab0801b12f415893f3001a29ac9588b14801b003400b8a65152a570457e400f95d62bc400b8aee800f000c00385d28017000c05185d306324582003c001099e028c00183110042007a002c00301460c4479e40018006489401b80030ba6175c18c80010a6600b40058011000a04448a48019003a177c0038339001e004c5818fd71471003e4cd8e0b001e28e2009c339252255cc33286790c2e290c0aa8df8800f002c0028019003a000c016914902221cfc2eb83190022451c2e980010a664d745558cfd140633bc10981551f290016008800300020014005802d228e174c299935d0bae0c640038cfb155633f40f187fc800f002c0258011000a000c2e980010a6600dc003801d00262c0c5688b0507060032009c5df009616ec11e84ef056a384a003c00b000e001400185d7004a004c01580648027002c0258011000600040028037000e174c299801500361b5400982b52296384a00dc04b006e1b2491083831b2a364408092431b2607ec01d40158022002c00380030ba6000429985d7006e383c705810100563832009c03700161bb4009857d1c1d004e008800b000a00b400191470ba60004299935d006e1e1c6ca80151c2500460018001000a00dc00585d30a66175c18c914714fe30746108c1b178e2fb415a801100964004aaf40118006451c01b800b1842175c18c8bc714fe0ad460d85b9124a044400c89e3003a531407e400b805a000c8a385d3000214cc9ae85d7063200dc00580230022004c6148bcf125a30bc60185b909ea06bc0889149003207544f4873f067a305c5de849d28c605541178f788027004400580030bae0c6401b80131306255c4d38111003216e404081170065004e008800b0006174c00085330bae0c6401b801b0026386c6878dcd0b72006408b8ca8802700dc00185d70632002c008801b0046084c009401b810206bc0888ce2802300dc0058023000a00b400191470ba60004299935d0bae0c640088d09179e334c687801587061ff2008c00b000a00dc23e8023005a000c8a385d3000214cc9ae8011035e4ba44d687fd125900460058005006e00b400185d3000214cc8a3801118522fd4617838309ea39842c240118022002c00280370b76008c01680030ba600042998013042636844618383022e3f6c01a8ca88027000c8a385d3000214cc9ae85d7063200dc7df819901aa3c840144011806e) (q (ReplayFast.packedGroup 3 0xc642668007097a133c08880a50f32002438b80750016275c00693d90f1e1d843d687951dc61e82006c0070146000c00084cf014a00842e98319022212f40048717079a48ec2d7811305de001402d84d310b500260018001000e133c05180210ba60294299879906224dc408880050632133401b80a9015e02b422784e301160b7c86d80d301b20eac1bc89d70012003c00a800d00222a0453489c715a6047c3c04011800600dc00084cd01460c4418c85d3000a001c08884cf014a14cc3cc80a909c612f422780ad015e022c06c82df07560de486d89d70046003c00a800d0b72004408290012a89004600889bc801b) (ReplayFast.packedGroup 0 0x28c17980030002008405185d3000a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok36043 : (runProg 6 (evenMask 217) (s36043,get4 s36043 0) p36043).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.H1 := by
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
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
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
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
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
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z318 := (m.upC 6 1 [7, 4] (by decide))
  have Z319 := (m.upC 6 1 [7, 2] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z324 := (m.upC 6 1 [4, 14] (by decide))
  have Z325 := (m.upC 6 1 [4, 22] (by decide))
  have Z327 := (m.upC 6 1 [2, 14] (by decide))
  have Z328 := (m.upC 6 1 [2, 22] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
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
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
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
  have Z440 := (m.sepC 9 (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z567 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z584 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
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
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z733 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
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
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z956 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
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
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1050 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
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
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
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
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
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
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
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
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1739 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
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
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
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
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1877 := (m.upC 36 0 [37, 32, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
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
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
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
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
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
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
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
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2484 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2515 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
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
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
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
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2746 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2749 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2757 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2758 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2764 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2800 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2806 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2807 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2812 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2813 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2821 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2853 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2856 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2860 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2862 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2866 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2869 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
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
  have Z2930 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2935 := (m.upC 56 0 [57, 48] (by decide))
  have Z2936 := (m.upC 56 0 [57, 40] (by decide))
  have Z2938 := (m.upC 56 0 [58, 60] (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2942 := (m.upC 56 0 [60, 48] (by decide))
  have Z2943 := (m.upC 56 0 [60, 40] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2946 := (m.upC 56 0 [48, 24] (by decide))
  have Z2947 := (m.upC 56 0 [40, 24] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2961 := (m.upC 56 1 [48, 40] (by decide))
  have Z2962 := (m.upC 56 1 [48, 24] (by decide))
  have Z2963 := (m.upC 56 1 [40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2970 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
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
  have Z3129 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3130 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3131 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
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
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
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
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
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
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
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
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3918 := (m.poolC true [28] [2, 4] 0 1 (by decide))
  have Z3947 := (m.poolC true [47] [2, 4] 1 0 (by decide))
  have Z3967 := (m.poolC true [59] [2, 4] 1 0 (by decide))
  have Z3978 := (m.poolC true [11, 19] [2] 1 0 (by decide))
  have Z3980 := (m.poolC true [11, 19] [4] 0 1 (by decide))
  have Z3982 := (m.poolC true [11, 21] [2] 1 0 (by decide))
  have Z3990 := (m.poolC true [11, 26] [2] 1 0 (by decide))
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
  have Z4028 := (m.poolC true [11, 49] [4] 0 1 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4033 := (m.poolC true [11, 52] [2] 0 0 (by decide))
  have Z4034 := (m.poolC true [11, 52] [2] 1 0 (by decide))
  have Z4036 := (m.poolC true [11, 52] [4] 0 1 (by decide))
  have Z4038 := (m.poolC true [11, 55] [2] 1 0 (by decide))
  have Z4040 := (m.poolC true [11, 55] [4] 0 1 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4044 := (m.poolC true [11, 59] [4] 0 1 (by decide))
  have Z4050 := (m.poolC true [13, 19] [2] 1 0 (by decide))
  have Z4052 := (m.poolC true [13, 19] [4] 0 1 (by decide))
  have Z4054 := (m.poolC true [13, 21] [2] 1 0 (by decide))
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4062 := (m.poolC true [13, 26] [2] 1 0 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4066 := (m.poolC true [13, 28] [2] 1 0 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4074 := (m.poolC true [13, 35] [2] 1 0 (by decide))
  have Z4078 := (m.poolC true [13, 37] [2] 1 0 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4086 := (m.poolC true [13, 42] [2] 1 0 (by decide))
  have Z4090 := (m.poolC true [13, 44] [2] 1 0 (by decide))
  have Z4098 := (m.poolC true [13, 49] [2] 1 0 (by decide))
  have Z4100 := (m.poolC true [13, 49] [4] 0 1 (by decide))
  have Z4102 := (m.poolC true [13, 50] [2] 1 0 (by decide))
  have Z4106 := (m.poolC true [13, 52] [2] 1 0 (by decide))
  have Z4107 := (m.poolC true [13, 52] [4] 0 0 (by decide))
  have Z4108 := (m.poolC true [13, 52] [4] 0 1 (by decide))
  have Z4110 := (m.poolC true [13, 55] [2] 1 0 (by decide))
  have Z4112 := (m.poolC true [13, 55] [4] 0 1 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4122 := (m.poolC true [19, 21] [2] 1 0 (by decide))
  have Z4124 := (m.poolC true [19, 21] [4] 0 1 (by decide))
  have Z4130 := (m.poolC true [19, 26] [2] 1 0 (by decide))
  have Z4132 := (m.poolC true [19, 26] [4] 0 1 (by decide))
  have Z4136 := (m.poolC true [19, 28] [4] 0 1 (by decide))
  have Z4138 := (m.poolC true [19, 31] [2] 1 0 (by decide))
  have Z4142 := (m.poolC true [19, 35] [2] 1 0 (by decide))
  have Z4145 := (m.poolC true [19, 37] [2] 0 0 (by decide))
  have Z4146 := (m.poolC true [19, 37] [2] 1 0 (by decide))
  have Z4147 := (m.poolC true [19, 37] [4] 0 0 (by decide))
  have Z4148 := (m.poolC true [19, 37] [4] 0 1 (by decide))
  have Z4150 := (m.poolC true [19, 41] [2] 1 0 (by decide))
  have Z4152 := (m.poolC true [19, 41] [4] 0 1 (by decide))
  have Z4154 := (m.poolC true [19, 42] [2] 1 0 (by decide))
  have Z4156 := (m.poolC true [19, 42] [4] 0 1 (by decide))
  have Z4158 := (m.poolC true [19, 44] [2] 1 0 (by decide))
  have Z4160 := (m.poolC true [19, 44] [4] 0 1 (by decide))
  have Z4162 := (m.poolC true [19, 47] [2] 1 0 (by decide))
  have Z4164 := (m.poolC true [19, 47] [4] 0 1 (by decide))
  have Z4166 := (m.poolC true [19, 49] [2] 1 0 (by decide))
  have Z4168 := (m.poolC true [19, 49] [4] 0 1 (by decide))
  have Z4170 := (m.poolC true [19, 50] [2] 1 0 (by decide))
  have Z4171 := (m.poolC true [19, 50] [4] 0 0 (by decide))
  have Z4174 := (m.poolC true [19, 52] [2] 1 0 (by decide))
  have Z4176 := (m.poolC true [19, 52] [4] 0 1 (by decide))
  have Z4178 := (m.poolC true [19, 55] [2] 1 0 (by decide))
  have Z4180 := (m.poolC true [19, 55] [4] 0 1 (by decide))
  have Z4182 := (m.poolC true [19, 59] [2] 1 0 (by decide))
  have Z4184 := (m.poolC true [19, 59] [4] 0 1 (by decide))
  have Z4194 := (m.poolC true [21, 26] [2] 1 0 (by decide))
  have Z4196 := (m.poolC true [21, 26] [4] 0 1 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4202 := (m.poolC true [21, 31] [2] 1 0 (by decide))
  have Z4204 := (m.poolC true [21, 31] [4] 0 1 (by decide))
  have Z4206 := (m.poolC true [21, 35] [2] 1 0 (by decide))
  have Z4208 := (m.poolC true [21, 35] [4] 0 1 (by decide))
  have Z4216 := (m.poolC true [21, 41] [4] 0 1 (by decide))
  have Z4218 := (m.poolC true [21, 42] [2] 1 0 (by decide))
  have Z4220 := (m.poolC true [21, 42] [4] 0 1 (by decide))
  have Z4226 := (m.poolC true [21, 47] [2] 1 0 (by decide))
  have Z4235 := (m.poolC true [21, 50] [4] 0 0 (by decide))
  have Z4244 := (m.poolC true [21, 55] [4] 0 1 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4318 := (m.poolC true [26, 31] [2] 1 0 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4326 := (m.poolC true [26, 37] [2] 1 0 (by decide))
  have Z4328 := (m.poolC true [26, 37] [4] 0 1 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4332 := (m.poolC true [26, 41] [4] 0 1 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4338 := (m.poolC true [26, 44] [2] 1 0 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4346 := (m.poolC true [26, 49] [2] 1 0 (by decide))
  have Z4348 := (m.poolC true [26, 49] [4] 0 1 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4352 := (m.poolC true [26, 50] [4] 0 1 (by decide))
  have Z4354 := (m.poolC true [26, 52] [2] 1 0 (by decide))
  have Z4355 := (m.poolC true [26, 52] [4] 0 0 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4358 := (m.poolC true [26, 55] [2] 1 0 (by decide))
  have Z4360 := (m.poolC true [26, 55] [4] 0 1 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4370 := (m.poolC true [28, 31] [2] 1 0 (by decide))
  have Z4374 := (m.poolC true [28, 35] [2] 1 0 (by decide))
  have Z4376 := (m.poolC true [28, 35] [4] 0 1 (by decide))
  have Z4380 := (m.poolC true [28, 37] [4] 0 1 (by decide))
  have Z4384 := (m.poolC true [28, 41] [4] 0 1 (by decide))
  have Z4386 := (m.poolC true [28, 42] [2] 1 0 (by decide))
  have Z4388 := (m.poolC true [28, 42] [4] 0 1 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4400 := (m.poolC true [28, 49] [4] 0 1 (by decide))
  have Z4404 := (m.poolC true [28, 50] [4] 0 1 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4412 := (m.poolC true [28, 55] [4] 0 1 (by decide))
  have Z4414 := (m.poolC true [28, 59] [2] 1 0 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4425 := (m.poolC true [31, 37] [2] 0 0 (by decide))
  have Z4426 := (m.poolC true [31, 37] [2] 1 0 (by decide))
  have Z4427 := (m.poolC true [31, 37] [4] 0 0 (by decide))
  have Z4430 := (m.poolC true [31, 41] [2] 1 0 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4438 := (m.poolC true [31, 44] [2] 1 0 (by decide))
  have Z4442 := (m.poolC true [31, 47] [2] 1 0 (by decide))
  have Z4446 := (m.poolC true [31, 49] [2] 1 0 (by decide))
  have Z4450 := (m.poolC true [31, 50] [2] 1 0 (by decide))
  have Z4454 := (m.poolC true [31, 52] [2] 1 0 (by decide))
  have Z4456 := (m.poolC true [31, 52] [4] 0 1 (by decide))
  have Z4458 := (m.poolC true [31, 55] [2] 1 0 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4470 := (m.poolC true [35, 37] [2] 1 0 (by decide))
  have Z4472 := (m.poolC true [35, 37] [4] 0 1 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4476 := (m.poolC true [35, 41] [4] 0 1 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4482 := (m.poolC true [35, 44] [2] 1 0 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4492 := (m.poolC true [35, 49] [4] 0 1 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4498 := (m.poolC true [35, 52] [2] 1 0 (by decide))
  have Z4502 := (m.poolC true [35, 55] [2] 1 0 (by decide))
  have Z4504 := (m.poolC true [35, 55] [4] 0 1 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4508 := (m.poolC true [35, 59] [4] 0 1 (by decide))
  have Z4534 := (m.poolC true [37, 50] [2] 1 0 (by decide))
  have Z4535 := (m.poolC true [37, 50] [4] 0 0 (by decide))
  have Z4536 := (m.poolC true [37, 50] [4] 0 1 (by decide))
  have Z4544 := (m.poolC true [37, 55] [4] 0 1 (by decide))
  have Z4546 := (m.poolC true [37, 59] [2] 1 0 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4556 := (m.poolC true [41, 42] [4] 0 1 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4568 := (m.poolC true [41, 49] [4] 0 1 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4571 := (m.poolC true [41, 50] [4] 0 0 (by decide))
  have Z4574 := (m.poolC true [41, 52] [2] 1 0 (by decide))
  have Z4576 := (m.poolC true [41, 52] [4] 0 1 (by decide))
  have Z4580 := (m.poolC true [41, 55] [4] 0 1 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4598 := (m.poolC true [42, 49] [2] 1 0 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4606 := (m.poolC true [42, 52] [2] 1 0 (by decide))
  have Z4610 := (m.poolC true [42, 55] [2] 1 0 (by decide))
  have Z4612 := (m.poolC true [42, 55] [4] 0 1 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4616 := (m.poolC true [42, 59] [4] 0 1 (by decide))
  have Z4628 := (m.poolC true [44, 49] [4] 0 1 (by decide))
  have Z4631 := (m.poolC true [44, 50] [4] 0 0 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4640 := (m.poolC true [44, 55] [4] 0 1 (by decide))
  have Z4642 := (m.poolC true [44, 59] [2] 1 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4655 := (m.poolC true [47, 50] [4] 0 0 (by decide))
  have Z4658 := (m.poolC true [47, 52] [2] 1 0 (by decide))
  have Z4662 := (m.poolC true [47, 55] [2] 1 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4675 := (m.poolC true [49, 50] [4] 0 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [4] 0 1 (by decide))
  have Z4682 := (m.poolC true [49, 55] [2] 1 0 (by decide))
  have Z4684 := (m.poolC true [49, 55] [4] 0 1 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4695 := (m.poolC true [50, 52] [4] 0 0 (by decide))
  have Z4698 := (m.poolC true [50, 55] [2] 1 0 (by decide))
  have Z4699 := (m.poolC true [50, 55] [4] 0 0 (by decide))
  have Z4700 := (m.poolC true [50, 55] [4] 0 1 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4710 := (m.poolC true [52, 55] [2] 1 0 (by decide))
  have Z4712 := (m.poolC true [52, 55] [4] 0 1 (by decide))
  have Z4714 := (m.poolC true [52, 59] [2] 1 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4722 := (m.poolC true [55, 59] [2] 1 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z4733 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [11, 13, 52] [] 0 0 (by decide))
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
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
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
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [11, 31, 50] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [11, 31, 52] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [11, 35, 50] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [11, 35, 52] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [11, 37, 50] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [11, 37, 52] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [11, 42, 52] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [11, 44, 52] [] 0 0 (by decide))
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
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [13, 19, 52] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [13, 35, 52] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [13, 42, 52] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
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
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [19, 26, 44] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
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
  have Z5119 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [19, 31, 50] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [19, 31, 52] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [19, 35, 52] [] 0 0 (by decide))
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
  have Z5158 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [19, 42, 49] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [19, 42, 50] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [19, 42, 52] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [19, 44, 49] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [19, 44, 52] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [19, 47, 52] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [19, 49, 52] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [19, 50, 52] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [19, 52, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [21, 26, 50] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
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
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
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
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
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
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 52] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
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
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 52] [] 0 0 (by decide))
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
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 52] [] 0 0 (by decide))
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
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [35, 42, 50] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [35, 44, 50] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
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
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [37, 42, 52] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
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
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [37, 52, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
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
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z6015 := (m.poolC false [3, 43] [60] 0 0 (by decide))
  have Z6041 := (m.poolC false [5, 15] [57] 0 0 (by decide))
  have Z6043 := (m.poolC false [5, 15] [60] 0 0 (by decide))
  have Z6095 := (m.poolC false [5, 51] [60] 0 0 (by decide))
  have Z6191 := (m.poolC false [10, 23] [60] 0 0 (by decide))
  have Z6219 := (m.poolC false [10, 43] [60] 0 0 (by decide))
  have Z6241 := (m.poolC false [12, 18] [57] 0 0 (by decide))
  have Z6245 := (m.poolC false [12, 20] [57] 0 0 (by decide))
  have Z6269 := (m.poolC false [12, 36] [57] 0 0 (by decide))
  have Z6271 := (m.poolC false [12, 36] [60] 0 0 (by decide))
  have Z6299 := (m.poolC false [15, 18] [60] 0 0 (by decide))
  have Z6307 := (m.poolC false [15, 23] [60] 0 0 (by decide))
  have Z6309 := (m.poolC false [15, 27] [57] 0 0 (by decide))
  have Z6319 := (m.poolC false [15, 33] [60] 0 0 (by decide))
  have Z6335 := (m.poolC false [15, 43] [60] 0 0 (by decide))
  have Z6359 := (m.poolC false [17, 23] [60] 0 0 (by decide))
  have Z6435 := (m.poolC false [18, 43] [60] 0 0 (by decide))
  have Z6443 := (m.poolC false [18, 51] [60] 0 0 (by decide))
  have Z6493 := (m.poolC false [23, 27] [57] 0 0 (by decide))
  have Z6495 := (m.poolC false [23, 27] [60] 0 0 (by decide))
  have Z6497 := (m.poolC false [23, 30] [57] 0 0 (by decide))
  have Z6517 := (m.poolC false [23, 43] [57] 0 0 (by decide))
  have Z6519 := (m.poolC false [23, 43] [60] 0 0 (by decide))
  have Z6525 := (m.poolC false [23, 51] [57] 0 0 (by decide))
  have Z6527 := (m.poolC false [23, 51] [60] 0 0 (by decide))
  have Z6555 := (m.poolC false [27, 43] [60] 0 0 (by decide))
  have Z6561 := (m.poolC false [27, 51] [57] 0 0 (by decide))
  have Z6563 := (m.poolC false [27, 51] [60] 0 0 (by decide))
  have Z6615 := (m.poolC false [33, 43] [60] 0 0 (by decide))
  have Z6639 := (m.poolC false [34, 43] [60] 0 0 (by decide))
  have Z6657 := (m.poolC false [36, 43] [57] 0 0 (by decide))
  have Z6675 := (m.poolC false [39, 43] [60] 0 0 (by decide))
  have Z6695 := (m.poolC false [43, 51] [60] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 30] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [10, 12, 17] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 36] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 43] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [10, 12, 51] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [10, 18, 20] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 20, 27] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 20, 43] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [10, 20, 51] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 27, 36] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 36, 43] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 36] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [12, 17, 18] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [12, 17, 30] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [12, 17, 43] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [12, 18, 33] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [12, 18, 43] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [12, 18, 51] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 23, 43] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [12, 23, 51] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 36, 51] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 20] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 36] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 20, 27] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 20, 43] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 27, 36] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 36, 43] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 43] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 20, 30] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 36, 43] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [20, 30, 43] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [20, 36, 43] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [23, 36, 43] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 36, 43] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  intro h28 h30 h44 h46 h52 h54 h64 h74 h84 h90 h94 h95 h108 h114 h123 h127 h128
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := negOk (f:=f) (i:=54) (fun eq => h54 ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u74 := posOk (f:=f) (i:=74) ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mpr h74)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u10 := (R u74 Z440 74)
  have u26 := (R u90 Z1288 90)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u122 := (R u126 (R u121 (R u90 Z2998 90) 121) 126)
  have u125 := (R u127 (R u126 (R u121 Z3151 121) 126) 127)
  have u119 := (R (R u127 (R (R (R Z3259 u95 95) u123 123) u125 125) 127) u128 128)
  have u111 := (R (R u127 (R (R (R Z3260 u95 95) u123 123) u125 125) 127) u128 128)
  have u103 := (R u119 (R u111 (R u71 Z2023 71) 111) 119)
  have u47 := (R u111 Z2401 111)
  have u55 := (R u119 Z2825 119)
  have good : Claims4 f s36043 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z4354,(R Z7523 u28 28),(R u1 Z5 1)⟩,⟨Z880,Z4981,Z880,Z880⟩,⟨Z1928,Z5469,Z1928,Z1928⟩,⟨Z3357,Z5829,Z3357,Z3357⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),Z4576,(R (R (R (R Z7792 u44 44) u52 52) u95 95) u108 108),(R u71 (R u65 Z221 65) 71)⟩,⟨Z1121,(R (R Z5096 u84 84) u114 114),Z1121,Z1121⟩,⟨(R (R (R Z2159 u10 10) u44 44) u46 46),(R Z5553 u114 114),(R (R (R Z2159 u10 10) u44 44) u46 46),(R (R (R Z2159 u10 10) u44 44) u46 46)⟩,⟨Z3620,Z6780,Z3620,Z3620⟩⟩,⟨⟨(R u90 (R u74 Z469 74) 90),(R Z4765 u84 84),(R u90 (R u74 Z469 74) 90),(R u90 (R u74 Z469 74) 90)⟩,⟨(R Z1365 u28 28),(R Z5170 u84 84),(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨(R u121 Z2548 121),Z5635,(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3840,(R (R Z6967 u44 44) u108 108),Z3840,Z3840⟩⟩,⟨⟨(R u74 Z689 74),Z4864,(R u74 Z689 74),(R u74 Z689 74)⟩,⟨Z1726,Z5273,Z1726,Z1726⟩,⟨(R (R (R Z2904 u52 52) u54 54) u64 64),Z5721,(R (R (R Z2904 u52 52) u54 54) u64 64),(R (R (R Z2904 u52 52) u54 54) u64 64)⟩,⟨Z4107,(R (R Z7303 u44 44) u108 108),Z4107,Z4107⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z4404,(R (R (R Z7593 u28 28) u44 44) u108 108),(R u65 Z30 65)⟩,⟨Z958,Z5000,Z958,Z958⟩,⟨Z1972,Z5491,Z1972,Z1972⟩,⟨Z3436,(R Z5860 u114 114),Z3436,Z3436⟩⟩,⟨⟨Z297,Z4642,Z297,Z297⟩,⟨(R u71 Z1167 71),(R Z5113 u84 84),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R (R Z2316 u46 46) u47 47),(R Z5573 u114 114),(R (R Z2316 u46 46) u47 47),(R (R Z2316 u46 46) u47 47)⟩,⟨Z3712,(R Z6816 u52 52),Z3712,Z3712⟩⟩,⟨⟨Z514,Z4801,Z514,Z514⟩,⟨Z1447,Z5208,Z1447,Z1447⟩,⟨(R u119 Z2646 119),(R Z5657 u114 114),(R u119 Z2646 119),(R u119 Z2646 119)⟩,⟨Z3877,(R (R Z7027 u44 44) u108 108),Z3877,Z3877⟩⟩,⟨⟨Z758,Z4887,Z758,Z758⟩,⟨Z1771,(R Z5301 u114 114),Z1771,Z1771⟩,⟨(R u57 Z2941 57),Z5744,(R u57 Z2941 57),(R u57 Z2941 57)⟩,⟨(R Z4148 u84 84),(R (R (R Z7358 u28 28) u44 44) u108 108),(R Z4148 u84 84),(R Z4148 u84 84)⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4456,(R Z7665 u52 52),(R u65 Z67 65)⟩,⟨Z1032,Z5038,Z1032,Z1032⟩,⟨Z2067,Z5517,Z2067,Z2067⟩,⟨Z3498,(R Z6309 u28 28),Z3498,Z3498⟩⟩,⟨⟨(R u7 Z336 7),Z4699,(R u7 Z336 7),(R u7 Z336 7)⟩,⟨Z1212,(R (R Z5132 u84 84) u114 114),Z1212,Z1212⟩,⟨(R u126 Z2390 126),Z5594,(R u126 Z2390 126),(R u126 Z2390 126)⟩,⟨Z3762,(R Z6876 u52 52),Z3762,Z3762⟩⟩,⟨⟨(R u74 Z573 74),Z4821,(R u74 Z573 74),(R u74 Z573 74)⟩,⟨Z1565,Z5232,Z1565,Z1565⟩,⟨(R (R Z2718 u84 84) u114 114),Z5675,(R (R Z2718 u84 84) u114 114),(R (R Z2718 u84 84) u114 114)⟩,⟨Z4010,(R Z7205 u28 28),Z4010,Z4010⟩⟩,⟨⟨Z796,(R Z4910 u84 84),Z796,Z796⟩,⟨Z1825,Z5431,Z1825,Z1825⟩,⟨(R u57 Z3022 57),Z5770,(R u57 Z3022 57),(R u57 Z3022 57)⟩,⟨(R Z4180 u84 84),(R Z7421 u52 52),(R Z4180 u84 84),(R Z4180 u84 84)⟩⟩⟩,⟨⟨⟨Z158,Z4504,(R (R Z7735 u28 28) u95 95),Z158⟩,⟨Z1076,(R Z5063 u84 84),Z1076,Z1076⟩,⟨(R u57 Z2086 57),Z5535,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨Z3572,(R (R Z6615 u44 44) u108 108),Z3572,Z3572⟩⟩,⟨⟨(R u71 Z369 71),Z4747,(R u71 Z369 71),(R u71 Z369 71)⟩,⟨(R u121 (R u90 Z1271 90) 121),(R Z5150 u84 84),(R u121 (R u90 Z1271 90) 121),(R u121 (R u90 Z1271 90) 121)⟩,⟨(R (R (R (R Z2477 u44 44) u46 46) u47 47) u64 64),Z5613,(R (R (R (R Z2477 u44 44) u46 46) u47 47) u64 64),(R (R (R (R Z2477 u44 44) u46 46) u47 47) u64 64)⟩,⟨Z3803,Z6920,Z3803,Z3803⟩⟩,⟨⟨Z644,(R Z4843 u114 114),Z644,Z644⟩,⟨(R u1 Z1668 1),Z5253,(R u1 Z1668 1),(R u1 Z1668 1)⟩,⟨(R u126 Z2812 126),(R Z5694 u114 114),(R u126 Z2812 126),(R u126 Z2812 126)⟩,⟨(R Z4052 u84 84),(R Z7251 u28 28),(R Z4052 u84 84),(R Z4052 u84 84)⟩⟩,⟨⟨(R u1 Z817 1),Z4955,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1871,Z5450,Z1871,Z1871⟩,⟨(R (R u62 (R (R (R Z3194 u30 30) u46 46) u54 54) 62) u64 64),Z5800,(R (R u62 (R (R (R Z3194 u30 30) u46 46) u54 54) 62) u64 64),(R (R u62 (R (R (R Z3194 u30 30) u46 46) u54 54) 62) u64 64)⟩,⟨Z4248,(R (R Z7479 u44 44) u108 108),Z4248,Z4248⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z4360,(R (R Z7548 u44 44) u108 108),(R u1 Z17 1)⟩,⟨(R u90 Z907 90),Z4987,(R u90 Z907 90),(R u90 Z907 90)⟩,⟨(R (R Z1948 u46 46) u54 54),Z5476,(R (R Z1948 u46 46) u54 54),(R (R Z1948 u46 46) u54 54)⟩,⟨Z3376,Z5835,Z3376,Z3376⟩⟩,⟨⟨Z247,Z4594,(R (R Z7804 u44 44) u108 108),Z247⟩,⟨(R Z1127 u94 94),(R Z5100 u84 84),(R Z1127 u94 94),(R Z1127 u94 94)⟩,⟨(R u74 Z2180 74),Z5559,(R u74 Z2180 74),(R u74 Z2180 74)⟩,⟨Z3645,(R (R Z6789 u44 44) u108 108),Z3645,Z3645⟩⟩,⟨⟨(R u90 (R u74 Z478 74) 90),Z4771,(R u90 (R u74 Z478 74) 90),(R u90 (R u74 Z478 74) 90)⟩,⟨(R (R Z1392 u95 95) u123 123),(R Z5175 u84 84),(R (R Z1392 u95 95) u123 123),(R (R Z1392 u95 95) u123 123)⟩,⟨(R (R Z2581 u52 52) u54 54),(R Z5640 u114 114),(R (R Z2581 u52 52) u54 54),(R (R Z2581 u52 52) u54 54)⟩,⟨Z3859,(R Z6980 u52 52),Z3859,Z3859⟩⟩,⟨⟨(R u7 Z707 7),(R Z4870 u114 114),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1739,Z5282,Z1739,Z1739⟩,⟨(R u119 Z2911 119),(R Z5726 u114 114),(R u119 Z2911 119),(R u119 Z2911 119)⟩,⟨Z4114,Z7309,Z4114,Z4114⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z4416,(R (R Z7614 u44 44) u108 108),(R u65 Z34 65)⟩,⟨(R Z967 u84 84),Z5014,(R Z967 u84 84),(R Z967 u84 84)⟩,⟨Z1976,(R Z5496 u114 114),Z1976,Z1976⟩,⟨Z3451,(R (R Z6015 u44 44) u108 108),Z3451,Z3451⟩⟩,⟨⟨(R u71 Z318 71),Z4655,(R u71 Z318 71),(R u71 Z318 71)⟩,⟨Z1183,(R Z5119 u84 84),Z1183,Z1183⟩,⟨(R u111 Z2323 111),Z5578,(R u111 Z2323 111),(R u111 Z2323 111)⟩,⟨Z3719,(R Z6837 u52 52),Z3719,Z3719⟩⟩,⟨⟨Z535,Z4808,Z535,Z535⟩,⟨(R Z1470 u30 30),(R Z5216 u114 114),(R Z1470 u30 30),(R Z1470 u30 30)⟩,⟨Z2655,Z5661,Z2655,Z2655⟩,⟨Z3918,(R Z7178 u28 28),Z3918,Z3918⟩⟩,⟨⟨Z774,(R Z4892 u114 114),Z774,Z774⟩,⟨Z1788,Z5310,Z1788,Z1788⟩,⟨(R u57 Z2946 57),Z5750,(R u57 Z2946 57),(R u57 Z2946 57)⟩,⟨(R Z4156 u84 84),(R (R (R Z7393 u44 44) u52 52) u108 108),(R Z4156 u84 84),(R Z4156 u84 84)⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4470,(R (R Z7688 u28 28) u95 95),(R u65 Z71 65)⟩,⟨Z1051,(R Z5045 u114 114),Z1051,Z1051⟩,⟨Z2071,Z5522,Z2071,Z2071⟩,⟨Z3509,(R (R Z6435 u44 44) u108 108),Z3509,Z3509⟩⟩,⟨⟨(R u7 Z340 7),Z4710,(R u7 Z340 7),(R u7 Z340 7)⟩,⟨Z1224,(R Z5136 u84 84),Z1224,Z1224⟩,⟨Z2396,Z5600,Z2396,Z2396⟩,⟨Z3776,Z6903,Z3776,Z3776⟩⟩,⟨⟨(R u74 Z584 74),Z4826,(R u74 Z584 74),(R u74 Z584 74)⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),Z5237,(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,⟨(R (R Z2743 u54 54) u55 55),Z5680,(R (R Z2743 u54 54) u55 55),(R (R Z2743 u54 54) u55 55)⟩,⟨Z4024,Z7221,Z4024,Z4024⟩⟩,⟨⟨Z800,(R Z4917 u84 84),Z800,Z800⟩,⟨Z1850,(R Z5437 u114 114),Z1850,Z1850⟩,⟨Z3071,(R Z5776 u114 114),Z3071,Z3071⟩,⟨Z4196,(R (R Z7440 u44 44) u108 108),Z4196,Z4196⟩⟩⟩,⟨⟨⟨Z164,Z4535,(R (R (R Z7744 u28 28) u44 44) u108 108),Z164⟩,⟨Z1088,(R (R Z5067 u84 84) u114 114),Z1088,Z1088⟩,⟨(R u121 Z2112 121),Z5539,(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨Z3589,(R (R (R Z6695 u44 44) u52 52) u108 108),Z3589,Z3589⟩⟩,⟨⟨(R u1 Z398 1),(R Z4753 u84 84),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u121 Z1279 121),(R Z5155 u84 84),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R u111 Z2482 111),Z5620,(R u111 Z2482 111),(R u111 Z2482 111)⟩,⟨Z3823,Z6933,Z3823,Z3823⟩⟩,⟨⟨Z650,Z4847,Z650,Z650⟩,⟨(R u65 Z1694 65),Z5258,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u119 Z2852 119),Z5699,(R u119 Z2852 119),(R u119 Z2852 119)⟩,⟨Z4064,Z7266,Z4064,Z4064⟩⟩,⟨⟨(R u65 Z843 65),Z4963,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1879,Z5455,Z1879,Z1879⟩,⟨Z3318,Z5807,Z3318,Z3318⟩,⟨Z4326,Z7494,Z4326,Z4326⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4374,(R Z7569 u95 95),(R u65 Z21 65)⟩,⟨Z922,Z4992,Z922,Z922⟩,⟨Z1961,Z5481,Z1961,Z1961⟩,⟨Z3385,(R Z5841 u114 114),Z3385,Z3385⟩⟩,⟨⟨Z287,Z4610,(R (R Z7819 u44 44) u108 108),Z287⟩,⟨(R u7 Z1135 7),(R Z5105 u84 84),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z2209,Z5563,Z2209,Z2209⟩,⟨Z3666,(R Z6796 u28 28),Z3666,Z3666⟩⟩,⟨⟨(R u90 (R u74 Z485 74) 90),Z4777,(R u90 (R u74 Z485 74) 90),(R u90 (R u74 Z485 74) 90)⟩,⟨(R u90 Z1424 90),(R (R Z5180 u84 84) u114 114),(R u90 Z1424 90),(R u90 Z1424 90)⟩,⟨Z2613,Z5645,Z2613,Z2613⟩,⟨Z3863,(R Z6993 u28 28),Z3863,Z3863⟩⟩,⟨⟨(R u7 Z719 7),(R Z4877 u114 114),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1753,Z5288,Z1753,Z1753⟩,⟨Z2920,Z5733,Z2920,Z2920⟩,⟨(R Z4130 u84 84),Z7324,(R Z4130 u84 84),(R Z4130 u84 84)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4427,(R (R (R Z7628 u44 44) u52 52) u108 108),(R u1 Z41 1)⟩,⟨Z973,Z5022,Z973,Z973⟩,⟨Z2030,Z5501,Z2030,Z2030⟩,⟨Z3456,Z6191,Z3456,Z3456⟩⟩,⟨⟨(R u71 Z324 71),(R Z4675 u114 114),(R u71 Z324 71),(R u71 Z324 71)⟩,⟨Z1197,(R Z5123 u84 84),Z1197,Z1197⟩,⟨Z2339,Z5584,Z2339,Z2339⟩,⟨Z3737,(R (R Z6846 u28 28) u52 52),Z3737,Z3737⟩⟩,⟨⟨Z544,Z4813,Z544,Z544⟩,⟨(R (R (R Z1496 u94 94) u95 95) u125 125),Z5223,(R (R (R Z1496 u94 94) u95 95) u125 125),(R (R (R Z1496 u94 94) u95 95) u125 125)⟩,⟨Z2698,(R Z5666 u114 114),Z2698,Z2698⟩,⟨(R Z3980 u84 84),(R Z7186 u52 52),(R Z3980 u84 84),(R Z3980 u84 84)⟩⟩,⟨⟨Z782,Z4898,Z782,Z782⟩,⟨(R Z1813 u103 103),Z5422,(R Z1813 u103 103),(R Z1813 u103 103)⟩,⟨(R u121 Z2962 121),Z5759,(R u121 Z2962 121),(R u121 Z2962 121)⟩,⟨(R Z4164 u84 84),(R (R Z7407 u44 44) u108 108),(R Z4164 u84 84),(R Z4164 u84 84)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4478,(R (R Z7708 u44 44) u108 108),(R u7 (R u1 Z100 1) 7)⟩,⟨Z1060,Z5051,Z1060,Z1060⟩,⟨Z2075,(R Z5526 u114 114),Z2075,Z2075⟩,⟨Z3521,(R Z6497 u95 95),Z3521,Z3521⟩⟩,⟨⟨(R u71 Z361 71),Z4722,(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R Z1231 u84 84),(R Z5141 u84 84),(R Z1231 u84 84),(R Z1231 u84 84)⟩,⟨(R u111 Z2434 111),Z5604,(R u111 Z2434 111),(R u111 Z2434 111)⟩,⟨Z3783,(R Z6907 u28 28),Z3783,Z3783⟩⟩,⟨⟨Z599,(R Z4832 u114 114),Z599,Z599⟩,⟨Z1649,Z5243,Z1649,Z1649⟩,⟨(R u119 Z2757 119),Z5684,(R u119 Z2757 119),(R u119 Z2757 119)⟩,⟨Z4033,(R Z7228 u28 28),Z4033,Z4033⟩⟩,⟨⟨Z805,Z4926,Z805,Z805⟩,⟨Z1860,Z5441,Z1860,Z1860⟩,⟨(R (R (R (R Z3097 u28 28) u44 44) u52 52) u64 64),Z5783,(R (R (R (R Z3097 u28 28) u44 44) u52 52) u64 64),(R (R (R (R Z3097 u28 28) u44 44) u52 52) u64 64)⟩,⟨Z4206,(R (R (R Z7449 u28 28) u44 44) u108 108),Z4206,Z4206⟩⟩⟩,⟨⟨⟨(R Z190 u84 84),Z4548,(R (R (R Z7755 u28 28) u44 44) u108 108),(R Z190 u84 84)⟩,⟨(R (R Z1102 u30 30) u54 54),(R Z5088 u84 84),(R (R Z1102 u30 30) u54 54),(R (R Z1102 u30 30) u54 54)⟩,⟨(R u121 Z2121 121),Z5544,(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨Z3595,Z6748,Z3595,Z3595⟩⟩,⟨⟨(R u74 (R u65 Z418 65) 74),(R Z4757 u84 84),(R u74 (R u65 Z418 65) 74),(R u74 (R u65 Z418 65) 74)⟩,⟨(R u90 (R u74 Z1322 74) 90),(R Z5160 u84 84),(R u90 (R u74 Z1322 74) 90),(R u90 (R u74 Z1322 74) 90)⟩,⟨(R (R Z2506 u108 108) u128 128),(R Z5626 u114 114),(R (R Z2506 u108 108) u128 128),(R (R Z2506 u108 108) u128 128)⟩,⟨Z3829,(R (R Z6942 u44 44) u108 108),Z3829,Z3829⟩⟩,⟨⟨(R (R (R Z675 u10 10) u30 30) u46 46),(R Z4853 u114 114),(R (R (R Z675 u10 10) u30 30) u46 46),(R (R (R Z675 u10 10) u30 30) u46 46)⟩,⟨(R u65 Z1701 65),(R Z5262 u114 114),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R u127 (R u119 Z2862 119) 127),Z5705,(R u127 (R u119 Z2862 119) 127),(R u127 (R u119 Z2862 119) 127)⟩,⟨Z4078,Z7278,Z4078,Z4078⟩⟩,⟨⟨(R u65 Z851 65),Z4971,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1905,Z5459,Z1905,Z1905⟩,⟨Z3335,Z5812,Z3335,Z3335⟩,⟨Z4334,Z7501,Z4334,Z4334⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4386,Z7581,(R u65 Z26 65)⟩,⟨Z940,(R Z4996 u114 114),Z940,Z940⟩,⟨Z1966,Z5486,Z1966,Z1966⟩,⟨Z3427,Z5850,Z3427,Z3427⟩⟩,⟨⟨Z293,(R Z4628 u114 114),(R (R (R Z7838 u44 44) u52 52) u108 108),Z293⟩,⟨(R u7 Z1146 7),(R (R Z5109 u84 84) u114 114),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u111 Z2228 111),Z5568,(R u111 Z2228 111),(R u111 Z2228 111)⟩,⟨Z3691,Z6806,Z3691,Z3691⟩⟩,⟨⟨Z496,Z4781,Z496,Z496⟩,⟨(R u90 Z1433 90),(R Z5185 u84 84),(R u90 Z1433 90),(R u90 Z1433 90)⟩,⟨(R u119 Z2640 119),Z5653,(R u119 Z2640 119),(R u119 Z2640 119)⟩,⟨Z3873,(R (R (R Z7005 u44 44) u95 95) u108 108),Z3873,Z3873⟩⟩,⟨⟨(R u111 (R u71 Z740 71) 111),(R Z4883 u114 114),(R u111 (R u71 Z740 71) 111),(R u111 (R u71 Z740 71) 111)⟩,⟨(R Z1762 u114 114),Z5294,(R Z1762 u114 114),(R Z1762 u114 114)⟩,⟨(R u57 Z2936 57),(R Z5738 u114 114),(R u57 Z2936 57),(R u57 Z2936 57)⟩,⟨(R Z4142 u84 84),Z7332,(R Z4142 u84 84),(R Z4142 u84 84)⟩⟩⟩,⟨⟨⟨(R u74 (R u65 Z63 65) 74),Z4442,(R Z7641 u52 52),(R u74 (R u65 Z63 65) 74)⟩,⟨(R (R Z994 u28 28) u52 52),Z5032,(R (R Z994 u28 28) u52 52),(R (R Z994 u28 28) u52 52)⟩,⟨Z2044,Z5509,Z2044,Z2044⟩,⟨Z3472,Z6269,Z3472,Z3472⟩⟩,⟨⟨(R u71 Z330 71),(R Z4686 u114 114),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨Z1202,(R Z5128 u84 84),Z1202,Z1202⟩,⟨(R u126 Z2382 126),Z5590,(R u126 Z2382 126),(R u126 Z2382 126)⟩,⟨Z3758,(R (R Z6865 u44 44) u108 108),Z3758,Z3758⟩⟩,⟨⟨(R (R Z567 u10 10) u28 28),Z4817,(R (R Z567 u10 10) u28 28),(R (R Z567 u10 10) u28 28)⟩,⟨Z1554,Z5227,Z1554,Z1554⟩,⟨(R (R Z2714 u84 84) u114 114),Z5670,(R (R Z2714 u84 84) u114 114),(R (R Z2714 u84 84) u114 114)⟩,⟨Z3996,(R Z7200 u52 52),Z3996,Z3996⟩⟩,⟨⟨Z787,(R Z4906 u84 84),Z787,Z787⟩,⟨(R Z1817 u103 103),Z5426,(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨(R u62 (R u57 Z2970 57) 62),Z5765,(R u62 (R u57 Z2970 57) 62),(R u62 (R u57 Z2970 57) 62)⟩,⟨(R Z4171 u84 84),(R Z7413 u28 28),(R Z4171 u84 84),(R Z4171 u84 84)⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R Z4492 u114 114),Z7718,(R u71 (R u65 Z126 65) 71)⟩,⟨Z1072,(R Z5059 u84 84),Z1072,Z1072⟩,⟨(R Z2079 u103 103),Z5530,(R Z2079 u103 103),(R Z2079 u103 103)⟩,⟨Z3531,(R Z6527 u52 52),Z3531,Z3531⟩⟩,⟨⟨(R u71 Z365 71),Z4741,(R u71 Z365 71),(R u71 Z365 71)⟩,⟨(R u57 Z1248 57),(R Z5145 u84 84),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R u127 (R u111 Z2446 111) 127),Z5609,(R u127 (R u111 Z2446 111) 127),(R u127 (R u111 Z2446 111) 127)⟩,⟨Z3789,(R (R Z6913 u44 44) u108 108),Z3789,Z3789⟩⟩,⟨⟨Z628,Z4836,Z628,Z628⟩,⟨(R (R (R Z1656 u94 94) u95 95) u128 128),Z5249,(R (R (R Z1656 u94 94) u95 95) u128 128),(R (R (R Z1656 u94 94) u95 95) u128 128)⟩,⟨(R Z2770 u125 125),Z5689,(R Z2770 u125 125),(R Z2770 u125 125)⟩,⟨Z4040,(R (R Z7244 u44 44) u108 108),Z4040,Z4040⟩⟩,⟨⟨Z809,Z4935,Z809,Z809⟩,⟨Z1867,Z5446,Z1867,Z1867⟩,⟨(R (R (R Z3123 u108 108) u122 122) u128 128),Z5793,(R (R (R Z3123 u108 108) u122 122) u128 128),(R (R (R Z3123 u108 108) u122 122) u128 128)⟩,⟨Z4220,Z7463,Z4220,Z4220⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R Z4568 u114 114),(R (R (R Z7772 u44 44) u95 95) u108 108),(R u7 (R u1 Z195 1) 7)⟩,⟨Z1112,(R Z5092 u84 84),Z1112,Z1112⟩,⟨(R u121 Z2128 121),Z5548,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨Z3616,Z6766,Z3616,Z3616⟩⟩,⟨⟨(R u65 Z427 65),(R Z4761 u84 84),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1358,(R Z5165 u84 84),Z1358,Z1358⟩,⟨(R u57 Z2515 57),Z5630,(R u57 Z2515 57),(R u57 Z2515 57)⟩,⟨Z3833,(R (R Z6955 u44 44) u108 108),Z3833,Z3833⟩⟩,⟨⟨(R u74 Z679 74),Z4857,(R u74 Z679 74),(R u74 Z679 74)⟩,⟨Z1712,Z5269,Z1712,Z1712⟩,⟨Z2878,Z5712,Z2878,Z2878⟩,⟨(R Z4098 u114 114),Z7294,(R Z4098 u114 114),(R Z4098 u114 114)⟩⟩,⟨⟨Z859,Z4975,Z859,Z859⟩,⟨(R Z1921 u103 103),Z5465,(R Z1921 u103 103),(R Z1921 u103 103)⟩,⟨Z3351,Z5820,Z3351,Z3351⟩,⟨(R Z4346 u114 114),(R Z7512 u28 28),(R Z4346 u114 114),(R Z4346 u114 114)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z4355,(R Z7525 u28 28),(R u1 Z6 1)⟩,⟨(R Z885 u26 26),Z4984,(R Z885 u26 26),(R Z885 u26 26)⟩,⟨Z1931,Z5470,Z1931,Z1931⟩,⟨Z3372,Z5830,Z3372,Z3372⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),Z4580,(R (R Z7799 u44 44) u108 108),(R u71 (R u65 Z231 65) 71)⟩,⟨(R Z1123 u94 94),(R Z5097 u84 84),(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨(R (R (R Z2162 u10 10) u44 44) u46 46),Z5555,(R (R (R Z2162 u10 10) u44 44) u46 46),(R (R (R Z2162 u10 10) u44 44) u46 46)⟩,⟨Z3635,Z6782,Z3635,Z3635⟩⟩,⟨⟨(R u90 (R u74 Z472 74) 90),(R Z4766 u84 84),(R u90 (R u74 Z472 74) 90),(R u90 (R u74 Z472 74) 90)⟩,⟨(R (R Z1389 u95 95) u123 123),(R (R Z5172 u84 84) u114 114),(R (R Z1389 u95 95) u123 123),(R (R Z1389 u95 95) u123 123)⟩,⟨(R u121 Z2550 121),Z5636,(R u121 Z2550 121),(R u121 Z2550 121)⟩,⟨Z3841,(R Z6969 u52 52),Z3841,Z3841⟩⟩,⟨⟨(R u74 Z691 74),Z4865,(R u74 Z691 74),(R u74 Z691 74)⟩,⟨Z1729,Z5274,Z1729,Z1729⟩,⟨(R u119 Z2905 119),Z5722,(R u119 Z2905 119),(R u119 Z2905 119)⟩,⟨Z4108,(R Z7305 u52 52),Z4108,Z4108⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z4408,(R (R Z7595 u28 28) u52 52),(R u65 Z31 65)⟩,⟨Z961,Z5007,Z961,Z961⟩,⟨Z1973,Z5492,Z1973,Z1973⟩,⟨Z3437,Z5864,Z3437,Z3437⟩⟩,⟨⟨Z298,Z4644,Z298,Z298⟩,⟨(R u119 (R u71 Z1171 71) 119),(R Z5115 u84 84),(R u119 (R u71 Z1171 71) 119),(R u119 (R u71 Z1171 71) 119)⟩,⟨(R (R Z2318 u46 46) u47 47),(R Z5574 u114 114),(R (R Z2318 u46 46) u47 47),(R (R Z2318 u46 46) u47 47)⟩,⟨Z3713,(R (R Z6825 u44 44) u108 108),Z3713,Z3713⟩⟩,⟨⟨Z515,Z4802,Z515,Z515⟩,⟨Z1461,Z5210,Z1461,Z1461⟩,⟨Z2649,Z5658,Z2649,Z2649⟩,⟨Z3878,(R (R (R Z7032 u44 44) u52 52) u108 108),Z3878,Z3878⟩⟩,⟨⟨Z765,(R Z4889 u114 114),Z765,Z765⟩,⟨Z1773,Z5305,Z1773,Z1773⟩,⟨(R u57 Z2942 57),Z5745,(R u57 Z2942 57),(R u57 Z2942 57)⟩,⟨(R Z4150 u84 84),(R Z7375 u52 52),(R Z4150 u84 84),(R Z4150 u84 84)⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4458,(R (R Z7674 u44 44) u108 108),(R u65 Z68 65)⟩,⟨Z1044,Z5039,Z1044,Z1044⟩,⟨Z2068,Z5518,Z2068,Z2068⟩,⟨Z3500,Z6319,Z3500,Z3500⟩⟩,⟨⟨(R u7 Z337 7),Z4700,(R u7 Z337 7),(R u7 Z337 7)⟩,⟨Z1217,(R Z5133 u84 84),Z1217,Z1217⟩,⟨(R u126 Z2391 126),Z5595,(R u126 Z2391 126),(R u126 Z2391 126)⟩,⟨Z3763,(R (R (R Z6879 u44 44) u52 52) u108 108),Z3763,Z3763⟩⟩,⟨⟨(R u74 Z574 74),Z4822,(R u74 Z574 74),(R u74 Z574 74)⟩,⟨Z1606,Z5233,Z1606,Z1606⟩,⟨Z2719,Z5676,Z2719,Z2719⟩,⟨Z4014,(R (R Z7211 u44 44) u108 108),Z4014,Z4014⟩⟩,⟨⟨Z797,(R Z4911 u84 84),Z797,Z797⟩,⟨Z1831,Z5432,Z1831,Z1831⟩,⟨(R u57 Z3032 57),Z5771,(R u57 Z3032 57),(R u57 Z3032 57)⟩,⟨(R Z4182 u84 84),(R Z7424 u28 28),(R Z4182 u84 84),(R Z4182 u84 84)⟩⟩⟩,⟨⟨⟨Z161,Z4506,(R (R (R (R Z7737 u28 28) u44 44) u95 95) u108 108),Z161⟩,⟨Z1077,(R Z5064 u84 84),Z1077,Z1077⟩,⟨(R u57 Z2089 57),(R Z5536 u114 114),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨Z3574,(R (R Z6639 u44 44) u108 108),Z3574,Z3574⟩⟩,⟨⟨(R u71 Z370 71),Z4748,(R u71 Z370 71),(R u71 Z370 71)⟩,⟨(R u121 Z1274 121),(R (R Z5151 u84 84) u114 114),(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨(R (R (R Z2478 u46 46) u47 47) u64 64),Z5614,(R (R (R Z2478 u46 46) u47 47) u64 64),(R (R (R Z2478 u46 46) u47 47) u64 64)⟩,⟨Z3805,Z6921,Z3805,Z3805⟩⟩,⟨⟨Z646,Z4844,Z646,Z646⟩,⟨(R u1 Z1672 1),Z5254,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R u126 Z2813 126),(R Z5695 u114 114),(R u126 Z2813 126),(R u126 Z2813 126)⟩,⟨Z4054,(R (R (R Z7253 u28 28) u44 44) u108 108),Z4054,Z4054⟩⟩,⟨⟨(R u1 Z823 1),Z4959,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1873,Z5451,Z1873,Z1873⟩,⟨(R u126 Z3207 126),(R Z5803 u114 114),(R u126 Z3207 126),(R u126 Z3207 126)⟩,⟨Z4316,(R (R (R Z7484 u44 44) u52 52) u108 108),Z4316,Z4316⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z4362,(R (R Z7557 u44 44) u108 108),(R u1 Z18 1)⟩,⟨(R (R Z913 u84 84) u114 114),Z4988,(R (R Z913 u84 84) u114 114),(R (R Z913 u84 84) u114 114)⟩,⟨Z1951,Z5477,Z1951,Z1951⟩,⟨Z3378,(R Z5838 u114 114),Z3378,Z3378⟩⟩,⟨⟨Z267,(R Z4598 u114 114),(R (R Z7808 u44 44) u108 108),Z267⟩,⟨(R Z1128 u94 94),(R Z5102 u84 84),(R Z1128 u94 94),(R Z1128 u94 94)⟩,⟨(R (R Z2183 u108 108) u122 122),(R Z5560 u114 114),(R (R Z2183 u108 108) u122 122),(R (R Z2183 u108 108) u122 122)⟩,⟨Z3649,(R Z6791 u52 52),Z3649,Z3649⟩⟩,⟨⟨(R u90 (R u74 Z480 74) 90),Z4772,(R u90 (R u74 Z480 74) 90),(R u90 (R u74 Z480 74) 90)⟩,⟨(R (R Z1393 u95 95) u123 123),(R Z5176 u84 84),(R (R Z1393 u95 95) u123 123),(R (R Z1393 u95 95) u123 123)⟩,⟨(R (R Z2582 u52 52) u54 54),(R Z5641 u114 114),(R (R Z2582 u52 52) u54 54),(R (R Z2582 u52 52) u54 54)⟩,⟨Z3860,(R Z6983 u95 95),Z3860,Z3860⟩⟩,⟨⟨(R u7 Z710 7),Z4872,(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1740,Z5283,Z1740,Z1740⟩,⟨(R u119 Z2914 119),Z5728,(R u119 Z2914 119),(R u119 Z2914 119)⟩,⟨Z4116,(R Z7311 u95 95),Z4116,Z4116⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4422,(R (R Z7619 u44 44) u108 108),(R u1 Z36 1)⟩,⟨(R Z968 u84 84),(R Z5015 u114 114),(R Z968 u84 84),(R Z968 u84 84)⟩,⟨(R u7 Z1981 7),(R Z5497 u114 114),(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨Z3452,Z6041,Z3452,Z3452⟩⟩,⟨⟨(R u71 Z319 71),Z4658,(R u71 Z319 71),(R u71 Z319 71)⟩,⟨Z1189,(R Z5120 u84 84),Z1189,Z1189⟩,⟨(R u111 Z2325 111),Z5579,(R u111 Z2325 111),(R u111 Z2325 111)⟩,⟨Z3722,(R (R Z6839 u28 28) u95 95),Z3722,Z3722⟩⟩,⟨⟨Z540,Z4809,Z540,Z540⟩,⟨(R Z1472 u30 30),Z5217,(R Z1472 u30 30),(R Z1472 u30 30)⟩,⟨(R u119 Z2658 119),Z5663,(R u119 Z2658 119),(R u119 Z2658 119)⟩,⟨Z3947,(R Z7179 u95 95),Z3947,Z3947⟩⟩,⟨⟨Z775,Z4894,Z775,Z775⟩,⟨Z1794,Z5419,Z1794,Z1794⟩,⟨(R u57 Z2947 57),(R Z5755 u114 114),(R u57 Z2947 57),(R u57 Z2947 57)⟩,⟨(R Z4158 u84 84),Z7398,(R Z4158 u84 84),(R Z4158 u84 84)⟩⟩⟩,⟨⟨⟨Z88,Z4472,(R (R (R Z7693 u28 28) u44 44) u108 108),Z88⟩,⟨Z1054,Z5047,Z1054,Z1054⟩,⟨Z2072,Z5523,Z2072,Z2072⟩,⟨Z3512,(R Z6443 u52 52),Z3512,Z3512⟩⟩,⟨⟨(R u7 Z341 7),Z4712,(R u7 Z341 7),(R u7 Z341 7)⟩,⟨Z1228,(R Z5138 u84 84),Z1228,Z1228⟩,⟨(R u111 Z2428 111),Z5601,(R u111 Z2428 111),(R u111 Z2428 111)⟩,⟨Z3778,Z6904,Z3778,Z3778⟩⟩,⟨⟨(R u74 Z586 74),Z4827,(R u74 Z586 74),(R u74 Z586 74)⟩,⟨(R (R Z1630 u30 30) u64 64),Z5238,(R (R Z1630 u30 30) u64 64),(R (R Z1630 u30 30) u64 64)⟩,⟨(R Z2744 u54 54),(R Z5681 u114 114),(R Z2744 u54 54),(R Z2744 u54 54)⟩,⟨(R Z4026 u114 114),(R (R Z7223 u44 44) u108 108),(R Z4026 u114 114),(R Z4026 u114 114)⟩⟩,⟨⟨Z801,(R Z4918 u84 84),Z801,Z801⟩,⟨Z1854,Z5438,Z1854,Z1854⟩,⟨(R (R (R Z3092 u44 44) u52 52) u64 64),(R Z5777 u114 114),(R (R (R Z3092 u44 44) u52 52) u64 64),(R (R (R Z3092 u44 44) u52 52) u64 64)⟩,⟨Z4200,(R Z7442 u52 52),Z4200,Z4200⟩⟩⟩,⟨⟨⟨Z185,Z4536,(R (R Z7746 u28 28) u52 52),Z185⟩,⟨(R (R Z1098 u30 30) u54 54),(R Z5068 u84 84),(R (R Z1098 u30 30) u54 54),(R (R Z1098 u30 30) u54 54)⟩,⟨(R u121 Z2115 121),Z5540,(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨Z3591,Z6715,Z3591,Z3591⟩⟩,⟨⟨(R u1 Z402 1),(R Z4754 u84 84),(R u1 Z402 1),(R u1 Z402 1)⟩,⟨(R u121 Z1280 121),(R Z5157 u84 84),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R u111 Z2484 111),Z5621,(R u111 Z2484 111),(R u111 Z2484 111)⟩,⟨Z3826,Z6934,Z3826,Z3826⟩⟩,⟨⟨Z651,Z4849,Z651,Z651⟩,⟨(R u65 Z1695 65),Z5259,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R u127 (R u119 Z2853 119) 127),Z5700,(R u127 (R u119 Z2853 119) 127),(R u127 (R u119 Z2853 119) 127)⟩,⟨Z4066,Z7267,Z4066,Z4066⟩⟩,⟨⟨(R u65 Z845 65),Z4964,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1893,Z5456,Z1893,Z1893⟩,⟨Z3319,Z5808,Z3319,Z3319⟩,⟨Z4328,Z7495,Z4328,Z4328⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4376,Z7572,(R u65 Z22 65)⟩,⟨Z926,Z4993,Z926,Z926⟩,⟨Z1962,(R Z5482 u114 114),Z1962,Z1962⟩,⟨Z3388,Z5844,Z3388,Z3388⟩⟩,⟨⟨Z288,Z4612,(R (R Z7823 u44 44) u108 108),Z288⟩,⟨(R u7 Z1137 7),(R Z5106 u84 84),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R (R Z2210 u44 44) u47 47),Z5564,(R (R Z2210 u44 44) u47 47),(R (R Z2210 u44 44) u47 47)⟩,⟨Z3675,Z6798,Z3675,Z3675⟩⟩,⟨⟨(R u90 (R u74 Z486 74) 90),(R Z4778 u114 114),(R u90 (R u74 Z486 74) 90),(R u90 (R u74 Z486 74) 90)⟩,⟨Z1427,(R (R Z5181 u84 84) u114 114),Z1427,Z1427⟩,⟨(R (R Z2634 u52 52) u55 55),Z5647,(R (R Z2634 u52 52) u55 55),(R (R Z2634 u52 52) u55 55)⟩,⟨Z3864,(R Z6995 u28 28),Z3864,Z3864⟩⟩,⟨⟨(R u7 Z722 7),Z4879,(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R Z1759 u114 114),Z5289,(R Z1759 u114 114),(R Z1759 u114 114)⟩,⟨Z2923,Z5734,Z2923,Z2923⟩,⟨(R Z4132 u84 84),Z7326,(R Z4132 u84 84),(R Z4132 u84 84)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4430,(R Z7633 u28 28),(R u1 Z42 1)⟩,⟨Z976,Z5025,Z976,Z976⟩,⟨Z2038,Z5503,Z2038,Z2038⟩,⟨Z3458,(R (R Z6219 u44 44) u108 108),Z3458,Z3458⟩⟩,⟨⟨(R u71 Z325 71),(R Z4676 u114 114),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨Z1199,(R Z5124 u84 84),Z1199,Z1199⟩,⟨(R Z2346 u125 125),Z5587,(R Z2346 u125 125),(R Z2346 u125 125)⟩,⟨Z3738,(R (R (R Z6852 u44 44) u95 95) u108 108),Z3738,Z3738⟩⟩,⟨⟨Z545,Z4814,Z545,Z545⟩,⟨(R (R (R Z1497 u94 94) u95 95) u125 125),Z5224,(R (R (R Z1497 u94 94) u95 95) u125 125),(R (R (R Z1497 u94 94) u95 95) u125 125)⟩,⟨Z2700,Z5667,Z2700,Z2700⟩,⟨Z3982,Z7188,Z3982,Z3982⟩⟩,⟨⟨Z783,Z4899,Z783,Z783⟩,⟨(R Z1814 u103 103),Z5423,(R Z1814 u103 103),(R Z1814 u103 103)⟩,⟨(R u121 Z2963 121),Z5761,(R u121 Z2963 121),(R u121 Z2963 121)⟩,⟨(R (R Z4166 u84 84) u114 114),(R Z7409 u52 52),(R (R Z4166 u84 84) u114 114),(R (R Z4166 u84 84) u114 114)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4482,(R Z7710 u52 52),(R u7 (R u1 Z101 1) 7)⟩,⟨Z1064,Z5052,Z1064,Z1064⟩,⟨Z2076,Z5527,Z2076,Z2076⟩,⟨Z3522,(R (R Z6517 u44 44) u108 108),Z3522,Z3522⟩⟩,⟨⟨(R u71 Z362 71),Z4724,(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R Z1233 u84 84),(R (R Z5142 u84 84) u114 114),(R Z1233 u84 84),(R Z1233 u84 84)⟩,⟨(R u127 (R u111 Z2437 111) 127),Z5605,(R u127 (R u111 Z2437 111) 127),(R u127 (R u111 Z2437 111) 127)⟩,⟨Z3784,Z6909,Z3784,Z3784⟩⟩,⟨⟨Z605,Z4833,Z605,Z605⟩,⟨(R (R Z1653 u94 94) u95 95),Z5245,(R (R Z1653 u94 94) u95 95),(R (R Z1653 u94 94) u95 95)⟩,⟨(R u119 Z2758 119),Z5685,(R u119 Z2758 119),(R u119 Z2758 119)⟩,⟨Z4034,(R (R Z7234 u44 44) u108 108),Z4034,Z4034⟩⟩,⟨⟨Z806,Z4927,Z806,Z806⟩,⟨Z1863,Z5443,Z1863,Z1863⟩,⟨(R (R (R (R Z3118 u108 108) u122 122) u123 123) u128 128),Z5784,(R (R (R (R Z3118 u108 108) u122 122) u123 123) u128 128),(R (R (R (R Z3118 u108 108) u122 122) u123 123) u128 128)⟩,⟨Z4208,(R (R Z7451 u28 28) u52 52),Z4208,Z4208⟩⟩⟩,⟨⟨⟨(R Z191 u84 84),Z4556,(R (R (R Z7759 u28 28) u44 44) u108 108),(R Z191 u84 84)⟩,⟨Z1103,(R Z5089 u84 84),Z1103,Z1103⟩,⟨(R u121 Z2123 121),(R Z5545 u114 114),(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨Z3596,Z6749,Z3596,Z3596⟩⟩,⟨⟨(R u74 (R u65 Z421 65) 74),(R Z4758 u84 84),(R u74 (R u65 Z421 65) 74),(R u74 (R u65 Z421 65) 74)⟩,⟨(R u90 (R u74 Z1328 74) 90),(R Z5161 u84 84),(R u90 (R u74 Z1328 74) 90),(R u90 (R u74 Z1328 74) 90)⟩,⟨Z2507,Z5627,Z2507,Z2507⟩,⟨Z3830,Z6947,Z3830,Z3830⟩⟩,⟨⟨(R (R Z676 u30 30) u46 46),Z4854,(R (R Z676 u30 30) u46 46),(R (R Z676 u30 30) u46 46)⟩,⟨(R u65 Z1703 65),Z5264,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R u127 (R u119 Z2866 119) 127),Z5708,(R u127 (R u119 Z2866 119) 127),(R u127 (R u119 Z2866 119) 127)⟩,⟨Z4082,(R (R Z7279 u44 44) u108 108),Z4082,Z4082⟩⟩,⟨⟨(R u65 Z853 65),Z4972,(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1914,Z5460,Z1914,Z1914⟩,⟨Z3337,Z5814,Z3337,Z3337⟩,⟨Z4338,(R Z7503 u95 95),Z4338,Z4338⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4388,(R (R Z7584 u44 44) u108 108),(R u65 Z27 65)⟩,⟨Z941,Z4997,Z941,Z941⟩,⟨Z1968,(R Z5488 u114 114),Z1968,Z1968⟩,⟨Z3428,(R Z5854 u114 114),Z3428,Z3428⟩⟩,⟨⟨Z294,Z4631,(R (R (R Z7844 u44 44) u52 52) u108 108),Z294⟩,⟨(R u71 Z1158 71),(R Z5110 u84 84),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R u111 Z2233 111),Z5569,(R u111 Z2233 111),(R u111 Z2233 111)⟩,⟨Z3707,(R Z6808 u28 28),Z3707,Z3707⟩⟩,⟨⟨Z499,Z4782,Z499,Z499⟩,⟨(R u90 Z1436 90),(R Z5187 u84 84),(R u90 Z1436 90),(R u90 Z1436 90)⟩,⟨Z2642,Z5654,Z2642,Z2642⟩,⟨Z3874,(R (R Z7012 u44 44) u108 108),Z3874,Z3874⟩⟩,⟨⟨(R u71 Z742 71),Z4884,(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R Z1763 u114 114),Z5296,(R Z1763 u114 114),(R Z1763 u114 114)⟩,⟨(R u57 Z2938 57),(R Z5739 u114 114),(R u57 Z2938 57),(R u57 Z2938 57)⟩,⟨(R Z4145 u84 84),Z7337,(R Z4145 u84 84),(R Z4145 u84 84)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z4446 u114 114),(R (R (R Z7648 u28 28) u44 44) u108 108),(R u65 Z64 65)⟩,⟨(R (R Z995 u28 28) u52 52),Z5034,(R (R Z995 u28 28) u52 52),(R (R Z995 u28 28) u52 52)⟩,⟨Z2047,Z5513,Z2047,Z2047⟩,⟨Z3477,Z6271,Z3477,Z3477⟩⟩,⟨⟨(R (R u71 Z333 71) u103 103),(R Z4688 u114 114),(R (R u71 Z333 71) u103 103),(R (R u71 Z333 71) u103 103)⟩,⟨Z1203,(R Z5129 u84 84),Z1203,Z1203⟩,⟨(R u126 Z2384 126),Z5591,(R u126 Z2384 126),(R u126 Z2384 126)⟩,⟨Z3759,(R Z6867 u52 52),Z3759,Z3759⟩⟩,⟨⟨(R (R (R Z569 u10 10) u28 28) u44 44),Z4818,(R (R (R Z569 u10 10) u28 28) u44 44),(R (R (R Z569 u10 10) u28 28) u44 44)⟩,⟨Z1558,Z5228,Z1558,Z1558⟩,⟨(R (R Z2715 u84 84) u114 114),Z5672,(R (R Z2715 u84 84) u114 114),(R (R Z2715 u84 84) u114 114)⟩,⟨Z3998,Z7202,Z3998,Z3998⟩⟩,⟨⟨Z788,(R Z4907 u84 84),Z788,Z788⟩,⟨Z1818,Z5427,Z1818,Z1818⟩,⟨(R u62 (R u57 Z2971 57) 62),Z5766,(R u62 (R u57 Z2971 57) 62),(R u62 (R u57 Z2971 57) 62)⟩,⟨(R Z4174 u84 84),Z7417,(R Z4174 u84 84),(R Z4174 u84 84)⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z4494,(R (R Z7719 u44 44) u108 108),(R u71 (R u65 Z127 65) 71)⟩,⟨Z1073,(R Z5060 u84 84),Z1073,Z1073⟩,⟨(R Z2080 u103 103),Z5532,(R Z2080 u103 103),(R Z2080 u103 103)⟩,⟨Z3534,(R (R (R Z6555 u28 28) u44 44) u108 108),Z3534,Z3534⟩⟩,⟨⟨(R u71 Z366 71),Z4744,(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R u121 (R u90 Z1265 90) 121),(R Z5146 u84 84),(R u121 (R u90 Z1265 90) 121),(R u121 (R u90 Z1265 90) 121)⟩,⟨(R u111 (R Z2449 u103 103) 111),Z5610,(R u111 (R Z2449 u103 103) 111),(R u111 (R Z2449 u103 103) 111)⟩,⟨Z3791,(R Z6915 u52 52),Z3791,Z3791⟩⟩,⟨⟨Z631,Z4838,Z631,Z631⟩,⟨(R (R Z1658 u94 94) u128 128),Z5250,(R (R Z1658 u94 94) u128 128),(R (R Z1658 u94 94) u128 128)⟩,⟨(R u126 Z2800 126),Z5690,(R u126 Z2800 126),(R u126 Z2800 126)⟩,⟨Z4042,(R Z7246 u52 52),Z4042,Z4042⟩⟩,⟨⟨Z810,Z4952,Z810,Z810⟩,⟨(R Z1868 u108 108),Z5447,(R Z1868 u108 108),(R Z1868 u108 108)⟩,⟨(R u62 (R u57 Z3129 57) 62),Z5794,(R u62 (R u57 Z3129 57) 62),(R u62 (R u57 Z3129 57) 62)⟩,⟨Z4226,(R (R Z7464 u44 44) u108 108),Z4226,Z4226⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),Z4570,(R (R Z7774 u52 52) u95 95),(R u7 (R u1 Z205 1) 7)⟩,⟨Z1114,(R Z5093 u84 84),Z1114,Z1114⟩,⟨Z2131,Z5549,Z2131,Z2131⟩,⟨Z3617,(R Z6770 u95 95),Z3617,Z3617⟩⟩,⟨⟨(R u65 Z428 65),(R (R Z4762 u84 84) u114 114),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1361,(R (R Z5166 u84 84) u114 114),Z1361,Z1361⟩,⟨(R u57 Z2518 57),(R Z5632 u114 114),(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3835,(R Z6957 u52 52),Z3835,Z3835⟩⟩,⟨⟨Z682,Z4860,Z682,Z682⟩,⟨Z1720,Z5270,Z1720,Z1720⟩,⟨(R (R (R (R Z2899 u52 52) u54 54) u55 55) u64 64),Z5713,(R (R (R (R Z2899 u52 52) u54 54) u55 55) u64 64),(R (R (R (R Z2899 u52 52) u54 54) u55 55) u64 64)⟩,⟨(R Z4100 u114 114),(R Z7297 u28 28),(R Z4100 u114 114),(R Z4100 u114 114)⟩⟩,⟨⟨Z864,Z4977,Z864,Z864⟩,⟨(R Z1923 u103 103),Z5466,(R Z1923 u103 103),(R Z1923 u103 103)⟩,⟨Z3352,Z5821,Z3352,Z3352⟩,⟨(R Z4348 u114 114),(R Z7513 u95 95),(R Z4348 u114 114),(R Z4348 u114 114)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z4356,(R (R Z7529 u28 28) u52 52),(R u1 Z7 1)⟩,⟨(R Z888 u26 26),(R Z4985 u114 114),(R Z888 u26 26),(R Z888 u26 26)⟩,⟨Z1937,Z5471,Z1937,Z1937⟩,⟨Z3373,Z5832,Z3373,Z3373⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),Z4582,(R Z7801 u52 52),(R u71 (R u65 Z232 65) 71)⟩,⟨(R Z1124 u94 94),(R Z5098 u84 84),(R Z1124 u94 94),(R Z1124 u94 94)⟩,⟨(R u74 Z2169 74),Z5556,(R u74 Z2169 74),(R u74 Z2169 74)⟩,⟨Z3642,(R Z6783 u28 28),Z3642,Z3642⟩⟩,⟨⟨(R u74 Z473 74),Z4769,(R u74 Z473 74),(R u74 Z473 74)⟩,⟨(R (R Z1390 u95 95) u123 123),(R Z5173 u84 84),(R (R Z1390 u95 95) u123 123),(R (R Z1390 u95 95) u123 123)⟩,⟨(R u121 Z2551 121),(R Z5638 u114 114),(R u121 Z2551 121),(R u121 Z2551 121)⟩,⟨Z3854,Z6976,Z3854,Z3854⟩⟩,⟨⟨(R u74 Z696 74),Z4866,(R u74 Z696 74),(R u74 Z696 74)⟩,⟨Z1732,Z5275,Z1732,Z1732⟩,⟨(R u119 Z2908 119),Z5723,(R u119 Z2908 119),(R u119 Z2908 119)⟩,⟨Z4110,Z7307,Z4110,Z4110⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z4412,(R (R (R Z7601 u44 44) u95 95) u108 108),(R u65 Z32 65)⟩,⟨(R Z964 u84 84),Z5008,(R Z964 u84 84),(R Z964 u84 84)⟩,⟨Z1974,(R Z5494 u114 114),Z1974,Z1974⟩,⟨Z3439,Z5866,Z3439,Z3439⟩⟩,⟨⟨(R u7 Z314 7),(R Z4650 u114 114),(R u7 Z314 7),(R u7 Z314 7)⟩,⟨(R u119 (R u71 Z1174 71) 119),(R Z5116 u84 84),(R u119 (R u71 Z1174 71) 119),(R u119 (R u71 Z1174 71) 119)⟩,⟨(R (R Z2319 u46 46) u47 47),(R Z5575 u114 114),(R (R Z2319 u46 46) u47 47),(R (R Z2319 u46 46) u47 47)⟩,⟨Z3715,(R Z6829 u28 28),Z3715,Z3715⟩⟩,⟨⟨Z519,Z4806,Z519,Z519⟩,⟨Z1464,Z5212,Z1464,Z1464⟩,⟨(R u119 Z2651 119),Z5659,(R u119 Z2651 119),(R u119 Z2651 119)⟩,⟨Z3879,Z7174,Z3879,Z3879⟩⟩,⟨⟨Z770,(R Z4890 u114 114),Z770,Z770⟩,⟨Z1779,Z5307,Z1779,Z1779⟩,⟨(R u57 Z2943 57),Z5747,(R u57 Z2943 57),(R u57 Z2943 57)⟩,⟨(R Z4152 u84 84),(R Z7386 u52 52),(R Z4152 u84 84),(R Z4152 u84 84)⟩⟩⟩,⟨⟨⟨(R u74 (R u65 Z69 65) 74),Z4462,(R Z7676 u52 52),(R u74 (R u65 Z69 65) 74)⟩,⟨Z1046,Z5040,Z1046,Z1046⟩,⟨Z2069,Z5519,Z2069,Z2069⟩,⟨Z3501,(R (R Z6335 u44 44) u108 108),Z3501,Z3501⟩⟩,⟨⟨(R u7 Z338 7),Z4702,(R u7 Z338 7),(R u7 Z338 7)⟩,⟨Z1222,(R Z5134 u84 84),Z1222,Z1222⟩,⟨(R u126 Z2393 126),Z5596,(R u126 Z2393 126),(R u126 Z2393 126)⟩,⟨Z3764,Z6901,Z3764,Z3764⟩⟩,⟨⟨(R u74 Z575 74),Z4823,(R u74 Z575 74),(R u74 Z575 74)⟩,⟨Z1614,Z5235,Z1614,Z1614⟩,⟨(R (R Z2740 u54 54) u55 55),Z5677,(R (R Z2740 u54 54) u55 55),(R (R Z2740 u54 54) u55 55)⟩,⟨Z4018,Z7215,Z4018,Z4018⟩⟩,⟨⟨Z798,(R Z4914 u84 84),Z798,Z798⟩,⟨(R (R Z1844 u44 44) u52 52),Z5433,(R (R Z1844 u44 44) u52 52),(R (R Z1844 u44 44) u52 52)⟩,⟨(R u57 Z3033 57),Z5772,(R u57 Z3033 57),(R u57 Z3033 57)⟩,⟨(R Z4184 u84 84),(R (R Z7430 u44 44) u108 108),(R Z4184 u84 84),(R Z4184 u84 84)⟩⟩⟩,⟨⟨⟨Z162,Z4508,(R Z7742 u28 28),Z162⟩,⟨Z1079,(R Z5065 u84 84),Z1079,Z1079⟩,⟨(R u57 Z2093 57),Z5537,(R u57 Z2093 57),(R u57 Z2093 57)⟩,⟨Z3575,(R (R Z6657 u44 44) u108 108),Z3575,Z3575⟩⟩,⟨⟨Z386,Z4749,Z386,Z386⟩,⟨(R u121 Z1276 121),(R Z5153 u84 84),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R (R (R Z2479 u44 44) u47 47) u64 64),Z5615,(R (R (R Z2479 u44 44) u47 47) u64 64),(R (R (R Z2479 u44 44) u47 47) u64 64)⟩,⟨Z3806,(R Z6922 u28 28),Z3806,Z3806⟩⟩,⟨⟨Z647,Z4845,Z647,Z647⟩,⟨(R u65 Z1689 65),Z5255,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u126 Z2818 126),(R Z5696 u114 114),(R u126 Z2818 126),(R u126 Z2818 126)⟩,⟨Z4056,(R (R Z7255 u28 28) u52 52),Z4056,Z4056⟩⟩,⟨⟨Z833,(R Z4960 u114 114),Z833,Z833⟩,⟨Z1874,Z5452,Z1874,Z1874⟩,⟨(R (R u126 (R (R (R Z3210 u94 94) u122 122) u125 125) 126) u128 128),(R Z5804 u114 114),(R (R u126 (R (R (R Z3210 u94 94) u122 122) u125 125) 126) u128 128),(R (R u126 (R (R (R Z3210 u94 94) u122 122) u125 125) 126) u128 128)⟩,⟨Z4318,Z7489,Z4318,Z4318⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4364,(R Z7559 u52 52),(R u65 Z19 65)⟩,⟨Z917,Z4989,Z917,Z917⟩,⟨Z1953,Z5478,Z1953,Z1953⟩,⟨Z3382,(R Z5839 u114 114),Z3382,Z3382⟩⟩,⟨⟨Z268,Z4602,(R Z7810 u52 52),Z268⟩,⟨Z1129,(R Z5103 u84 84),Z1129,Z1129⟩,⟨Z2189,Z5561,Z2189,Z2189⟩,⟨Z3653,Z6794,Z3653,Z3653⟩⟩,⟨⟨(R u90 (R u74 Z482 74) 90),Z4773,(R u90 (R u74 Z482 74) 90),(R u90 (R u74 Z482 74) 90)⟩,⟨(R u90 Z1421 90),(R (R Z5178 u84 84) u114 114),(R u90 Z1421 90),(R u90 Z1421 90)⟩,⟨(R Z2585 u54 54),Z5643,(R Z2585 u54 54),(R Z2585 u54 54)⟩,⟨Z3861,(R (R Z6988 u44 44) u108 108),Z3861,Z3861⟩⟩,⟨⟨(R u7 Z713 7),Z4874,(R u7 Z713 7),(R u7 Z713 7)⟩,⟨Z1743,Z5285,Z1743,Z1743⟩,⟨Z2916,Z5730,Z2916,Z2916⟩,⟨(R Z4122 u84 84),(R (R Z7316 u44 44) u108 108),(R Z4122 u84 84),(R Z4122 u84 84)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4425,(R (R Z7623 u44 44) u108 108),(R u1 Z38 1)⟩,⟨Z969,Z5017,Z969,Z969⟩,⟨(R u7 Z1984 7),Z5499,(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨Z3454,Z6043,Z3454,Z3454⟩⟩,⟨⟨(R u71 Z320 71),Z4662,(R u71 Z320 71),(R u71 Z320 71)⟩,⟨Z1193,(R (R Z5121 u84 84) u114 114),Z1193,Z1193⟩,⟨(R u111 Z2334 111),Z5581,(R u111 Z2334 111),(R u111 Z2334 111)⟩,⟨Z3733,(R Z6842 u28 28),Z3733,Z3733⟩⟩,⟨⟨Z541,Z4810,Z541,Z541⟩,⟨Z1490,Z5218,Z1490,Z1490⟩,⟨(R Z2663 u123 123),Z5664,(R Z2663 u123 123),(R Z2663 u123 123)⟩,⟨Z3967,Z7182,Z3967,Z3967⟩⟩,⟨⟨Z776,Z4895,Z776,Z776⟩,⟨Z1799,Z5420,Z1799,Z1799⟩,⟨(R u57 Z2948 57),Z5757,(R u57 Z2948 57),(R u57 Z2948 57)⟩,⟨(R Z4160 u84 84),Z7399,(R Z4160 u84 84),(R Z4160 u84 84)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z4474,(R (R Z7695 u28 28) u52 52),(R u7 (R u1 Z89 1) 7)⟩,⟨Z1056,Z5048,Z1056,Z1056⟩,⟨Z2073,Z5524,Z2073,Z2073⟩,⟨Z3515,(R Z6493 u28 28),Z3515,Z3515⟩⟩,⟨⟨(R u7 Z342 7),Z4714,(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R Z1229 u84 84),(R Z5139 u84 84),(R Z1229 u84 84),(R Z1229 u84 84)⟩,⟨(R u127 (R u111 Z2430 111) 127),(R Z5602 u114 114),(R u127 (R u111 Z2430 111) 127),(R u127 (R u111 Z2430 111) 127)⟩,⟨Z3780,Z6905,Z3780,Z3780⟩⟩,⟨⟨Z589,Z4828,Z589,Z589⟩,⟨(R (R Z1631 u28 28) u64 64),(R Z5241 u114 114),(R (R Z1631 u28 28) u64 64),(R (R Z1631 u28 28) u64 64)⟩,⟨(R u119 Z2746 119),Z5682,(R u119 Z2746 119),(R u119 Z2746 119)⟩,⟨(R Z4028 u114 114),(R Z7225 u52 52),(R Z4028 u114 114),(R Z4028 u114 114)⟩⟩,⟨⟨Z803,(R Z4919 u84 84),Z803,Z803⟩,⟨Z1856,Z5439,Z1856,Z1856⟩,⟨(R (R (R Z3093 u28 28) u52 52) u64 64),Z5780,(R (R (R Z3093 u28 28) u52 52) u64 64),(R (R (R Z3093 u28 28) u52 52) u64 64)⟩,⟨Z4202,(R (R Z7444 u28 28) u95 95),Z4202,Z4202⟩⟩⟩,⟨⟨⟨(R Z188 u84 84),Z4544,(R (R (R Z7750 u28 28) u44 44) u108 108),(R Z188 u84 84)⟩,⟨(R (R Z1100 u30 30) u54 54),(R Z5069 u84 84),(R (R Z1100 u30 30) u54 54),(R (R Z1100 u30 30) u54 54)⟩,⟨(R u121 Z2117 121),Z5542,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨Z3593,Z6716,Z3593,Z3593⟩⟩,⟨⟨(R u1 Z405 1),(R Z4755 u84 84),(R u1 Z405 1),(R u1 Z405 1)⟩,⟨(R u90 Z1316 90),(R Z5158 u84 84),(R u90 Z1316 90),(R u90 Z1316 90)⟩,⟨(R u111 Z2489 111),Z5623,(R u111 Z2489 111),(R u111 Z2489 111)⟩,⟨Z3827,(R Z6936 u28 28),Z3827,Z3827⟩⟩,⟨⟨Z652,Z4851,Z652,Z652⟩,⟨(R u65 Z1698 65),Z5260,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u127 (R u119 Z2856 119) 127),Z5702,(R u127 (R u119 Z2856 119) 127),(R u127 (R u119 Z2856 119) 127)⟩,⟨Z4068,(R (R Z7268 u44 44) u108 108),Z4068,Z4068⟩⟩,⟨⟨(R u65 Z847 65),Z4967,(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1902,Z5457,Z1902,Z1902⟩,⟨Z3323,Z5809,Z3323,Z3323⟩,⟨Z4330,(R (R Z7497 u44 44) u108 108),Z4330,Z4330⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4380,(R Z7576 u52 52),(R u65 Z23 65)⟩,⟨Z932,Z4994,Z932,Z932⟩,⟨Z1963,Z5484,Z1963,Z1963⟩,⟨Z3422,Z5845,Z3422,Z3422⟩⟩,⟨⟨Z289,Z4614,(R Z7825 u52 52),Z289⟩,⟨(R u7 Z1141 7),(R Z5107 u84 84),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R (R Z2212 u44 44) u47 47),(R Z5566 u114 114),(R (R Z2212 u44 44) u47 47),(R (R Z2212 u44 44) u47 47)⟩,⟨Z3677,(R (R Z6802 u44 44) u108 108),Z3677,Z3677⟩⟩,⟨⟨(R u74 Z488 74),Z4779,(R u74 Z488 74),(R u74 Z488 74)⟩,⟨Z1430,(R Z5183 u84 84),Z1430,Z1430⟩,⟨(R (R Z2635 u52 52) u55 55),Z5648,(R (R Z2635 u52 52) u55 55),(R (R Z2635 u52 52) u55 55)⟩,⟨Z3866,(R Z6996 u28 28),Z3866,Z3866⟩⟩,⟨⟨(R u71 Z733 71),Z4880,(R u71 Z733 71),(R u71 Z733 71)⟩,⟨Z1760,Z5290,Z1760,Z1760⟩,⟨(R Z2930 u128 128),Z5735,(R Z2930 u128 128),(R Z2930 u128 128)⟩,⟨(R Z4136 u84 84),(R (R Z7328 u44 44) u108 108),(R Z4136 u84 84),(R Z4136 u84 84)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4434,(R Z7634 u95 95),(R u1 Z45 1)⟩,⟨Z982,Z5026,Z982,Z982⟩,⟨Z2041,Z5504,Z2041,Z2041⟩,⟨Z3470,Z6241,Z3470,Z3470⟩⟩,⟨⟨(R u71 Z327 71),(R Z4682 u114 114),(R u71 Z327 71),(R u71 Z327 71)⟩,⟨Z1200,(R Z5125 u84 84),Z1200,Z1200⟩,⟨(R u126 Z2377 126),Z5588,(R u126 Z2377 126),(R u126 Z2377 126)⟩,⟨Z3739,(R (R Z6859 u44 44) u108 108),Z3739,Z3739⟩⟩,⟨⟨Z546,Z4815,Z546,Z546⟩,⟨(R (R Z1498 u94 94) u125 125),Z5225,(R (R Z1498 u94 94) u125 125),(R (R Z1498 u94 94) u125 125)⟩,⟨Z2709,Z5668,Z2709,Z2709⟩,⟨Z3990,Z7189,Z3990,Z3990⟩⟩,⟨⟨Z784,Z4901,Z784,Z784⟩,⟨Z1815,Z5424,Z1815,Z1815⟩,⟨(R (R (R (R u121 Z2964 121) u122 122) u123 123) u125 125),(R Z5762 u114 114),(R (R (R (R u121 Z2964 121) u122 122) u123 123) u125 125),(R (R (R (R u121 Z2964 121) u122 122) u123 123) u125 125)⟩,⟨(R (R Z4168 u84 84) u114 114),Z7411,(R (R Z4168 u84 84) u114 114),(R (R Z4168 u84 84) u114 114)⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z4486,(R (R Z7714 u44 44) u108 108),(R u71 (R u65 Z115 65) 71)⟩,⟨Z1067,Z5054,Z1067,Z1067⟩,⟨(R Z2077 u103 103),Z5528,(R Z2077 u103 103),(R Z2077 u103 103)⟩,⟨Z3524,(R (R Z6519 u44 44) u108 108),Z3524,Z3524⟩⟩,⟨⟨(R u71 Z363 71),(R Z4733 u84 84),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R Z1234 u84 84),(R Z5143 u84 84),(R Z1234 u84 84),(R Z1234 u84 84)⟩,⟨(R u127 (R u111 Z2439 111) 127),Z5606,(R u127 (R u111 Z2439 111) 127),(R u127 (R u111 Z2439 111) 127)⟩,⟨Z3786,Z6911,Z3786,Z3786⟩⟩,⟨⟨Z609,Z4834,Z609,Z609⟩,⟨(R (R (R Z1654 u94 94) u95 95) u128 128),Z5247,(R (R (R Z1654 u94 94) u95 95) u128 128),(R (R (R Z1654 u94 94) u95 95) u128 128)⟩,⟨(R u119 Z2761 119),(R Z5687 u114 114),(R u119 Z2761 119),(R u119 Z2761 119)⟩,⟨Z4036,(R Z7236 u52 52),Z4036,Z4036⟩⟩,⟨⟨Z807,Z4930,Z807,Z807⟩,⟨(R Z1865 u108 108),Z5444,(R Z1865 u108 108),(R Z1865 u108 108)⟩,⟨(R (R (R Z3119 u122 122) u123 123) u128 128),Z5786,(R (R (R Z3119 u122 122) u123 123) u128 128),(R (R (R Z3119 u122 122) u123 123) u128 128)⟩,⟨Z4216,(R (R (R Z7457 u44 44) u95 95) u108 108),Z4216,Z4216⟩⟩⟩,⟨⟨⟨(R Z192 u84 84),Z4562,(R (R Z7761 u28 28) u52 52),(R Z192 u84 84)⟩,⟨Z1106,(R Z5090 u84 84),Z1106,Z1106⟩,⟨(R u121 Z2125 121),Z5546,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨Z3614,(R (R Z6760 u44 44) u108 108),Z3614,Z3614⟩⟩,⟨⟨(R u74 (R u65 Z422 65) 74),(R Z4759 u84 84),(R u74 (R u65 Z422 65) 74),(R u74 (R u65 Z422 65) 74)⟩,⟨(R (R (R u90 Z1336 90) u94 94) u122 122),(R Z5162 u84 84),(R (R (R u90 Z1336 90) u94 94) u122 122),(R (R (R u90 Z1336 90) u94 94) u122 122)⟩,⟨(R u57 Z2509 57),Z5628,(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3831,(R Z6949 u28 28),Z3831,Z3831⟩⟩,⟨⟨(R (R (R Z677 u10 10) u30 30) u46 46),Z4855,(R (R (R Z677 u10 10) u30 30) u46 46),(R (R (R Z677 u10 10) u30 30) u46 46)⟩,⟨(R u65 Z1704 65),Z5266,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R u127 (R u119 Z2869 119) 127),Z5710,(R u127 (R u119 Z2869 119) 127),(R u127 (R u119 Z2869 119) 127)⟩,⟨Z4086,(R (R Z7283 u44 44) u108 108),Z4086,Z4086⟩⟩,⟨⟨(R u65 Z854 65),(R Z4973 u114 114),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R Z1919 u103 103),Z5461,(R Z1919 u103 103),(R Z1919 u103 103)⟩,⟨Z3339,(R Z5817 u114 114),Z3339,Z3339⟩,⟨Z4340,(R (R Z7508 u44 44) u108 108),Z4340,Z4340⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z4392,(R Z7586 u52 52),(R u65 Z28 65)⟩,⟨Z943,Z4998,Z943,Z943⟩,⟨Z1969,Z5489,Z1969,Z1969⟩,⟨Z3433,(R Z5855 u114 114),Z3433,Z3433⟩⟩,⟨⟨Z295,Z4636,Z295,Z295⟩,⟨(R u71 Z1161 71),(R Z5111 u84 84),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R (R Z2239 u108 108) u123 123),Z5570,(R (R Z2239 u108 108) u123 123),(R (R Z2239 u108 108) u123 123)⟩,⟨Z3708,Z6811,Z3708,Z3708⟩⟩,⟨⟨Z500,Z4799,Z500,Z500⟩,⟨Z1439,(R Z5188 u84 84),Z1439,Z1439⟩,⟨Z2643,Z5655,Z2643,Z2643⟩,⟨Z3875,(R (R Z7018 u44 44) u108 108),Z3875,Z3875⟩⟩,⟨⟨(R u111 (R u71 Z746 71) 111),Z4885,(R u111 (R u71 Z746 71) 111),(R u111 (R u71 Z746 71) 111)⟩,⟨(R Z1764 u114 114),(R Z5299 u114 114),(R Z1764 u114 114),(R Z1764 u114 114)⟩,⟨(R u57 Z2939 57),(R Z5740 u114 114),(R u57 Z2939 57),(R u57 Z2939 57)⟩,⟨(R Z4146 u84 84),(R (R Z7349 u44 44) u108 108),(R Z4146 u84 84),(R Z4146 u84 84)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4450,(R (R (R Z7656 u44 44) u95 95) u108 108),(R u65 Z65 65)⟩,⟨(R (R Z996 u28 28) u52 52),(R Z5036 u114 114),(R (R Z996 u28 28) u52 52),(R (R Z996 u28 28) u52 52)⟩,⟨Z2050,Z5514,Z2050,Z2050⟩,⟨Z3489,Z6299,Z3489,Z3489⟩⟩,⟨⟨Z334,Z4695,Z334,Z334⟩,⟨Z1205,(R Z5130 u84 84),Z1205,Z1205⟩,⟨(R u126 Z2386 126),(R Z5592 u114 114),(R u126 Z2386 126),(R u126 Z2386 126)⟩,⟨Z3760,(R (R Z6870 u44 44) u108 108),Z3760,Z3760⟩⟩,⟨⟨(R (R (R Z570 u10 10) u28 28) u44 44),Z4819,(R (R (R Z570 u10 10) u28 28) u44 44),(R (R (R Z570 u10 10) u28 28) u44 44)⟩,⟨Z1559,(R Z5229 u114 114),Z1559,Z1559⟩,⟨(R (R Z2716 u84 84) u114 114),Z5673,(R (R Z2716 u84 84) u114 114),(R (R Z2716 u84 84) u114 114)⟩,⟨Z4002,Z7203,Z4002,Z4002⟩⟩,⟨⟨Z790,(R Z4908 u84 84),Z790,Z790⟩,⟨Z1819,Z5428,Z1819,Z1819⟩,⟨(R u57 Z3020 57),(R Z5768 u114 114),(R u57 Z3020 57),(R u57 Z3020 57)⟩,⟨(R Z4176 u84 84),Z7418,(R Z4176 u84 84),(R Z4176 u84 84)⟩⟩⟩,⟨⟨⟨Z141,Z4498,(R (R Z7723 u44 44) u108 108),Z141⟩,⟨Z1074,(R Z5061 u84 84),Z1074,Z1074⟩,⟨(R Z2081 u103 103),Z5533,(R Z2081 u103 103),(R Z2081 u103 103)⟩,⟨Z3546,(R (R Z6561 u28 28) u52 52),Z3546,Z3546⟩⟩,⟨⟨(R u71 Z367 71),(R Z4745 u114 114),(R u71 Z367 71),(R u71 Z367 71)⟩,⟨(R u121 (R u90 Z1268 90) 121),(R Z5148 u84 84),(R u121 (R u90 Z1268 90) 121),(R u121 (R u90 Z1268 90) 121)⟩,⟨Z2454,(R Z5611 u114 114),Z2454,Z2454⟩,⟨Z3792,Z6918,Z3792,Z3792⟩⟩,⟨⟨Z632,Z4839,Z632,Z632⟩,⟨(R u1 Z1663 1),Z5251,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u126 Z2806 126),Z5691,(R u126 Z2806 126),(R u126 Z2806 126)⟩,⟨Z4044,(R (R Z7248 u28 28) u95 95),Z4044,Z4044⟩⟩,⟨⟨Z811,Z4953,Z811,Z811⟩,⟨(R Z1869 u108 108),(R Z5448 u114 114),(R Z1869 u108 108),(R Z1869 u108 108)⟩,⟨(R u62 (R u57 Z3130 57) 62),Z5797,(R u62 (R u57 Z3130 57) 62),(R u62 (R u57 Z3130 57) 62)⟩,⟨Z4235,(R (R Z7470 u44 44) u108 108),Z4235,Z4235⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),Z4571,(R (R (R Z7778 u44 44) u95 95) u108 108),(R u7 (R u1 Z206 1) 7)⟩,⟨Z1115,(R Z5094 u84 84),Z1115,Z1115⟩,⟨Z2136,Z5551,Z2136,Z2136⟩,⟨Z3618,(R (R Z6775 u44 44) u108 108),Z3618,Z3618⟩⟩,⟨⟨(R u65 Z430 65),(R Z4763 u84 84),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R Z1363 u28 28),(R Z5168 u84 84),(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨(R u121 Z2544 121),Z5633,(R u121 Z2544 121),(R u121 Z2544 121)⟩,⟨Z3837,Z6960,Z3837,Z3837⟩⟩,⟨⟨(R u74 Z683 74),Z4861,(R u74 Z683 74),(R u74 Z683 74)⟩,⟨Z1723,(R Z5271 u114 114),Z1723,Z1723⟩,⟨(R (R (R (R Z2900 u52 52) u54 54) u55 55) u64 64),Z5714,(R (R (R (R Z2900 u52 52) u54 54) u55 55) u64 64),(R (R (R (R Z2900 u52 52) u54 54) u55 55) u64 64)⟩,⟨Z4102,(R Z7298 u95 95),Z4102,Z4102⟩⟩,⟨⟨Z868,Z4979,Z868,Z868⟩,⟨Z1924,(R Z5467 u114 114),Z1924,Z1924⟩,⟨Z3353,(R Z5824 u114 114),Z3353,Z3353⟩,⟨Z4350,(R (R Z7518 u44 44) u108 108),Z4350,Z4350⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z4358,(R (R (R Z7535 u44 44) u95 95) u108 108),(R u1 Z15 1)⟩,⟨(R u90 Z895 90),Z4986,(R u90 Z895 90),(R u90 Z895 90)⟩,⟨(R (R Z1945 u46 46) u54 54),(R Z5475 u114 114),(R (R Z1945 u46 46) u54 54),(R (R Z1945 u46 46) u54 54)⟩,⟨Z3375,Z5833,Z3375,Z3375⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),Z4584,Z7803,(R u71 (R u65 Z233 65) 71)⟩,⟨(R Z1126 u94 94),(R Z5099 u84 84),(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨(R u74 Z2171 74),Z5557,(R u74 Z2171 74),(R u74 Z2171 74)⟩,⟨Z3644,Z6788,Z3644,Z3644⟩⟩,⟨⟨(R u90 (R u74 Z476 74) 90),Z4770,(R u90 (R u74 Z476 74) 90),(R u90 (R u74 Z476 74) 90)⟩,⟨(R Z1391 u123 123),(R Z5174 u84 84),(R Z1391 u123 123),(R Z1391 u123 123)⟩,⟨(R Z2556 u114 114),(R Z5639 u114 114),(R Z2556 u114 114),(R Z2556 u114 114)⟩,⟨Z3858,(R (R Z6978 u44 44) u108 108),Z3858,Z3858⟩⟩,⟨⟨(R Z702 u94 94),Z4869,(R Z702 u94 94),(R Z702 u94 94)⟩,⟨Z1734,(R Z5279 u114 114),Z1734,Z1734⟩,⟨(R u119 Z2910 119),Z5725,(R u119 Z2910 119),(R u119 Z2910 119)⟩,⟨Z4112,Z7308,Z4112,Z4112⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z4414,(R (R Z7608 u44 44) u108 108),(R u65 Z33 65)⟩,⟨(R Z966 u84 84),Z5010,(R Z966 u84 84),(R Z966 u84 84)⟩,⟨Z1975,(R Z5495 u114 114),Z1975,Z1975⟩,⟨Z3446,Z5869,Z3446,Z3446⟩⟩,⟨⟨(R u7 Z317 7),Z4654,(R u7 Z317 7),(R u7 Z317 7)⟩,⟨Z1182,(R Z5117 u84 84),Z1182,Z1182⟩,⟨(R Z2320 u46 46),Z5577,(R Z2320 u46 46),(R Z2320 u46 46)⟩,⟨Z3716,(R (R Z6835 u44 44) u108 108),Z3716,Z3716⟩⟩,⟨⟨Z529,(R Z4807 u114 114),Z529,Z529⟩,⟨(R Z1469 u30 30),Z5213,(R Z1469 u30 30),(R Z1469 u30 30)⟩,⟨(R u119 Z2652 119),Z5660,(R u119 Z2652 119),(R u119 Z2652 119)⟩,⟨Z3881,Z7175,Z3881,Z3881⟩⟩,⟨⟨Z771,(R Z4891 u114 114),Z771,Z771⟩,⟨Z1787,Z5308,Z1787,Z1787⟩,⟨(R u57 Z2945 57),Z5748,(R u57 Z2945 57),(R u57 Z2945 57)⟩,⟨(R Z4154 u84 84),(R Z7390 u52 52),(R Z4154 u84 84),(R Z4154 u84 84)⟩⟩⟩,⟨⟨⟨(R u74 (R u65 Z70 65) 74),Z4464,(R (R (R Z7683 u44 44) u52 52) u108 108),(R u74 (R u65 Z70 65) 74)⟩,⟨Z1050,(R Z5043 u114 114),Z1050,Z1050⟩,⟨Z2070,Z5521,Z2070,Z2070⟩,⟨Z3505,Z6359,Z3505,Z3505⟩⟩,⟨⟨(R u7 Z339 7),Z4704,(R u7 Z339 7),(R u7 Z339 7)⟩,⟨Z1223,(R Z5135 u84 84),Z1223,Z1223⟩,⟨(R u126 Z2394 126),Z5598,(R u126 Z2394 126),(R u126 Z2394 126)⟩,⟨Z3775,Z6902,Z3775,Z3775⟩⟩,⟨⟨(R u74 Z583 74),Z4824,(R u74 Z583 74),(R u74 Z583 74)⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),Z5236,(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨(R (R Z2741 u54 54) u55 55),Z5678,(R (R Z2741 u54 54) u55 55),(R (R Z2741 u54 54) u55 55)⟩,⟨Z4022,Z7216,Z4022,Z4022⟩⟩,⟨⟨Z799,(R (R Z4915 u84 84) u114 114),Z799,Z799⟩,⟨Z1847,Z5436,Z1847,Z1847⟩,⟨(R u57 Z3034 57),(R Z5775 u114 114),(R u57 Z3034 57),(R u57 Z3034 57)⟩,⟨Z4194,(R Z7434 u28 28),Z4194,Z4194⟩⟩⟩,⟨⟨⟨Z163,Z4534,(R Z7743 u28 28),Z163⟩,⟨Z1082,(R Z5066 u84 84),Z1082,Z1082⟩,⟨(R u57 Z2095 57),Z5538,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨Z3579,(R (R Z6675 u44 44) u108 108),Z3579,Z3579⟩⟩,⟨⟨Z387,(R Z4751 u84 84),Z387,Z387⟩,⟨(R u121 Z1277 121),(R Z5154 u84 84),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R (R (R Z2480 u44 44) u46 46) u64 64),Z5617,(R (R (R Z2480 u44 44) u46 46) u64 64),(R (R (R Z2480 u44 44) u46 46) u64 64)⟩,⟨Z3808,(R Z6923 u95 95),Z3808,Z3808⟩⟩,⟨⟨Z649,Z4846,Z649,Z649⟩,⟨(R u65 Z1692 65),Z5256,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R Z2821 u114 114),Z5698,(R Z2821 u114 114),(R Z2821 u114 114)⟩,⟨Z4062,(R (R (R Z7261 u44 44) u95 95) u108 108),Z4062,Z4062⟩⟩,⟨⟨(R u65 Z840 65),Z4962,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1877,Z5454,Z1877,Z1877⟩,⟨Z3317,(R Z5805 u114 114),Z3317,Z3317⟩,⟨Z4322,(R Z7491 u28 28),Z4322,Z4322⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z4370,(R (R (R Z7562 u44 44) u52 52) u108 108),(R u65 Z20 65)⟩,⟨Z919,Z4991,Z919,Z919⟩,⟨Z1956,Z5479,Z1956,Z1956⟩,⟨Z3384,(R Z5840 u114 114),Z3384,Z3384⟩⟩,⟨⟨Z270,Z4606,(R (R (R Z7813 u44 44) u52 52) u108 108),Z270⟩,⟨(R u7 Z1132 7),(R Z5104 u84 84),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z2204,Z5562,Z2204,Z2204⟩,⟨Z3665,Z6795,Z3665,Z3665⟩⟩,⟨⟨(R u90 (R u74 Z483 74) 90),Z4774,(R u90 (R u74 Z483 74) 90),(R u90 (R u74 Z483 74) 90)⟩,⟨(R u90 Z1423 90),(R (R Z5179 u84 84) u114 114),(R u90 Z1423 90),(R u90 Z1423 90)⟩,⟨(R (R Z2586 u52 52) u54 54),Z5644,(R (R Z2586 u52 52) u54 54),(R (R Z2586 u52 52) u54 54)⟩,⟨Z3862,(R Z6990 u52 52),Z3862,Z3862⟩⟩,⟨⟨(R u7 Z716 7),Z4876,(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1749,(R Z5286 u114 114),Z1749,Z1749⟩,⟨Z2917,(R Z5732 u114 114),Z2917,Z2917⟩,⟨(R Z4124 u84 84),Z7320,(R Z4124 u84 84),(R Z4124 u84 84)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4426,(R Z7625 u52 52),(R u1 Z39 1)⟩,⟨Z971,Z5019,Z971,Z971⟩,⟨(R u7 Z1990 7),Z5500,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨Z3455,(R Z6095 u52 52),Z3455,Z3455⟩⟩,⟨⟨(R u71 Z321 71),Z4666,(R u71 Z321 71),(R u71 Z321 71)⟩,⟨Z1195,(R Z5122 u84 84),Z1195,Z1195⟩,⟨(R u111 Z2336 111),Z5582,(R u111 Z2336 111),(R u111 Z2336 111)⟩,⟨Z3735,(R (R (R Z6844 u28 28) u44 44) u108 108),Z3735,Z3735⟩⟩,⟨⟨Z543,Z4811,Z543,Z543⟩,⟨(R (R (R Z1495 u94 94) u95 95) u125 125),Z5220,(R (R (R Z1495 u94 94) u95 95) u125 125),(R (R (R Z1495 u94 94) u95 95) u125 125)⟩,⟨Z2697,Z5665,Z2697,Z2697⟩,⟨(R Z3978 u84 84),(R (R Z7184 u44 44) u108 108),(R Z3978 u84 84),(R Z3978 u84 84)⟩⟩,⟨⟨Z777,Z4896,Z777,Z777⟩,⟨Z1805,Z5421,Z1805,Z1805⟩,⟨(R u121 Z2961 121),Z5758,(R u121 Z2961 121),(R u121 Z2961 121)⟩,⟨(R Z4162 u84 84),Z7400,(R Z4162 u84 84),(R Z4162 u84 84)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4476,(R (R (R Z7701 u44 44) u95 95) u108 108),(R u7 (R u1 Z99 1) 7)⟩,⟨Z1058,Z5049,Z1058,Z1058⟩,⟨Z2074,Z5525,Z2074,Z2074⟩,⟨Z3519,(R Z6495 u28 28),Z3519,Z3519⟩⟩,⟨⟨(R u7 Z344 7),Z4716,(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R Z1230 u84 84),(R Z5140 u84 84),(R Z1230 u84 84),(R Z1230 u84 84)⟩,⟨(R u127 (R u111 Z2433 111) 127),Z5603,(R u127 (R u111 Z2433 111) 127),(R u127 (R u111 Z2433 111) 127)⟩,⟨Z3782,Z6906,Z3782,Z3782⟩⟩,⟨⟨(R Z597 u108 108),Z4831,(R Z597 u108 108),(R Z597 u108 108)⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),Z5242,(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,⟨(R u119 Z2749 119),Z5683,(R u119 Z2749 119),(R u119 Z2749 119)⟩,⟨Z4030,Z7227,Z4030,Z4030⟩⟩,⟨⟨Z804,Z4925,Z804,Z804⟩,⟨Z1857,Z5440,Z1857,Z1857⟩,⟨(R (R (R Z3094 u28 28) u44 44) u64 64),Z5781,(R (R (R Z3094 u28 28) u44 44) u64 64),(R (R (R Z3094 u28 28) u44 44) u64 64)⟩,⟨Z4204,(R Z7447 u28 28),Z4204,Z4204⟩⟩⟩,⟨⟨⟨Z189,Z4546,(R Z7754 u28 28),Z189⟩,⟨(R (R Z1101 u30 30) u54 54),(R Z5071 u84 84),(R (R Z1101 u30 30) u54 54),(R (R Z1101 u30 30) u54 54)⟩,⟨(R u121 Z2119 121),Z5543,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨Z3594,(R (R Z6727 u44 44) u108 108),Z3594,Z3594⟩⟩,⟨⟨(R u74 (R u65 Z415 65) 74),(R Z4756 u84 84),(R u74 (R u65 Z415 65) 74),(R u74 (R u65 Z415 65) 74)⟩,⟨(R u90 (R u74 Z1317 74) 90),(R (R Z5159 u84 84) u114 114),(R u90 (R u74 Z1317 74) 90),(R u90 (R u74 Z1317 74) 90)⟩,⟨Z2495,Z5625,Z2495,Z2495⟩,⟨Z3828,Z6941,Z3828,Z3828⟩⟩,⟨⟨Z654,Z4852,Z654,Z654⟩,⟨(R u65 Z1700 65),Z5261,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u127 (R u119 Z2860 119) 127),Z5703,(R u127 (R u119 Z2860 119) 127),(R u127 (R u119 Z2860 119) 127)⟩,⟨Z4074,(R (R Z7274 u44 44) u108 108),Z4074,Z4074⟩⟩,⟨⟨(R u65 Z849 65),Z4969,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1903,(R Z5458 u114 114),Z1903,Z1903⟩,⟨Z3326,Z5811,Z3326,Z3326⟩,⟨Z4332,(R Z7499 u52 52),Z4332,Z4332⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4384,(R Z7578 u28 28),(R u65 Z25 65)⟩,⟨Z938,Z4995,Z938,Z938⟩,⟨Z1965,Z5485,Z1965,Z1965⟩,⟨Z3425,Z5848,Z3425,Z3425⟩⟩,⟨⟨Z292,Z4616,(R (R (R Z7828 u44 44) u52 52) u108 108),Z292⟩,⟨(R u7 Z1143 7),(R Z5108 u84 84),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R u111 Z2226 111),Z5567,(R u111 Z2226 111),(R u111 Z2226 111)⟩,⟨Z3679,(R Z6804 u52 52),Z3679,Z3679⟩⟩,⟨⟨Z493,Z4780,Z493,Z493⟩,⟨(R u90 Z1432 90),(R Z5184 u84 84),(R u90 Z1432 90),(R u90 Z1432 90)⟩,⟨(R Z2637 u52 52),Z5650,(R Z2637 u52 52),(R Z2637 u52 52)⟩,⟨Z3868,(R (R (R Z6997 u28 28) u44 44) u108 108),Z3868,Z3868⟩⟩,⟨⟨(R u71 Z736 71),Z4881,(R u71 Z736 71),(R u71 Z736 71)⟩,⟨(R Z1761 u114 114),(R Z5292 u114 114),(R Z1761 u114 114),(R Z1761 u114 114)⟩,⟨(R u57 Z2935 57),Z5736,(R u57 Z2935 57),(R u57 Z2935 57)⟩,⟨(R Z4138 u84 84),(R Z7330 u52 52),(R Z4138 u84 84),(R Z4138 u84 84)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4438,(R (R Z7639 u44 44) u108 108),(R u65 Z62 65)⟩,⟨(R (R Z992 u28 28) u52 52),Z5027,(R (R Z992 u28 28) u52 52),(R (R Z992 u28 28) u52 52)⟩,⟨Z2042,Z5506,Z2042,Z2042⟩,⟨Z3471,Z6245,Z3471,Z3471⟩⟩,⟨⟨(R u71 Z328 71),(R Z4684 u114 114),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨Z1201,(R Z5127 u84 84),Z1201,Z1201⟩,⟨(R u126 Z2380 126),Z5589,(R u126 Z2380 126),(R u126 Z2380 126)⟩,⟨Z3756,(R Z6861 u52 52),Z3756,Z3756⟩⟩,⟨⟨Z551,Z4816,Z551,Z551⟩,⟨(R (R Z1499 u95 95) u125 125),Z5226,(R (R Z1499 u95 95) u125 125),(R (R Z1499 u95 95) u125 125)⟩,⟨(R Z2713 u114 114),Z5669,(R Z2713 u114 114),(R Z2713 u114 114)⟩,⟨Z3994,(R (R Z7198 u44 44) u108 108),Z3994,Z3994⟩⟩,⟨⟨Z785,(R Z4904 u84 84),Z785,Z785⟩,⟨(R Z1816 u103 103),(R Z5425 u114 114),(R Z1816 u103 103),(R Z1816 u103 103)⟩,⟨(R u62 (R u57 Z2966 57) 62),Z5764,(R u62 (R u57 Z2966 57) 62),(R u62 (R u57 Z2966 57) 62)⟩,⟨(R Z4170 u84 84),Z7412,(R Z4170 u84 84),(R Z4170 u84 84)⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R Z4490 u114 114),(R Z7716 u52 52),(R u71 (R u65 Z125 65) 71)⟩,⟨Z1070,(R Z5058 u84 84),Z1070,Z1070⟩,⟨(R Z2078 u103 103),Z5529,(R Z2078 u103 103),(R Z2078 u103 103)⟩,⟨Z3528,(R Z6525 u52 52),Z3528,Z3528⟩⟩,⟨⟨(R u71 Z364 71),Z4739,(R u71 Z364 71),(R u71 Z364 71)⟩,⟨Z1235,(R Z5144 u84 84),Z1235,Z1235⟩,⟨(R u127 (R u111 Z2443 111) 127),Z5608,(R u127 (R u111 Z2443 111) 127),(R u127 (R u111 Z2443 111) 127)⟩,⟨Z3787,Z6912,Z3787,Z3787⟩⟩,⟨⟨Z621,Z4835,Z621,Z621⟩,⟨(R (R (R Z1655 u94 94) u95 95) u128 128),Z5248,(R (R (R Z1655 u94 94) u95 95) u128 128),(R (R (R Z1655 u94 94) u95 95) u128 128)⟩,⟨Z2764,Z5688,Z2764,Z2764⟩,⟨Z4038,(R Z7238 u28 28),Z4038,Z4038⟩⟩,⟨⟨Z808,Z4933,Z808,Z808⟩,⟨(R Z1866 u108 108),Z5445,(R Z1866 u108 108),(R Z1866 u108 108)⟩,⟨(R (R (R (R Z3120 u108 108) u122 122) u123 123) u128 128),(R Z5790 u114 114),(R (R (R (R Z3120 u108 108) u122 122) u123 123) u128 128),(R (R (R (R Z3120 u108 108) u122 122) u123 123) u128 128)⟩,⟨Z4218,(R (R Z7459 u52 52) u95 95),Z4218,Z4218⟩⟩⟩,⟨⟨⟨Z194,Z4564,(R (R (R (R Z7764 u28 28) u44 44) u52 52) u108 108),Z194⟩,⟨Z1109,(R Z5091 u84 84),Z1109,Z1109⟩,⟨(R u121 Z2126 121),Z5547,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨Z3615,(R Z6762 u52 52),Z3615,Z3615⟩⟩,⟨⟨(R u65 Z424 65),(R Z4760 u84 84),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1341,(R Z5163 u84 84),Z1341,Z1341⟩,⟨(R u57 Z2512 57),Z5629,(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3832,(R Z6950 u95 95),Z3832,Z3832⟩⟩,⟨⟨(R (R (R Z678 u10 10) u30 30) u46 46),Z4856,(R (R (R Z678 u10 10) u30 30) u46 46),(R (R (R Z678 u10 10) u30 30) u46 46)⟩,⟨Z1706,Z5268,Z1706,Z1706⟩,⟨(R u119 (R Z2874 u103 103) 119),(R Z5711 u114 114),(R u119 (R Z2874 u103 103) 119),(R u119 (R Z2874 u103 103) 119)⟩,⟨Z4090,(R (R (R Z7288 u44 44) u52 52) u108 108),Z4090,Z4090⟩⟩,⟨⟨(R u65 Z856 65),Z4974,(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R Z1920 u103 103),Z5462,(R Z1920 u103 103),(R Z1920 u103 103)⟩,⟨Z3341,Z5819,Z3341,Z3341⟩,⟨Z4342,(R Z7510 u52 52),Z4342,Z4342⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R Z4400 u114 114),(R Z7591 u28 28),(R u65 Z29 65)⟩,⟨Z956,Z4999,Z956,Z956⟩,⟨Z1971,Z5490,Z1971,Z1971⟩,⟨Z3434,(R Z5858 u114 114),Z3434,Z3434⟩⟩,⟨⟨Z296,Z4640,Z296,Z296⟩,⟨(R u119 (R u71 Z1165 71) 119),(R Z5112 u84 84),(R u119 (R u71 Z1165 71) 119),(R u119 (R u71 Z1165 71) 119)⟩,⟨Z2295,(R Z5572 u114 114),Z2295,Z2295⟩,⟨Z3710,(R (R Z6814 u44 44) u108 108),Z3710,Z3710⟩⟩,⟨⟨Z503,Z4800,Z503,Z503⟩,⟨(R Z1445 u84 84),(R Z5190 u84 84),(R Z1445 u84 84),(R Z1445 u84 84)⟩,⟨(R u119 Z2645 119),Z5656,(R u119 Z2645 119),(R u119 Z2645 119)⟩,⟨Z3876,(R Z7025 u52 52),Z3876,Z3876⟩⟩,⟨⟨(R u111 (R u71 Z749 71) 111),Z4886,(R u111 (R u71 Z749 71) 111),(R u111 (R u71 Z749 71) 111)⟩,⟨Z1765,(R Z5300 u114 114),Z1765,Z1765⟩,⟨(R u57 Z2940 57),(R Z5741 u114 114),(R u57 Z2940 57),(R u57 Z2940 57)⟩,⟨(R Z4147 u84 84),(R Z7351 u52 52),(R Z4147 u84 84),(R Z4147 u84 84)⟩⟩⟩,⟨⟨⟨(R u74 (R u65 Z66 65) 74),Z4454,(R (R Z7663 u44 44) u108 108),(R u74 (R u65 Z66 65) 74)⟩,⟨Z1023,Z5037,Z1023,Z1023⟩,⟨Z2052,Z5516,Z2052,Z2052⟩,⟨Z3491,Z6307,Z3491,Z3491⟩⟩,⟨⟨(R u7 Z335 7),Z4698,(R u7 Z335 7),(R u7 Z335 7)⟩,⟨Z1210,(R Z5131 u84 84),Z1210,Z1210⟩,⟨(R u126 Z2388 126),Z5593,(R u126 Z2388 126),(R u126 Z2388 126)⟩,⟨Z3761,(R (R Z6874 u44 44) u108 108),Z3761,Z3761⟩⟩,⟨⟨(R (R (R Z572 u10 10) u28 28) u44 44),(R Z4820 u114 114),(R (R (R Z572 u10 10) u28 28) u44 44),(R (R (R Z572 u10 10) u28 28) u44 44)⟩,⟨Z1564,Z5231,Z1564,Z1564⟩,⟨(R Z2717 u84 84),(R Z5674 u114 114),(R Z2717 u84 84),(R Z2717 u84 84)⟩,⟨Z4006,Z7204,Z4006,Z4006⟩⟩,⟨⟨Z795,(R Z4909 u84 84),Z795,Z795⟩,⟨Z1822,Z5429,Z1822,Z1822⟩,⟨(R u57 Z3021 57),Z5769,(R u57 Z3021 57),(R u57 Z3021 57)⟩,⟨(R Z4178 u84 84),(R (R Z7419 u44 44) u108 108),(R Z4178 u84 84),(R Z4178 u84 84)⟩⟩⟩,⟨⟨⟨Z155,Z4502,(R (R (R Z7728 u44 44) u52 52) u108 108),Z155⟩,⟨Z1075,(R Z5062 u84 84),Z1075,Z1075⟩,⟨Z2083,Z5534,Z2083,Z2083⟩,⟨Z3548,(R (R Z6563 u28 28) u52 52),Z3548,Z3548⟩⟩,⟨⟨(R u71 Z368 71),Z4746,(R u71 Z368 71),(R u71 Z368 71)⟩,⟨(R u121 (R u90 Z1270 90) 121),(R Z5149 u84 84),(R u121 (R u90 Z1270 90) 121),(R u121 (R u90 Z1270 90) 121)⟩,⟨(R (R (R (R Z2475 u44 44) u46 46) u47 47) u64 64),Z5612,(R (R (R (R Z2475 u44 44) u46 46) u47 47) u64 64),(R (R (R (R Z2475 u44 44) u46 46) u47 47) u64 64)⟩,⟨Z3801,Z6919,Z3801,Z3801⟩⟩,⟨⟨Z635,Z4842,Z635,Z635⟩,⟨(R u1 Z1666 1),(R Z5252 u114 114),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R u126 Z2807 126),(R Z5693 u114 114),(R u126 Z2807 126),(R u126 Z2807 126)⟩,⟨(R Z4050 u84 84),(R Z7249 u28 28),(R Z4050 u84 84),(R Z4050 u84 84)⟩⟩,⟨⟨(R u1 Z814 1),Z4954,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R Z1870 u108 108),Z5449,(R Z1870 u108 108),(R Z1870 u108 108)⟩,⟨(R u62 (R u57 Z3131 57) 62),Z5798,(R u62 (R u57 Z3131 57) 62),(R u62 (R u57 Z3131 57) 62)⟩,⟨Z4244,(R (R Z7475 u44 44) u108 108),Z4244,Z4244⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),Z4574,(R (R (R Z7787 u44 44) u95 95) u108 108),(R u7 (R u1 Z207 1) 7)⟩,⟨Z1118,(R Z5095 u84 84),Z1118,Z1118⟩,⟨(R (R Z2157 u44 44) u46 46),Z5552,(R (R Z2157 u44 44) u46 46),(R (R Z2157 u44 44) u46 46)⟩,⟨Z3619,Z6779,Z3619,Z3619⟩⟩,⟨⟨(R u65 Z431 65),(R Z4764 u84 84),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R Z1364 u28 28),(R Z5169 u84 84),(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨(R u121 Z2547 121),Z5634,(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3839,Z6965,Z3839,Z3839⟩⟩,⟨⟨(R u74 Z685 74),(R Z4862 u114 114),(R u74 Z685 74),(R u74 Z685 74)⟩,⟨Z1724,Z5272,Z1724,Z1724⟩,⟨(R (R (R Z2902 u54 54) u55 55) u64 64),Z5715,(R (R (R Z2902 u54 54) u55 55) u64 64),(R (R (R Z2902 u54 54) u55 55) u64 64)⟩,⟨Z4106,Z7301,Z4106,Z4106⟩⟩,⟨⟨Z877,Z4980,Z877,Z877⟩,⟨Z1925,Z5468,Z1925,Z1925⟩,⟨Z3355,(R Z5826 u114 114),Z3355,Z3355⟩,⟨Z4352,(R Z7520 u52 52),Z4352,Z4352⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p36043 ok36043)
