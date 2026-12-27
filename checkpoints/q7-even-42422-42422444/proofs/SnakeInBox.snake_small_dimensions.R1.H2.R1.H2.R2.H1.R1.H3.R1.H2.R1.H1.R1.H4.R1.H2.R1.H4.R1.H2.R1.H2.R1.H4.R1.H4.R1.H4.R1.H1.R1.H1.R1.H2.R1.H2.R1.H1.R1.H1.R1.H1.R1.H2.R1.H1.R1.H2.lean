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
private def s31915 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 10201653272) (lf 155653) (lf 155653)) (node (lf 11208532131) (lf 1117002666804314152) (lf 11208532131) (lf 11208532131)) (node (lf 128107132035269) (lf 136355146301546) (lf 128107132035269) (lf 128107132035269)) (node (lf 16175177933) (lf 93469494558756) (lf 16175177933) (lf 16175177933))) (node (node (lf 614411) (lf 900825487650652224) (lf 614411) (lf 614411)) (node (lf 1351106279510409228) (lf 128654404042796) (lf 1351106279510409228) (lf 1351106279510409228)) (node (lf 14966989007) (lf 1044926382142177288) (lf 14966989007) (lf 14966989007)) (node (lf 206716307161204) (lf 1071971072872398928) (lf 206716307161204) (lf 206716307161204))) (node (node (lf 1812127763) (lf 9150359763266782461976) (lf 1812127763) (lf 1812127763)) (node (lf 12282388643) (lf 9150593969139103825978) (lf 12282388643) (lf 12282388643)) (node (lf 122609976631495) (lf 111060070252556) (lf 122609976631495) (lf 122609976631495)) (lf 3162407)) (node (node (lf 8043492070650799079562) (lf 9150449837458353291292) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 12953460897) (lf 8634112164368642523208) (lf 12953460897) (lf 12953460897)) (node (lf 123710025212065) (lf 1044926383350136858) (lf 123710025212065) (lf 123710025212065)) (lf 3318163))) (node (node (node (lf 1204363) (lf 981870489734168604) (lf 1204363) (lf 1204363)) (node (lf 94569074278532) (lf 1053959967663112232) (lf 94569074278532) (lf 94569074278532)) (node (lf 120410416455883) (lf 10738425888) (lf 120410416455883) (lf 120410416455883)) (node (lf 16175194287) (lf 93469628776486) (lf 16175194287) (lf 16175194287))) (node (node (lf 112711552966797) (lf 1117004866834595916) (lf 112711552966797) (lf 112711552966797)) (node (lf 1433647) (lf 8265042165009354391606) (lf 1433647) (lf 1433647)) (node (lf 101553901350691461298454544) (lf 122054918258696) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (node (lf 3187075) (lf 8191264204709729747014) (lf 3187075) (lf 3187075))) (node (node (lf 1745049) (lf 8265042148516679974936) (lf 1745049) (lf 1745049)) (node (lf 12416639127) (lf 8855355995265201438784) (lf 12416639127) (lf 12416639127)) (node (lf 121510733373595) (lf 8191075027137100775446) (lf 121510733373595) (lf 121510733373595)) (lf 3359031)) (node (node (lf 2214846491) (lf 9150638988642703196188) (lf 2214846491) (lf 2214846491)) (node (lf 8338874188302428700867) (lf 9150621000632472748108) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 1892455) (lf 108861986488346) (lf 1892455) (lf 1892455)) (lf 3285391))) (node (node (node (lf 13221568645) (lf 117657073008680) (lf 13221568645) (lf 13221568645)) (node (lf 22542605918217) (lf 1117024657037197352) (lf 22542605918217) (lf 22542605918217)) (node (lf 44535388872717) (lf 15570763899) (lf 44535388872717) (lf 44535388872717)) (node (lf 132507191877809) (lf 828759099868315690) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 1433739) (lf 1117012563684425818) (lf 1433739) (lf 1433739)) (node (lf 1958063) (lf 126456051843126) (lf 1958063) (lf 1958063)) (node (lf 132506252353681) (lf 6051225687487578062860) (lf 132506252353681) (lf 132506252353681)) (node (lf 3244301) (lf 15570960464) (lf 3244301) (lf 3244301))) (node (node (lf 118209782210711) (lf 126454038577176) (lf 118209782210711) (lf 118209782210711)) (node (lf 32439015923739) (lf 8634058116775067467840) (lf 32439015923739) (lf 32439015923739)) (node (lf 15101304989) (lf 12349259798) (lf 15101304989) (lf 15101304989)) (lf 3522881)) (node (node (lf 1318945) (lf 900819985864507432) (lf 1318945) (lf 1318945)) (node (lf 56630151028807) (lf 9150666041026793046100) (lf 56630151028807) (lf 56630151028807)) (node (lf 1071984270166769830) (lf 1044926383752790048) (lf 1071984270166769830) (lf 1071984270166769830)) (lf 3408249))) (node (node (node (lf 1122313) (lf 900819990092513334) (lf 1122313) (lf 1122313)) (node (lf 102816082649251) (lf 112161729380396) (lf 102816082649251) (lf 102816082649251)) (node (lf 8707800064226900869260) (lf 84671522357256) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 1007667) (lf 111062486171696) (lf 1007667) (lf 1007667))) (node (node (lf 5435957257) (lf 774702701744554008) (lf 5435957257) (lf 5435957257)) (node (lf 106114751766673) (lf 9150503897146556252218) (lf 106114751766673) (lf 106114751766673)) (node (lf 14430134467) (lf 91268860657676) (lf 14430134467) (lf 14430134467)) (lf 3408153)) (node (node (lf 12416458905) (lf 1116978477548240924) (lf 12416458905) (lf 12416458905)) (node (lf 1581215) (lf 8486421118188385828936) (lf 1581215) (lf 1581215)) (node (lf 122610245099727) (lf 1044949472826228758) (lf 122610245099727) (lf 122610245099727)) (lf 3211601)) (node (node (lf 106113677893777) (lf 900825483422728232) (lf 106113677893777) (lf 106113677893777)) (node (lf 7896134315035445444742) (lf 8855473103149164445786) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 13355992207350703931434) (lf 107762877497376) (lf 13355992207350703931434) (lf 13355992207350703931434)) (lf 83571943604235)))) (node (node (node (node (lf 548883) (lf 1116976279532273688) (lf 548883) (lf 548883)) (node (lf 11476983971) (lf 13690830888) (lf 11476983971) (lf 11476983971)) (node (lf 1044949476249747652) (lf 9150666053121420951658) (lf 1044949476249747652) (lf 1044949476249747652)) (node (lf 1957999) (lf 1044931881579446308) (lf 1957999) (lf 1957999))) (node (node (lf 1663115) (lf 1035933476472012864) (lf 1663115) (lf 1663115)) (node (lf 95119232770189) (lf 9150638997438796218412) (lf 95119232770189) (lf 95119232770189)) (node (lf 16040714443) (lf 8191147077034557440008) (lf 16040714443) (lf 16040714443)) (node (lf 2040040) (lf 7674737355146901635140) (lf 2040040) (lf 2040040))) (node (node (lf 1728659) (lf 7822257240352062128152) (lf 1728659) (lf 1728659)) (node (lf 12416606373) (lf 136351925076026) (lf 12416606373) (lf 12416606373)) (node (lf 122060220809414) (lf 130851279847436) (lf 122060220809414) (lf 122060220809414)) (lf 3326247)) (node (node (lf 1286173) (lf 9150539909450900865052) (lf 1286173) (lf 1286173)) (node (lf 4765294659) (lf 9150666034429723279432) (lf 4765294659) (lf 4765294659)) (node (lf 123709958095008) (lf 93468823470106) (lf 123709958095008) (lf 123709958095008)) (lf 3514795))) (node (node (node (lf 1597587) (lf 1116978478555529244) (lf 1597587) (lf 1597587)) (node (lf 56628540137507) (lf 1053962166686400552) (lf 56628540137507) (lf 56628540137507)) (node (lf 129207314784459) (lf 11141079078) (lf 129207314784459) (lf 129207314784459)) (node (lf 16040911055) (lf 8781442903887011250214) (lf 16040911055) (lf 16040911055))) (node (node (lf 7527046286980976582794) (lf 1035944471588290644) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 3154468903) (lf 112162400469046) (lf 3154468903) (lf 3154468903)) (node (lf 123709085573321) (lf 1071984263790706696) (lf 123709085573321) (lf 123709085573321)) (node (lf 3449251) (lf 1044949476047454278) (lf 3449251) (lf 3449251))) (node (node (lf 954848893111255172) (lf 8855337958876459368472) (lf 954848893111255172) (lf 954848893111255172)) (node (lf 12282290327) (lf 8265096213702441074752) (lf 12282290327) (lf 12282290327)) (node (lf 120410684874907) (lf 6493992586751244533782) (lf 120410684874907) (lf 120410684874907)) (lf 3359035)) (node (node (lf 6375596059) (lf 864785690750451752) (lf 6375596059) (lf 6375596059)) (node (lf 11953832472922519257092) (lf 9150548947436481200212) (lf 11953832472922519257092) (lf 11953832472922519257092)) (node (lf 128108608643271) (lf 114359544709146) (lf 128108608643271) (lf 128108608643271)) (lf 3408241))) (node (node (node (lf 1351813) (lf 1138728) (lf 1351813) (lf 1351813)) (node (lf 1333088032240467976) (lf 102266124582956) (lf 1333088032240467976) (lf 1333088032240467976)) (node (lf 114912724082829) (lf 13556949066) (lf 114912724082829) (lf 114912724082829)) (node (lf 132506789224625) (lf 107763548586026) (lf 132506789224625) (lf 132506789224625))) (node (node (lf 1695879) (lf 16644104312) (lf 1695879) (lf 1695879)) (node (lf 26941055115281) (lf 8634112154473037873206) (lf 26941055115281) (lf 26941055115281)) (node (lf 8855446076609906966672) (lf 7453178237092054122508) (lf 8855446076609906966672) (lf 8855446076609906966672)) (lf 3211535)) (node (node (lf 7896026205551489900678) (lf 8634112137980363456536) (lf 7896026205551489900678) (lf 7896026205551489900678)) (node (lf 12550824107) (lf 8486511185782886891584) (lf 12550824107) (lf 12550824107)) (node (lf 8265136760400524181660) (lf 7453367393773962166294) (lf 8265136760400524181660) (lf 8265136760400524181660)) (lf 3162439)) (node (node (lf 53330676293661) (lf 12214255656) (lf 53330676293661) (lf 53330676293661)) (node (lf 98530627489893313900199942) (lf 8634085150467459645526) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 136904835915977) (lf 828759099197227040) (lf 136904835915977) (lf 136904835915977)) (lf 3506553))) (node (node (node (lf 79791760605864921497911300) (lf 1008906381149601846) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 8633859947400709554314) (lf 8486457131592242069548) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 1695823) (lf 828750301493461000) (lf 1695823) (lf 1695823)) (node (lf 1859763) (lf 130853695766576) (lf 1859763) (lf 1859763))) (node (node (lf 9731940489) (lf 918817891967893528) (lf 9731940489) (lf 9731940489)) (node (lf 864788446912544912) (lf 8486457139288823463994) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 8043744303020015894674) (lf 828759097855049740) (lf 8043744303020015894674) (lf 8043744303020015894674)) (lf 3522841)) (node (node (lf 1269787) (lf 9150404801462079504412) (lf 1269787) (lf 1269787)) (node (lf 1532063) (lf 117661166649416) (lf 1532063) (lf 1532063)) (node (lf 14967070879) (lf 130851950936086) (lf 14967070879) (lf 14967070879)) (lf 3424597)) (node (node (lf 123705863905425) (lf 981890277923356712) (lf 123705863905425) (lf 123705863905425)) (node (lf 8486466157489704943750) (lf 9150666044325327929434) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 131407411962059) (lf 7674755349754201849888) (lf 131407411962059) (lf 131407411962059)) (lf 128652189450247)))) (node (node (node (node (lf 1138821) (lf 774704907143184412) (lf 1138821) (lf 1138821)) (node (lf 15235113123) (lf 981901273039798312) (lf 15235113123) (lf 15235113123)) (node (lf 1044949476249747592) (lf 101165137092630) (lf 1044949476249747592) (lf 1044949476249747592)) (node (lf 132507192090855) (lf 111061680865316) (lf 132507192090855) (lf 132507192090855))) (node (node (lf 81000833945388945089052676) (lf 13422911560) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 130304007577765) (lf 9150422830154240180278) (lf 130304007577765) (lf 130304007577765)) (node (lf 8781650092566125297862) (lf 107761266884616) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 1007723) (lf 1044946177378304068) (lf 1007723) (lf 1007723))) (node (node (lf 12013756563) (lf 7379562404179991855128) (lf 12013756563) (lf 12013756563)) (node (lf 12349489316) (lf 7822320312737077985344) (lf 12349489316) (lf 12349489316)) (node (lf 999917328870719638) (lf 1044919786011836438) (lf 999917328870719638) (lf 999917328870719638)) (lf 3195179)) (node (node (lf 10805813403) (lf 8855446047466539712540) (lf 10805813403) (lf 10805813403)) (node (lf 13624713411) (lf 9150548943038434689100) (lf 13624713411) (lf 13624713411)) (node (lf 1859683) (lf 1044931880908357658) (lf 1859683) (lf 1859683)) (lf 3424615))) (node (node (node (lf 2483101701) (lf 100064886702120) (lf 2483101701) (lf 2483101701)) (node (lf 127005875298467) (lf 1080987063388209192) (lf 127005875298467) (lf 127005875298467)) (node (lf 8634004080183119200394) (lf 101166881923120) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 62129856716849) (lf 107763280150566) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 647215) (lf 981902375571374166) (lf 647215) (lf 647215)) (node (lf 11879702695) (lf 117659958689846) (lf 11879702695) (lf 11879702695)) (node (lf 132505178579145) (lf 6493929530858903093260) (lf 132505178579145) (lf 132505178579145)) (node (lf 3383707) (lf 1071984267951456326) (lf 3383707) (lf 3383707))) (node (node (lf 47832446984211) (lf 9150539907251877609496) (lf 47832446984211) (lf 47832446984211)) (node (lf 16711622839) (lf 8043744292016778559552) (lf 16711622839) (lf 16711622839)) (node (lf 990912328639266970) (lf 1044926383081701398) (lf 990912328639266970) (lf 990912328639266970)) (lf 3506491)) (node (node (lf 1319071) (lf 963864884028997672) (lf 1319071) (lf 1319071)) (node (lf 117111747322053) (lf 8634085149367948017748) (lf 117111747322053) (lf 117111747322053)) (node (lf 128108608413863) (lf 130852219371546) (lf 128108608413863) (lf 128108608413863)) (lf 3506545))) (node (node (node (lf 73735) (lf 900814492534374444) (lf 73735) (lf 73735)) (node (lf 90068884478223274941366282) (lf 7822284272944942678060) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 130306155323589) (lf 15972917358) (lf 130306155323589) (lf 130306155323589)) (node (lf 1085498367650955440) (lf 114360618450986) (lf 1085498367650955440) (lf 1085498367650955440))) (node (node (lf 7600842271574581133446) (lf 1117021359777448042) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 62126769446953) (lf 8043645209526441345082) (lf 62126769446953) (lf 62126769446953)) (node (lf 5839167571) (lf 7231844329804901122060) (lf 5839167571) (lf 5839167571)) (lf 3326223)) (node (node (lf 153933775577110) (lf 774704900767809564) (lf 153933775577110) (lf 153933775577110)) (node (lf 12953542839) (lf 128655746220096) (lf 12953542839) (lf 12953542839)) (node (lf 123710025195727) (lf 7453376400973216923670) (lf 123710025195727) (lf 123710025195727)) (lf 3293511)) (node (node (lf 87046201075363972919820304) (lf 864793387331960872) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (node (lf 118210990497987) (lf 8634112172065223917654) (lf 118210990497987) (lf 118210990497987)) (node (lf 131957033582792) (lf 882806692772347936) (lf 131957033582792) (lf 131957033582792)) (lf 3375485))) (node (node (node (lf 7379382255801213173892) (lf 1116992772475125814) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 1417261) (lf 8855401020266358947884) (lf 1417261) (lf 1417261)) (node (lf 7449747535) (lf 6272631650169745866760) (lf 7449747535) (lf 7449747535)) (node (lf 958549) (lf 127556503666756) (lf 958549) (lf 958549))) (node (node (lf 10805715081) (lf 10200875032) (lf 10805715081) (lf 10805715081)) (node (lf 1080969475564880016) (lf 9150548933142830039098) (lf 1080969475564880016) (lf 1080969475564880016)) (node (lf 186924762046532) (lf 909828289194442764) (lf 186924762046532) (lf 186924762046532)) (lf 3375389)) (node (node (lf 85232590957989897410068490) (lf 102265050841116) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 1581121) (lf 123158724870216) (lf 1581121) (lf 1581121)) (node (lf 1843297) (lf 87971265249306) (lf 1843297) (lf 1843297)) (lf 3359063)) (node (node (lf 8264866511433774596240) (lf 1116998268757737512) (lf 8264866511433774596240) (lf 8264866511433774596240)) (node (lf 44535120453641) (lf 136354475212896) (lf 44535120453641) (lf 44535120453641)) (node (lf 1071986469458690250) (lf 8191291205416773091360) (lf 1071986469458690250) (lf 1071986469458690250)) (lf 819738704125280280)))) (node (node (node (node (lf 1138823) (lf 900805696441352220) (lf 1138823) (lf 1138823)) (node (lf 24741763391493) (lf 1080980466318344232) (lf 24741763391493) (lf 24741763391493)) (node (lf 99739700883462732043010058) (lf 909811794976522266) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 16175194343) (lf 15570599972) (lf 16175194343) (lf 16175194343))) (node (node (lf 95118293082253) (lf 1080973869248479243) (lf 95118293082253) (lf 95118293082253)) (node (lf 1062946280693907620) (lf 8633941017687197483062) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 62128917192781) (lf 111059801817096) (lf 62128917192781) (lf 62128917192781)) (node (lf 1941725) (lf 15570862148) (lf 1941725) (lf 1941725))) (node (node (lf 14295474323) (lf 8633941001194523066392) (lf 14295474323) (lf 14295474323)) (node (lf 1396180759362289686) (lf 8633977051981774651456) (lf 1396180759362289686) (lf 1396180759362289686)) (node (lf 12765696389844703002650) (lf 828750302432985110) (lf 12765696389844703002650) (lf 12765696389844703002650)) (lf 3457325)) (node (node (lf 14832378013) (lf 131951865233436) (lf 14832378013) (lf 14832378013)) (node (lf 14161600707) (lf 126457528238156) (lf 14161600707) (lf 14161600707)) (node (lf 15504007331) (lf 7305793443383040573466) (lf 15504007331) (lf 15504007331)) (lf 3391851))) (node (node (node (lf 4630814725) (lf 112159246352424) (lf 4630814725) (lf 4630814725)) (node (lf 1035927981061849222) (lf 16107044904) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 1679437) (lf 127555160989744) (lf 1679437) (lf 1679437)) (node (lf 132507192107241) (lf 1044949473899970598) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 1302673) (lf 1080981567373705302) (lf 1302673) (lf 1302673)) (node (lf 1433771) (lf 8855419040162426601526) (lf 1433771) (lf 1433771)) (node (lf 132505178579089) (lf 7453160222693544607756) (lf 132505178579089) (lf 132505178579089)) (node (lf 3260681) (lf 15570911306) (lf 3260681) (lf 3260681))) (node (node (lf 84023517546408279848181766) (lf 8634058094784834912280) (lf 84023517546408279848181766) (lf 84023517546408279848181766)) (node (lf 16711688377) (lf 8855401031261475225664) (lf 16711688377) (lf 16711688377)) (node (lf 14832853197) (lf 1044928582104989718) (lf 14832853197) (lf 14832853197)) (lf 3408193)) (node (node (lf 14966579355) (lf 1035922479140667432) (lf 14966579355) (lf 14966579355)) (node (lf 918844288368394372) (lf 131955623329876) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 131407143297191) (lf 1044925284241145888) (lf 131407143297191) (lf 131407143297191)) (lf 3424627))) (node (node (node (lf 1122439) (lf 11543830572) (lf 1122439) (lf 1122439)) (node (lf 129204361732267) (lf 8855301941074556616748) (lf 129204361732267) (lf 129204361732267)) (node (lf 121509793800333) (lf 5903633718300100444168) (lf 121509793800333) (lf 121509793800333)) (node (lf 958547) (lf 127555698294832) (lf 958547) (lf 958547))) (node (node (lf 3288473613) (lf 85772107743256) (lf 3288473613) (lf 3288473613)) (node (lf 91882494649641645491159056) (lf 109963645616186) (lf 91882494649641645491159056) (lf 91882494649641645491159056)) (node (lf 14698586323) (lf 90169349013516) (lf 14698586323) (lf 14698586323)) (lf 3277079)) (node (node (lf 10268893321) (lf 954848888546983964) (lf 10268893321) (lf 10268893321)) (node (lf 12953510063) (lf 9150639008433912496192) (lf 12953510063) (lf 12953510063)) (node (lf 15101321431) (lf 7674755344256643710998) (lf 15101321431) (lf 15101321431)) (lf 3244363)) (node (node (lf 123705863954589) (lf 12482723880) (lf 123705863954589) (lf 123705863954589)) (node (lf 127008023060679) (lf 8855446081551400173658) (lf 127008023060679) (lf 127008023060679)) (node (lf 61030076604459) (lf 999900283084193824) (lf 61030076604459) (lf 61030076604459)) (lf 3473789))) (node (node (node (lf 1138699) (lf 1053944576446644282) (lf 1138699) (lf 1138699)) (node (lf 26941055082509) (lf 8855419034664868462636) (lf 26941055082509) (lf 26941055082509)) (node (lf 6375989319) (lf 1044925282630533128) (lf 6375989319) (lf 6375989319)) (node (lf 7986798679) (lf 13557497930) (lf 7986798679) (lf 7986798679))) (node (node (lf 14027071633) (lf 7084324427007554584600) (lf 14027071633) (lf 14027071633)) (node (lf 1532083) (lf 8634058113476532584506) (lf 1532083) (lf 1532083)) (node (lf 120960574963908) (lf 107761535320076) (lf 120960574963908) (lf 120960574963908)) (lf 3244321)) (node (node (lf 120407060603027) (lf 8265006121918684200988) (lf 120407060603027) (lf 120407060603027)) (node (lf 175926222913568) (lf 126457259802696) (lf 175926222913568) (lf 175926222913568)) (node (lf 1585320401457250336) (lf 6272631660065350516762) (lf 1585320401457250336) (lf 1585320401457250336)) (lf 3391835)) (node (node (lf 8265006124671490523280) (lf 1008916274136809512) (lf 8265006124671490523280) (lf 8265006124671490523280)) (node (lf 128106595147973) (lf 9150666047623862812768) (lf 128106595147973) (lf 128106595147973)) (node (lf 1071985919098699946) (lf 1071984265401319456) (lf 1071985919098699946) (lf 1071985919098699946)) (lf 954846692946640920))))) (node (node (node (node (node (lf 286725) (lf 10201686040) (lf 286725) (lf 286725)) (node (lf 11476967587) (lf 954875276826345512) (lf 11476967587) (lf 11476967587)) (node (lf 114912455598217) (lf 136355548954736) (lf 114912455598217) (lf 114912455598217)) (node (lf 16175177901) (lf 1044928583044513828) (lf 16175177901) (lf 16175177901))) (node (node (lf 1155211) (lf 963875882433953856) (lf 1155211) (lf 1155211)) (node (lf 97318390292645) (lf 131952938975276) (lf 97318390292645) (lf 97318390292645)) (node (lf 16040730831) (lf 93467615510536) (lf 16040730831) (lf 16040730831)) (node (lf 206716307161204) (lf 14899675230) (lf 206716307161204) (lf 206716307161204))) (node (node (lf 1237139) (lf 7379517368183718068248) (lf 1237139) (lf 1237139)) (node (lf 12282388627) (lf 126456320278586) (lf 12282388627) (lf 12282388627)) (node (lf 122609976631447) (lf 8191264172823892541452) (lf 122609976631447) (lf 122609976631447)) (lf 3211559)) (node (node (lf 8043618172539944263818) (lf 109961632350236) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 106115288670369) (lf 9150620998433449492552) (lf 106115288670369) (lf 106115288670369)) (node (lf 123710025113761) (lf 6494019610548032061466) (lf 123710025113761) (lf 123710025113761)) (lf 3408225))) (node (node (node (lf 1335435) (lf 10470088732) (lf 1335435) (lf 1335435)) (node (lf 1368103) (lf 1080981565829988392) (lf 1368103) (lf 1368103)) (node (lf 129206509478091) (lf 127554087198752) (lf 129206509478091) (lf 129206509478091)) (node (lf 16040943847) (lf 828759099599880230) (lf 16040943847) (lf 16040943847))) (node (node (lf 6346382602072256233604) (lf 1117004867103031372) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 3288719403) (lf 109963377180726) (lf 3288719403) (lf 3288719403)) (node (lf 114912858317001) (lf 15570370568) (lf 114912858317001) (lf 114912858317001)) (node (lf 3195139) (lf 8781560015069509140550) (lf 3195139) (lf 3195139))) (node (node (lf 1286277) (lf 109961363914776) (lf 1286277) (lf 1286277)) (node (lf 12282388647) (lf 9150503900445091135552) (lf 12282388647) (lf 12282388647)) (node (lf 122610245066955) (lf 1044923084546768918) (lf 122610245066955) (lf 122610245066955)) (lf 3408183)) (node (node (lf 2214846487) (lf 9150666010240467468316) (lf 2214846487) (lf 2214846487)) (node (lf 1613893) (lf 9150639015030982262860) (lf 1613893) (lf 1613893)) (node (lf 61029808136231) (lf 8781541976481743814682) (lf 61029808136231) (lf 61029808136231)) (lf 3309935))) (node (node (node (lf 1155205) (lf 119856096297000) (lf 1155205) (lf 1155205)) (node (lf 26940786663433) (lf 100067101294636) (lf 26940786663433) (lf 26940786663433)) (node (lf 1495239061920104516) (lf 130854232744046) (lf 1495239061920104516) (lf 1495239061920104516)) (node (lf 132507057856721) (lf 96768432144426) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 1695883) (lf 15033491552) (lf 1695883) (lf 1695883)) (node (lf 1450033) (lf 128655075131446) (lf 1450033) (lf 1450033)) (node (lf 8855446076609906966728) (lf 6272586616372495335436) (lf 8855446076609906966728) (lf 8855446076609906966728)) (node (lf 3260685) (lf 130855843250256) (lf 3260685) (lf 3260685))) (node (node (lf 6715326495144419672198) (lf 128653061865496) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 1414197357163462698) (lf 8855419045659984740416) (lf 1414197357163462698) (lf 1414197357163462698)) (node (lf 14832804045) (lf 127555698081814) (lf 14832804045) (lf 14832804045)) (lf 3547567)) (node (node (lf 18144022470681) (lf 918834384642424872) (lf 18144022470681) (lf 18144022470681)) (node (lf 56630687899719) (lf 8486484176279750525014) (lf 56630687899719) (lf 56630687899719)) (node (lf 1071983720075411622) (lf 828755800662294560) (lf 1071983720075411622) (lf 1071983720075411622)) (lf 3424633))) (node (node (node (lf 40134926082057) (lf 954863185621057590) (lf 40134926082057) (lf 40134926082057)) (node (lf 129204361715875) (lf 8633995055385167888428) (lf 129204361715875) (lf 129204361715875)) (node (lf 8707854109071898132620) (lf 6051252706886319079432) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 811091) (lf 114361021104176) (lf 811091) (lf 811091))) (node (node (lf 3288604689) (lf 837753097467265048) (lf 3288604689) (lf 3288604689)) (node (lf 132504104607917) (lf 8043735281518988918842) (lf 132504104607917) (lf 132504104607917)) (node (lf 14430134419) (lf 7453250294686092181516) (lf 14430134419) (lf 14430134419)) (lf 3424537)) (node (node (lf 12416393353) (lf 7379472334386467536924) (lf 12416393353) (lf 12416393353)) (node (lf 12550856863) (lf 8633995070778330677320) (lf 12550856863) (lf 12550856863)) (node (lf 14967070935) (lf 8781587010278994346006) (lf 14967070935) (lf 14967070935)) (lf 3244369)) (node (node (lf 123705863938193) (lf 918839882200645672) (lf 123705863938193) (lf 123705863938193)) (node (lf 8486430125394151096454) (lf 9150621008329054142554) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 131407546245347) (lf 1044942876427452448) (lf 131407546245347) (lf 131407546245347)) (lf 9060024331)))) (node (node (node (node (lf 548899) (lf 85770966990876) (lf 548899) (lf 548899)) (node (lf 12013854883) (lf 1080976068271767592) (lf 12013854883) (lf 12013854883)) (node (lf 936859236700815496) (lf 9127813128) (lf 936859236700815496) (lf 936859236700815496)) (node (lf 62129856929895) (lf 127555698196516) (lf 62129856929895) (lf 62129856929895))) (node (node (lf 1155085) (lf 1116998269764829248) (lf 1155085) (lf 1155085)) (node (lf 130303739125925) (lf 9150666019036560490540) (lf 130303739125925) (lf 130303739125925)) (node (lf 14966972615) (lf 1044931879700398088) (lf 14966972615) (lf 14966972615)) (node (lf 16712007864) (lf 108864805060676) (lf 16712007864) (lf 16712007864))) (node (node (lf 10403111059) (lf 102264782405656) (lf 10403111059) (lf 10403111059)) (node (lf 1515699) (lf 9150620990736868098106) (lf 1515699) (lf 1515699)) (node (lf 122060220809366) (lf 828747003898052630) (lf 122060220809366) (lf 122060220809366)) (lf 3457321)) (node (node (lf 18143888236557) (lf 9150548916650155622428) (lf 18143888236557) (lf 18143888236557)) (node (lf 5033730115) (lf 116561923440716) (lf 5033730115) (lf 5033730115)) (node (lf 1013431976714698912) (lf 828759098794573850) (lf 1013431976714698912) (lf 1013431976714698912)) (lf 3539297))) (node (node (node (lf 1597603) (lf 1116978478823964700) (lf 1597603) (lf 1597603)) (node (lf 88858040197222780681601030) (lf 1117012562409111592) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 120410416439491) (lf 127554489901094) (lf 120410416439491) (lf 120410416439491)) (node (lf 16040911023) (lf 909828290939273254) (lf 16040911023) (lf 16040911023))) (node (node (lf 7527046286980775231620) (lf 1053958870097805396) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 7449468971) (lf 9150503894947532996662) (lf 7449468971) (lf 7449468971)) (node (lf 132505178595529) (lf 5903633720499123699724) (lf 132505178595529) (lf 132505178595529)) (node (lf 3482023) (lf 122059079008326) (lf 3482023) (lf 3482023))) (node (node (lf 1237015) (lf 112160387203096) (lf 1237015) (lf 1237015)) (node (lf 828762948696850582) (lf 116561118134336) (lf 828762948696850582) (lf 828762948696850582)) (node (lf 999920078253867210) (lf 90170020102166) (lf 999920078253867210) (lf 999920078253867210)) (lf 3391803)) (node (node (lf 6375596055) (lf 900814488306286632) (lf 6375596055) (lf 6375596055)) (node (lf 112713432342723) (lf 119860995244116) (lf 112713432342723) (lf 112713432342723)) (node (lf 128108608643239) (lf 1044949473094664218) (lf 128108608643239) (lf 128108608643239)) (lf 3441009))) (node (node (node (lf 1613957) (lf 126452897726504) (lf 1613957) (lf 1613957)) (node (lf 1400875) (lf 8633913990591875072044) (lf 1400875) (lf 1400875)) (node (lf 121509793849541) (lf 13556998218) (lf 121509793849541) (lf 121509793849541)) (node (lf 1085498367919587536) (lf 7674737340853250474026) (lf 1085498367919587536) (lf 1085498367919587536))) (node (node (lf 1433759) (lf 16644137080) (lf 1433759) (lf 1433759)) (node (lf 62125695672361) (lf 9150620988537844842550) (lf 62125695672361) (lf 62125695672361)) (node (lf 8855446076609906933904) (lf 7674539165976971395084) (lf 8855446076609906933904) (lf 8855446076609906933904)) (lf 3244303)) (node (node (lf 7896026205551422750854) (lf 9150620972045170425880) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 12550824091) (lf 8855446067257749012544) (lf 12550824091) (lf 12550824091)) (node (lf 1826911) (lf 7674728322658879438870) (lf 1826911) (lf 1826911)) (lf 3211591)) (node (node (lf 53330676293657) (lf 1053942375476805672) (lf 53330676293657) (lf 53330676293657)) (node (lf 98531217785703672605851654) (lf 128657222615126) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 136905372803273) (lf 7305703374689027883040) (lf 136905372803273) (lf 136905372803273)) (lf 3539321))) (node (node (node (lf 110511187370117) (lf 12214919222) (lf 110511187370117) (lf 110511187370117)) (node (lf 8633913991695816810634) (lf 8855392013067104190508) (lf 8633913991695816810634) (lf 8633913991695816810634)) (node (lf 5436465227) (lf 7674566185375712411656) (lf 5436465227) (lf 5436465227)) (node (lf 1728691) (lf 909834889216999492) (lf 1728691) (lf 1728691))) (node (node (lf 10805715085) (lf 954846689523728408) (lf 10805715085) (lf 10805715085)) (node (lf 1080969475564880044) (lf 8634031091878768312378) (lf 1080969475564880044) (lf 1080969475564880044)) (node (lf 1744981) (lf 96766418878476) (lf 1744981) (lf 1744981)) (lf 3195163)) (node (node (lf 50031738724379) (lf 7822257242551085383708) (lf 50031738724379) (lf 50031738724379)) (node (lf 1499311) (lf 8486466154184659615816) (lf 1499311) (lf 1499311)) (node (lf 14967038159) (lf 1071984264730230806) (lf 14967038159) (lf 14967038159)) (lf 3473749)) (node (node (lf 123708011454617) (lf 1008911876090232872) (lf 123708011454617) (lf 123708011454617)) (node (lf 1646665) (lf 126458870415456) (lf 1646665) (lf 1646665)) (node (lf 131407411962027) (lf 111061412429856) (lf 131407411962027) (lf 131407411962027)) (lf 83571943735320)))) (node (node (node (node (lf 1204357) (lf 819740903148535836) (lf 1204357) (lf 1204357)) (node (lf 8338730055520019054755) (lf 1008922871206674472) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 1044949476249731208) (lf 10067337238) (lf 1044949476249731208) (lf 1044949476249731208)) (node (lf 16175194347) (lf 114360215797796) (lf 16175194347) (lf 16175194347))) (node (node (lf 81000834017446539126980612) (lf 1035937874518523976) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 130304007577741) (lf 7379562420672666271798) (lf 130304007577741) (lf 130304007577741)) (node (lf 1712209) (lf 1044942874816839688) (lf 1712209) (lf 1712209)) (node (lf 1007707) (lf 114362363281476) (lf 1007707) (lf 1007707))) (node (node (lf 14161240211) (lf 7527136356769936703512) (lf 14161240211) (lf 14161240211)) (node (lf 1499191) (lf 7896107289032050409536) (lf 1499191) (lf 1499191)) (node (lf 1794139) (lf 8781343815899115896854) (lf 1794139) (lf 1794139)) (lf 3260715)) (node (node (lf 10537361549) (lf 9150593952646429409308) (lf 10537361549) (lf 10537361549)) (node (lf 14161584323) (lf 119860458373196) (lf 14161584323) (lf 14161584323)) (node (lf 7181492323) (lf 936849887898239002) (lf 7181492323) (lf 7181492323)) (lf 3457383))) (node (node (node (lf 4630585349) (lf 102263909990440) (lf 4630585349) (lf 4630585349)) (node (lf 127005875364007) (lf 1117015860944044072) (lf 127005875364007) (lf 127005875364007)) (node (lf 8634058124478226456714) (lf 11812118576) (lf 8634058124478226456714) (lf 8634058124478226456714)) (node (lf 202317723713616) (lf 108862791794726) (lf 202317723713616) (lf 202317723713616))) (node (node (lf 81605370723245044590002182) (lf 1008923973335646294) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 1450159) (lf 8486466144289054965814) (lf 1450159) (lf 1450159)) (node (lf 114912724066449) (lf 828744804203675660) (lf 114912724066449) (lf 114912724066449)) (node (lf 3178761) (lf 114362765934666) (lf 3178761) (lf 3178761))) (node (node (lf 47832447049751) (lf 117657945423896) (lf 47832447049751) (lf 47832447049751)) (node (lf 136902151184567) (lf 117660629778496) (lf 136902151184567) (lf 136902151184567)) (node (lf 999919527894007962) (lf 6494019608349008805910) (lf 999919527894007962) (lf 999919527894007962)) (lf 3522875)) (node (node (lf 14966595743) (lf 981879282806915112) (lf 14966595743) (lf 14966595743)) (node (lf 112713432342661) (lf 9150593983432754987092) (lf 112713432342661) (lf 112713432342661)) (node (lf 131407143526599) (lf 6125057710773940551712) (lf 131407143526599) (lf 131407143526599)) (lf 3539313))) (node (node (node (lf 188423) (lf 954857688331354156) (lf 188423) (lf 188423)) (node (lf 90068884532267569981440010) (lf 7896071249239915102252) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 114912724033677) (lf 5903588682303826657288) (lf 114912724033677) (lf 114912724033677)) (node (lf 1085497268139327664) (lf 15570649130) (lf 1085497268139327664) (lf 1085497268139327664))) (node (node (lf 1187857) (lf 1117024658043895920) (lf 1187857) (lf 1187857)) (node (lf 62125695639569) (lf 105565599039546) (lf 62125695639569) (lf 62125695639569)) (node (lf 6107603027) (lf 7453205258689818394636) (lf 6107603027) (lf 6107603027)) (lf 3162391)) (node (node (lf 153933305790472) (lf 819740897712603164) (lf 153933305790472) (lf 153933305790472)) (node (lf 12953542831) (lf 131954281152576) (lf 12953542831) (lf 12953542831)) (node (lf 15101321435) (lf 7674737329858134196246) (lf 15101321435) (lf 15101321435)) (lf 3342663)) (node (node (lf 87046201075363972919787536) (lf 954865381221548072) (lf 87046201075363972919787536) (lf 87046201075363972919787536)) (node (lf 127007083520195) (lf 9150621006130030886998) (lf 127007083520195) (lf 127007083520195)) (node (lf 136355080093896) (lf 891813892027105312) (lf 136355080093896) (lf 136355080093896)) (lf 3391869))) (node (node (node (lf 900799099506311300) (lf 963872583899070522) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 26941055131685) (lf 9150548925446248644652) (lf 26941055131685) (lf 26941055131685)) (node (lf 5302214727) (lf 828752500516749320) (lf 5302214727) (lf 5302214727)) (node (lf 8121147495) (lf 13289062470) (lf 8121147495) (lf 8121147495))) (node (node (lf 11879456905) (lf 1053925882802274328) (lf 11879456905) (lf 11879456905)) (node (lf 1080969475564863632) (lf 8265123232001670463546) (lf 1080969475564863632) (lf 1080969475564863632)) (node (lf 14832804051) (lf 936849886958714892) (lf 14832804051) (lf 14832804051)) (lf 3391773)) (node (node (lf 102815008792731) (lf 8633913981795782049820) (lf 102815008792731) (lf 102815008792731)) (node (lf 21475369008) (lf 8634085142770878251080) (lf 21475369008) (lf 21475369008)) (node (lf 53332689952801) (lf 8191075029336124031002) (lf 53332689952801) (lf 53332689952801)) (lf 3424599)) (node (node (lf 8265006124671624773784) (lf 918844280247222312) (lf 8265006124671624773784) (lf 8265006124671624773784)) (node (lf 44535120437257) (lf 8855473106447699329120) (lf 44535120437257) (lf 44535120437257)) (node (lf 1071986469458690218) (lf 122056528871456) (lf 1071986469458690218) (lf 1071986469458690218)) (lf 837753102634795032)))) (node (node (node (node (lf 1204359) (lf 918820095219302428) (lf 1204359) (lf 1204359)) (node (lf 10773096719422698307588) (lf 1117009263874179112) (lf 10773096719422698307588) (lf 10773096719422698307588)) (node (lf 99740291179273090748661770) (lf 792721503199559712) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 132507192058063) (lf 130852890460196) (lf 132507192058063) (lf 132507192058063))) (node (node (lf 112710479126669) (lf 963882479503720524) (lf 112710479126669) (lf 112710479126669)) (node (lf 1062946280693907596) (lf 8855301946572114755638) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 62128917192777) (lf 114358336749576) (lf 62128917192777) (lf 62128917192777)) (node (lf 1933532) (lf 130855037943876) (lf 1933532) (lf 1933532))) (node (node (lf 1745043) (lf 8855301930079440338968) (lf 1745043) (lf 1745043)) (node (lf 11437512780695877238806) (lf 8855337980866691924032) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 12765696388194831515674) (lf 7305631311597431685142) (lf 12765696388194831515674) (lf 12765696388194831515674)) (lf 3178801)) (node (node (lf 14832345229) (lf 136349911810076) (lf 14832345229) (lf 14832345229)) (node (lf 15235342531) (lf 128656551526476) (lf 15235342531) (lf 15235342531)) (node (lf 15772442819) (lf 7674728324857902694426) (lf 15772442819) (lf 15772442819)) (lf 3441003))) (node (node (node (lf 9463472261) (lf 112159514787880) (lf 9463472261) (lf 9463472261)) (node (lf 1035927981531652230) (lf 16643981352) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 44535388921925) (lf 108864000188486) (lf 44535388921925) (lf 44535388921925)) (node (lf 132507192107217) (lf 122056931524646) (lf 132507192107217) (lf 132507192107217))) (node (node (lf 1433745) (lf 1117010364392734806) (lf 1433745) (lf 1433745)) (node (lf 16040452267) (lf 9150566945342316298294) (lf 16040452267) (lf 16040452267)) (node (lf 132506252353737) (lf 7674521151578461880332) (lf 132506252353737) (lf 132506252353737)) (node (lf 3293449) (lf 130855440597066) (lf 3293449) (lf 3293449))) (node (node (lf 84023517546408279781031942) (lf 123155503644696) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 16711622809) (lf 9150548936441364922432) (lf 16711622809) (lf 16711622809)) (node (lf 14832853149) (lf 7674638250666331865110) (lf 14832853149) (lf 14832853149)) (lf 3440961)) (node (node (lf 1302679) (lf 1053936877918584872) (lf 1302679) (lf 1302679)) (node (lf 954873085387358340) (lf 136353669906516) (lf 954873085387358340) (lf 954873085387358340)) (node (lf 1071984270166999238) (lf 6494001599448057430048) (lf 1071984270166999238) (lf 1071984270166999238)) (lf 3539315))) (node (node (node (lf 1237127) (lf 1116987274916986924) (lf 1237127) (lf 1237127)) (node (lf 102815948431523) (lf 9150449846254446313516) (lf 102815948431523) (lf 102815948431523)) (node (lf 130305886822541) (lf 82472499068936) (lf 130305886822541) (lf 130305886822541)) (node (lf 1007735) (lf 107763951239216) (lf 1007735) (lf 1007735))) (node (node (lf 5435957261) (lf 8633778871607937433624) (lf 5435957261) (lf 5435957261)) (node (lf 106114751783085) (lf 8043699252721969889338) (lf 106114751783085) (lf 106114751783085)) (node (lf 14295916739) (lf 1044925282898968588) (lf 14295916739) (lf 14295916739)) (lf 3293463)) (node (node (lf 12416393367) (lf 1008892084880736284) (lf 12416393367) (lf 12416393367)) (node (lf 12953510047) (lf 9150666030031676768320) (lf 12953510047) (lf 12953510047)) (node (lf 123710025162911) (lf 111060741341206) (lf 123710025162911) (lf 123710025162911)) (lf 3342667)) (node (node (lf 106113677910169) (lf 1053944574500093992) (lf 106113677910169) (lf 106113677910169)) (node (lf 118211393151171) (lf 9150593986731289870426) (lf 118211393151171) (lf 118211393151171)) (node (lf 13355992209000575549514) (lf 127555698163744) (lf 13355992209000575549514) (lf 13355992209000575549514)) (lf 3506557))) (node (node (node (lf 106507) (lf 1053944576715079738) (lf 106507) (lf 106507)) (node (lf 1351106279510458404) (lf 9150566939844758159404) (lf 1351106279510458404) (lf 1351106279510458404)) (node (lf 7449731143) (lf 6272640657369000624136) (lf 7449731143) (lf 7449731143)) (node (lf 7986798647) (lf 127556906319946) (lf 7986798647) (lf 7986798647))) (node (node (lf 14027202705) (lf 94568200896536) (lf 14027202705) (lf 14027202705)) (node (lf 1466531) (lf 8855419042361449857082) (lf 1466531) (lf 1466531)) (node (lf 1761367) (lf 1044942875085275148) (lf 1761367) (lf 1761367)) (lf 3277089)) (node (node (lf 120409073885339) (lf 105563585773596) (lf 120409073885339) (lf 120409073885339)) (node (lf 175926222913568) (lf 128656283091016) (lf 175926222913568) (lf 175926222913568)) (node (lf 1585320401457250336) (lf 6493992588950267789338) (lf 1585320401457250336) (lf 1585320401457250336)) (lf 3440987)) (node (node (lf 2617548835) (lf 13422362664) (lf 2617548835) (lf 2617548835)) (node (lf 128107132035271) (lf 131956831289446) (lf 128107132035271) (lf 128107132035271)) (node (lf 16175177963) (lf 828753601907441700) (lf 16175177963) (lf 16175177963)) (lf 963853892201398296))))) (node (node (node (node (node (lf 548869) (lf 1035911486239457304) (lf 548869) (lf 548869)) (node (lf 12013838499) (lf 963882476215304232) (lf 12013838499) (lf 12013838499)) (node (lf 128106595131529) (lf 9150639029324633423974) (lf 128106595131529) (lf 128106595131529)) (node (lf 15906480301) (lf 828759099465662500) (lf 15906480301) (lf 15906480301))) (node (node (lf 1269899) (lf 12886007872) (lf 1269899) (lf 1269899)) (node (lf 97318390292621) (lf 136350985551916) (lf 97318390292621) (lf 97318390292621)) (node (lf 13893198023) (lf 828759097586614280) (lf 13893198023) (lf 13893198023)) (node (lf 206716307161204) (lf 1900728) (lf 206716307161204) (lf 206716307161204))) (node (node (lf 1269907) (lf 100065759117336) (lf 1269907) (lf 1269907)) (node (lf 12550824099) (lf 128655343566906) (lf 12550824099) (lf 12550824099)) (node (lf 118211661586583) (lf 114358605185036) (lf 118211661586583) (lf 118211661586583)) (lf 3227943)) (node (node (lf 8043618171440365453450) (lf 8633977032190565351452) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 106115221553312) (lf 8855491107652069310536) (lf 106115221553312) (lf 106115221553312)) (node (lf 123709890896033) (lf 7305676349792728727578) (lf 123709890896033) (lf 123709890896033)) (lf 3440993))) (node (node (node (lf 1597579) (lf 1035913685262712860) (lf 1597579) (lf 1597579)) (node (lf 30239724216359) (lf 1117010363385823272) (lf 30239724216359) (lf 30239724216359)) (node (lf 120410282221763) (lf 792724801734443046) (lf 120410282221763) (lf 120410282221763)) (node (lf 16040943823) (lf 96768163708966) (lf 16040943823) (lf 16040943823))) (node (node (lf 7526974222789667537028) (lf 963886877550231636) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 3288719399) (lf 8633977046484216512566) (lf 3288719399) (lf 3288719399)) (node (lf 123709085573325) (lf 130851011411976) (lf 123709085573325) (lf 123709085573325)) (node (lf 3318163) (lf 114362497499206) (lf 3318163) (lf 3318163))) (node (node (lf 1745053) (lf 8486403077401597247512) (lf 1745053) (lf 1745053)) (node (lf 12282388631) (lf 7896161332227578953792) (lf 12282388631) (lf 12282388631)) (node (lf 122610245066907) (lf 8781370837496880168982) (lf 122610245066907) (lf 122610245066907)) (lf 3424567)) (node (node (lf 6375612447) (lf 819749693805658152) (lf 6375612447) (lf 6375612447)) (node (lf 46734412161093) (lf 9150666036628746534988) (lf 46734412161093) (lf 46734412161093)) (node (lf 13208400242012121219110) (lf 7674755346455666966554) (lf 13208400242012121219110) (lf 13208400242012121219110)) (lf 3342703))) (node (node (node (lf 11074117765) (lf 123154362794024) (lf 11074117765) (lf 11074117765)) (node (lf 26940786647049) (lf 9150404810258172526636) (lf 26940786647049) (lf 26940786647049)) (node (lf 121510062301387) (lf 13154345028) (lf 121510062301387) (lf 121510062301387)) (node (lf 132507057856689) (lf 1044931881982099498) (lf 132507057856689) (lf 132507057856689))) (node (node (lf 1302663) (lf 15704612970) (lf 1302663) (lf 1302663)) (node (lf 62126769446959) (lf 131953610063926) (lf 62126769446959) (lf 62126769446959)) (node (lf 8265082710607389065360) (lf 6493947545257412608012) (lf 8265082710607389065360) (lf 8265082710607389065360)) (node (lf 3326221) (lf 15571075166) (lf 3326221) (lf 3326221))) (node (node (lf 7895918115861830975622) (lf 131951596797976) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 1414197357163462682) (lf 9150566950839874437184) (lf 1414197357163462682) (lf 1414197357163462682)) (node (lf 14832803997) (lf 1071957876451164182) (lf 14832803997) (lf 14832803997)) (lf 3227973)) (node (node (lf 35736342732825) (lf 963870381587218472) (lf 35736342732825) (lf 35736342732825)) (node (lf 56630687883331) (lf 8855419057754612645974) (lf 56630687883331) (lf 56630687883331)) (node (lf 136905372803303) (lf 93469226123296) (lf 136905372803303) (lf 136905372803303)) (lf 3449251))) (node (node (node (lf 79790579942186610048679940) (lf 963870384875814966) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 129205167022243) (lf 9150503889449974857772) (lf 129205167022243) (lf 129205167022243)) (node (lf 8707854107422429315212) (lf 6125039683181291503624) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 111830139851395718072385586) (lf 122057602613296) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 5436088337) (lf 864774695634141208) (lf 5436088337) (lf 5436088337)) (node (lf 132503030833297) (lf 8265096210403906191418) (lf 132503030833297) (lf 132503030833297)) (node (lf 14698569923) (lf 93467883945996) (lf 14698569923) (lf 14698569923)) (lf 3473689)) (node (node (lf 101715631349897) (lf 9150359765465805717532) (lf 101715631349897) (lf 101715631349897)) (node (lf 1532087) (lf 116561655005256) (lf 1532087) (lf 1532087)) (node (lf 122610245099679) (lf 122055857782806) (lf 122610245099679) (lf 122610245099679)) (lf 3375445)) (node (node (lf 123708011454621) (lf 954868679756480552) (lf 123708011454621) (lf 123708011454621)) (node (lf 8486466154191170060422) (lf 8855491117547673960538) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 131407546245323) (lf 7674737335355692335136) (lf 131407546245323) (lf 131407546245323)) (lf 117656804573195)))) (node (node (node (node (lf 77978150488493595035746308) (lf 85771235426332) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 15235080355) (lf 1117004865827602472) (lf 15235080355) (lf 15235080355)) (node (lf 8560226109437932765320) (lf 127552745070604) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 110620845065368920025317422) (lf 107763145932836) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 42334217805837) (lf 1008916276754251848) (lf 42334217805837) (lf 42334217805837)) (node (lf 130303739125901) (lf 7822257256844736544822) (lf 130303739125901) (lf 130303739125901)) (node (lf 16040714439) (lf 12349145096) (lf 16040714439) (lf 16040714439)) (node (lf 2039992) (lf 1044943978355015748) (lf 2039992) (lf 2039992))) (node (node (lf 12013723795) (lf 8486340027006813945880) (lf 12013723795) (lf 12013723795)) (node (lf 1466533) (lf 9150639005135377612858) (lf 1466533) (lf 1466533)) (node (lf 118211594469526) (lf 7674539171474529533974) (lf 118211594469526) (lf 118211594469526)) (lf 3522857)) (node (node (lf 156132798865434) (lf 9150566931048665137180) (lf 156132798865434) (lf 156132798865434)) (node (lf 5033746499) (lf 9150539935839179931724) (lf 5033746499) (lf 5033746499)) (node (lf 123709957996704) (lf 7674638252865355120666) (lf 123709957996704) (lf 123709957996704)) (lf 3359079))) (node (node (node (lf 7158066364012550996100) (lf 94567328481320) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 88859811084653856798556166) (lf 15033172008) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 129207314768067) (lf 101166479269930) (lf 129207314768067) (lf 129207314768067)) (node (lf 8855513644349823500462) (lf 12349390886) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 385041) (lf 1117009264881107028) (lf 385041) (lf 385041)) (node (lf 7449468967) (lf 116560447045686) (lf 7449468967) (lf 7449468967)) (node (lf 132506252353743) (lf 6051207673089068548108) (lf 132506252353743) (lf 132506252353743)) (node (lf 3514795) (lf 15570878534) (lf 3514795) (lf 3514795))) (node (node (lf 47830836387863) (lf 9150503878454858579992) (lf 47830836387863) (lf 47830836387863)) (node (lf 12953526455) (lf 8855392024062220468288) (lf 12953526455) (lf 12953526455)) (node (lf 999920078253867162) (lf 6272640665065582018582) (lf 999920078253867162) (lf 999920078253867162)) (lf 3440955)) (node (node (lf 10805829787) (lf 918828887084204072) (lf 10805829787) (lf 10805829787)) (node (lf 117111478853827) (lf 9150566961834990714964) (lf 117111478853827) (lf 117111478853827)) (node (lf 131407277777095) (lf 122056126218266) (lf 131407277777095) (lf 131407277777095)) (lf 3457393))) (node (node (node (lf 13221798021) (lf 131950455947304) (lf 13221798021) (lf 13221798021)) (node (lf 58827831877675) (lf 8855274919476792344620) (lf 58827831877675) (lf 58827831877675)) (node (lf 130305886871749) (lf 13959651408) (lf 130305886871749) (lf 130305886871749)) (node (lf 1085498367919587504) (lf 108863060230186) (lf 1085498367919587504) (lf 1085498367919587504))) (node (node (lf 1695903) (lf 1080990363466727526) (lf 1695903) (lf 1695903)) (node (lf 62126769446957) (lf 9150639002936354357302) (lf 62126769446957) (lf 62126769446957)) (node (lf 8855446076609772716176) (lf 6272613637970259607564) (lf 8855446076609772716176) (lf 8855446076609772716176)) (lf 3260687)) (node (node (lf 1253401) (lf 9150638986443679940632) (lf 1253401) (lf 1253401)) (node (lf 12550758555) (lf 9150593972437638709312) (lf 12550758555) (lf 12550758555)) (node (lf 53332690034775) (lf 107762206408726) (lf 53332690034775) (lf 53332690034775)) (lf 3227975)) (node (node (lf 87045020344130017658339344) (lf 1080963973643681832) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (node (lf 98531217821735768226848774) (lf 131955757547606) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 1117024664621465800) (lf 96767761055776) (lf 1117024664621465800) (lf 1117024664621465800)) (lf 3187075))) (node (node (node (lf 110511187435657) (lf 12214951990) (lf 110511187435657) (lf 110511187435657)) (node (lf 8633913990596238000266) (lf 9150539918246993887276) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 5436465223) (lf 87970057289736) (lf 5436465223) (lf 5436465223)) (node (lf 15168323762) (lf 936856486981271620) (lf 15168323762) (lf 15168323762))) (node (node (lf 11879456909) (lf 963853888912687128) (lf 11879456909) (lf 11879456909)) (node (lf 1080961229026328720) (lf 9150539925943575281722) (lf 1080961229026328720) (lf 1080961229026328720)) (node (lf 1531287650685304900) (lf 1044931879968833548) (lf 1531287650685304900) (lf 1531287650685304900)) (lf 3244315)) (node (node (lf 85231410240267290920763402) (lf 8043618171436002656284) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 1499295) (lf 8634040106774604464200) (lf 1499295) (lf 1499295)) (node (lf 14967038111) (lf 828750302701420570) (lf 14967038111) (lf 14967038111)) (lf 3490133)) (node (node (lf 123708011454609) (lf 12885426216) (lf 123708011454609) (lf 123708011454609)) (node (lf 44535120453701) (lf 128657893703776) (lf 44535120453701) (lf 44535120453701)) (node (lf 131407411765419) (lf 1044946174962384928) (lf 131407411765419) (lf 131407411765419)) (lf 83572212170776)))) (node (node (node (node (lf 1335429) (lf 819740903416971292) (lf 1335429) (lf 1335429)) (node (lf 1351717) (lf 14227767336) (lf 1351717) (lf 1351717)) (node (lf 1663051) (lf 747682208390889498) (lf 1663051) (lf 1663051)) (node (lf 132507192090831) (lf 1044949473765752868) (lf 132507192090831) (lf 132507192090831))) (node (node (lf 81000834017453136398098442) (lf 1053952273296474184) (lf 81000834017453136398098442) (lf 81000834017453136398098442)) (node (lf 130303739076749) (lf 7822284278442500816950) (lf 130303739076749) (lf 130303739076749)) (node (lf 53331750395977) (lf 108860778528776) (lf 53331750395977) (lf 53331750395977)) (node (lf 1007675) (lf 1044949475913236548) (lf 1007675) (lf 1007675))) (node (node (lf 1253523) (lf 7822284261949826400280) (lf 1253523) (lf 1253523)) (node (lf 30239992635415) (lf 109964048269376) (lf 30239992635415) (lf 30239992635415)) (node (lf 52232909840411) (lf 6051252714582900473878) (lf 52232909840411) (lf 52232909840411)) (lf 3326251)) (node (node (lf 14832345243) (lf 126454307012636) (lf 14832345243) (lf 14832345243)) (node (lf 15235326147) (lf 9150566957436944203852) (lf 15235326147) (lf 15235326147)) (node (lf 15772475619) (lf 12349292570) (lf 15772475619) (lf 15772475619)) (lf 3539303))) (node (node (node (lf 2483134469) (lf 105562176487464) (lf 2483134469) (lf 2483134469)) (node (lf 819750800901554310) (lf 15435874344) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 8634058123378647646346) (lf 11812167728) (lf 8634058123378647646346) (lf 8634058123378647646346)) (node (lf 202317723713584) (lf 111061815083046) (lf 202317723713584) (lf 202317723713584))) (node (node (lf 1187979) (lf 14362402902) (lf 1187979) (lf 1187979)) (node (lf 16040468655) (lf 9150548930943806783542) (lf 16040468655) (lf 16040468655)) (node (lf 132506252353741) (lf 7231799293808627335180) (lf 132506252353741) (lf 132506252353741)) (node (lf 3211529) (lf 8191291228506517274698) (lf 3211529) (lf 3211529))) (node (node (lf 84022336846697872777953286) (lf 119856968712216) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 136901614297241) (lf 8486466149786613104704) (lf 136901614297241) (lf 136901614297241)) (node (lf 15101305051) (lf 828755799991205910) (lf 15101305051) (lf 15101305051)) (lf 3350935)) (node (node (lf 10671579287) (lf 1008900880973791272) (lf 10671579287) (lf 10671579287)) (node (lf 954875284611965122) (lf 126458065109076) (lf 954875284611965122) (lf 954875284611965122)) (node (lf 131407143526567) (lf 6493992592248802672672) (lf 131407143526567) (lf 131407143526567)) (lf 3359091))) (node (node (node (lf 319495) (lf 963864887317676076) (lf 319495) (lf 319495)) (node (lf 96218878664867) (lf 8043645201829859950636) (lf 96218878664867) (lf 96218878664867)) (node (lf 121510062301325) (lf 76974940848136) (lf 121510062301325) (lf 121510062301325)) (node (lf 974965) (lf 909828291610361904) (lf 974965) (lf 974965))) (node (node (lf 1140957193) (lf 1117024658312331376) (lf 1140957193) (lf 1140957193)) (node (lf 91880723694654925561987088) (lf 8855301948771138011194) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (node (lf 6107619411) (lf 7674566187574735667212) (lf 6107619411) (lf 6107619411)) (lf 3211543)) (node (node (lf 153933775577096) (lf 837755296490520604) (lf 153933775577096) (lf 153933775577096)) (node (lf 12953542815) (lf 136352327729216) (lf 12953542815) (lf 12953542815)) (node (lf 123710025195679) (lf 108861718052886) (lf 123710025195679) (lf 123710025195679)) (lf 3457353)) (node (node (lf 87046201075363972785569808) (lf 981886979388424232) (lf 87046201075363972785569808) (lf 87046201075363972785569808)) (node (lf 118211393167559) (lf 9150639020528540401750) (lf 118211393167559) (lf 118211393167559)) (node (lf 1117024664621465800) (lf 936849888300892192) (lf 1117024664621465800) (lf 1117024664621465800)) (lf 3416479))) (node (node (node (lf 900803497552822404) (lf 981886982677020730) (lf 900803497552822404) (lf 900803497552822404)) (node (lf 26941055131661) (lf 119858310889516) (lf 26941055131661) (lf 26941055131661)) (node (lf 6375989323) (lf 7231862342004387381256) (lf 6375989323) (lf 6375989323)) (node (lf 8121147479) (lf 127556637884486) (lf 8121147479) (lf 8121147479))) (node (node (lf 14026940553) (lf 1080947480969150488) (lf 14026940553) (lf 14026940553)) (node (lf 3959873587) (lf 119859250413626) (lf 3959873587) (lf 3959873587)) (node (lf 14295916741) (lf 12349177868) (lf 14295916741) (lf 14295916741)) (lf 3440925)) (node (node (lf 120407194837147) (lf 9150422815860589019164) (lf 120407194837147) (lf 120407194837147)) (node (lf 21475368992) (lf 8855446071655795523656) (lf 21475368992) (lf 21475368992)) (node (lf 193520556818512) (lf 1044923084815204378) (lf 193520556818512) (lf 193520556818512)) (lf 3490135)) (node (node (lf 8265006124671624773776) (lf 954873077803057192) (lf 8265006124671624773776) (lf 8265006124671624773776)) (node (lf 1477224663142154308) (lf 9150621011627589025888) (lf 1477224663142154308) (lf 1477224663142154308)) (node (lf 1071986469458493610) (lf 15570567200) (lf 1071986469458493610) (lf 1071986469458493610)) (lf 864774700399067160)))) (node (node (node (node (lf 1335431) (lf 954848891969896476) (lf 1335431) (lf 1335431)) (node (lf 11611185315) (lf 1008923970718318632) (lf 11611185315) (lf 11611185315)) (node (lf 99740291233317385788735498) (lf 101165808132128) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 132507192058031) (lf 1044957170347261988) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 112711552868493) (lf 13691347020) (lf 112711552868493) (lf 112711552868493)) (node (lf 1062944631225090188) (lf 9150449851752004452406) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 101553310987325458780586000) (lf 8191291192222633558024) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 1958111) (lf 7674755370644922777670) (lf 1958111) (lf 1958111))) (node (node (lf 1286297) (lf 9150449835259330035736) (lf 1286297) (lf 1286297)) (node (lf 101717107957911) (lf 9150485886046581620800) (lf 101717107957911) (lf 101717107957911)) (node (lf 122610379350219) (lf 7674566193072293806102) (lf 122610379350219) (lf 122610379350219)) (lf 3211569)) (node (node (lf 990879889489084556) (lf 9150620974244193681436) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 14161633475) (lf 131955086458956) (lf 14161633475) (lf 14161633475)) (node (lf 15772442787) (lf 1044942876024799258) (lf 15772442787) (lf 15772442787)) (lf 3457387))) (node (node (node (lf 1122437) (lf 116557292929064) (lf 1122437) (lf 1122437)) (node (lf 8486322024707295297670) (lf 1117019159478976552) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 44535388921869) (lf 1507451) (lf 44535388921869) (lf 44535388921869)) (node (lf 132507192074449) (lf 15570616358) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 1695889) (lf 1117010364661170262) (lf 1695889) (lf 1695889)) (node (lf 1433767) (lf 123157516910646) (lf 1433767) (lf 1433767)) (node (lf 123709085524113) (lf 82472767504396) (lf 123709085524113) (lf 123709085524113)) (node (lf 3178765) (lf 1071984268219891786) (lf 3178765) (lf 3178765))) (node (node (lf 118209782161559) (lf 8855446045267516456984) (lf 118209782161559) (lf 118209782161559)) (node (lf 1116998273120780440) (lf 8265123235300205346880) (lf 1116998273120780440) (lf 1116998273120780440)) (node (lf 15101305045) (lf 96767089967126) (lf 15101305045) (lf 15101305045)) (lf 3473729)) (node (node (lf 14966579351) (lf 1116987273641295912) (lf 14966579351) (lf 14966579351)) (node (lf 954875284410613892) (lf 9150621005030519259220) (lf 954875284410613892) (lf 954875284410613892)) (node (lf 1071984270166999206) (lf 828753601639006240) (lf 1071984270166999206) (lf 1071984270166999206)) (lf 3252619))) (node (node (node (lf 1368199) (lf 837769595577647158) (lf 1368199) (lf 1368199)) (node (lf 129204227498147) (lf 109962706092076) (lf 129204227498147) (lf 129204227498147)) (node (lf 8707854109071898132676) (lf 1044917586049024008) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 974931) (lf 7674737344151785357360) (lf 974931) (lf 974931))) (node (node (lf 2214731785) (lf 8855139800492854706200) (lf 2214731785) (lf 2214731785)) (node (lf 132503030849709) (lf 112162668904506) (lf 132503030849709) (lf 132503030849709)) (node (lf 14295916691) (lf 6272640659568023879692) (lf 14295916691) (lf 14295916691)) (lf 3326231)) (node (node (lf 101715631349911) (lf 10469310492) (lf 101715631349911) (lf 101715631349911)) (node (lf 1581239) (lf 7896125307828606435400) (lf 1581239) (lf 1581239)) (node (lf 15101321423) (lf 1044946174291296278) (lf 15101321423) (lf 15101321423)) (lf 3457357)) (node (node (lf 123705863954585) (lf 1080966172666970152) (lf 123705863954585) (lf 123705863954585)) (node (lf 127008023044291) (lf 128657491050586) (lf 127008023044291) (lf 127008023044291)) (node (lf 13355992209000575549482) (lf 7453367399271520305184) (lf 13355992209000575549482) (lf 13355992209000575549482)) (lf 3539325))) (node (node (node (lf 221195) (lf 1116994971229945914) (lf 221195) (lf 221195)) (node (lf 1351106279510458380) (lf 123156845821996) (lf 1351106279510458380) (lf 1351106279510458380)) (node (lf 14027448523) (lf 828753600028393480) (lf 14027448523) (lf 14027448523)) (node (lf 7986667575) (lf 13960151120) (lf 7986667575) (lf 7986667575))) (node (node (lf 7674638256168252833928) (lf 8633850929201975492632) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 1466515) (lf 9150566947541339553850) (lf 1466515) (lf 1466515)) (node (lf 52232641372183) (lf 7674737324360576057356) (lf 52232641372183) (lf 52232641372183)) (lf 3195173)) (node (node (lf 120409073868947) (lf 8633941003393546321948) (lf 120409073868947) (lf 120409073868947)) (node (lf 12953526449) (lf 131954818023496) (lf 12953526449) (lf 12953526449)) (node (lf 193520556703776) (lf 90170288537626) (lf 193520556703776) (lf 193520556703776)) (lf 3473755)) (node (node (lf 2885984291) (lf 1053952271081603112) (lf 2885984291) (lf 2885984291)) (node (lf 114912455614601) (lf 136354877866086) (lf 114912455614601) (lf 114912455614601)) (node (lf 15906726093) (lf 91270471270436) (lf 15906726093) (lf 15906726093)) (lf 981868290710913048))))) (node (node (node (node (node (lf 286739) (lf 1080947482513244184) (lf 286739) (lf 286739)) (node (lf 15235063971) (lf 1008918473160097832) (lf 15235063971) (lf 15235063971)) (node (lf 128107132035209) (lf 9150666050922397696102) (lf 128107132035209) (lf 128107132035209)) (node (lf 1080994218401956012) (lf 96768029491236) (lf 1080994218401956012) (lf 1080994218401956012))) (node (node (lf 1400971) (lf 12886040640) (lf 1400971) (lf 1400971)) (node (lf 130304007577771) (lf 9150620983040286703660) (lf 130304007577771) (lf 130304007577771)) (node (lf 14966972619) (lf 96766150443016) (lf 14966972619) (lf 14966972619)) (node (lf 25233924212) (lf 15973417070) (lf 25233924212) (lf 25233924212))) (node (node (lf 1466515) (lf 9150404799263056248856) (lf 1466515) (lf 1466515)) (node (lf 12550824083) (lf 131953878499386) (lf 12550824083) (lf 12550824083)) (node (lf 122609976533143) (lf 15570403340) (lf 122609976533143) (lf 122609976533143)) (lf 3309863)) (node (node (lf 8043618172539877081226) (lf 9150503880653881835548) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 1597507) (lf 9150639012831959007304) (lf 1597507) (lf 1597507)) (node (lf 123709958095056) (lf 7453250302382673575962) (lf 123709958095056) (lf 123709958095056)) (lf 3490145))) (node (node (node (lf 1335443) (lf 1080949681536499740) (lf 1335443) (lf 1335443)) (node (lf 56628540153895) (lf 14630469672) (lf 56628540153895) (lf 56628540153895)) (node (lf 129206375243971) (lf 101166210834470) (lf 129206375243971) (lf 129206375243971)) (node (lf 16040943791) (lf 1044931881713664038) (lf 16040943791) (lf 16040943791))) (node (node (lf 7527046280383705464964) (lf 963886877818667092) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 7449485359) (lf 9150485880549023481910) (lf 7449485359) (lf 7449485359)) (node (lf 132505178595533) (lf 1044957168468213768) (lf 132505178595533) (lf 132505178595533)) (node (lf 3350935) (lf 8191291226307494019142) (lf 3350935) (lf 3350935))) (node (node (lf 1745029) (lf 8633977029991542095896) (lf 1745029) (lf 1745029)) (node (lf 100617327796375) (lf 8043735284817523802176) (lf 100617327796375) (lf 100617327796375)) (node (lf 122610245001371) (lf 6272631657866327261206) (lf 122610245001371) (lf 122610245001371)) (lf 3522871)) (node (node (lf 2080595991) (lf 837764092583575592) (lf 2080595991) (lf 2080595991)) (node (lf 97926090784102505085681668) (lf 117661971955796) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 131407277777123) (lf 111061009776666) (lf 131407277777123) (lf 131407277777123)) (lf 3375473))) (node (node (node (lf 13221601413) (lf 1105960) (lf 13221601413) (lf 13221601413)) (node (lf 1333091880732508196) (lf 8043618180232095678508) (lf 1333091880732508196) (lf 1333091880732508196)) (node (lf 130306155323595) (lf 13288562758) (lf 130306155323595) (lf 130306155323595)) (node (lf 132507057660081) (lf 12349423658) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 1433735) (lf 16107233392) (lf 1433735) (lf 1433735)) (node (lf 35737416605737) (lf 136351656640566) (lf 35737416605737) (lf 35737416605737)) (node (lf 8855378520966094717072) (lf 7305604284502109274124) (lf 8855378520966094717072) (lf 8855378520966094717072)) (node (lf 3162383) (lf 130856782774366) (lf 3162383) (lf 3162383))) (node (node (lf 7896026202252887867526) (lf 136349643374616) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 11585104749883086422042) (lf 123158187999296) (lf 11585104749883086422042) (lf 11585104749883086422042)) (node (lf 14832738461) (lf 7305793441184017317910) (lf 14832738461) (lf 14832738461)) (lf 3342661)) (node (node (lf 53328528777241) (lf 1008906378532012072) (lf 53328528777241) (lf 53328528777241)) (node (lf 56630687948871) (lf 9150566962934502342742) (lf 56630687948871) (lf 56630687948871)) (node (lf 132506789404873) (lf 1044928582776078368) (lf 132506789404873) (lf 132506789404873)) (lf 3473785))) (node (node (node (lf 79791760533807327459983364) (lf 981884783385329718) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 6862972516324592599178) (lf 116559775957036) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 8707854109071898083468) (lf 6493974564656153624584) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 1859795) (lf 15570698288) (lf 1859795) (lf 1859795))) (node (node (lf 5436219409) (lf 900803493189976088) (lf 5436219409) (lf 5436219409)) (node (lf 132504104607889) (lf 116560715481146) (lf 132504104607889) (lf 132504104607889)) (node (lf 14698569875) (lf 1044928581433901068) (lf 14698569875) (lf 14698569875)) (lf 3490073)) (node (node (lf 828750302635278472) (lf 100066027552796) (lf 828750302635278472) (lf 828750302635278472)) (node (lf 1532079) (lf 8265105225299742343240) (lf 1532079) (lf 1532079)) (node (lf 14967070927) (lf 15570485270) (lf 14967070927) (lf 14967070927)) (lf 3391829)) (node (node (lf 106113677861009) (lf 963875879145439272) (lf 106113677861009) (lf 106113677861009)) (node (lf 8486466157489772093574) (lf 9150639022727563657306) (lf 8486466157489772093574) (lf 8486466157489772093574)) (node (lf 131407546245291) (lf 108862389141536) (lf 131407546245291) (lf 131407546245291)) (lf 123154362793995)))) (node (node (node (node (lf 1106053) (lf 774704906874748956) (lf 1106053) (lf 1106053)) (node (lf 12013887651) (lf 963886874261880872) (lf 12013887651) (lf 12013887651)) (node (lf 1044945627757707400) (lf 792716005641420822) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 13503521126143398363182) (lf 108862657576996) (lf 13503521126143398363182) (lf 13503521126143398363182))) (node (node (lf 80999653353768227677749252) (lf 13422878792) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 97318390243469) (lf 102266795671606) (lf 97318390243469) (lf 97318390243469)) (node (lf 16040845519) (lf 127555697967112) (lf 16040845519) (lf 16040845519)) (node (lf 16712007864) (lf 111063828348996) (lf 16712007864) (lf 16712007864))) (node (node (lf 14161207443) (lf 9150422813661565763608) (lf 14161207443) (lf 14161207443)) (node (lf 1515685) (lf 9150666026733141884986) (lf 1515685) (lf 1515685)) (node (lf 122060220711062) (lf 84672461881366) (lf 122060220711062) (lf 122060220711062)) (lf 3162411)) (node (node (lf 1279039888305635340) (lf 123155772080156) (lf 1279039888305635340) (lf 1279039888305635340)) (node (lf 13356277955) (lf 8043744298613848326220) (lf 13356277955) (lf 13356277955)) (node (lf 123709823778976) (lf 96767358402586) (lf 123709823778976) (lf 123709823778976)) (lf 3408231))) (node (node (node (lf 872488965) (lf 100064618266664) (lf 872488965) (lf 872488965)) (node (lf 127005338427555) (lf 1053965465221333032) (lf 127005338427555) (lf 127005338427555)) (node (lf 8043708269824413548682) (lf 101166881873968) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 1974385) (lf 127555698212902) (lf 1974385) (lf 1974385))) (node (node (lf 385055) (lf 1117009265149542484) (lf 385055) (lf 385055)) (node (lf 11879702699) (lf 9150539923744552026166) (lf 11879702699) (lf 11879702699)) (node (lf 123709085556937) (lf 6272568601973985820684) (lf 123709085556937) (lf 123709085556937)) (node (lf 3547567) (lf 130855172161606) (lf 3547567) (lf 3547567))) (node (node (lf 47832447000599) (lf 116558433779736) (lf 47832447000599) (lf 47832447000599)) (node (lf 12416639129) (lf 9150539929242110165056) (lf 12416639129) (lf 12416639129)) (node (lf 999920078253801626) (lf 91269531746326) (lf 999920078253801626) (lf 999920078253801626)) (lf 3473723)) (node (node (lf 10805829783) (lf 954857684640038952) (lf 10805829783) (lf 10805829783)) (node (lf 117111747289283) (lf 123159530176596) (lf 117111747289283) (lf 117111747289283)) (node (lf 131407277777063) (lf 15570518042) (lf 131407277777063) (lf 131407277777063)) (lf 3482023))) (node (node (node (lf 1105927) (lf 136348502523944) (lf 1105927) (lf 1105927)) (node (lf 90067113590792198824411146) (lf 9150422824656682041388) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 121510062301381) (lf 1900667) (lf 121510062301381) (lf 121510062301381)) (node (lf 1085498367919390896) (lf 111062083518506) (lf 1085498367919390896) (lf 1085498367919390896))) (node (node (lf 1695919) (lf 1117019160485757030) (lf 1695919) (lf 1695919)) (node (lf 62125695672337) (lf 9150666024534118629430) (lf 62125695672337) (lf 62125695672337)) (node (lf 1728595) (lf 828750301761896460) (lf 1728595) (lf 1728595)) (lf 3293455)) (node (node (lf 18143619768329) (lf 9150666008041444212760) (lf 18143619768329) (lf 18143619768329)) (node (lf 102816283967642) (lf 126456722931776) (lf 102816283967642) (lf 102816283967642)) (node (lf 123710025195735) (lf 1044942875756363798) (lf 123710025195735) (lf 123710025195735)) (lf 3260743)) (node (node (lf 87046200935750735069642768) (lf 1116992771199516712) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (node (lf 113812943986883) (lf 136353804124246) (lf 113812943986883) (lf 113812943986883)) (node (lf 136355549880550) (lf 1044931881311010848) (lf 136355549880550) (lf 136355549880550)) (lf 3219847))) (node (node (node (lf 684626317392527492) (lf 1116992772206690358) (lf 684626317392527492) (lf 684626317392527492)) (node (lf 8633913991695749628042) (lf 117659287601196) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 6376005711) (lf 1044923083607244808) (lf 6376005711) (lf 6376005711)) (node (lf 991349) (lf 13154844740) (lf 991349) (lf 991349))) (node (node (lf 14026940557) (lf 1008889885857480728) (lf 14026940557) (lf 14026940557)) (node (lf 8855301943827497320592) (lf 117660227125306) (lf 8855301943827497320592) (lf 8855301943827497320592)) (node (lf 186924762046546) (lf 882806691430170636) (lf 186924762046546) (lf 186924762046546)) (lf 3277083)) (node (node (lf 85232590831888008332066826) (lf 8264979100320919928860) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 864793395251757214) (lf 119860189937736) (lf 864793395251757214) (lf 864793395251757214)) (node (lf 8265145767599913156766) (lf 7305631313796454940698) (lf 8265145767599913156766) (lf 8265145767599913156766)) (lf 3539285)) (node (node (lf 7084274890716363292816) (lf 1035933474257109032) (lf 7084274890716363292816) (lf 7084274890716363292816)) (node (lf 40136939708425) (lf 131956428636256) (lf 40136939708425) (lf 40136939708425)) (node (lf 129207851638955) (lf 114359947362336) (lf 129207851638955) (lf 129207851638955)) (lf 774702707851493400)))) (node (node (node (node (lf 1597573) (lf 837755301926486044) (lf 1597573) (lf 1597573)) (node (lf 24741763391523) (lf 1053958868151468072) (lf 24741763391523) (lf 24741763391523)) (node (lf 58829979623499) (lf 101165405528090) (lf 58829979623499) (lf 58829979623499)) (node (lf 132507192090799) (lf 122056797306916) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 95117487743109) (lf 1080973870792310856) (lf 95117487743109) (lf 95117487743109)) (node (lf 792728653582860428) (lf 105565330604086) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 62127843418185) (lf 1044943974328483848) (lf 62127843418185) (lf 62127843418185)) (node (lf 25502367860) (lf 122058944790596) (lf 25502367860) (lf 25502367860))) (node (node (lf 1286291) (lf 105563317338136) (lf 1286291) (lf 1286291)) (node (lf 1396180759362289702) (lf 8486403099391829803072) (lf 1396180759362289702) (lf 1396180759362289702)) (node (lf 12765696389844703002698) (lf 6125039690877872898070) (lf 12765696389844703002698) (lf 12765696389844703002698)) (lf 3391789)) (node (node (lf 10805813389) (lf 128653330300956) (lf 10805813389) (lf 10805813389)) (node (lf 13624729795) (lf 9150593979034708475980) (lf 13624729795) (lf 13624729795)) (node (lf 15504007363) (lf 127555698114586) (lf 15504007363) (lf 15504007363)) (lf 3359083))) (node (node (node (lf 4630618117) (lf 109960223064104) (lf 4630618117) (lf 4630618117)) (node (lf 1035923583015338118) (lf 15704342568) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 8634058124478159274122) (lf 127555160940592) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 202317723467824) (lf 114360350015526) (lf 202317723467824) (lf 202317723467824))) (node (node (lf 1187975) (lf 1035945571099918422) (lf 1187975) (lf 1187975)) (node (lf 11745452199) (lf 119858981978166) (lf 11745452199) (lf 11745452199)) (node (lf 123709085556881) (lf 7305586270103599759372) (lf 123709085556881) (lf 123709085556881)) (node (lf 3227913) (lf 122059347443786) (lf 3227913) (lf 3227913))) (node (node (lf 84023517438318590189256710) (lf 8486484142194890063896) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 12953526425) (lf 8634040102376557953088) (lf 12953526425) (lf 12953526425)) (node (lf 14832853205) (lf 93468555034646) (lf 14832853205) (lf 14832853205)) (lf 3375425)) (node (node (lf 1302683) (lf 11543085096) (lf 1302683) (lf 1302683)) (node (lf 7822338331541218279556) (lf 128657088397396) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 127008828350631) (lf 90170691190816) (lf 127008828350631) (lf 127008828350631)) (lf 3391859))) (node (node (node (lf 581639) (lf 963864887586111532) (lf 581639) (lf 581639)) (node (lf 102816082665643) (lf 105564659515436) (lf 102816082665643) (lf 102816082665643)) (node (lf 130306155323533) (lf 5682272789415183171592) (lf 130306155323533) (lf 130306155323533)) (node (lf 958563) (lf 12349472816) (lf 958563) (lf 958563))) (node (node (lf 2214731789) (lf 702645107438092312) (lf 2214731789) (lf 2214731789)) (node (lf 91882494582086001678942224) (lf 9150449853951027707962) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (node (lf 14430150867) (lf 87970325725196) (lf 14430150867) (lf 14430150867)) (lf 3227927)) (node (node (lf 10805780631) (lf 864776894657396764) (lf 10805780631) (lf 10805780631)) (node (lf 1581243) (lf 9150620994035402981440) (lf 1581243) (lf 1581243)) (node (lf 123710025162959) (lf 1044943975268007958) (lf 123710025162959) (lf 123710025162959)) (lf 3195211)) (node (node (lf 106113677910173) (lf 1008908577555300392) (lf 106113677910173) (lf 106113677910173)) (node (lf 127007486189767) (lf 9150666042126304673878) (lf 127007486189767) (lf 127007486189767)) (node (lf 136355549880520) (lf 12349341728) (lf 136355549880520) (lf 136355549880520)) (lf 3441021))) (node (node (node (lf 900803498022609030) (lf 12483387450) (lf 900803498022609030) (lf 900803498022609030)) (node (lf 24741897609229) (lf 8634058105779951190060) (lf 24741897609229) (lf 24741897609229)) (node (lf 7449731147) (lf 90169080578056) (lf 7449731147) (lf 7449731147)) (node (lf 8121147447) (lf 936859785516154954) (lf 8121147447) (lf 8121147447))) (node (node (lf 11879587985) (lf 1116976278524985368) (lf 11879587985) (lf 11879587985)) (node (lf 1499315) (lf 8486484160886587736122) (lf 1499315) (lf 1499315)) (node (lf 14832804037) (lf 127555697999884) (lf 14832804037) (lf 14832804037)) (lf 3211553)) (node (node (lf 102814874558611) (lf 7822284264148849655836) (lf 102814874558611) (lf 102814874558611)) (node (lf 175926222913568) (lf 9150593976835685220424) (lf 175926222913568) (lf 175926222913568)) (node (lf 193520556818464) (lf 8781370839695903424538) (lf 193520556818464) (lf 193520556818464)) (lf 3359067)) (node (node (lf 8265006124671624741008) (lf 963880277192015912) (lf 8265006124671624741008) (lf 8265006124671624741008)) (node (lf 114912455614661) (lf 9150639026026098540640) (lf 114912455614661) (lf 114912455614661)) (node (lf 1062978719843958954) (lf 130852622024736) (lf 1062978719843958954) (lf 1062978719843958954)) (lf 900803497418096664)))) (node (node (node (node (lf 1597575) (lf 963856091224653852) (lf 1597575) (lf 1597575)) (node (lf 11611185285) (lf 14362001448) (lf 11611185285) (lf 11611185285)) (node (lf 113813212455107) (lf 10738376736) (lf 113813212455107) (lf 113813212455107)) (node (lf 16175194319) (lf 7453250308979743342630) (lf 16175194319) (lf 16175194319))) (node (node (lf 112711552835717) (lf 1035940073541779532) (lf 112711552835717) (lf 112711552835717)) (node (lf 1062946280693858444) (lf 7527172402059630149686) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 101553901283135817486237712) (lf 1044949471886704648) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 1949918) (lf 111063962566726) (lf 1949918) (lf 1949918))) (node (node (lf 1253509) (lf 7527172385566955733016) (lf 1253509) (lf 1253509)) (node (lf 12416639143) (lf 112163071557696) (lf 12416639143) (lf 12416639143)) (node (lf 122610379350171) (lf 87970996813846) (lf 122610379350171) (lf 122610379350171)) (lf 3244337)) (node (node (lf 1302559) (lf 8855491083462813499420) (lf 1302559) (lf 1302559)) (node (lf 15235375299) (lf 136353133035596) (lf 15235375299) (lf 15235375299)) (node (lf 1053968771877191842) (lf 7453376403172240179226) (lf 1053968771877191842) (lf 1053968771877191842)) (lf 3539307))) (node (node (node (lf 11074084997) (lf 117656804573224) (lf 11074084997) (lf 11074084997)) (node (lf 26940786663461) (lf 1117021358502264872) (lf 26940786663461) (lf 26940786663461)) (node (lf 42336231399437) (lf 15570763893) (lf 42336231399437) (lf 42336231399437)) (node (lf 132507192074417) (lf 1044957170481479718) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 1302667) (lf 1117012563415990362) (lf 1302667) (lf 1302667)) (node (lf 16040452263) (lf 9150593966940080570422) (lf 16040452263) (lf 16040452263)) (node (lf 132505178546321) (lf 1044917586317459468) (lf 132505178546321) (lf 132505178546321)) (node (lf 3195149) (lf 122059750096976) (lf 3195149) (lf 3195149))) (node (node (lf 118209782145171) (lf 9150593950447406153752) (lf 118209782145171) (lf 118209782145171)) (node (lf 1531963) (lf 119859653066816) (lf 1531963) (lf 1531963)) (node (lf 15101305037) (lf 1044931880639922198) (lf 15101305037) (lf 15101305037)) (lf 3506497)) (node (node (lf 1826975) (lf 864791188308672552) (lf 1826975) (lf 1826975)) (node (lf 954875284611965060) (lf 9150639019429028773972) (lf 954875284611965060) (lf 954875284611965060)) (node (lf 1044962122311188646) (lf 91270202834976) (lf 1044962122311188646) (lf 1044962122311188646)) (lf 3375481))) (node (node (node (lf 1630343) (lf 864791193073483830) (lf 1630343) (lf 1630343)) (node (lf 129205167038635) (lf 8855337969871575646252) (lf 129205167038635) (lf 129205167038635)) (node (lf 8117504253868195217548) (lf 5903651732698609958920) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 1007699) (lf 108863462883376) (lf 1007699) (lf 1007699))) (node (node (lf 3288473609) (lf 9150287705672744402968) (lf 3288473609) (lf 3288473609)) (node (lf 132504104607919) (lf 8633995063081749282874) (lf 132504104607919) (lf 132504104607919)) (node (lf 14698602707) (lf 6494001588452941152268) (lf 14698602707) (lf 14698602707)) (lf 3375385)) (node (node (lf 10805780617) (lf 1053928081825529884) (lf 10805780617) (lf 10805780617)) (node (lf 1581231) (lf 112163608428616) (lf 1581231) (lf 1581231)) (node (lf 15101321375) (lf 114359276273686) (lf 15101321375) (lf 15101321375)) (lf 3178833)) (node (node (lf 123705863938201) (lf 1116994970222805032) (lf 123705863938201) (lf 123705863938201)) (node (lf 127008023109831) (lf 136354072559706) (lf 127008023109831) (lf 127008023109831)) (node (lf 13355992209000575352874) (lf 7674728328156437577760) (lf 13355992209000575352874) (lf 13355992209000575352874)) (lf 3383707))) (node (node (node (lf 352267) (lf 1116994971498381370) (lf 352267) (lf 352267)) (node (lf 1351104630041640972) (lf 9150593961442522431532) (lf 1351104630041640972) (lf 1351104630041640972)) (node (lf 14027448519) (lf 91268592222216) (lf 14027448519) (lf 14027448519)) (node (lf 2039929) (lf 127557308973136) (lf 2039929) (lf 2039929))) (node (node (lf 1204243) (lf 8855211858086892765208) (lf 1204243) (lf 1204243)) (node (lf 12550856883) (lf 123157785346106) (lf 12550856883) (lf 12550856883)) (node (lf 12618104422856248672278) (lf 108861046964236) (lf 12618104422856248672278) (lf 12618104422856248672278)) (lf 3227941)) (node (node (lf 6862900449933387776138) (lf 8855301932278463594524) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 12953526433) (lf 136352864600136) (lf 12953526433) (lf 12953526433)) (node (lf 123710025212113) (lf 91269800181786) (lf 123710025212113) (lf 123710025212113)) (lf 3490139)) (node (node (lf 2886000675) (lf 1080973869248479272) (lf 2886000675) (lf 2886000675)) (node (lf 128106595147913) (lf 131957099724906) (lf 128106595147913) (lf 128106595147913)) (node (lf 15906726061) (lf 1044926384021225508) (lf 15906726061) (lf 15906726061)) (lf 1008889888475185176))))))
set_option maxRecDepth 524288 in
private def p31915 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x3c2211ec05d04793fd61608fc09fe7016c0d7815d028507360e680649f2f06bc02d81571f2d3fc62cd802c9fdf115c77b46ef81d6020c05280a31dc207c21f4c605053105c603e817084a7017c1f4417182e21bbc12947138bfe0a6a377c7130ddd1d6e39a875a9e6700fc7994fed80f6036413c8035011d3fae01483bc9fd308041104fe787b21432773c0871dcd3f9602c803f00e53f8e24585c29fc3171c0394eeb89aa3baa7efc0fb1fbb12040684b8f89fa2e3a352c6a501251ede318849e8e931d2435946a180a2020435087b69fb71ecc3a1874106f53e461548f909f671d2c3abc7cf0ead10ce04484329f570b9406840b381663eac09b4437811210da7cdc05d056203427cac0bd05e11ede2358051071a0fc41e546cb8d9602ca3afc75f093d1b2e36586b700d11b4636880b2894315cc25046c78d8e02ca38dcf9504591c1e38d82d88db71f543db86648da7192417846bb80a2090401880648d471adc38f4007829e037412182a500a21a8c3c087070456001c00186d28d47014435d86db1f65003600680b31f361a8a3a2c7bd0e893f6631f8efe9faf040c7df47538e6a1d4a77ec63f05e11a9635280b28d931b2405944a18166128477e86c69fab3f2c1bd41cd9f7a07327d3c2011f4d3f4e26a854d0a313e2602e8f88849f01fc1274fd18e161f1a7e7c2c706f51cae3ea872a8e271e843894751810603b414787509f9b07ac2c74fcb8f861cea7e4c2b104691a0e3418fc78d2e1f043ea87d28e171ebc385406f8172031403746858cde134c34246ad8d5a1db27c4c2b11f111de63ea87788e6f0b441b947298e521f7c39b47c38f8a1f0a367c6cf01651d9e3ea87669f8b0dcc358c6b10e513f0e1c28f8d81d63e327e0c48301a13efe02d81bb0642050a387c7cd0e1d1c163de87049f7b1be435bc7bd0d6d3ede3ef872880e300f403846bf8f9e1afa774c6650d2e3ba43da4751808a028a388c07f00aa07fc7db82510e071c0c380c7cf0e211a9e0d0818b01660244352c6c70f9a1af216bc0d904f20b5a350c75301661a9c36840058e021c1c35086a50d661d4400280689f7702cc1e586cb0e9b1ef43a64fb98e0e1e043a84fb783fe08b27dac1010d993ece032800102693c2601f8f089f63023c16a8faf8d7e1f3c38e406f807a01ba7d6c08908fa0342366c6cd01651b5e3de86d69f571b5c3de86ca8d9b1b3436c8134800b00141e54f8d8106065c7c64fa980a600c406e814f1f1f01940598f8f0d653e9e15e805d063e08d27d2c7a10ddd3e8e18f83109f43069c09a4f9f8f9a1c027cec05900dd1bae3e786ea8e931f343a44f9b8f9e1b220c1c08503053e6605c82e89f2f040c0a146d3826a019436987cd0d653e4e0438f929e2f022478b47998faa1e627cac70701661a943674f93857209aa0c3c085030d3e460ff822a830f042c0c34f8f8f9a1b1a7c6c04301453e2e02e82bd1f13080411a407580b201d23d6c6350d571aac3d644038082100a7c3c0f305d93e1604281869f070ec4393c54309f11abe35787269f03082c106866c9e8f151c7a34f7f8b921a22342c4ef0eda1a14356c6ad0f913df60e385768e6f1cdc1ba4f7b827a0caa7bcc6730d013dde0b5818c8d531f0c354873b06e53dd6198868c9ee71e1c356873f06e93dc678e802c8d631ac439b4f6f85a22a0a7b6c203008a08827b5c7370e431f7c3904f698ece1f543c14f678a721a6a7b2c12f06311ee63dc86649ec712e43274f618dea1da63e287689ebf04bc0a84f5d81f20e12373c6ad0dcd3d6e0318c5a9eb31dfc3c487308eef1f7c3bb4f578b8a1a227aac5cb0d113d4e354872506313d463b287718fbe1dc27a7cf4d0cd90b7e17382df01a13d3601380290b3d3d2e2a3809b03c606727a4c211057609a27a3c1e1013606727a2c67d025e13fa7a1c2b904cd3d0615b82689e7f1a0479ec575099b1f0c3e287848987130c05e84cc9e7719c426884ec9e73004c01483b69e6f33e413c8e5a840b0814101834e9e6b0d3c0438203057209a2799c05901e601ba798c53f036207c277cc3971df13cbe0448485072e10da38dc7010f9a1c6a796c0b9017a14342b74f2b891606f4283856e9e5302f406681f09e4f1434787407180b203c40af80708db31e8436c4f2587c63c8e2d4866c9e430be41884f1f818603240164f1d840a3c6e103866c9e33017c24283e09e2f121c21b4f15821213a2789c53f08c53c46333850a9e1f06cc2b7416581e201640b2806e9e1b040c0944f0b8a7e119a0fcc0b7018a07d20f9c1f9017207ca784c059080e01ca783c6050d353c162c18f038902132a780c05901e601ca77fc0f707060bc277ec7cd0ebd3bee08a821d00593be60448485085d3bde2c2869a9deb15fc34d4ef388fe017c1fb838f07c5100e02c80f5080601ca778c69706e61f4c3ea87389ddf1814776c5470d353bae34984170a2e1a5c3bb8ee98fbe1f422f3c5e71dcf0aec1354ee58412099a771c27b0e331a5c38c87af0fb13b863028edf8a7e1a6a76ec6290b753b6e25484bd01a13b6633786750d093b5e19a868c9dab044c0c04ed38cce16fc2dd82bf04691a1e33786869da319bc33b868489bb136c26e802c9d9f0b3431b4ecd8d2a0bd41a1423d84120adc11e4ecb8d26153426a8516848f089c12346818cde1a02764c49709362e5a1fac3c307e9) (ReplayFast.packedGroup 6 0x441e026802c849f07f413b824ea20b165c3365103819e02f411b801500e5440624583e6a1cf121487350ff836e0d3415c836ea1fb43142ba42f3852603b405342eb85e602ec17550fb870a40e42c750f989a213ba87bc5410b1143d629e869aa1e714f427c50f189be14b2877c10502fd43b626c8f82a1d7136427c50e98bf61a6a873c39707c50efe07c81f6876b0ed400b83bea1cb1f5c3558636a1c703bc05350e18eda1f6286fc33b0d19437619b868ca1b712ec2c750d98fae1e742f050d784be0d3a86ac7690e59434e29c84290a55434629d90cf82f614b2866c4cd0d01432e3b687c90d0143263b484eea18f1f0434050c58f061e143b3865d8f8613bc32e8680a187136429550c18a6a1a6a85fc53f1fdd3eae16e8faaa17b188430f80d1216e13042c550bb8c42034285ccfcb06e942de0f181d901a142d6160862ca1673edc37850b184be17ca857c6970cb61a02856c2e30c9d42ae1018268831f07240c750a98f861a02853c48109820342852c4890c59428e04084770d8d428604180eb01a1427e29c8530a13b011c052509b886610dc1c88f0aa1331afc3a5474987961d2403450978b2a17c284ac0d9087e00dc049509381b210fc01b86a4a123397c6eec3ef1cb5334e66984411bb9423e159837d0da5423601d80a4a1170ad432084830c594226042855d0aa6034400d8180a10f1584842c4df0a55420e0da810b02fd42063028464a0ff149476a507d82b6050a83dc105035a06440bf507981b600dc2208092a0ef05fc0c181130a553f8635f87011fc141d618583949d6b16747f84ea19d4211bc23c8e9c9d433ad42368ea0a0e716cc33650718c820bc2837c59f0cd941b62a2869aa0d715642c3431d863a41a61cd83990cd9419e1ca83b6a0cb11fc1f150638c3e1a7a830c05f01a1417e17b83108da703ec369505d8916094a82dc3f907c5416602d81bb01a1415e2c181f6a0ab06f40a150538bfa17da828c5fd1dd9413e312869ea09b03cc80a504b8bf6412630985f4a02b00f480a46478c8e1a6a823c0cf0989411607b84c5098e191c77b5043837e0dba820c5430d3540fe300869aa07b180c14e503b86aa034281cc2b3037e3f7a81bc6011dd940d60948107062140ce2ca85f6a063135c7c1502f87120f22816c61501a140ae081814a9feb06ec02d8ff4a0530e541dd41cd805e062c0e65027864a19b2812c5fb0bed408e23f83e08f9b407c3e6502188fe13123e6c0eb0f99407e321869a852b0a5434d501d81de066c22a80a4a0370d147db87d0a03300ac1dc50179e3a08823afc6c70ebd19963998664a02b058c7ce5013871e094a808c2f9069d403e01f8f9ca01b0dbc805c2c10d3d3bee1908efaa0130e241e5500788fe094a802c5ff0531400e0dd90018206050a7ffc7410d2d3ff625d86529ff712340684fef8bfa1a6a7f0c08f000609427dcc38f07713ec635786649f530e3c1dd4f3181f207c2792c6970e820dd21cac395072619b277dcfbf029204341a787df86de0b043eec5590d3d1f6e078815f007a3e723eac7d90f0e15d23e9c2a5047e1ef606c803504f21ef23e7c0f909891f362658fef098d1bbe02181970ddd1f167dc83ca8f7b01ec7d846a580f61a9238dc0550e351a9e06b86a68f73017c79246a188e61a82002c05700091ed60d18fa88f5f047c77d47a58a8e3cc23d1c0591fc1001e0d180068e230aa4388406980a201a2032c05100c9019e02880668bbf1a442ef45e18d2217822eec6910bb9176e34885da8a2f1a4c28b416d80fa05b2115c0550455024e03d809284a301fc128416f80fa05ba1e5c0570795023e03d808e8837020420d43c980ae0f221e6c057079908b602a822c8277014c09d413780a604da09cc053027104d602981348833020420c409180f6024204ac07b012913c633884f089df19c4277441d810210721a1c6950685146e349851a8a331a4c28c43478d2a0d1a1a2c695068913b633884ec8f231f143dc47898f8a1e423b9c7c50ee51c963e287248dc71f1437147438faa1f4a38bc7d50e2d1bce3ea86f28dff1ef437f46c78f9a1b1a3a0c7430e811cce3a187328e1b1d0c38646e98e861ba23c3c7890f0d1dfe3c4877e8eeb1e243ba476d8f121db23cec7af0f391e4e3d787928ebb1ebc3ae47558f5e1d523d0c7df0f691e5e3ef87968f1b1f7c3c647358e6a1e923a3c7350e8d1e063c087a28df71e8437d46fd8f9e1bf234bc7dd0d2d1f663ed86968fa71f4c34b47d18fa21a5a3ebc7d90d2d1eee3eb86968ccb1eec33247b58f6a19920e6c0dd00a207327fcc2b90c260d5c1374f9180aa3e427d0c10100a63e827fbc0e900763e727e4c05d1f913f4e3498fd29e93021c7a44f41810e3d027a1c0871e853c1607c8f04885f022421740ab810602aa053c083014d08d602e8234886302242184435811210d211cc05d047108de02e82368477017411d426f810e09ba133c08704cd09a6043826884d7021c1354ee5810e3b92136c08704d9179e04385e687c7017c1f1414380b6050a0a4c05b0291052e02d814a80ef016403b40a581060292051c083014502a604180a8828f016c0a3414580b60512039c05900e53b560428ed4830302140c0417f810a05fa0c2c08503090f9602f83e487cf017c1f343e180be0f827ebc15b1fad3c661cb8f189e0300fc7804f0981ea)) (q (ReplayFast.packedGroup 6 0x4c606480b71eae1724265400d8d1a0ce402d8d651d7e22dc06280b7001a07dc6f9814f00ba38ec0638c9d0fd5003602f8eab00ba38ec02d8d651d7e0ccc45b868d018e013c19a8c9d0fc620bc09981311dfa1a7c34490710b921004732884b1d2e0a9406f8229078e0f14019800c9dfb017c755833323a63d5c41b83c3109532761218ec50da63992402c7eb100a1fc2644c5431fdd22de02c8ca08667017471d805b00be143c41f868d066622dc344869f018e02dc1218efd1cc922de02d805f0a1e0df441f82431cc90cce344869f00b6017c287868d00b232748cd863d211e172445c8c89107e22dc168822711060ccc43251d3819202dc2658ebea3a3032405b84c51ece473e06480b709961804262488d90be089c41ac845039620d2434c23f1915217e43481cb10bd220644687f7039622028e6c05f00ba18642e04805844e20128e5c44f0d3541c606380b720e11c5638a8c6ea39314ec34d4e058fd620fc097882e9127090c1208e0490c321841138892a38f017402d82f7065547161208c9ea337032405b919a8e370a9438d4005800a08b28e1cf6b06e94706333866b042546fe0fd8745855a08b21d4c4750a2a0e2c21f84190eb21d141d451bd9e3e0f8a8ddc48d07c546e62ca85f8a10f16c48a247159b9e090c6e047119f0208d209dc1a7020204ea384c4e10e030e7c336415782ae0512367c04b08220ee2306c5390842421a169c0e900e50b3e02b85a3059302042ec81ff05921c6c11687110e120b3c39a860c85930b2412887150e021cd436482d30c190b2616582c90d9e18328dbc1cb236b42e434351b38ed21cea8d8c1ed096e162a8d7c0f90b1146460ce81051f093bce24485e9073e10c2192c5590fba457c8c885871f2e0c9426b850909f241cc779479da16e4692398c7310efe14623bec79d0ef946b602e8237004603428d5c6190d3d46a626b866ca00f103c8038412a34f00f403a51a58a82162a8d0c1b12221464e34c9033833a010c0534feb88521192616c0131fd5305e02380aa98230224043903290bb089c7174171a342464c43f886d10ba19dc32a86810cee19bc04380850f821efc39087430d2619843488c2d1822305c18b82a903fe069c0808170a3471a44824887aa34346248c988caa33f18b434f4cb5a33e32ec21d8cb4a33f10f421f8d4a839b06840e6519d871a00328cdc63d0995466601182348fab12643ea519785da0e128cad1130aed464e436868ca2e714fc8b9519189ae44228c7c1eb07094636257858ea09317ec824518b8a8e118a8c4c695230f19bc3a187c10d0d46162ca86230bf1460e8ac8680a3031d9c27751738c0245ca8bfc54b218a15da8bdc083010e0b8c8ba48778d320a6a436c86d10ed3d9604180851ec945b629a916c8f0311dc30786cf8f021b3a8b9c089010612d4231486d867221b4465516d811202142a9852e90db45b44364cc58cde1a0a40bc083010e02140b5808d102e33141398cc2a0fb05ac8b94f658a8207940ce465d8cde1f643dd876d0cb9145e20b85169ea315346b248158112021429b88149af719f47b24d798cfa04bc27f8f5109dd21c64388cc189a613ba438c69521c1205e0418087010a33046bc82751af5205626c85308e5b1a640ce4655817e00840a1917b066e02fc40b907d102a00840a591510d2a1a34415887111820bd40b583450e661cb432a86968e5b205c83e8815017e00840a5868d105621c417a91510e5a23028bec02f00c945ee05f80c106dd45e62d3866ca2ef17fc34d51758c060a6a397c79d0e5d1eb63d687d6a2e7089c6c0516f853603048b7517181060a6c8b7c0b505e1447e88f8680a2db19dc6cac66f0d2a1a0a40ad07d102e04ac6ca8f5310294546044808522a1412604480872091452e34a914aa2d70dcc39d91698f861a1a8b3c7430e451cb6095872ca2cb1cac3914f5385ea19dc18c86810d5e1f2a396c16b068a3d4c39651638eda45863e48ed0a03705ac80d515f8ab216228aec4cb08c5456e044808509be14c28acc6ad09dd205e6ca881720fb008405f811d0285365683e8f971b29455e26990c9a1921eea8aad0e109d9365604180851b2a33d40c58dd6a2a7184c327507d804202fc83e515189be158c299514f856e082411b514d856245128a5c24d0fa23edc1a1420f841e084433651498cda08441a74ecb9d9615343bc91478f0615da8a2c201046d450e7d9841ca28303ec264505b871e416a89fc08108ea1b1a629c0d901c6314a89ec24103f6086a89dc1b7069a05fa89cc1b101a144de29f844d0d3544d673783f31cf944ce24683e6a2630abc141912f8406099a896c029220a1374094500f81e2403a895c3d10059448602d9120a19f137c8675129a2220344042834ea0c3418419e51278cde3f1e7e38ed0a24b0b34778511f8c6a446e35587c6a0c3446c17c911f223606c40fb81ef0a821a341a7808502ee3fcc83051238bf217f4217506186ce156434f85870a1e120c830511f836207dc0f78541010e156434f85871fea447c890c05f0a1d447e0d881f722221564287911d891a1a7a88dc1b106de1f7c05d81f6a233176420d4fa59f4a1b0c048416d834e04040b6511785660dba88ac2b305d1444e3c387d8a223021c15c80d0a21f17f42f9510d857a08d2885c1110696158c7c251098ab2142a059c0530165) (ReplayFast.packedGroup 6 0x47b4263444998f63a5c2bf8e92825b0f040e791d5025a0fbc1f580c9018e02dc02e805b009e007434d91ef1d2e353474c8e311bba160c80f91d901be0a946f084c71d1e068c21c86050bfa115c239826919f24774724412d87de0fc41f5805d00b6013c00f800f1c6e3a4c73e8d5f1cc6163c34d830f01be090c0b091d71c260ee411480310872181422d8d0504f204b48f141cfa3aa0f040e78f3d00be0fac063805b009e007c0078e731aaa3a941f980e11d1631ec187858f1c1e058401891d70d361ffc77f83b90452397c21c91370c0a116c1528e9f19fe11ac8f241cf80be3ab41e0805b00be35548ea91e70b06379c0a780dd00ba38cc7398837039e1aec45b41cf80b6017c6aa85831bce068c0a780dd00ba38cc06480c7018a02dc027801f0d661ae437d81cf03a606241b886d31cbe0a9434e855321123abc6d090a303163a7c67f8449085d47c634d91ef819202dc22887ff098d47b678382eca3bb00bc8ee51eb8afe47a6228869a8fdf0b343f751e780be3aaa45bc30f1c1d0f068ea805f00b222dc1e08c94a3cb09e409686a48783466c02c83eb018e017402d804f003e003c62d8c7f19360fb46488c7b061e31dc0fd858f02c2475c34d87ff1dfe0ee41148c870872116c30280e7054a08fc62a803504f20f04096c7ef025a215263dc01f001e13dc29f83b6916f016464691d5116e31ec8f2471d8dfa1c728f2c0b707d60324263857f00b2407c65151e18c061a6a63dd1d5116e478463d51e3854a07ec13c83c18d4a024c1e086c10e0a08b263dc30f096a10e42c1857f07d6031c05b805f00b60164027801d192a316c6368c771922068c01c8ca30d36476430285fd08ae3264176826918aa11cc6438c7b01ae31c4352471b847e1c6a63dc05d00b20a941518c7aa3c311448ea8ef5116d31c613a827918e1477e00f800f089e13dc1db51dd84ea1a928edc0c7016e0bc28ecc0c9016e190c22384c6a3af007c00783baa3ab20dc46150fd818a02dc02f816103e207dc0c4819706e21f4c67f4845861e21147074f3d80be0174719484584822112112c18b044920de2b888371e7a43f479e919b80b2323287ec059061e31da41bcf3d106e2182640c6670a1921a64348c80918f006c0078eed025120de06480b707d63cf487e84cb0c9220dc006919b00ba016463f8c87047e231a445c8290392222a8cdc3eb019202dc2628543233543f641b8059193541c606480b720e11a9e153807d0d4d41c680f84ca9e7b20dc79e9071106e0fac00680c9016e017487e84cb1c6e0c3c7098241109d474e02e8e37054a090402d8d5f018a02dc0a6814f1bde07c40fb8189032e0dc43de8d04a1fb43f48388837001a0174187884f23a609041228e370c9238928e9cdfd1c26090c3248e06a1fb43f48e5c05f1d5943f61f78e9907d6032405b883721fa3b028cdd1cf0d3543f626291cf23953cf679e8686a0e320dc1f580c9016e017c7398e7d07de13148e791cb1cdd381611488ba993b35040a78dd6919b39c41f78e74918f213c87e883c844b01ec01780910d821af435b86d70d8e01941128134906f381406480c5193a23342b783eb093620dc02f83f31d1641c429c88c70d3541c600f800f0771231e30088c69dfb10a42f84e05993a0fcc41b83eb00be007c0078e8b04520eea64ec8371173016402f8c94911318140508466906f2224006883707d6175a446c37f03ed22261f8886180b2328a42fc7ff0d3520de1f683f100b220dc6484419871a1062426c0c500363bb40c04837803e003c1f583bb07d61ffc06480c5119a08a42b788358a6e1a6a3ffc01f001e18041dc47498c0217ec218400b8016000c3a447f785c60e123f5c12503e104ce099883c8fc74264048457b86721a2a006c33300190f1e1208243078e0e0c703400d8ffe437c0068493018e031405b805f00b207dc2bd87eb106e20d420885cb1be60bc44268dcd0c621a746fb457b90c2031486f80b703ee15ec3ff868d0d12217c3fb8335061e1f8a42fc0c7016e016c2e585c905e2217c19a82431a7a053c6e6485f816e031c178805d0fea201444488068af71ffc86f80c7018a02dc02e805918fe1a34344833903ee31b444085cb0b920bc46438331100a22342bd88348fff437c006868d06720cc406280b703ee0fac02f805d00b6016400f800f1172316c64a8c7f18da0fb464887ff10be04bc1dd81250452207c44181c9116522e602f805d07e222e471987ff8ffe3d5c40248cd80be016465083f11d5522e602f805b07e235540a78de68fff1ffc24d880691130b4471247e3818e02dc12082431c0e1f8c17848618662471a425c88305a222e23f1cf571eaa21822bdc8cd05a22222006c68d06760032098c23f0482321a006c333001a1a342bd805d06621f8c0988e371c7a01743f580c70da63894122882f861e37f2098c7eb018e02dc40282431eae0bc473381311cc51f8e02f805d00b2326c63f880502621a742e0457b818a0ccc05b81f70d1a016419883350af6326c6368835061e0f1c11f8c87211e328a2bdc0c5016e07dc19a857b106a090418783c68af70cd402f805b1a3e0c3c1e38241108a38142bd850d04521e0c267918110790f1e02d8059078b34ac63b814f1b6d0cd602e805b00b231fc697814f1b7d0cce19c868c8453017c02d84d70a1904ce454822710c5))) (q (q (ReplayFast.packedGroup 6 0x14b2900c47d0861438687084f0a3ff0e5c2428430a3fb10240208410a3a307240e2893a8233022426e84f90722046401650cda3a225ea46dc1c911b541ee86685769eb341ec2c443479eb20d1a8fdc0cd02851a0e33a8682a3f30abc1375159a2b21a1a7eac4b301a11df6270802c8cc73f54340465981f2067232bcfab0c9d178633186570cb217843be851a8cc71f4486c87770cc547de3338508a3eb06d40858180a3e703e426551f18e1210da352c0570d4947be07d82f092bf0b444af51ed825e3d6a8f3cf150cd94796016830723c7138c336475f81ce1d7a89ad1351919477e244864ea3bb0f6479e51d9a056059a7ffcfff06ed133626686868ccb164c33250cba19643e23c8c7910f3617828ebc5c30b7a17241f050b9a1723b4286cc69121b147560e487e6a3a70abc17851d1838e245a8e7c04f103142a633a90a8a397082415b826ea3470fec2e185cea33707245ad42cf85460b3a8c8c54123210ea601883a8a21706fc88546a181c21a82115c493045520de2ff8836812700d4049444988923ab27f5c5391fd543de0ef90f69af313446bc51378a7644da3f2c1b90fc922262a388889fb30ad47ec4157835e055a629c0df18a5433e29d90cea27b1a548d142d380760b4a83fc1b920fd4076021901c9e9317ac7a44ee5856e3b92002c5a30009198e331851aa26f05ec2975123891e0aec0685113893215d287ec1e523494316100823484fb1c6413e50a385860e12846c2010471422689185f2a0e318dc88d8686a0c3037c002504586fe41827a0c383109917b607780a88017122415d85ed0c59001600580049e7b137c2b185089bbb158c8784cff81f603dc2c6422b87e208aa64ec0f305e131ee1a782831e690bbe65182ef1d59141e283832a98e303a484648c78406088245cc4d90a5922de0dc90ee916719b41ca88a98b3200b2452c38f2045226e2d691ba911b08247a04883822614a47c2486182163efa42fc5fd0b36109c2f8485585d2180c178484d81ee07bc0fb82e905e221162a091e0906f097c14c47ff808e028a3a2c5a30e891fd626984ec8fdf1e0c2be471b83f61c6a3f3d1130af91f9629381808f9b115480f47b589d219b237fc7870af91b1e2ac850e8d770dec35cc57d0f0e1cfa356c05b1a810f0613c83c10d821bfc89e43c184f2023a1dbc2cd06f508ae74683f31d51089634d864505d9073e31185c2812709e4049413383f608aa096c24d1d99013e02783c1039e0fac02f8059191a39cc8ef83ef1cdd013e1e081cf025a152c89083eb019202dc02f805d0036003c02785350a7e150429e84c702520cec1978225076e46ac09988a9078638ca1dbc12d0a9644840e7804f0a6a14fc29e854107d6007c00783b7003604a419d832f044a0c3c02e805909a213bc3b687c91db2228442783a5192238c41208e0c844b229445888bb10ca226c2698ed1074a1ab4276404f839e1a641f583c1019202dc26291d1109a111422a85470a86113c21c8493025a152c890805b00b21b1c463814d06760cdc027822509fa316c1f78d4c844b22cc452881f1176220c86281c90af9013e02f805d00b601640278c951aaa38cc6f38cff1d3e36840d580dd08ea040411243c1839e04b42a5805f0d721aec36383c111723cf47528de70ae621121e0c54b0d761b1c2a5912100ba016c1e083f11c6e357c18784fd1c26090441f46c7818a02dc0cc816103e11aee00d800f0b1a150429e81610251073e096854b039e1aec35c86c71172161c06280b70782058444646c78d721b1c02f8f3d0a96016c7528e5f1aaa11bc12182a5061e383c2c390fd1bce15cc3f387b48d8f1ae42a5912100ba016c1f88e371abe398c18780b31c26161c8e946bb839e04b41f580c9016e016c02786bb10aa1b1c3e683ef0fca1fbc69e8d4d1ace037c12191ef061e407c77b8d2b098e347c018843908a606948f18cbc8fdf04b43e683eb039e1aec1f787e509fa0fac2a5912123e21ffc6ee47e580ba47c471847cd80be0174719805f00b635540e786bb07d6017c3e691f121211f3609681ab039e1aec36383eb0192031c05b805f009e007415287e5029e379c77b91ef1d5a3a2c80f87cd23b2131c8408cff1d3e17f423a8269212609d472647e58d7604b40e788550d8e152c1f5805f0b121a6c0b0837f0fea1f943218eac8fcb032405b84c70c0a1fbc40346c787d641c441b40b388f2013c0d584fd0fca000606f8243054a1b1c05986b30002019241bc54b2242017402d91cb1cce38f441b8d6690ab1aec02f81cf025a152c890805d00b639cc6a08e2d1cae20de27e87ff848620fa35dc1cf025a152c89083eb0192031c05b805f00b60164007801d190e325462d84fd10c2407c263869b0c0a17f422b885504d231541108c70839f04b402c81cf191a1ae41f580c9016e017c7428649099639cc35c854b22420fac02d805907de350473784fd23de3bdc0b38c9d0ff51ae602f919b1ce60fc473e41cf839e04b2224c3ef1d31073e2a583eb00be1a6c0e78589239e0df48ed86451d5a0bbc1e0c54b2242016c02c8c6d1936316c2b984fd11650bbe1f88ec0839f1a6c06480c7018a02dc0b0838303ee161c82286470c0a0bba096c3eb018e47541e081cf07e20fbc224812d0d723a4c73e858f10be3bfa35cc3eb07e20fbc22491f10192031c05b8e990c92) (ReplayFast.packedGroup 6 0x10140c880fc8ef74ab43008bb70d12172449c84a310b20e8c9158bdc89db2a641b382f908863bb4300854724820d3c79a8369003a009c015820f1e4204947eb84cf09d21a242e483d50c5a44443bd869f01360e8c2a5819d038213b45db4a99823a0be4221854706ca05ec86786b924820d3c1b4801d041e444409284cf013606740e08bb709de1dbc3a086e906ea2cdc54c8f5f12312ed62c9867b0c16169611385a4974f05cc04285471faa38a489449398ade467a35cc567084214ba005c36705f249a408e84431dda18041b2800b0d7205ec0b9893920621a245958a67155a2eac5dc85c9059a08ec5da82eb142a31241138c24927305a449c83b1125e2ab45d58773174d13fe92684fe927324e494d8ffb09463dfc31649398d3e15bc251848b090e24e235cc00b05f2047434884431dda18041b28f351e4204947eb82eb0d722cac4978a67155a2ee450a8ba7025e4a346079284952b2c9454a8f5f122938a604d845e8d733bb430082f905d60d3c446836706ca1a242e483d50c5a2cac5338aad177228545da82cd044e182c71443d58ad60f54287400b86ce0be4934811d0d22110c1b2800b02f605dc0b981430d7245549108859255b4a6c34f84870add48862498fd51002488444251558ce23bb430083a322aa2ccc5379125179921667fd869f0ade122c49c46b982d219c43488689167e21647ea92af255a0e8c1fc850f0a961ae2957cf2f23e215ac28748599002211c442928510b14ab62a38ffb08be1a7c04d854b0ad60034068529b89121c0421b4fd589463f527fdc54708be026c49c805f1ff547b61108f1d172700ac27449398a8e117c7fb840a80170d9c17c926908863bb4300854724820d3c1b4801d041e2e4c00584cf0a8e152c2b3852301a2026c259819d08be07041d184ed927213b2005c69f0a5e3dfc0054b9385f249041a7820f099e3cd479084431fae00ac00e836909d60d9c9348eed0c024a8c34485c917261a7c287914787aa18b25c9c5470a9615ac068877b01360e8c0ce84ed038224e63b391468ef7151c21b9111013612cc22f444386ae110a35cc77b24e5110e49c836505f20474221929b255a1ae40bd90cf24820da40138125234e050c50a8aad125e2d948f68ba68d732dbc49a8a2714ea2e4c24a86b8a55b0494595529b89d619c41da929b12862e6c5408b51146e2dec94283a518894a6e3388691167e05ec920834f2536083a221c443255a04945db52ad8d260474338894315022d449428a36a51303c403b4c498d26299c50a9285125d110e2899267023a24e42218693024a2e2c20b8a67165628544978c49250929861ca83b8888719c43498a6108862c5452e928913f52986349892b163e28249428a6092733d5449c52ab8a9a15da3b9c4d50ee54aa651b928512852cfe3388b3ea54749041a7802725451dce2a687731fa54a9e8348252a54700ac274820e9273181c34d819512712cfe49a8a2714ea4a1459f5233844e389249cc6070d3614ec9338545023a0be41ab9241069e083c12584cf03321a242e4893917162eac5db8417189248ca49cd2a312714a96277876b0ece1aac3c186330eba15d2951c693254124e617592a10d222d045f2893914ee072c1668dcca54319c4864529f857e1c4294ed0f917ad4a6e26784ef0eda4a6634887d8a52f1aac39e5295819a13127e7c2c7048d1d76304875c8d73072c35c8fcea52749f42ba52218ce24882948c0f903ee4a3e06684c8a51b0b3416589e4a5170f4c2dd5289858e4a1a88dd11b0c6d4836906866ca50f19c477852858396487e90f8696a507121c219528189a6456293fc4e10cd941c623e84328feb126416590708f5b0b343d6477b8ef61da43fa527d8f0e1ec293dc4d50a9a3d123d3c2cd0c691e363c687a6a4f30b3416589eaa4ef121c218527587b216ea3aec54b0d3d110e26983a5092a105c27684430eba1daa939c4d30a31433e2b190cea4e30b2c872427b859609ea937cf970a1549b616383729c2736dc70b85731c2545760418089016a030c8ae515589a24552935cec11bea15cc7625269810a008c92052678866488e24392228bbb164c30585dca4cb02f42b752638ae6398a183c305060e00b2930c1f70339497e06780bd05d947ee797843323f6144292ec6930d222f9a5a0c6930d222d02857c7cb215d496e1688a9ca4b3033c2b74fb580a63ed25d0c4171741495e26b84f8a4ab16fc2de9253891a0f82915c6932455494630486348ee71dec3b98f44a49f135c284524d8ee61dea925c043014549260a18510a48f04bc65552458b3219b2921c043247b03b405152278cce48f217fc2ff244e04141a75241869e0ae4134523f8c02410291ec2310b85436612590d8a47714dc26c84f9072248e602583b8a46f0b1c5165235858e3bc2919d0d90b262ed2856c60321591aa63548680a463192c42a8650a45f134c916c4d1178d48a623e9228a457134c8aa5229896a10ca913c2ff069e0d8c0c052178a7e485a912c4bb0ca1488e244869ea443072c3f3521f8e823f3a90ec5290cd9486e06581eea2ab19c48aa5219896a162a90bc4b50b0d48561ec8508a42712c42e3864aa42301140554701873a1c02907c0fb05d1483626784ee84ff1c6413f520b808a0292904c1c91e49481e07780a4a40b0e7c2cf51df88fa477a901c4e702fa)) (q (ReplayFast.packedGroup 6 0x3541e0474581021e02366c0530d9911860dd8efa88bf118434c845e845b168c3e2874480070194001822ca61700fc7b850e18ce24382984c2e105b60342983c53d0b1d4be629a92f89e73012c79c8128a60b07147b05303a03e1a2288dd11b0d014c061688ef0a3031f741b0835f0906034407d8384a18f460433a90c69f8306c4160858701f23f0297fc1ed25f54bf634a8742a177187c85d4f6189a613bc7b08f76a5f70d841af80d0a5f3154c2c552f789061a7a2bbc1c90aed4bd614f829d05b609ba979c04100e94bc62f98ee50b854986042808324c14bbe041808908c94bb604280890a614bae2248ca2a5d304fc64046eda546478a09dc16d09fa1bb436b813aa5cf03a405352e588fa131230ec6110c3a09ba7f0c64922691b267f086c8a5c7386465182411c794b8614e829f05ba09ba96fc2011ef54b660ce811725b1441617b9104a5bb153c87852db8c2217ca96cc08500594b1e0428087069d498605a80bf24c1380604492c699cb33947218ceb04ee381a672ce0104e609e46724e0199b209d470052d7823a07da96ac0b501820ba20bcc17924694b4e26f866ca59b033c96652d1855e099a967c30f1d094a5605c9294a4c7498c6e64f9981963e62966c0bd05d1042e0da810b02854b2e262864ea59306dc7c24fdb978e3f6c5ea4e359c6a32641218e60a58f0e440164ea185c60a7a23ac4751d414b16171829925870ae413752c1873a10ba95fc05b0376043c3be814aa57b0cac0dd8144a577323472b82431c594ae67bd92b7857a08da95ac48b07c5001e6fa8ca31cce359c0038e3ca5670bdc33652b1a0ca46ec328522d8a76139c0bc922d24d349dc298522d8a7649a4296843102f23c7a59bcb37245a2eb2957c1750a5937ee951866c98fb4a943364c73871e4a92449cc7d18e6224c6fd52ad8656043c33652a9822e00b2952c2fb05fa00b2951c3012545321626f926898fb31f464252a3860600b294cc48109894a5e15f823685930ab4164400180aa000263ec245047e31f28c5cc8f1cb2090c7174e238142462a1fac49707e93216711889319094a260a08510a50f041c084866ca50702f406681f6a4e7151c84052698a7614aa926d0370d3614ec217410d821a1432915c495245548de04c819ca16f42dc0688099232148d6273852ca4570e94749503b81320a6a1a9c353207544de007801f00b2017c1de840aa1a3434489b922189ca10c28fdc00f003e016402f83bd081d475e15782ec9e27122c208441f9e26426c20f8f16a2c30f442084b138a1a4154284491196262a4c0978910a2b310448fe8f9ca2ab175c7424851809e214287bc17b0a61386e228858e9c23380470885d91c3542f62c3858f0aba42da822c38f07c912b625684c122513fee25d84109fb7105c5c84bc589a613445e24fc7825e35027dfc3d9081d3d7e1b191289e6f156459f45198a320c42714c691224d2cc626984d1166131262ac91aa83c715640f14c338aa64342612c6070d352f9631c87dc975707942a0858e974f3cdc70641e38a821a3487b858903c641125a0c5410d352cfe2a090bd0d3d2cde26984d517512a6625b84a501a12a561d1840e950719bc3414a7da50647ea53bc2df070929d633688a98b2e22a2533d2450059290e02683b9145300ac110400b824a002a3cfc5c70f3d177e27091048017002c2ef8357145a29f45f68691168e19bc91a45df86ae002c51485df06ca290c76887c10ece299c6608a7494cf433c87c8a6e8bbf002c514866f14ce2d4453b85df023a4aa253bca7706ca1db48b08ac294ef433c87c8bca94cf0d94337869125321db43dd8fc714ce330455b4a67a19e42a45584a29976e1a4433783651f8e2ab2005c00b17760d5c0058a8518021a443388b551de20b1c51d49ff8c3246ac32690390c9523ee34387c90dce0542446c65f22b121662b5869e8fcf12fc32847b18cea432a28cc11d067913fe26a84ff0a31002e1ab800b0fce002c53e8b4717da48dc3d847e7824a2eba3d8c691250d1e7e1ec85c08f3701247f446ff8a8a495a371c4990fcd15d68a4924080170d5c08e800a88873f6c31b400b824a002a0b9c2cd1d9e003694b8372801700340b984431dda18042ba867100161bfc371477ba50a27fa37fc6930d222f92371c94515064a1451c400b8aea19c42218eed0c020bac0b9800b0dc644944db8a5d11f6018c16881cb190e4a246e646e38d261a445148a77059630d22efc6930d222f722bac4431dda18045dc84431dda18040b982eb1756299c62482cd186513b63d881cb0dfd05ce00584431dda180417c8b2b16820d9c1b284ed02ee05cc0a18169010a2d4c34485d10bbe1a7c2a58b15093615d43c1877924e62cfa2efc5470d3a4a6c2d685a70c52143c33684e9099e007c1ca80d101364a94249845e89db002c2218eed0c020be49519241069e3cd408b802b111a083c1088f211f7e1a242e884ed0d3a226c28744ed8d3e105628085c2801b049400590cf0d12110c2a3817b0d723bb4300836505f22a64920834f06d2174400e802b0496223410782112222475c267809b0c121a740ce852f038210542ef879b0f3e1b8c3b4874109de0dd454a400b8016110c776860106ca0be408e836724d22a64276817702e6050c17581250ef61a242e483d5255e18b434f854b001a3f540688ba70136) (q (ReplayFast.packedGroup 6 0x484a9cfc5ff182146e6044808723714e7633485baa7373edc76651758106021c8ba519d88e646729ccc0c1017e05c41b75231818202d49185011810e021480852e78b2a4b9a9cbc4df0a654e563488742a6b700a4272909f26b614aa2a8c28505660d3c0db80d0884310842a8852aa727097c41b9391853a4e3e07680a4a71b158c34f538b9e4201249be53899e660e123cac6a305b11abe35787949f9707942c44f799f963de2229c45321391f8e06d83c9087a1f8a9c3c56b20c54e16260938281d303bc0748410a70707a42c753818b7a170c1ec85d6a6ff17fc2ca85f2a6fb097c13282208b4b19ec2d2537b8c4617ca9bcc099053d4dde0df856ea6eb0b449b9c6951de104360868b12a6e31d9c87c536f863e170a9b6c53321061442105c2bd1f1608d41058310a6d30af43885367873a148c21b5363a50e00b29b0c6930e854c8684f88b70a554c362d6869ea46b158c8cc4f818cda170c7c09234a5cf188c2dd5019802a406291ac2bd064608d290ec0430155475e7e48f89235f0bec18846ed8dda00b28ccc6230d3d37fe2478487212d348631185bc98f3137c96048699a4221a463c4d219a42090c1208e089a4337fc1228e268353069c0d081a91a4131ae06f80e301ce31aa38ec1a7034231620fec0df054607f40188273048a0b5438e821aa25b0c2c1a74d7d815e09146be4fc5a0721a7a7adc6750a9a3cfa01dc03b25cd298e21f827714c50a1e14382ea9a6f14f462ec04b09f1145e26a851692c748741a748118b2a44b2407c10524691d1e30890968e1f10941d0400588f6001237dc2bb04dd1bde33d86c3844e4c3235ec47f07cd17867e28ecc849f382c72c823f1c5d074e34885e083a346bc2c341bd8ce21d0a0cfd19901a102be018936680cf0494033408f848634ba033c747037a019c3de81d306e215c437b827126c6035c01a808f0d7a1b0c38786fb03a2067c05781a103464da4877833f049e0d3469b46f78e8e06f403387bd0dee4d8a3decc8d029e350237bc6f70a7a07042c4858f264210043a381d3038214f42c78589037a019c37b87bd04ee03ec86d8d67029e475c64147bd901e204481c46f79eb6019c0de81c10a7a163c0e9874706e215c445286f726c2415413c87bd12c609142008c5ca6c307047f6c30f07091bde06b8747037a019c0e983710ae2068c0a781d10dee32327adc1c10e8e06f4033853d0b1e16240e993611eb51bde37b830f0d7e3fb482a5363861e41529b0c3eb264312049b24f5b914a070406b83710ae20e1418790551fda1ef436186fb03a2068c7ad5055a64231da3dec0d71fda1ef436180af0df60742452cd3d029e321a0eacf81046d019e87a80670382075237cc0250771075629e85890b1e12049b2838508a2012c9b1406786e215c40e980d703aa1be435b81c10a7a163c3a383eb0802019c65141bd8a7a07042c481d301ae1d1c1b88571037a075437c86b7114a040c0ad832d20a9229629e858f0b12120434d838508a24d841f5840100ce323a0dec1c10b12040c0de814d11494c1e107826683a70d5c0e94fbd841e3d0a6bec6a305a9074e29e81c10b12062445b93071f7a0fac06b8747031612049b283710ae20e147eb93691a1e068c0e986f90d6e35f4630536b8d3a170a6bec02f061e35f29b4cc61029e343a6becc611b1e35f49b3c24500c94d9634d845126c13ef608d81210a7a1d1c7de53618c8e457e07d84c69f7b07042c4818b06e215c48af93611f794d8e83a83b8a6c316240df88a4a2bf06fc0c4835721dd22968af814487ef0fdc452535f871a11cc1e54067805e019a7dec0d718c2343c01781a3029e3ef40e9535d81720334263410f821e052a983c1c1260d4d560099354868b0bd41a2535b837205fa9acc1bd02914d5e4968b91025e2aaa9aac02907711d1e0e0853d0807100c2c746c58e8e1b1215bc5ff1681082610482b704694d4e862803f01763e729a8c0f305620bc29a7c0f103ed1216242839704a54d363018298a69710a484f53498a6a154c296534782b64d0a9a2c2bf04754d0e0dd8148a6830b0c31b518183d615648c0858ca67f04f40b3533d8c3216ea99dc46b093d4ce608a802ca5bf14f425d8586a5730cbc17b92df25714cde333852d0a620e7c93b5335890e10ba8efc66b0a1518568ef86150be14cce271850ca66316e420746f1865a417a0c7c2f5031e1bc47db8344a5730cbc95c4c858ac63212830c2a520c14cbe0d6817ea65b180430282ea8f6f039c3db46cb80a21b2a995cf81047120b60438083052e20b27eec0f500b206fc7ee5329810e0adc06843c988e60e341e4532784d6099c10885f0a64b184c32653238c2617ca45cc53711714c860a78d2aa63f037c034531d80be016c68f84fd1bcd4c6e2ca90b0a63334f427e8e5ea62f017c02d850f10c908b623d81fb045921e634a869110f13f4e0b58fd2a62b47840054fbd9f7a019a989c6db0e460c6a74ac3ef1d294c4602f805b09be158c288530f8ce63312986c2f5062d4b7630182e30c994b6e052829ea4e7171c8e650b18bfe42c284dc4330c0248a484d518d8b724a5a23ac54b08e944b62fd92daa1ef028493950eb8a7e463235cc53b21ed036629c86b8812703640494feb8bfa3faa77dc53525b905e629d81788f8b14dc87541578206055a192c53d06491e06015912c8783) (ReplayFast.packedGroup 6 0x4ca2750c6031d413bf629f91b09a6f14dc86141ad832e3bf20c8c19103591d1e2fd8746836b135c69b4187836a061a229c0ef08a51e060128780a347468c2eb524d80b24c2a916c60325890c0e18192aca15f180c97047498e924932430c66f215d11864308460a39b004c91649ffa39a27fa08cc54502310b3e23d82ce859301541644f7180923dc2022c28f00894fb629f858e8fa731fc63b8c550fa6321a9dfd3bf27da3a2a784c53d0b0d25f66468f091cf9236e46d81c7039625f246dc8db123113362668f7c8d77072435d54578a863c1aa2ac5630a6e3cf48ff90c2a62b14ec98a54538c0641b290aceef001523ee09788faa28f4854284835f228d51460f08384a89f159c831544d87b2102a809c41320261042a25c2310425512617a8d7a9daf40ac76b94478206051287dc54121f551162eb82eea8870e8c278524f87b2493a7e5c5411f954d069a08384a883120c701501b85ea406a90cc53f24314fb69f68ea4a87f1364a1ec049202d50ee2a9869ea87307442638586a86f06ec1949000a86b047c99c54338ad21a7aa18c0d10e33159c82745658aca1fa2140c08d0e320a02990c623212e17e42ff8ee49fd719c45b24caf8b2a16641374af988524c8427381290096010c7f5408b81162be4657526fa4de1622a17c0f703ed50b62868103162550ae79e938d27861f12a14c2650425509e19581d5857a0752a12c2bd0475508e2e88688a16705ac0e28f7721660d12a10c4f30d35507e2a588b8a83b05ac1a24fff8d2a3ffa7b5cf6b062d4ae695c905ea697072422150d38bbe00b236dc69505ea1b6a3c4c2d113551b162b184df21a50e9e3d587890b49024601b83a70d8a0242711ce230cce4d2a812ceb52049506e0a78c54a83316bc9a254178aba503e314869ea257142c284813f225531ce02f8c72a23305fc0c281b90a5534ce23b91189a4f32d46a44c75a81e2822045c08b15f2349c13c8d32806b00bc01a803718e9505683483e0a82700540138128a8230af4821521b8176486aa07ca15074a27eaa06c123022e22a2a05c04b205102a607580a8a8130cdc18854078376501615e836ea8070fec810519d81024672a00c0bb06dd4ffe05a80bf03e91df6084877ca7fb11fc28746af8d861abc2d24a6785ee441453352078c0620d27d2c105030137a6021920699ab37a421f8cd4835b04140d681809dfb03ac052c043014933761138cdc9b7741a41f246b1819e0ad4157908886ef3b3435883768aab15543f44db58bfa3bf26d9c02b04ce09b415d885e98cf10a48254c658b8a27fa631cc6318ca319c1208dba98cb091411f8c6498c736d463182431b6505be01b80d703163e940b751938c06464a9fdc027002608828e2c03f00e938fe2ff825f053938e624c86329c3b0e7c21a4e158c023b7a653cca71b7238742b98e14994f38e465382411b8215cc71f4ca798de15cc6534e39a38a38e2816c1c521713f4630182e30ca509263408fd10491185e30b902ca7f319f486553f78b2a005c00a85c3046a08240679088a7eb012437853f3838a3c929f8c32f20bd3dee17b832f1ef500360068634a51307a42c64ce78cb6461a66dc56d251109d613a8ced19b609cc67353ef83723e129f6d3bf07e632529f5c6030c0a131a9c2d3b5270a03429f1c05d27c54fa607d8f028f7b1ef46eb427f811a09fa89cc60b0c6539162ff825f0bed388e21490529c13181471141078622041c021819b014a150c0944e03858244e2022c0ed008a029c7768750971f14545c7427584ea391413b8e0884eb09e413a8e02a2330e2c88c53e788be181479784678a72119a9f2c0bb04694f8e1009106a76f131c9f18f068d970abc365510380e6440c9db500988da0fb480453c3871e4f0a9f1c4c70a7e132a89fc5ff053d06960d2913ea7c316dc33653df8b6a19b29eec5eb0cd9489e1fd902286030c049139244a7b7168c1e5531f84864c7a817c3ed205d4f66107826e815f037c05743cd8dba1d4c1e653d789fa0f32365c28305d9038607086caa7ab1234129414b8376052a9e9c38d07954f4683483e2a79f005c929475f8c621d7a164c4770591128623784a0a79b0ffc2d8910307c54f2e02c80f301a1441e1ca9106a79306c442653c7880e01da9b3c48726cd4f1607382ad04860fc400253c387f2226a8c9c60123254f0606890bb20c6120432753bfa77e32441f88e92a77f0fb41f78c9a8d931a4436453bd86224abe02481289a53091470c4cada766061257ccaf904ee09cc6584af9995a09d469441418282142a3f4c53b255d1b26349869515f101e603c82ab0bb211dc3f486c8a77712348c685b90056094a9dcc5c30ba54ede00b83e2a76b15748314761809a0ef220dc43b267617643b0875708354cee21d933a9c17382c7178241191d4ece0db834e83bb07742c6495b83ba162246bc8d712b6072c0e3895692b727ac0e2895a91af23bc47281c911ad0446088817ea76303d403b53af87e20fb464953ad81e601da0efc54103be436a720c24d1c8121ee34a869110f54cf6333933ca75712642be53a9849a4e9e16685e0998709340448083010e02140468ce31986105c0b5887a90eb1a4c34a8874a07b020c043903c8033205400c8083004a00840088023025214ec96c53a58d2649842a288af274719c48ab53a18106021c38952138c02))))) (q (q (q (ReplayFast.packedGroup 6 0x15ce43b92c4893b0e2403c43a1a4fe1bb204ac053049213f475f8dad1d8e025473242499d4a36847578e5f012b01f43af4045812a05641008045256d01e602b847b1f75011602282012926092404a803f00b204743ed807907fa0f4c99c80850106022422f8113197e348ca468d1080f352447f48085010e020c04491b904e235ac65f8d231aba34e403c8d10808b524c1248045012a01b401f8059057e43143ed85b908120afc7f483a106ba47ba1d0c40909060e841b680d0874309c40428087010602246888d4f1a7e32fc6ab8d5d1a721a740d4805708e60a8c8494045812a01b412483a107fa080495b862f007e01642d0933d0c323fa415e8f8b06ca0db47c086031f5a04743ed8caf21de19340228d391a2235ac65f8d231aae357415581a101ae015c3a243a184920254a498201007e0164204918d0ca245341e98fe9267242b491842498402092495b432789aa2c9a17fc0290fc9092604a9099080e524c1f5820100b216841938f8b0fb6092417f8d5f1aaa35342378cb72012356c3a6843b0ec612740728d1e85ff15cc6af42499f160c9c100803f012a0cbc09087db023a08cc7f485af0b56172403687a32132101ca4982150446018402c86a705fe020c1478289286a32d49bf86a50742133c1ae82491a7a327444e895f133d092644e8c9d1a3e07245e48bf7049228ba64ecb3316aa431c595489d9a6a35142ec8d5a85ff080401f9493012a101c84c806d0b5616bc7f483271f1608cc3ed827100b23274148828b0c0a32dc089889d05ee045408e8cb905fe4b246b281bf01a211a46b48d3d054e343a64ec201012a3e2c02c8c9d196f02243529434993b3e2c01f809504663fa42d7806d0f46425c1ae8365193a32ae8e5829a8d4f0bdc08e806d07d616340df866d20fe1a9c360c35d19391a9e13886a7010e020c43b858e8d4f15c408e85a100b250d406883870d4a11a49f68c7102261b0468e8d631a76354c6a58d0d1976015c01b86a68d831b0406d80e519551b06360849d0ec61d341e58e5f1a8e32dc84a8d509a1f347c6aa8d3d1a9a356c6878cbd0342015c84945738ae6347a65cc66d1967139c6594cb58efa3f9a659c4e500590c9e0ac8095812a4d4c193803f1f3a02ec8a280b50402016408190d328cd1a961ce9104849319d412440959f4e0252089ccb51a4e352465c4095812a4d4c17b803f1f3a02ec8a280b500b2044c08288a8822700fc7ce9353017202d4100866d02264d8c27283651f09025601f8f9d0176451407a9493012a16bc2dc8408812b52549a9803f1f3a02ec8a285a101ea034c7fb949307d601647f4827105ee1a941c391050f020e740c48cb3012a32d46938d498882356204ac0951abe3a8c360c6c10e9a0f2c6aa46a5807e3e7405d914501ea034c05e80b51fee3ccc807820126c616ac2ca8d4f1ac234fc65f8d231a2235ac6ab8d49006e068423882a70d49352621c8cb5086235242208cb8a92b00fc7ce80bb228a02d410085b707a64d8aa49c405259d35ce09581a3035206ac6b95491840216ec2cb94349c9f01fc0408e4e9d4711b4238846b1d45523e52089bd059a27c29e9c47327a61d3c36c8fa11b5d4f4e9e98eb8a91b062c40d548b834611b436681011b5d519e0ac810300de05129e6d1ef019e1062891c53509be1a342a794670a1506ce2c781b30b0d440e27a8f149f833f042c4509da0ba102a645c4592139317e216830684a3033421741ff83fe0aa41284051829e014262bcc8b0c62327a38ec71d18be068c62b4d778bfe167412e85f29a2735dc69281a11a2535de0d381a31aed1c4e12f8712a1330ffc9e685b10056440c05d8236a05f40bc7c7d09920f1215e041829710ad0d2e0439122822306dc1a5811080a3037c02882a708f63e3a06ac0d50009522605c80cd09954ad61c281e71c0534c695a8f1080ab014c02a8d30a90f4f94039536380b200f49b1548598ea39c2a41c0410779520626f850aa8ff1734742547d811a32fa3afc4710ebd51ee0dd8142a8f319b40849106a8ef0bdc33684f52051106607d84ca879310647d983c88fff14fc25a865308c603b43ff54758cd216f23ffc4630ffe11726ffcdff0add51ce12e8212a8e350542e14f6b9ed60dd27b0c1c71ec145a60e4872982d61ca28b2c34522ca1bda394c72906893ebe1c7911d07c50b5e24c86368127024c7d782d69eef171c4ff45778a9615da37ac1c71eee45a437a546f8c46425aa36c0f11fc94a8e951802d0b3a46a237cc0110df151ae2c985a4a8d306c480641418ab6050295ad2b51901519e2c4815d035e517a398c16b09a61cc41a254659df24b0428654639b1e18c46d8517d81aa45f203cc18b0342035c03c546189ae43caa2fc1d103de16229e3c0f5278d51767be891ca8b70bc414b545982223d3c0bf496f839607144b7493d89be158c6ee90830a15246e0db900c91bb24f448d81c911b9466e5fc919b13455106779852aa80f184c9c653d78cd64f6288ec56b22394d6e3119088a233446429853218b2a4c829a6c0f9288148568289214a65311e49eb5323884a4d6a82bc1b320ad1ede23887b68c2b17ec30a51cd804e473220cc47308314c2e25e9288a05f11b481752e18c0a3d9a194c329280d3db61448f6ca58b00fc7f444218a6a1082690c5951a414ab6171934ca36317ec99150c380ba) (ReplayFast.packedGroup 6 0x2d54337808121922c42040ce991d5a0fb4760407f88be01fc3648081012b4a845dd40818cde43245dc8d67058a3ab4760948b1be901fe5c78d3c80f300248e2807902c639ca03cc03f001201cc05d914500b2471405a8201290e52442d5947700f201840b1897c80f300248e282d300f2058c67a4079801200fc8e28073017645142d0807902c639ba03cd0090e961afc7f4827120f1011600481592389002601f820100b20faca498045027605340368249080e426400482a1228a43142d085c70b5616bc1898fe9023a0c3403f847b00f2020c147828918e21ebc21c86a5016202b404084691cbe0a8c72640818e9e1d3436c87631f42518c24f407980b200fc100813b0492426400482a1228a43142d585af023a0c34022847b07d6053403684070b8e01fc7f4827106261684a49807901023abc74d8d091f1e11a2040c2ab054e02047d086dd0ea611a472f86cb1c9902066c786cb1b1101fe76182ab054e39443658e6280f304ec00482a1228a43141008059196d00267c58201256e09242e3841b010204ec100803f04924adc08e811502423fa42d785ab0b423e2c1898323080e1f6c004854b21320114095850f03560534a4983eb00b23e042b9847b01ae1ebc1c3807918e210e404a81390daa1b743ab8753265201fc74e861d1d1234cc72540798b5e168418981ab029a0fac35380e3079a01fc06d807881c711d47f482710b4206ac0a6805307d6187409a833f020213f409b40d7804a020c27488770a5d0206100803f04924adc7f485af0b56171c7c58323057a00242a59099080e04ec03680591eda1b2c145857306c612447af407f80fe039c1fe407f88de06ac02986d71b46363c6b78d850c6201fc250400984024adc124813b007e080402c85ab023a0c3423d80e308720afc1f59493008a1f6c09d814d0492101c84c85a10b56080408e830d18e2035c238849d03461b04072800906263e2a004c0530dae01ec36886cd0ea600241e58d9f087a331a03dc07b0102332236bc07d1f691b061008249061a16ac2b9449d893a334c2b9c0890cda0e749b1449d887a10ec66840d78872035c6ef8df10cda148c66a40d79a0a068c06b8e9300f610e421f849d1d4e3a7433685238a46121c96042bf81c610e412484070276524c15f85af023a31c47618e9b0882342215fc13b02c608042b940e38492101c09d81630402038c7c582bf0c3a4a5c740461d8b5e3b0a15fc0e3057e092484c813b02c61f6c022803f040201641e68573a52e3a1a1e6c313029a04ac1f582010b4216ac2d7811d061a32dc23d8ea31a2639a40738ebb0102014c36886cd0ea604049af8da286c717c465542bf849245347c482b10b8e1b02071c249213204ec3ed8045292600fc02c82bf0b8e16ac07183cd06c63e2420dc35d26a10d8e18683eb04023e2c08e85a1029a0c4c65b847b06c6106c234d35f20123a3a20dc4691b3e36641c5841a88f702140db8cb91f49106e2388d8f1b0a367c6cc863101ce106a234c47100a601f40d381010ebe1b341fec0e51b950f36100803f049204ec7f485ab0c120164104828b196e17c451743638e9e1d3436c87631f421edc6c740e3840200fc12482bf061a04ec08e81151fd209c42d585c70b42182484c840700da05343ed804529260fac02c80e3010e1b2c104828b1eda4d8c1898cb70be20e1c89d91cb06c6430c234833f07961d3c36c8fa11b510cfe4af8e88826b366c6c68ccb21263692071c5a10c1208049bf80e3010a32e4656818081c73afc6d481a700a601f4080833f1c963a246f2866d26ce3a7423b8d330eb21d6c36b86d1026a038c1898f891cb90cfe23d8e931ca219b41c4936707963acc3a587571a6504de1e68136857f080495b424984024adc09d9493040200fc02c8115023a3fa41248603057e02fc065802d218a0f4ca4883630812190430e84b1067d0afe01f8fe90492180c10094930276047408a806d00b20afc01683d3081212ac25890c31f360cfe638829a857f00fc7f4813b0492180c2d0814d008a0fac042808901824e7c86283130c32192c1fe88c5057e3ac49e98ebc857f02240438e530bb23ae2124c24906ba09249a8813b0402524c119803f1fd2047408a816300da1f6c02c836506da32dc0bf82bf010e020c2b98e7b1b2e39c46ed8cf72102062c21f881a857f22a401680d107a63b72124c03f0276080408a8059046a030415f88a9251600b20b6cdcf19da062c6c8413b861e4d4c01f8f9d0176451407a80d3017a02d4189806f1fee3ccc3ed80450256524c1f5820100c2016459390990b5616bc3f28fe9061a32e47c09363073a0e1c3c0818902760d9485b413b84e216bc2d585a10ade04ec14586a712fa395c0b68eab1d8e3a5c318899e82db06ac74382491ce504ee22f829b0be2472c19f834d1ae62e3c09d80810dd605b476182491d491bae74d8e8b04930a9c03c413b9d3e3adc09d8da682db014c21d816d26be3abc153824882db1d2c3a686eb0ec605b43db8db0971f397c72d8e651cc2398c6c7843b171d2c9e01f8f9d01ea524ca4a8408945f0d948e5499fa0121d2c3a686bf0ec641e499d8d0292bf014c72e8cfd1d3a37941538477113b068c849460f88e20a9c318860e8fcb1434640866b07411d1616382d115151bb63388bba8d4f01fc03d808119c5036e06d80e519ad)) (q (ReplayFast.packedGroup 6 0xf1c8f084bb0c0643d424f43c7854612ec23a82a30976017c02c801f001e007434d8e1521d208841e685c70c8a167c155913708160c2c27a866c85470004151832d238e0a8a18ac691230d0a8e4358001062a0cdc40083c7054622d21e5c05d00b601641878c63114a0f2c82a447986fa00021e3c3150002017402d8059078d023e02d8059011e316a1e3c12f18b634bc18783c6862b127423d82a308f2201c76887bf0f8e1aac33b866f0626017c02e805b0ff6128427587f909a230f46a08e2d1ce60c5440284fd0f423a0c2c8936a89d7000429e858f09264d02250c00100ba01641c092ba88f711e4000805b00b2006c00787bd08f6079409482291169127623c800100b6016400d800f10121ef40f281291c0a11ee09786ac88f3000402d805903d6059a19ac35d000106ae2a4869a8167006c007814d0251013e29a90e88003000418788470166000406380c500b206ac63b83cb009e321a0d5c1ab108e02cc00080c7018a090c24e804f9e82013a0d5c479108e02cc06380c500ba0cd46fe884d07963892027c1ab009e11ec06391db0da6436c09d849f8a7e44da0d5c88508f2230c0e580c5016602dc0fb884700b206aa027c479108e02cc02780c5016e016424f81f7110206ae6368335035609046db449f88f602cc06380c50036003c24f84a123b61b4c422884d0b1e14f409444a1908e02cc02c84a1093e11e40278885018a02dc64382d1112e21140f78819038a31b2250c00109420c3c24e44a1908e000402e83cb048620ba047c05d00b6023c69e449f908e22140008851058e02dc06382e900b20c3c643849d908e017470382411c4911ee4238001018e02dc02e805908f60ba424f447b818e02cc24e8847018a213423d81ab00ba01646dc8c6f0482370223dc88508f2072c46181c508f6180c5a083cd239d127623d860308f2211c027888500ba016424e8ffd0ca63bdc38a81c51682206224fc30f10d1127623c88470166221406280b700ba016446181f703961c5223dc05d00b2211c06380b705e206ac43444798166200223ac53f0a7a44da234c60b0f4d106e7cf86b3263d0ff60978d1e879b017c02c8ffa8797017402c8245047e31fa1c3c5cf10d102ce000832f01660cfe027888e83f31a4c3dd40b3816606ae18780008167031c05980b705e206ac435805d00b207e4337867f0cee1a043e08121107a4e544348387115507e60d5800102420cec45640b3910a04740d58121103a21ac05988ad0cee017402c883d067e230c0fc81c918c60b0c3314387851e173a1b1c4c9226d0afe0508605053d06ae08e82bf10d63b443e5874103560dcc44241ab857e06ac435888506c60e1c46193f900be016c1e586c7107d0f2e02f805b0d8e212a1b1c80b05a2209a15fc1ab10d6000415f833b06c6031c05b805d109e0bc4919436391a62214168884e857f06ac00082bf0676233a15fc671057e17248ed88d3109e22141688c3526010afe275805f00b21044207849307460afc25791fa857f000446184f106761d9c44587ee835702cc1e5836310d606ac1e582be867f385419f42bf80be016476887c10ece0f342e3889f09620afa1e6c05f00b2510c20743cb835621ac41183cb110a01741e684bb0962230c0fc883903920c8a1e6c05f00b20afe20583a3057d0f2e05988c8835713ac21c833f118621ac00081ab06760f2c1e68387119d0f362e391fa8797017c02c8829104a0afc2e38a94870f22140e490b886c749cc467433f897644da0d5c86b00020cec21c84eb00be017402c91370976230c0fc830f0356103c1d182bf1116213c191c2271b7d0afe8b184f0835712ec0fc88c300ba016432481ab18c6211a0d5c8850392208a059c33b00030c8c400805900b6059c05981210002471c43181c121722212059c0010d1a048445640018d1a232419180b30002230c3d882a30ff502ce00088c3238e1ec402c805b02ce22140e083750e761f0c34090b901ca156498b4001a38e15c415f80010356039419f811d0646221402f805d00b601640fc8d191ba636f463480b30cc506ae02f805b22fe143a000c2bf0f6215c44428323018a02dc02f805d00b601643f081f70fe234646e98dbd18d219dc768907b0f9611e40d5874100020de215fc7b1110a0c8c0e081c906c60afc3f88ed10f821d9c1918cc126221ff21b1c7fb023a207a19fc0e520f50c8e162868d1192070444290b9018a02dc0a681f705460c8c8e380e510ca432c4314323829a031405b82c5024a07ba162c05b00b21ef215fc05b00b2059a155c05d00b2224a151c55922410a3e02f805d049316540e7422b848a31fa09dc53d21b504e60f09236826f05ec09a90d718be1ae209ac66b196609941a740e58cea19dc43240d78d32035a056c0ad193e3a5475440e38cd219ac2df929f2739036e2eb85be81af17c42fb82bb260d02c615c93d6815b08ac9d78c9680ff2ed43c6863480f34a1c27a8f70808b3ebc2864009807e08040048073290e471402280b500b20bdc8349434808b080401f8009290e01cc05d914500f216bc2da8045015a0d9403f40ad807e0024100835d290d01fe01f807300b202d417b8cb9238a1a7405c811d0cda3b5426e84cf065e0b4c345861925ce1bec94d86a728f21b2402c803f00e602d417b83a1238a053418980f501a63c04a3682d300fe) (ReplayFast.packedGroup 6 0x128600093b5214e195a24fc2b9264e0aac7de42c5a0960b148d8447b8c32165423d8746893b089c71e447b9df20aac7c04477855619b223ac00106c24bec9849450883b2d947f5841c88e33b44551441d96de014c8ab43cb804e2e4a19fd2e71a423be499042aba582148c82741199df23e02089c5591f821f72072d30f16f103260e4811280a71a441558119163203245b980e5067e014c98a898503920dd439f8787079615dc34f43cb81ca1a4408c80c916e60d94552833f00a6513c1558b190cc2196c34e861917020f2c4c281c91ed6089c4fe43cba06e4342064c0010d22046444a833f0aa614d4064438d9ed213ba11ec53501cd088e3488693071a4d7c23991428233046419f80e50d221a4c1118539076a0f2c2b1851d06ca312c622838b00a6184c3a3904b18a2440411e8477188e30a420e8fb327b50f2e02983638c261a7a111d0e900a5046619f853709b20aac07281210232154c619836928bd04660008363067e14dc40a84d901ca13e40258391060e088c0bd91490231088e19f812106c60aac34881f31842088c214923a86c7048419f8537102a136415580e50d2234dc35c85310aa607cc0be8c2105f2049c11183178cda0a9e0008eb48447236c5b9410f8a6e039e000855322da03267e0943a80a703941b48365067e0aac17c836300a6032458e80e70676043c26f8479271a042c9ee834e821f24440a48c1281cf014c15580c90d1a2c72064c67f0556014c072836515260d8c330865b13c21a043df8721062e088c11383cb162d014e1b180e505f20da41b2833f0556032423a85a10c46165498d943b1b6a19b417584c309be043c4308c13186a3144626874100a6183c23882a701ce18c41ba87351132068c3684475819203941b38365047619fc2ea8c2b13f62a8c1138b7881930d8c07283650cc2196c0648aa71712280416883730e761c9418b8223044e2e0c1e5c5d71a4103265be833f06c6039414783650cc2196c346833b0796240c473891f05a20dcc39d873d0e4a1aac18b82d7044e03248cc892487970cfc072828f06ca0f2c16883730e761cf439286ab08ea11ec5509251287511ee19f86610cb60c5c18c8d7b044e04ac23c8b6716d6154c8cc44798ac6520223ac2d106e61cf4355873b0e4a03941b2833f0cc2196c16b81cb153e3dac6bd822716ba48d45b043cd838a06321e5c001067e0394147901105f227cc1e582c3059a26ac41b90d7043e08740be8ff119710f2e072836513820cfc330865b06e61cec39e87250d560c646bd82d7025627dc4fc84df22110e26311931a86c703941b2833f05561a443308b19154a2e141b18389170e50ec9c68b7316da27f416883730e761cf439286ab1af60b5c4938b6306764b841758c3087131a441558b1913fa196c16886a886c71a445c282ab1632182434889fd05a200320fac1f523b10cfe3498b6e866b0724114c229076d0b162cd933485570d5c07242a38bf64c9202dc53500b50a3e2fe8f66845b49f471c42298e7a1aac3d341138afa49f476740e58d2a2b6206acf730af903262a98920818f0ebc39340c587024f2205bc4fd205d02ce00081232551023e07b91d2801f08c42de40018002003c19c868d001d017e15680d480bb0e24116405b8aa6162202cc4d12541003e423800f067d00762eb8868801f0074063800f0166016c02c85370ffa1a4c5414059818e016c059800f0546230c76c87c10ece19d400e80c9016e017c02c87f91e760e8c205840f09263cfc7ad854b0ffa1a7c29c805c80b702cc00782a311860cd40638ed90f921e1c3e08767003a0394062805b21f2218a02dc05b025e350423c808e818b230c06280b70a8a14dc0f88821038e4c747be40e59db21f243c387bf0ee2153426a8f7d1e8a1ec4409854510c502ce00784fb066a031c00e82a311860324062805b101221bc09780b3117e15bc7a840b3901214dc29d80b2801f003c45d80c710120a8c4618229262222b445f80e510520f347b0887c81cb003c151833510de00742a380e50ed61d943b386ab0e421e0c0899273119e19ec00083570d8621f2089c8a11186006c46940e5801e22ec11488ad2622330445f400f866a031c00784750fe1003e00e82a311860004072800f0a8a08a4458881f06ae1bd4439400f803a003c02d805903320f2c3de401ba2261d7471c400f818e006c007812881cb031c00e82a3018a02dc29d80e503e20f2a072c0c5016e016c02c853b03e21ef2063c001066e016402d84a102cd017631e84c8803b007406381210546031405b805b00b220043f587bc803f04bc089401d80ba00742e780c704520a3c000832d06ae21e446480e51989007602e80c70546007c00e85c70d3643a431c859f04520324062869f0ade1364185866c80bb031c15180c9016e017c02e8059081e10441d884c90556191c43442ab801e0074112d1e10441031e05b82a3018a0b1423d81f100020cdc15180b70192003c00e80c70d3608848f08224818f0a8c05b80010192017402c82ab1c16031c171869b044b18141b140c7818e02dc112447b858a006c00781290002016c02c833702cd0f361ab8000858b0004162837f09410b1608e8335079a0b1440484758cee00041ab8d950fe50b1616283cb88f20f2a1e6c86f10c60f343d88864879b4c449408866878f43a400542a38546))) (q (q (ReplayFast.packedGroup 6 0x22668b386f6912f1a2434f863d1e11225629e91e08a370b9c7b144d5849a361a1a3c41709aa05ac1a3851a878f514c1e34891891650521e3c545078d1c4e2af895a8dd746ac0df8dfe893f105c7654471893e0b12029c05306662dfc337847100a7014c58a4443a7060342029c05302420392029cb7d0e26224407281f31306248c5b881c500a627ec16886eb08861ce424c874316be306c2a18f0705d5224627d88510e262df44c1892301ca0c9429e88910aaa157c76b855d038a2da402983671eea034455189fb025e0b4437584430e72124c3a1858f01ee303a445c5cd1be921464288b149103135c40f485189f61a3419d84fb1eea220427d86890e260394428942b1115220644084fa911f19ac879488181ca22043898f7511172b644c1892316de42cc55148858a6e24f2440c53d09b24d242a98f5890fb06fc92c836e90f302f406681ee887f15ac06843c989fa0f2221ec43f10f210f421d8cee90f339ac2208cf0887f33cc73b843f1cd921ce1ae93990fe121be2b5940e90d732142f2938c90cf1e3427848658dfe135c7d7942c90c722946e6485195b22c545b88aa316d2248c423c1cb23865122389c12501c91b8e3118ee68bc309342f046c38cce19aca3846c1817e032c06681b703621b0c3ce84570e591556423869e826b4e1c3f840e581ca0d5c09a44f18a82155209ac13516c913ae0468cd6826b2c5427584f1026a1b049c380e506d240fc29c901106ce034437192151fd6014c5b889fb130629740e4921e8dc712e4300901105f21d6c04e864f053e1c4c94d821f2052117a360c4f109d604d40729215207e14e409bcb7116d2260c5b781c91ee64aaa09ac4f109d61b8c3608b71026a260c0e48feb00a63c9209ac9fb270e03947f58053023a433c4918b6f026a4a1452e413596be03941b4901106ce03447f58603026e1d6c04c881316f60a6c5bc84170b264362000c001026901e60008078869700041a547e580021f92427c0011971212e0008cb2908f00047e043a180020e8241fc001196d20f600092b490730004951482f80023dc2414c0012699209e0009434904b000487d4823800240923bec0010ef91e76000879c90430004454481f800229d240ec0012819206e000912a9033000463e481380023192405c00114cd202600093848c2f000430b48078002441a402c0011c05200600093c08aa300042a847fd800237ea3fdc00123c91fe60008fc4833f00040cf47f380024c223f8c00125f51fbe00092fe8fd700048c047e180024ce23dbc00121751ebe0008e008f4f000496c435380020d4a3d0c001167d1e6600092a48f1b000454c44ad800212b23c4c001216d1e160008fd48f03000453b430780020c1a3bdc00111651dae00091a08ec700043c0475f800244423aec00122511d6e0008faa8eb3000485047578002429a3a9c00120711d3e0008fde85bf000416f474d80021eba068c00101a11b760008eda805b000401644dd800213722edc0011da5169630189fe89e32c5407284eb09e21d344c190df1c2a27ec4918b5f038a1b745b487dd18920d9489186090c262de45518b6f16f6164c20b85a50bb61e643c746dda1f21dbc3748151025e1b723a6c3670a821a2480f90110aa913c62788b148e7b00043a646cd8c26097c162869e89e313ac0728b7f0e7a260c36684f112451d362ac87dd06d242ec260928889e32dfc0728feb00a613c43a5c00105f24e1c2ac836706d212b494491288d9b07141b286cc8e7b2dfc27580e500022244029836915063cdc5b447358f0e4eaa275c4eb16291c560e483b68deb0b4416b41138002044a375c1c506f511de2cd927e826f0004091901105f217fc12f90d7026e05dc15384770bed13ae5be8feb00a613ac77846e396fe03947f580530f761f0c76886dd86ca2a8a354c2a721611a0e95590a90f09195e0e486e28aab000485e44f18d062da2073d1ff08621444014814281cb039c19980e4883b154c9a492210a5d039e073841d1fd6014c58a8983047a48245b840e781ca0ccc073841d0a763fac27891e100a62c545b88a5d13f64a1435444f1800214eca27855322da013c59f900b09e206dc2aa879d0cae14bc27292008da3000430086132092319c36886d9286609647d58f6328611b6630086130852319c15c93268d833fac02986c116d11b5e78c85c28dab14ec87440e5883a2b6407280e68da3000406780bd019a50c2072c05316fe1b445b4856323560392368c6751b291b3685c8aa289e300041b68b3e81cf13ec19984f109f610747f580e70d9a2c6c5ba92e10da11b3658a8ad91fd61b3420e92e109e11b4652f868d0da20cec49446d180a61dea366c053224a1e249b940e789e2039c20e432186424d0a278c4f10d970ccc27d46c7a0ee14ba361c001019a4d743ce44f1883a3fac2788b148d831eec3b490f88d7f154c2c3447180a61eec3e1835d08e11ab6000941725f513c65af8b7d00a61d0c3c187d70d5613c45b88499275647540e589830d53047449144f196fa50ec30484f08d4f1e0c3d4801a81cf14e4073468b8c023d9a331c2271ed519867d886f68caf51a490c461d8cd20bec7a191b08c1f0cbc95c45b58b2a4bc22c8c5fd26f515f60b58cc121aa0d122bbcfe9257915ce2ae90fc8ae31814050829c89f7014c8c38b7e89e318d4275c2d113f5) (ReplayFast.packedGroup 6 0x2ffc51b926d15012ffe18a8d271a6619dc34087cb0e8228dc39b8bfe9a670c544228d27236e2fb2693c31516a1348e83985109a3b07146344d138596395a687c12f136129c61638a709a1b0f745894a538596294a047c2bf011e15c2684c29d23f20a7a682c1f311ae375a681cb61043a02ca5c5cb8b09322eba67ec53523c133de46c8dda99e7265c816894293c327840944cf18a82044a677c11301862e4a671cde90c9d335608683d10f3110fe2b6843e99a74ec41f78c8e99a34d1c6b34ccb89ba096c8e04c6992fe072c4c848d991b247448668b46971345b46344b1989762e2228dc6010a351aa680886a890e70d5c4394857810e215a0a0c1411631003e2cc800e87270e4c8814cc98a724c8a376c0f920ad01f601491cc80f701f403d43498cde1bb2058c34901611abe33d86ae878300bc1e04af98a722be2663c057233932fe17b93bc8aa3020c2a84cbb8bfe4e4a4c7c0df1af90016156800492f7090c83048d992f623640e5898e87db39c473a83ed1cfd32e60259034996f165c2cc8712996b15643ef81bb23bd13ee29c84df0ac613ec6ee498392fa10c406690ef130532ce32d9186822319ac0889348995b0e54655c04b0779327e3649186993b049c5304c9789ae2c4a606c6290fe12c961d690f2927b208449e4aeba2b6137c40f4adf98e6207a525c4d90aa6246c9a4475d86d20d9c3ae4327864e2c9232dc6950cb6197c348918315d50eb61d6871292e71a543488a4b181a25cc0468ade98fb136c3894c6f8ad61fc2599c1e50a8204140ce46db89a21b6c3e04b2b966643e4595470f8b2e0f4c1d584e50e1d075e05c81d698d3154ca0b869f0c561e72633c02b0732176a632c3d909be21bc6ee85630a7214449cb814318bf00a42184c4582ce2e3c0a549c58cee271261ecac30cee30ae61e8cc4983726bc1db89e4982707ac8754c0f8d2201625e4c4a9097a1fc25e2c48125ed2e4e85a87dc971f040c0b34b898abe3c225c0c2f9170102de6ec8dd5199e37446e980b71a311c46335871128e92e162b6869e812f087c04b829e9707104420983d3077927e630189f925592e063ad82832765225e17c88968f034e1c09a80b903c21e025becfa51e69276e34a869113b52dee16f86508acb15942b1900c96f32b046624b7595663312248c3cf09212b0633b867315812dce3f78780956719cc5594b718052005c0944b6f836e43ba5b6cadd15de145c57a4b6b87b22da626b942c96cf159426f817924912d9601484e116252d8e3be942c821b19ac0864b618622048c3cc4b5f837e06ec2874b5d86222cfe9fd92ae919f0d7c490865106fa0b7c10588ce8bdb0f5c2b7403b8bda00ea559c6750cee2aca593c54f0dad2a8629a8aa0963b27e414c4b1b85f61c4a58cc55b0dad2c5e7908121067905d696481750aa6403258acc7301c52c462ac8ad99dfa1fc2072c2f501c90fde32583f70b810d5619b835506a62a9e0f3878094971a543488a4a954b154ca1d8535109642942954aa390f21632550c6670aa65104a1d4a9fa7aa417434f4a998c4a10ba11bd14f046d2a56943812895272f14277495792ae27440b589e89507187c3254a77863e084a533ca671de64e3253ac5590b15299e2b190848ea7137427c42b18b121d4c2c74237846e0ac414c4a5f8176033c26449f3887a27ca517d1411eba13220a0c4d7028127f605e901293f712348ac49f9a4160a6a414d2dd10523f42253c4b9094e03424f0cf4d250d00ee60b803b08252706004840e935700ac00b8220933f07ac86d48a98d2a22a24c2c4d70a21260e45c848712f9075e0eb853b02ea40ca2b2c4df0ac925f626c853712bf4464082853092b7511c195493d89ba19b2494c4e12905249e1b6836b12412496a10866c9247136433647fd89ba1ff2490c4ab097e0342297c3d309d24f8200ac015043e010c85744e789ca139c218932f0a5d1d8e00b8762923f0bbc00f457f8d3215fc3254713824e1c4a488c11f0441240e3018097043e0a72473c5b90a1d236e33385b70a21193634c864c91a7199c28285be919f186c1eb85c0919311fca0a48c59fd20c0a461c6dd082522fea0b836b088522ee082818483d307a440248b5a0d2103a389c11b0059110e38986dd088522ce2a084f10b12157c36e48b19096202a456d0690b7d22ae348920891531a44582430386064af2452c2f7065e225e3a6831090cb138440f4851820a04a2412cca325c634a47e48e668d530be409190d702ee1aa236bc4d70a7a49ba366c4b527d91b2e87884df09f515d621685f089f7042c28543c7841216f21a3c1e51eca20947e5410f8dae425a072c24d068d007e365801e80a7083c136401f89f63dd4072805310a213ec00f810f078e14dc8f090df024e48fc0f980ab14ba2c544c18b7116be04de0e484ea803f13ec86f885109f6014c07286cd003e4e1c7ab868909ae219417c83691f4a15d423b87b92859007e428805301ca007c1e38136803f214427d83690292014c072923f20220be436683670a7a225c3ab90e9024a163c9338fa50152490480c8aa312462da400f8b5e8d9b214427d805301ca47847ab85430d9a22949c3868909ae0be43368f4d162641a43dc48a580a603948f0853d28a604de09b8b1488e3184c2fd847090fb21f48d548a182d6459244fc6130d3e06fc1b782b90589)) (q (ReplayFast.packedGroup 6 0x2cfa402c643059119fe40280330306087c30183330ba61a6c33f90ad0b4e2a52414d0290f4b4efc00f467f9dee03e479487a509890b2677b8f30805f18bc31e901f204619fc18a802f18da321c62d8c83194a32640d182c8900b060c0198795861e0c343fb8b5c8d6f378c6ce8cfb039a324a32ec42b0a650d466d2801e80670cdc0198e8485b345ec4144071888a4b92019c33700e200ca0abc80518fd019622783b480670cdc0c190dd00661bc4188866b023e01941c281e726d202c495d92ad014633940a5c9bd13621ec44d74065866e00cc378831105fa052c479403380660d5c5b740338092060c86e8157066e0e140f3835105b228a47c692bb061a3cd44ed803313ea19745004033866e05341b89135257618bc31e8794805f42441528065005e00ca16cc30d022a012419b838503ce45ec10e82d90e9a174c30d85971b0e170a1a8c2011f160af495b835104de16bc11090ad0c060a6c3e689f882af0cdc47d81570d6d23ee19b88f38702059a402ce3107e638da351d01f0cff111490043159b3231fa16cc60322f60b8c3b5880505362c743e690ac80cb037c12182d90d4601920c1c1830cfe469a0c1c31506e219fc6d486f12826369c6518e850306209447989cb144233440a788fa9b5b012c54a4da9a59e369e19985d68cff0b542eb831506e219fc0c14a2994520eea6d2ce9919464bac1f986bd1d81368e1c782ee9b431af48118597002e2a526cfc3f320463b02598c2f92482012c4284315862a2cc26cdc30b2419366671883ef1c65364e05d80cb03e11c7e19b80708e0b404417c884e8d6f0d7462242d5866e3a12001c0df054a0b5438f86b70e0a000a6c8d34305ee31926c6c2210056081c92a4d8987c24efa4adc35b05ee256a039c5ad277d01c601e807100e603cc1c24d87a0d23c7ca0a4d858186303434f848b1f0117666418ca50bb2326267cc3e7277d00ce0198cf89afb0e0c9b284810b1111262248c8e9af70cb4808886c9aaf23dc51289cf1ae604bc6ab4d73944a0f0c51e4cb1811a32c2654c607247a117a62bcc57195135bea0a8d6b8916161a6b4ce7f191e0fcc7384d65861650526b1c0cf017a3ca48cb4d5da20244cc34f4b31966235726b0c12f1449352e5e78d4b128d357e5d4812f155d35761998d49065a4d0c2eb8d5b928e35446b34d59941a105c5154d51979e352e0978ac69a930ccc8aa4b87970e39ba598cb31066e463c1ae8d4901e6047c0394c15849a29b25d1c99b16122b1c3988bde9663437419b8acd1cfa2fc4601849b003d2b365e286ae8f2b3a1c6468e571c5a33d415680df0f2a45f2357c41923e60e1231bc5c31f023e2433583108af34a4c31b44ff8b26182c357418d89160f84664856e83072d44598818d09fe0c946a583331342063427f8d51065a25345fb81c71fae2fdc6049031174612644d084d7159a28fca2a850d0a162f9c1ec854b0ada30141ab932b0af2060c1138b0d0f0605ac60a92fc871b0f64287850d0a96133c1c68f7c9aa30d740c684ff2062352c19988d11aa206d4a3090f519aa0eb4303821d0621354627f8d4b031a0ccc6a883612001354e07c84c89aa330248188ba317ee126426b89a106ae51541ea850b161a22dc5f38a2f02d6364a632c31100923c325eac3d9021a143418884e3255d1e2e1ea87ee89ff0d7427f46df8b6e0caa27fcd4b06662efc0c68acd0dbe1e2a0c6cd4b066625345ea835d159a04bc4d08c65177e0634468835d0a7a2b3433e823d0aaa2f9c1ab854b09fe05ac586418d9a960ccc4a689a117aa0d745668c65031a2efa632c12f11a243e46bc876f0a961ba40a881c1038e2fdc5e4858c856b0ad43164bd1a82e2b265e487ef0b1d1e2e4d08357161a0d7c5b7857d17ce158c9c690a5272d1b7e56689a106ae2c341b08b6f0afa31945f3418d929a26845fb8bd5038e04bc0a886e10dbe1ba437987710f16063493d8f7d02d2507c5f3494992922b240978bd09a9743746004b3196a2351c5984d49866e07ac6224d47a1ba0cdc8aa4b87991a0fbc7394b3196a20ccc4a68b87147e018c2eb91a71945223e4478310874f0e9c71c48b99bda17646fc46ef87621bbc7708b30901314fc1b6917306d6202225ac36d0a6a0d942a9943b0d8e1224218841d005205fa20fc4b5083e485a298c4d911720e442984d01857e15c415793d8966b19cc33a8b34887710ec2208d0095032a0465ac31515851596867856497bb3e3405184b70b1d2f2e1638c34976f22a46624bb1810645ba540ce290cee1a043e08a810242449c33792fd160a2ec45db869317b92ede80887670a6a2edc87c811317952ec67148a8119e632d409089971762449a61ec15b08f12ec65408c3d02c222345d881c9184135163018f76996b38a45a84b5f810e020c14e474b8ab21d2c05f81dd09762d7a3a5c5590e9640325afd3b51892156439e900d196a4f445af4d3ba57e143a69cd03d0eb64de40684b31895e14fc87585871f1a057c2a98b3108bd0e7e03e884b0d72213c1cf802c9a6f04443364b319e5e102a193cb31064d34d63248de9053d34ce182825b1a4f0d3c9d98fa499e7047454048b989b249a445c46ef8a7a43b47c183b1095e136c78481b30b1e1bbc78b845e95030c5456183151502250a5ffc049118d2a06540831519e6349a540c3150cee1a043e587411a4e) (q (ReplayFast.packedGroup 6 0x19ac9b48e850c724ee21c8c02f020e223c026c033072200bc0838515009a14f45218bdd083d1456083835d1f160e44017853d024243cc33384db0d1a43d428a925506a1145631c85d3203e170c4e5858e883f180441a841e872300cc0178391009a088418684f51e350e460178391020d11268088170872343cc26d86670d1a0d742eb8f8b24aa0f94224801e84571d447e14107805e048408386f106223c849a1866b05f605c4389822b247e14541c8838f09ee25f400f869b0d1e0bbc32385db07091a3e31c8645070a3ca4793869e8a2b3a14115802f003e48fc09082c9226908ae017810706220bec3788f2102e21c4c115838f075e0ccc00f84c3288908ae083802f062219ac39384c30455076e2eb816f9d32328c1f98ec0820f0fdc017923f0066290c347802f00660d4409381068203318462d8c9918aa324465081db0e3a31b428a810102dd1a3e1fb802f247e00cc4d5868f009a0ee2347c68d0ba600cc017812107ee1f1409382210d1e0e147948f0f23551a3e322869b09e63c72164c6430c924a5416483848bb73ca43e743f78d1a4552083cfe91b1900ce0198a29020e17442bd947e816302c41c24107805e00cc0938a290622041c34c860507ed02c60d680b1052d0fde33586f1066613e42eb86f91629041e18882fb1e424bd408380b10531041e093812105c24e3c0838f06806700bc1fb889500661744347947e87ef0874017812107ee0b8c30187f70362364c79481f10eb203e414d8ff90c9d0fde019821d005e17441a89045003e0bbc261860508c900ce019802f043a087c044811b061a24f2019c21f043a00bc090803307ee45ec30187f709ba0b6487a81b10c06364c79481f10eb203e414d864f016245e21fbc21f043a00bc1fb85db0c0a1be49aa84dd061a1dea2edc02f21ea00bc34685d7159a087c10e871f08cb13dc23243f78066087c10e802f02420fdc34c838503621d4c08d830d0d1a43cc2eb8d8706ba176a3a9c21f043a07c405a875287ef00bc87a821f043a0fdc34686178bae118e6b4801e87ef00bc261854325de1d4a019c21f043a00bc17182910ea200cc87a83f70c2e0a4410f84f708c61c7e1dc838f123d185e261844f08cb0ebc8ae871287ef00bc3a883f70986007c177811b061a361a1fbc54308c900ce171803283b7324462a8441193501c638f91a6805f00bc8d3871f005d01967648ba5178248ac5fc402f805e0fdc0ed82a303b601c401783f70c2617ec3258065003d076e038802f07ee076c30b85fb0fc1185e0ed80710c2e504c01783f705c60e0c790833325a20b520edc3f7005e184c038802f07ee185ca0981db0f2a0ce487485fb0c9e0b5480e8ea106ae3d0a3cac071005e0fdc30b941306fa076e2fd87f7070a0c44790863f25a2076a30bc61700e20fdc01785fb0f2a1f860d882c922a51e561718b3e8c2f01c43ca83f685ab20442e941db8cd217ca038c2d5066e00bc1fb90e90bf601c437894091e4219a417e82fb023e05c43f0880503ce07ac0ed86170be2217c2168548900b17ec3fb83850c7e4b440514071a1ba43a441281e703d6012408a88050ba617ec30880710e8d20162fd82e31009209619b85fb0fee0e140248115100b18fc33f407180e2193a33fc8c701450fde6d383f71bea0dfc6a443f79a8e0ccc6d38da91946504c378882505774d0c6b3814f11da23ac3d888f6830719c414041058576099a051c5f30bea022415340338d1a175a017c033234e00ba023c9a51a1e2382017c0330cfe00bca0986f10306443402382f91e42028c920837d020a21a4094834d00860c5667289b681473f44750901d23c1011e0c1867f0de200cca09910d005e48b497180a3008e194c30083b5015331d474c40478066060c02383b5062a40fa023c033005e011c00f40a38cfe00bc019818305ce007c971806505de028c1da838f208a180492983f681470bbc78c8e9918ea180422f864b279e028a032c64700ca011e6d092ea805f19fc017804706fe3c82023c02f144200cc33f94130de2060c13689b907062014098801f136e339407580a9014638543e68017008e3ca46c44805847208d42d880cb1b26007c4028e1511e526e6019867f1442504c136802f0de2060c6c88f8d1372339488692bb134a23847e389b0937332e4324822ba26a007a098c22b026231dc1218e06845738941158dfc859f0b3c4dd859313711f4e3e9824118aa09dc64147d39bfa338413b8e20805f00bc63f83390306174c00f87d316620ed4300869b0c9e116430d80fd10e52cc60c193bf1aca297624590628fa70df463f46db80961a8e5b883ba862b113c79c42cf937a26c44d389a5135e19bc55986db0d0100be33f86f10066504c0c18649221a31fc1908339203e28841b885d30b420b3c17c8b31248236845b8901d069a33940178a5c859f00cc6d08c7f067219fc378801f144200cca09826d0ba616840c1910d0642407c1b88b71203a00bc0e1c04b077500be3248ce50d4618f40178315136e018c63182cf03861f4a63fc67f0de200cc0c1838506220b9c31f91d70cd619a481a80170666174c2e18d8507c128a695680b1062128860c1867f0066504c1ab922c8cff0c3c33f49f9a5d6007a33fc67f1d09272e1f08d6b1e5123ee00f88f3876a4efa167c0631c6a321c6418ca5059e325233fc0330cfe) (ReplayFast.packedGroup 6 0x14f40da9461110206448009019066608e42298f0510d200ca0dcc0731c2a06e20e6cc911cb638340fe8e48837307340dc83b5066e504c196837106fe02ae7eb910d10d231d405541cd805e0ce42e98c4900e502ae15d81cd008609c405541b980e60c9401741818c021a6c22786532786193a039c33700e6012c351807300960ce418581b91af60cdc017811b075e06047949041247e220422885d703ab0f8c48f4181837201cc1d7811b005e135c0258339061635ec1b88fd7247e175c820888108b611440ea8869003e0bbc1f180cd0c1a0604019434b8bae041a039c37f06720cdc1a5832d282644340988fd700e6175c6fa8ca31ace053c47840739fae0ce419b834b065a504c8868131037235ec01783710c021a6c039864d0ca60b0480e84a7036e00ca039c6010ba6007c1a880730c9d0d4625c8134869706e401784d70e4d0d1e1a384950936282a1a3ca31092e281a0dcc37f03710cce2ea871e85b3378c649814f1a9d0b268c389bc83733f5c19b832d06e206e4a098f39221a04c41648043015609c463a81cd9a9a32447188e5b039a3782164c33702623ce47eb837118ea0aee6a68c911c62396c6f08ba7039b3834152814f131d000e09885d318ea16846a68c911c62396c6f08ba7029e000a0dcc127023600bc26b830b1af60ce440f85d309ae06e4261801f039a0bbc7dc84f8839b13dc0b741b989ae3f5c0dc804509f106e626b864d0d3a142a019cca31ace37d46838daf029e0732017c033005e04748d340a9837e1b02019c3330066012c0178125015206e41dd801f071e0bbc2288eec837302a4742802f00660494091830b20cd055e09283b4829332f4a0d8cd681bf50546c380cf04d6084a019c02f024a00cc08e80df0a8e3c1c776814903ca3d941a38fcb17560cb4240935908ae12dc2eb819d194637d418781b90576011c7cd92e2829302a40838149015200bc06f85471e0e0d420a4c0332912037c017811d1dda115c05485471e0e1bc400f814925d611fc20c804681bf00bc092803301be07947e58bab0902131c2eb80fb19463a647f68e671a5231d206fc0330986041c054c5d7006700bc0548125006640fc1da40a9806600bc2a285470769013650089f70f6227d2019c02f023a02a40ab82c901be01341a58033005e02a40ab869b068e007c6b482d911910d2e05489f881bf00cc01780a902ae049434d8601068e1bc4188801f05f64bac16c8e9918ea382c06f834a82af00cc054815723c20d464d58515003d0d2e7e4865085b3180435e90210c7602ec3884157805e02a409280330d36007c18592eb0c02232474c8c7501be0df432840dfa7764b8a054c0a90066478480f89ab0af6007a054c033005e18bc1b8812506661a6c80f86450c72180400f8067a77e174c2d085b10262055c63a8e0d19223a6c72d91bf055a037c383403380ce00cc017853b0a8a045c09181990fee47b2033c30f006700bc2a285470de200cc05483110cd64da403340a980661a646bd835080cf4b8c0544033805e00cc00f81991fc20e12019c3330ba635ec0178545023a14ec08b881d061600cc00f93bf20d21ed2019c19b1d42174c2a085470a761a6431e86490dd6002c838801f1f2633944db81310b62018a017c02f0242469c16c802f024200cc196811b028e176c1a580671af648fc2ec861123c21c4c60b838f123e191c0234611805e13dc2edc02f0bb60d2c27c801f09b614522edc0331af6019c1a5869906a327fc1a843c78c220f1c408434b8696007a2e0c24100090d2e1a58067005e17042ecd23f2031170601780331af631f41a5811b0b82317483a802c8b8300bc27b834a872323dc6b089ce86970d2c033802f006600ac17d8339072213cc80f857ba77e29741f04391a48a174a1a5c033067200bc6bd85d302360e420c8c1911f4a4d742c7406780ce007a122c2130696170a033c02f00ce15ec27b824523d24062023cd071cce38646518d6704f234a4023424580ce0bec2bd802f048a0bbc82284f5248915ee033802b048a145674c92eb1b3e328a122c5150065018e67280631922320c2ec8c9918aa298c63b4063a122018c1228e1111f90fd64e181db825e2812033c01f00660c3c01780331af61c4c017803303b61454033904505de0cb411c81210236051c19c83a3075e130c29e8d7d10d20fd2033c02f024e00bc0198d7b18fa046c0ed8515065a1ebc0168821071e0ebc07182ef08a6130c27b8d7d0d36019c10493df052e17e4303406785de130c2e084832872341c78280671be90fd66ab83f515661a021fac7c70eaa28d451c8a0907ea287a28ac3390bad076e00f8033005e35ec63e8727006600bc6bd8c7d00660ce401790f30986076a1c8c127061624f216cc30f0065041e0b7801e806700bc09091a7006600bc08386f1062219ac33482d921d24da427b83330722107e2e98350872317ec308810e85b300bc083812706221bc46d3857b05b2112463980e328fd0b660838f210066369c188866b005e1f14393833f06a1041e019802f07ee43a427b810685930b643fb410787ee00bc019810706a21844408812725ba231a083c3f7005e00cc3468127020e174c4638810820f048491f85fb21ea0b2430990ac809b1e6c4ad4033809a1bc4017803308920c441c88333020e14f434d82fb0e260ebc303838f0cd2)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x84195914d11b6036c2ab87f280c714f4a3081911c361a6a00bc033000600bc00b806308920e140f6813480c7018c00bc033000600bc346801701623b847c585d700e6462c19283b5290901ce001802f00661a3400b80b10bae3b84170829121ea0ed403940b1800600cc058918f002e00bc186832516b902c600b84490066000c017830d070202c422487eb16b902c629e82b080e7007c6b484c709061f7200bc03300060c4400b8ee100e60e140d6829f015717fc05840738066005c77080030d1a0e040c880030bae0ed40e69484802f000c18882fb0cd63c84019802f0d1a112400b838526d22dbc7a18f971f1a3bec286807328c2175c70582750155005e2248003062219a43358f21006600bc1b8925f24860acc5b7838105da02e419287eb0fba15645889001152a36b428880171136073416c41918a7a06d2019c0030d1a00ca0c0c909038e25aa0abcc11032100ce1ae803281b70bdc7f48f7b16b900ce019815703e2112401780db0302000c1c2832d21ce04d425c80eb08bd0cb6017803302ae112419691aa83e3018c0abc44901b60d4c001815700923ea4566834a82af000c5668003062201cc1a540db8066000c017844901b607c41c28157065b1a7428d8c6e83e3112406d844f005d036e1a981f1061a112406d85d5281627e20f8c44901b6000c01783110cd60cb4284838527d207c206dc02f06a6000c06d8397062201247c58359004e504c10380a90b7e18fc30d883c872f00bc33582fd16260e5c0f38134872f038c33483850c7e18da06dc02f00060e5c0248359040e080406d43978622175c0714359861a1df440f811528590d4e0198003005e150c81f835308920d6487383bb005e0d648738543207e0484093811b072e0f8c8de821d1ac50e5e2a183af13560f6c1cb9081013a4eda1ddc543089200bc188812700e62c6c1ed86af072f117422f86050bfa32a47e1435987ba32dc58d91a880670d74019434785ee2a5463286de83e3175448f403380061a340194045898631d41a38e928067011401941cd8622382c17d8fc8808b01140f885d500060484261802f039a0be417d8171003e1c4c5b4838f1ad1073602281cd024e046c0f8800306220d641cb821d20d246f21cbd25f13560f8a1acc04503e217541aac4c3123d07c600181cd005e01142618127023607c418688810df2185a0f8c127271e000c8eb84c3005e0c4417d85d703e2382c38983b91076022421e4353823600bc0908c96865b3e5c28641cd839a00ce022803283fb1a74a3d898483e30f7407141cd8242000c0e681f105f6046c09080450986000c017871303fa17545b4838f08c507f626b8d0c83e3046c0938121008a130c001802f0622175c0e68881211a462c00f83471d81073605a80bf03e20e120dcc4d728790116001868d06ba01120abcf970a1d02a641085c280e7012c6394045808a018e173802f089204d2022c003005e011403986f127ea0bdc7bd813d06b2018c8ba879a80e7000c1c2804503ce00bc0398171026901ce1c281e7036200bc80882f906aa3c847cb807301520f7c24685d30ca102a62878c81091e158430a90ad16f901ce81092990a1d01161ae804480c70cac10087e50efa421c83493e1256101160018385036207c405a802f1f2e018c0258f3909ae046ca168adf0089018e0178003070a06c46c98f971e521f3c3ac820b257611e4a32913513e5000e00180730a8e40fc0318edf1af600bc05481e50a8e163c2c48457096e12942a78b330e5a0d4c7c24063800601cc2a3903f0672175c0318eef003e497c20c816f024a048c6d183ba80c7018c03981250616502a031c339000601cc2a3903f0bae0cb41b88e67061e175c65181891c3207f400f8e5302de4bac104847f1c7a132c1e0809b1a0d000e039815700e6000c03183830a8206d62c7858901f6191c033c481098d018e0018339005e01cc37f84530067175c0dc400380e6055c0398125000606d419c85d70c5e000c2e98073024a0dc43d285ad003e0c3c0334003805e01cc6bd8cf109864a541bf83970006018c81080ef061e3a840178073066e35ec1968371022e0c2c80080330016321496490690e5a27fc95840338246045c8748823032a0824019406393f2000e1bf839709860ce480f85d30c7a190c03185b1280603bc1878073024a0ce419b9295065a0dc4800800280c7130c3a3830f00e6049419b8371203a0a7c0058f93003e07340318c74872f130c0398337065a00bc23e849709360e5c1f191ff102217bc1e3449b805e0cb419b8073098627e424bc47d18f2407c29d842f1df200a4589449594fa00a421a44539af6113a019d2e300650b6663a82d90d6d113e173813486a3356451f407386fa01ca199cf2328590aee45c8dc683ab1f742418b92832316540c84073861e01ca0dcc4c3036b0ed40834191a3c6219401641418b2a46a2055c9b3135e25444d2857d134d01ce03983390372175c0558edf066e0cb4017814128260dfc29f85d706e244342c4858f1fae21a42ad854f08ae3e94019414186163b7c6bd832d005e046c36b81b528c222042ab83af08a20752055c3390372175c0398337065a00bc0a09413076a02ac0f68f97003e05bc78293fd098d02ae1da85d706e202aa0a0c30b067206e42eb80731af60cdc196802f06e22c9c08d81410dae) (ReplayFast.packedGroup 6 0x43e44c54871948e21c487c8bc6948f2ea45d68fd3176528c657690f915e128a64cd834903e21a5c3998b09158e50745ef4a2186da03424b7c695184225bc48743ed9cea39c466983ec889f14fc1d886ef17ba113a36fc6df14b5282e30587ac940f3e4c15c89f4940321e45004a05a17e1bba500d21b233d18ee78990128c431f742ac93870c4218ec9cc879c92bf2eec91784ef0eca3edc09648f3874a39ba296c9a3174a23cc545443192be10c493b80cd21de14b24fbc6dd08150e961d28b7e93eb184c3f249f3979e43e45dd415f803e0e940af45cd83e22c244cd8ac720362f7a0afc5cd19f6266c6ce818b1bc6057c6d24797869222043e887970bbb30046018bfd0bb217720e9cb9f18022c244cd8bdf0bb205ac20b81d28bb31764600412d825a2b1a4becb9f18022c244cd8ac717be2a140728bce825b3004584812d15092346349869515a101961da801f098601920c7cb9f1612266c5638bf117be2a14046818e9183260c380897c826f07cc09b449f928e2d54375849e90572344415887f10b6228c66188c0939729cc02c8a6c93834e6c3e849bb954245b442749b981462a642fb46118c22251a4c9d1ff16cd263e5ef93a317751abe35791a9130f504c35149858cce1f742ac85eb08c2142a4b6c367069603424b5c01f07c64baa4b3c01f09860f8c040495b89c63d3a4a4c55328d120965578bbf14da04b457641798aa605e43358824923b1af4975490983e6296c4c08a9d12122c8a09bc1371239242659d865d011a491a36fca450dbe29fa275c3c703e6240437584ea89cf1a54904404f809e016c2a9853510f2139c20e852b18be4cba480c969131625d4423899291fb2e5c5708aab108e2e4246fca5b13022a745918b3b15ae2d140728b58826f240449688df026e24fa479d19b09d5236e0f988d9184522e68f0860303360a7a44ac3bb1775127e5cf8bdf179e300424f8bf0835b06b46f4858e911f157c1b748818d2a1a44586486593360714394cbdf13362c243948ac690c7243c4a78901120e24749d4894c8daf1b5c5aa48599302247456b8b45165e3d845a6482582ea4d22411c4990d751dce5f88bdf179e251c3b98ac690332c3c4a78b5b159e2f5c4238bf8900b296c5278901148a25948598a7a8daf1b5c5f842519e860ae41b7802b04a1040e016877d0206142a3fbc2f921ae064c71f47e98ad21fa23f5ccbb008638fa3f2d0430d3d1f8e6f78de71b7e37349e28c6c8f6b0e543da47e1808604a23e7cbe516811ebe20789f88f4b167c8f3449b854e126c01645758146021c15385750059147628e869e8f2b4cd434f435b86b61c4a3c0c1f319ed1a3e40a868e8ef74b4c9028c848eb345b45524755a82246623a8ca810ea21b143a9d1870d261a540da8f7915ed1d465598c2a8d83259c55b8fd315610d161a286c11d9906d634a8693036a291c568896d0e2a2bca0ddc56308f206ec80640c98d261a540da8a4715b625b45688af3093203223a3c4d90a6e04944af471f89ae0c2c08d8127062d1c76349865f09de2b8a388c69516f111c630984710d3d1c1e349930e8dff188c2ca87dd23cd1be649787b112651bae0e581c513251b7e5278901108e29ca36bc947158e2c244238bce8d83092c0b48e2287ef0fdc32e81cb13251ade25d853d03651abe69382110d474904329c6531f491a3e1538922800b31b46e68df71b7e379c6f08c5307de001232ec91d07ee2602329c0cb04d24eca13ec08d04f904361ec810c8c3716548878ee50b79185e22886068c2b300c8928b548c23266c9f98b548c1b199c36185c3091621e423f858a87b7251c5dd8bdf1612266c9828b5484f30f6c4a7414982920f1413c8862806b00d466c803118a90fce6f08def07e631b2032c065074a3a4a2f4d1330d7a192a2edc4bd0b1d06ce0d981ef0b1d0f7e09383de80cf019c2c445d996120934542457da0d23c7c953457b81723e122b9cbc100b22f5a2b0c94914d20934574455b977e305457645579f0a4b5c0ce454f81ea132228dc11d24c114362cd849b9b66064224bc5970b7d088e6258223188d12369d288c089070a740cd869a83bb06fc0ee446397662f0424c8b8c831f05ac0c74299a7220a621d2c3a5177511765848ac718020bd422e41058bfa414c08285f0874b0e945cf40d781ae446222ecb0922962a12229c5352405113e25785fd1e151066338892e87ef071c0e28b4c87bf137459243db959e04bc5eb43c7930e2b845558b9521662c8a1e0c7f10dba15ca1ddd22f25410e5e3f88b6f06e106ae30381aa86e3159c32e435b885a25f21acc25308150d4e953840a8697189442c432d957e264c3988bda85b32e8c5dd427f8ac64e344259397085a17a440c41f18d261a5457e41cd8d261a5457a41b58d261a5457d4191884e414a01bc0370fc5036e1e98395138216fa058c69304fd01c61eb85952111018e33486250d3e121c2fc403386221bc466a800380e2000a017c297053e17fc9ec4017a0d21432001c35d006600bc224801700061e02019c00307ed005e0198003005e005c9fa8063231e02c417b8ee101b632fc63284e30a1a0d1ca1340db993a5182058c0170de2000c17b803300c602c43cd832a816300bc8c786f105ee4fd4039cc6509ae405a031c381002e00cc001802f06b6018c99f82f727ea1bc465f8a9518ca)) (q (ReplayFast.packedGroup 6 0x154c29a80d925be267c5ae40e5811601e418889ab27f605c400180e502763c54417413ba5be2c642ae8b7281cb01e40b8808b01ca2d740f58251231d03962e7808b00f20c440248221040e26ac1158f8b02e2000c090853d140a43d49a185db0c0e03948c586cd14fd039615886b103da0bb203cc23d00f2047c0908281118e088410380e523621992072c281042a01e4090808b0b9e03940b6853f027505b645d921d1562060c4a740e58242039451490bf150104ee87584af0fb618ec2c340e5917648741da8ab102bd01e6045828113562d7487a80791c2a17ec90e8a81086a1dfc1e3880511be039435b8b19027624c416380bb109a05b203cc28101162d7429e80490442081c01189ab0b9e0fb42ed8079200d0fb62e782eb0502022c4d5908d00924d0c00f91a707ca462c6ab8a81217e0ee41f6428181160c42128cc4506be0d8492f93ca830707c40c182eb05020b1c53c8ce91b1630bc0c58f248307286c506948f137a060c4b0416d9caa33a420b898c81170c3c128816d1af6000ca0494250a9e1ccc34584ab0eea48741879409268e2304a09826d0116203e5fe8bcf158e251c2ec8227025e34b2045c391147e283451989bd13be258447b808b011a09340e3838319991dd60b68d7b000612ac3a8c8a9230d12ae2fd8751095612fc3f8473382da000c399923f0c0212c41a487510d92290c3ba47738ee62f7c584816b13351d46309837d0c9d1cce2388c9f12f9153e128816d061e5024a1293470b9e359c27386cd0721139e71e8e1925c608fc8268e6686eb0e0c6c9823b10d105b6187833d02c2058c090816d06ea180434d8539076f192c3a8437586920bac2e7837514761ccc27383b70d2a2b5a1baca81051e1d4a0b6c16d0a9e203c4e0854f06ea05b456c86bb12ca12142168cab0816401c56f82b30da52b7e6318adb97e2266c0e48b5495b30d2422e49c1803e174c1da8da4901f2704540454f8692173c3668b090d2a18520b6c18f02d909461878251000650244078e150a9e2b6423887a495b30944001837f027526364c6808d17292b46098820919c9288e50c93711445203e1288d7b101e22ec2e7830f28124d1c5688a999532251a407c5530a6a203c06c4ad1839a461a54cc99b17be2c246a88a9894ff0e4450689bd28fa25822edc7db0bb63e72366cab3189e3312128c33d02c2047c090811500b629fc36682510ccb2a043324251a09217ec30986bb054e09442f94a7f824205b485f812c82db173c17588bb243a2ac46018b55129e0b340b68a7894cb29145438a7f074e29923a8ca810a990d161a485cf08c61d442e68c410689118e2e7908d24222b345aa8a3b08c6300a566cab318823312064cab301923312140c2811301118e17582d108c629e2561c2d11861039607289bc93831aec4d0c6130a3a43a24b2c239041208348d8437594762acc51686810f961d044ae89ed03920dd235dca07209517864c08965058e178233fca8113b627044de44e78692185434a8c3905a20b1c5264281965e296c56b8b2316b619c416586950501118e2318bc1161e2fe433884e688c70b4433f81c90d760dec23184990e7219c497e8ae08cff29fc55f8bf50cfe2e5a35fc5350d7d04b6540812c8c971804309864b0ba612c432792cd1f3215bc34f464b8c260a8c32580fb2229063e2388a81031e237a2f0c97512d217844d040e5945628fc4b08a25139e277c0728a0c8e6328ac50d8961139e1cc44ef494f929e26f24e0ca3f1436273c4ef824d0ce2270255cc18f16a92ac65598aab839a331253cc98912ea19c49b9494f948a2a1c5278965114229ea49fcab914f23f3c5f046c7859619fe113808d19bd17969fd867e8b170b2c88f454f8aa614d425d837f0b1505fe1af912e81b3154c860854f06c2181c0bf80d915b1153e2a785e52875153e29a855306c21b1a23ec409081e11f42a7492d925a253c47b894b120e24fc1d3c60b0b260e9a32dc66f15661a043e1865b0f7529f62388a7c954b2c3c5f489a304f22a660b58d1094fb25f4521c6c916e9275615389b8845b08b49d548cd96ea1a4c34a89d48eff0cf400f85d3238a0f94647877f14862332534c7dd0ab2348a531d069092d263e0f8898e8d9714ec36541b79df606dc3ef4a5d817e33c24a4c6230bfe15d21bbc99b18062a142ec8bf116aa2c2456381c9059a0dda1ccc5950c46409c2e1839909d124c65868ac3129a26848598be6911f188c9bf919904b2223a1e3c3c712591076a0b841c8c2b185454248fd964623f4496491ba82216f245ec4d9102a491438948af8eaa348220ec5530a6a246c20e486590c6219446f4871958a25140978bcc904b097c69347758fb20eec3ba8aaf12622ea45d9927b17591ffe6af89308e5f151c2a989490b1117765768aaf165e29b45e0855b274d04b6096872f0bb91e965b894130f491dfe300877f0ffd1f5e1a4888115da2abc2ad89c08eff3c5c83184368ccb07c41a48b0917fa2eec563812d180248bc33d82f50cc91cce0f887bb0efe1f622a6cbdf179e0b642a68bf088d322f402c88ae868b0d2458486970e662b1c1a2845c876f0d243eb87bb0d2e1aac3b487410e66262c1db8b3b21f22cba1dbca31104a4a7423481c921f20edc539446997ea29fc55f8469068a2fda412caaf068a20923bfc7690efe28c4438898b9312) (ReplayFast.packedGroup 6 0x32dc1eb863683d707ac3a84281906a1d1c3038127084a1e6445e41eb807607ac2ca862323720a04176c0030d3e0d84176856f05fb0f5c24393210b850bb6176892285c719bc1718695224e27344e387d513850b8e4eb8955099a238a140c03b05020b6e5038810850300ec31185950eaa170c45781eb05d6175c1e983f907ae0ffc3e2935b1e86080c090828105ab0cf4449428182420cf468241eb8a7a01c45408079800605c45e840718b2a188c8cc855f00e2246c1b780630b8e0ae416a40718c4646e429e94171592000a031d1990abe188ca1d859512361d541b785d70b860ae41e980708077018c16d803b05020bf40b882e30116187c1db81ea80c70a0401d82fd00c60c6c03c8ab302e2022c3048363151d0ede19b883c874f164c51a43638d021f1c3c98b0528d62c0a17ec2db06c60bf4584436380c60d8c03c8ab3160a2a3c34087c70f262c0c5da8b0686c70b6c03183630637018c4ed8b748503018c1408a81158d0a0601d806306360e9c540828116110e9e5408cfd02210c6e0318a8105b60c6c1b1438385a24d2a1b1c0f3110228fc51e89cf13be289450d859305ea13443388ee885b700ec1b191e10a6e0b6c088437b94760dde6008c0317e22ff456383a7173d0d8e16d806314760c6e18d8b0886b708e484691ae868b089c9808b56863730046018bfd09fe2b1a16dc03b00c62a040b8812105b60c6c903807915fe2bbc4b8890b15ea071c341431b8076018c540817105b601e4090945715fe2c1c5828b0315ba25c4485860b038e08b216dd4570242000c87a853d0c0606b41b085cf024e0f7c2ed802b05f6087408282db052e095436e863b1e110b6e16d838305631b742c7428181e60bd451d8bfd15b6198c5aa408b8116000a031c2b10502018c17ecbbb0d2a01645e742b196120a0603c806315ce1ec457741eb961203cc5dd8a3b17fa2f3c5638947044e0bd487c8d510eca1c8418d4185800607ac19b918f06be0d843f986dd0aba163209dc695261e28d209bc68515e904b633489f504b246c2088cb0917be28ec4cd8bfd11422b1a031c03b0bfe20d40314105862208743894063807617fc87a806301ad03960e4865c81af04843b9407995663652031cab3007617fc87a81cd0242018c34087c10ef201e43608a8e8193184c045c35f06c224848564079839a19bc34387c10f7e1dc403192fd15ea2bbc93d890a80c74c3c5f54047867a3a1201dc0790cd60bf4064800302e2039401d804700c6035c045854c81e703cc55a8679159503ce33d867d17a5035e00185390d163d9c88c85cf00d7113424284470811018e090923f16360c2c09d8cc9017602e4088404785f619a430e81051fde173c140403b819205c403c866b26560bec0238063007609b406b833700d60d7c2e78a3b01e6093c7c38e0a81e7484415840d785f609b4335932b05fa051c4078a3a80c7011c4be8047019205c403c866b26560bec30e8f430b9e018c51d830b01e501ae1b0944f154e1fc2023c08b0ea200ee07280c902e2000c03c82fd05f619a4335861d0e32035c2e78485085a00b4176803b066e01ac517804b081900ee0a3847d007647f43b094832282011a045c08b193d04466b189388117032403c82fb1e86018c30e85cf02e219ac99588cd011603ce3f8830d1c1603cc12740e58192000c03c8111025a304c70a80e505fa06140a385cf153104b603c811101ca25f40648171000601e417d861d1e86173c031830b0fe21fbc25e838501e6404a072cab300f2044455540c980f219ac06480e5150204b429c8cc925da2c6c56c412d819203940968137247e0eda09bca8106ed04b60648e15025a0396064807905f619a430e850d020a0224214842316363d0c84483490c1203943a981f116aa300c3d6894e81cb42fc064c07901ca03245408ad915020c2c09081368193039403c866b26560bf4334861d05d6173c06480d701120c2c1a282ed08c6093c51d43458616173c56642ed85f60d6a064c0e500f218740648ab881cb01e408880e5150225f2072c07902220bec30e8f4305d6173c072894f061a487413a40e5811601e430e85cf05d60444335932b061a093c466408b861601e604583110092039403c923f0d164fec8f6407981ca022c188804900f2231c11082072362196c128c88104a10ac62ec8b9f13362ff45638a85011a3372128c3490fb21db44f9417f84a2289203cc08b00f20c4402480e5135605fc11082072362260c53e428188961214222840882db1f6c9c4413b9ac61fc203cc08b027605b41a48281056201e436c845c80f305b4045807905020ac41a4845d0bf6184c09b811f0bca0c42158ca810d7612144b2861316f21c446218c271876168c4468ae8850305b403c808b068a0c42128c9df143608ae34a805883071a0466287c10d2a197c3b384ef13a505b603c808b024205b40c1923f026d063e0f988d70722346209bc6df03e64d0c90e88fd026e242448086eb011a333a0c1c08b00f204ec3a3816d02422054093811b15022acc36c86130bf60d8c1ad82a7236248ec2b482631242193c1618183198a1a54569418395661a043e5874111b20dea0b6c5cf02421e0209dc07901ca04ec1db818e8277039403c8121247e48742388a8111be2014275813681cb022c06cc5cf1d0901e60458079000605c418893fb01ca))) (q (q (ReplayFast.packedGroup 6 0x9fc013903109f604dc086831a826f00ec055800300660f6413f8027206213ec086890f12ea2c045768afd038e33043b786e902a204ac1c6410d807602ac0018033004e13ec0868c9f07b2188c2fe85b527ee35dc0ab4033815600cc19b80d8806700ec01380330d8a06da019c5cf007602ac0018027206205c4160942500660c6c09b418189a60bd433d8ee8826f2c2c4ef8a9112ea2c044878227038e38bc6e0830f0fb60dd2019c03b015605c41608003004e40c42e79189284a00cc56081368067274c5748ae503022a3442e822706fe3702013c0ab000600ec01391dd015600ec17180330006009c1ec827f03560c6c58443638b2a188c99093808637266c5f88bdf17763d844a342e38156009c019803b03560b8c34387c1160e0d2497e41ab80060f6413f844900060f6479e886f066e28bc3f8806d03ce082c2058385171e012c17080a90c4606aa171c03b0156009c8c4800307b20c6c13fc559058219542874033807602ac01382e30005009e055803b02e20b042e7827f070250940198a3b1612009c45d839706c625a455f8aaf15763d84483439797c6252c5de899d1ec22fd21b1c2271b020d8c4cd427f8066173c01d84d7110a4cac45d827f180e2fa45678b0f134641f4520427f815600ec44288bb0066135c995812102e20b042e7827f16122b1c09085cf072e2f8c4a5899d17ea071c0b58d9706fe35d21cbc5cf09390d8e0b58bde84ff22ec4ef8961141a28cc51588f7038e12640b58d751b5606c47984033807602ac0b885cf00660e041b18027836e0d8423c90830286009c009827e87030b04001833707020d2c2b5911d178a1a7c8a38409125210421c0ca2f0fe201b4209916119550d8e0e68b788583000c3ee855905820d8436e858d1f2e1e2a019c885193e0c940b8834b06c61c7c001812109ae28bc093811b285a13dc209803307a249321b1c69b0bfe048426b8c5d0e3e50f401942fd893249c20dbc4df0ac64e34160862d223a12249b640ab81562d5401d80ab036e06ec56d872885c704845b541b7864a06dc51441ed8596296a055c0ab00762a04087c5950c461d549c040ab815600ec0dd811081af07c477840ab8076461c0dd81cc80c7180c05d82dd05722c7414d84550c9d00ee08780ab01ae018c01d82fd04a102ae031803b05c6035c0f680ab000507b608781ed06c50bb617688f686c7048436b40d7821e07b42a6810f01ae07b6031803b1dc204641b1916d083a1ab400184bd03d90d8e1b18349021e17321b1c03b00c6043c770811906c622eca0b843318022c244cd8bdf173e05ac20b8c190b990d8e26c8aa11a6d043e0878cb50cee2eda087c03b00c6043c17ec5ff0c4651bc28e869a821f327c17e8063007616542ff86230be6082408785c307ae4ddc34f42fd80c600ec17e800306c645b45e481ec86fb19dc555436380c600ec64f81199dc216542ff8623233251bc860852302310bf64478a80815702ac10e82fc86372bfc547897115ba242c76881c70e6a1f2217ec815075a1f12055c835102a1364a2b88c113060c2c05582e1072d0b8e2ca85ff273e188c2f98d770412043c2e183d30e2501c641887ed1f8e2102031c03b00c6000c0b88071235618642e381bf119d0b563a187a905f901c603882d505c6094217ec609181a18d40f390a285c701c416a8cb285b719d44e241eda5f207b435642d580c6000c038803b0b2a188c8cc854b037e0d7c127826310e615bc6da82d526b20b6c8c2852326d219b47c08d2107fe0b8c51d82fd06fa0e043de894685c70b8c17e82c306fa0e043de893b128a15e424c892a85fb4aec184813085b7504c13342d580060cdc03681e71889098e311859505f9093e31191990b2a000ca0b8553036a00ac1e9910d0b85018e038803b00c6281c4088349150211720f5c5c72449063e1268e4280c7018c038803b031e07ac34a8b0883d70d2430a41b58b2a4d6c7a18263260e009c274418f85d62a042ca86230eaa22bc2e1818f0bae0fec8c38695036a2b545e58a4c836b30d4626863118a1063e8c3818f0d2a27720c7d18710c21a543a089a713a2275c38a895480f3461c43087410369018e038803b047a0bac0318a811f2622ec16d81eb11021774338818f11020b2c892807883d72a2c58789a318122d6c5f4824d02d60b1c6c1418fa602296a03cc98115ae2d6416a8b4480e300ec03891ab0c324e640df807900060d7c2e3831a80f307ac038803b235606fca08836f019e0acc03c856f287e048419e9359031e093c44985c7234d01e60908078850316f42e386c280f301c401d91ab0aa622ec0df836f0566033c05d9411273218640f5833d26861adc361807700f2224c4d593fb105d01e64ef896114560e440b58d0a80e307ac038803b00f20d8c0b8812105021dca1b1c07900e207ac09082eb067a07cc40c86df10c60bb416583f71b910bb651989cf13be289442389f080f300ec29e807900e207ac0908f93149622ec16d82eb067a4d0c43286ef0bae2a9472c82ed0596293a176caa51cb20b4452d8b590596390216dc2eb137a28fc4ef8961291e28ac16ac24d02d6360a038c03b00e20bb416d803b00e20bb40f582d514750bb631191b90b2a0bb216ac6230b2a1d5445782eb0b86175c1e983f907ae0ffc3e2935b1e86080c09082d486372484328837d05be) (ReplayFast.packedGroup 6 0x188ca1d81250692038c5848695022228ea071c01b00ee188ca1d80270a7643a48c480e313b1039e5e48b8880ef009c00d80e7025a01dc44080c9024a2c244a38ac717fa0bd407982271802164c1a48bbb179e3544268931280ef04b40738027003601dc36a85cf024a0d246278110825b039c51d410f925a2532073c0270036039c36a875081cf009c00d853b0d36181c43580e58b9e1b32071cb0715ba2bfc3fa8a48819332142b1899280ef08f400dc027023a006c01380770a8e3bbc7f780e515b101de03b800301c6032407381711a89039e01380e7003604940f88b9f06922fc460187430d4d0326013801b019204940f88a3b16122eec1a48bdf09a62b1c5fe8c0105ea19ec2c986608193039c03b80030192043423d810e8193006c5cf80770036039c071800302e2032451d85cf17e22b1c5fe8c03044e126471e8ec114be08ea071c01b150a04d4013807701ce05c4092801b000604b407181f116122e7c600824d06922f7c20b8ac717fa2eec17a85930cf6134c3c8413588e2009c0738125003604b651d834903e204465f88c03173e0bf454240e781ce006c56340e7804e006c03b80031eca33c409280e70a96251c5dd8d79179d039e7b280ab979243f200dc0270036151c7f78c9e803701dc00180270156039c00d817101c718642e3881d01c5043e03b800307b221bc1b18b65085d04368cc826326ed039e03b800302e2006c08681b6803702ac1be86870f8e1f243558787158a2af400d8aa881cb049401340ab80ee000c0138b411eca33c409280ab06be2f24a0b90fd0abe1e2412786070c32171c5bd40ab804e01dc5a08f650a82079407280ab030a21142e783611472464414a82931fee21a41af823a8157009c03b812501ca039c0018f6519e22acc2a0810f03be12ec87490fd0a961a043e087bf0ece1de439080ab0222330455b82f50dee0c6449b812f178504463958aad05ea1bdc18c8561068502ae0558cc1144d043e0138077024a03947b28cf10d0e1f043b38a931771039e0018f6519e22acc2a08b07097643a487e8b050d02152c3e0877916d9039603b80271eca079400180e506c2464404c835f0781039631785cf00ee009c5a09189151e27645248f6519e22acc2a081e50596162c88d8609092643f47e693590aba157c0728ff706be08ec06880ed1c4e34fc6e78c57044e053c48640e583ca2ccc964872c81c71a7c93a85bb037e17b2055ca0f142e280c28b8a1080ef009c08e802700ee33cc071903701ce123405591ab10fa21bc2b6836f01760acc0fb80e52326045c7c240e58c320392055c077004e33cc071903701ce0cf409286c906b61b5c9c384330156043c1a487430e462b1c37b8bfc821f0d2451e89cf143628ac51f83a70301039e01380e31682188403b802719e6038c092884512bd038e03b802719e60cf4019812501c60d24073848d0222117468185df09c2043a088ccf30dad043e1868d0081cf009c03b80e3024a3b840738cf30bba1b241dd40e3804e00cc092807719e61b2419e834901c6123403286d7021e340c30a410f87b22d92071c02700ee33cc5aa8077004e33cc0928a3b0692038c46a937510fd038e03b8033282e009c5a086070a820494679833d1a06165c07185d707a615542af87890c560af42e140e38b2e319c33680e307a60e3c1d28e7080ef009c03b9037113d01de03b810f0065039e52e87de80ef0cf40138077206e41242fd861308e2340c096859b01531c042f84077804e049419e80330b2a188c3aa8d212372170c2eb83d307ae340c0da403b85da206419e82eb1a261b7a019c5cf008d009e01d802700ee02a40dd803281534e1c0b88135066e02e4553403380ee009c0198a81015246ac2a5812105b103967bb92ca81170b1c7ff4033804e27d401982b9102101de013803b270e01dc26f8563280e46ac045868b06c251640739396811700ec0dd80778076009c9c38151235618642b6939900ee000c09a82df0b8e1f9a03bc03b004e05448d5856d0a961864045833d06de504405d82b305722044540873101ca484c03b92ba81cb00ec01381511892022c8d5856d06de0ae44088a810d920d242a5854923c204443eb80e5065905460548171015200ec04582c103560c6c01380a9007604d41738003097e05440dbc6c916f106ae584837d151d05462fd9152815300cc05440e595020cf445d8a070cfe03942f0412ba8264b0a055cae11616277c5488afd161a089c20b8e2a8067009c2fd89f50c2600cc15982a30c9e12c42e9408b80764e6444280270076135c045861926d202aa088cad712ea482458040ab996e46a42e182fb07ba1c4a045c027007622ec26b932b0156000c818810d092a018c0458c9f1612266c5638111173e2ff45ef8c010bb2089c20b8e1e82230d445158a3f137a05ac26a408b826a000c26b808b12064ab466a821d0cda256c016839b03f9043606484708157009c91f80aa81cb07cc0728d6d1b8630740b5834117ce452c53d40ab804e00cc054ca810221018e10792c2806711c44fa861300c64782013c0ab089200ec055800300660f640139031021a3cf419b834910de1fc41b084b300da079c105840b070a059c5c783b30fe604ac054862308ba188c36482d502a23d4c56241518d92449c547413780220084094410d807602ac001803307b2)) (q (ReplayFast.packedGroup 6 0x8241388a95268638742d485a701e607cc01d40f38d361a7c2c0803a8193006c01380a907122a0417c8d3301ce32b46938257041249748088f21067a058c08a811f005a208483485bf0b86175c314840b1bd21b4c14f869908860322073c2f92022049c08d893c81930d245aa8b9f1806266c32b8bf0815b2fc45cf8c0315b608b2054c02700d7006c17c8d2717fe006c17c8d27041240447908b17067a045408f88210cda3c540159069039e1a8a017c2f90d45009e00d82f92022009c017811f1a4e048408a8d330412097c0168a81015247843018549195a03242e9801f0bd20e947468d7300d602b474892291506426a064cd2704ae12ec0ee80b12616163406887db079e102a058c6030d3a1282054c027005e006c17c8d2704be2a04699811f2022045401682570412173c51d80ad06ee173c09082f91a4e40441b4834d0152057c36e840908260f3c03680d0815b31c49c78f6d10d102a609082f9195901ae7ed83c317c62e84602402f804e006c17c802f1a4e048410480a90a921a6c874806b0d462a04790802b02c2058c6558a3b02623e6496686470c8a15bc1298081194e404c5bb40a9804e048400d82f91a4e00bc05486a30056080c790816102c632ac05685d3003e0f9497540ad897642742c640a980360be46938027023e045401790110bf6184c13282a7015200b2035c2f921d202b479a82030ca500be013801b05f20bac6938121243a092c104802f00ae03240358215061e02c2064c98116462d5c5ad8a9d0d8e296a058c745185e30c434b8ee30e1a2a1c1238a4480d7006c013812105f2349c125802f00ae0824175806a80af26f450d896114562834a4786710d2609f2017c2f91a4e082412582eb005e01ac187821515660bac064866f0d021f043e1871700ae2d0c590897f0162296202bc66f00ad0326559866f0d021f043e387c30e1603249b0893e819319bc56187ba80d73c840b18386805f2acc01785cf05d628e44db806b198902de3a28c371de102b617c8d26811b0bac4de8961141a523c0468cec80fb02b4206801e80d70b3461c405784f607e452a402f93d21c1c4f74027808e006c17c833d1a4e00bc013825f15023c84141828b04ae0a248f0827104064d0c02490110ba61e9408284f707be137483481f306d224844008f2d15b602da01dce571ce6375c7378e791c5a33d46a082a500ae11cc44e402f80360cf49a182f91a4e0d6c790802704be0a0c2e78a8124ba30fc72c8d431c5e0e4413c834524b5009e00d833d1e420be45ff8d268037009c08e801b004e00bc2b186ca805f009c08e802f00364b840358027005e006c03e803b000605c41af80e70e1e3e4c07993fb028e048c187816d105e3fa40648361181a1a743c28f4703c2220c3de893b24d616842d68e2d1a82391c6468e7d1bae39e473982a903461a82079c027003601ac01d8171000601f40178f930e1e0fac1af843916c22074059830b0cda084c0648629283216e408887f101e614a47a341118ad214947a380d081e70c842898d671d5a3ae41e48ec481931a7c2b385251e8e21ca035c02f00364b84013811d004e00bc81b85cf259e01aa055cf1d20dd01ae013801b005e40dc01d80030b9e14ec34d806b01560c2c74240ab804e0c440179037003600ec2e7807d024605c47c98e530156199c4259425042502ae70c8125213e4cac0c984e71a0e09dc167403b80fa009c017903700362a04397803a80fb00bc147801a805f009c08e802e80ef0d247928b5480e30bac51f89bd13be523c0c740338c4e1894068402f8036009c03b80f30192009c00d80770a7647840558111024a01c40178011004a020c04480b50186228c43683bd099210f2017c071004e006c03b80f300fa051c6ad80ab004e006c29d807701e601f4088812500e22fc4019802f0c5211d48f08a3b028e169ca0c814f02f21ffc6cd876726ae1a9c13c4071804e006c29d807701e601f4088835f0d36051c0968023002202d4976886d046a3e74335807125760a44188412d80ee03cc0558027003614ec03e8111024a00cc1af814723c200bc304862908ea1a1c3e087c70f921aac373812d1ace04e44388609000618d431982c3026a124c10493bb218a0a5c7fb84108273288c47881390c6504b63b3860900fa04942d081470b4e50642d6812d029e054443881799a5e34ac120823f18b6413469e41518c66366c5c5414f843a087c184884e825b000c03e814705b6288c4788633223e04b409cca2d09320fd2096c3eb1a5e3554236897b02a50446055807701e60442019c0ab004e006c03b80f30a7647842e7803302e20494017812d06f500be29d869f0ad2159c1af84750fe61fc41bf809902723fb4292802e825b000c29d91e1268a04b409a8e6705c20ad484589fa826b38f411f8e85061e3862096c60915661a043e386ab0f82288c3198a2d1d0a124c34e837f24d502ae03b80f30036009c8b680ab171210745e480028157006c8b68553004e04b40558002825b009c00d853b00ee47842e78b4101e601f40a3833d02f22a0428c82911a8639645aa8c0305a20e42079c0270036038e2ff91c880ef006c013807701c6158c8cc80c881c701dc00d802701c608f4079811195021b5a079c53b00061a6c0b881d706be181c49086190b8e513c5bd40e3804e006c29d807721d2) (q (ReplayFast.packedGroup 6 0x14640bd834f040a0124427884b18661ae42f79215073d00be013802f25c2041400d9011005e01dc54082f9029a02bc01d8d45195a23ca01dc02f015e47840a680dd007601dc00d802706d20be48088139112e01b416e82e518f62e043db851f0a42043c78081f480db00bc0a6801b202204e4057860300ee00ec0828f8b06d204b4072860900da1eda09cc02f020a00ec10f807713c102be00d814d00ee2a0406e803b14764044017821f004e087442582f90272207c0be811518f602ba09cca8106f5043e490849080db2a0451d810f189e04e403685d2821f2a045dd8c0117fa2b1ca3581bd0f1d0416017803b004e006c17c9011021e0c3c08283af0f89043e01780270a6e478406e803b043a01dc540801b029a048407381f30b9e376c1fb810e829b0c3c01d40dd80364044017803b043e009c10e884b05f2154c29a84530a5600b4215814c807700bc01392e100363c8419e8115023e00bc013836905f2404401d86030532096c1a6802d10960dc43ad829f1bd2193c34e87010a6500ee00d836700ee2a0458b80271e420cf40b0805b0076045408f8163005e01940a7823b01b9053e17c90111042207c656870504b60d3c109907f0d3e506499840dd8b9e139a017c0771502009c00d802f01ba03f429c83692022154c1b3878d0b0d051e175838681bb006c013943f162d00be03b8a81004e006c01780dd01f903261a480c881fb0d245f8899b16aa22ac60040dd86d20be4860860706ce12b435f40a9867a2d72017c027287e009c00d82f920223c8419e811f022a00bc05491ab0c322084a27866d20fe0d3c10482808153509401780771502006c58b8f21067a00ec0b183692022037409892cd01fa02a480940fd80ee2a0400d8b171e420cf40b08163004e016c01d8131259a0374017921d05f21914324869b06ce03f4015924104d2147c5f881350fa6384a07eccab06b103961b490110c9e02a61b3892080d718f407e87b6805f01dc540801b162e009c790833d02c2016c01d8115023e48740b182f920220bac2968065005e2084098820912c608242d083eb150200ec175806b0b6202a2017c2eb150200ec60085cf14ca00bc104827480ef009c00d82f900ee435c2ff817d051e1fac10f815080ef009c147801b05f2053c7c5921102ee17ec175817903020394032816d0b2a188c69085c323460f5c1ff875d01fa070403b814682db0bac2e780b796aa02dc51d40e582ee17ec175814f2422006c7c582f901ca16543118d210b86468c2eb83d707fe1d740b680fc81cb05dc2fd80e4816f1d1461c80b6830308f40134179804e50fc0a74177804e053c9fd804902a105c630982a30c9e24842e94077827201da0b6c1c102be04e48c3415fa36a27b20a8c01b05f240449be82a702a1053e013801b05f24044790833d02c6045408f82a7029e17ec175815f06ce05b42e7823b01ca21a451d416d92c646120afc01b2022047c08a82a705f20994427414f80364044790833d023e0454153802705f2053c0a8c9630bed053e00d811f022a0be4808826510964f742ba414d83a21d720a3ca0d148225844f88a33291e208a09ccc351816090c6144135951229cc6078a6c82231d145ad80f38e8a07b2054cad10446272a035c2751512296c34880b6807728fc34880a8805f2a0417581310075009e013801b05f21464017806b15020da408e902b061e352c6a0406b843a006c09182f92022435c0bb802d054e1c0472240558b2a188c6908f230b8500be00d802705f2146480889ab024a02cc78a8f1c804f006c17c9011004e349c02a8e150c0248fc017825700d646ac30c83691eee502c253856f0c9e121c142845e80d7006c0138055247e0be4693806b15024974054802f1a664044079830f1eda04443a682f9025a12c41d5870108bd04b62e98e8482230be43d240f384124044790833d02c6045408f802d02620a1406e84b107564f9c20540dd8ba64b8a017c0270036015491f82f91a4e01ac540925d06920824017898704063c840b180a902620b0c064cef116a902a650d8059144901ae00d90110c2609949c5885f104e0cf202ac01b05f2349c10480272022015403583890c0a34cc12b8a811dbe02a41878f6d050628ec05781150e9a201c8348701092e117c2eb83690f0902be54081f31cae375c023c0470cb902a600d805500d634cc073802705f2349c10490111e420cf40b18115023e2084016866d0f6a41a463385c30bae18a420584b30eb901ae03580558036173c02a92cf05f2349c12f8a810b9e0824790833d02c64b8c51d40558b9e006c17c8d270412009c17580551502497401782031e422c5ca098163069221a451f8a3d137a290450589f080ab0bac2e7820900364044132938b067a0c3c0ad816102c6053408a811f00aa00b442f84271c3237d47338ca31c7a3ae406e80af0d3a0a9435981a51d89011e1688c02807728fc5208a3d0c1626f4520896113e20cd4519402780360be480880270152349c699825701ce00ec8f091ab06d202c42a4403b80360be401380a91a4e082480880c90076011c531874c808f011c01dc0c90092006c01380a905f2349c12b820907122a0480885d7007604543a6882120d2170c3048629015a0da4068869d261500ee00d82f91a4e02a4064828305120a2c1878049004e0e2469980e7195a) (ReplayFast.packedGroup 6 0x34c08288bb0b4207cc46c8d711b7e36dc6e68df31bde06a4237871a82bf04c446b815e835b006c17b80af0ec6049c08d80410de2043440588210ffa08c4a25825509e60db487a9417003a073c14380d10c1a12f40e8410d810e020c05a80c128b502be02094570236006c17b80af035a006c17b8041015e19b408685cf024e046c18986f120be07cc0da806305321a641b684f9028a32741b5831f02fa001c42a91ef13f906d62ff82a7010e0a620d6c30f257a509c8a280cb288d05f67fb904d052d043602085cf024e046c00d82f706da14f487a81450bfe0d741b580af28be06b40e790f3284e018c2ae8c9d061e404c8f782968083049c00d82f7008206d4086817d0cce075c18788c483af006c17b81b50ec6010408688bd03ae3e4c364817d0cce0d74175812728961c4c04180b51f3a417c18f813883af006c02081b5021a05f433385911dca0bdc2fe87630c46186c2da85d707fe049c2f288bd11760d740f982eb0262235c51d8d71236a255a0bec1270236006c17b866d0e4e49147c1859525e6119400f85d71b0e185c177410d80360bdc0da876300820d740eb866709b204347c9817d0462512c187830282fb05f4389410d867e04342eb41d7836a010400d835d024e046c17b866d103e16540be41b580360d7402081f305d6049c08d82f70b9e02bc80b81b50e4e3e0c979888b1cce328c69488d6815f173c093801b05ee136c27a806d234e01da036c0af200d010600d835d024e0bdc1b6853d28be15740e78041089e505400f85d725d647ac1774041808214f411e806d067e3092036c01b05ee01040368667024e14f4612801b047a0bdc3b1835d06da517c2ae842f039e0bac8c293210c46231c8d181d18b1e0704098815f82be28ea036c53d0cda16546124041824e14f40e7801b06ba0db4a2f855d0236051411e82f7254e173c020839309b601b2020c5cf00360bdc95390f321ea01047c18451123d010690e8040839f176c8d3406d881e01b2020c5cf0a7a006c1ae82eb024e046c17b866d21e6509c80b83950772010480990f50c2e3ef42ce82a704ea4adc0dec147105906ee13a8869105905f640a817c836f008c012859e836b48740da89731182461c24f41b58cda0a9c3478875230e232a0d5c021004a13a20d2c619235616f42e185c71121065625d840a831f084c26e40dda00e00fe01f80dc8103174c00f808127623692040c3b50ba6020400f4185940216320c0d1990a4646120bec07903a505e63649187105505de61687b482db12c4205414b83e604c446b814b1b6e37141398dcc82c71b4432541618b9e0bac0adce191ca6399c71e8273047e052a0a8c01f0bae14520a7cd89003d0536082856f05d2030c400413b9342412a085cff7021504e66728131059104b603a841e821f26ac11087610b3e00fc23885cf200e01da085cf330535041605c926481fb297c8f740e783e6235c6e08dc71f221c0c0ff40e5a7be4a5a06ed1c5015f3e7405e80f5015d036646b8df4815f4a9c20440a9a5aa3d043a7858e808301040b2840280af086410b8cc68077100446c87e31bed009e09d89d8803b1a742aa401b803a0474013801b003a0be4808812320060d5c28c833d00760874681877d002d00ee00d801d05f200ec1ab8519069e065419e8027219e50f433384e100ae002c874834b26b6036202bc01b00764044013801d05f20d3c0ca8112807700ec00e801b2022009c091825b0efa0be40599069022e2c4a023c50108150076013801b05f2404402b801d09be158c1ab8047069e05f40548c3d0a1241a444b40a985f2404419e810b1e421444834882e808f006c013801d0ac6137c02b82f92022096c023850920d2209a023c2f90cda400c788401d80360be46938057003a009c00d82f92022082412f825b04ae011c1ab811f024204544138a810efa207c3849069072a142421f80a91e420a24141828b0d36152422f84b91fba173c8c58a3a8153056c00b40478036015c12b825b04be009c17c90112006011c1b493870c061d6c0688357012e0cf43be8f2101520ccc4ff40a9802e02aa023c01b2006015c12d825f003a009c1ab833d15023c84141804701ce2f548aa404783e6173c72c8a3b008e376a02bc0270036015c05484df187a50f479040a980360be4693801b06ce02a48558357003a2c5c54080fc8153015c013801b05f240441328477104d01de2ea806d803e4bac832810680af006c17c803b06ae0d3c19e8f210092349ca1f88508077006c01d8357067900ee5ff8f20803b009c00d82f9202215641b4801d00ae047c11e803b0e7a0d3c2ac87dd04be096c036911d20d22e4c2d987fa80db34ec2844057803a009c00d901105820c9417c833d18ca3c8410e821f0efa21440948a6921ae256a00ec0270036404416087dd05f208f400e874b0c261aba00ec01b004e0da42ac82f9003a0d3c01dced523ea142a00ec01b004e0da417c836720220b041928559069a02a400e930b0dba25b43ae858d1e6a0f540ae8f20803b009c00d901105f20c9416087dd1e9202a4089853f24fe0d34104824b05d6156401d94170c461d740f48a811e6a163402b80f5003900ee013801b2022044c29f83250ab21f742ea91bb0a1e007c655808125d603d47fa402780360d5c013402f91ea1264474402780360be48088027005e))))) (q (q (q (ReplayFast.packedGroup 6 0x48fc103804104de50f4301859f036e41a43ad91f705361a74671404f81061d6a023c07328262dc4027801b0de2009c00c89e10b3e004401e804b00864acc040938703e6011c4b589270825011e1b685d300d6249c023869e8103006400d802706da0dac9c38073009e278400880d1009600f426080811186041a040c0190fba009c00d836d00e6013c4f0801105ee504c5b8859f25a6010c01e83490de201ac31f81c10d923c9409889ec800b235c0024073809e009c00c84d7024e018c039860328ae0a62039c019004e013c91f888502c1013e00d86f10032009c1b5836d05ee11dc82485fb0c26501c3ee804f02e20b0c1a4808122d623448c3404f85ee46a42ce8712804f006400d82f7009e01cc024830f043a0cac2e7835d06d604fc63291a9064a009c2cf802520d20e54073945701b1039e26b881b081e102407a843e81b3469c1aa4027804e0a9a039c04f00e60364a0989e10086039c3028d0881cf006c06c807313c200f4a098b710de2013c00c810900ee297c07e826f02bd036600d905f00320bdc8d484d701b240c40638fd71a61036600d82f70032135c039804f0b9e018c19286f111b6221436491a90626387406c82c30c22236c3648ef1198a19cc5a740d983e609c414b8ff7014a21a405d80bd11ae039c31682ba80e7006c378804f021a417c06c80190e3e17fc00d836d0fba15644c28033152a33fc04b404f8032006c17b804f00920c3c039832a809f0064027801b06ba04242e780d91d0904ee7fb93c708bd04262ac81d50309013e00d835d00320bdc23b81092826013c06c905e809f0bdc23b835d06da1564027823d06963d0ca2f905f085e1a644c285f68213173c175811b024e20e40438083016a09d47ce81bc81af47144fc4027816a009a040c0d710b1013e1b685590a7e517a026c0b50182009e17893a08033006c1b2801b05ee009c00c8049061e01340948a9518ca0084084832b202e509c2d585a4809b0c3c024836b05ee046c91f92bd00824514100836d118246ac3b18f1f0ade14f4112401980360bdc7d181812826006c013836b05ee013c00c91ab0c3206942ca8caf116e0db402691e1215e02047fb809d203a322c909801f031a4efa026c01b05ee0db4a23832b034a46ac378836b009a02d405e81050d1616545b88cab266e1a647bb89ff234e053c324814a809b0ba480a814a80330604027801b0de2009c1b582f7009a180c00c92e10f4a4124309836d0d3e05c42a582c30276056c39c878306e62604a2e8b4c82b72cdc3b38779131628c42778a46827745ac59a83270d021f043e487670f0e13bc48a89771efa2ca200cc60323c2006c37881f306d61524a27801901020db43ad81708103180c09580150531013602781812826006c378802705ee3d0c0408601009a12c40b189e10f4a012c0218466809b180400d86f103e60dac17b91a71b76052c7cc92d524860ba407d903f0a72053434f806b05de4b8c02640818302504c7a1804f004e02a45b88cab00361bc41b582f713c21e9401e944f02964a9c17480fb08160202054c13b08e1013e0c08b71004e006c17b836d276a511c1958e15031e32ac0d48603004e06045b8801b276a0bdc1b694470656063c70a8cab03521a64378804f1e2a19b41b58caf0c3246ac054815b03d6190c8d3814e835318648d5869b1dea15fc32785c7209a053a0c7c01b0de2009c0c082f706da385402793b506d61e9482485fb02e211c417280d08303009c91f818080d718fc03541818036009c17b8041030223040b04181824e4784301829909e6018a0b0cc9f03a502360c7866c8083049c08d90490bf60a9c492402780360bdc0208b71004e0234024830f02522a541a38c6500420cac1b6836b001216ac0b08181038605420c0c785082105865b88761081e0542046c01b0082009c04682f702c232cc128416196e2165457c91e6811b006c0468119863e417a080c595030219b2046c01b0de201040468cb314762204057cb550ae60b44064408d8036023437880270082165408c8a95008644fc161804103e602bc064869512de2b5a057c68722d61f043b38b2a811b006c37880270082504c17b82eb243a3d0c046805583020152013c04100360bdc0138049061e04a46328109284d009e020941300361bc401380af0c0a417c11b8edf01b307cc2e784e701b102be0209413256e006c378804128263d0c0b040278036009c82f86f10082504c5b882f7015e0404961815f209a03f403bccab0b9e104c03b415f852e010c4f04101896a1e92057c01b20be1bc45b882f70bfe040489f829d055e41348f780af05e104065b8801b05ee3fdc6f480a5015f02f49538cab0b9e104c04040278082504c95b8026811b33946598134804f006c01381091f7a1bc417580410b9e056a013d21d00361bc40208129007a173c0a3802701190106020945700360bdc05787630082046c080830f043a4af43898009016a02fc0a2835d03de1ef4401410180360bdc05787630082049c08d86f120be043440588210ffa136427a8231289622eca398255086a06b40af8285209a03f417880b9017a04140a2814f07d607cc08088d91bd635c466b8de11b6e0ea46f9415f80361bc40d682f7015e1d8c093811b0082043440584d910421ff41189473086a22ec82f832102be3fdc7ce80f500f6) (ReplayFast.packedGroup 6 0x46940cb8275136d00ee04380b50182030c8d68f9d008d00662a08b4105ee048c08b8311054e00740898018803b50ec42785e714ed006617b811702460a9c33685411fde04941e58f43055600742fc400780360d9400d8007065e0d7417b803b00323dec09e806b1892177c04588a506224ffc004816681173dec3cd93f080f3171c965406b800e006c3078019803600ec17b8007065e0d7403580190242045408f8311043a01e44589175227a0b0c234916b110d01e600d82f7000e0cbc1b6803b06d601ac00c8121023e01e418891e10c3246ac2a481050ade484c0c68fe5090220a203cc60323c218648d594171dc202c477a857f195a009405a85c70f46053a00cc03b00d61864003801b003226ac03c944f0116171c1f083011221022e30c800f122101e60358007003226ac00d82f727f604842749245014a405a035c01b00760dac17b8007065e0db403591e10c06048408a811f0622451410e832b0afa056403c808b01464b8465687af0ba6102c493864922e9028e003801b05ee0cbc1b5914506560564090854901461ebc0b685d281470e4c1ca80aa8117006c17b8ee1195a1ebc0ca85d280f3412430981712262028a035c0190036022c1ae806b047a50fc1a4875100f1022e00d835d007601ac00c836b047a44bc0b180a880f328ec56d8b09150a022c5aa406b8076006c003835d05ee00649fd89ab00d601e4274866d1e3a02ac325810e80f30484003406b93564fec00d82f7101211c4055812109d10156975863d277d0106041813100d500ee00d8007065e0d7417b803b00823dec09e85df00f20154452831127fe002499f40798fba156447340418076006c003835d0032010402a821d043e048408a88b11292021c01280c122e221ec34c86050862133c03c40a58022209a038c5950b22040202ac01b000e00ec00c812106ba0cbc17b811f1fd2231c195805502b20bac65992bb00e1020660187a90c6a03cca4740558b2a164402a4041803200ec00d800706ba0bdc040821d043e048408a883f008202941198009264209bc05687af072a1d849f1860522e102b62978d86814b006c08a821f043a0cbc1ae82f7065634841b592c302b202943029171104222b441340a580360bdc197836b022a048410f821d06ba32b43d790691b0e1d34209884923de462a020c0070036020409080190076087441f82f7014a002499085ab0cda133c02086c906924a8464f87d113122bb43bb8a46808316bc00d832f06ba010434f85810652059a052c0070036020400c821f043a00ec197835d05ee0cac1b58159018a001c00d8121014a0bdc197811500760cac1cc815906d6175c1b6835d0c12169c8bc85ad0f6a06ac2058785193e02b2052c0190102087400d82f7000e0cbc090803b065605641b585d7043e0db41ae8ee1195a0294062c0c5016a0bc406cd2bb1091031608a8821104e41a42e140a5a2f216b40d589f6810300640038121023e405c78a89ab003101e623492a1198a19d4453404f818606ac2b780e50d3d010600d82f70b56175c33681ab117d00ee00385cf00360cbc7424027810e011a00cc01b27e2001e00383650035001e00c801b05ee009c003835d00760ca418f804f23c2180c188821f00822a5409485ab004227fa020d1a909ae13dc2db85ab1fce035a01dc00700360bdc00c80270462013c020821f0076472c187800900f22a54094834725d101e6118823305ee177c8d4832502361c4c2db85ab1e3e02d48b8860509921b3c20680d8809f001c3cd804180360464003403b8bfe055a003c01900360bdc01385df000e010410e821f007631248d5861923c21e7c8e2801f061e0cac283813f18ca00b491f84f7016a4a649df403b800e006c17b803b061e3194195403b8032009c0038041043e087400d82f70bbe0c9408d87131e3e021c04180b501820d741788f9d053621dc30284c9009e493c1ec925722b21a7405f80b503de0304178803a809f006c17b801f0bae32740b74041800e00640dc8b3e800f009c00c801b0082001ca09807906da0dac9c38c49235618648f0856300e615242ca8caf07d2013c85740798036001c82f86f10082504c013801905ee014c03c808107b24b0c0be80a5018a00641ec93811b5a18ac8f7840a814b0fa414b8cad014a03bc20540c58cce3f5c7f3408183e6469c2eb8df525c6235a03cc6f1021a417ca0982f706d604ac7eb8a690efa010c14e82970d3203148f78a74800f0104013801900f218643cf801b003246ac30c80730cce1bc462481f306d60bdc189801f234e1b6c0408fd719023c8c0b7920f000d02062838b8680f3006400d82f700f24b4c2b1905f1fae3c4203cc0810cce006401380530082504c136801b0de2039c03c83da81cf006c378802700320bdc534846120bd020600d8041152a010c01e80270032014c364941304da1bc4175813880e710549594065a30e0192029c5950c464e02020c01b0de2009c00c82f7235205042cc8041024e046c49e8083215e0432020c01b0de20064192802705ee46a42cc84d70282177c02981270e2602d48a892d51f3a011c020923f02f101ae672882c8083175c8188040808f020c0dd404180f220aa013c041004e504c95b4041804e006400d82f72352083495b40278032006c17b802706da0dac9c38047061e0cac63291a909ae)) (q (ReplayFast.packedGroup 6 0x1c00981250032045c08e853b24c20bac091881d116208c4a2586e30602003c2eb83ff026205fc67381828027006c1ae801d0032001c08e8013016a030c96a92610d32008430c80790c99008600980b5018600742648007024a008408e80111f3a006443a80251956513403240218036001c08e8011016a3e741ae801d25aa02fc043802305ee06ac02790170081004e00c800700360bdc00985df004246ac30c881d016608c4039403b822e001a010c01b06ba006417b80130bbe001c092881d016608c402993810c121b241a48743193e0202009c01b06ba007400c8007023a00841b591ab0c320db4082814d0ade07dc34c848b23260c047c280130052029c3d3402180360bdc00381250032045c091881d103e133c1e584e90442006c17b906900320c449b7801b06ba0bac00381250032188c37d86c900d6022c950855b1c85007600d836500360bdc00e8ee10076087c10e89bb003a001c5a0803b0a820a547708019282e006c1b5836d023a0bdc3c491910042009405a81250fb632ac187803f008e3efc00f93eb1ad1011e0038b41003a00ec00c941700360db41b5878905ee04742a082952322008401281250fb63b84655830f007e1f7414885af01b100fe27492bd0cda16ac2db87ae8077001c00e88450032505c00d836b06da1bc4086823d0f11007600c941700360dac1b68007007600749fd803f010a3e143c68b88807f01247a582210046034200ec01b000e2d0400c803b0bfa3e4c1ae932d206e505c1b5836d0a820bdc188811702460074964803f1e964054068831f008e175c257906a803b45b4410801c807f006c003836d05ee045c18881251682006401d85fd1f260d74996941706d64b247a5901501a2020c0d5866d007e09d442d88530f62215a01fc5ab008100ee5a0803f007626ac9fd81250c0e46ac624855309d250f201fc35d282e2d042a082f7062204940918cad007e181c8d5861918920c7c0d28599103a165c04180b525aa1e9c80a81eb0b06053a01fc36b0b2a188c038866d0fba50ec1e582668033006c1b2800700323bbc0364019809a006400d8007023a0bdc01f836b228a045c092830f06564af41b69387195a01b410e91e10c064b0c0cd810b10ee1d6c01280ab0a06141434f863f0f5d01b6003812500360bdc00c836b228a0c3c08b811d257a048c0269017099e137c64f8094807f013400c801b000e047417b85cf00ee0494656806d043a0d7401f869903364b0c43b810b176203f4059906900f900fe00d8007023a006403b82f706ba01b410e830f009a498401f80b309ca1deca1387e9288d00fe003812500ee0064036821d00360bdc656830f0246173c08e9261016600fc8348667284e061c0568cdb0146045c2ab819d01f21f6c03e40ada8ce1eba036c007024a006c17b8cad0246173c026806d193e1e5a051cff70f5d01de02680190036001c08e82f70a822d04303821d022e0c3c67792b72579013600d83650032001c00d804d06d640dc87485fb2092184c29d836d0d3e05c489882c4809b001c82880070246049400d85cf05ee32b402680e300db00644d5901709be01b2026c01b00ee028c1ae804c8147006403b821d000e048c09281170b9e0a9c01f40778036001c00c812505ee32b41878123022e173c01d811d06ba26ac46382211fd2405c036802306560d2c4ea836d06d64b2482c850512ce03a43d7934f0e5901b600c801b000e047417b80dd025900fe00c801b000e047417b83a102ee04b4036803f116900ee08e82f70a822d042ff93fb02460c3c1108fe90046044c95e401980360d94003801b024a006401d807706d622e481e91e10c06120c172853b2586018c1e59387144101de01d801900361bc400380ad0a7601dc04782bf1a0215c405082af033a47bc2948e0880ef02c400380ad0a76173c01d801900360bdc09283110de232b40519337032602dc82680fd0f5e41a403b40b7852e084496140a380360bdc33692d309ca028a058c23d015b00ec00380a5824a327c4c7403b8032001c00d82f70246045c2ff803b206e40f430991c9054e17c4336839d0f2900ee003801901c6001c00d82f7022e048c00c86f1021a0a9c2e785ff007611dc1d0825d0ae226e200cc00700360bdc0918125023a0064052836b206e3e4c0568cad0162199c0db898f0a76513c8e487e914ce4cdc06892a7025a04d40c984bf0812191467240b180360bdc33684cf015a001c0928019012b220404a40ad800e0064054c1251965029600c80070036049437882eb0b9e32cc05b408b8222523a00cc007003240dc874853b08e1006600c800700360bdc0918117024a1bc408e808b0a764984153866d25a613942e780a3051e0ef2051c01b000e047417b812300da04b2045c007024a263c003812500d71a1c3e08767230e1a5438e403b8036001c08e82f7024a048c08b83110cda1ed4274812d20d2103c20480f520290066003801b05ee048c09286f1023a15041b6801921d201ac8b692d5036e00ec33687cf035501ae003801b00320dac1b687a10eae13c200cc01b06da001c5a082f702460c44378811d05d6173c01d80191f26181c1b5831f0f1a01ac2a987590f3a4704210406b800e2d0400d811d05ee048c1b686f105d6173c01d80190c0e045c1b5878d06220c7c7c98f851e963e7406881470aba) (ReplayFast.packedGroup 6 0x2541b4878c80a3046c09388210cda136c27984f518fa469c00180510b12163c811807b096e157c3c6822f048901ee33684f30b1e16242408003014d014643c83e100ee4efa01ac003067a00147ab91a7061e0c2ca098b71281600d40f9801f018a408c02688d7279a4434098403580060cf4002830b061e4d1c056940b16e2504c8d3801f047a0d9c1b494171e2a1bfc7d28437046a03441f0814f22f203bc07c80fb096e01ec0988035009a31d46a68c911d16396c74d81a300a102b6a058b7128263d5c8d38003015a07cc00f80c52046522402688d7201a4fa478193e5026103160f993bf07e616c41f088d7026202de0678f94815b502c5b88f57234e000c00f80ad0a7e3c1c34d82eb012a124c22b8077047a3c5433685ab0163022c09880af829226da04ad3bf012a3c6422f40ada8162dc48d38003282e053c053d35d2802131a002c30f000901366f08de707de31b2002c005024a0132051c9b5136226944d48847134d01368d3804c813b19043fc404d813a000c002833d014e013427b9302809b027400280a7247e013435e801f0f8a0154057409d800a007c053830b024e027491f8a60809b029c056801f000a000c02680a30a7a407c97540ad8006029c002804d003e4efc051c30b024e0e5470a83b8800b007c0538005206e469c1da80a3015a1af402a92eb203e14ec057c69f020a4a62051c0a7000a40dc1da91a7003e2d04185809d0c86028a056cd5d277d013688083e70d7a2a8a002c01f014e000c18591a70db62dc4a0983e5047202b405781f325d6027402a804d203e40740988004815f029c00f86db16e20f948d3830b25d6027402a86431dea1a7a056cb7107ca469c185860325d6027405787cd015902be30192eb1a6a0272056c649053d0296a1780cb014902ae3388a148153271c0978a1c814f174400186890679029607b82f08147247404e40a1a50647ca04fc0bb208d02766dd93be812b3e349f6921c811f3e4c672408b8262021647088e502e623d2040d489201a0414781407d91c2239411488f480f30b4453840778dda16142aa407391ae23bc06a88e480db26fc09789e680d7150415b8fef014d01961c9840a80bf123c7f1405393da23c44ae89d9260a289a027c04f058e3dba027c9b7059a28e2026d2cd0c9233e2023d0b50d3d00fe6a9840a807714f41584033817a492a010cc6d1bee36fc66b805f1bcd00562fe825f1c7e027c04e801501060c1c9d9875d0066108c2fa401d84ca349a00dc3050b3a50a200cc5370a6100562cd81908027136c063400fa1be001a004c0ed0aa1000617c812302f6000418b400780360d9400e801b000e04740048547001e0d74930400f800e00242a390370032006c17b835d001e028408b8123103e005404782bf0ae2004c0ce82af05e22bac2bd4015822e0bdc10e80b3100e1a9487b40138142151c04782bf0ae2067415791ef111238242948392801f001c004903700360d742a3801905ee0bac00785df00760494091881d01662bac40f823100260c3c9c08053065618a4315836d2592416428288d31dda026c2eb872d0f0a1f6c20583a30d924aec8708a148027006c00c8231000e002481b91c10dc64e02007c0090032006c003811d05ee003c08b8123103a22c440f8231257a0c3c8e086e31b6a3e4a007c0070036006417b8117024a048c40f83cb0442006c00c8007024a0bdc08b8123103e3c54352881d0f6a002408e8311001e3fdc80a80f508bd003e0038009206e045c09181250032006c17b881f0796126c40e83490d923c5483487b506ba1ebc2eb840b092601ac04590e50ae5002600e801b000e047400780090a76478400a8009000e045c01080130036002400c82f7000e003c0918117103e139468188b1043a08c42738c4f230e28ea009c01b0012006417b8007001e048c08b881f09ca340c08e853b002605947fb819d06da220c8d383eb024a47841ae85a107fe088c8c380af1475004e00d8019000e003c0048117024622c411882f7024a087440e947306ba02a44408a3b02620b0c0644009801e007400c801b000e047417b80090bbe004c1b5835d270e46ac30c860328a611ec1b68d3919560874961810b007e02d40fb830f10061ef4a1b8f2b0f3e007c26293be807f180c9c3843f0eb640ea009c00f003a006c003811d002600561ae808724c21a645d8401380120064003881d0036003c17b85df016608c4681830f28e60292004c00f003a006400d8007023a0bdc00491ab28a611ec1b681050ade00547ce80c3091612046a2801f20ce4efa004c01d0032006c003811d05ee00240088025016a030c09281ab19563e74264866d02a22e0c2d4840a8013003c00e80190036001c08e82f706ba004c10e803f022e20741878cad01664af402390690012175c205804d009e02e4947404f828a0efc3de404d839a1be444a404981321962023d06901b6035a01fc125000d004e00d835d001e007400c8007023a0bdc1888125022e048c40e881f0f6a0f2c274906926de18a431586230df605f43d785d708161b4c26480ef052d003e00e80190036001c08e82f706ba004c29d811724c20084007803f024620747f481a4807f0bdc188831f103a0692010c0070a76006400d82f702462baa007c0070036047408b82f7001e048c1878576801f007400d835d05ee))) (q (q (ReplayFast.packedGroup 6 0x18fc15987e4810f0c2c1ca83310676502c91c923f00ba0ccc2e8405d89ae0172042c6951e49020e022813a8083021c020401789c2005a040c1c9183e195a02bc0310836015a03fc605057e1f8414f401d85f24044092801d18f9005647c8837002a0b0c16b891280c30bfc030407d8a7e044a01ac0350d3d01ee344800680073d5400140778c160b4403f4073802a1fdc3f5407190265092036c47f07f61ee2035d1930d35019e0d881f6807f00fc46e40238b1a3dd400786890d1a001401185090a1e138c7f940299c6e398c1218c9a8047008c44d868d00521384285815d035e0c740a140618a4e4cd202fcde718da0fc46f7405d80b60166198805880b71a34003405986760012027c04f16a627b41658a5680af0a9411f8132809327b40e58a2c808b1014979403f98d2071c68e8b4a806f002c13540358a021ee2017c0bb01720dba011c5ad2265000600285cb0b920ce41f5830b061e4d1c01092c7006a018482690151fee101c1ff84050fb600f405d80d3047601140c4811709e2019c90a800b00020c5c08282ab004600bc50f80370dc21b943b386ab21f228645018a13135e4a3416b403782aa054c05481cb00d9008e0118917007e00dc931893a806f0b4416388fe8047008c01f9319009243e43b786e902a613f4719823f1c1d008e0118e5b1cc2398c67580371cbd011601e87db1fee01845b8941310a22a54094834f0b3e03fc2f588370bde015c02d804511ae0162017c8ef005e021202ccde11b7e379c6db805d1bed01160228933125e13444a2891709de46cc39b405780ae23c420c8945122e4c04349893480af011450f80570dc21b9c3b3873f21f2256450c89e5038a306a02bc15502a601b409781c512a50116022805721f201246c78dcd1cb639847318ceb071610ec0c5809080af1dbc3a086e902a604bc5628737152d012602482d105962942024ca6b058e2cb2022c0231b1e29bc6e68e691cc2381c7128e5f03420ab402b403f9c2e399411f8e3a806b0c2c01092c7268e0c3c00285cb0b920ce4a12836706d201e401a805f008a048c90a8cad007e102c249804921c602c2024c30f00ce064c0cd80492259011603c803503e6011409888d711d623b46108058808b01e401a81f30262235c022405f80f20da41b382eb016e01c400a92e1127100d636e84f1081632b429f803480930a3434d40458262287c68f812f139100d6a098b71195a36b47f7859e80430ce401a8021268e0c3c185800506720114024805f11c623ac11588ec80bf17242e58073284a04c201fd283007d01262e485cb00e601e4a12813100be01242a38eef1dda3fbc0518f9319ca115c22d840a809301cc03c8cad0092102c03b806a80f341a454f407781de1324066836e80d705240518067853e0a5c87f872c80bf01cc0cc819725064a9c01f8eef1fde023c0514045800a172418580210a82011411e8123061e0ce403b80ab00be020c0cb8555116643ac2a580bb00d6276c50f8059142e280c7758a1080bf2d0408b8067081632b4777805f265a0c5203bc0050b920c2c0108541008a045c19c817516825094091830f00ee43ac39682f3026101de5a09425022e065c033840b195a4cb4098407385d602dc77792a700e332b407e840a808b0fe48349227008901260678a5f06a500fe656803e808b102c2c3848b254d008619c8021006b40540379400804300142e48b71153e504c11c9347061e0c2c2e5833907d6011401a840b0926423c010813100e500860f98b71153e504c11c813111ae00842cf92c3152a010c14b8048804304c40388077004101c631386d3026201c403bcde9203a3fba038d13f00930524051403583e62dc4a098239195a36b42cf8af91fde17f422c844b00a644fc7a180350bea1824098804880a7445c028c2b301720bc2024c8d700f9011600285c916e22a7c09b941304724d1c187830b0b960ce411e8f150cda167c85f8cad0816124c03b8de9211e44fc0458035826205244a889b31352269c85989a48067014c50a402380f2294c59c400580060cf43448003067a00147ab8023024a469c187830b281600cc00f80450b624efc01a84c329124854a024035a34e0494a0593bf0412045c0018b4100f63d5c01a80710c0d011600f812528163d5c0918117234e000c0248131008a151c7778eed242a3fbc930881d01be4efc2e184571dce339405188e080930494a058117234e000c5a0854100a2012403dc4a5096e115c3ae806782ea1cb40ec86ed2019017e2a08fef010e3e4c2aa81bf06ce219a024d1a7024a502c2a0805111922d047ab8003282e09242638607009243fc01a40519ade4efa01ac541052e065c04c80668067008c0928003067a0014185940b1eae469c17580b71dde505400f915f277d008e8d3830f000a000c19e80330046030411a80b5010e3d5c17880408067000c19e868900060cf40028f57234e0c3c18580350236049c410866d124631f427a84db2842007c02881f300f6017c6938d33041209943038033204604c446b804c80674efc78c83e10066117a02fc0031eae046c09388211246020408d81271042469c33684f509b64efc2d885ad07c2017c34f407ba79a0a1c9df85b123810146001833d000a0c2c18780350236049c410866d124631f400f942109ea3d5c8d380511a4e34cc13082650c0e) (ReplayFast.packedGroup 6 0x1a3419c80031732089c6df80a51c49005e00a8009000e1a3419c8b1e802b00240038f750d1200442e494250d1a0ce40018499002a005c00e8a97044e38dc07e93c7004100760038689002217243468339169d005e24c84ed0de9005600580070d1200442e48017042a2504003868d06723dd400a87ab0e4a241448b80770dee250c039890a802b126413886f505ae38e489c82c30c122464802869f002a09648214017800e1a242e4868d06723dd44a08905122e0b4400b400b800e1a34187800a802f091c16b870d0f65002e00180070d1a0ce47ba868900221724a1282eb0016005c09281f30262235c0278dcc802f002c003868d0672000c1758f750d1200442e49425026228b40038f750d1200442e4942500161a3419c800305d604c40048a09000e1a3419c80031eea1a2400885c9284a002c1758131147223c400e80090932398c94883fb14be005a00ec0070d1a0ce4001804e803726b416689e2802f001c346833900063dd4a1282eb026201043448fd70002143c21f80ef015d002e003868d0672405405d8f7500de1a2400885c9016a0ffc01e80bd0026008c005942500022d94059801b005d004e003868d0616006434480110b923dd400187c50236004c5b48939003a0c5a009c00706720dba004c0070d1a3f5c003868d00121a247ba801700220ffc04180890032488c0098023807a504c5b1800080271f1400985431fde10da004c0070d1a006434480110b92000c18580090f8a40c464480790816128c9bb80468013001c3468339002e07cc011830b061e235c0018a3900321a2400885c91eea04dc00083d5001200946e6802724f226d2004d32d0011009e003868d0672000c51c80ab0d123dd4000830b061e0b0c0128c210e861eec8ca87390ed2152c60d8f111b35009603f83e9250e256c12f82590bd61f92011c0070d1a0ce400b80191eea1a2400885c9284a008c187830b208204dc00083d50262002634d853900060bac004882500a5002600182eb056a47c43fc845f0012014a011c0070d1a0ce49968f750d1200442e4942500430c3c0984017800e3bbc346833920a248547c985470a36000c776932d003204947ba868900221724a1283eb061e0c2c08b81230042005c033847907aa00b48f8804704264704041856d190201b4013845f0542065c0118025026223c2012c1310091008e63188f11bc20f146f78d1f18da37ac7278d71007211ac0d380e08033001c7ba868900221724a12868d06720fe4187830b1fae012c00c83b1000250b49998c8102523bbc2a3921520a2146c7c982130ef900660038f750d1a3f5c185830f00221a2420083f9008a1724a1283eb0672000c656812509ea13dc0f9942d0cda1a6c00c802311b200941618c6b18c600c405483c50fc631b46df822d03b6015a018cc591a2e345468d803100d217040fd86b51a4a1bf42f1821b04e2181a012cdcd000e1a3419c800305d602dc2ff82b51bee00945f5860b17d900960128997146e2e6c5a8849907050096348860b132a2d3c0408b988047001c346830b195a049419c88d911e2001c3468011061632b43448f75067204940f985c9284a009200cc0070d1a00441858cad09ee1a6c27a868907f23dd4a168339024a07cc7eb830f008a1724a128003007e008c16182eb016e01442ff80470ade00640b4894500660de439c86f3079a2662019cb3907fa2a6a013ceef20a2002a012c94106462412011c1f3147200fc631401f92ba27244f68a2d22d2289a008c011000e1a2400f8f750d1a00144378339004615948d3800306163f5c08b8087004a4efc28784c30142132c776921501364fbc39640258bbe21bc2d680348017001c34683391eea002c1b74023800e1a2400185d10046001c346833903e63dd40028689000621bc00f830f0616469c043833300ba504c46c83f3279a132c9f28c628047001c346833903e63dd4002868911ae007c008830b234e021c199804d0a024c32008c0072846000e003862f0006016c19d83310122004403d85cb0b8a001400f9425270e008c0f9802711ae00940198def1b6e37346df82a5006e0b4c9798cd71bc21104049403780be416c1f94033800e016c19d8003002201ec19885cb000a008c013863d271a00dc3f2809f247e00ca01bc00700b60cc419d807b0b96001431e8b85271a190c011801106ce0be4808869b011e129ca16805d0a91008e2e585590fba18f40114027800e01ec2e5801f00b60cc419d80050006009c01b864901160be40478087277d00de003805b066201ec2e29425012204c4013c00700b60cec03d85cb234d0096003807b0b96007c02d83310676000c324808b275a017c17c808e8023025481b8091000e016c198833b0006015434d80370a8a004401280b5017e0304061901125aa3e740cf87e5004e18f42e5889b11f5015600380550d11019e2b292c880ab17ec34c8095206e001c02d83310676000c2e586430c7200148d3812520d623ec34f800b005e023c885806700d500de0038689206e016c18580070d361514656812306623f5c0388b41012a024419d85cb0002023c03a801f16ca32049c3805511f602cc3a485f1013e00dc1094095a06e024402d80070c0641b45af830b11720274826807b0b96023c47d4091861e016a047c00700b60cc419d8005270e41a47ab83e28117)) (q (ReplayFast.packedGroup 4 0x24007942528323dfc3ee80048013001c86f8003000e1a2400885c90032002400a800b024a1f140098aff002e2fac51691650dee1c9439d8737132205ac5ec40178012002c0098aff000e00643e2812511761a3419c80151eea1a2400885c9284a27ac5a48979167a089c0b58d7e8017001c004868d06722d1c0048015000e1a2400885c90006002c57f8a2d0d2a2ebc338937311320b445f9400b801228b400a80090016001c34480110b921a340018bef17d601dc00e8bec802b001c0048f75157900260018015000e1a3419c8b53002a000c00481cb1289002600a8003000e3dd45628003002a28e40048019000e3dd434480110b9250943468339173a2fec1138dbf1c6206c4052934f03ee4a4401480eb0882338200ac00b0012001c34480110b921a3419c801511e2005c00f8671146a27b4024822d010a182430589d90d3e28dc17c85ff04be435c35480610be9007e00a8019000e1a3419c8f75142a04943e28013003e276200ec30f00e5004e003868d061e002c17c812720220d9c1b480190f8a049400480071eea1a2400885c9284a1a3419c8003199634cc27c866d0e261a641cd8013017a02dc96d40178012282400ac009002a005c00e81cb1255007600a8009000e3dd4554801705a2005400480071eea1a2400885c9284a) (q (ReplayFast.packedGroup 3 0x16c007868900b228141989343024a001419c8003016a02ec05c803b1dfe03ac078813111e2287c006804f139226dc4ae8a09025e32c2006c00900020c94003805b0d1201642e480b507be00ac54f80b9017600ec07880eb00063bfc25e81250a7a08f48bb82971a6601940314001800e0004344400b800e016c84786888003001c02d833906620024007823d0006001400081e30ab21f7480586091fae504c5b881371e22143c9b18103022601f46d685ad223a226c77c80430d3218b41fd85f70b1a1dac7ec8097026228e4005804f1cc610ec72d400b93c6006c006400180b6001c198800f00010016003805b0662) (ReplayFast.packedGroup 2 0x2d830f000e0024007805b0d12001419c823d000214f4192812500b2281400181b3278e002c098800d202220b440688431066205c41d400d8002016c0038009064a016400786890672049429e8003036610048798667024e0c2c25480050aaa02342af875e8007001c0048001064a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok31915 : (runProg 6 (evenMask 217) (s31915,get4 s31915 0) p31915).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.H2 := by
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
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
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
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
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
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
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
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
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
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z578 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z584 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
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
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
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
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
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
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z865 := (m.upC 17 0 [16, 19, 21] (by decide))
  have Z876 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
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
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1050 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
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
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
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
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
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
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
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
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1739 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1802 := (m.upC 34 1 [32, 38, 42] (by decide))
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
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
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
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1908 := (m.upC 36 1 [38, 32, 44] (by decide))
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
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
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
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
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
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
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
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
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
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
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
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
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
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2746 := (m.upC 52 1 [53, 54, 48] (by decide))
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
  have Z2806 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2807 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2812 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2813 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2821 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2853 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2854 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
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
  have Z2933 := (m.upC 56 0 [57, 58] (by decide))
  have Z2935 := (m.upC 56 0 [57, 48] (by decide))
  have Z2936 := (m.upC 56 0 [57, 40] (by decide))
  have Z2938 := (m.upC 56 0 [58, 60] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2943 := (m.upC 56 0 [60, 40] (by decide))
  have Z2944 := (m.upC 56 0 [60, 24] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2961 := (m.upC 56 1 [48, 40] (by decide))
  have Z2962 := (m.upC 56 1 [48, 24] (by decide))
  have Z2963 := (m.upC 56 1 [40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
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
  have Z3211 := (m.sepC 62 (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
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
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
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
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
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
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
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
  have Z3895 := (m.poolC true [11] [2, 4] 1 0 (by decide))
  have Z3903 := (m.poolC true [19] [2, 4] 1 0 (by decide))
  have Z3939 := (m.poolC true [42] [2, 4] 1 0 (by decide))
  have Z3947 := (m.poolC true [47] [2, 4] 1 0 (by decide))
  have Z3958 := (m.poolC true [52] [2, 4] 0 1 (by decide))
  have Z3978 := (m.poolC true [11, 19] [2] 1 0 (by decide))
  have Z3980 := (m.poolC true [11, 19] [4] 0 1 (by decide))
  have Z3982 := (m.poolC true [11, 21] [2] 1 0 (by decide))
  have Z3990 := (m.poolC true [11, 26] [2] 1 0 (by decide))
  have Z3994 := (m.poolC true [11, 28] [2] 1 0 (by decide))
  have Z3998 := (m.poolC true [11, 31] [2] 1 0 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4018 := (m.poolC true [11, 44] [2] 1 0 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4026 := (m.poolC true [11, 49] [2] 1 0 (by decide))
  have Z4028 := (m.poolC true [11, 49] [4] 0 1 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4038 := (m.poolC true [11, 55] [2] 1 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4050 := (m.poolC true [13, 19] [2] 1 0 (by decide))
  have Z4052 := (m.poolC true [13, 19] [4] 0 1 (by decide))
  have Z4054 := (m.poolC true [13, 21] [2] 1 0 (by decide))
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4062 := (m.poolC true [13, 26] [2] 1 0 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4074 := (m.poolC true [13, 35] [2] 1 0 (by decide))
  have Z4080 := (m.poolC true [13, 37] [4] 0 1 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4086 := (m.poolC true [13, 42] [2] 1 0 (by decide))
  have Z4090 := (m.poolC true [13, 44] [2] 1 0 (by decide))
  have Z4098 := (m.poolC true [13, 49] [2] 1 0 (by decide))
  have Z4102 := (m.poolC true [13, 50] [2] 1 0 (by decide))
  have Z4110 := (m.poolC true [13, 55] [2] 1 0 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4124 := (m.poolC true [19, 21] [4] 0 1 (by decide))
  have Z4130 := (m.poolC true [19, 26] [2] 1 0 (by decide))
  have Z4132 := (m.poolC true [19, 26] [4] 0 1 (by decide))
  have Z4136 := (m.poolC true [19, 28] [4] 0 1 (by decide))
  have Z4138 := (m.poolC true [19, 31] [2] 1 0 (by decide))
  have Z4142 := (m.poolC true [19, 35] [2] 1 0 (by decide))
  have Z4146 := (m.poolC true [19, 37] [2] 1 0 (by decide))
  have Z4148 := (m.poolC true [19, 37] [4] 0 1 (by decide))
  have Z4150 := (m.poolC true [19, 41] [2] 1 0 (by decide))
  have Z4154 := (m.poolC true [19, 42] [2] 1 0 (by decide))
  have Z4156 := (m.poolC true [19, 42] [4] 0 1 (by decide))
  have Z4160 := (m.poolC true [19, 44] [4] 0 1 (by decide))
  have Z4162 := (m.poolC true [19, 47] [2] 1 0 (by decide))
  have Z4166 := (m.poolC true [19, 49] [2] 1 0 (by decide))
  have Z4168 := (m.poolC true [19, 49] [4] 0 1 (by decide))
  have Z4170 := (m.poolC true [19, 50] [2] 1 0 (by decide))
  have Z4178 := (m.poolC true [19, 55] [2] 1 0 (by decide))
  have Z4182 := (m.poolC true [19, 59] [2] 1 0 (by decide))
  have Z4206 := (m.poolC true [21, 35] [2] 1 0 (by decide))
  have Z4216 := (m.poolC true [21, 41] [4] 0 1 (by decide))
  have Z4218 := (m.poolC true [21, 42] [2] 1 0 (by decide))
  have Z4220 := (m.poolC true [21, 42] [4] 0 1 (by decide))
  have Z4230 := (m.poolC true [21, 49] [2] 1 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4318 := (m.poolC true [26, 31] [2] 1 0 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4338 := (m.poolC true [26, 44] [2] 1 0 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4346 := (m.poolC true [26, 49] [2] 1 0 (by decide))
  have Z4348 := (m.poolC true [26, 49] [4] 0 1 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4386 := (m.poolC true [28, 42] [2] 1 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4400 := (m.poolC true [28, 49] [4] 0 1 (by decide))
  have Z4406 := (m.poolC true [28, 52] [2] 1 0 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4414 := (m.poolC true [28, 59] [2] 1 0 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4446 := (m.poolC true [31, 49] [2] 1 0 (by decide))
  have Z4448 := (m.poolC true [31, 49] [4] 0 1 (by decide))
  have Z4450 := (m.poolC true [31, 50] [2] 1 0 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4492 := (m.poolC true [35, 49] [4] 0 1 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4500 := (m.poolC true [35, 52] [4] 0 1 (by decide))
  have Z4502 := (m.poolC true [35, 55] [2] 1 0 (by decide))
  have Z4503 := (m.poolC true [35, 55] [4] 0 0 (by decide))
  have Z4518 := (m.poolC true [37, 42] [2] 1 0 (by decide))
  have Z4532 := (m.poolC true [37, 49] [4] 0 1 (by decide))
  have Z4534 := (m.poolC true [37, 50] [2] 1 0 (by decide))
  have Z4546 := (m.poolC true [37, 59] [2] 1 0 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4556 := (m.poolC true [41, 42] [4] 0 1 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4574 := (m.poolC true [41, 52] [2] 1 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4598 := (m.poolC true [42, 49] [2] 1 0 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4610 := (m.poolC true [42, 55] [2] 1 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4616 := (m.poolC true [42, 59] [4] 0 1 (by decide))
  have Z4642 := (m.poolC true [44, 59] [2] 1 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4680 := (m.poolC true [49, 52] [4] 0 1 (by decide))
  have Z4682 := (m.poolC true [49, 55] [2] 1 0 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4698 := (m.poolC true [50, 55] [2] 1 0 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4722 := (m.poolC true [55, 59] [2] 1 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z4733 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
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
  have Z4759 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [11, 19, 49] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [11, 19, 52] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [11, 21, 52] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [11, 28, 49] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [11, 28, 50] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [11, 31, 52] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [11, 35, 50] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [11, 35, 52] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [11, 44, 50] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [11, 44, 52] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [11, 49, 52] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [11, 50, 52] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [13, 19, 52] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [13, 35, 52] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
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
  have Z5089 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [19, 26, 52] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [19, 28, 49] [] 0 0 (by decide))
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
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [19, 35, 52] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [19, 41, 52] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [19, 42, 49] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [19, 42, 52] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [19, 44, 49] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [19, 44, 52] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [19, 47, 52] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [19, 49, 52] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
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
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [35, 42, 50] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [35, 52, 55] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 52] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 52] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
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
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z6015 := (m.poolC false [3, 43] [60] 0 0 (by decide))
  have Z6095 := (m.poolC false [5, 51] [60] 0 0 (by decide))
  have Z6189 := (m.poolC false [10, 23] [57] 0 0 (by decide))
  have Z6195 := (m.poolC false [10, 27] [60] 0 0 (by decide))
  have Z6219 := (m.poolC false [10, 43] [60] 0 0 (by decide))
  have Z6241 := (m.poolC false [12, 18] [57] 0 0 (by decide))
  have Z6255 := (m.poolC false [12, 27] [60] 0 0 (by decide))
  have Z6269 := (m.poolC false [12, 36] [57] 0 0 (by decide))
  have Z6305 := (m.poolC false [15, 23] [57] 0 0 (by decide))
  have Z6309 := (m.poolC false [15, 27] [57] 0 0 (by decide))
  have Z6333 := (m.poolC false [15, 43] [57] 0 0 (by decide))
  have Z6335 := (m.poolC false [15, 43] [60] 0 0 (by decide))
  have Z6341 := (m.poolC false [15, 51] [57] 0 0 (by decide))
  have Z6405 := (m.poolC false [18, 23] [57] 0 0 (by decide))
  have Z6411 := (m.poolC false [18, 27] [60] 0 0 (by decide))
  have Z6435 := (m.poolC false [18, 43] [60] 0 0 (by decide))
  have Z6443 := (m.poolC false [18, 51] [60] 0 0 (by decide))
  have Z6455 := (m.poolC false [20, 27] [60] 0 0 (by decide))
  have Z6493 := (m.poolC false [23, 27] [57] 0 0 (by decide))
  have Z6495 := (m.poolC false [23, 27] [60] 0 0 (by decide))
  have Z6517 := (m.poolC false [23, 43] [57] 0 0 (by decide))
  have Z6519 := (m.poolC false [23, 43] [60] 0 0 (by decide))
  have Z6525 := (m.poolC false [23, 51] [57] 0 0 (by decide))
  have Z6527 := (m.poolC false [23, 51] [60] 0 0 (by decide))
  have Z6543 := (m.poolC false [27, 34] [60] 0 0 (by decide))
  have Z6555 := (m.poolC false [27, 43] [60] 0 0 (by decide))
  have Z6561 := (m.poolC false [27, 51] [57] 0 0 (by decide))
  have Z6563 := (m.poolC false [27, 51] [60] 0 0 (by decide))
  have Z6567 := (m.poolC false [27, 54] [60] 0 0 (by decide))
  have Z6615 := (m.poolC false [33, 43] [60] 0 0 (by decide))
  have Z6639 := (m.poolC false [34, 43] [60] 0 0 (by decide))
  have Z6657 := (m.poolC false [36, 43] [57] 0 0 (by decide))
  have Z6659 := (m.poolC false [36, 43] [60] 0 0 (by decide))
  have Z6675 := (m.poolC false [39, 43] [60] 0 0 (by decide))
  have Z6695 := (m.poolC false [43, 51] [60] 0 0 (by decide))
  have Z6699 := (m.poolC false [43, 54] [60] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 23, 46] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 36, 46] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 43, 54] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [10, 12, 39] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 43] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [10, 12, 51] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [10, 12, 54] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 54] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [10, 18, 20] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 20, 27] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 20, 43] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [10, 20, 51] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 36, 43] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [10, 36, 51] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [10, 39, 54] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [12, 15, 54] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [12, 17, 43] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [12, 18, 43] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [12, 18, 51] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 20, 43] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 23, 27] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 23, 43] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [12, 23, 51] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [12, 34, 43] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [12, 34, 54] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 36, 39] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 36, 43] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 39, 43] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 43, 54] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 20, 27] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 20, 43] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 20, 51] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 36] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 36, 39] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 36, 43] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 36, 51] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 46, 51] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 20, 43] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 23, 54] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 36, 43] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [20, 34, 43] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [20, 36, 43] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [20, 39, 43] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [23, 36, 43] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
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
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [34, 36, 39] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 36, 43] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [34, 36, 46] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [36, 39, 43] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [36, 39, 46] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [36, 43, 46] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [36, 43, 54] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [36, 51, 54] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [43, 46, 54] [] 0 0 (by decide))
  intro h28 h30 h44 h46 h50 h52 h54 h64 h74 h84 h90 h94 h95 h108 h114 h123 h127 h128
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := negOk (f:=f) (i:=54) (fun eq => h54 ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u74 := posOk (f:=f) (i:=74) ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mpr h74)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := posOk (f:=f) (i:=95) ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mpr h95)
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
  have u31 := (R u95 Z1553 95)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u63 := (R u127 Z3211 127)
  have u122 := (R u126 (R u121 (R u90 Z2998 90) 121) 126)
  have u125 := (R u127 (R u126 (R u121 Z3151 121) 126) 127)
  have good : Claims4 f s31915 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),(R (R Z4026 u50 50) u114 114),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u65 Z840 65),(R Z5136 u84 84),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1856,(R (R Z5858 u50 50) u114 114),Z1856,Z1856⟩,⟨(R u126 Z2812 126),(R (R Z7508 u44 44) u108 108),(R u126 Z2812 126),(R u126 Z2812 126)⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),Z4422,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R (R Z1102 u30 30) u54 54),(R (R Z5299 u50 50) u114 114),(R (R Z1102 u30 30) u54 54),(R (R Z1102 u30 30) u54 54)⟩,⟨(R u71 Z2012 71),(R Z6816 u52 52),(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨(R (R (R Z3092 u44 44) u52 52) u64 64),(R Z7762 u28 28),(R (R (R Z3092 u44 44) u52 52) u64 64),(R (R (R Z3092 u44 44) u52 52) u64 64)⟩⟩,⟨⟨(R u1 Z398 1),Z4782,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u121 Z1276 121),Z5570,(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2226,(R (R Z7023 u44 44) u108 108),Z2226,Z2226⟩,Z3498⟩,⟨⟨Z647,Z4989,Z647,Z647⟩,⟨(R u95 Z1640 95),Z5698,(R u95 Z1640 95),(R u95 Z1640 95)⟩,⟨Z2484,(R Z7330 u52 52),Z2484,Z2484⟩,Z3756⟩⟩,⟨⟨⟨(R u65 Z28 65),Z4090,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R (R Z913 u84 84) u114 114),(R Z5161 u84 84),(R (R Z913 u84 84) u114 114),(R (R Z913 u84 84) u114 114)⟩,⟨Z1899,(R (R Z6335 u44 44) u108 108),Z1899,Z1899⟩,⟨(R u127 Z2860 127),(R (R Z7574 u44 44) u108 108),(R u127 Z2860 127),(R u127 Z2860 127)⟩⟩,⟨⟨Z293,Z4546,Z293,Z293⟩,⟨Z1129,Z5447,Z1129,Z1129⟩,⟨Z2055,(R (R Z6878 u44 44) u108 108),Z2055,Z2055⟩,⟨Z3318,Z7820,Z3318,Z3318⟩⟩,⟨⟨(R u90 (R u74 Z482 74) 90),Z4842,(R u90 (R u74 Z482 74) 90),(R u90 (R u74 Z482 74) 90)⟩,⟨(R u95 Z1373 95),Z5605,(R u95 Z1373 95),(R u95 Z1373 95)⟩,⟨Z2330,Z7199,Z2330,Z2330⟩,Z3572⟩,⟨⟨(R u7 Z707 7),Z5052,(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1706,Z5745,Z1706,Z1706⟩,⟨Z2613,(R (R Z7379 u44 44) u108 108),Z2613,Z2613⟩,Z3823⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z4156 u84 84),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z973,(R Z5190 u84 84),Z973,Z973⟩,⟨Z1937,(R (R Z6563 u28 28) u52 52),Z1937,Z1937⟩,⟨Z2914,(R Z7633 u28 28),Z2914,Z2914⟩⟩,⟨⟨(R u71 Z325 71),Z4644,(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R u95 (R u71 Z1175 71) 95),(R (R Z5494 u50 50) u114 114),(R u95 (R u71 Z1175 71) 95),(R u95 (R u71 Z1175 71) 95)⟩,⟨Z2076,Z6918,Z2076,Z2076⟩,⟨Z3375,(R (R (R Z7844 u44 44) u52 52) u108 108),Z3375,Z3375⟩⟩,⟨⟨Z538,(R (R Z4889 u50 50) u114 114),Z538,Z538⟩,⟨Z1464,Z5628,Z1464,Z1464⟩,⟨(R u126 Z2390 126),(R (R (R Z7253 u28 28) u44 44) u108 108),(R u126 Z2390 126),(R u126 Z2390 126)⟩,Z3619⟩,⟨⟨Z758,(R Z5090 u84 84),Z758,Z758⟩,⟨Z1771,Z5786,Z1771,Z1771⟩,⟨(R Z2664 u123 123),(R Z7421 u52 52),(R Z2664 u123 123),(R Z2664 u123 123)⟩,Z3859⟩⟩,⟨⟨⟨Z141,Z4322,Z141,Z141⟩,⟨Z1060,(R (R Z5262 u50 50) u114 114),Z1060,Z1060⟩,⟨Z1973,(R (R Z6775 u44 44) u108 108),Z1973,Z1973⟩,⟨(R u57 Z2944 57),(R (R Z7719 u44 44) u108 108),(R u57 Z2944 57),(R u57 Z2944 57)⟩⟩,⟨⟨(R u7 Z341 7),(R Z4751 u84 84),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨Z1222,Z5540,Z1222,Z1222⟩,⟨(R u121 Z2123 121),(R (R Z6967 u44 44) u108 108),(R u121 Z2123 121),(R u121 Z2123 121)⟩,Z3433⟩,⟨⟨(R u74 Z584 74),(R Z4919 u84 84),(R u74 Z584 74),(R u74 Z584 74)⟩,⟨(R u127 (R u95 Z1589 95) 127),Z5658,(R u127 (R u95 Z1589 95) 127),(R u127 (R u95 Z1589 95) 127)⟩,⟨Z2438,(R Z7285 u52 52),Z2438,Z2438⟩,Z3690⟩,⟨⟨Z798,(R Z5115 u84 84),Z798,Z798⟩,⟨Z1813,Z5829,Z1813,Z1813⟩,⟨(R Z2744 u54 54),(R (R Z7464 u44 44) u108 108),(R Z2744 u54 54),(R Z2744 u54 54)⟩,Z3895⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z4042,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u65 Z849 65),(R (R (R Z5142 u50 50) u84 84) u114 114),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R Z1865 u108 108),Z5869,(R Z1865 u108 108),(R Z1865 u108 108)⟩,⟨Z2825,(R Z7520 u52 52),Z2825,Z2825⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),Z4450,(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨Z1108,Z5308,Z1108,Z1108⟩,⟨(R u71 Z2019 71),Z6836,(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R (R (R (R Z3118 u108 108) u122 122) u123 123) u128 128),Z7798,(R (R (R (R Z3118 u108 108) u122 122) u123 123) u128 128),(R (R (R (R Z3118 u108 108) u122 122) u123 123) u128 128)⟩⟩,⟨⟨(R u74 (R u65 Z422 65) 74),Z4816,(R u74 (R u65 Z422 65) 74),(R u74 (R u65 Z422 65) 74)⟩,⟨(R u90 Z1316 90),(R (R Z5575 u50 50) u114 114),(R u90 Z1316 90),(R u90 Z1316 90)⟩,⟨(R (R Z2236 u108 108) u123 123),(R (R Z7033 u44 44) u108 108),(R (R Z2236 u108 108) u123 123),(R (R Z2236 u108 108) u123 123)⟩,Z3506⟩,⟨⟨Z652,Z5019,Z652,Z652⟩,⟨(R u1 Z1663 1),Z5705,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R (R Z2503 u108 108) u128 128),(R (R Z7339 u44 44) u108 108),(R (R Z2503 u108 108) u128 128),(R (R Z2503 u108 108) u128 128)⟩,Z3763⟩⟩,⟨⟨⟨(R u65 Z32 65),Z4114,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z932,(R Z5168 u84 84),Z932,Z932⟩,⟨Z1905,(R (R Z6435 u44 44) u108 108),Z1905,Z1905⟩,⟨(R u127 Z2868 127),Z7587,(R u127 Z2868 127),(R u127 Z2868 127)⟩⟩,⟨⟨Z297,Z4570,Z297,Z297⟩,⟨(R u7 Z1141 7),(R (R Z5458 u50 50) u114 114),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z2061,(R Z6883 u52 52),Z2061,Z2061⟩,⟨Z3333,(R Z7825 u52 52),Z3333,Z3333⟩⟩,⟨⟨(R u74 Z488 74),Z4846,(R u74 Z488 74),(R u74 Z488 74)⟩,⟨(R u95 Z1384 95),Z5610,(R u95 Z1384 95),(R u95 Z1384 95)⟩,⟨Z2339,Z7204,Z2339,Z2339⟩,Z3589⟩,⟨⟨(R u7 Z720 7),(R Z5060 u84 84),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R Z1735 u50 50),Z5759,(R Z1735 u50 50),(R Z1735 u50 50)⟩,⟨Z2642,(R (R Z7388 u44 44) u108 108),Z2642,Z2642⟩,Z3827⟩⟩,⟨⟨⟨(R u74 (R u65 Z69 65) 74),(R (R (R Z4168 u50 50) u84 84) u114 114),(R u74 (R u65 Z69 65) 74),(R u74 (R u65 Z69 65) 74)⟩,⟨(R (R Z994 u28 28) u52 52),(R (R Z5229 u50 50) u114 114),(R (R Z994 u28 28) u52 52),(R (R Z994 u28 28) u52 52)⟩,⟨Z1954,(R (R Z6657 u44 44) u108 108),Z1954,Z1954⟩,⟨Z2923,(R (R Z7663 u44 44) u108 108),Z2923,Z2923⟩⟩,⟨⟨(R u71 Z329 71),(R (R Z4686 u50 50) u114 114),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨Z1194,Z5499,Z1194,Z1194⟩,⟨Z2080,Z6926,Z2080,Z2080⟩,Z3384⟩,⟨⟨Z544,Z4894,Z544,Z544⟩,⟨(R u95 Z1484 95),Z5633,(R u95 Z1484 95),(R u95 Z1484 95)⟩,⟨Z2396,Z7266,Z2396,Z2396⟩,Z3642⟩,⟨⟨Z774,(R (R (R Z5096 u50 50) u84 84) u114 114),Z774,Z774⟩,⟨Z1787,Z5798,Z1787,Z1787⟩,⟨Z2700,(R Z7434 u28 28),Z2700,Z2700⟩,Z3863⟩⟩,⟨⟨⟨Z164,Z4342,Z164,Z164⟩,⟨Z1072,Z5272,Z1072,Z1072⟩,⟨Z1977,(R Z6783 u28 28),Z1977,Z1977⟩,⟨(R u121 Z2962 121),(R (R Z7729 u44 44) u108 108),(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R u71 Z361 71),(R Z4757 u84 84),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R Z1229 u84 84),Z5546,(R Z1229 u84 84),(R Z1229 u84 84)⟩,⟨Z2131,(R Z6982 u28 28),Z2131,Z2131⟩,Z3439⟩,⟨⟨Z599,Z4964,Z599,Z599⟩,⟨(R u127 (R u95 Z1595 95) 127),(R (R Z5674 u50 50) u114 114),(R u127 (R u95 Z1595 95) 127),(R u127 (R u95 Z1595 95) 127)⟩,⟨(R u127 Z2443 127),(R (R Z7289 u44 44) u108 108),(R u127 Z2443 127),(R u127 Z2443 127)⟩,Z3710⟩,⟨⟨Z802,(R Z5119 u84 84),Z802,Z802⟩,⟨Z1817,Z5835,Z1817,Z1817⟩,⟨Z2757,Z7474,Z2757,Z2757⟩,Z3958⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z4056,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u65 Z856 65),(R Z5149 u84 84),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R Z1869 u108 108),(R Z6195 u28 28),(R Z1869 u108 108),(R Z1869 u108 108)⟩,⟨Z2852,(R (R Z7553 u44 44) u108 108),Z2852,Z2852⟩⟩,⟨⟨Z269,(R (R Z4492 u50 50) u114 114),Z269,Z269⟩,⟨Z1115,Z5429,Z1115,Z1115⟩,⟨Z2024,(R (R Z6859 u44 44) u108 108),Z2024,Z2024⟩,⟨(R u62 (R u57 Z3129 57) 62),(R Z7806 u52 52),(R u62 (R u57 Z3129 57) 62),(R u62 (R u57 Z3129 57) 62)⟩⟩,⟨⟨(R u65 Z430 65),Z4826,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R (R (R u90 Z1336 90) u94 94) u122 122),Z5588,(R (R (R u90 Z1336 90) u94 94) u122 122),(R (R (R u90 Z1336 90) u94 94) u122 122)⟩,⟨(R Z2241 u123 123),(R Z7186 u52 52),(R Z2241 u123 123),(R Z2241 u123 123)⟩,Z3519⟩,⟨⟨(R u74 Z679 74),Z5039,(R u74 Z679 74),(R u74 Z679 74)⟩,⟨(R u65 Z1692 65),Z5723,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2507,(R Z7351 u52 52),Z2507,Z2507⟩,Z3787⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z4132 u84 84),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z958,(R Z5175 u84 84),Z958,Z958⟩,⟨Z1920,(R Z6495 u28 28),Z1920,Z1920⟩,⟨Z2888,(R (R Z7608 u44 44) u108 108),Z2888,Z2888⟩⟩,⟨⟨(R u7 Z316 7),Z4590,(R u7 Z316 7),(R u7 Z316 7)⟩,⟨(R u71 Z1161 71),(R (R Z5475 u50 50) u114 114),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨Z2068,Z6906,Z2068,Z2068⟩,⟨Z3341,(R Z7832 u52 52),Z3341,Z3341⟩⟩,⟨⟨Z509,Z4866,Z509,Z509⟩,⟨(R u90 Z1424 90),Z5617,(R u90 Z1424 90),(R u90 Z1424 90)⟩,⟨(R Z2346 u125 125),(R Z7225 u52 52),(R Z2346 u125 125),(R Z2346 u125 125)⟩,Z3595⟩,⟨⟨(R u95 (R u71 Z739 71) 95),(R Z5064 u84 84),(R u95 (R u71 Z739 71) 95),(R u95 (R u71 Z739 71) 95)⟩,⟨Z1749,Z5770,Z1749,Z1749⟩,⟨Z2649,(R (R Z7394 u44 44) u108 108),Z2649,Z2649⟩,Z3831⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z4206,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z1046,Z5237,Z1046,Z1046⟩,⟨Z1962,(R (R Z6699 u44 44) u108 108),Z1962,Z1962⟩,⟨(R Z2929 u128 128),(R (R Z7678 u44 44) u108 108),(R Z2929 u128 128),(R Z2929 u128 128)⟩⟩,⟨⟨(R u71 Z333 71),Z4716,(R u71 Z333 71),(R u71 Z333 71)⟩,⟨Z1200,Z5513,Z1200,Z1200⟩,⟨(R u57 Z2086 57),Z6938,(R u57 Z2086 57),(R u57 Z2086 57)⟩,Z3390⟩,⟨⟨(R (R (R Z569 u10 10) u28 28) u44 44),(R Z4904 u84 84),(R (R (R Z569 u10 10) u28 28) u44 44),(R (R (R Z569 u10 10) u28 28) u44 44)⟩,⟨(R u95 Z1580 95),(R (R Z5639 u50 50) u114 114),(R u95 Z1580 95),(R u95 Z1580 95)⟩,⟨Z2429,Z7272,Z2429,Z2429⟩,Z3649⟩,⟨⟨Z782,(R Z5102 u84 84),Z782,Z782⟩,⟨Z1793,Z5807,Z1793,Z1793⟩,⟨(R (R Z2715 u84 84) u114 114),(R Z7445 u28 28),(R (R Z2715 u84 84) u114 114),(R (R Z2715 u84 84) u114 114)⟩,Z3873⟩⟩,⟨⟨⟨Z189,Z4364,Z189,Z189⟩,⟨Z1076,Z5282,Z1076,Z1076⟩,⟨(R u7 Z1987 7),Z6794,(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R u62 (R u57 Z2971 57) 62),(R (R Z7746 u28 28) u52 52),(R u62 (R u57 Z2971 57) 62),(R u62 (R u57 Z2971 57) 62)⟩⟩,⟨⟨(R u71 Z365 71),(R (R (R Z4762 u50 50) u84 84) u114 114),(R u71 Z365 71),(R u71 Z365 71)⟩,⟨(R Z1233 u84 84),Z5557,(R Z1233 u84 84),(R Z1233 u84 84)⟩,⟨(R (R (R Z2162 u10 10) u44 44) u46 46),(R Z6995 u28 28),(R (R (R Z2162 u10 10) u44 44) u46 46),(R (R (R Z2162 u10 10) u44 44) u46 46)⟩,Z3451⟩,⟨⟨Z625,(R (R Z4973 u50 50) u114 114),Z625,Z625⟩,⟨Z1606,(R (R Z5687 u50 50) u114 114),Z1606,Z1606⟩,⟨Z2454,(R (R Z7303 u44 44) u108 108),Z2454,Z2454⟩,Z3716⟩,⟨⟨Z806,(R Z5125 u84 84),Z806,Z806⟩,⟨Z1825,(R (R Z5841 u50 50) u114 114),Z1825,Z1825⟩,⟨(R Z2766 u125 125),Z7480,(R Z2766 u125 125),(R Z2766 u125 125)⟩,Z3990⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z4074,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z876,(R Z5154 u84 84),Z876,Z876⟩,⟨Z1893,Z6269,Z1893,Z1893⟩,⟨(R u127 Z2856 127),(R (R (R Z7562 u44 44) u52 52) u108 108),(R u127 Z2856 127),(R u127 Z2856 127)⟩⟩,⟨⟨Z287,Z4503,Z287,Z287⟩,⟨(R Z1124 u94 94),Z5439,(R Z1124 u94 94),(R Z1124 u94 94)⟩,⟨Z2044,(R (R Z6870 u44 44) u108 108),Z2044,Z2044⟩,⟨(R u126 Z3207 126),(R (R (R Z7813 u44 44) u52 52) u108 108),(R u126 Z3207 126),(R u126 Z3207 126)⟩⟩,⟨⟨(R u74 Z473 74),Z4834,(R u74 Z473 74),(R u74 Z473 74)⟩,⟨(R (R Z1364 u28 28) u31 31),Z5594,(R (R Z1364 u28 28) u31 31),(R (R Z1364 u28 28) u31 31)⟩,⟨(R Z2318 u46 46),(R Z7192 u28 28),(R Z2318 u46 46),(R Z2318 u46 46)⟩,Z3531⟩,⟨⟨(R u74 Z691 74),(R (R Z5044 u50 50) u114 114),(R u74 Z691 74),(R u74 Z691 74)⟩,⟨(R u65 Z1700 65),(R (R Z5738 u50 50) u114 114),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u121 Z2548 121),Z7370,(R u121 Z2548 121),(R u121 Z2548 121)⟩,Z3803⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z4146 u84 84),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R Z967 u84 84),(R (R (R Z5180 u50 50) u84 84) u114 114),(R Z967 u84 84),(R Z967 u84 84)⟩,⟨Z1924,(R Z6527 u52 52),Z1924,Z1924⟩,⟨Z2905,(R Z7625 u52 52),Z2905,Z2905⟩⟩,⟨⟨(R u71 Z320 71),Z4610,(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R u95 (R u71 Z1169 71) 95),Z5485,(R u95 (R u71 Z1169 71) 95),(R u95 (R u71 Z1169 71) 95)⟩,⟨Z2072,Z6911,Z2072,Z2072⟩,⟨Z3355,(R (R (R Z7838 u44 44) u52 52) u108 108),Z3355,Z3355⟩⟩,⟨⟨Z518,Z4879,Z518,Z518⟩,⟨(R u90 Z1433 90),Z5622,(R u90 Z1433 90),(R u90 Z1433 90)⟩,⟨(R u126 Z2382 126),(R Z7236 u52 52),(R u126 Z2382 126),(R u126 Z2382 126)⟩,Z3615⟩,⟨⟨(R u71 Z746 71),(R Z5068 u84 84),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R Z1761 u114 114),(R (R Z5776 u50 50) u114 114),(R Z1761 u114 114),(R Z1761 u114 114)⟩,⟨Z2658,(R Z7409 u52 52),Z2658,Z2658⟩,Z3837⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R (R Z4230 u50 50) u114 114),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z1053,Z5244,Z1053,Z1053⟩,⟨Z1968,Z6749,Z1968,Z1968⟩,⟨(R u57 Z2936 57),(R (R Z7695 u28 28) u52 52),(R u57 Z2936 57),(R u57 Z2936 57)⟩⟩,⟨⟨(R u7 Z337 7),(R (R Z4745 u50 50) u114 114),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨Z1207,(R (R Z5526 u50 50) u114 114),Z1207,Z1207⟩,⟨(R u121 Z2115 121),(R (R Z6955 u44 44) u108 108),(R u121 Z2115 121),(R u121 Z2115 121)⟩,Z3427⟩,⟨⟨(R u74 Z574 74),(R Z4911 u84 84),(R u74 Z574 74),(R u74 Z574 74)⟩,⟨(R u95 Z1584 95),Z5648,(R u95 Z1584 95),(R u95 Z1584 95)⟩,⟨(R u127 Z2433 127),Z7278,(R u127 Z2433 127),(R u127 Z2433 127)⟩,Z3665⟩,⟨⟨Z788,(R (R (R Z5109 u50 50) u84 84) u114 114),Z788,Z788⟩,⟨Z1799,Z5820,Z1799,Z1799⟩,⟨Z2735,(R Z7450 u28 28),Z2735,Z2735⟩,Z3877⟩⟩,⟨⟨⟨Z194,Z4406,Z194,Z194⟩,⟨Z1088,Z5289,Z1088,Z1088⟩,⟨(R u7 Z1995 7),(R Z6804 u52 52),(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u57 Z3032 57),(R (R (R Z7755 u28 28) u44 44) u108 108),(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨(R u71 Z369 71),Z4771,(R u71 Z369 71),(R u71 Z369 71)⟩,⟨(R u121 (R u90 Z1268 90) 121),Z5562,(R u121 (R u90 Z1268 90) 121),(R u121 (R u90 Z1268 90) 121)⟩,⟨(R (R Z2183 u108 108) u122 122),(R (R Z7012 u44 44) u108 108),(R (R Z2183 u108 108) u122 122),(R (R Z2183 u108 108) u122 122)⟩,Z3471⟩,⟨⟨Z632,Z4984,Z632,Z632⟩,⟨(R (R (R Z1631 u28 28) u31 31) u64 64),(R (R Z5693 u50 50) u114 114),(R (R (R Z1631 u28 28) u31 31) u64 64),(R (R (R Z1631 u28 28) u31 31) u64 64)⟩,⟨(R (R Z2478 u46 46) u64 64),Z7308,(R (R Z2478 u46 46) u64 64),(R (R Z2478 u46 46) u64 64)⟩,Z3735⟩,⟨⟨Z810,(R Z5131 u84 84),Z810,Z810⟩,⟨Z1847,Z5850,Z1847,Z1847⟩,⟨(R Z2771 u125 125),(R Z7488 u52 52),(R Z2771 u125 125),(R Z2771 u125 125)⟩,Z4010⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R (R Z4028 u50 50) u114 114),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u65 Z843 65),(R Z5138 u84 84),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1857,(R (R Z5860 u50 50) u114 114),Z1857,Z1857⟩,⟨(R u126 Z2813 126),(R Z7510 u52 52),(R u126 Z2813 126),(R u126 Z2813 126)⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),Z4434,(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨Z1103,(R (R Z5300 u50 50) u114 114),Z1103,Z1103⟩,⟨(R u71 Z2013 71),(R (R Z6825 u44 44) u108 108),(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨(R (R (R Z3093 u28 28) u52 52) u64 64),(R (R (R Z7763 u28 28) u44 44) u108 108),(R (R (R Z3093 u28 28) u52 52) u64 64),(R (R (R Z3093 u28 28) u52 52) u64 64)⟩⟩,⟨⟨(R u74 (R u65 Z415 65) 74),Z4801,(R u74 (R u65 Z415 65) 74),(R u74 (R u65 Z415 65) 74)⟩,⟨(R u121 Z1277 121),(R (R Z5572 u50 50) u114 114),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2228,Z7024,Z2228,Z2228⟩,Z3500⟩,⟨⟨Z649,(R (R Z4996 u50 50) u114 114),Z649,Z649⟩,⟨Z1649,Z5700,Z1649,Z1649⟩,⟨Z2489,Z7332,Z2489,Z2489⟩,Z3759⟩⟩,⟨⟨⟨(R u65 Z29 65),(R (R Z4098 u50 50) u114 114),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z917,(R Z5162 u84 84),Z917,Z917⟩,⟨Z1900,(R Z6341 u52 52),Z1900,Z1900⟩,⟨(R u127 Z2862 127),(R Z7578 u28 28),(R u127 Z2862 127),(R u127 Z2862 127)⟩⟩,⟨⟨Z294,Z4548,Z294,Z294⟩,⟨(R u7 Z1132 7),(R (R Z5448 u50 50) u114 114),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z2057,(R (R (R Z6879 u44 44) u52 52) u108 108),Z2057,Z2057⟩,⟨Z3319,Z7822,Z3319,Z3319⟩⟩,⟨⟨(R u90 (R u74 Z483 74) 90),(R (R Z4843 u50 50) u114 114),(R u90 (R u74 Z483 74) 90),(R u90 (R u74 Z483 74) 90)⟩,⟨(R u95 Z1378 95),Z5606,(R u95 Z1378 95),(R u95 Z1378 95)⟩,⟨Z2332,(R Z7200 u52 52),Z2332,Z2332⟩,Z3574⟩,⟨⟨(R u7 Z710 7),Z5054,(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1712,Z5748,Z1712,Z1712⟩,⟨Z2632,Z7382,Z2632,Z2632⟩,Z3824⟩⟩,⟨⟨⟨(R u74 (R u65 Z66 65) 74),(R Z4160 u84 84),(R u74 (R u65 Z66 65) 74),(R u74 (R u65 Z66 65) 74)⟩,⟨Z976,(R (R Z5216 u50 50) u114 114),Z976,Z976⟩,⟨(R (R Z1945 u46 46) u54 54),(R Z6567 u28 28),(R (R Z1945 u46 46) u54 54),(R (R Z1945 u46 46) u54 54)⟩,⟨Z2916,(R (R Z7639 u44 44) u108 108),Z2916,Z2916⟩⟩,⟨⟨(R u71 Z326 71),(R (R Z4650 u50 50) u114 114),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨Z1182,(R (R Z5495 u50 50) u114 114),Z1182,Z1182⟩,⟨Z2077,Z6920,Z2077,Z2077⟩,⟨Z3376,(R (R Z7845 u44 44) u108 108),Z3376,Z3376⟩⟩,⟨⟨Z540,(R (R Z4890 u50 50) u114 114),Z540,Z540⟩,⟨(R (R Z1469 u30 30) u31 31),Z5629,(R (R Z1469 u30 30) u31 31),(R (R Z1469 u30 30) u31 31)⟩,⟨(R u126 Z2391 126),(R (R Z7255 u28 28) u52 52),(R u126 Z2391 126),(R u126 Z2391 126)⟩,Z3620⟩,⟨⟨Z759,(R Z5091 u84 84),Z759,Z759⟩,⟨Z1773,Z5791,Z1773,Z1773⟩,⟨(R Z2665 u123 123),(R Z7424 u28 28),(R Z2665 u123 123),(R Z2665 u123 123)⟩,Z3860⟩⟩,⟨⟨⟨Z161,Z4330,Z161,Z161⟩,⟨Z1062,Z5264,Z1062,Z1062⟩,⟨Z1974,Z6779,Z1974,Z1974⟩,⟨(R u57 Z2945 57),(R (R Z7723 u44 44) u108 108),(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨(R u7 Z342 7),(R Z4754 u84 84),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨Z1223,Z5543,Z1223,Z1223⟩,⟨(R u121 Z2125 121),Z6976,(R u121 Z2125 121),(R u121 Z2125 121)⟩,Z3434⟩,⟨⟨(R u74 Z586 74),Z4925,(R u74 Z586 74),(R u74 Z586 74)⟩,⟨(R u95 Z1591 95),Z5659,(R u95 Z1591 95),(R u95 Z1591 95)⟩,⟨(R u127 Z2439 127),Z7286,(R u127 Z2439 127),(R u127 Z2439 127)⟩,Z3691⟩,⟨⟨Z799,(R Z5116 u84 84),Z799,Z799⟩,⟨Z1814,Z5830,Z1814,Z1814⟩,⟨Z2746,(R Z7466 u52 52),Z2746,Z2746⟩,(R Z3903 u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R Z4050 u84 84),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u65 Z851 65),(R Z5145 u84 84),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R Z1866 u108 108),(R (R Z6015 u44 44) u108 108),(R Z1866 u108 108),(R Z1866 u108 108)⟩,⟨Z2826,(R (R Z7529 u28 28) u52 52),Z2826,Z2826⟩⟩,⟨⟨Z247,Z4462,Z247,Z247⟩,⟨Z1109,Z5310,Z1109,Z1109⟩,⟨(R u71 Z2021 71),(R Z6837 u52 52),(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R (R (R Z3119 u122 122) u123 123) u128 128),(R (R Z7799 u44 44) u108 108),(R (R (R Z3119 u122 122) u123 123) u128 128),(R (R (R Z3119 u122 122) u123 123) u128 128)⟩⟩,⟨⟨(R u65 Z424 65),(R (R Z4820 u50 50) u114 114),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u90 (R u74 Z1317 74) 90),Z5579,(R u90 (R u74 Z1317 74) 90),(R u90 (R u74 Z1317 74) 90)⟩,⟨(R (R Z2238 u108 108) u123 123),(R Z7178 u28 28),(R (R Z2238 u108 108) u123 123),(R (R Z2238 u108 108) u123 123)⟩,Z3512⟩,⟨⟨Z654,Z5027,Z654,Z654⟩,⟨(R u1 Z1666 1),(R (R Z5711 u50 50) u114 114),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R Z2504 u128 128),(R Z7343 u28 28),(R Z2504 u128 128),(R Z2504 u128 128)⟩,Z3764⟩⟩,⟨⟨⟨(R u65 Z33 65),Z4116,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z938,(R Z5170 u84 84),Z938,Z938⟩,⟨Z1908,(R Z6443 u52 52),Z1908,Z1908⟩,⟨(R u127 Z2869 127),(R Z7591 u28 28),(R u127 Z2869 127),(R u127 Z2869 127)⟩⟩,⟨⟨Z298,Z4574,Z298,Z298⟩,⟨(R u7 Z1145 7),Z5462,(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨Z2062,Z6902,Z2062,Z2062⟩,⟨Z3335,(R (R Z7827 u44 44) u108 108),Z3335,Z3335⟩⟩,⟨⟨Z493,(R (R Z4853 u50 50) u114 114),Z493,Z493⟩,⟨(R Z1391 u123 123),(R (R Z5611 u50 50) u114 114),(R Z1391 u123 123),(R Z1391 u123 123)⟩,⟨(R Z2342 u125 125),(R (R Z7211 u44 44) u108 108),(R Z2342 u125 125),(R Z2342 u125 125)⟩,Z3591⟩,⟨⟨(R u7 Z723 7),(R Z5061 u84 84),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1739,(R (R Z5762 u50 50) u114 114),Z1739,Z1739⟩,⟨Z2643,(R Z7390 u52 52),Z2643,Z2643⟩,Z3828⟩⟩,⟨⟨⟨(R u74 (R u65 Z70 65) 74),(R Z4170 u84 84),(R u74 (R u65 Z70 65) 74),(R u74 (R u65 Z70 65) 74)⟩,⟨Z1023,Z5231,Z1023,Z1023⟩,⟨Z1955,(R (R Z6659 u44 44) u108 108),Z1955,Z1955⟩,⟨(R Z2925 u128 128),Z7668,(R Z2925 u128 128),(R Z2925 u128 128)⟩⟩,⟨⟨(R u71 Z330 71),(R (R Z4688 u50 50) u114 114),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨Z1195,Z5501,Z1195,Z1195⟩,⟨Z2081,Z6927,Z2081,Z2081⟩,Z3385⟩,⟨⟨Z545,Z4896,Z545,Z545⟩,⟨(R u95 Z1485 95),Z5635,(R u95 Z1485 95),(R u95 Z1485 95)⟩,⟨Z2401,Z7267,Z2401,Z2401⟩,Z3644⟩,⟨⟨Z777,(R Z5098 u84 84),Z777,Z777⟩,⟨Z1788,(R (R Z5803 u50 50) u114 114),Z1788,Z1788⟩,⟨Z2709,Z7437,Z2709,Z2709⟩,Z3864⟩⟩,⟨⟨⟨Z182,(R (R Z4346 u50 50) u114 114),Z182,Z182⟩,⟨Z1073,Z5274,Z1073,Z1073⟩,⟨(R u7 Z1981 7),Z6788,(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R u121 Z2963 121),(R Z7742 u28 28),(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R u71 Z362 71),(R Z4758 u84 84),(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R Z1230 u84 84),Z5547,(R Z1230 u84 84),(R Z1230 u84 84)⟩,⟨Z2136,(R (R Z6988 u44 44) u108 108),Z2136,Z2136⟩,Z3443⟩,⟨⟨Z609,Z4969,Z609,Z609⟩,⟨(R u127 (R u95 Z1597 95) 127),Z5675,(R u127 (R u95 Z1597 95) 127),(R u127 (R u95 Z1597 95) 127)⟩,⟨(R u127 Z2444 127),(R Z7292 u52 52),(R u127 Z2444 127),(R u127 Z2444 127)⟩,Z3712⟩,⟨⟨Z803,(R Z5120 u84 84),Z803,Z803⟩,⟨Z1818,(R (R Z5838 u50 50) u114 114),Z1818,Z1818⟩,⟨Z2758,(R (R Z7475 u44 44) u108 108),Z2758,Z2758⟩,(R Z3978 u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4062,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z859,(R Z5150 u84 84),Z859,Z859⟩,⟨(R Z1870 u108 108),(R (R Z6219 u44 44) u108 108),(R Z1870 u108 108),(R Z1870 u108 108)⟩,⟨(R u127 Z2853 127),(R (R Z7557 u44 44) u108 108),(R u127 Z2853 127),(R u127 Z2853 127)⟩⟩,⟨⟨Z270,Z4494,Z270,Z270⟩,⟨Z1118,Z5431,Z1118,Z1118⟩,⟨Z2030,(R Z6861 u52 52),Z2030,Z2030⟩,⟨(R u62 (R u57 Z3130 57) 62),(R (R Z7808 u44 44) u108 108),(R u62 (R u57 Z3130 57) 62),(R u62 (R u57 Z3130 57) 62)⟩⟩,⟨⟨(R u65 Z431 65),Z4827,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1341,Z5589,Z1341,Z1341⟩,⟨Z2295,Z7187,Z2295,Z2295⟩,Z3522⟩,⟨⟨(R u74 Z683 74),Z5040,(R u74 Z683 74),(R u74 Z683 74)⟩,⟨(R u65 Z1694 65),(R (R Z5726 u50 50) u114 114),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u57 Z2518 57),(R Z7357 u28 28),(R u57 Z2518 57),(R u57 Z2518 57)⟩,Z3789⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z4136 u84 84),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z961,(R Z5176 u84 84),Z961,Z961⟩,⟨Z1921,(R (R Z6517 u44 44) u108 108),Z1921,Z1921⟩,⟨(R (R (R Z2899 u52 52) u54 54) u64 64),(R (R Z7614 u44 44) u108 108),(R (R (R Z2899 u52 52) u54 54) u64 64),(R (R (R Z2899 u52 52) u54 54) u64 64)⟩⟩,⟨⟨(R u7 Z317 7),Z4594,(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R u95 (R u71 Z1163 71) 95),Z5476,(R u95 (R u71 Z1163 71) 95),(R u95 (R u71 Z1163 71) 95)⟩,⟨Z2069,(R Z6907 u28 28),Z2069,Z2069⟩,⟨Z3351,(R (R Z7833 u44 44) u108 108),Z3351,Z3351⟩⟩,⟨⟨Z512,(R (R Z4870 u50 50) u114 114),Z512,Z512⟩,⟨Z1427,(R (R Z5619 u50 50) u114 114),Z1427,Z1427⟩,⟨(R Z2347 u125 125),Z7227,(R Z2347 u125 125),(R Z2347 u125 125)⟩,Z3596⟩,⟨⟨(R u71 Z740 71),(R Z5065 u84 84),(R u71 Z740 71),(R u71 Z740 71)⟩,⟨Z1751,Z5772,Z1751,Z1751⟩,⟨Z2651,Z7398,Z2651,Z2651⟩,Z3832⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4216,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z1049,Z5238,Z1049,Z1049⟩,⟨Z1963,Z6716,Z1963,Z1963⟩,⟨(R Z2930 u128 128),(R (R (R Z7683 u44 44) u52 52) u108 108),(R Z2930 u128 128),(R Z2930 u128 128)⟩⟩,⟨⟨Z334,Z4722,Z334,Z334⟩,⟨Z1201,(R (R Z5515 u50 50) u114 114),Z1201,Z1201⟩,⟨(R u57 Z2089 57),Z6940,(R u57 Z2089 57),(R u57 Z2089 57)⟩,Z3422⟩,⟨⟨(R (R (R Z570 u10 10) u28 28) u44 44),(R Z4906 u84 84),(R (R (R Z570 u10 10) u28 28) u44 44),(R (R (R Z570 u10 10) u28 28) u44 44)⟩,⟨(R u95 Z1581 95),(R (R Z5640 u50 50) u114 114),(R u95 Z1581 95),(R u95 Z1581 95)⟩,⟨(R u127 Z2430 127),Z7273,(R u127 Z2430 127),(R u127 Z2430 127)⟩,Z3651⟩,⟨⟨Z783,(R Z5105 u84 84),Z783,Z783⟩,⟨Z1794,Z5809,Z1794,Z1794⟩,⟨(R (R Z2716 u84 84) u114 114),(R Z7446 u28 28),(R (R Z2716 u84 84) u114 114),(R (R Z2716 u84 84) u114 114)⟩,Z3874⟩⟩,⟨⟨⟨(R Z190 u84 84),Z4386,(R Z190 u84 84),(R Z190 u84 84)⟩,⟨Z1077,Z5283,Z1077,Z1077⟩,⟨(R u7 Z1990 7),(R Z6796 u28 28),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u57 Z3020 57),(R (R (R Z7750 u28 28) u44 44) u108 108),(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R u71 Z366 71),(R Z4764 u84 84),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R Z1234 u84 84),Z5559,(R Z1234 u84 84),(R Z1234 u84 84)⟩,⟨(R u74 Z2169 74),(R Z6996 u28 28),(R u74 Z2169 74),(R u74 Z2169 74)⟩,Z3452⟩,⟨⟨Z628,Z4975,Z628,Z628⟩,⟨(R (R (R (R Z1628 u28 28) u30 30) u31 31) u64 64),Z5689,(R (R (R (R Z1628 u28 28) u30 30) u31 31) u64 64),(R (R (R (R Z1628 u28 28) u30 30) u31 31) u64 64)⟩,⟨Z2463,Z7304,Z2463,Z2463⟩,Z3719⟩,⟨⟨Z807,(R Z5127 u84 84),Z807,Z807⟩,⟨Z1831,Z5844,Z1831,Z1831⟩,⟨(R Z2767 u125 125),(R (R Z7483 u44 44) u108 108),(R Z2767 u125 125),(R Z2767 u125 125)⟩,Z3994⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4080,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R Z885 u26 26),(R Z5155 u84 84),(R Z885 u26 26),(R Z885 u26 26)⟩,⟨Z1894,Z6305,Z1894,Z1894⟩,⟨Z2857,(R (R Z7563 u44 44) u108 108),Z2857,Z2857⟩⟩,⟨⟨Z288,Z4518,Z288,Z288⟩,⟨(R Z1126 u94 94),Z5440,(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨Z2047,(R (R Z6874 u44 44) u108 108),Z2047,Z2047⟩,⟨(R (R u126 (R (R (R Z3210 u94 94) u122 122) u125 125) 126) u128 128),(R (R Z7814 u44 44) u108 108),(R (R u126 (R (R (R Z3210 u94 94) u122 122) u125 125) 126) u128 128),(R (R u126 (R (R (R Z3210 u94 94) u122 122) u125 125) 126) u128 128)⟩⟩,⟨⟨(R u90 (R u74 Z476 74) 90),Z4835,(R u90 (R u74 Z476 74) 90),(R u90 (R u74 Z476 74) 90)⟩,⟨(R Z1365 u28 28),Z5595,(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨(R Z2320 u46 46),Z7195,(R Z2320 u46 46),(R Z2320 u46 46)⟩,Z3545⟩,⟨⟨(R u74 Z696 74),(R (R Z5045 u50 50) u114 114),(R u74 Z696 74),(R u74 Z696 74)⟩,⟨(R u65 Z1701 65),(R (R Z5739 u50 50) u114 114),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R u121 Z2550 121),Z7372,(R u121 Z2550 121),(R u121 Z2550 121)⟩,Z3805⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z4148 u84 84),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R Z968 u84 84),(R (R (R Z5181 u50 50) u84 84) u114 114),(R Z968 u84 84),(R Z968 u84 84)⟩,⟨Z1925,(R Z6543 u28 28),Z1925,Z1925⟩,⟨Z2907,(R (R Z7627 u44 44) u108 108),Z2907,Z2907⟩⟩,⟨⟨(R u71 Z321 71),Z4614,(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R u71 Z1171 71),Z5486,(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨Z2073,Z6912,Z2073,Z2073⟩,⟨Z3357,(R (R Z7839 u44 44) u108 108),Z3357,Z3357⟩⟩,⟨⟨Z519,(R (R Z4883 u50 50) u114 114),Z519,Z519⟩,⟨(R u90 Z1436 90),Z5623,(R u90 Z1436 90),(R u90 Z1436 90)⟩,⟨(R u126 Z2384 126),Z7243,(R u126 Z2384 126),(R u126 Z2384 126)⟩,Z3616⟩,⟨⟨(R u95 (R u71 Z748 71) 95),(R Z5069 u84 84),(R u95 (R u71 Z748 71) 95),(R u95 (R u71 Z748 71) 95)⟩,⟨(R Z1762 u114 114),(R (R Z5777 u50 50) u114 114),(R Z1762 u114 114),(R Z1762 u114 114)⟩,⟨(R Z2660 u123 123),Z7412,(R Z2660 u123 123),(R Z2660 u123 123)⟩,Z3841⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z4248,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z1054,Z5245,Z1054,Z1054⟩,⟨Z1969,(R (R Z6760 u44 44) u108 108),Z1969,Z1969⟩,⟨(R u57 Z2938 57),(R (R Z7708 u44 44) u108 108),(R u57 Z2938 57),(R u57 Z2938 57)⟩⟩,⟨⟨(R u7 Z338 7),Z4747,(R u7 Z338 7),(R u7 Z338 7)⟩,⟨Z1210,Z5534,Z1210,Z1210⟩,⟨(R u121 Z2117 121),(R Z6957 u52 52),(R u121 Z2117 121),(R u121 Z2117 121)⟩,Z3428⟩,⟨⟨(R u74 Z575 74),(R Z4914 u84 84),(R u74 Z575 74),(R u74 Z575 74)⟩,⟨(R u95 Z1585 95),Z5650,(R u95 Z1585 95),(R u95 Z1585 95)⟩,⟨Z2434,(R (R Z7279 u44 44) u108 108),Z2434,Z2434⟩,Z3670⟩,⟨⟨Z790,(R Z5111 u84 84),Z790,Z790⟩,⟨Z1802,Z5821,Z1802,Z1802⟩,⟨(R Z2740 u54 54),(R (R Z7451 u28 28) u52 52),(R Z2740 u54 54),(R Z2740 u54 54)⟩,Z3878⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z4408,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R (R Z1098 u30 30) u54 54),Z5290,(R (R Z1098 u30 30) u54 54),(R (R Z1098 u30 30) u54 54)⟩,⟨(R u7 Z1996 7),Z6806,(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u57 Z3033 57),(R (R Z7757 u28 28) u52 52),(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨(R u71 Z370 71),(R (R Z4778 u50 50) u114 114),(R u71 Z370 71),(R u71 Z370 71)⟩,⟨(R u121 (R u90 Z1270 90) 121),Z5563,(R u121 (R u90 Z1270 90) 121),(R u121 (R u90 Z1270 90) 121)⟩,⟨Z2189,(R Z7014 u52 52),Z2189,Z2189⟩,Z3472⟩,⟨⟨Z635,(R (R Z4985 u50 50) u114 114),Z635,Z635⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R Z5694 u50 50) u114 114),(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,⟨(R (R Z2479 u44 44) u64 64),Z7309,(R (R Z2479 u44 44) u64 64),(R (R Z2479 u44 44) u64 64)⟩,Z3737⟩,⟨⟨(R u1 Z814 1),(R (R (R Z5132 u50 50) u84 84) u114 114),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1850,(R (R Z5854 u50 50) u114 114),Z1850,Z1850⟩,⟨(R u126 Z2800 126),(R Z7491 u28 28),(R u126 Z2800 126),(R u126 Z2800 126)⟩,Z4014⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z4030,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u65 Z845 65),(R Z5139 u84 84),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1860,Z5864,Z1860,Z1860⟩,⟨(R u126 Z2818 126),(R Z7512 u28 28),(R u126 Z2818 126),(R u126 Z2818 126)⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),(R (R Z4446 u50 50) u114 114),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨Z1105,(R (R Z5301 u50 50) u114 114),Z1105,Z1105⟩,⟨(R u71 Z2016 71),(R Z6829 u28 28),(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R (R (R Z3094 u28 28) u44 44) u64 64),(R (R (R (R Z7764 u28 28) u44 44) u52 52) u108 108),(R (R (R Z3094 u28 28) u44 44) u64 64),(R (R (R Z3094 u28 28) u44 44) u64 64)⟩⟩,⟨⟨(R u74 (R u65 Z418 65) 74),(R (R Z4807 u50 50) u114 114),(R u74 (R u65 Z418 65) 74),(R u74 (R u65 Z418 65) 74)⟩,⟨(R u121 Z1279 121),(R (R Z5573 u50 50) u114 114),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2230,(R (R Z7027 u44 44) u108 108),Z2230,Z2230⟩,Z3501⟩,⟨⟨Z650,Z4998,Z650,Z650⟩,⟨(R (R Z1658 u94 94) u128 128),Z5702,(R (R Z1658 u94 94) u128 128),(R (R Z1658 u94 94) u128 128)⟩,⟨Z2495,Z7336,Z2495,Z2495⟩,Z3760⟩⟩,⟨⟨⟨(R u65 Z30 65),Z4102,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z922,(R Z5163 u84 84),Z922,Z922⟩,⟨Z1902,Z6405,Z1902,Z1902⟩,⟨(R u127 Z2865 127),(R (R Z7584 u44 44) u108 108),(R u127 Z2865 127),(R u127 Z2865 127)⟩⟩,⟨⟨Z295,Z4554,Z295,Z295⟩,⟨(R u7 Z1135 7),Z5450,(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z2058,(R (R Z6880 u44 44) u108 108),Z2058,Z2058⟩,⟨Z3326,(R (R Z7823 u44 44) u108 108),Z3326,Z3326⟩⟩,⟨⟨(R u90 (R u74 Z485 74) 90),Z4844,(R u90 (R u74 Z485 74) 90),(R u90 (R u74 Z485 74) 90)⟩,⟨(R u95 Z1379 95),Z5608,(R u95 Z1379 95),(R u95 Z1379 95)⟩,⟨Z2334,Z7201,Z2334,Z2334⟩,Z3575⟩,⟨⟨(R u7 Z714 7),(R Z5058 u84 84),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨Z1723,Z5750,Z1723,Z1723⟩,⟨(R Z2635 u52 52),Z7383,(R Z2635 u52 52),(R Z2635 u52 52)⟩,Z3825⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z4162 u84 84),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z982,Z5220,Z982,Z982⟩,⟨Z1952,(R (R Z6615 u44 44) u108 108),Z1952,Z1952⟩,⟨Z2917,(R Z7641 u52 52),Z2917,Z2917⟩⟩,⟨⟨(R u71 Z327 71),(R (R Z4680 u50 50) u114 114),(R u71 Z327 71),(R u71 Z327 71)⟩,⟨Z1191,(R (R Z5496 u50 50) u114 114),Z1191,Z1191⟩,⟨Z2078,Z6921,Z2078,Z2078⟩,⟨Z3380,(R (R (R Z7849 u44 44) u52 52) u108 108),Z3380,Z3380⟩⟩,⟨⟨Z541,(R (R Z4891 u50 50) u114 114),Z541,Z541⟩,⟨(R (R Z1470 u30 30) u31 31),Z5630,(R (R Z1470 u30 30) u31 31),(R (R Z1470 u30 30) u31 31)⟩,⟨(R u126 Z2393 126),(R Z7256 u28 28),(R u126 Z2393 126),(R u126 Z2393 126)⟩,Z3635⟩,⟨⟨Z770,(R Z5093 u84 84),Z770,Z770⟩,⟨Z1779,Z5793,Z1779,Z1779⟩,⟨Z2697,(R (R Z7430 u44 44) u108 108),Z2697,Z2697⟩,Z3861⟩⟩,⟨⟨⟨Z162,Z4334,Z162,Z162⟩,⟨Z1067,Z5266,Z1067,Z1067⟩,⟨Z1975,Z6780,Z1975,Z1975⟩,⟨(R u57 Z2948 57),(R (R Z7727 u44 44) u108 108),(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨(R u7 Z343 7),(R Z4755 u84 84),(R u7 Z343 7),(R u7 Z343 7)⟩,⟨Z1224,Z5544,Z1224,Z1224⟩,⟨(R u121 Z2126 121),(R (R Z6978 u44 44) u108 108),(R u121 Z2126 121),(R u121 Z2126 121)⟩,Z3436⟩,⟨⟨Z589,Z4935,Z589,Z589⟩,⟨(R u127 (R u95 Z1592 95) 127),(R (R Z5666 u50 50) u114 114),(R u127 (R u95 Z1592 95) 127),(R u127 (R u95 Z1592 95) 127)⟩,⟨Z2440,(R (R Z7287 u44 44) u108 108),Z2440,Z2440⟩,Z3707⟩,⟨⟨Z800,(R Z5117 u84 84),Z800,Z800⟩,⟨Z1815,Z5832,Z1815,Z1815⟩,⟨Z2748,Z7469,Z2748,Z2748⟩,Z3939⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z4052 u84 84),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u65 Z853 65),(R Z5146 u84 84),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1867,(R Z6095 u52 52),Z1867,Z1867⟩,⟨Z2848,(R (R Z7542 u44 44) u108 108),Z2848,Z2848⟩⟩,⟨⟨Z267,Z4486,Z267,Z267⟩,⟨Z1112,Z5421,Z1112,Z1112⟩,⟨(R u71 Z2022 71),(R (R (R Z6844 u28 28) u44 44) u108 108),(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R (R (R (R Z3120 u108 108) u122 122) u123 123) u128 128),(R Z7801 u52 52),(R (R (R (R Z3120 u108 108) u122 122) u123 123) u128 128),(R (R (R (R Z3120 u108 108) u122 122) u123 123) u128 128)⟩⟩,⟨⟨(R u65 Z427 65),Z4821,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u90 (R u74 Z1322 74) 90),Z5582,(R u90 (R u74 Z1322 74) 90),(R u90 (R u74 Z1322 74) 90)⟩,⟨(R (R Z2239 u108 108) u123 123),Z7183,(R (R Z2239 u108 108) u123 123),(R (R Z2239 u108 108) u123 123)⟩,Z3515⟩,⟨⟨(R (R (R Z675 u10 10) u30 30) u46 46),Z5034,(R (R (R Z675 u10 10) u30 30) u46 46),(R (R (R Z675 u10 10) u30 30) u46 46)⟩,⟨(R u1 Z1672 1),Z5715,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R (R Z2505 u108 108) u128 128),Z7348,(R (R Z2505 u108 108) u128 128),(R (R Z2505 u108 108) u128 128)⟩,Z3784⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z4124 u84 84),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z940,(R (R (R Z5172 u50 50) u84 84) u114 114),Z940,Z940⟩,⟨Z1914,(R Z6455 u28 28),Z1914,Z1914⟩,⟨Z2874,(R (R (R Z7593 u28 28) u44 44) u108 108),Z2874,Z2874⟩⟩,⟨⟨(R u7 Z305 7),Z4582,(R u7 Z305 7),(R u7 Z305 7)⟩,⟨(R u7 Z1148 7),(R (R Z5467 u50 50) u114 114),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z2064,Z6903,Z2064,Z2064⟩,⟨Z3337,(R (R (R Z7828 u44 44) u52 52) u108 108),Z3337,Z3337⟩⟩,⟨⟨Z500,Z4857,Z500,Z500⟩,⟨(R u90 Z1421 90),Z5614,(R u90 Z1421 90),(R u90 Z1421 90)⟩,⟨(R Z2344 u125 125),Z7215,(R Z2344 u125 125),(R Z2344 u125 125)⟩,Z3593⟩,⟨⟨(R u71 Z733 71),(R Z5062 u84 84),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨Z1740,Z5766,Z1740,Z1740⟩,⟨Z2645,(R (R Z7392 u44 44) u108 108),Z2645,Z2645⟩,Z3829⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z4178 u84 84),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1032,Z5232,Z1032,Z1032⟩,⟨Z1956,(R (R Z6675 u44 44) u108 108),Z1956,Z1956⟩,⟨(R Z2926 u128 128),(R (R Z7669 u44 44) u108 108),(R Z2926 u128 128),(R Z2926 u128 128)⟩⟩,⟨⟨(R u71 Z331 71),Z4698,(R u71 Z331 71),(R u71 Z331 71)⟩,⟨Z1197,Z5504,Z1197,Z1197⟩,⟨Z2082,Z6934,Z2082,Z2082⟩,Z3386⟩,⟨⟨Z546,Z4899,Z546,Z546⟩,⟨(R u95 Z1487 95),Z5636,(R u95 Z1487 95),(R u95 Z1487 95)⟩,⟨Z2402,(R (R Z7268 u44 44) u108 108),Z2402,Z2402⟩,Z3645⟩,⟨⟨Z779,(R Z5099 u84 84),Z779,Z779⟩,⟨Z1790,(R (R Z5804 u50 50) u114 114),Z1790,Z1790⟩,⟨(R Z2713 u114 114),(R (R Z7440 u44 44) u108 108),(R Z2713 u114 114),(R Z2713 u114 114)⟩,Z3866⟩⟩,⟨⟨⟨Z185,(R (R Z4348 u50 50) u114 114),Z185,Z185⟩,⟨Z1074,Z5275,Z1074,Z1074⟩,⟨(R u7 Z1984 7),(R (R Z6789 u44 44) u108 108),(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R (R (R (R u121 Z2964 121) u122 122) u123 123) u125 125),(R Z7743 u28 28),(R (R (R (R u121 Z2964 121) u122 122) u123 123) u125 125),(R (R (R (R u121 Z2964 121) u122 122) u123 123) u125 125)⟩⟩,⟨⟨(R u71 Z363 71),(R Z4759 u84 84),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R Z1231 u84 84),Z5549,(R Z1231 u84 84),(R Z1231 u84 84)⟩,⟨(R (R Z2157 u44 44) u46 46),(R Z6990 u52 52),(R (R Z2157 u44 44) u46 46),(R (R Z2157 u44 44) u46 46)⟩,Z3445⟩,⟨⟨Z620,Z4971,Z620,Z620⟩,⟨(R u127 (R u95 Z1598 95) 127),Z5676,(R u127 (R u95 Z1598 95) 127),(R u127 (R u95 Z1598 95) 127)⟩,⟨(R u127 Z2446 127),(R Z7297 u28 28),(R u127 Z2446 127),(R u127 Z2446 127)⟩,Z3713⟩,⟨⟨Z804,(R (R (R Z5121 u50 50) u84 84) u114 114),Z804,Z804⟩,⟨Z1819,(R (R Z5839 u50 50) u114 114),Z1819,Z1819⟩,⟨Z2761,(R Z7477 u52 52),Z2761,Z2761⟩,(R Z3980 u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4064,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z864,(R (R (R Z5151 u50 50) u84 84) u114 114),Z864,Z864⟩,⟨Z1871,Z6241,Z1871,Z1871⟩,⟨Z2854,(R Z7559 u52 52),Z2854,Z2854⟩⟩,⟨⟨Z271,Z4500,Z271,Z271⟩,⟨Z1121,Z5433,Z1121,Z1121⟩,⟨Z2041,(R (R Z6865 u44 44) u108 108),Z2041,Z2041⟩,⟨(R u62 (R u57 Z3131 57) 62),(R Z7810 u52 52),(R u62 (R u57 Z3131 57) 62),(R u62 (R u57 Z3131 57) 62)⟩⟩,⟨⟨(R u90 (R u74 Z469 74) 90),Z4828,(R u90 (R u74 Z469 74) 90),(R u90 (R u74 Z469 74) 90)⟩,⟨Z1355,(R (R Z5592 u50 50) u114 114),Z1355,Z1355⟩,⟨Z2310,Z7188,Z2310,Z2310⟩,Z3525⟩,⟨⟨(R u74 Z685 74),(R (R Z5042 u50 50) u114 114),(R u74 Z685 74),(R u74 Z685 74)⟩,⟨(R u65 Z1695 65),Z5730,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R u121 Z2544 121),(R (R (R Z7358 u28 28) u44 44) u108 108),(R u121 Z2544 121),(R u121 Z2544 121)⟩,Z3792⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z4138 u84 84),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R Z964 u84 84),(R (R (R Z5178 u50 50) u84 84) u114 114),(R Z964 u84 84),(R Z964 u84 84)⟩,⟨Z1922,(R (R Z6519 u44 44) u108 108),Z1922,Z1922⟩,⟨(R (R (R Z2900 u52 52) u54 54) u64 64),(R (R Z7619 u44 44) u108 108),(R (R (R Z2900 u52 52) u54 54) u64 64),(R (R (R Z2900 u52 52) u54 54) u64 64)⟩⟩,⟨⟨(R u71 Z318 71),(R (R Z4598 u50 50) u114 114),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R u71 Z1165 71),Z5479,(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨Z2070,Z6909,Z2070,Z2070⟩,⟨Z3352,Z7834,Z3352,Z3352⟩⟩,⟨⟨Z514,(R (R Z4877 u50 50) u114 114),Z514,Z514⟩,⟨Z1430,Z5620,Z1430,Z1430⟩,⟨(R u126 Z2377 126),(R Z7228 u28 28),(R u126 Z2377 126),(R u126 Z2377 126)⟩,Z3613⟩,⟨⟨(R u71 Z742 71),(R Z5066 u84 84),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R Z1759 u114 114),(R (R Z5774 u50 50) u114 114),(R Z1759 u114 114),(R Z1759 u114 114)⟩,⟨Z2652,Z7400,Z2652,Z2652⟩,Z3833⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4218,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z1050,Z5239,Z1050,Z1050⟩,⟨Z1965,(R (R Z6727 u44 44) u108 108),Z1965,Z1965⟩,⟨(R u57 Z2933 57),(R Z7691 u28 28),(R u57 Z2933 57),(R u57 Z2933 57)⟩⟩,⟨⟨(R u7 Z335 7),Z4724,(R u7 Z335 7),(R u7 Z335 7)⟩,⟨Z1203,Z5518,Z1203,Z1203⟩,⟨(R u57 Z2095 57),Z6941,(R u57 Z2095 57),(R u57 Z2095 57)⟩,Z3424⟩,⟨⟨(R (R (R Z572 u10 10) u28 28) u44 44),(R Z4907 u84 84),(R (R (R Z572 u10 10) u28 28) u44 44),(R (R (R Z572 u10 10) u28 28) u44 44)⟩,⟨(R u95 Z1582 95),(R (R Z5641 u50 50) u114 114),(R u95 Z1582 95),(R u95 Z1582 95)⟩,⟨Z2431,(R (R Z7274 u44 44) u108 108),Z2431,Z2431⟩,Z3656⟩,⟨⟨Z784,(R Z5107 u84 84),Z784,Z784⟩,⟨Z1796,Z5812,Z1796,Z1796⟩,⟨(R Z2717 u84 84),(R Z7448 u28 28),(R Z2717 u84 84),(R Z2717 u84 84)⟩,Z3875⟩⟩,⟨⟨⟨(R Z191 u84 84),Z4392,(R Z191 u84 84),(R Z191 u84 84)⟩,⟨Z1079,(R (R Z5286 u50 50) u114 114),Z1079,Z1079⟩,⟨(R u7 Z1992 7),Z6798,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u57 Z3021 57),(R (R Z7752 u28 28) u52 52),(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨(R u71 Z367 71),(R Z4765 u84 84),(R u71 Z367 71),(R u71 Z367 71)⟩,⟨(R u57 Z1248 57),(R (R Z5560 u50 50) u114 114),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R u74 Z2171 74),(R (R (R Z6997 u28 28) u44 44) u108 108),(R u74 Z2171 74),(R u74 Z2171 74)⟩,Z3454⟩,⟨⟨Z629,Z4977,Z629,Z629⟩,⟨(R (R (R (R Z1629 u28 28) u30 30) u31 31) u64 64),Z5690,(R (R (R (R Z1629 u28 28) u30 30) u31 31) u64 64),(R (R (R (R Z1629 u28 28) u30 30) u31 31) u64 64)⟩,⟨(R (R (R Z2475 u44 44) u46 46) u64 64),(R Z7305 u52 52),(R (R (R Z2475 u44 44) u46 46) u64 64),(R (R (R Z2475 u44 44) u46 46) u64 64)⟩,Z3722⟩,⟨⟨Z808,(R Z5128 u84 84),Z808,Z808⟩,⟨(R (R Z1839 u44 44) u52 52),Z5845,(R (R Z1839 u44 44) u52 52),(R (R Z1839 u44 44) u52 52)⟩,⟨(R Z2769 u125 125),(R (R (R Z7484 u44 44) u52 52) u108 108),(R Z2769 u125 125),(R Z2769 u125 125)⟩,Z3998⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4082,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u90 Z895 90),(R Z5158 u84 84),(R u90 Z895 90),(R u90 Z895 90)⟩,⟨Z1897,(R Z6309 u28 28),Z1897,Z1897⟩,⟨Z2858,(R Z7564 u52 52),Z2858,Z2858⟩⟩,⟨⟨Z289,(R (R Z4532 u50 50) u114 114),Z289,Z289⟩,⟨(R Z1127 u94 94),Z5441,(R Z1127 u94 94),(R Z1127 u94 94)⟩,⟨Z2052,Z6875,Z2052,Z2052⟩,⟨(R u127 (R u95 Z3257 95) 127),Z7818,(R u127 (R u95 Z3257 95) 127),(R u127 (R u95 Z3257 95) 127)⟩⟩,⟨⟨(R u90 (R u74 Z478 74) 90),Z4836,(R u90 (R u74 Z478 74) 90),(R u90 (R u74 Z478 74) 90)⟩,⟨Z1370,Z5596,Z1370,Z1370⟩,⟨Z2323,Z7197,Z2323,Z2323⟩,Z3546⟩,⟨⟨(R Z702 u94 94),Z5049,(R Z702 u94 94),(R Z702 u94 94)⟩,⟨(R u65 Z1703 65),(R (R Z5740 u50 50) u114 114),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R u121 Z2551 121),(R Z7375 u52 52),(R u121 Z2551 121),(R u121 Z2551 121)⟩,Z3806⟩⟩,⟨⟨⟨(R u74 (R u65 Z63 65) 74),(R Z4150 u84 84),(R u74 (R u65 Z63 65) 74),(R u74 (R u65 Z63 65) 74)⟩,⟨Z969,(R Z5185 u84 84),Z969,Z969⟩,⟨Z1928,(R (R (R Z6555 u28 28) u44 44) u108 108),Z1928,Z1928⟩,⟨Z2910,(R (R (R Z7628 u44 44) u52 52) u108 108),Z2910,Z2910⟩⟩,⟨⟨(R u71 Z322 71),Z4616,(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R u95 (R u71 Z1172 71) 95),(R (R Z5488 u50 50) u114 114),(R u95 (R u71 Z1172 71) 95),(R u95 (R u71 Z1172 71) 95)⟩,⟨Z2074,(R (R Z6913 u44 44) u108 108),Z2074,Z2074⟩,⟨Z3372,(R Z7842 u52 52),Z3372,Z3372⟩⟩,⟨⟨Z529,Z4886,Z529,Z529⟩,⟨(R Z1445 u84 84),Z5625,(R Z1445 u84 84),(R Z1445 u84 84)⟩,⟨(R u126 Z2386 126),(R (R Z7244 u44 44) u108 108),(R u126 Z2386 126),(R u126 Z2386 126)⟩,Z3617⟩,⟨⟨(R u71 Z749 71),(R Z5071 u84 84),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨(R Z1763 u114 114),Z5781,(R Z1763 u114 114),(R Z1763 u114 114)⟩,⟨(R Z2661 u123 123),(R Z7413 u28 28),(R Z2661 u123 123),(R Z2661 u123 123)⟩,Z3854⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z4316,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z1056,(R (R Z5252 u50 50) u114 114),Z1056,Z1056⟩,⟨Z1971,(R Z6762 u52 52),Z1971,Z1971⟩,⟨(R u57 Z2940 57),Z7713,(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨(R u7 Z339 7),Z4748,(R u7 Z339 7),(R u7 Z339 7)⟩,⟨Z1212,(R (R Z5536 u50 50) u114 114),Z1212,Z1212⟩,⟨(R u121 Z2119 121),Z6959,(R u121 Z2119 121),(R u121 Z2119 121)⟩,Z3430⟩,⟨⟨Z578,(R (R (R Z4915 u50 50) u84 84) u114 114),Z578,Z578⟩,⟨(R u127 (R u95 Z1586 95) 127),Z5654,(R u127 (R u95 Z1586 95) 127),(R u127 (R u95 Z1586 95) 127)⟩,⟨(R u127 Z2435 127),(R Z7281 u52 52),(R u127 Z2435 127),(R u127 Z2435 127)⟩,Z3675⟩,⟨⟨Z791,(R Z5112 u84 84),Z791,Z791⟩,⟨Z1805,(R (R Z5824 u50 50) u114 114),Z1805,Z1805⟩,⟨(R Z2741 u54 54),Z7462,(R Z2741 u54 54),(R Z2741 u54 54)⟩,Z3879⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),Z4414,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R (R Z1100 u30 30) u54 54),(R (R Z5292 u50 50) u114 114),(R (R Z1100 u30 30) u54 54),(R (R Z1100 u30 30) u54 54)⟩,⟨(R u71 Z2007 71),(R Z6808 u28 28),(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨(R u57 Z3034 57),(R (R (R Z7759 u28 28) u44 44) u108 108),(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨Z386,Z4780,Z386,Z386⟩,⟨(R u121 (R u90 Z1271 90) 121),Z5564,(R u121 (R u90 Z1271 90) 121),(R u121 (R u90 Z1271 90) 121)⟩,⟨Z2207,Z7017,Z2207,Z2207⟩,Z3489⟩,⟨⟨Z644,Z4987,Z644,Z644⟩,⟨(R u95 Z1637 95),(R (R Z5695 u50 50) u114 114),(R u95 Z1637 95),(R u95 Z1637 95)⟩,⟨(R (R (R Z2480 u44 44) u46 46) u64 64),(R (R Z7316 u44 44) u108 108),(R (R (R Z2480 u44 44) u46 46) u64 64),(R (R (R Z2480 u44 44) u46 46) u64 64)⟩,Z3738⟩,⟨⟨(R u1 Z817 1),(R Z5134 u84 84),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1851,(R (R Z5855 u50 50) u114 114),Z1851,Z1851⟩,⟨(R u126 Z2806 126),(R (R Z7497 u44 44) u108 108),(R u126 Z2806 126),(R u126 Z2806 126)⟩,Z4018⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z4038,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u65 Z847 65),(R Z5141 u84 84),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1863,Z5866,Z1863,Z1863⟩,⟨(R Z2821 u114 114),(R (R Z7518 u44 44) u108 108),(R Z2821 u114 114),(R Z2821 u114 114)⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),(R (R Z4448 u50 50) u114 114),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨Z1106,Z5305,Z1106,Z1106⟩,⟨(R u71 Z2018 71),(R (R Z6835 u44 44) u108 108),(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R (R (R (R Z3097 u28 28) u44 44) u52 52) u64 64),(R (R (R Z7765 u28 28) u44 44) u108 108),(R (R (R (R Z3097 u28 28) u44 44) u52 52) u64 64),(R (R (R (R Z3097 u28 28) u44 44) u52 52) u64 64)⟩⟩,⟨⟨(R u74 (R u65 Z421 65) 74),Z4811,(R u74 (R u65 Z421 65) 74),(R u74 (R u65 Z421 65) 74)⟩,⟨(R u121 Z1280 121),(R (R Z5574 u50 50) u114 114),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2233,(R (R (R Z7032 u44 44) u52 52) u108 108),Z2233,Z2233⟩,Z3505⟩,⟨⟨Z651,Z5010,Z651,Z651⟩,⟨Z1659,Z5703,Z1659,Z1659⟩,⟨(R (R Z2501 u108 108) u128 128),Z7337,(R (R Z2501 u108 108) u128 128),(R (R Z2501 u108 108) u128 128)⟩,Z3762⟩⟩,⟨⟨⟨(R u65 Z31 65),Z4110,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z926,(R (R (R Z5166 u50 50) u84 84) u114 114),Z926,Z926⟩,⟨Z1903,(R Z6411 u28 28),Z1903,Z1903⟩,⟨(R u127 Z2866 127),(R Z7586 u52 52),(R u127 Z2866 127),(R u127 Z2866 127)⟩⟩,⟨⟨Z296,Z4556,Z296,Z296⟩,⟨(R u7 Z1139 7),Z5452,(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨Z2059,(R Z6881 u52 52),Z2059,Z2059⟩,⟨Z3328,Z7824,Z3328,Z3328⟩⟩,⟨⟨(R u90 (R u74 Z486 74) 90),Z4845,(R u90 (R u74 Z486 74) 90),(R u90 (R u74 Z486 74) 90)⟩,⟨Z1381,Z5609,Z1381,Z1381⟩,⟨Z2336,Z7203,Z2336,Z2336⟩,Z3579⟩,⟨⟨(R u7 Z716 7),(R Z5059 u84 84),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1734,(R (R Z5755 u50 50) u114 114),Z1734,Z1734⟩,⟨Z2640,(R (R Z7384 u44 44) u108 108),Z2640,Z2640⟩,Z3826⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R (R Z4166 u50 50) u84 84) u114 114),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R (R Z992 u28 28) u52 52),Z5227,(R (R Z992 u28 28) u52 52),(R (R Z992 u28 28) u52 52)⟩,⟨Z1953,(R (R Z6639 u44 44) u108 108),Z1953,Z1953⟩,⟨Z2920,(R (R (R Z7648 u28 28) u44 44) u108 108),Z2920,Z2920⟩⟩,⟨⟨(R u71 Z328 71),(R (R Z4682 u50 50) u114 114),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨Z1193,(R (R Z5497 u50 50) u114 114),Z1193,Z1193⟩,⟨Z2079,Z6925,Z2079,Z2079⟩,⟨Z3382,(R (R Z7850 u44 44) u108 108),Z3382,Z3382⟩⟩,⟨⟨Z543,(R (R Z4892 u50 50) u114 114),Z543,Z543⟩,⟨(R Z1472 u30 30),(R (R Z5632 u50 50) u114 114),(R Z1472 u30 30),(R Z1472 u30 30)⟩,⟨(R u126 Z2394 126),Z7265,(R u126 Z2394 126),(R u126 Z2394 126)⟩,Z3641⟩,⟨⟨Z771,(R Z5095 u84 84),Z771,Z771⟩,⟨Z1782,Z5794,Z1782,Z1782⟩,⟨Z2698,(R Z7432 u52 52),Z2698,Z2698⟩,Z3862⟩⟩,⟨⟨⟨Z163,Z4338,Z163,Z163⟩,⟨Z1070,(R (R Z5271 u50 50) u114 114),Z1070,Z1070⟩,⟨Z1976,Z6782,Z1976,Z1976⟩,⟨(R u121 Z2961 121),(R (R (R Z7728 u44 44) u52 52) u108 108),(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R u7 Z344 7),(R Z4756 u84 84),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨Z1228,(R (R Z5545 u50 50) u114 114),Z1228,Z1228⟩,⟨(R u121 Z2128 121),(R Z6980 u52 52),(R u121 Z2128 121),(R u121 Z2128 121)⟩,Z3437⟩,⟨⟨(R Z597 u108 108),(R (R Z4960 u50 50) u114 114),(R Z597 u108 108),(R Z597 u108 108)⟩,⟨(R u127 (R u95 Z1594 95) 127),Z5673,(R u127 (R u95 Z1594 95) 127),(R u127 (R u95 Z1594 95) 127)⟩,⟨(R u127 Z2441 127),(R (R (R Z7288 u44 44) u52 52) u108 108),(R u127 Z2441 127),(R u127 Z2441 127)⟩,Z3708⟩,⟨⟨Z801,(R Z5118 u84 84),Z801,Z801⟩,⟨Z1816,Z5833,Z1816,Z1816⟩,⟨Z2749,(R (R Z7470 u44 44) u108 108),Z2749,Z2749⟩,Z3947⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4054,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u65 Z854 65),(R Z5148 u84 84),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R Z1868 u108 108),Z6189,(R Z1868 u108 108),(R Z1868 u108 108)⟩,⟨(R Z2850 u63 63),(R (R Z7548 u44 44) u108 108),(R Z2850 u63 63),(R Z2850 u63 63)⟩⟩,⟨⟨Z268,(R (R Z4490 u50 50) u114 114),Z268,Z268⟩,⟨Z1114,(R (R Z5425 u50 50) u114 114),Z1114,Z1114⟩,⟨(R u71 Z2023 71),(R (R Z6846 u28 28) u52 52),(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R (R (R Z3123 u108 108) u122 122) u128 128),(R (R Z7804 u44 44) u108 108),(R (R (R Z3123 u108 108) u122 122) u128 128),(R (R (R Z3123 u108 108) u122 122) u128 128)⟩⟩,⟨⟨(R u65 Z428 65),Z4824,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u90 (R u74 Z1328 74) 90),Z5584,(R u90 (R u74 Z1328 74) 90),(R u90 (R u74 Z1328 74) 90)⟩,⟨(R (R Z2240 u108 108) u123 123),(R (R Z7184 u44 44) u108 108),(R (R Z2240 u108 108) u123 123),(R (R Z2240 u108 108) u123 123)⟩,Z3517⟩,⟨⟨(R (R Z676 u30 30) u46 46),(R (R Z5036 u50 50) u114 114),(R (R Z676 u30 30) u46 46),(R (R Z676 u30 30) u46 46)⟩,⟨(R u65 Z1689 65),Z5717,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R (R Z2506 u108 108) u128 128),(R (R Z7349 u44 44) u108 108),(R (R Z2506 u108 108) u128 128),(R (R Z2506 u108 108) u128 128)⟩,Z3786⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z4130 u84 84),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z956,(R Z5174 u84 84),Z956,Z956⟩,⟨Z1919,(R Z6493 u28 28),Z1919,Z1919⟩,⟨Z2878,(R (R Z7595 u28 28) u52 52),Z2878,Z2878⟩⟩,⟨⟨(R u7 Z314 7),Z4584,(R u7 Z314 7),(R u7 Z314 7)⟩,⟨(R u71 Z1158 71),Z5471,(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨Z2067,Z6905,Z2067,Z2067⟩,⟨Z3339,(R (R Z7829 u44 44) u108 108),Z3339,Z3339⟩⟩,⟨⟨Z503,(R (R Z4862 u50 50) u114 114),Z503,Z503⟩,⟨(R u90 Z1423 90),Z5615,(R u90 Z1423 90),(R u90 Z1423 90)⟩,⟨(R Z2345 u125 125),(R (R Z7223 u44 44) u108 108),(R Z2345 u125 125),(R Z2345 u125 125)⟩,Z3594⟩,⟨⟨(R u71 Z736 71),(R Z5063 u84 84),(R u71 Z736 71),(R u71 Z736 71)⟩,⟨Z1743,(R (R Z5768 u50 50) u114 114),Z1743,Z1743⟩,⟨Z2646,(R (R (R Z7393 u44 44) u52 52) u108 108),Z2646,Z2646⟩,Z3830⟩⟩,⟨⟨⟨Z88,(R Z4182 u84 84),Z88,Z88⟩,⟨Z1044,Z5233,Z1044,Z1044⟩,⟨Z1961,(R (R (R Z6695 u44 44) u52 52) u108 108),Z1961,Z1961⟩,⟨(R Z2928 u128 128),(R (R Z7674 u44 44) u108 108),(R Z2928 u128 128),(R Z2928 u128 128)⟩⟩,⟨⟨(R u71 Z332 71),Z4702,(R u71 Z332 71),(R u71 Z332 71)⟩,⟨Z1198,Z5506,Z1198,Z1198⟩,⟨Z2083,(R Z6936 u28 28),Z2083,Z2083⟩,Z3388⟩,⟨⟨Z551,Z4901,Z551,Z551⟩,⟨(R (R Z1498 u94 94) u125 125),(R (R Z5638 u50 50) u114 114),(R (R Z1498 u94 94) u125 125),(R (R Z1498 u94 94) u125 125)⟩,⟨Z2428,(R Z7270 u52 52),Z2428,Z2428⟩,Z3647⟩,⟨⟨Z780,(R Z5100 u84 84),Z780,Z780⟩,⟨Z1792,(R (R Z5805 u50 50) u114 114),Z1792,Z1792⟩,⟨(R (R Z2714 u84 84) u114 114),(R Z7442 u52 52),(R (R Z2714 u84 84) u114 114),(R (R Z2714 u84 84) u114 114)⟩,Z3868⟩⟩,⟨⟨⟨(R Z188 u84 84),Z4362,(R Z188 u84 84),(R Z188 u84 84)⟩,⟨Z1075,(R (R Z5279 u50 50) u114 114),Z1075,Z1075⟩,⟨(R u7 Z1986 7),(R Z6791 u52 52),(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R u62 (R u57 Z2966 57) 62),(R (R (R Z7744 u28 28) u44 44) u108 108),(R u62 (R u57 Z2966 57) 62),(R u62 (R u57 Z2966 57) 62)⟩⟩,⟨⟨(R u71 Z364 71),(R Z4761 u84 84),(R u71 Z364 71),(R u71 Z364 71)⟩,⟨Z1232,(R (R Z5553 u50 50) u114 114),Z1232,Z1232⟩,⟨(R (R (R Z2159 u10 10) u44 44) u46 46),(R Z6993 u28 28),(R (R (R Z2159 u10 10) u44 44) u46 46),(R (R (R Z2159 u10 10) u44 44) u46 46)⟩,Z3446⟩,⟨⟨Z621,Z4972,Z621,Z621⟩,⟨(R u95 Z1600 95),(R (R Z5681 u50 50) u114 114),(R u95 Z1600 95),(R u95 Z1600 95)⟩,⟨Z2449,Z7300,Z2449,Z2449⟩,Z3715⟩,⟨⟨Z805,(R Z5122 u84 84),Z805,Z805⟩,⟨Z1822,(R (R Z5840 u50 50) u114 114),Z1822,Z1822⟩,⟨Z2764,(R (R Z7479 u44 44) u108 108),Z2764,Z2764⟩,Z3982⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4068,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z865,(R Z5153 u84 84),Z865,Z865⟩,⟨Z1879,(R Z6255 u28 28),Z1879,Z1879⟩,⟨Z2855,(R (R Z7561 u44 44) u108 108),Z2855,Z2855⟩⟩,⟨⟨Z285,Z4502,Z285,Z285⟩,⟨(R Z1123 u94 94),(R (R Z5437 u50 50) u114 114),(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨Z2042,(R Z6867 u52 52),Z2042,Z2042⟩,⟨(R (R u62 (R (R (R Z3194 u30 30) u46 46) u54 54) 62) u64 64),(R (R Z7812 u44 44) u108 108),(R (R u62 (R (R (R Z3194 u30 30) u46 46) u54 54) 62) u64 64),(R (R u62 (R (R (R Z3194 u30 30) u46 46) u54 54) 62) u64 64)⟩⟩,⟨⟨(R u90 (R u74 Z472 74) 90),(R (R Z4832 u50 50) u114 114),(R u90 (R u74 Z472 74) 90),(R u90 (R u74 Z472 74) 90)⟩,⟨(R (R Z1363 u28 28) u31 31),Z5593,(R (R Z1363 u28 28) u31 31),(R (R Z1363 u28 28) u31 31)⟩,⟨(R Z2316 u46 46),Z7189,(R Z2316 u46 46),(R Z2316 u46 46)⟩,Z3528⟩,⟨⟨(R u74 Z689 74),(R (R Z5043 u50 50) u114 114),(R u74 Z689 74),(R u74 Z689 74)⟩,⟨(R u65 Z1698 65),Z5736,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u121 Z2547 121),(R (R Z7360 u28 28) u52 52),(R u121 Z2547 121),(R u121 Z2547 121)⟩,Z3801⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z4142 u84 84),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R Z966 u84 84),(R (R (R Z5179 u50 50) u84 84) u114 114),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨Z1923,(R Z6525 u52 52),Z1923,Z1923⟩,⟨(R (R (R Z2904 u52 52) u54 54) u64 64),(R (R Z7623 u44 44) u108 108),(R (R (R Z2904 u52 52) u54 54) u64 64),(R (R (R Z2904 u52 52) u54 54) u64 64)⟩⟩,⟨⟨(R u71 Z319 71),Z4602,(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R u71 Z1167 71),(R (R Z5482 u50 50) u114 114),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨Z2071,Z6910,Z2071,Z2071⟩,⟨Z3353,(R (R Z7837 u44 44) u108 108),Z3353,Z3353⟩⟩,⟨⟨Z515,Z4878,Z515,Z515⟩,⟨(R u90 Z1432 90),Z5621,(R u90 Z1432 90),(R u90 Z1432 90)⟩,⟨(R u126 Z2380 126),(R (R Z7234 u44 44) u108 108),(R u126 Z2380 126),(R u126 Z2380 126)⟩,Z3614⟩,⟨⟨(R u95 (R u71 Z745 71) 95),(R (R (R Z5067 u50 50) u84 84) u114 114),(R u95 (R u71 Z745 71) 95),(R u95 (R u71 Z745 71) 95)⟩,⟨Z1760,(R (R Z5775 u50 50) u114 114),Z1760,Z1760⟩,⟨Z2655,(R (R Z7407 u44 44) u108 108),Z2655,Z2655⟩,Z3835⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4220,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z1051,(R (R Z5241 u50 50) u114 114),Z1051,Z1051⟩,⟨Z1966,Z6748,Z1966,Z1966⟩,⟨(R u57 Z2935 57),(R (R (R Z7693 u28 28) u44 44) u108 108),(R u57 Z2935 57),(R u57 Z2935 57)⟩⟩,⟨⟨(R u7 Z336 7),(R Z4733 u84 84),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨Z1205,Z5519,Z1205,Z1205⟩,⟨(R u121 Z2112 121),(R (R Z6942 u44 44) u108 108),(R u121 Z2112 121),(R u121 Z2112 121)⟩,Z3425⟩,⟨⟨(R u74 Z573 74),(R Z4908 u84 84),(R u74 Z573 74),(R u74 Z573 74)⟩,⟨(R u127 (R u95 Z1583 95) 127),Z5645,(R u127 (R u95 Z1583 95) 127),(R u127 (R u95 Z1583 95) 127)⟩,⟨Z2432,(R Z7276 u52 52),Z2432,Z2432⟩,Z3663⟩,⟨⟨Z787,(R Z5108 u84 84),Z787,Z787⟩,⟨Z1797,Z5814,Z1797,Z1797⟩,⟨(R (R Z2718 u84 84) u114 114),(R (R (R Z7449 u28 28) u44 44) u108 108),(R (R Z2718 u84 84) u114 114),(R (R Z2718 u84 84) u114 114)⟩,Z3876⟩⟩,⟨⟨⟨(R Z192 u84 84),(R (R Z4400 u50 50) u114 114),(R Z192 u84 84),(R Z192 u84 84)⟩,⟨Z1082,Z5288,Z1082,Z1082⟩,⟨(R u7 Z1993 7),(R (R Z6802 u44 44) u108 108),(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u57 Z3022 57),(R Z7754 u28 28),(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨(R u71 Z368 71),(R Z4766 u84 84),(R u71 Z368 71),(R u71 Z368 71)⟩,⟨(R u121 (R u90 Z1265 90) 121),Z5561,(R u121 (R u90 Z1265 90) 121),(R u121 (R u90 Z1265 90) 121)⟩,⟨(R u74 Z2180 74),(R (R Z6999 u28 28) u52 52),(R u74 Z2180 74),(R u74 Z2180 74)⟩,Z3470⟩,⟨⟨Z631,Z4981,Z631,Z631⟩,⟨(R (R (R Z1630 u30 30) u31 31) u64 64),Z5691,(R (R (R Z1630 u30 30) u31 31) u64 64),(R (R (R Z1630 u30 30) u31 31) u64 64)⟩,⟨(R (R (R Z2477 u44 44) u46 46) u64 64),Z7306,(R (R (R Z2477 u44 44) u46 46) u64 64),(R (R (R Z2477 u44 44) u46 46) u64 64)⟩,Z3733⟩,⟨⟨Z809,(R Z5129 u84 84),Z809,Z809⟩,⟨Z1845,Z5848,Z1845,Z1845⟩,⟨(R Z2770 u125 125),(R (R Z7485 u44 44) u108 108),(R Z2770 u125 125),(R Z2770 u125 125)⟩,Z4002⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4086,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u90 Z907 90),(R (R (R Z5159 u50 50) u84 84) u114 114),(R u90 Z907 90),(R u90 Z907 90)⟩,⟨Z1898,(R (R Z6333 u44 44) u108 108),Z1898,Z1898⟩,⟨(R u127 Z2859 127),Z7572,(R u127 Z2859 127),(R u127 Z2859 127)⟩⟩,⟨⟨Z292,Z4534,Z292,Z292⟩,⟨(R Z1128 u94 94),Z5443,(R Z1128 u94 94),(R Z1128 u94 94)⟩,⟨Z2053,(R Z6876 u52 52),Z2053,Z2053⟩,⟨(R (R u127 (R (R Z3258 u123 123) u125 125) 127) u128 128),(R (R Z7819 u44 44) u108 108),(R (R u127 (R (R Z3258 u123 123) u125 125) 127) u128 128),(R (R u127 (R (R Z3258 u123 123) u125 125) 127) u128 128)⟩⟩,⟨⟨(R u90 (R u74 Z480 74) 90),Z4838,(R u90 (R u74 Z480 74) 90),(R u90 (R u74 Z480 74) 90)⟩,⟨(R u95 Z1372 95),(R (R Z5602 u50 50) u114 114),(R u95 Z1372 95),(R u95 Z1372 95)⟩,⟨Z2325,(R (R Z7198 u44 44) u108 108),Z2325,Z2325⟩,Z3547⟩,⟨⟨Z705,Z5051,Z705,Z705⟩,⟨(R u65 Z1704 65),(R (R Z5741 u50 50) u114 114),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R Z2556 u114 114),Z7377,(R Z2556 u114 114),(R Z2556 u114 114)⟩,Z3809⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z4154 u84 84),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z971,(R Z5188 u84 84),Z971,Z971⟩,⟨Z1931,(R (R Z6561 u28 28) u52 52),Z1931,Z1931⟩,⟨Z2911,(R Z7630 u52 52),Z2911,Z2911⟩⟩,⟨⟨(R u71 Z324 71),Z4642,(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R u71 Z1174 71),Z5492,(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨Z2075,(R Z6915 u52 52),Z2075,Z2075⟩,⟨Z3373,(R (R Z7843 u44 44) u108 108),Z3373,Z3373⟩⟩,⟨⟨Z535,Z4887,Z535,Z535⟩,⟨Z1447,(R (R Z5626 u50 50) u114 114),Z1447,Z1447⟩,⟨(R u126 Z2388 126),(R Z7246 u52 52),(R u126 Z2388 126),(R u126 Z2388 126)⟩,Z3618⟩,⟨⟨(R u95 (R u71 Z751 71) 95),(R Z5089 u84 84),(R u95 (R u71 Z751 71) 95),(R u95 (R u71 Z751 71) 95)⟩,⟨(R Z1764 u114 114),Z5784,(R Z1764 u114 114),(R Z1764 u114 114)⟩,⟨(R Z2663 u123 123),(R (R Z7419 u44 44) u108 108),(R Z2663 u123 123),(R Z2663 u123 123)⟩,Z3858⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z4318,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z1058,Z5255,Z1058,Z1058⟩,⟨Z1972,Z6764,Z1972,Z1972⟩,⟨(R u57 Z2943 57),(R (R Z7714 u44 44) u108 108),(R u57 Z2943 57),(R u57 Z2943 57)⟩⟩,⟨⟨(R u7 Z340 7),Z4749,(R u7 Z340 7),(R u7 Z340 7)⟩,⟨Z1217,Z5538,Z1217,Z1217⟩,⟨(R u121 Z2121 121),Z6960,(R u121 Z2121 121),(R u121 Z2121 121)⟩,Z3432⟩,⟨⟨(R u74 Z583 74),(R Z4917 u84 84),(R u74 Z583 74),(R u74 Z583 74)⟩,⟨(R u127 (R u95 Z1588 95) 127),(R (R Z5657 u50 50) u114 114),(R u127 (R u95 Z1588 95) 127),(R u127 (R u95 Z1588 95) 127)⟩,⟨(R u127 Z2437 127),(R (R Z7283 u44 44) u108 108),(R u127 Z2437 127),(R u127 Z2437 127)⟩,Z3689⟩,⟨⟨Z797,(R Z5113 u84 84),Z797,Z797⟩,⟨Z1808,(R (R Z5826 u50 50) u114 114),Z1808,Z1808⟩,⟨(R Z2743 u54 54),Z7463,(R Z2743 u54 54),(R Z2743 u54 54)⟩,Z3881⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),Z4416,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R (R Z1101 u30 30) u54 54),Z5296,(R (R Z1101 u30 30) u54 54),(R (R Z1101 u30 30) u54 54)⟩,⟨(R u71 Z2010 71),(R (R Z6814 u44 44) u108 108),(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨Z3071,(R (R Z7761 u28 28) u52 52),Z3071,Z3071⟩⟩,⟨⟨Z387,Z4781,Z387,Z387⟩,⟨(R u121 Z1274 121),(R (R Z5566 u50 50) u114 114),(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨(R Z2212 u44 44),(R (R Z7018 u44 44) u108 108),(R Z2212 u44 44),(R Z2212 u44 44)⟩,Z3491⟩,⟨⟨Z646,Z4988,Z646,Z646⟩,⟨(R u95 Z1638 95),(R (R Z5696 u50 50) u114 114),(R u95 Z1638 95),(R u95 Z1638 95)⟩,⟨Z2482,(R (R Z7328 u44 44) u108 108),Z2482,Z2482⟩,Z3739⟩,⟨⟨(R u1 Z823 1),(R Z5135 u84 84),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1854,(R (R Z5857 u50 50) u114 114),Z1854,Z1854⟩,⟨(R u126 Z2807 126),(R Z7499 u52 52),(R u126 Z2807 126),(R u126 Z2807 126)⟩,Z4022⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p31915 ok31915)
