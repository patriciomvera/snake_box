import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1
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
private def s32062 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 3539315) (lf 155653) (lf 155653)) (node (lf 102266125508770) (lf 100067638165556) (lf 102266125508770) (lf 102266125508770)) (node (lf 13758980293) (lf 1130531061228175402) (lf 13758980293) (lf 13758980293)) (node (lf 9224444022773874507946) (lf 7231979454286396899370) (lf 9224444022773874507946) (lf 9224444022773874507946))) (node (node (lf 1687696) (lf 126455917625396) (lf 1687696) (lf 1687696)) (node (lf 12148170915) (lf 9150539925943575281722) (lf 12148170915) (lf 12148170915)) (node (lf 1531272257522401300) (lf 7305658325498614562824) (lf 1531272257522401300) (lf 1531272257522401300)) (lf 1728691)) (node (node (lf 50031738724379) (lf 136355146301546) (lf 50031738724379) (lf 50031738724379)) (node (lf 1126004372998013082) (lf 131956025983066) (lf 1126004372998013082) (lf 1126004372998013082)) (node (lf 9224371956933029675210) (lf 7969849200743446724620) (lf 9224371956933029675210) (lf 9224371956933029675210)) (lf 3244303)) (node (node (lf 6644097059) (lf 105564391079976) (lf 6644097059) (lf 6644097059)) (node (lf 5704818693) (lf 1130494776001740822) (lf 5704818693) (lf 5704818693)) (node (lf 57731273252903) (lf 8560199061995336056858) (lf 57731273252903) (lf 57731273252903)) (lf 3309887))) (node (node (node (lf 1409359877) (lf 3539325) (lf 1409359877) (lf 1409359877)) (node (lf 130304007577771) (lf 116560312827956) (lf 130304007577771) (lf 130304007577771)) (node (lf 6375989319) (lf 1130522266477199422) (lf 6375989319) (lf 6375989319)) (node (lf 13503516619794991923246) (lf 8560262121186212380714) (lf 13503516619794991923246) (lf 13503516619794991923246))) (node (node (lf 1319057) (lf 105565599039546) (lf 1319057) (lf 1319057)) (node (lf 16376045716) (lf 136351925076026) (lf 16376045716) (lf 16376045716)) (node (lf 52232641372183) (lf 7969876220142187741192) (lf 52232641372183) (lf 52232641372183)) (lf 16577781943)) (node (node (lf 15944730714125) (lf 6862999529118679597084) (lf 15944730714125) (lf 15944730714125)) (node (lf 96111964126363120197550110) (lf 1130484879457419272) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 1826911) (lf 7453232284685629177876) (lf 1826911) (lf 1826911)) (lf 3195163)) (node (node (lf 10847144912193109418018) (lf 9150395803058917769260) (lf 10847144912193109418018) (lf 10847144912193109418018)) (node (lf 127007486173379) (lf 1103492969715548186) (lf 127007486173379) (lf 127007486173379)) (node (lf 131407143526567) (lf 7453376406470775062560) (lf 131407143526567) (lf 131407143526567)) (lf 3391821))) (node (node (node (lf 92368641532036) (lf 98967321215016) (lf 92368641532036) (lf 92368641532036)) (node (lf 7449600047) (lf 8043618185729653817398) (lf 7449600047) (lf 7449600047)) (node (lf 16175079629) (lf 1130534362850115672) (lf 16175079629) (lf 16175079629)) (node (lf 132507192107241) (lf 7453376422963449479230) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 1220629) (lf 1572928) (lf 1220629) (lf 1220629)) (node (lf 855784546461073558) (lf 9150539935839179931724) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 9076798001593970114710) (lf 6124985642184786214924) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 2056379)) (node (node (lf 2214846491) (lf 102265050841116) (lf 2214846491) (lf 2214846491)) (node (lf 35738221944865) (lf 1130534357481406472) (lf 35738221944865) (lf 35738221944865)) (node (lf 193520556818520) (lf 7453205264187376533526) (lf 193520556818520) (lf 193520556818520)) (lf 3211559)) (node (node (lf 2751782921) (lf 7896071249239915102252) (lf 2751782921) (lf 2751782921)) (node (lf 7046995977) (lf 1130525562998865952) (lf 7046995977) (lf 7046995977)) (node (lf 7584161895) (lf 972874282441244708) (lf 7584161895) (lf 7584161895)) (lf 3408225))) (node (node (node (lf 112710479093893) (lf 105564659515436) (lf 112710479093893) (lf 112710479093893)) (node (lf 132504104607913) (lf 126456051843126) (lf 132504104607913) (lf 132504104607913)) (node (lf 14698586323) (lf 7305586267904576503816) (lf 14698586323) (lf 14698586323)) (node (lf 811059) (lf 8781623064364780814404) (lf 811059) (lf 811059))) (node (node (lf 7822230220957683957892) (lf 123159664394326) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 1405158271735988264) (lf 131955623329876) (lf 1405158271735988264) (lf 1405158271735988264)) (node (lf 1117015867454570708) (lf 7453205258689818394636) (lf 1117015867454570708) (lf 1117015867454570708)) (lf 3416479)) (node (node (lf 10625756950164884652048) (lf 6862963506918730334248) (lf 10625756950164884652048) (lf 10625756950164884652048)) (node (lf 13624713411) (lf 1130485979774369812) (lf 13624713411) (lf 13624713411)) (node (lf 6913024067) (lf 8560262110191096102934) (lf 6913024067) (lf 6913024067)) (lf 3309873)) (node (node (lf 96768366002312) (lf 8486484153190006341676) (lf 96768366002312) (lf 96768366002312)) (node (lf 120410282221763) (lf 1130512369261789222) (lf 120410282221763) (lf 120410282221763)) (node (lf 1925227) (lf 7453340380972290916390) (lf 1925227) (lf 1925227)) (lf 3244399)))) (node (node (node (node (lf 548883) (lf 3424633) (lf 548883) (lf 548883)) (node (lf 128655344099490) (lf 8043618184630142189620) (lf 128655344099490) (lf 128655344099490)) (node (lf 14832738501) (lf 1130512369932877872) (lf 14832738501) (lf 14832738501)) (node (lf 16175177933) (lf 8781505956480817807402) (lf 16175177933) (lf 16175177933))) (node (node (lf 3288473613) (lf 1474612) (lf 3288473613) (lf 3288473613)) (node (lf 12282388627) (lf 9150566947541339553850) (lf 12282388627) (lf 12282388627)) (node (lf 121510599237829) (lf 6494019600652427411464) (lf 121510599237829) (lf 121510599237829)) (lf 2007221)) (node (node (lf 10404368998033204142098) (lf 2031736) (lf 10404368998033204142098) (lf 10404368998033204142098)) (node (lf 4094124085) (lf 8855491120846208843872) (lf 4094124085) (lf 4094124085)) (node (lf 9224371956382669815962) (lf 8560199054298754662412) (lf 9224371956382669815962) (lf 9224371956382669815962)) (lf 3178773)) (node (node (lf 12013887651) (lf 8043744278822639026216) (lf 12013887651) (lf 12013887651)) (node (lf 112163408068740) (lf 1103492969447112726) (lf 112163408068740) (lf 112163408068740)) (node (lf 65428391780391) (lf 909815090625413152) (lf 65428391780391) (lf 65428391780391)) (lf 3211591))) (node (node (node (lf 2483134469) (lf 98966515908636) (lf 2483134469) (lf 2483134469)) (node (lf 1062946280693907596) (lf 9150593965840568942644) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 1695943) (lf 1103492972534120516) (lf 1695943) (lf 1695943)) (node (lf 131407411994831) (lf 7305793455477668479024) (lf 131407411994831) (lf 131407411994831))) (node (node (lf 1812111379) (lf 128655343566906) (lf 1812111379) (lf 1812111379)) (node (lf 4228309015) (lf 112163071557696) (lf 4228309015) (lf 4228309015)) (node (lf 122610110881943) (lf 7969885227341442498568) (lf 122610110881943) (lf 122610110881943)) (lf 1693419988264484952)) (node (node (lf 88521223397525) (lf 8633886960198017777692) (lf 88521223397525) (lf 88521223397525)) (node (lf 106115691405495) (lf 137997836386312) (lf 106115691405495) (lf 106115691405495)) (node (lf 12913153249393488019486) (lf 7453277320681902964756) (lf 12913153249393488019486) (lf 12913153249393488019486)) (lf 3490077)) (node (node (lf 100066833784994) (lf 100067101294636) (lf 100066833784994) (lf 100066833784994)) (node (lf 126457663250626) (lf 1130531060154433562) (lf 126457663250626) (lf 126457663250626)) (node (lf 131407143297191) (lf 855775192826560548) (lf 131407143297191) (lf 131407143297191)) (lf 3391829))) (node (node (node (lf 11275468937) (lf 116559507521576) (lf 11275468937) (lf 11275468937)) (node (lf 62126769446957) (lf 7896071254737473241142) (lf 62126769446957) (lf 62126769446957)) (node (lf 131956429406412) (lf 5460866824533992112136) (lf 131956429406412) (lf 131956429406412)) (node (lf 16175177961) (lf 8191264200311683235902) (lf 16175177961) (lf 16175177961))) (node (node (lf 10182981059645083369476) (lf 126457528238156) (lf 10182981059645083369476) (lf 10182981059645083369476)) (node (lf 1107989974220062870) (lf 8265105231896812109908) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 66526426882133) (lf 7231790286609372577804) (lf 66526426882133) (lf 66526426882133)) (lf 2056413)) (node (node (lf 2080595991) (lf 8633941003393546321948) (lf 2080595991) (lf 2080595991)) (node (lf 12953567408) (lf 1130485979237498892) (lf 12953567408) (lf 12953567408)) (node (lf 15101321433) (lf 999881586956861462) (lf 15101321433) (lf 15101321433)) (lf 3326247)) (node (node (lf 26940786647049) (lf 8855301941074556616748) (lf 26940786647049) (lf 26940786647049)) (node (lf 1663051) (lf 138000118136868) (lf 1663051) (lf 1663051)) (node (lf 991337) (lf 891820483057057828) (lf 991337) (lf 991337)) (lf 3514795))) (node (node (node (lf 918820095555379332) (lf 123156845821996) (lf 918820095555379332) (lf 918820095555379332)) (node (lf 1080969475564863656) (lf 7527136375461634375738) (lf 1080969475564863656) (lf 1080969475564863656)) (node (lf 14430134467) (lf 8191047997842755108872) (lf 14430134467) (lf 14430134467)) (node (lf 2007267) (lf 8560262136579375169606) (lf 2007267) (lf 2007267))) (node (node (lf 1252047979033059346) (lf 123159932829786) (lf 1252047979033059346) (lf 1252047979033059346)) (node (lf 33539064422427) (lf 8634085150467459645526) (lf 33539064422427) (lf 33539064422427)) (node (lf 136354476007638) (lf 909804095509135372) (lf 136354476007638) (lf 136354476007638)) (lf 3178761)) (node (node (lf 106113677893777) (lf 94569274638376) (lf 106113677893777) (lf 106113677893777)) (node (lf 14161600707) (lf 1130494775867523092) (lf 14161600707) (lf 14161600707)) (node (lf 15772442819) (lf 7453232287984164061210) (lf 15772442819) (lf 15772442819)) (lf 3522869)) (node (node (lf 127555161366664) (lf 8634085127377715462188) (lf 127555161366664) (lf 127555161366664)) (node (lf 129206509461699) (lf 1130525563401519142) (lf 129206509461699) (lf 129206509461699)) (node (lf 58830516477995) (lf 7969876236634862157862) (lf 58830516477995) (lf 58830516477995)) (lf 3342703)))) (node (node (node (node (lf 1335429) (lf 3187075) (lf 1335429) (lf 1335429)) (node (lf 26941055131661) (lf 8043645206227906461748) (lf 26941055131661) (lf 26941055131661)) (node (lf 15906480269) (lf 1130525564072607792) (lf 15906480269) (lf 15906480269)) (node (lf 1957999) (lf 8560172049193664806954) (lf 1957999) (lf 1957999))) (node (node (lf 9731940489) (lf 116560447045686) (lf 9731940489) (lf 9731940489)) (node (lf 1482805) (lf 8855446063959214129210) (lf 1482805) (lf 1482805)) (node (lf 9003002018649834406084) (lf 7453277314084833198088) (lf 9003002018649834406084) (lf 9003002018649834406084)) (lf 8121147447)) (node (node (lf 120409073885339) (lf 92369446043676) (lf 120409073885339) (lf 120409073885339)) (node (lf 4362575917) (lf 8855491124144743727206) (lf 4362575917) (lf 4362575917)) (node (lf 14832853149) (lf 7453178241490100633620) (lf 14832853149) (lf 14832853149)) (lf 3293461)) (node (node (lf 3557105701) (lf 9150620980841263448104) (lf 3557105701) (lf 3557105701)) (node (lf 6912794691) (lf 1130491477735243802) (lf 6912794691) (lf 6912794691)) (node (lf 131407277777123) (lf 7453250305681208459296) (lf 131407277777123) (lf 131407277777123)) (lf 3342663))) (node (node (node (lf 9463472261) (lf 117658213859356) (lf 9463472261) (lf 9463472261)) (node (lf 3288719399) (lf 128654940913716) (lf 3288719399) (lf 3288719399)) (node (lf 14966972619) (lf 1130514570432561222) (lf 14966972619) (lf 14966972619)) (node (lf 131957436268750) (lf 7969885249331675054128) (lf 131957436268750) (lf 131957436268750))) (node (node (lf 12013707411) (lf 116561118134336) (lf 12013707411) (lf 12013707411)) (node (lf 34638307581975) (lf 117660629778496) (lf 34638307581975) (lf 34638307581975)) (node (lf 122609976533143) (lf 8781559980984648679432) (lf 122609976533143) (lf 122609976533143)) (lf 1121531563521933528)) (node (node (lf 121506840682645) (lf 100066027552796) (lf 121506840682645) (lf 121506840682645)) (node (lf 12886466742) (lf 1130507969201946632) (lf 12886466742) (lf 12886466742)) (node (lf 122610245099727) (lf 7969876226739257507860) (lf 122610245099727) (lf 122610245099727)) (lf 3244321)) (node (node (lf 126456052375714) (lf 8043618180232095678508) (lf 126456052375714) (lf 126456052375714)) (node (lf 5973270597) (lf 1130496975696117792) (lf 5973270597) (lf 5973270597)) (node (lf 8781695141208057757862) (lf 909820588183601188) (lf 8781695141208057757862) (lf 8781695141208057757862)) (lf 3539285))) (node (node (node (lf 42334217805837) (lf 126455112319016) (lf 42334217805837) (lf 42334217805837)) (node (lf 91882494649641645491159056) (lf 116560447045686) (lf 91882494649641645491159056) (lf 91882494649641645491159056)) (node (lf 131956429389968) (lf 7231754255613330292744) (lf 131956429389968) (lf 131956429389968)) (node (lf 1085498367919587504) (lf 8781623061066245931070) (lf 1085498367919587504) (lf 1085498367919587504))) (node (node (lf 99516339626117) (lf 119860995244116) (lf 99516339626117) (lf 99516339626117)) (node (lf 8120623157) (lf 8634085149367948017748) (lf 8120623157) (lf 8120623157)) (node (lf 6510288981) (lf 8191020978444014092300) (lf 6510288981) (lf 6510288981)) (lf 3187075)) (node (node (lf 6375596055) (lf 8634058096983858167836) (lf 6375596055) (lf 6375596055)) (node (lf 1597507) (lf 1130494775330652172) (lf 1597507) (lf 1597507)) (node (lf 123709890961569) (lf 7453277321781414592534) (lf 123709890961569) (lf 123709890961569)) (lf 3260715)) (node (node (lf 3288670217) (lf 8265096202707324796972) (lf 3288670217) (lf 3288670217)) (node (lf 58829979607107) (lf 134703730999332) (lf 58829979607107) (lf 58829979607107)) (node (lf 132506789404841) (lf 972886377069330468) (lf 132506789404841) (lf 132506789404841)) (lf 3457381))) (node (node (node (lf 253969) (lf 136350985551916) (lf 253969) (lf 253969)) (node (lf 1466419) (lf 8265006138411358617658) (lf 1466419) (lf 1466419)) (node (lf 8043744303020015894674) (lf 747672307484622856) (lf 8043744303020015894674) (lf 8043744303020015894674)) (lf 2023651)) (node (node (lf 12215050386) (lf 131956428636256) (lf 12215050386) (lf 12215050386)) (node (lf 94905178124558541550665770) (lf 128657222615126) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 52232909905947) (lf 7453250294686092181516) (lf 52232909905947) (lf 52232909905947)) (lf 3293449)) (node (node (lf 123156108116112) (lf 8486313014205142695976) (lf 123156108116112) (lf 123156108116112)) (node (lf 1613893) (lf 1103492969312894996) (lf 1613893) (lf 1613893)) (node (lf 195720049868868) (lf 7969849208440028119066) (lf 195720049868868) (lf 195720049868868)) (lf 3309881)) (node (node (lf 32438747488291) (lf 9150620983040286703660) (lf 32438747488291) (lf 32438747488291)) (node (lf 1053955576194228418) (lf 1130507971483648042) (lf 1053955576194228418) (lf 1053955576194228418)) (node (lf 131407411962059) (lf 7969903258232626429990) (lf 131407411962059) (lf 131407411962059)) (lf 3457393)))) (node (node (node (node (lf 1597603) (lf 3416479) (lf 1597603) (lf 1597603)) (node (lf 26941055082509) (lf 112162266251316) (lf 26941055082509) (lf 26941055082509)) (node (lf 1695823) (lf 1130512370872401982) (lf 1695823) (lf 1695823)) (node (lf 61030076833871) (lf 7969903260431649685546) (lf 61030076833871) (lf 61030076833871))) (node (node (lf 10805715081) (lf 128655075131446) (lf 10805715081) (lf 10805715081)) (node (lf 3557072917) (lf 126456320278586) (lf 3557072917) (lf 3557072917)) (node (lf 9003002018649834291348) (lf 7969849198544423469064) (lf 9003002018649834291348) (lf 9003002018649834291348)) (lf 16712130791)) (node (node (lf 119859250946194) (lf 7084324429206577840156) (lf 119859250946194) (lf 119859250946194)) (node (lf 4094009373) (lf 131957099724906) (lf 4094009373) (lf 4094009373)) (node (lf 14832804045) (lf 7969714097152671875092) (lf 14832804045) (lf 14832804045)) (lf 3277079)) (node (node (lf 10846928735012546469922) (lf 7084360466799689891884) (lf 10846928735012546469922) (lf 10846928735012546469922)) (node (lf 56630151012419) (lf 1130500273828397082) (lf 56630151012419) (lf 56630151012419)) (node (lf 131407277777063) (lf 7969849211738563002400) (lf 131407277777063) (lf 131407277777063)) (lf 3195211))) (node (node (node (lf 13221601413) (lf 131951865233436) (lf 13221601413) (lf 13221601413)) (node (lf 4228243499) (lf 7084387493895012302902) (lf 4228243499) (lf 4228243499)) (node (lf 16040845519) (lf 1130522267282505802) (lf 16040845519) (lf 16040845519)) (node (lf 62129856913457) (lf 7453367415764194721854) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 14161207443) (lf 126456722931776) (lf 14161207443) (lf 14161207443)) (node (lf 105015642742935) (lf 128655746220096) (lf 105015642742935) (lf 105015642742935)) (node (lf 8191327264458147414166) (lf 5534689831825006821388) (lf 8191327264458147414166) (lf 8191327264458147414166)) (lf 1007707)) (node (node (lf 990879889489084564) (lf 8043618171436002656284) (lf 990879889489084564) (lf 990879889489084564)) (node (lf 4362592305) (lf 1130514566271811592) (lf 4362592305) (lf 4362592305)) (node (lf 123160269340878) (lf 8191327227616722354196) (lf 123160269340878) (lf 123160269340878)) (lf 3195173)) (node (node (lf 22542605918217) (lf 9150422824656682041388) (lf 22542605918217) (lf 22542605918217)) (node (lf 5973270537) (lf 1130512368859136032) (lf 5973270537) (lf 5973270537)) (node (lf 1908841) (lf 855780690384781348) (lf 1908841) (lf 1908841)) (lf 3490139))) (node (node (node (lf 95118293082253) (lf 1376296) (lf 95118293082253) (lf 95118293082253)) (node (lf 106114751766673) (lf 8634058111277509328950) (lf 106114751766673) (lf 106114751766673)) (node (lf 5704933443) (lf 666607514057605128) (lf 5704933443) (lf 5704933443)) (node (lf 1007715) (lf 8781541999571487998020) (lf 1007715) (lf 1007715))) (node (node (lf 810733704834072708) (lf 131955623329876) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 4362510377) (lf 126458065109076) (lf 4362510377) (lf 4362510377)) (node (lf 123709622509781) (lf 693631310845132812) (lf 123709622509781) (lf 123709622509781)) (lf 3252619)) (node (node (lf 35736342732817) (lf 9150638988642703196188) (lf 35736342732817) (lf 35736342732817)) (node (lf 5570617411) (lf 1130512367516958732) (lf 5570617411) (lf 5570617411)) (node (lf 1859683) (lf 8191237156723686408214) (lf 1859683) (lf 1859683)) (lf 3178801)) (node (node (lf 97318121824393) (lf 9150539918246993887276) (lf 97318121824393) (lf 97318121824393)) (node (lf 12175328519692063694914) (lf 1130496976098770982) (lf 12175328519692063694914) (lf 12175328519692063694914)) (node (lf 131957033582760) (lf 7453250308979743342630) (lf 131957033582760) (lf 131957033582760)) (lf 3359083))) (node (node (node (lf 647199) (lf 116560312827956) (lf 647199) (lf 647199)) (node (lf 3691405347) (lf 105565599039546) (lf 3691405347) (lf 3691405347)) (node (lf 1531272257522516036) (lf 909801896485879816) (lf 1531272257522516036) (lf 1531272257522516036)) (lf 2056403)) (node (node (lf 117659959222418) (lf 131956831289446) (lf 117659959222418) (lf 117659959222418)) (node (lf 105015911276699) (lf 9150621008329054142554) (lf 105015911276699) (lf 105015911276699)) (node (lf 12765696389844703002650) (lf 7453277316283856453644) (lf 12765696389844703002650) (lf 12765696389844703002650)) (lf 3260685)) (node (node (lf 1335331) (lf 7822257249148155150376) (lf 1335331) (lf 1335331)) (node (lf 5704884293) (lf 1130534358286712852) (lf 5704884293) (lf 5704884293)) (node (lf 195720049623076) (lf 7453376403172240179226) (lf 195720049623076) (lf 195720049623076)) (lf 3162431)) (node (node (lf 10994736881380184383522) (lf 128654404042796) (lf 10994736881380184383522) (lf 10994736881380184383522)) (node (lf 1679437) (lf 909820591472197674) (lf 1679437) (lf 1679437)) (node (lf 9224444023324234498250) (lf 8560262118987189125158) (lf 9224444023324234498250) (lf 9224444023324234498250)) (lf 3391859))))) (node (node (node (node (node (lf 286725) (lf 3252619) (lf 286725) (lf 286725)) (node (lf 128654404575394) (lf 7084387492795500675124) (lf 128654404575394) (lf 128654404575394)) (node (lf 15906480331) (lf 1130534359763107882) (lf 15906480331) (lf 15906480331)) (node (lf 16175177963) (lf 7453340383171314171946) (lf 16175177963) (lf 16175177963))) (node (node (lf 1187857) (lf 128654940913716) (lf 1187857) (lf 1187857)) (node (lf 12148170899) (lf 116560715481146) (lf 12148170899) (lf 12148170899)) (node (lf 121510599237843) (lf 7453232278088559411208) (lf 121510599237843) (lf 121510599237843)) (lf 9224480056518695862450)) (node (node (lf 50031738740763) (lf 1917034) (lf 50031738740763) (lf 50031738740763)) (node (lf 1126002723126591642) (lf 136354072559706) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 9224371956933029675162) (lf 7453367388276404027404) (lf 9224371956933029675162) (lf 9224371956933029675162)) (lf 3260687)) (node (node (lf 11476983971) (lf 7822338313941447966760) (lf 11476983971) (lf 11476983971)) (node (lf 117111747289283) (lf 1130496975025029142) (lf 117111747289283) (lf 117111747289283)) (node (lf 61029808365639) (lf 8781559990880253329434) (lf 61029808365639) (lf 61029808365639)) (lf 3350935))) (node (node (node (lf 2483101701) (lf 3383707) (lf 2483101701) (lf 2483101701)) (node (lf 130304007577741) (lf 117659824472116) (lf 130304007577741) (lf 130304007577741)) (node (lf 7449731143) (lf 1130525565012131902) (lf 7449731143) (lf 7449731143)) (node (lf 132507192090855) (lf 7231979457584931782704) (lf 132507192090855) (lf 132507192090855))) (node (node (lf 1450129) (lf 116560715481146) (lf 1450129) (lf 1450129)) (node (lf 1499191) (lf 7822338327135587500096) (lf 1499191) (lf 1499191)) (node (lf 103367511432038939215151174) (lf 8560172030501967134728) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (lf 16577650871)) (node (node (lf 18143888187405) (lf 7527082315773431414812) (lf 18143888187405) (lf 18143888187405)) (node (lf 11732417495893935505438) (lf 1130485978969063432) (lf 11732417495893935505438) (lf 11732417495893935505438)) (node (lf 53332690034775) (lf 7969741118750436147220) (lf 53332690034775) (lf 53332690034775)) (lf 3244315)) (node (node (lf 100616656707747) (lf 98967589650476) (lf 100616656707747) (lf 100616656707747)) (node (lf 127008023044291) (lf 909811795379175450) (lf 127008023044291) (lf 127008023044291)) (node (lf 127008828350631) (lf 8191264183819008819232) (lf 127008828350631) (lf 127008828350631)) (lf 3457357))) (node (node (node (lf 9664798852) (lf 100066832859176) (lf 9664798852) (lf 9664798852)) (node (lf 1450033) (lf 8486340043499488362550) (lf 1450033) (lf 1450033)) (node (lf 15101173905) (lf 1130531064717836382) (lf 15101173905) (lf 15101173905)) (node (lf 16175194345) (lf 7969885257028256448574) (lf 16175194345) (lf 16175194345))) (node (node (lf 46732801187861) (lf 116561923440716) (lf 46732801187861) (lf 46732801187861)) (node (lf 1107989974220161190) (lf 116561923440716) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 1777753) (lf 6272559594774731063308) (lf 1777753) (lf 1777753)) (lf 1007677)) (node (node (lf 2214846487) (lf 7822284264148849655836) (lf 2214846487) (lf 2214846487)) (node (lf 4362477601) (lf 1103463281961631756) (lf 4362477601) (lf 4362477601)) (node (lf 1585320401457315872) (lf 747680004066017302) (lf 1585320401457315872) (lf 1585320401457315872)) (lf 3227943)) (node (node (lf 7046766631) (lf 8043645201829859950636) (lf 7046766631) (lf 7046766631)) (node (lf 7047159817) (lf 1130531060557086752) (lf 7047159817) (lf 7047159817)) (node (lf 8121032807) (lf 1044931877552914468) (lf 8121032807) (lf 8121032807)) (lf 3440993))) (node (node (node (lf 112711552835717) (lf 116559775957036) (lf 112711552835717) (lf 112711552835717)) (node (lf 132503030800529) (lf 128655075131446) (lf 132503030800529) (lf 132503030800529)) (node (lf 14295916739) (lf 7453160220494521352200) (lf 14295916739) (lf 14295916739)) (node (lf 13651140118577370775602) (lf 8781695121958818873412) (lf 13651140118577370775602) (lf 13651140118577370775602))) (node (node (lf 954862087519248516) (lf 131955757547606) (lf 954862087519248516) (lf 954862087519248516)) (node (lf 1405189058732671016) (lf 136353669906516) (lf 1405189058732671016) (lf 1405189058732671016)) (node (lf 123159866687700) (lf 855760899175383052) (lf 123159866687700) (lf 123159866687700)) (lf 3482023)) (node (node (lf 87046201075363972919820304) (lf 8264916056523206393896) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (node (lf 14161584323) (lf 1130488178797658132) (lf 14161584323) (lf 14161584323)) (node (lf 15772475619) (lf 7453205266386399789082) (lf 15772475619) (lf 15772475619)) (lf 3424565)) (node (node (lf 127555161366694) (lf 8634058105779951190060) (lf 127555161366694) (lf 127555161366694)) (node (lf 129206375243971) (lf 1103492970520854566) (lf 129206375243971) (lf 129206375243971)) (node (lf 61030076801099) (lf 7969849215037097885734) (lf 61030076801099) (lf 61030076801099)) (lf 3260783)))) (node (node (node (node (lf 548899) (lf 3449251) (lf 548899) (lf 548899)) (node (lf 1417261) (lf 8633913994989921583156) (lf 1417261) (lf 1417261)) (node (lf 15906480325) (lf 1103492971191943216) (lf 15906480325) (lf 15906480325)) (node (lf 16175177901) (lf 7305793452179133595690) (lf 16175177901) (lf 16175177901))) (node (node (lf 2214731785) (lf 102266795671606) (lf 2214731785) (lf 2214731785)) (node (lf 12550824099) (lf 119859250413626) (lf 12550824099) (lf 12550824099)) (node (lf 121510599237781) (lf 7231889363602151653384) (lf 121510599237781) (lf 121510599237781)) (lf 2023543)) (node (node (lf 10404369013426501148690) (lf 6346436651858344083484) (lf 10404369013426501148690) (lf 10404369013426501148690)) (node (lf 4094124077) (lf 128657893703776) (lf 4094124077) (lf 4094124077)) (node (lf 15101305051) (lf 7453160227091591118868) (lf 15101305051) (lf 15101305051)) (lf 3195157)) (node (node (lf 15235113123) (lf 117659019165736) (lf 15235113123) (lf 15235113123)) (node (lf 116561454579844) (lf 1130514567211335702) (lf 116561454579844) (lf 116561454579844)) (node (lf 61029808136231) (lf 999887084515000352) (lf 61029808136231) (lf 61029808136231)) (lf 3227975))) (node (node (node (lf 4630618117) (lf 100066027552796) (lf 4630618117) (lf 4630618117)) (node (lf 129753983303820) (lf 123157382692916) (lf 129753983303820) (lf 129753983303820)) (node (lf 1827023) (lf 1130522266879852612) (lf 1827023) (lf 1827023)) (node (lf 1080995317913796814) (lf 7453367408067613327408) (lf 1080995317913796814) (lf 1080995317913796814))) (node (node (lf 1812127763) (lf 136351925076026) (lf 1812127763) (lf 1812127763)) (node (lf 3691307031) (lf 7896161332227578953792) (lf 3691307031) (lf 3691307031)) (node (lf 119311441649815) (lf 8560181037701221892104) (lf 119311441649815) (lf 119311441649815)) (lf 136905775456473)) (node (node (lf 88521223397517) (lf 9150395794262824747036) (lf 88521223397517) (lf 88521223397517)) (node (lf 105565935583414) (lf 1130494775062216712) (lf 105565935583414) (lf 105565935583414)) (node (lf 12913148743045081579550) (lf 7969786154746709934100) (lf 12913148743045081579550) (lf 12913148743045081579550)) (lf 3522845)) (node (node (lf 126455112851618) (lf 7084387488397454164012) (lf 126455112851618) (lf 126455112851618)) (node (lf 126458200121538) (lf 1130534358689366042) (lf 126458200121538) (lf 126458200121538)) (node (lf 135805189808295) (lf 909818389160312868) (lf 135805189808295) (lf 135805189808295)) (lf 3424597))) (node (node (node (lf 92368641532036) (lf 117659019165736) (lf 92368641532036) (lf 92368641532036)) (node (lf 62125695672337) (lf 8043645207327418089526) (lf 62125695672337) (lf 62125695672337)) (node (lf 123159128408208) (lf 630578717038575624) (lf 123159128408208) (lf 123159128408208)) (node (lf 132507057856689) (lf 8560199081786545356862) (lf 132507057856689) (lf 132507057856689))) (node (node (lf 99516339626131) (lf 136353133035596) (lf 99516339626131) (lf 99516339626131)) (node (lf 9076653868811560468630) (lf 8634040113371674230868) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 6510288983) (lf 7305577262904345001996) (lf 6510288983) (lf 6510288983)) (lf 1941725)) (node (node (lf 4228112411) (lf 8855301932278463594524) (lf 4228112411) (lf 4228112411)) (node (lf 12953567392) (lf 1130488178260787212) (lf 12953567392) (lf 12953567392)) (node (lf 123710025179297) (lf 7453232285785140805654) (lf 123710025179297) (lf 123710025179297)) (lf 3162411)) (node (node (lf 57727649128485) (lf 105564659515436) (lf 57727649128485) (lf 57727649128485)) (node (lf 50032947060803) (lf 138000520839204) (lf 50032947060803) (lf 50032947060803)) (node (lf 8121032745) (lf 909834881834975268) (lf 8121032745) (lf 8121032745)) (lf 3375461))) (node (node (node (lf 918828891648401540) (lf 126455380754476) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 1080961228892078224) (lf 7822284280641524072506) (lf 1080961228892078224) (lf 1080961228892078224)) (node (lf 14430134419) (lf 720650709586149384) (lf 14430134419) (lf 14430134419)) (node (lf 2007251) (lf 8781623065464292442182) (lf 2007251) (lf 2007251))) (node (node (lf 1252047979033116695) (lf 136354072559706) (lf 1252047979033116695) (lf 1252047979033116695)) (node (lf 34638576115739) (lf 9150593984532266614870) (lf 34638576115739) (lf 34638576115739)) (node (lf 136354476007636) (lf 972854491231846412) (lf 136354476007636) (lf 136354476007636)) (lf 3211529)) (node (node (lf 123708011454621) (lf 6862999535715749363752) (lf 123708011454621) (lf 123708011454621)) (node (lf 15235342531) (lf 1130496974890811412) (lf 15235342531) (lf 15235342531)) (node (lf 15772442787) (lf 7453250302382673575962) (lf 15772442787) (lf 15772442787)) (lf 3178809)) (node (node (lf 1400875) (lf 8855446056262632734764) (lf 1400875) (lf 1400875)) (node (lf 129207314800843) (lf 1130531060959739942) (lf 129207314800843) (lf 129207314800843)) (node (lf 13355992209000575549482) (lf 8560172046994641551398) (lf 13355992209000575549482) (lf 13355992209000575549482)) (lf 3375473)))) (node (node (node (node (lf 1597573) (lf 3219847) (lf 1597573) (lf 1597573)) (node (lf 33538124898341) (lf 8633941016587685855284) (lf 33538124898341) (lf 33538124898341)) (node (lf 121509793800333) (lf 1130531061630828592) (lf 121509793800333) (lf 121509793800333)) (node (lf 62129856929895) (lf 7453376411968333201450) (lf 62129856929895) (lf 62129856929895))) (node (node (lf 10805715085) (lf 117659958689846) (lf 10805715085) (lf 10805715085)) (node (lf 3557187621) (lf 9150593969139103825978) (lf 3557187621) (lf 3557187621)) (node (lf 9003002018649834406036) (lf 7969786148149640167432) (lf 9003002018649834406036) (lf 9003002018649834406036)) (lf 7986798679)) (node (node (lf 102265051635858) (lf 6641602571436743295004) (lf 102265051635858) (lf 102265051635858)) (node (lf 4362575901) (lf 128658296356966) (lf 4362575901) (lf 4362575901)) (node (lf 15101305045) (lf 8191048004439824875540) (lf 15101305045) (lf 15101305045)) (lf 3162391)) (node (node (lf 3557138469) (lf 128654135607336) (lf 3557138469) (lf 3557138469)) (node (lf 6912860231) (lf 137999044345882) (lf 6912860231) (lf 6912860231)) (node (lf 128108608643239) (lf 7453277327278972731424) (lf 128108608643239) (lf 128108608643239)) (lf 3408201))) (node (node (node (lf 10000343173) (lf 119857237147676) (lf 10000343173) (lf 10000343173)) (node (lf 4228259887) (lf 9150666023434607001652) (lf 4228259887) (lf 4228259887)) (node (lf 16040714443) (lf 1130525565549002822) (lf 16040714443) (lf 16040714443)) (node (lf 131957436235982) (lf 7969903263730184568880) (lf 131957436235982) (lf 131957436235982))) (node (node (lf 14161191059) (lf 117660629778496) (lf 14161191059) (lf 14161191059)) (node (lf 65425170161703) (lf 8634058116775067467840) (lf 65425170161703) (lf 65425170161703)) (node (lf 135804653068439) (lf 8560262102494514708488) (lf 135804653068439) (lf 135804653068439)) (lf 136905574121688)) (node (node (lf 121506840682637) (lf 7084387479601361141788) (lf 121506840682637) (lf 121506840682637)) (node (lf 12819316918) (lf 1130511267736879112) (lf 12819316918) (lf 12819316918)) (node (lf 1008928926708973774) (lf 7453376399873705295892) (lf 1008928926708973774) (lf 1008928926708973774)) (lf 3277089)) (node (node (lf 1384489) (lf 8486340038001930223660) (lf 1384489) (lf 1384489)) (node (lf 7047012421) (lf 1130500274231050272) (lf 7047012421) (lf 7047012421)) (node (lf 9076843046387410583718) (lf 972870983906312228) (lf 9076843046387410583718) (lf 9076843046387410583718)) (lf 3490135))) (node (node (node (lf 9887652997286160605188) (lf 128654135607336) (lf 9887652997286160605188) (lf 9887652997286160605188)) (node (lf 106114751766697) (lf 8043744286519220420662) (lf 106114751766697) (lf 106114751766697)) (node (lf 1728595) (lf 7453115184498247565320) (lf 1728595) (lf 1728595)) (node (lf 1007735) (lf 8781695118660283990078) (lf 1007735) (lf 1007735))) (node (node (lf 117108525670533) (lf 123159530176596) (lf 117108525670533) (lf 117108525670533)) (node (lf 4362526761) (lf 9150593983432754987092) (lf 4362526761) (lf 4362526761)) (node (lf 66526963769429) (lf 8559955859918876213260) (lf 66526963769429) (lf 66526963769429)) (lf 3195139)) (node (node (lf 6375858207) (lf 123155772080156) (lf 6375858207) (lf 6375858207)) (node (lf 4765294659) (lf 1130496974353940492) (lf 4765294659) (lf 4765294659)) (node (lf 15101304993) (lf 7453340372176197894166) (lf 15101304993) (lf 15101304993)) (lf 3309867)) (node (node (lf 7046832169) (lf 8486457131592242069548) (lf 7046832169) (lf 7046832169)) (node (lf 12175256455500821782594) (lf 138002265882660) (lf 12175256455500821782594) (lf 12175256455500821782594)) (node (lf 136904835915945) (lf 999910174259494948) (lf 136904835915945) (lf 136904835915945)) (lf 3506533))) (node (node (node (lf 385041) (lf 1409068) (lf 385041) (lf 385041)) (node (lf 3691421747) (lf 8486367067296275890234) (lf 3691421747) (lf 3691421747)) (node (lf 1744981) (lf 765686706262540296) (lf 1744981) (lf 1744981)) (lf 2023635)) (node (node (lf 14362534034) (lf 136354475212896) (lf 14362534034) (lf 14362534034)) (node (lf 94905178124558541550665754) (lf 131955757547606) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 52232909840411) (lf 7969759128750899150860) (lf 52232909840411) (lf 52232909840411)) (lf 3178765)) (node (node (lf 123158188531868) (lf 98967321215016) (lf 123158188531868) (lf 123158188531868)) (node (lf 565315) (lf 1130514567077117972) (lf 565315) (lf 565315)) (node (lf 195720049868836) (lf 7453367395972985421850) (lf 195720049868836) (lf 195720049868836)) (lf 3359035)) (node (node (lf 10994520702001000833058) (lf 126455380754476) (lf 10994520702001000833058) (lf 10994520702001000833058)) (node (lf 1053962173398221003) (lf 1130511270018580522) (lf 1053962173398221003) (lf 1053962173398221003)) (node (lf 131407411962027) (lf 8191264187117543702566) (lf 131407411962027) (lf 131407411962027)) (lf 3482023)))) (node (node (node (node (lf 106663500726404) (lf 3441021) (lf 106663500726404) (lf 106663500726404)) (node (lf 11068316686594672508964) (lf 8486457135990288580660) (lf 11068316686594672508964) (lf 11068316686594672508964)) (node (lf 5302214727) (lf 1103492972131467326) (lf 5302214727) (lf 5302214727)) (node (lf 61030076833839) (lf 8191264189316566958122) (lf 61030076833839) (lf 61030076833839))) (node (node (lf 11879456905) (lf 131953610063926) (lf 11879456905) (lf 11879456905)) (node (lf 11363464594523139899412) (lf 9150639005135377612858) (lf 11363464594523139899412) (lf 11363464594523139899412)) (node (lf 1761367) (lf 8560145008904202862600) (lf 1761367) (lf 1761367)) (lf 16712130775)) (node (node (lf 1286173) (lf 8043555121041219354652) (lf 1286173) (lf 1286173)) (node (lf 1564735) (lf 136355146301546) (lf 1564735) (lf 1564735)) (node (lf 14832803997) (lf 792714901499183124) (lf 14832803997) (lf 14832803997)) (lf 3293463)) (node (node (lf 10847144907794660253730) (lf 7822230229749414133804) (lf 10847144907794660253730) (lf 10847144907794660253730)) (node (lf 56630687948871) (lf 1130507970409906202) (lf 56630687948871) (lf 56630687948871)) (node (lf 135805324288199) (lf 8191210140623480274976) (lf 135805324288199) (lf 135805324288199)) (lf 3260747))) (node (node (node (lf 13221666949) (lf 136349911810076) (lf 13221666949) (lf 13221666949)) (node (lf 7449468971) (lf 7527109351664846848054) (lf 7449468971) (lf 7449468971)) (node (lf 15101190349) (lf 1130525565817438282) (lf 15101190349) (lf 15101190349)) (node (lf 202317723713640) (lf 7969876249829001691198) (lf 202317723713640) (lf 202317723713640))) (node (node (lf 12013756563) (lf 128655746220096) (lf 12013756563) (lf 12013756563)) (node (lf 135802505322663) (lf 136352327729216) (lf 135802505322663) (lf 135802505322663)) (node (lf 9076798002144061571222) (lf 5682263784414951669772) (lf 9076798002144061571222) (lf 9076798002144061571222)) (lf 1007675)) (node (node (lf 990879889489084556) (lf 8633913981795782049820) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 4362592289) (lf 1130522262853320712) (lf 4362592289) (lf 4362592289)) (node (lf 122610177982670) (lf 8560262109091584475156) (lf 122610177982670) (lf 122610177982670)) (lf 3227941)) (node (node (lf 3288670247) (lf 102266124582956) (lf 3288670247) (lf 3288670247)) (node (lf 7047012361) (lf 1103492970118201376) (lf 7047012361) (lf 7047012361)) (node (lf 7584161895) (lf 882802288551657508) (lf 7584161895) (lf 7584161895)) (lf 3162463))) (node (node (node (lf 112710479126669) (lf 98967589650476) (lf 112710479126669) (lf 112710479126669)) (node (lf 132504104607917) (lf 119858981978166) (lf 132504104607917) (lf 132504104607917)) (node (lf 6107619411) (lf 7305577260705321746440) (lf 6107619411) (lf 6107619411)) (node (lf 1007699) (lf 8560199085085080240196) (lf 1007699) (lf 1007699))) (node (node (lf 954848892909928580) (lf 136353669906516) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 8120705077) (lf 9150639019429028773972) (lf 8120705077) (lf 8120705077)) (node (lf 136903762043093) (lf 7453178237092054122508) (lf 136903762043093) (lf 136903762043093)) (lf 3260675)) (node (node (lf 53328528777233) (lf 9150666010240467468316) (lf 53328528777233) (lf 53328528777233)) (node (lf 6644359235) (lf 1130514566540247052) (lf 6644359235) (lf 6644359235)) (node (lf 843875) (lf 8560172038198548529174) (lf 843875) (lf 843875)) (lf 3211569)) (node (node (lf 128104984289447) (lf 116559775957036) (lf 128104984289447) (lf 128104984289447)) (node (lf 113813212455107) (lf 1130500274633703462) (lf 113813212455107) (lf 113813212455107)) (node (lf 136355080093864) (lf 7453277330577507614758) (lf 136355080093864) (lf 136355080093864)) (lf 3391851))) (node (node (node (lf 647215) (lf 117659824472116) (lf 647215) (lf 647215)) (node (lf 3691405331) (lf 112162668904506) (lf 3691405331) (lf 3691405331)) (node (lf 1531272257522515988) (lf 1044909887320260616) (lf 1531272257522515988) (lf 1531272257522515988)) (lf 2056371)) (node (node (lf 1269787) (lf 136354877866086) (lf 1269787) (lf 1269787)) (node (lf 105015911211163) (lf 126458467762266) (lf 105015911211163) (lf 105015911211163)) (node (lf 12765696388194831515674) (lf 7969786150348663422988) (lf 12765696388194831515674) (lf 12765696388194831515674)) (lf 3293453)) (node (node (lf 2617548835) (lf 8486340035802906968104) (lf 2617548835) (lf 2617548835)) (node (lf 630853) (lf 1130488178931875862) (lf 630853) (lf 630853)) (node (lf 1892455) (lf 8191246166121964421146) (lf 1892455) (lf 1892455)) (lf 3211583)) (node (node (lf 10994736881380318601250) (lf 131952938975276) (lf 10994736881380318601250) (lf 10994736881380318601250)) (node (lf 42336231399437) (lf 1130514568553513002) (lf 42336231399437) (lf 42336231399437)) (node (lf 9224444023324234498218) (lf 7453277332776530870314) (lf 9224444023324234498218) (lf 9224444023324234498218)) (lf 3424627))))) (node (node (node (node (node (lf 548869) (lf 3375481) (lf 548869) (lf 548869)) (node (lf 128655344107691) (lf 7822257255745224917044) (lf 128655344107691) (lf 128655344107691)) (node (lf 13758980237) (lf 1130507971886301232) (lf 13758980237) (lf 13758980237)) (node (lf 15906726093) (lf 7969849217236121141290) (lf 15906726093) (lf 15906726093))) (node (node (lf 1140957193) (lf 131953475846196) (lf 1140957193) (lf 1140957193)) (node (lf 12550856883) (lf 117660227125306) (lf 12550856883) (lf 12550856883)) (node (lf 119311307530437) (lf 7969741112153366380552) (lf 119311307530437) (lf 119311307530437)) (lf 2040053)) (node (node (lf 50031738707987) (lf 136355548954736) (lf 50031738707987) (lf 50031738707987)) (node (lf 9224227823600260169882) (lf 9150621011627589025888) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 9224371956933029609626) (lf 8560172032700990390284) (lf 9224371956933029609626) (lf 9224371956933029609626)) (lf 3293455)) (node (node (lf 12013854883) (lf 8634031081983163662376) (lf 12013854883) (lf 12013854883)) (node (lf 117111747289221) (lf 1130500273559961622) (lf 117111747289221) (lf 117111747289221)) (node (lf 61029808365607) (lf 882793492458536992) (lf 61029808365607) (lf 61029808365607)) (lf 3547567))) (node (node (node (lf 4630585349) (lf 92369446043676) (lf 4630585349) (lf 4630585349)) (node (lf 96768634470540) (lf 9150566944242804670516) (lf 96768634470540) (lf 96768634470540)) (node (lf 7449862223) (lf 1130531062570352702) (lf 7449862223) (lf 7449862223)) (node (lf 132507192090831) (lf 7453340386469849055280) (lf 132507192090831) (lf 132507192090831))) (node (node (lf 1204243) (lf 117660227125306) (lf 1204243) (lf 1204243)) (node (lf 3691405351) (lf 8043699256020504772672) (lf 3691405351) (lf 3691405351)) (node (lf 119311441748119) (lf 8781532959386884407304) (lf 119311441748119) (lf 119311441748119)) (lf 2039929)) (node (node (lf 10478020867438799962132) (lf 7822230220953321111580) (lf 10478020867438799962132) (lf 10478020867438799962132)) (node (lf 11732417495893667069982) (lf 1130488177992351752) (lf 11732417495893667069982) (lf 11732417495893667069982)) (node (lf 53332690001999) (lf 7453250299084138692628) (lf 53332690001999) (lf 53332690001999)) (lf 3277083)) (node (node (lf 127005875314855) (lf 6863008545114027376684) (lf 127005875314855) (lf 127005875314855)) (node (lf 127008023109831) (lf 1130514567479771162) (lf 127008023109831) (lf 127008023109831)) (node (lf 135805726941383) (lf 8781559994178788212768) (lf 135805726941383) (lf 135805726941383)) (lf 3490125))) (node (node (node (lf 92368641532036) (lf 105564391079976) (lf 92368641532036) (lf 92368641532036)) (node (lf 35737416605737) (lf 8633913996089433210934) (lf 35737416605737) (lf 35737416605737)) (node (lf 16174915729) (lf 1130534363252768862) (lf 16174915729) (lf 16174915729)) (node (lf 132507192074417) (lf 8560181067388035842110) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 10182836931262867980292) (lf 117661435084876) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 1107989974220161174) (lf 119860458373196) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 53332287348821) (lf 6493920523659648335884) (lf 53332287348821) (lf 53332287348821)) (lf 25502367804)) (node (node (lf 4228128799) (lf 7896071240443822080028) (lf 4228128799) (lf 4228128799)) (node (lf 106115691323553) (lf 666609718919331852) (lf 106115691323553) (lf 106115691323553)) (node (lf 193520556769312) (lf 855766396733521942) (lf 193520556769312) (lf 193520556769312)) (lf 3260711)) (node (node (lf 57727112241161) (lf 8486367059599694495788) (lf 57727112241161) (lf 57727112241161)) (node (lf 1477237858288320580) (lf 1130534359092019232) (lf 1477237858288320580) (lf 1477237858288320580)) (node (lf 8121098345) (lf 882809985133166628) (lf 8121098345) (lf 8121098345)) (lf 3473761))) (node (node (node (lf 112711552966797) (lf 117659287601196) (lf 112711552966797) (lf 112711552966797)) (node (lf 132504104607889) (lf 131953610063926) (lf 132504104607889) (lf 132504104607889)) (node (lf 14295916691) (lf 8191029983444245594120) (lf 14295916691) (lf 14295916691)) (node (lf 2023669) (lf 8560199086184591867974) (lf 2023669) (lf 2023669))) (node (node (lf 1252030385236402194) (lf 136353804124246) (lf 1252030385236402194) (lf 1252030385236402194)) (node (lf 1531963) (lf 8634058128869695373398) (lf 1531963) (lf 1531963)) (node (lf 1117015867454570708) (lf 882782497342259212) (lf 1117015867454570708) (lf 1117015867454570708)) (lf 3514795)) (node (node (lf 10625756967207516225552) (lf 8486276985408123666472) (lf 10625756967207516225552) (lf 10625756967207516225552)) (node (lf 15235326147) (lf 1130491477332590612) (lf 15235326147) (lf 15235326147)) (node (lf 15504007363) (lf 909811792090529818) (lf 15504007363) (lf 15504007363)) (lf 3473717)) (node (node (lf 1044931881915957384) (lf 9150566939844758159404) (lf 1044931881915957384) (lf 1044931881915957384)) (node (lf 129207314784459) (lf 1130514568285077542) (lf 129207314784459) (lf 129207314784459)) (node (lf 61030076801067) (lf 7305793449980110340134) (lf 61030076801067) (lf 61030076801067)) (lf 3285391)))) (node (node (node (node (lf 1161964990027153412) (lf 3473785) (lf 1161964990027153412) (lf 1161964990027153412)) (node (lf 26941055131685) (lf 9150422829054728552500) (lf 26941055131685) (lf 26941055131685)) (node (lf 13758931085) (lf 1130514568956166192) (lf 13758931085) (lf 13758931085)) (node (lf 15906480301) (lf 7453367404769078444074) (lf 15906480301) (lf 15906480301))) (node (node (lf 3288473609) (lf 105565330604086) (lf 3288473609) (lf 3288473609)) (node (lf 12550824083) (lf 8486511182484352008250) (lf 12550824083) (lf 12550824083)) (node (lf 119311307415701) (lf 7453250292487068925960) (lf 119311307415701) (lf 119311307415701)) (lf 8121147495)) (node (node (lf 102814874558611) (lf 6641584557038233780252) (lf 102814874558611) (lf 102814874558611)) (node (lf 4094124061) (lf 131956428636256) (lf 4094124061) (lf 4094124061)) (node (lf 14832853205) (lf 8191029990041315360788) (lf 14832853205) (lf 14832853205)) (lf 3227925)) (node (node (lf 1017911383730471075) (lf 123156577386536) (lf 1017911383730471075) (lf 1017911383730471075)) (node (lf 116561924366468) (lf 1130525562327777302) (lf 116561924366468) (lf 116561924366468)) (node (lf 108203214782563847118798918) (lf 7453232291282698944544) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (lf 3260743))) (node (node (node (lf 2483200005) (lf 102265050841116) (lf 2483200005) (lf 2483200005)) (node (lf 129754184654988) (lf 9150620987438333214772) (lf 129754184654988) (lf 129754184654988)) (node (lf 1958095) (lf 1130525565414785092) (lf 1958095) (lf 1958095)) (node (lf 131957436268774) (lf 7969876242132420296752) (lf 131957436268774) (lf 131957436268774))) (node (node (lf 10134659219) (lf 1523770) (lf 10134659219) (lf 10134659219)) (node (lf 7986405415) (lf 8634031095177303195712) (lf 7986405415) (lf 7986405415)) (node (lf 122609976631495) (lf 8781541966586139164680) (lf 122609976631495) (lf 122609976631495)) (lf 136905708437736)) (node (node (lf 86322065875085) (lf 98966515908636) (lf 86322065875085) (lf 86322065875085)) (node (lf 105565935583414) (lf 1130496974085505032) (lf 105565935583414) (lf 105565935583414)) (node (lf 123710025195735) (lf 7453340371076686266388) (lf 123710025195735) (lf 123710025195735)) (lf 3178785)) (node (node (lf 1035927981128999074) (lf 7822257251347178405932) (lf 1035927981128999074) (lf 1035927981128999074)) (node (lf 126458200178887) (lf 137999446999072) (lf 126458200178887) (lf 126458200178887)) (node (lf 9076870068535266394310) (lf 999890383049900068) (lf 9076870068535266394310) (lf 9076870068535266394310)) (lf 3473749))) (node (node (node (lf 1155085) (lf 119858042454056) (lf 1155085) (lf 1155085)) (node (lf 91880723694654925561987088) (lf 105565330604086) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (node (lf 131955221430416) (lf 6272523563778688778248) (lf 131955221430416) (lf 131955221430416)) (node (lf 16175177905) (lf 8191327250706466537534) (lf 16175177905) (lf 16175177905))) (node (node (lf 117108525670547) (lf 1671244) (lf 117108525670547) (lf 117108525670547)) (node (lf 4362526773) (lf 117661971955796) (lf 4362526773) (lf 4362526773)) (node (lf 66526963769431) (lf 7453151215494289850380) (lf 66526963769431) (lf 66526963769431)) (lf 137455329968348)) (node (node (lf 6375596059) (lf 105563585773596) (lf 6375596059) (lf 6375596059)) (node (lf 106115624206496) (lf 1130491476795719692) (lf 106115624206496) (lf 106115624206496)) (node (lf 15101321377) (lf 7969741119849947774998) (lf 15101321377) (lf 15101321377)) (lf 3195179)) (node (node (lf 2751766537) (lf 112161729380396) (lf 2751766537) (lf 2751766537)) (node (lf 58829979623499) (lf 138001460477988) (lf 58829979623499) (lf 58829979623499)) (node (lf 860201) (lf 972885277557686308) (lf 860201) (lf 860201)) (lf 3391845))) (node (node (node (lf 918828892453732493) (lf 128654404042796) (lf 918828892453732493) (lf 918828892453732493)) (node (lf 1080969475564863632) (lf 7896071256936496496698) (lf 1080969475564863632) (lf 1080969475564863632)) (node (lf 14698569923) (lf 7231844327605877866504) (lf 14698569923) (lf 14698569923)) (node (lf 2007219) (lf 8781695123058330501190) (lf 2007219) (lf 2007219))) (node (node (lf 10256777044239291965458) (lf 1785946) (lf 10256777044239291965458) (lf 10256777044239291965458)) (node (lf 34638576050203) (lf 123159664394326) (lf 34638576050203) (lf 34638576050203)) (node (lf 1794139) (lf 1044912086343516172) (lf 1794139) (lf 1794139)) (lf 3227913)) (node (node (lf 123708011454609) (lf 7822230227550390878248) (lf 123708011454609) (lf 123708011454609)) (node (lf 15235375299) (lf 1130500273425743892) (lf 15235375299) (lf 15235375299)) (node (lf 1053968771877191842) (lf 7453277323980437848090) (lf 1053968771877191842) (lf 1053968771877191842)) (lf 3211577)) (node (node (lf 32438747504683) (lf 9150593961442522431532) (lf 32438747504683) (lf 32438747504683)) (node (lf 129207314768067) (lf 1130534359494672422) (lf 129207314768067) (lf 129207314768067)) (node (lf 13355992207350703931434) (lf 7453376409769309945894) (lf 13355992207350703931434) (lf 13355992207350703931434)) (lf 3408241)))) (node (node (node (node (lf 1335443) (lf 3375485) (lf 1335443) (lf 1335443)) (node (lf 24741897609229) (lf 105565196386356) (lf 24741897609229) (lf 24741897609229)) (node (lf 130305886822541) (lf 1130534360165761072) (lf 130305886822541) (lf 130305886822541)) (node (lf 62129856897103) (lf 7969885246033140170794) (lf 62129856897103) (lf 62129856897103))) (node (node (lf 11879456909) (lf 119858981978166) (lf 11879456909) (lf 11879456909)) (node (lf 4094074917) (lf 8634112156672061128762) (lf 4094074917) (lf 4094074917)) (node (lf 9002984002601856041108) (lf 8560081958509419560968) (lf 9002984002601856041108) (lf 9002984002601856041108)) (lf 7986798647)) (node (node (lf 119859250954395) (lf 6715389547731715719196) (lf 119859250954395) (lf 119859250954395)) (node (lf 4094074925) (lf 9150666050922397696102) (lf 4094074925) (lf 4094074925)) (node (lf 15101305037) (lf 720657306655916052) (lf 15101305037) (lf 15101305037)) (lf 3211543)) (node (node (lf 88253503491431971867082756) (lf 9150666016837537234984) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 6912925767) (lf 1130494776270176282) (lf 6912925767) (lf 6912925767)) (node (lf 135805726957799) (lf 7969786161343779700768) (lf 135805726957799) (lf 135805726957799)) (lf 3490121))) (node (node (node (lf 13221568645) (lf 126454307012636) (lf 13221568645) (lf 13221568645)) (node (lf 7449485359) (lf 131953475846196) (lf 7449485359) (lf 7449485359)) (node (lf 14966972615) (lf 1130531063107223622) (lf 14966972615) (lf 14966972615)) (node (lf 131407344877774) (lf 8191264192615101841456) (lf 131407344877774) (lf 131407344877774))) (node (node (lf 10403111059) (lf 119859653066816) (lf 10403111059) (lf 10403111059)) (node (lf 105015642841255) (lf 119859653066816) (lf 105015642841255) (lf 105015642841255)) (node (lf 135804116066455) (lf 8781623031379431981064) (lf 135804116066455) (lf 135804116066455)) (lf 2056315)) (node (node (lf 121506572181645) (lf 7527109337371195686940) (lf 121506572181645) (lf 121506572181645)) (node (lf 1581121) (lf 1130512367248523272) (lf 1581121) (lf 1581121)) (node (lf 123160269373654) (lf 7969885233938512265236) (lf 123160269373654) (lf 123160269373654)) (lf 3293473)) (node (node (lf 26940786663461) (lf 8633913990591875072044) (lf 26940786663461) (lf 26940786663461)) (node (lf 4765294601) (lf 1130507970812559392) (lf 4765294601) (lf 4765294601)) (node (lf 9076870068535266164902) (lf 999892582073188388) (lf 9076870068535266164902) (lf 9076870068535266164902)) (lf 3359067))) (node (node (node (lf 9887797112474236461060) (lf 131952670539816) (lf 9887797112474236461060) (lf 9887797112474236461060)) (node (lf 97318390276241) (lf 117659958689846) (lf 97318390276241) (lf 97318390276241)) (node (lf 5839167571) (lf 5534689829625983565832) (lf 5839167571) (lf 5839167571)) (node (lf 974947) (lf 7969885260326791331908) (lf 974947) (lf 974947))) (node (node (lf 117110136348821) (lf 126458065109076) (lf 117110136348821) (lf 117110136348821)) (node (lf 8120705079) (lf 8634112170965712289876) (lf 8120705079) (lf 8120705079)) (node (lf 8120901717) (lf 8781316788803793485836) (lf 8120901717) (lf 8120901717)) (lf 3219847)) (node (node (lf 1318945) (lf 9150620974244193681436) (lf 1318945) (lf 1318945)) (node (lf 5033730115) (lf 1130500272888872972) (lf 5033730115) (lf 5033730115)) (node (lf 15101272225) (lf 7969849206241004863510) (lf 15101272225) (lf 15101272225)) (lf 3375405)) (node (node (lf 57727649128457) (lf 8634031084182186917932) (lf 57727649128457) (lf 57727649128457)) (node (lf 12175328513094859710530) (lf 138003608223780) (lf 12175328513094859710530) (lf 12175328513094859710530)) (node (lf 136905372803241) (lf 1044946171204288548) (lf 136905372803241) (lf 136905372803241)) (lf 3539301))) (node (node (node (lf 647185) (lf 102266661453876) (lf 647185) (lf 647185)) (node (lf 3959857203) (lf 8633941019886220738618) (lf 3959857203) (lf 3959857203)) (node (lf 46734814781461) (lf 792708304429416456) (lf 46734814781461) (lf 46734814781461)) (lf 2023603)) (node (node (lf 117659959222418) (lf 1835104) (lf 117659959222418) (lf 117659959222418)) (node (lf 94905178115550791936065562) (lf 136353804124246) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (node (lf 50033349713947) (lf 8560054939110678544396) (lf 50033349713947) (lf 50033349713947)) (lf 3195149)) (node (node (lf 1008911880453062800) (lf 7084369471799921393704) (lf 1008911880453062800) (lf 1008911880453062800)) (node (lf 46734412128323) (lf 1103500665894404116) (lf 46734412128323) (lf 46734412128323)) (node (lf 1603338648525766692) (lf 8191237158922709663770) (lf 1603338648525766692) (lf 1603338648525766692)) (lf 3391803)) (node (node (lf 10994736874783114616866) (lf 8855491092258906521644) (lf 10994736874783114616866) (lf 10994736874783114616866)) (node (lf 1053962173263995074) (lf 1130512369530224682) (lf 1053962173263995074) (lf 1053962173263995074)) (node (lf 131407411765419) (lf 8560199068592405823526) (lf 131407411765419) (lf 131407411765419)) (lf 3506545)))) (node (node (node (node (lf 1089541) (lf 3473789) (lf 1089541) (lf 1089541)) (node (lf 11068316686594672459788) (lf 8855392017465150701620) (lf 11068316686594672459788) (lf 11068316686594672459788)) (node (lf 6375989323) (lf 909831586588475454) (lf 6375989323) (lf 6375989323)) (node (lf 110620845065368920025317422) (lf 8560199070791429079082) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 1187977) (lf 136351656640566) (lf 1187977) (lf 1187977)) (node (lf 16376045746) (lf 128655343566906) (lf 16376045746) (lf 16376045746)) (node (lf 52232775721031) (lf 7305793433487435923464) (lf 52232775721031) (lf 52232775721031)) (lf 16712130743)) (node (node (lf 18143888236565) (lf 8633850931400998748188) (lf 18143888236565) (lf 18143888236565)) (node (lf 35738356244535) (lf 136355548954736) (lf 35738356244535) (lf 35738356244535)) (node (lf 14832738461) (lf 909808493555646484) (lf 14832738461) (lf 14832738461)) (lf 3326231)) (node (node (lf 10847144912192706764834) (lf 8043591158634331406380) (lf 10847144912192706764834) (lf 10847144912192706764834)) (node (lf 12027736550504854511682) (lf 1130511268944838682) (lf 12027736550504854511682) (lf 12027736550504854511682)) (node (lf 128108608413863) (lf 7453367399271520305184) (lf 128108608413863) (lf 128108608413863)) (lf 3293515))) (node (node (node (lf 1122313) (lf 1277980) (lf 1122313) (lf 1122313)) (node (lf 4228243495) (lf 7822257256844736544822) (lf 4228243495) (lf 4228243495)) (node (lf 16174932173) (lf 1130531063375659082) (lf 16174932173) (lf 16174932173)) (node (lf 1657386792662138928) (lf 8560172060188781084734) (lf 1657386792662138928) (lf 1657386792662138928))) (node (node (lf 14161240211) (lf 131954281152576) (lf 14161240211) (lf 14161240211)) (node (lf 135802505322647) (lf 8486457149184428113996) (lf 135802505322647) (lf 135802505322647)) (node (lf 9076770979996205891734) (lf 5903624713299868942348) (lf 9076770979996205891734) (lf 9076770979996205891734)) (lf 2056427)) (node (node (lf 990878240020267148) (lf 8855274910680699322396) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 35738356162593) (lf 1130525561388253192) (lf 35738356162593) (lf 35738356162593)) (node (lf 1843297) (lf 7453178242589612261398) (lf 1843297) (lf 1843297)) (lf 3309861)) (node (node (lf 26940786663433) (lf 7527136367765052981292) (lf 26940786663433) (lf 26940786663433)) (node (lf 7047159877) (lf 1130514567882424352) (lf 7047159877) (lf 7047159877)) (node (lf 8121032807) (lf 891809487940616228) (lf 8121032807) (lf 8121032807)) (lf 3277151))) (node (node (node (lf 112711552868493) (lf 100067101294636) (lf 112711552868493) (lf 112711552868493)) (node (lf 132503030833297) (lf 123157516910646) (lf 132503030833297) (lf 132503030833297)) (node (lf 6107586627) (lf 7453151213295266594824) (lf 6107586627) (lf 6107586627)) (node (lf 1007667) (lf 8191327254005001420868) (lf 1007667) (lf 1007667))) (node (node (lf 954862087519248530) (lf 1736788) (lf 954862087519248530) (lf 954862087519248530)) (node (lf 8120606761) (lf 128657088397396) (lf 8120606761) (lf 8120606761)) (node (lf 136904298930391) (lf 720652908609404940) (lf 136904298930391) (lf 136904298930391)) (lf 3293443)) (node (node (lf 53330676293661) (lf 131951865233436) (lf 53330676293661) (lf 53330676293661)) (node (lf 97322144410151951708749891) (lf 1130525561656688652) (lf 97322144410151951708749891) (lf 97322144410151951708749891)) (node (lf 876643) (lf 7969885235038023893014) (lf 876643) (lf 876643)) (lf 3244337)) (node (node (lf 128104447402121) (lf 8634040091381441675308) (lf 128104447402121) (lf 128104447402121)) (node (lf 120410416455883) (lf 1130507971215212582) (lf 120410416455883) (lf 120410416455883)) (node (lf 1117024664621465768) (lf 7969786164642314584102) (lf 1117024664621465768) (lf 1117024664621465768)) (lf 3441003))) (node (node (node (lf 1216014783430770704) (lf 119858847760436) (lf 1216014783430770704) (lf 1216014783430770704)) (node (lf 12282405043) (lf 8265096210403906191418) (lf 12282405043) (lf 12282405043)) (node (lf 12544182333624451366932) (lf 6494001586253917896712) (lf 12544182333624451366932) (lf 12544182333624451366932)) (lf 1859795)) (node (node (lf 32437673631771) (lf 1884262) (lf 32437673631771) (lf 32437673631771)) (node (lf 1126004372998078634) (lf 8855491117547673960538) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 122610245066907) (lf 8560081960708442816524) (lf 122610245066907) (lf 122610245066907)) (lf 3162383)) (node (node (lf 2885984291) (lf 8633913988392851816488) (lf 2885984291) (lf 2885984291)) (node (lf 696389) (lf 1130491477466808342) (lf 696389) (lf 696389)) (node (lf 61029942616135) (lf 7969903251635556663322) (lf 61029942616135) (lf 61029942616135)) (lf 3244351)) (node (node (lf 129204227498147) (lf 136350985551916) (lf 129204227498147) (lf 129204227498147)) (node (lf 182524098199620) (lf 1130522265135022122) (lf 182524098199620) (lf 182524098199620)) (node (lf 9224444023324234301610) (lf 7969786166841337839658) (lf 9224444023324234301610) (lf 9224444023324234301610)) (lf 3473779))))) (node (node (node (node (node (lf 286739) (lf 3408249) (lf 286739) (lf 286739)) (node (lf 1053944578930204834) (lf 7896044232040197341236) (lf 1053944578930204834) (lf 1053944578930204834)) (node (lf 112713566560397) (lf 1130511270421233712) (lf 112713566560397) (lf 112713566560397)) (node (lf 15906726061) (lf 8191210146121038413866) (lf 15906726061) (lf 15906726061))) (node (node (lf 2214731789) (lf 136351522422836) (lf 2214731789) (lf 2214731789)) (node (lf 12282388643) (lf 8634058113476532584506) (lf 12282388643) (lf 12282388643)) (node (lf 119311307530389) (lf 8560036922513145774088) (lf 119311307530389) (lf 119311307530389)) (lf 2007253)) (node (node (lf 10404224882845128286226) (lf 1966192) (lf 10404224882845128286226) (lf 10404224882845128286226)) (node (lf 4362575931) (lf 126458870415456) (lf 4362575931) (lf 4362575931)) (node (lf 9224362949183415074970) (lf 7453376395475658784780) (lf 9224362949183415074970) (lf 9224362949183415074970)) (lf 3326223)) (node (node (lf 15235080355) (lf 116559507521576) (lf 15235080355) (lf 15235080355)) (node (lf 116561924366530) (lf 1130507970141470742) (lf 116561924366530) (lf 116561924366530)) (node (lf 65428391780423) (lf 891800691847495712) (lf 65428391780423) (lf 65428391780423)) (lf 3457347))) (node (node (node (lf 1409392645) (lf 94568469331996) (lf 1409392645) (lf 1409392645)) (node (lf 129754184655018) (lf 119858847760436) (lf 129754184655018) (lf 129754184655018)) (node (lf 1695947) (lf 1130534361105285182) (lf 1695947) (lf 1695947)) (node (lf 132507192058063) (lf 7969849220534656024624) (lf 132507192058063) (lf 132507192058063))) (node (node (lf 1543675923) (lf 123157785346106) (lf 1543675923) (lf 1543675923)) (node (lf 4228309031) (lf 8633995066380284166208) (lf 4228309031) (lf 4228309031)) (node (lf 122610110881991) (lf 7453376393276635529224) (lf 122610110881991) (lf 122610110881991)) (lf 8121147497)) (node (node (lf 10478020867438799912972) (lf 7896017197248293535772) (lf 10478020867438799912972) (lf 10478020867438799912972)) (node (lf 11732412989545260630046) (lf 1130491476527284232) (lf 11732412989545260630046) (lf 11732412989545260630046)) (node (lf 12913153249393756454942) (lf 7969759133148945661972) (lf 12913153249393756454942) (lf 12913153249393756454942)) (lf 3293467)) (node (node (lf 127005875298467) (lf 7084369473998944649260) (lf 127005875298467) (lf 127005875298467)) (node (lf 117661570228418) (lf 1130525562596212762) (lf 117661570228418) (lf 117661570228418)) (node (lf 135805726941351) (lf 792724797103849508) (lf 135805726941351) (lf 135805726941351)) (lf 3375445))) (node (node (node (lf 11275411588) (lf 112161460944936) (lf 11275411588) (lf 11275411588)) (node (lf 62125695672361) (lf 102266795671606) (lf 62125695672361) (lf 62125695672361)) (node (lf 16175079569) (lf 1130534363923857512) (lf 16175079569) (lf 16175079569)) (node (lf 16175194289) (lf 7969903271426765963326) (lf 16175194289) (lf 16175194289))) (node (node (lf 10182981046450943836164) (lf 123158993305676) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 1107986125593821334) (lf 128656551526476) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 5973401685) (lf 7010429357724455305228) (lf 5973401685) (lf 5973401685)) (lf 2056429)) (node (node (lf 6375612447) (lf 8043645193033766928412) (lf 6375612447) (lf 6375612447)) (node (lf 106115624206496) (lf 1130484879725854732) (lf 106115624206496) (lf 106115624206496)) (node (lf 15101321437) (lf 909809593067274262) (lf 15101321437) (lf 15101321437)) (lf 3309863)) (node (node (lf 3288670245) (lf 8633941012189639344172) (lf 3288670245) (lf 3288670245)) (node (lf 1477237858288304136) (lf 137999849668644) (lf 1477237858288304136) (lf 1477237858288304136)) (node (lf 925801) (lf 909831583300042788) (lf 925801) (lf 925801)) (lf 3490145))) (node (node (node (lf 774704907479523460) (lf 119858310889516) (lf 774704907479523460) (lf 774704907479523460)) (node (lf 864788446778294416) (lf 136351656640566) (lf 864788446778294416) (lf 864788446778294416)) (node (lf 14698602707) (lf 7453178234893030866952) (lf 14698602707) (lf 14698602707)) (node (lf 2056437) (lf 8191327255104513048646) (lf 2056437) (lf 2056437))) (node (node (lf 1252047977422446610) (lf 1753174) (lf 1252047977422446610) (lf 1252047977422446610)) (node (lf 34638710399003) (lf 119861129461846) (lf 34638710399003) (lf 34638710399003)) (node (lf 136354006221012) (lf 891789696731217932) (lf 136354006221012) (lf 136354006221012)) (lf 3383707)) (node (node (lf 10625756967207516209168) (lf 8633850937998068514856) (lf 10625756967207516209168) (lf 10625756967207516209168)) (node (lf 13624729795) (lf 81372115140628) (lf 13624729795) (lf 13624729795)) (node (lf 15504007331) (lf 999883785980117018) (lf 15504007331) (lf 15504007331)) (lf 3506485)) (node (node (lf 127554691580040) (lf 119858310889516) (lf 127554691580040) (lf 127554691580040)) (node (lf 120410416439491) (lf 1130522264866586662) (lf 120410416439491) (lf 120410416439491)) (node (lf 61030076604459) (lf 7453367402570055188518) (lf 61030076604459) (lf 61030076604459)) (lf 3309935)))) (node (node (node (node (lf 1204357) (lf 3506553) (lf 1204357) (lf 1204357)) (node (lf 33538393350187) (lf 102266661453876) (lf 33538393350187) (lf 33538393350187)) (node (lf 14832738445) (lf 1130522265537675312) (lf 14832738445) (lf 14832738445)) (node (lf 1080994218401956012) (lf 7969876238833885413418) (lf 1080994218401956012) (lf 1080994218401956012))) (node (node (lf 3288604689) (lf 112162400469046) (lf 3288604689) (lf 3288604689)) (node (lf 6863008549520194945170) (lf 8634085135074296856634) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 121510330671253) (lf 8560054936911655288840) (lf 121510330671253) (lf 121510330671253)) (lf 8121147479)) (node (node (lf 120407060603027) (lf 8043537106642709839900) (lf 120407060603027) (lf 120407060603027)) (node (lf 4362575925) (lf 136354475212896) (lf 4362575925) (lf 4362575925)) (node (lf 14832853197) (lf 693635708891643924) (lf 14832853197) (lf 14832853197)) (lf 3277077)) (node (node (lf 3020234789) (lf 8855473075661373751336) (lf 3020234789) (lf 3020234789)) (node (lf 1630279) (lf 1130534358420930582) (lf 1630279) (lf 1630279)) (node (lf 108203214755541699262988326) (lf 7231889376796291186720) (lf 108203214755541699262988326) (lf 108203214755541699262988326)) (lf 3293511))) (node (node (node (lf 4630814725) (lf 105563585773596) (lf 4630814725) (lf 4630814725)) (node (lf 3288719403) (lf 126455917625396) (lf 3288719403) (lf 3288719403)) (node (lf 13893198023) (lf 1130534361507938372) (lf 13893198023) (lf 13893198023)) (node (lf 1080995317913796814) (lf 7453376415266868084784) (lf 1080995317913796814) (lf 1080995317913796814))) (node (node (lf 10403094675) (lf 112163071557696) (lf 10403094675) (lf 10403094675)) (node (lf 34638307680295) (lf 116561118134336) (lf 34638307680295) (lf 34638307680295)) (node (lf 135804653068487) (lf 8560199052099731406856) (lf 135804653068487) (lf 135804653068487)) (lf 136905708437720)) (node (node (lf 88521223348365) (lf 8633895967397272535068) (lf 88521223348365) (lf 88521223348365)) (node (lf 12886466746) (lf 1130500272620437512) (lf 12886466746) (lf 12886466746)) (node (lf 123710025195727) (lf 7305793440084505690132) (lf 123710025195727) (lf 123710025195727)) (lf 3211553)) (node (node (lf 126456052383911) (lf 7896044227642150830124) (lf 126456052383911) (lf 126456052383911)) (node (lf 1035945575865442498) (lf 1130494776672829472) (lf 1035945575865442498) (lf 1035945575865442498)) (node (lf 9076870068535266394278) (lf 1044926379994693668) (lf 9076870068535266394278) (lf 9076870068535266394278)) (lf 3490133))) (node (node (node (lf 24740152582149) (lf 123156577386536) (lf 24740152582149) (lf 24740152582149)) (node (lf 91882494582086001678942224) (lf 112162400469046) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (node (lf 131956429406352) (lf 6493884492663606050824) (lf 131956429406352) (lf 131956429406352)) (node (lf 16175145137) (lf 8560262132181328658494) (lf 16175145137) (lf 16175145137))) (node (node (lf 117110136283283) (lf 117661971955796) (lf 117110136283283) (lf 117110136283283)) (node (lf 3691421737) (lf 119860995244116) (lf 3691421737) (lf 3691421737)) (node (lf 8120901719) (lf 7969660049559096819724) (lf 8120901719) (lf 8120901719)) (lf 3162371)) (node (node (lf 4228112407) (lf 116558702215196) (lf 4228112407) (lf 4228112407)) (node (lf 12953452704) (lf 137998104821772) (lf 12953452704) (lf 12953452704)) (node (lf 15101305049) (lf 7453250300183650320406) (lf 15101305049) (lf 15101305049)) (lf 3244331)) (node (node (lf 7046766629) (lf 7896161321232462676012) (lf 7046766629) (lf 7046766629)) (node (lf 58829979639883) (lf 138001997414436) (lf 58829979639883) (lf 58829979639883)) (node (lf 136905372803303) (lf 909835981346619428) (lf 136905372803303) (lf 136905372803303)) (lf 3424613))) (node (node (node (lf 918828892453707908) (lf 131952938975276) (lf 918828892453707908) (lf 918828892453707908)) (node (lf 1080969475564830864) (lf 8043645209526441345082) (lf 1080969475564830864) (lf 1080969475564830864)) (node (lf 14698569875) (lf 7453205256490795139080) (lf 14698569875) (lf 14698569875)) (node (lf 2056439) (lf 8560289168072744091736) (lf 2056439) (lf 2056439))) (node (node (lf 118209782145171) (lf 126458870415456) (lf 118209782145171) (lf 118209782145171)) (node (lf 32439015923739) (lf 126458199326806) (lf 32439015923739) (lf 32439015923739)) (node (lf 52232909905995) (lf 7453232280287582666764) (lf 52232909905995) (lf 52232909905995)) (lf 3260681)) (node (node (lf 105563922071696) (lf 8264952085320225423400) (lf 105563922071696) (lf 105563922071696)) (node (lf 8338874188302428700867) (lf 1130507970007253012) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 7046996005) (lf 7453340374375221149722) (lf 7046996005) (lf 7046996005)) (lf 3277113)) (node (node (lf 58827831877675) (lf 8855473077860397006892) (lf 58827831877675) (lf 58827831877675)) (node (lf 981897982156300482) (lf 1130500274902138922) (lf 981897982156300482) (lf 981897982156300482)) (node (lf 131407546245323) (lf 7969885243834116915238) (lf 131407546245323) (lf 131407546245323)) (lf 3441009)))) (node (node (node (node (lf 1597587) (lf 3391869) (lf 1597587) (lf 1597587)) (node (lf 33538393350181) (lf 7896125296833490157620) (lf 33538393350181) (lf 33538393350181)) (node (lf 8707854107422429315212) (lf 1130511271360757822) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 62129856897071) (lf 8560181056392919564330) (lf 62129856897071) (lf 62129856897071))) (node (node (lf 1187981) (lf 123157516910646) (lf 1187981) (lf 1187981)) (node (lf 4094074901) (lf 8855473085556978401338) (lf 4094074901) (lf 4094074901)) (node (lf 9003002017000365523092) (lf 7453340364479616499720) (lf 9003002017000365523092) (lf 9003002017000365523092)) (lf 7986667575)) (node (node (lf 981886983818403986) (lf 6862963500321660567580) (lf 981886983818403986) (lf 981886983818403986)) (node (lf 4094074909) (lf 136354877866086) (lf 4094074909) (lf 4094074909)) (node (lf 15101304989) (lf 7453205263087864905748) (lf 15101304989) (lf 15101304989)) (lf 3227927)) (node (node (lf 56628540153895) (lf 6862999537914772619308) (lf 56628540153895) (lf 56628540153895)) (node (lf 47834057990211) (lf 1130496975293464602) (lf 47834057990211) (lf 47834057990211)) (node (lf 131407277777095) (lf 7453340377673756033056) (lf 131407277777095) (lf 131407277777095)) (lf 3162443))) (node (node (node (lf 10000375941) (lf 128653330300956) (lf 10000375941) (lf 10000375941)) (node (lf 3154468903) (lf 136351522422836) (lf 3154468903) (lf 3154468903)) (node (lf 16040714439) (lf 1130534361642156102) (lf 16040714439) (lf 16040714439)) (node (lf 1974385) (lf 8781560002974881234992) (lf 1974385) (lf 1974385))) (node (node (lf 12013723795) (lf 123158187999296) (lf 12013723795) (lf 12013723795)) (node (lf 105015642841239) (lf 126456722931776) (lf 105015642841239) (lf 105015642841239)) (node (lf 9076798002144061571270) (lf 8781695088973470040072) (lf 9076798002144061571270) (lf 9076798002144061571270)) (lf 1007723)) (node (node (lf 720662262378037388) (lf 7822257242551085383708) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 35738356260913) (lf 1103492968507588616) (lf 35738356260913) (lf 35738356260913)) (node (lf 123160269373646) (lf 8781559987581718446100) (lf 123160269373646) (lf 123160269373646)) (lf 3178789)) (node (node (lf 2751782949) (lf 8855274919476792344620) (lf 2751782949) (lf 2751782949)) (node (lf 7047159879) (lf 1130511269347491872) (lf 7047159879) (lf 7047159879)) (node (lf 9076870067985174806694) (lf 1044928579017981988) (lf 9076870067985174806694) (lf 9076870067985174806694)) (lf 3473755))) (node (node (node (lf 9887797121270329483268) (lf 136350717116456) (lf 9887797121270329483268) (lf 9887797121270329483268)) (node (lf 132503030833321) (lf 8486484158687564480566) (lf 132503030833321) (lf 132503030833321)) (node (lf 6107603027) (lf 5903624711100845686792) (lf 6107603027) (lf 6107603027)) (node (lf 974931) (lf 8560181070686570725444) (lf 974931) (lf 974931))) (node (node (lf 117110136283269) (lf 128657088397396) (lf 117110136283269) (lf 117110136283269)) (node (lf 8120623145) (lf 9150621005030519259220) (lf 8120623145) (lf 8120623145)) (node (lf 8120967257) (lf 7453160222693544607756) (lf 8120967257) (lf 8120967257)) (lf 3227907)) (node (node (lf 53328528793629) (lf 126454307012636) (lf 53328528793629) (lf 53328528793629)) (node (lf 5033746499) (lf 1130507969470382092) (lf 5033746499) (lf 5033746499)) (node (lf 1013431976714764448) (lf 7305793441184017317910) (lf 1013431976714764448) (lf 1013431976714764448)) (lf 3522861)) (node (node (lf 7046766601) (lf 8855392013067104190508) (lf 7046766601) (lf 7046766601)) (node (lf 12175328519692063703115) (lf 138004682096676) (lf 12175328519692063703115) (lf 12175328519692063703115)) (node (lf 136355549880550) (lf 1044953867785797668) (lf 136355549880550) (lf 136355549880550)) (lf 3359079))) (node (node (node (lf 385055) (lf 105565196386356) (lf 385055) (lf 385055)) (node (lf 3959873587) (lf 8855301948771138011194) (lf 3959873587) (lf 3959873587)) (node (lf 48933972254741) (lf 882780298319003656) (lf 48933972254741) (lf 48933972254741)) (lf 2056419)) (node (node (lf 14362787991) (lf 128658296356966) (lf 14362787991) (lf 14362787991)) (node (lf 105015911276715) (lf 8634112174264247173210) (lf 105015911276715) (lf 105015911276715)) (node (lf 12765696389844703002698) (lf 7010555458514021908492) (lf 12765696389844703002698) (lf 12765696389844703002698)) (lf 3244301)) (node (node (lf 123158188531856) (lf 100066832859176) (lf 123158188531856) (lf 123158188531856)) (node (lf 5704818755) (lf 1130522263658627092) (lf 5704818755) (lf 5704818755)) (node (lf 195719646969892) (lf 8560172040397571784730) (lf 195719646969892) (lf 195719646969892)) (lf 3522875)) (node (node (lf 10994736881380318609451) (lf 9150638997438796218412) (lf 10994736881380318609451) (lf 10994736881380318609451)) (node (lf 1053962173398212802) (lf 1103492970789290026) (lf 1053962173398212802) (lf 1053962173398212802)) (node (lf 129207851638955) (lf 8781559997477323096102) (lf 129207851638955) (lf 129207851638955)) (lf 3359091)))) (node (node (node (node (lf 872488965) (lf 3506557) (lf 872488965) (lf 872488965)) (node (lf 97318390292621) (lf 9150539922645040398388) (lf 97318390292621) (lf 97318390292621)) (node (lf 7449731147) (lf 1130514569895690302) (lf 7449731147) (lf 7449731147)) (node (lf 13503521126143398363182) (lf 8781559999676346351658) (lf 13503521126143398363182) (lf 13503521126143398363182))) (node (node (lf 11879587985) (lf 1490998) (lf 11879587985) (lf 11879587985)) (node (lf 134152566751380) (lf 131953878499386) (lf 134152566751380) (lf 134152566751380)) (node (lf 48934106488855) (lf 7453367386077380771848) (lf 48934106488855) (lf 48934106488855)) (lf 16577781975)) (node (node (lf 18143888236557) (lf 9150359765465805717532) (lf 18143888236557) (lf 18143888236557)) (node (lf 34638576148511) (lf 1130480481410842632) (lf 34638576148511) (lf 34638576148511)) (node (lf 8265136760400524181660) (lf 1071938082556903444) (lf 8265136760400524181660) (lf 8265136760400524181660)) (lf 3162395)) (node (node (lf 10847144912193109426215) (lf 8264952087519248678956) (lf 10847144912193109426215) (lf 10847144912193109426215)) (node (lf 118211393151171) (lf 1130512368456482842) (lf 118211393151171) (lf 118211393151171)) (node (lf 131407143526599) (lf 8560172043696106668064) (lf 131407143526599) (lf 131407143526599)) (lf 3342667))) (node (node (node (lf 1188972292932182020) (lf 94569274638376) (lf 1188972292932182020) (lf 1188972292932182020)) (node (lf 7449468967) (lf 7896044233139708969014) (lf 7449468967) (lf 7449468967)) (node (lf 16175079631) (lf 1130534361910591562) (lf 16175079631) (lf 16175079631)) (node (lf 202317723664432) (lf 8781532989073698357310) (lf 202317723664432) (lf 202317723664432))) (node (node (lf 7748434236364146507923) (lf 136352327729216) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 135801968320663) (lf 8634031101774372962380) (lf 135801968320663) (lf 135801968320663)) (node (lf 9076798002144061472918) (lf 666609713080860684) (lf 9076798002144061472918) (lf 9076798002144061472918)) (lf 2056411)) (node (node (lf 990879889489035404) (lf 9150422815860589019164) (lf 990879889489035404) (lf 990879889489035404)) (node (lf 4362575905) (lf 1130531058946473992) (lf 4362575905) (lf 4362575905)) (node (lf 53332690018337) (lf 720658406167543830) (lf 53332690018337) (lf 53332690018337)) (lf 3162407)) (node (node (lf 57727649128487) (lf 7822284272944942678060) (lf 57727649128487) (lf 57727649128487)) (node (lf 5973254153) (lf 1130522264463933472) (lf 5973254153) (lf 5973254153)) (node (lf 860263) (lf 909823886718533668) (lf 860263) (lf 860263)) (lf 3318163))) (node (node (node (lf 95118293049477) (lf 102266124582956) (lf 95118293049477) (lf 95118293049477)) (node (lf 106114751733905) (lf 8634112154473037873206) (lf 106114751733905) (lf 106114751733905)) (node (lf 14430150867) (lf 675614713312362504) (lf 14430150867) (lf 14430150867)) (node (lf 811091) (lf 8560262135479863541828) (lf 811091) (lf 811091))) (node (node (lf 954862087049461892) (lf 119861129461846) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 8120705065) (lf 9150666041026793046100) (lf 8120705065) (lf 8120705065)) (node (lf 136904298930389) (lf 7231844329804901122060) (lf 136904298930389) (lf 136904298930389)) (lf 3318163)) (node (node (lf 10625612834976808796176) (lf 6641602578033813061672) (lf 10625612834976808796176) (lf 10625612834976808796176)) (node (lf 13356277955) (lf 1130534357749841932) (lf 13356277955) (lf 13356277955)) (node (lf 7181492323) (lf 8191246163922941165590) (lf 7181492323) (lf 7181492323)) (lf 3260721)) (node (node (lf 128104984289417) (lf 117659287601196) (lf 128104984289417) (lf 128104984289417)) (node (lf 129206509478091) (lf 1130511269750145062) (lf 129206509478091) (lf 129206509478091)) (node (lf 136355549880488) (lf 8560081975002093977638) (lf 136355549880488) (lf 136355549880488)) (lf 3457387))) (node (node (node (lf 1695889) (lf 123157382692916) (lf 1695889) (lf 1695889)) (node (lf 12550840499) (lf 8634031091878768312378) (lf 12550840499) (lf 12550840499)) (node (lf 1531270608053633044) (lf 7231871349203642138632) (lf 1531270608053633044) (lf 1531270608053633044)) (lf 1859763)) (node (node (lf 50029725442067) (lf 131957099724906) (lf 50029725442067) (lf 50029725442067)) (node (lf 1126004372998078618) (lf 128657491050586) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 122610245001371) (lf 7453340366678639755276) (lf 122610245001371) (lf 122610245001371)) (lf 3211535)) (node (node (lf 2886000675) (lf 102265856147496) (lf 2886000675) (lf 2886000675)) (node (lf 5704884293) (lf 137998775910422) (lf 5704884293) (lf 5704884293)) (node (lf 61029942616103) (lf 8191264180520473935898) (lf 61029942616103) (lf 61029942616103)) (lf 3277119)) (node (node (lf 129205167038635) (lf 8043600170231632674868) (lf 129205167038635) (lf 129205167038635)) (node (lf 182524098150412) (lf 1130525563669954602) (lf 182524098150412) (lf 182524098150412)) (node (lf 9224435015574619766954) (lf 8560081977201117233194) (lf 9224435015574619766954) (lf 9224435015574619766954)) (lf 3506547))))))
set_option maxRecDepth 524288 in
private def p32062 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x8345cb8b8301563e34033801d00623cd45964f8d825e2dac14c88889f17106436382270cf619e45e58b7f17262f240558f8b00d6019c1fc812f017e006c1a883db01ca2f4c38a85e70daa1e641ea4f8b803a00c479a8b289f0720443894f819f0600c47c04f89838e2e62789c03f00fa3c4c3744f87894203b27bcc0111f063de27c2c7e50e493e0e0d98f7b00823e067bf8bcb03a22ca27bfc1c7039a2cba7bcc6c11ef2068c1994f7980221b1c78882270d8219ec333829d12d23de47a98bc91ef6019c197834f025e2dac7bec29910813dee36080931e093de635e89929ea71b040f7897e9e231b0435e8efe805f1b1c36086bd1e223db40178f1d844e3bfe0c18208805f1b041998f531eda3d245e28f1d17ae0a8c15c8b8f1dfe039438986d10dd200bc0ec8b4100463d5e045803e805f3c441058f5717ae087c601817d1eda3d4c15182b9171e3d245e28f1d1dfe039438986d10e6e3de438a86d50da600bc7bd80231d2a2d027bdc6bf0d7a00341a883f5187e0d541c48c2e9ef3007401b819505322de2017c17d081a10146178c3f005e0d540064f77866a057a7a9cbd71eae3d4c0d981cd1e7e2d027b6cbd717da06dc5eb8bed02f63c4410586c11eda01c403b8f1d178a3d2460a8333065e3dce15183351ebd3db65eb8bed02f63d5c7a98f110d823db460a821f180608dc7b9833305463dd60cc874310061c04040841900f93dce7888f571eda30547a48bc501162d047b7c0311edd3dc612980449edf1b0419782531d293db65eb8bed02f63c4410586c70d821af41218227041200447b68f69011e02345e28eaf16813db67a98f6b883202027b4c2310d8201f478b8701066a1b641968743054606627b3c1b303520a8c0724f2f9e5e1cfa7b2c14901c904ae0958f3c9ec7008401f4f61868609327afc24d1d9206627aec8110e7d3d6e3608f049eaf3c443638f5704553d6640987209eaf1b0435e8209002200540c18bed065e3be45eb8f111eaa3d2433d866704a60a740db8b5f178a1b245d5813b023e243414c80d916f13d56363822c9ea73c4436386c1065e09641168f110d820cbc12c8f5181260d3a788cf2b18063c447a48c1510e608345eb4f4f90261bfa7a6c7210daa3d2e37f807c9e931b047a3c345065d3d0621380809e53023c7a14f11978a1b047948f111e093c8e79187049e533cac6018f091e820ae45f6823702fe0a8c5e28f1d0d823ca4041832f066a0d3c0af809b0e5a2d0436881c10e7e0662794cf2b18063c247a082b917da08dc5e28f1d1e523d16360832f01020cd420c8f4382be01f4789872c9e532f14043808b1e513d0678482a3178a3c74360867b0cde2e3c163832f066a0d3c77f80e50e261b443968f1102be020c043808b16be2d040ec8f3f80620112788c11b1e7a2eac788811f012a2d7a79ec6c10d7e045279dc0ad01e13ce60cc8f378e321f943a24f35811a3cce072803f1e631c4c797c8110dd11c2e409870a9e5b208c3fb4f2b8d821af41024f2996be2d04793c03100853c9620283f29dff02940558efe9e470664790c6df0e8d1f6e40c87da9e3f1d1c03e86df0e093c6636086bf1e313c7636086bf0282050c5d58f19171d3c6e0bf81989e3302d408c4f17849a3c5603e87591e27204437e4f118236047408f8b7916be3c3e01b80669e1b1afc35e8421083a3c2e61b8ecd187d3c2636083329e0f19bc33386ac8fe3123406f46e38dc61fc2782c34f065d3c0e01a80449e0300d474a4eff9df22eaa77ec09100893bee04c80409df31b0435f81189def10d429d4ef58cf619bc1634ef3885a18d2357c68709b61aba0c3c185030e1a0a404c51d10111b96372880e9de31a1c3664eef8d1a170c354412582020492776c6a90dc2201a774c6891dd11b9e3738815902a1b12775c8170a81128e349839509453ba613e829e9dcf1a7477145438a86205e3e086e18dc2205c3624ee58a1e1b32771c6850d5d1fee3fd86628f57202c3d54ee18d0a173c34c86ac8f6b208c3da4edf813e099a180c6c105fe0c0414582029dbb3b5c341476390161d8a76dc34d1db309940404ed7802a005c2b6480982d2016c09d47c38cee19a474344519012202c3e14449889201fc2284ed5898e3b4e22a84789da312c425680be9d9f14540b84ea386ce3a8a766c42f06ce0fda765c68905393b2639f8ec790221d62181c6c106051de640887789d8b01fc0b84ec38f1a3b063f287189d7f09fc14e4ebd8af23aee36287cf1016206a25cc69f097210bc1d44eb9885e0e9a75bc43107ed3ad604c816e9d6710e40404eb1813205c2757c09900851eee40887ba9d5b183436646b38d0a1aca755c54d1d5310ac2274ea78d7a1b0454e4ea58bbe176434c86ae9d4710bc1f744bf897e19cc25c4ea18aa61b3274fc5470d993a7659c84f316793a6e25d84b90d3e3a62745c3611d153a662148e9786be0ea274ac09d00893a4e2a68e91885614da747c42907513a3604e80429d17100421383ee9d1310a41d34e878a3a1b3227bc6b9079a13dc36287b51d0b208c40a4e8383060802740c8070f9b20643e64e7f8c1a39f628a86cc89f71ae41e684fa929716a473a493d92960c1c189893c9297252c1868a769cf7118c232801a9cf3092431f4e778d7609dc18e830705e139d60c181b09ce71ae4291845b09ed39c626583950789) (ReplayFast.packedGroup 6 0x3fe44f98bff0d8205347fa807d1e2e1c0419a86d9065a1d0c151819e9ff3020c0468089165a3c9c5a94ff593e62ffc0a68f1904163fd403e8083011a02245968b531fef3f6c4f04ff58e021b643a1819f05463c227f9c6c10d7a3fc610281e11fdf3d544f1c0311fbd092e4ab89f31e3200bc77a823503661c5412587e10bce3fb45ca89e317d13fb60bf8f7b03ea1d047f5c8130e99278e017871503663bd44ab824b0fc2179c0f586c70d7e1af4279822713c53e760418afd885202023f0c9f30d7a1afc7668f19174a2f9461d814d02fe10947b48083011a022459c8f2716b5092e4f986bd0d7e3b3478c82350366083457e824b0fc22e945f28c3b029a3dec2128f1e9f1f3e743a147e18366107c2f387e10db21d0c7bd8bc6962705ac1a747e18fc2188257ec9f31e3208d40d98b13083e179c30e87e10db21d0c57e8f7b17d12bf60d986c70d7e1af457e86510ba23e3c57b4afd8d7e1af457e8f8f9ef613cc5ca4b13841a1af435f8ecd17a527ce21a8f8e92af1c5433b866f0b6e255c4f986bd1fba07bc5894fe99d260d3a4f9c6c712ae07ac11387150cde19dc2db89f29fa73f4c7bd4fe78282047c03e80551fcb1bf440886f29fc710347f0c03900d5255e4ab871503c1255e36086bd12ae08141048f5500223f7e048804292af1c5433786770b6e3c640178ef5046a06cc3638bd9172e2fd4211809d1fb6255c1138bc902f6066c39f86d10eb227845a980890432093a4f0c03100cd255e11a81b30d8e1afc1138bc902f6066c3a186d90e023f744ab80fd020201f412589e09fbb1b0454c4fdb80863f663648fd7806200cc09e4f25884e3c927eac41f084630c27e9c743029a3f4636c8fcf8e0201f27e6c8030f153dee0bf819a9deb1c5477a8f7b01063c9c0f04fcb8b160d5c1ce4f258d7e1af47924f999f321d127e4c0831e4d2a5e0f78a969f8f1b0433d866f058e0d3c1964fc586ae12841ce4f8f8d7e3e3a7bdc71517b600bc77a8fc517de05fc7ad823f03661b0435f86bd0cf619dc337833305463dec163819901023c643a18b990db21c0403e814d182210d421885b7181230342c585e7152a040c57b4fc58d821af410480111ef6010c0f04fc3802a08227dcc12b17653e3e258853a9eff007c01f4ef59dea3c22782c03500853bd638a802f17b63d547958bef02fe08fc0d982a303321d0c36c87010e821b543cc8b551eb619ec3378ef500fa021c5d98f05058d3d6e35f86bd083e108c79acc0d1d9a3022782cf1917323d547958bef0d7e3a4c0508c11010210942138429181a30242f3835709e60f6277ac6bf1dea3c645cc814d028230444eece9317651c5601786c10d7e3cd438a8f0513ba0cbc19982b9069e3d6c5c281511d2630427adc34f066a01c411d81b30d7e3d6c108824d0eb21d6c36886d50e961bd474980a11f02020479e8129084e046c0298003004e07d42f38b729eb70d3c35f8fb9169127760178f050e2a06cc79a8f550d823d6c1978333066a0a8c15c8f8f1efe3f045a486bf0d7a19e43378e9301422d74040842708522d6c5ac84c10bce12844ee4f7f866a3dfc20c8f91814202027c7c6bf16aa3a4c5c2823b036630442128fc3165e3e445e58ef91e7a04a40528f8f16d93f0e00f80851e253e460d98f911f2b00cc7574f7f842202247bc4f058e2a3cd47aa8f2b005e2fbc5a98f051eb602240d986c11f860cbc19a8fc51ef13c1679a8f551e561b0435f833305723d6c5c181511f751c5679a8f551e5600bc360871517de2d4c11a80891eb60cbc19982a305722e0c7828fc31f363e547bf8fc584322f227e1c6bf084a3eee7498bfe9e0b02940558ef9172d1c5636087151e093e265cf8ecd17491c5638a802f1e6a3d54360832f06660a8c15c8f891f763f061068b4e9f7f02340e8807d0dfa1c0436886d90dd21c5c7dec03f000203927ddc0a11f761af44b380810bce109c5ad4fbb838e2d3a7dcc1511d262d727c4c2111f1225a47dbc1c716fd3e26108823b1f120284044823b010202ac0a484191f353e267bf89691f122e4a7bfc3351df23cf4007811b02d201047bf8b2903a220fa7bfc08900523dfc7dac053049a3ece37a8fb190261d6a38ac02f1e6a3d543608b551eb60cbc19982a305723ebc38a821517953ebe35f8e929f5702ac7cd4715970a08ec60884250e2a2e6477c8f3d001e05a40208b2f1796073441f471582a202ac7d587170e2a1b64090870116da01f40418085165e3eb601980409f5705440724fa980663bea38ac7150e2e1b5436c87210e02042403e84f301063d046064fa79f3e01f27cdcf9b00f93e9640187169f47023c1a18f169f430d0c5dc4f9f8e2e3e7640187009f371c0c7cccec101c93e5e21485ac8dbf1b7c3b04f9383a22c8a7c5ce931f033e045d3815116f53e060a4814d17193de611a8f169e6b3c4401786c70d8219ec33382271ef20cbc199833505460ae414e8f7b069e02040958f811e1e3cd47c589a3053219ec33c80bf16da2d845b18235029210640558f17011a3e3c33c8677164200c4213842900d6006c206836e9f173e4c7c54f359e6a3e4c7ca820d173205245c24f95972e05245c14f9396fe05245c94f358d8e089c1a78f0f0cf6199c14e83351f223cd47c54f9197322f2c5c28b6d01563e3a787c12f1e1d3e3e14c82e101ca3e367c1876a9e6b)) (q (ReplayFast.packedGroup 6 0x436e1da8bf2a1b3126c86bc0ab01cd2ea61dd8ba8a1ab179c54e50978d7a425a869c23905da0024005810b07a207ea7eacfd5186e106c61f50d1823e0cf44a650cf858a06a2866c6fd00f9432e7928c1ea1930eec61850c7867a0bb44d550c5a13608cc5f850c380fa3c5437e88110eb2423c5f8820d179943065cb90bf82fe42c27c4c6bf0d7a10742108f889827304c2cb8c08a17b42f411f824117b942f65f6823d184d30be1da8c2ea1770cf455a50b989e62ad2829c36120a542de35f8bfb09e62bea85acbdf16a2009408f8054a1670acc1578e84a1633c7c0cd50858d7e1af420f8423210942be0cf8ec904a11fe640c87f90cc542b630c8c22a1570234844505980a641643a350878d7e1b04843831d151542a635f8ab4a0931af482450a78372008c01f50a585da0c82851c1c90046093401f8fff0eb9428604581bd0462422284fc57b0c6942768248beea13708e41178c04a1330fdc6198361076a30b284bc5a90c69425600f802116a240cc5b450938482300a848cf110d8e18dc32885a917ea30245dc8c1904720234847c33d04a142361548c1ea1170cd413750899f7a1efc3a38199000e000c7994fbd8de21c6c7de4f999f323c6a786c4251e193e3e7c7819ea10f1afc52d5085977a3b345dc50838fca1dfa840c64f04d541fe327826ea0fb0cd41058266a0f730141588b84a0f302ac0a482ed0562041c8358fa50e4541de38281f320eb1efc3a95073829641ca3c8c7830f21087e35e86c1043e0812839c321020e1e043df87269fcb3f9403e507197de0bb4602506fa002057a81ec6770cde1af481e506d9ffe1bda835c0ab01c941a617681f2a097116c29184f89f2f412c03e46278c4e19dc3378f96a0cf0824115477590321dd2832c08b0286057c0728fa50e61418e3f28750a0c3026c022505f8cf619bc161505d83ea416e029875320b31efc37d50578b3a0eb282acf491731235e441883791ae030c41b5053876a2e72828c753001a413e3df86dca09b003c018813f022d412e3f28702a093191c31846e58dca1eba823c70500f941165cd8f19170d410e5bd901b16c11ea640c87a8a08308245f8503f866a1b447534ec78e963b1c12646d18d7a1b4418e8ab8a07b16bc2d984370c6140ee60f841f184d40e60578118a06f1af448150338d7e1b0481950358d7e1b0400f802116ae2dbc819c0af025a045a787c0931e1d40c6206806a8ee70bcc373c6e70ee540be35e842d0c8618c2779d02f1de625a27dbcb970bce2e92779c2431de61c548184ef39de63edc818c1bb038e2f1a74ece9d16493ede81789689de71b041978333205e1af415c8ef304860d3c33786790b5216647d784c112d23edc81889df0942074c61a503183a6310a817c24304961b041979027069d40b60419024a05708bc1188bd8a0530a640ca5027814240962168080a04710e429b4f8782a23e1a810c033008d407e0e48bc6a03b02444f0501b815e3be25b1d01b16c62d1c08e8b4a96c7048c08f8b62a0372d945c88121169940665de814317151b5636a8b7b02822df280bcbb10282050c5cb8f19170540560fa8f4f80fa3d3c3a6500390221d2a7e0d0031f822d4a809c5490979404635f86bd17f63b345fa4f698d7a05fc7b48f531325403e36086bd040a082410581791ed1403678d819f0b162fd2805c8030e8540260728b82a00f02340448b1ea00b06d40de8b28a00708641088bc8a0031cc47ffc8030dd93ff60de8f629ff71afc35e841f08462f947668be09ff301f47cf80ec9feb1afc24d84a10a762fa27f9c8230ee53fc62bf858b18693ece050855502ed297e1558a5e9deb1afc35e8ecd07e610145ac46d9811e023459346d5828605245c846d18d7a298a125c24b0e2a1866360867b0cde0b1c199424b8e2a1b0435e8ff10495160e5f2858b1861092e125802f1dea08d40d987150d7e1af436c85830c322f9436a86d10c263c942138e8b16a20fcc5ef821100560fe41278fb300ad3fbe40986f49e2b3c5412746d18e2a1b4477a46d581121b523f0cf251ea91b567928b508da31af47928f5516a208444fc4619805e1c5478c824b0b06161c36c8ef503661afc35e86191d9a1f841068bd28c3300bc2c5817f1dea08d40d986c118623fcc30c81f50e961d3436886d50eb21d0478d82a3065a0cd412680891fdd1866017858b1dea06cc36086bf0c323c947aa8b5913ce26ec04481031ed13fce017858b1dea08447f7cf2516b1161e35f86bd172a2e942c58ecd173d160e36c8f191dea1c5401785e70b062e542c3820d1725161e78c817f046a06cc36086bd03ea1d2c3a686d10daa1d643a08f1b05460cb419a824d011a27e47f78b248b0700bc36c824b0e2a3fd42f38ff317d227cc5f085870b06179c36086bd1ff213d47fd82e915393fd601786d90bce092c77a85890b0a3fd41078ff909ea3fee35a8e8505de3a9a742c6630d8a3a143fb4ff98d7e1af457f4ff58bce1b1c35e822713f13cb62b986631e5a1f2a7f9c6bf0d7a13cc57f49579d7615ca40dc81b0d891b6678c824b005e3bd411a81b30e2a1b0435f86bd17b22e5c2c58bf51d9a27cc7fc8bfb17fe107c0a684f300fa1bf438086d10db21d643a1895703320a8c196833504a2184c57f495782f62f22125cf19005e3bd411a81b30e2a255c4f9824b1fe62f645ff8b97084a) (ReplayFast.packedGroup 6 0x1c546028f69219509260a682ed0c3e08e40f586bd0d7e3b3478686c70d8201f438187e50efe2f5c1918f251d1630bc1148a9f1376092460383b518113da6108842721c6189a203c4f1080e2f5c85944078bca04142038c2704761af435f84f11d9a3c340a6807d0dfa1c0440888030de63f447b48f251d16109c1f983f90102444c050858b216a2eba7b4cc1917c230241258f689fa32f5c2784407820a19bc35e86bf09e23b3433b85b70bca053436082ed080e2a6454e8613153e30be213902e880f101c04290fc880f2fb40bf82390d7a1afc7668f0d00fa1bfc409874d03e62f5c60a8c2f04220d845af840707e92f5e2138a85814602022f2c6bd0d7e13c476681050cde1b0433c85e517ae3c448758bf106660cbc38a82a305720cd47a48b8309822ec405584a120ca04045424bd79fa213c435f86bd0d822f5a613c02f184d3f462f286bd0d7e13c476681051e1a05346018bd917e208fc30f8fd10e8608fc36083330546070480650b39e4a4452857c0f1098130be6178c368bcb13c435f861f0bca3c448758e8b21b5187e0418f408bcb041418d90bd0d7a1afc2788f0d029a1b0403e86fd10221bcc2f2861f17af082400c8761884e0fda313c01f00ad187e0828f0d029a0c6c85e807d0dfa2044379866f0d7a1afc2788ecd0cee16dc36090eb17b2162c54c810121f6109c00f90e300a9179635f86bd0d82300c1028209041600641fa8bd707f21014011805716bd060603e870110061d0c858819f03020acc74244f1820a13cc61f84f11e1a0534360876117f608ec30f8627183e0ccc1518c3d00fa1bfc38087031026200c3f2874d0e2e1d0c3bf91170bc930f6045808d221e2ef2313c081014642ba30fc10509e630fc3b08bfb04763c340a686770cde1af436084290c3e01f4045808d177a30347a48c1f05da2a742c48627153e184c54c85ad03b625fc0e68bd28c4f10a461886c10c9e189c61e857d1531187e08284f3187e1d845fd823b029a1b0438088030e2e1d0c30f911d183d187e38287bf0fce1c0c3f2877f187e08ec786814d05da0c8c19a861f0672303230fc4290b1230c403f8c3f216618dc327861f0afa30f2859c6bd0d822a7433b866f04de2a7c0ed86130b5a2a622c4cc3f0cee19bc36085888ec313cc3b0808d010a303410f8b5a9ed306f47b445898b6e160c54c45858b12161474245e584761b045f285e5183e0ccc151911a8bcb2f940bf823b029a1ad417681f303f60c8c19383110bca42ca88ec3330546446c88b8be4a237070478d5099854e2f923b0c10509e630fc786814d0d7a1b04788820917ca00540bc823f17a601f40dc870110061d0c0cc82a301e20ccc87982b1183d041635f86bd0ec204147668433213144667ff874e9f2340bc3184c43879e3a9a082c42d0ec230ec08286bd0c62191c3218c1103e2310c5ff911902823e445e05119845e075404686bd0c6a15ec1dd8c33212e2fa40bf8f7b21621d0c1e788030e9e07ea764c1bd04a23b2478d5117857241ac8795115811a02145aa51138e860ed45ef8c0702fe06f40cd510b837a42c23b0c4f3029a1af4360910b085a18c431a86370c8e190c2bd81f1205e307c5fd8c0d187a0cbc046822f03aa0cd4128875d0ec2200c3df87430e0a3dec03e8be50842425c618510f9e923032884c42d0d7a18c432381f1221144361dd8c00a21713cc35e842d0c62191c0f8902f22130204857cc0d17f60c6c36386c10142025c5de834d215b2d6c114909d8422431a817c6bf0d7a42ba0f8c6c70d7a1b04102910b010104160818101020a07c484e8b8d0d7a1b048178c2306660cbc151833520ca2f048568f491e2230445ff808d03a208bc7de8fbf0f7e10643b090c98c6218dc128509d885a1afc35e8631213a42be88483f2a13b10b435e86310c86427427981f1183e30f430c9097219107c635e86c103e240bc6118333065e0a8c15c833517d2070421686310c6a18dc323857b215e3042817c6c70d7a1b041768bff040a10b488641f18d7e1af436084f3213a07c48768333065e0a8c15c8335085a444481786310c6a3b3461e86370c8e15ec5f281c5181a42be0468231215d07c684e84f3020a040408186bf0d7a0e3c210910f085a44448658c1f010a007c1f983f707f20d4402a86f70dea200c40986d70dfe00340f8807ca22310b433b866f0d7a1b0481783330c6a0ae42d94f2382fe0704791807ca21f1afc35e842d220e2fec1f9863122131114040509d89e61b1c35e86c105da42748758205221230c4214910d8c620204323910b812e08b2884c6c10d7a082400c86bf08660fda84ec2ed204e10841c784f30d7e1af4216910717f62ec487d83f30116007c1fc8fe704664272883c42d0cee19bc35e8f11220b18c431a86430b65440e24d80e6a2031af431890970c8e302287fcc4509422e3a87ecf2516bd432e6118b5709e6432a87dcbff16a613cc7928bfaa0a3008c0be905103f543e6176810aa1ef1afc36082ed151543d635f88ec8e0f1c1c03e50d585da1af436090d4a1e72e342798b8aa1e32e3c20f8b8aa1df404420f8c02a1d3424c8744f0b8d7e1af478550ed8d7e1af460c8c231d9a13cc60f50eba02213cc5ff50e997e208ec61350e78942039a872c2a3064d438e1fc83f2a1c300e403350dfa06e3edc5d550dd8bce0f62849c2392125))) (q (q (ReplayFast.packedGroup 6 0x14ec07f866f0d7a19e431a85990a9212f488883bb18490cde615838f09ea03fc08286bf0cee19bc3608c43184e16dc2118b5917be1e2c401870100fa050408183371d4e092c7498baf0b1606f44bd4ea78d7e30d2621c38f09ea310633b866f0d7a441261cc549184130d67498bb4985713d45424b598d7e14dc5ac835106ae16145f3c6bf0d7a0fda5acc4230d7e14ec24d8537073a0ee42c58b5897bf08d411f8bda93bb020c3f8c42b0101101e15885e7148903fe07f808309ea020219bc6bf13b9092633b866f0d7a0cda07fc1050d7e1b1c35e86c101fe07ac17682491d9a10c42038bd718123bd40268211045226ea203c10504921afc35e843107ee0d8429b83b9076a152461542498296041435f8249083214ec29b849b0a7a1fc45ef8c3113e62e2c05580e70e2620443968e93177a059419e8406948f0ac45234bdf81fe09241768c42978f0cf453a47f18d7e106429b841b0b09092607f82390296041435f807d0e02200c38b8249178e435461889f3086a1fc45c54bc7849203fc11c814b00fa1c0440187170dfa20443ac831b020a1afc5e7853b09362f9c61a8bc717be060461889f3171530d635e90970c6218d461c8c090b323ebc61a81d521212f9e35f8bcf0a76126c86b8be69873090c8804bdf8d7e04145e785370a76126c07f8239029601f438088030e2e1bfc409874d05da1af43608bc702fe07ec1e6818117ce2f7c617862b088229ea617c57b216206f40e28c1297cf30dc4f98b8e8303052c0c04bdf979e41245a78c36979f10d421c8c36849303fc08286bf0492435427a85370b0b0ee42a48c3889eb10ac08243cb854e3c6a124c249221230fa19bc6310c6a19142d9424981fe08e40a5807d0e02200c3c586ff10261d34390810521a61afc35e842b0a7614dc24d839d077215ec31a8549188103fe08280ff0d7e10c435e83f700321b04104843107920f2c80840ff8296041435f8249066e03fc2118fd5083e43bc4f98f1121e23a4c7fd82b1177a4284203cb4f181903fe19b82410296041435f807d0e02200c38b80ff1e22101c5fa89f3086a1fc45c144079e2210ac1e5c6bf0a6e0ee420340ff866e09040a5807d0e02200c38b81050d7e3c8c07f83cb178e13d461889f3086a30bc5c544f5820a052c120807d0e02200c38b8bc709ea16125e3c6bf17c227cc21a8b810fe3436429d4585848201f435e86c1040a082410581790b0a10d40f845858e02200c3a186fd10221d6439b82410d6a30245e781bd004606540cd824d033209cc1878584879709040a5807d0e02200c3a1878b071e0f2c5f28583181a06f40cd819f00160a8c158839d1716126c07b43cb80fa0d5c1e587f117b52d662a48be68fe31bfc40986d30dfa204439b86bd0d820814104820b002200540bc8bc700460724006819501520a441dc83b516d22f9c3f88bde87970d5c03e870110061e2c35f8ea681ff01f408286bd0d82087c1028209041605e407f8b4f079630c25a7c43515090f2e37f88130da61bf440886f3179e2d6401183ca81ff01f437f88130da61bf440886f3169e008c7b48be516a20d5c07f4f698b1606e48584b4f8dfe204c36986fd10221bcc5e98b4f06ae007c07fc0ff00a53c8e120814b00fa1c04401878b0d7e2fec5ec8f2317ea27cc21a8c2f17053c8e35f83571d4f162c1ce8c33893610ac29d4337820a092418d86bf0cf619bc35e86c1180630fc7888bed066e3f541e789f305962e3c749903f01560ac45e28a450202419219bcc031e222fb418d90bd02961afc19b8c3713e610d45c78c2f8a7602ac158849b1ff10cde35f83b9188210ac2a4853684931af421c82491e22425c31a8bf50b324432124c43902960924278833705ce27cc0f88bd917de2e0c616c1bd0bcb0ac484442e785ce441c5fa42e7871e106c17344f1846608f45ed4337849210e40a586bd00fa1c04401878b0e860cdc2f1909f09e1178e35f84390a76126c0a589f303e22f640c08b8289e31af43608be117ea302410481bd02f2066a19bc6bf087214ec24d86bd066e0d5c84f839c880f15245fe4337871e0b9e8838bfa849310e4824418181560ac47fc41058492041435e86bf1d9a30cc1da8e8b185904160828249188a30ec0c0808b011a02145e08c1116ba3d24611821f05cd0c8e5f48c450cee19bc35e86c1186616dc175c58b152906060828249188a30ec20f80fb0d82060461182eb17fe08ec2f3832317d20ccc15182b91f023eac8794323820a092462282eb17fe08ec35e83231822092c0de899286471b047a4833317820a8c0a08f2285d71af43608f111e562fa41048333065e082c11f817905460cd45ea81b903321d1c39f87bf10221c143ac807d049a05046088f49178106060828249188a060478882e7a1aa2ffa159c1fb000e041a0c0c1050492311420f814b048201f437f88130e9a2fa40c08bff0bce0bb40bf81fa830309245f48105188a107c0a5824100fa1c0c3f2877f09ea1ad42038c11037a060419383231d4e0acc15783370bc63a120c0c14b04820bac17385850301101e37f88130da61bf440886f304921af4360821f040a08245ae820b02f2007c1e5c62700a60f2c07fc0ff0019092608284f10bca101c1248c2f010a432c5eb8714985f179408284f1080e0924613823b1e1a053435f86bd00fa1bf440886f31fa2) (ReplayFast.packedGroup 6 0x2e3e5c290f117b5068635f86c10232029400b8f1921de068235ac0ff17562e645d28b9f172a107c35a814f219627cc5bd46b5811a161603e86fd10221ba404680ff214e2e4a157c1f1169640dc1578f1118623c64620910118621afc849838f1faa1ad45c785851d212e3e35f86c10232029478c9093206e2d8403e870110061c5c21591030a751ad661886bf0d8204640528f19071e3f5481b86b500fa1c04401871716c22e3c2f390ff01cd2e3e8738bfe96c343f45c746b5971630ec250897a8bd330345f785e718290abe1c781f1169603fc85e82af1e3217a4865842b213517a65a581f1217a0abc35f86c10232029400a866f1e3231041c786790bca17a429d90130a6d17a60f890bd16960abc78c8c410d7e1b0408c8015014a17941c78fd500fa1c0440187171fea07c45a590bd055e3c6435f86c10232029433d866f059631041c78fd50bd21ad4795820b037a0e3c33786770b6e434c78b858b1fba0c7462146b5a0f62e148088ff88bd30abc78c8c410d7e1b0408c8015014a17941c78fd516c23da47fd8c0d02fe160c88545e58d7a1b041048f9e855f0e3c7ea80ff0d7e2eac5ca82af028a432c7498b90855f162c07f8b99037a02341538c4283e303fc35f86c1085a2ea40f89097173e0abc79e44ef829e05148658e9316f907c65a5842d175207c479e86bf0d820abe08c80af01021b2486241f189e203fc35f8b99174a2e7c5ca808d037a07c429d84b116f6053c2f241f181fe07c45cb817f206e17a45cc81bd011a1afc35a86bd0d82432c5d38f89216201f461787010c56200c31b87431e2a3c6c10781ef0d2a0abc54584ef1d092ea621686c90d7e1b045d48f3d023202bc04090c58142025c09f4c2d97ca30b45c5509b81fe1afc3378679029e05148658b7d0a7614dc7dcc54b09793106045808d1f7244525b0c357083613c435f86c10232029478c807d0dfa1bfc38088111026200c37486d30e2e1d0c6208b611feb2e047fa80e696c31afc3608119015e029478c817f001a00845b68b61037a0ac478d4c418d7e1b0408c80af17de2dac7fe8bd8975310b407f86bd188218d42cc8ba898830e3c6204fc3a13643145f74b4b81fe40dc35f86bd0d8241245a58b9b184e046400b8fc30bce44263b08c1e9f872d2c7e141a1971e300c5f68c37029e0ac40bf91070e321f943a281a1220b15ec1d450ef8d7e1b0408c80a51e3240dc20f85e717b22e0c15880e50e321f94381807d011602145d8812b16a53fee07f90cb0d7e1b0408c80a51e3231148838f0d0e321f943818ffb00f943661c78fd501fe2eac5ca8ba50b160d5c1ce8b930f1e05ec0dc87bf0e8e066a5a5cb4b1509434e35f86c10232029478c80ff21962e3c87f8bed05623fe47fdc08b010a43ba7dbc6c90d7e1b048694c3181fe437a5a5d03716963c447db8c311ff53ede8248f111f6e3c6435f86c10232005486c867b0cee19bc1c79104a1bb2e0c8328bb09f6f03fc81b8bab17ae3eda5a5c0ff085640dc35f86bd0d822d2c7fd90dd023200541048c319fd2179c5eb8429186143762148b9e96972f5c07f90cb209242f481b86bf0cf619bc35e86c116963c6408c82cb002a02941048f9f011602147b490ef0bce2ef40958b5a9ed319bc33b838f0b6e438c86e4b4b883203fc81b86bd0d822eac5ca8fb7043e08245c98b4b02f202147b44f9f883240dc7cf807d0e02200c38b91070bce2f948788b8aa20f2e3c8788bec9f3f10645ec8b83056201f47cf9008a20b16b40ed90cea203053c5c78b8b21fb179c5c150f185620392877cbc502562d7a871cc030b162f6286ecbd91706436e1588a60a1b319ec33782c50361435e11e8bd8a1a73cf408c80af0102025404f813ea09310b48244fc381fe1afc35e86c117362fc47e18118a197053c0a98b8d1e322e9a57bcbdd184e1afc33b866f0d7a16dc60c858b15ed03fe07f90f4a16b3d643c450b3867a29ba854c11b02dd417e82f8349210f421c854509f8d7e309c848cc451d260d345e2903f867a42a27adcf5b182940be20c81f09ebf06f47af502b812e01b279ac6bf0d7a3cd21acc3591d09404660884a11709403635f8b009ebf1af43608209040a05e41058f5e9ff710b42148c369fd310a45fa4f8f8d823e3a7e8c35721b93f1e35f86c115153eae0a5814d18453e860178f0d083e2f5c7ea89f318753e3e19786bd1db218c27c0c003007d3bd637e87011022200c3748743038200fc001819898873e3c03e4c39846e3c6a615c39515f530262c58afa97bf204c3cc425d84ba020227ac09f02e10cde01c8068820b2d5c10f8bf081ff04144ee81050d8230ac77a8c2b18123c4419b84f501fe1afc35e8c19180a3b3484b90c520762f7a604c3370d7e04146218c3918563a4c60489f31f8d3026308824b17c230240de8fa1069e211261ccc430c220cdc07f86bf0d7a306461c8ecd2075310e08284f501fe309c8248c431e471b0477ac32f0d7e3fa2621c10501fe13d435f853b0a6e412419b853d09361af45ee8c19180a3a9c76689f303e240ac0a08c1f170e2fc45ef83cf015605fc07387130e3220443f2872d0ea2058408081fa987342f45efc337020a1afc27a853b093603fc60c89f3170e2d66055814912f701f47cf80e6866f041435f84f50a6e03fc615833712f61c541dc8c3892f70e3c35f81050a6e)) (q (ReplayFast.packedGroup 6 0x82c08d806716bd0c8e17590490cf619bc12482cb0cee1af42db8323183e2f7460c8c27170e162c2f38a5e864719bc82486770b6e0bac86f867b04920b2c36082ed06462f945c58c3f0b060ac4521432385d6412486f82ed0cf619bc12482cb0646101c215809b0d7e19bc36086790a6e14ec25e854b008600cc0188fd916c625022c4c2a91701101e07f86bd0d822cac591840716810c8e1768fc709e60c8c62242eba092437c33d866f04920b2c0ea80ff0d7e2cb45f88bfb17b22e0c601809b01560ac420f82eb071e162421a853b0936060407687190fca1d147498bb1010e2d4c018804503662f240bd81988b131afc8758a5a85d719dc3378bf50b6e438c53042498492412486f858909de0baa2c4c249209210ac2c44619858603c22c4c4290c32307c17685888c3318646118c4505da0c8e2f383228c3313cc87b8af70bce309a2f2c1df0b0f193c2ec42eb81fe1afc33b866f0d7a1b045958b3116722d0417685e7150e3a744f985b705d62cd22c2c0311d5d13be04d80808493412407f8b2d01362e5c04086770cde3fa4215842921c62ffc2db90b6809700d40ef804a83ab075411c823717b9075686b8bf0834340f431640ff8d8206840ea80ff065e0ccc19a82a3057209242778f490daa187c2188fb689df092407f85e5034109260d080ff0d820cbc788824909de0d3c0958f550b0a3f04779458581fe0684277871504923cf4360832f06660d3c0b4808108720ae40ea8b8502a23042277c249034203fc360833305720a8c19783351e223d247db8b4b0c3e10e40174249834203fc36083330572075435f8f8b0da903fe0d08619049207540388077034203fc3608b95173213bc5cb832f06660cd41518f5e89df092407f8b99172a06f435e86bf09de3b341e481a1206e19dc3378585005e092c2db85871ea61f844b2458583aa01c403b81a10d7a1b04219832f066618c419a82a30c6e3b22277c58509dd1c3e3f2870e9697075481b90170bce406230ccf190c31187e35f86c10232029479e811b1e32075430f906502a22f0230fcb7d028e2e32277c24903aa01c403b81a101fe1af43608b95173206f42778f2b0412082c197833302f23dca277c0ff03aa01c403b81a10d7a1b046188b97065e0ccc19a82a31d9218dc21686308493075403b81a101fe1afc33d866f0d823d245eb8333058e3c645c88147174e27cc5cf81f1186643620f8c439049107560d081f10c3e075427785e58bca1c52277cbd703e107562c281f117ae1af435f8ecd034203fc5ca8b9f173206f411881d5005e108c2c5900f218107c60d090370d7e1b040f88f11065e0ccc19a82a3057213bc61e8b4b1e7a0464620811b014a3d2482490dd0bce00ba277c1a103e21b0419982b9065e3c442778b8f1e7a2e7438a834f02d240925cec6bf0d822e3c08c80a51e7a046c0d0833305460cbc19a8f4921ba08ec824802e971f03fc6188b97045e41245cc44ef834207c4360832f0d7e2e3c79e8119014a13bc1a781690102106403e81a10d820ccc15186fd0e02204440186e90e2e03940d086c106660ae407f803d20862e147c98f6289df1afc3608119014a005479e811b0342406c19982b91e923edc03f84191e8a01f45be8b65004213ba5c7c1a103e21b0419982b905463c4407f8ba518622dec8248b991f7e106420d9097173d07c60d0867b0cde07c45a58b799e320b1c7844b4b811a022c0d080ff20aa2e420f8c1a10cf619bc36081f106662d2c78c82c6969703fc5ca8231047e2e648248baa83e307c42c2cf190c3206820f8c1f1034203fc5cc8ba5172a161420e8f23174d07c60d080ff0cf619bc360833305460b1c78c8b951dea01f420c8f8f1f41068607f86bf0d7a1b040d08b9b0232005c88480ff034241145cd86bf0d82046405280151696310481a903703e22f747888bf11f86179c61386b516e605440a18c3518452dce277807c8d6b106420d9097183107c607f81a1208a07c40a88143055f3a9c61141f19696068460280ff208a2e6c35f86c1023202bc5b78c411ffa1ba440887130dfa08c4052807d01ce106420e849b0a76308a0d0c1a10d7a1afc76680ff0d8207c41578b9e8bcb1af42198f9083e31af435f86c103e20abe08c80170ec107c607f842720a62f9a0eac6bd0d7e3b3407f843317ce005c1b08ef9173a0ed45cf41a1a06e07c40d08f1118623c6488081f103423c4461886bf0d82046405780a5002a2d2c6208f19206e17a484982af03aa3c2c5c58b73004213bc03e8f0d18763a4c1a69085067a2302277c6fd0e02204440186e90e2e3d9c01f41d583e206847888c310d7e1b0408c80af014a005c00a8b4b18823c6481b85e921260abc0ea807d083a107c1e7909083ab40dc7888b610dfa1c0440888030dd21c5c0ea85e716d6402401082a3007e06cc0d441d58e02200c38b86fd10221ba45bc8c37004200fc07381d50936311c2ce83aa83430abc0f88b4b01fe1afc85e86b51e3213bc5a581f1055e42f435a8c411e3206846168f34834307c485e8b4b055e1ad478c8c410d7e1b0408c8015014a179481b81a1171e3d6c20e841f079e427a5c7cf2b0d7e1b0408c80a518823c6403e86fd0e02204440186e90e2e441c5c78ba9212a407c01f4ba980fa1c0440187430dfa20443ac820b206e06f412786132162067c0bd82b116fd) (q (ReplayFast.packedGroup 6 0x14dc29d89f30a7a126c5c380ab01ce1c4c408872d0eb20584127811b023e082c4f08b56948310e435e86308eff06d45e642af81323f6c0b741638d7e058c749804f0cf619bc3bf82af181a0b0c84c85e2855f1dfc027867b0cde29041578be914870b0c19c8951854e29324a4c0ff165a3a7487b477f809e0d22368c61315f5178e19c8a4c8b071afc35e86c114de29d427983238bce31120b1c04f069a03fc0b18b39181a2ef419e89e3177a1b245ad813b128d060619180310122160a0b1c04f069a058c2f186d10efe18640c08339175e19ec337894913e60b2c5be82b1149925265e28baf0cee19bc2db8bb90b162ada0c0c4f101fe06044f18b2a830325244f1814b011e107c03e870110061e2c07f86bf085614ec24d8181164627cc7e58b34929303fc4f18b408eff013c1a6877f13c603fc35f8b271d3a42ea3bfc34d0d9204ec3bf82af17811dfe19e82af128e2d72368c0ff165e278c30cc6c70d7a1b0411682048bc7013c1a681630da2178c497861901221fc230cc04f02c60d3436886c90d8e1b04114813b129218642f1804f069a13c435f842b0a6e14f43bf4949976243445a94947823e2532497c0ff0d7a1b045a08b2d164e179c1768bc68da31af436085e920e22a720b1c04f0d8e1af43608163040a08b4368809320491b4602781630d8e1af43608205045a082c81784f1029624bc36880ff16562c9c36c9005067a3c5a497c0ff165e1b4604890248c332ebc84e8b508bcb1b1c11480ff165a251c59745e3809e179430c4163809e19ec33786c102c630345fd82ed05860d2484c83391471160e07f804316710c8e5fd8c0d0d8e1b048564163809e1afc0b18e930b06178c19185850d7e3a4c02780ff1d3a417a191c2ed009e13c40a586bf0d8e1af436082290646084404489b1136a13cc1e78be900fa05fc83b45e38d7e3a4c52045838d7e3a4c2c14163885a013c278814b01fe1afc35e86c1069a178c5958bd917b62ebc04e82ed067a023c53a8a6f079e13cc03e8be90dfa14dc408853d0e5a058c08e811f16d22d44315c0370085178e027834d085a13c40a586bf0bca14dc29d853d0a92126c3bf80970bc60bb40bf86d1125e00c482f8949177e0ce421686bd0d8229d41e68a69081a11045db862b077a0ec45e185971771252621686bd0d820cf40478a75079a0f3c53484410c5601142bd81b3216124be2a480ff0d7e1af43608b2716761b6419e8a7514de0f341e78a69030210345918b3313e60ec459a46d1809e1794278834d085a1afc29b853d0efe178c17685491766303c82f833b085a1af43608a75079a29a42068441180e18ac1de83b11825178e35f842d0a6e152429e834d09e21af43608bef17622ff419e808f20be1b4453a83cd079e29a42f1840d17ea0ec45f946d1829619ec337810102c61ccc3f2870300fa0f3c17386d113e60b2a3bfc14b0d921b1c35e86c1045204ec3bf82ed02fe24bc4a88949169a084404489b503e60f3c7a749498d823f04863494781fe1b04593909d163d24be17686c117662d5408f833b12651dfe0a586bf0d7a2fbc5a98bb1023e022419e81631292251c39983cf1f2d1b56381807c8bcb013c1a684f102961af436086d5125e0bb4520905f09e62f0419e808f14ea0f3c03e87030fca1dfc2f24a41855e3042497c04d21f6417a36ac6c90d8e1b04114813b0daa0bb4497895109e62f0484e8b5c92a31afc3608a6f13620cf41088b4c925f1afc3608bb316aa304408f84f312711b5635f8bef16a62ec45ff811f067a13cc4a3461f81fe1afc3608b2d165e2c9c74e82ed216518661578be88bcb0a9c8524583855e2ffa191cb5d055f13cc82f41f181223fda0eac0110089013e124804f20922eac5ca8b9b0cf619dc33785b7173e162c0ea82cb21b62dea027c249009e07ac0f88105179a00a45ee90492076309c60f90bd0d821af4104817918320d5c2c581d5170e02ac0a4800d0da6204c37f878900fa3f1404382ae83e307c4124c0a315f907c6175867b0cde075416590490cee16dc0f88be5171630fc2c190da83e31b0402786bd041208148248249013619bc33b85b70bca075433d82cb00220c8c30f81f0864719bc33b85b70d7e0c8c5f68be117d22fac279857d14ad0c8e33c866f09821afc1918a5714a63fc487f8c36864713cc6228ff114c1092612482eb81461fc20eac6c1009e1af40ea8208849319bc33b85b701fe1afc5958b41166a3a7460441f19ee2421a0eac0150cf619bc30c40579fca015a027c6770cde1af4360804f03aa437c0a581491f56307c5ee8bf1184e2e1c4f985e70b6e306457b858b02062a520eac1f11736053c86581d516f507c60a581491f562e1c0eac9f303e1013e0ea80ff0cf619bc12482cb2092437c1758323009e2cc460f8bdd184e2e1c04d85e705561b523f0c0ff16620e3c35f86bd21da011401980311fb22d8c4a846d5815603fc598838f0d7e1af43608a4514b20404876892f086a14ec7ec849b01da1c643f287451e36101e0d98044809f19ec33782cb0d820bb40278be5148e2e2a027c67b0cde0b2c0ea838f05da101c04d804f0b130a9c2c4461f89e643cc1588be8809f0bb435f86bd0d82290452283cf09e62d842f383d101562fb46228bcf02fe14ec24d818101da1c6438b87e510061b6c3a88723001a07cc083801d009e) (ReplayFast.packedGroup 6 0x2fbc154829c87a3053c15483d08597011408282cb049d0f46360808f067a3c5c03e8a390e0207bc4018b6b0e2e15fa1a6c77f082d093e0228105049e01141fd86c90d7e1b0479e8119015e3bf409f424f8cf619bc78c82c5069203fc5988b2f1646093c11983390552199c4ba8f1103762caa165c34d1e3219ec33782cb036640dc84383cf07a213c202bc61f0c32015c19e8fc11e2d015e5aa8bcb17de0854014805689e313c436c86bf0d82046405280af0f322ebc5d68b65056205ec0168199001a413c3a347998d7e1b0408c80af1e7a046c0a784f11e321e64047833d1e851e665ed8b6d179641ec0bd8f390afd1b6678c8b7d170a2dfc0a2808f067a3c5c105820d1e562e0a127c1b3206e3c6407f8b31165e2c8c3818233029e0d3436c8b270cce0cf4795820b049e3c5a381cf3d0252046c0958f1901fe1afc5978b23200e2c7c5908233029e009c38180530dea204c37f807d083a3a4c59e470381fe082c1088f2b1659199e78c80ff165e1b645918b27029e0cf43338b21014e03fc78c8b230d7e3cf408d815f0e621ccc40187e50e2e1c0c073807d0936106420e853b1679199e07f8b2d165e1b1c8198b1f0452179610889ca8aff029c0724105820a179481b81d90afd179608280451e321afc33d866f0d82046400a90ce8aff0414788857e86470c8c5ff4105808a041481b86bf0d82046400a85830afe003c04f80428b071af436082088397072c843457f81fe2ce40b1cb2d0bce41245a04105808a03ec81b80ff02c641145988c1f17ba2ed40a185830366077c5e68c2502f617940f58f2b020a095c04381a1217a309c81d857f216117965f885e72092309a2c1c0ff0b062cc20b1c0451e3219ec33782cb02c6026c1fd80428b0741841fdc0330d921afc360904c853b0cec51c81ef134d068635e81a083970f345274163a06e3c6407f86bf16562ce45938b23047a051415890491682107c2f38b2d1e56087c1058b29163e021c0148057079a296a022c6c702c63c440228b9b172e072c5cc83491726089c19c820d1395072e02281631e22060682490de808b058c78880ff0cce1afc33d866f0d8e06040228b31183e2fc40e58c0507f607743568349179a089c14e820d0b0613cc7d78c228b0726744f282db13850fee02281630302072c07f8b3106921e62173c1d50351072e07f83fb166101160c081631e22199c35f866f0d8e011417382ed0bca160c0ee86ad0692089c3f08e9303951f863608c0d123a2f4a0e5c67b0cce0a7417687e103961b045ea891d867208344d547e19822072e27981ca8bcb06042c185e50f333ad47ec8efa8bcb01141a445838302058c78886bf1d262522173c1631e2201145f7818106720d245fd86bf0f323eea022c1630302412402282e707f7076404f804885cf03fc59c90d5168101160c0809f02c63c4407f8b2d03b23cfc0b18f1116a603fc5968bfb03021b24333867b0d8e2f2414e804500663f6401a8b6b17e6105c090829907f6248a0e5c6bf0d8229bc54482db141101160ec809f008906060b18f1101fe1b1c35e858303022cc460f8c0517e2072c61385e7013a0b9c022803300623f641138fc116c62472173cc271e222fc460280ff16621b1c35e81dd0ca230945e682270c7208344fa41cb980a2ed4047814101fe2cc47888fc30d7a0abc35a8c19085a18c431b8643184a0ecc60b80351d2a06cc86141818b060d340b18f1101fe072c59c81811779072e0b18583069a17940e582e7013a052c1a68f111f862fbc6018bb1083e023c19e87e1006201140d981dd180218e486147e197621b2409d894716a51e6635f90b88397058c2c1834d0bca052c7888fc30d7a0abc21686310c6e190c0e582e785da0b9c746461f811e021c5aa42e78d921afc36386bd0d8200cc0188fd9006a2d8c20b893912760f3449a41cb97de2ec41738c01011e01f437e88110eb2423c0e58bc88bcb3c4407f86bf0d7a1b045968b2f164e187c2f282ed125e0cf421c82af14ea29bc3188b35079a190c5348b3f081a0ecc599458382c603fc33b866f0b0641243cc87e116611e66824858302c603fc33b866f0f322ce43f0c1d9169e1f8432785ad0356004474a479982c6160c8248799169e026c0ec8a410c9e1f82520c6770cde16b44f9c1d503551f8604d81d9069609ba3cccf1101fe2d0486a8b2c8b07058c78880ff1f56160c5988c1f17e22ed461181d9013610742799049184e43a42f387e118323f443cc88130dfe01f40438f3f16ad160e0b18f110d82160c5de8bfb05da0d2c19d8a788b07058c7889049069627cc5e08bff05da0cec2c149f389e643dc35f8bb106762ad24f0cf4f03f50abe21b909682c7058c5ca804f17362e6433d866f0692290a127c3cf207d058e0278163049e0d2407f82af16611dfe01a8e8c849f058c5ee804f180a08c460f86bf176a0504047824f207601f437e88110e5a1dfc1a18e910a7a05923bfcbb5028230140478bdd046240ec03e86fd10221d64613834d183e1afc35e8c2309e61dfc5e6817b068642c412886131565093e6028bb5011e05041a68bdd04620d0c0dd89e1184627cc03e841b183203fc598809d087208c45208637049d27ce21c808f04621af437e88110eb243224f0c6bf0d7a1b0420e84f31e2e29bc559820b03de08145f8424f811e050407f8b310d7e))))) (q (q (q (ReplayFast.packedGroup 6 0x2fdc11983911c32124c7fe86ef054e1f9444688910ede05ac17184d3112d0e4604684ab0952384c70d84211e2e082c03583b5081a3832182c16300ae0c141c8461583f61d3c4018718872318641c887131ac50e461c88f3b0c290e46119817f05da07ec3a688130dfe1d3c40187430dae052c054861f023a31bc04681bd004201f47bd800d083215ec1a883910752368230ac23302fe0bb40fd874d10261d6c37f874f10061d0c0a58c5d1a2e02340de807d1ef6423c20c857b0c6e18543198d368c3308cc6418d691b1a02340a582ed067a186479d8d208c330474159c2b302bd0c160b18057060a1862392c2330e331d0c15381811e351c5e0468ffc860b05fc11980f101ee003c00b80a5016e02b4182871718ce344404681bd00421c9438c81f50e8f08346b2472582a635fc25884a91af20ee46be472188223a8238cc17f0e9e1d3440188130dae1d0c37f800d1ef601f41c8857b08320ea46bc471781260bb430f811b00d2019c0b8860d0a2a1b3434486870cd22dc42ff8837141518660b18057190635a407880ad1a42074401080a5001e0bb40a5808d17c615fc2f2c11b020e1c8c2c1c8030dda00fa2bfc09300d2019c73f817082c7015c2bf8d6d1bb637ec11e817f05da07ec3a688130ef6052c2c182a702c642922c1c61901e2046c052861e8aff015c2f2857f0b063644389c33d068e2542382c60d044d15fe119817f0b06278c2bf8cdb1ac608440fa874d10261d6c0dd86d08db30224108811f0db11c0e05280ad0c3e1c06380811f023a3332380cce10242345a36cc2ed03f61d4c3df86fb0c3e000402946d184661b422bfc17f04660bb40fd874f10061d0c153857e87971d3c401874304660f2a368c08f067a0932364c1f50e9a1d4c40987bf0eb61bec12680530d6b0cd485441cb854e072a333c211041a33a230fc14b05da0c8e19181068c330d2475a45e5846637646b4814b05da160c6c6808f13c633bc108811f03ee1d4c3df86fb0e4e1862159c7330e5e1f9440987510e420aca2c4cfb10e99160e078800f1d5d0ac682d81f680af015c1588de11c4a380c6a98d6f0156052411882ab03763e62158c2b11ada376c6fd8d5105da08f40bf839783f61d3c4018717049d0ac611989e30bca160c6b58d4f19e2052c05582b11b6202240bd81b5005206643a387bf0e0a1b7438d807d001a03b41a8839709363a247094583846605fc2c485831a7918660298001020d16260bf8233056217a4158817f04660bb42c481fa8bd3336c10881f50b1316243a745e5846637646b48d4b19de052c17680ab042207dc3a987bf0e4e041c08f81211b1a178e7ca8d208b13200c3a1857e8b070bb40fd874f10061d0c119814f0aff06ec78d424f82960ac4835405780ae093c6b744f1811a00fc0128e390343082c818405780ae376c6ec8c831ad2352c0a781a087f707ec1e7c17d1b5506860a5808d05da08cc83587130e321c5c40887e510061ba40d087510efa07dc12290a483433ef43df87531f0207ea02bc14f047a06846338d6d1a7a02340de8056834308f40a583cf05da05fc0fd874f0e9a200c40987430ef63c6c0d090a4879f0f3c6fd43d18a9605c21e7c23d0296353c646834d837a42aa191c1fb0597418c39242af8142113214ec7bf0f01072e11e814b214a072c78d418183760602127cde11c4a325c6a98231011a06f410fc14903e30aac84441d5867237ea0e5c74310061df20d0c33903030704648416386720cec6c9414f854e0aa46a54057829e4222017c0450cf619bc5bc80450d820cbc02b809b005e3cac2c1825303a900be02b8163005e40da0b1c1f11ede0112017c2eb030201147a4802f1762179c8248f6c82571e0c3cf402f808a015c360866f065e1afc33b812b02c609840ef81a10b5e00bc368900c82c7011402b809b0d923d2409d86bf0d8e1b040b18fad16c624e40f7822b1235058e35f8bd916a6047c48781b7179104ae27990490645015e3608045065e3d2407f86c9164a2c9c5958057043e3cac594813b163e094c0db811f1221015e02b9036820b204438f405781fe058a022c057020a30341a4867b0cde011478c82c5171642342f18c1e80af011407d867b0cde3c641629037020a03fc35f86c100ae04ac79e8119023604a400a81cb208a2cc46028b5716de02640448027049e3c445f885e70422309c02982af0d6a1bdc04081b11832200c21c857b0f163f14611424f808a015c09581cb16ae3cf40948b6f004e03ec8228105180a1afc3608119002a046c35e8bdd055606ec820823101123c6c10890588397015c022812b0cf619bc78c82c5020a0d2436381cb1e2208a4127829d1f820aa44d4429d808a041402b903703963c443818099204a17a2127c6c71e2208a45c28b4917060ce42f241cb808a19ec3378f19058a40dc082834900ae1c0c09586c90d8e16241a681ca80af011407d867b0cde3c641629037020a0d2412781b300ae41145da8c0502860a745ee8f111f862fc45e685e7041a309c35a8fa2853b0d0c07d9045028640dc35f86c1055608c45258a39079e3e8c10581ef1e562fc202bc24f03660114082867b0cde3c64162903706921b1c84383cf079a0b2c7888fc3044e1b6414e8057175a2ec419c82a9041a269a02bc14f1f8619ec3378f19058a40dc1a4805720660f4214ec6c11766) (ReplayFast.packedGroup 6 0x36aa48ec2a30661246e02985830ded208e050817090430224108822f005205f40fa83050e9e41d419a8fff0df6014c08d803f1d6a320a40fc1d11905207601f8f31121d17a64f18c8303a236ac5f28be307f60ac469043fb845e08340168162864f103c366416382fa0a640fa81950e761d3a02bc04500ae0a8c1fd81631c4a35b46fd823905da052c0bf81fb0ea2420c19341d582420b220b1c16307f607542f48e0319e2364419e8d6b0eb3047c6d88231036a022401482191f6907561fd81bb008a015c1fd85e91ad6058c67882a30eb2075240cc0a1089507567018cf1191a0754151801f011208c40a5803f0dd21de419247599b620224118802902f608640cc87411eba3fbc3ac8053049a046c30ac3351d6917a61fd823102c6011402b82a302fe17a40bf82310c2a1d3c80581bb03311dee8058c388c2b07ec0fa82ed042233fa0b1c3fb13c6058c71286151ad9058e4f183fb008a015c0b18c8d054606f4118877b102706640bd8db08ef7023479086f10e8f429c6d847278dd21c867b587968bcb113c390844c856300dc15844f1811a06f45fb8717007e349400e82b082c70fec11889e3008a015c151817f0bca1c9c64b8c1d1ade365c0de8163187234b43a08f211fd61bc40fa8037012e13c2393c17f04620a8c39381bd18de319c19e82ed122207ec7f5877a8e4f05fc11882a318721d047f581fb03ea0bb43a345e582fe08c415185e5192e06f461c87411e423fac37881f504163c3c38b8d2c8bcb0a8c0c0817f046230e43a08f211fd61bc40fd81f505da082c6338f0f0e2e3442164c0a90c3d0b06160867505910fee0228057054635a46f08dd91bb60bb411c83fb19de08440fb875121060ce448843fb9ad237840a58dd904720bb46ed804500ae0a8c4f18c830bca363419e83210ef63fac1fd45e59ad2052c17688130bca04bc69045e59ad20bb40a58813023608e405485e5020e41cc393824520ea07da409c093047205bc1fd833510231d4484183208bcb00846b480a9011a052c17685e4860b08bc182480b810e3f9a401c033008512e625c84ba8c3f08e430f48018466423a295c4250a551fee20e8fc48fe7147476747e98286039a3f3c14321411f9611b8fec8bdb1adc2f645eb8d6e17aa178c6bb05e113e635c84f885eb1aec17a42f38d760bca3e7c80b0ff51f2640587ce8f4320643d0473b90061cea386c8030e191e5e40890cc8d9f2044367478590221e5a3bbc7850eed1da63c287688eaf1e143ab472b8f0a1caa3e3c7c90f8d1ee63e487b88f671f243d947af8f921eba3d2c7c90f491e563e487948e531f24394435d8fe60d723efc7f30fbd1e8e3f987a28fa31fcc3e846dd90461b723ecc8230fb11f5e41187d68f071e0c3f447bf8f7e1f9a3b8c7bf0ee11cf63df873c8f7b1f943de476f8fca1dba399c7e50e651b4e40986d28e73204c39c46c590421b123ffc81f0d891ff640e86c48cc7200433147f78ffe198a3c3c7fd0cc51b763fb866286bb1e1c1ae400d8dba003236dc6db00191b4e369800c8d9f1b3c00643cb81160f2a488c2ed029608e419046ff82821bfa487c0ab1ec90e460a08390906f024479f47e18852415a3cfc6b920951abe34d86ae8f33028475545fb8d7a17ea17fc6c105fd124e34384928a071afc28145ff8d7a17fa282c6bf0a09141e35f85068a031afc28044998d0e126224ac687092912463438490892f1a1c24b45fd8d7a17f2300c6bd0c0117e635e85f8853f1a2414f42a18d120a82356c6850d591ac634286b085fb1b0417e45098d7e1422017c3c9005d1e2e3448ebe8f030d9c75c4753806a3aba3a6c0ff16791d2e07f8b3a8e7f03fc59c471f81fe2cca38cc0ff16511bf607f8b268deb03fc59046ed81fe2c7a36cc0ff1649162607f8b30856304bc2bf407d88221b3202bc05700fa37847128e03046205fc1588d97011e162467f821103760d0c18245899c4a0ac46cb8d6f1c0630744f18c9702c60d0679d8d2c860b3b1c0fa4163837a023c0a0817f046202a408e86ff00423ff41a086e910221b3c38f873f001a0e440848f7b1e36158422e82ef02c50b2e28e81388563380c0bf8d6f1c4a08c479d8d2d056233fc0448211004e048482e42b19e7634b42c28c971c4a0234701817f04623ff437488110e9607d41068dc682c71a54742407d80ae058c1828719046601f41588d6918ce336c6b58d63037a08440bf81f50b121b42158c14b05620b2c6468cf11b2202340de801f067a047c1e5d06f007d0b2e11982ed02fe07ec16581bd07950b2e1198c6f0db2314a158c2331bb2320c6c68cef05da023408f801f04220ac203ec2cb1ad633c479d8d250242376464681bd011a052c01082331ffa1ba437586ed1022204c40186fd0dea1d7403e80550e9a0754128474d87f2106431b82ae85973cec11982cb1a2235a46338cdb02fe08440fa87258e9e200c376871685973cec119814b05da0b2c0bf81fb0e9e200c392474398ba048462942cb99de348410880a9024207dc1658106860b058c18287199ada376c30acdfb05da08f40bf8614872302a408e8106860b058c02b83051ad63764646814b0722364419e86ff1e763492389c56900351bfe046811d20de3ff236bc1330c331814366439197ee3764078800f0afe075407880ad1a4a04cc05c800f01ee024c0de808d0296)) (q (ReplayFast.packedGroup 6 0x3cfa015cdd900561bfc0068d8d19de021c6b4811f013636ac49781ed1006348237fc05700191bee016892302c507b60be80a9005a0a640d087090e22041439e839103da0652379c0db01c602c476542b382820aca0fcc09b008500ae0068dd90056015c0fc8cee8bd3009c2f445e58c4a02020fcc345013605bc6d5811b005208540fc807302c634843bf8fa91bce077c2b78df483f30854014817d00a61bcc80181f90bc70b9419742b1893603ca0c0c6090d99015e04d8f26805737646b48de1005633bc6d5817d03aa178a015cdd91ad2378400688371b5600ac6908f0f025e094c75a402b82fa08e4054802d0c3e20840b1400d801a35b46fd8ddb046e015c0158c9103020ac46c981410116179467c801f023e00fc1e586e9066a24e22f2c0970116050411b8f6b0f2e1ba4522803e856337ec3fb8d51046e0ac40418075010a33e48128e370bca38bc373c58b1ef61d243c186208bcb409471b8dfb046e302c60684290dce15ec7bd87490f06187431b85e48dcf10a474c83ad1c5612ac1df8e32856305fc11b82b119f2007c01f86e9200607d410a8dbe856305fc11b8093056215ec3738e351d661bfc71b858b1c5d1b9e049814d1ed63d2c3cb8feb0dd207d401f820b00423c3c69442b1846e1f947bd820b1e423c3c3788f631a5100ae006802b1b2637ec1588083010e3c9c67c42b19bb635b411b89e319f20ac474645859fde1cba015c00d1bb600ac0db8dbe805700346fd8ddb046e161467c877f1c5600ac7ca8d291b7e17a610a8162856300cc6948dbf024224ba0d0c02d01130a64062400d8bd200340dd8d6b011236440a08343056232340d08cf10b07007c08f83ca834308c40dd808f02820d0c064808f012e160c08d815f07961cd401286df1c1a06841264583812e019c034820b081a0934706875d004a160a158cd91068635ac3ac82b089e31b9c17842b193c633c2044c00d0562020c044808d19e23c9c64642b18bd200346b586fb056213c46784725887218ca278c1bb191a007c01f86e91eba08c410f8d4f09e2204a2bfc6430c6513c6646801f007e1bac38582a301e23cec0528d2502421c92158c00d0bd235ac37d82b086bb0d743c342b1837632340648bfb17ee13c4158857f0dd6349408d870b01520084392c0c5053236c237fc4350dfd032600e8037007200fc6928db11c1a1bac054817b05321c2c369837701911bee0068d6b0b0a33c4757801d006634946d880a90242086414c8053018a0c1638686f6801b17a40bf82310e4a08440fa874f20163ffc044804d001a06ec1828c39066a0d0c15182ab1ac634f479d8d110df6009c6338a5f02363ad2392c5e9001a06ec392808f0686207c6b24725801a336c6b185e90376161463387251ac91bfe25883ac801b17a400686ff037605fc0478343148d1bfe00685e913c61cfc59081bd0282023c0bf86ff06860c141058097068600dc0de806700d6046c09a83cb004a10342088c290d99058680081608dff06f439283430dfe3472590c08f03760d0c40f8c78963f02b407880d905460a4452cca5918712bde7d28a878556243a497c215125d29be13a82f094d314642494a5f842241722f4cd690bd23762522c097046e05fc00e80251c561034035820b03ea1f947f5857b1e963a641c98e2e948710a422545e5812617924cec6490d99252604b8135081e01a236dc20b12911b5e00c83888d931a1436646638eee198a01ec70f0db500362f481bb0bd205fc117800d011a00f436486d719c11b2605086c8927305fc7ae90030ef706640fd871785460b9419546fb811a1c5c01f801f19991b2601e800d0d9217a236bc211003e24e2364c17f0d921c9467446c9811a08bc108801f0d9100f601e800d0e4a3622333c6e91eba400c0cc81fb05460b94199403d801a17a4392809301fe00f40bf822f03c22f4442982b10df6199c68e820b0e2e1ba47ae8199054603c4007857f0dae01aa392c08d045e08344a34667811a05fc117894703ea1c9468e43fb8ef61d3a006c5e9001a2674044817f045e199c67481f50e9e402c0cc82a314ae0fec79d8ccc933b00342f48fc902fe08bc63c820d03ea1d3c80581990546267462e8f3b14852906208806a8df71fdc6a383fb1a15185604180428737181c113400d8bd205fc1178a41001a338410881f50e9e41d480586fb03320a8c1cd87f71e7635021cdcce10e02291468b400d82fe08bc30a8c5304221f940fa857b0e9e41d47d2900b0df606641518a5f1e76318c0a480ab01ce411c24d839b0832329c1d7835106be00340158c9e94bf314c3a18a4518b918567ca861494b31d143b782e094af1fdc66b4615813205fc52383350c2a294e0bb8517027918560bf8615148f207c182821119d129160138052948317a45208037148a3f7c6374a4582fe024c787812f04160c1419a816e94871fdc6314a419482345c1fd8d889483161462e899d87f631e23fbc2ab18723cdc48745e9933a17a23d9c7b30fed26760e38daa92eb0b9419a832a8bd317a46c6808f0686207c6d549518282047401083ca929341d40fa494782fa008c49cc1f5223200fa497c02902fa4172491c20b05974074165806a9043082c08d901c903f08340be83048bd308bc2f48cef04220224410881f03663ea46908121004e014c3799003079e07d2410ccef1042) (ReplayFast.packedGroup 6 0x84696421f846e05fc10f8d5305da07ec3a78fff214e351a10fc237043d0c9e10589471b8d0ace60d80ff006e019c035811b026a0f2c3668025082a38e20fbc02b001a0acc0fb8c670e6e1cec3bd823702fe0c9c48e8c388ef70d146b1814705d635fa39dc09b0bc60d146b1809b046e05fc6b28081165e106408d8f4b10423fac66d821503e91cde0db8d64864f0c9c3a045e39ed61dea0fbc0a303ed0c9e7f585e303f507de19381f70def06dc63c41f7864e07b4637814103ee314c08f8b2e83ef050411b817f165e020439d81f6864f08dc19381ed0f061cdc4978a5703663eb437b81411b111bde11b892f0366362468e81c30152009c6ea86f700a6082c8404a579b1205045978d888e6f013411b817f0236047c3808033015a3eb40d98b1f01b2362419a82910052085449c873703291e0e0f682370f0624bc52b81b3165a08dc0bf808108321e5c7a5872d1fd607d41058af704ce3ddc6a04a578fee351a3c1c04d023e1c046a0803316510c9e0f6832714ae2cc40f68a5719c205043c18b2e94af08dc0bf80810832295c0d98b330282208482386d5023641d4399815f20fa07d252bca57028205341758da294af020420c8031046e05fc4108fcf208e402c83a8c3903ea0a8c105806b0a3a3cec09c4327864e295c598c1b719d10c9e596832715ee2cc2599c1b71b112bde11b808108322bdc7e74b31836e351a193cb2d064e1fdc6a08b2f846e020420c877b066a3d0a193c031023607dc03482230fee2e245c58326965b05040a48d4083db0d140f642b7868a0adc52fc32b01e202dc181477b846e05fc7e79047201641d43bd4821a03a020439dc20b08324052159c00d014600ac1598d6f18ce08dc39d811b1e4e336c4978d648e7708dc0bf882119b6359410a873a904308dc0bf901d1aca082c39dc1b703ea0a9c1fd42b38056208452f8703046e24bc6e38237125e0acc6c44703809a08dc0bf811b023e1c046378d9700660bb40fd874f1f4a1cec1278d410e063eb406c81b31b120a4401482150329297e11b817f0f0e297c64b82ed0296075483c81fb18ba318c3a88f3b2106439252fc237125e297c6e34b278c8a09aa52fc23702fe0bb430f81d520f207ec052874f2016248c07882a31a3a30e40d98fa88f0f013411b817f023604845228c970e860bb40fd875121061e1a522ca451a5a00cc7d481b30fee354c75a8335163d291611b817f05da052c0fd875121063ad419a8a5e9247342c7d481b3029e30e2410c02b046e05fc52288210e5e248c7938cff05663382410ca45005608dc0bf8821192e314c176861f03f602a43a88c5d210604bc3c34821948a00ac11b817f104233fc176861f20f207ec05280a919ae1d3c0788ccd1f5a402c1518b2690432914015823702fe00c4410812f008e34b4591874f03ea082c035808108320a846e38fcf053205344418e490c0a10e42fe4b2b836620da594c4070fed2c8e054870d0342371a023c23702fe0bb40fd874f20162c8c0234b27836630e2522c02b046e05fc522872f164e248e64b82ed12452c9e7938782964b05fc11b81f50e9e402c591c1b316430a9c61c4a5f854e0c82522c11b005608dc0bf8821148a325a410c02b046e05fc006882119fe2916176814b124707ec7f58f6b1e95208680e88111d69204e5438d529023094c41b478390061c02397c14b0282365a0fbc11b203a019c6378037023a3172044c2ed02960a9c40881fa805700346b48dd90056320c0448cef03ee204c4918d8d0e5e1e0c051823b1bee021400f88208e5f05044098085003e0cd41e5815f03661cbc39981d71fde37d402980550416291436a823b1bee1914523c0a304d529161fc84190146193c2264923801a35a46ec802b1906022467781f71026021400f809f068a1e0c11d8df7104320843758fef00a6082c323826c8f0700346ec802b011233bc3c181f6865f193436642b7856e0c0c1974821807e06cc323826e8f0735a46418813010a1e0a409c11b023e363404f875883ef00ac6418dd91bc208e40448cef010a07dc3c1c92f1b5507de6b48dd90056320c0448cef010a007c00681f70f0600fa3c3c78702dd07de08f8d8d013e0484690811b1bc2052c1768239010a1ba480187790f2e07dc105878704da191c6fb84251be615362a681748f0f0cd448882a31e76053a044c02b190602243c1c1cd1b55022600680950056320c6b48dd9011236343c180231b551e0e0458141007e3ffc04084191f9e08ec8128df6879f14643664089801a02540158c831bb235a43c183cf1bc20d146d58023011201cc1248ded0f0e04bc69081630416099c136864f03cd1e1e0ba8555077237c237fc18104d9022601f86eb0e1605bc0978d21015202221e7c6ff025e348405483cf0c3d1e0e0068095005637646b4811b0dfe37843acc34502dd1bfe6418dab012a2f945f1823905da1bfc6908f0f006e252411186cc8dff008c054816320a2082c1b980670072379a0f6c32f06620a14181402b801a376404d802b03da33bc6b486ff1b1a050408f87591b551bde37b86f90e1a1ccc06282d902bd1d6604381b3005208540e7892f00a637d411d86f91bee1ccc322908b02bd0ace11c82ed06760aca37fccef0366026c6ec8fa91a421bfc6f0834504de36ac0e7864f1be91bfe1e781d483db00ac0d9800d0136))) (q (q (ReplayFast.packedGroup 6 0x13c62e874318a602a4043832318de0b947a3404f82fe01c403980c90e02013c05483230d760bbc17481590396021c674802d03ee1c240828f5d0d9e042461c8f7b08ba1a542b08e84839733842f48d8882b32ccc0438b308193020c1a28a531d69022603a80730106022437b9025049232c43738ca68113020c0188407010601cc0f6817f0112409412480fd041607d43f2874f0ea2402c7c28c390546056419582e5072203220acc0311ee103f601882ca819334dc2c58d32811300c468b86fb1b11011e02b802b008e022415982b70192314c0438c6e819305fc039808305da07ec3a7900b164206cc7d640898112011c006802b02fe015c03980c9192e072c07e82ed054e02b479d81fb01e61a8c161875104fa0a14841887505b22442064c0731f52077c0648dc71c9615bc3bf8e3881933ea40d980c102fe0bb483c81fb0e9e402c4918c3905463cea044c047018200ac0bf805700e6020c06487030566338467f815901110ace015805700e6011c0ea8c79036e03f20eac0830c55032608d8787148a314c15980fc808f00ac0bf805700e6020c00680c903aa011c1ba83931a5a02a46e381b7006205fc01681630342082c384806b1eba1b3c2068f7b06a238e42bd8e8f06a639021c9c17f05da187c0fd80a90ea2345c841833b054e24421bac04f0152187c15bccff010e365a027cd17010e3332023c02b02fe003402b808300e603240ea804f008e0dd415b80a90c3e06dc6e34375859234b467f85e91b8d0b260bf80e0808f05fc0188047183634b4591874f03ea082c80e806b0266371c15082990c32220a0eacc9705923172064c0c903aa0adc08e8b32856f06dc68e41d5819205fc3c382b319fe06dc0ea42b3836620dc37b41cb82fe325c63182ed072d03260e5817f01c203220e5c0fd02361e1c75a83350566072c67f42b39022407207ec17f192e038617682a707f607ea064cd2d023a365a02bc0fd001a00ac02b82b31ad607040648cf1003e00fc3748f83150e353c15b8d9101460382064c3751a4a35ac04a80c9025e36443a380e182823ffc04084191f9e08fc8128e1e81930dd469281c11ad62fec5fb80950192019c0348db10416088c0bd8023214e1ba43758f830e722a1c0ca8d4f052202b41e780e086eb35ac0e08021007e1bac38583750382008401f86eb0e72046c0908cf1012a03240338db1041605ec81442b380ae03f40158e03047a07041538db1043f05ec8538f2f0331015e07e802b001a0acc646809b1ad6015c678821f0726099c137860b04550e4e6b58cf1043e026c19a83451b22050408f815f0e621c347d68d2506eb07dc6d8421f8136077c6d88e1d043e00a40bd80a9024207dc384870f0d9e1be41a880550ade0fe4706803507110d7621b83a8868309f476542b381fa00ac1598327836e36c2159c0fd1c0600346468d6b005636c4153814b047a026c0bd8f74843f200c692421d854e08f40bd81990e8a1dbc17082991f5a349202bc057191907de05481a081fb00ac00681f701fa087410f8cdb03820aca18fc0a320fd0ace00f8ba3063608dc0bf803f0dd23d748018c3903f607d418582770ee5087e0e0821d043e0acc04a82371eba24e47bd83451ac6051c0408d7f087210d46c1858b1af1087e04a82b3046e1c8210ec1c1043a053410f82eb1ba5087e11b817f0cce429a10ec1c1043a028c11b8727214e00fc00f8ce8843b087404a82370e4e07048538095007e007411b817f1b12020459784190236411c36d8066843b08dc1a2821f0dd224e40dc821c843f0d1404a90a70bc6087604a81b3038a09bc3278dd481fb07dc07e800d005608746b781c119b6007c01f86e91eba2c8210ecd6f043a070410f82b38dd2429c6b2421f846e05fc7ae900318720c7c0fd421d9ade08746b181c1012a08dc0bf833b054e30e43a087451e423fac39986f103ea057c01f820b02360074033421d9ade08dc0bf81c1054e30e43a08f211fd61bc40fa803f041600847878d1081fb003405181f70056070407e41d599d2075468e40fd83ee00ac11b817f001a087c0a580fd19fe007c01f86e9200607d410a8dc681fb052c60e872f046e05fc121804d064e3c3c69680a9004200fc37486eb1eba400c367870b18723dec0fd81f50ac21a5417782e901fa031c22c86dd0eaa068410e42a582661b3210fc02b03ee087c11b817f054a0acc0fd86bb05da0bbc67f801f007e1ba43758f5d0f2e3fbc3858c391ef60a8c34a8341020a0d72159c2370e9e3fac7ff900b1e9600fc7bd8419004a007c1c9857b1a063a5c68342a5801a00ac0fb821f054a03fc11b837518360c9c1598d97079634b401b806700d604d437f43cb81522544010811d007e1ba43758f5d0e1630e416680c4873318142ff42b3846e3c3c69680210e4e00fa152c335054a0acc0e58cff0b06365a159c335046e0dd46cb89511a5a0c9c1594375846e05fc17681fb0e9e3fac7ff900b1e96429c01f8f7b083200941c9857b1b963a5c6e742a5866a08dc0bf83cb0396307467f801f007e1ba437581051eba1e5c7f7870b18723dec1518695054a3cec696835d81520484367810900aa031c2b0839908ba0dd41ae43cb866a08dc0bf83cb03961cec6e38f0f0416251a39dc3350542072c6968f7d1b8d0f2e1298f0f010210648238fcf20ea3ffc0fd803f05da) (ReplayFast.packedGroup 6 0x1f4a590c0510ffa1e8c1ff4b1f8506033c14f4af7807201ba3f7c7c90fdd2a1e1548da894bf063c2bc45838282160a52bc6990d59294e2e981b0948b09ac1a74a4189ba187a4f9c37f0ae127863d7847893070f34739494986660d223b2c7d10ec9251e28984d908b924e610a820d19ed24be67182111b71248e2ae8572923b115c23d45ed8aba07bc1e685ec8f631da43d8482188c2141a2c8c5910d05204e3fe87d10ae113c635d830b09e1204635d84f08fcb35c46cc811f1a011e1e23385068dcb1b9423d43938726206a3c1c62b08f11dee35488070ee71f3437086590ae51dbe0c181aa8eb30dec4c144f183de13c20c4c18903161a0a3aac68303160c0a3a7c41f1f951d1e1f883f70a1e1b6a3a1c43707591cf639e8c950382377a39ec1d303760744643439788ce0e5a39dc55d0aed1ce6300860507dd1cde2d481b08157029c0558cba8e6302ec08c472f8aca1a84341472b80fe18c2393c22f02fa08340fa472180fe27ca38bc43507591a5621786948e27050c7d380ea8e230bec100470f84460254035470d869604c4366470b86520a1417e470985d60d3a381ca0f062a26ea380c937062629aa37fc2a91a991bee2ad85728df31b0c2ad8f2c8def144c36646e78a26124236dc4670a05038e057811281bb038c00780dc8da7118424846cf89be185235ac6030d991a561b383a88ccf1f243ee438d80760e221c3c38700260e32332c7fd0dc618fa331c09700d518ae3d787fe8c3f1a6c77146158a1a118424945e98f521f342b8865f08f1178e23084968b4b1af4366459f84fe0a7a2c2c6a30981158613086508a9b117c24a445d88be124a22cc6890d99103e0b5834a880f143c1f2850087f714441cb43cb8f8215021cbc1110a050e4e3d5847a855b1a24156439184c20d3a1bac72b0d890dce06984968657118428043278cca1b32191c0d5053d0bd612d834e85e307fc2fd42ef902a09d47f982f485d3035415042cb84a60d22164c42b056f111c04042b38aba17b2156c6070d99093e17d8332843b3f347e741f7883e1e5a0f6c0930101075640480808397143c283405382be161402941a1814215320cac0a10fe1060625087fb1d8603b20bac233067a0c820b1c5630bf1056628b813e829f053c71883bf1c51053e1da83b91c5904860188068823b14c42338500820f02d408941058c1a105a07fc18104d503f605d827f0225012e04d804a81c3119c285852d0a0103260578129022502a611b817f20b902260898115017a140203ec56b0e25015e2cf85a50d05013e28c8ef0808f146c366402d86d60da4341402b84720bb44f0400d801a00ac02b808300e601c40238bf717f600b4646808b010a364467880e11ad636c46928bfb17ee06e402783450492384c1dd8e1d0c9e09b411180fd1d42046c0ba404f837205ec6928e0305320a9c0cc87410e8a1c2c3b781f70d6a0b82016c04700ae01c4039802b001a013c6c8802d010e33c45fb8083006202245fd80c8805b36446b58bf91a4a02a408e8db102f600b40fb82990e121c440828f5d0d9e1cf41c8810908ba06dc0bd8199033615840ca827706160a9c156866305e1013e7ca802b00ae011c0278cf1064e35ac0388073001a3494090807d068a36c407ec0a902f607dc38481051eba041c38b819880fb011c6b5804f19e2349402b80730056380c09082a700f9013e7ca800d0056015c0418047165635ac0398d25009e0d146d8817b1d6a046c0fb87091f063d7454381991a9e0a8c52f404f9c060a9c692804f1d6a046c03ecdb102f607dc0cc8f5d0e11013e692803117f62fdc02781330d9a088c6d882a100d60a643028882809f0cd480e8db104a60872023c057001a011c0458085009e358c03e8cda81c300dc0e540c992921b3203ec2491af20eec1da83b91b0235cc6be864f081a1554224404f80ae011c042808b00e6020c015800d009e338403e80c903da33fa064c17f05da07ec3a78fa52016093c66b8f3b0546070461c407d80fa33fc1a280c90366071418f8d0881933334054807d19fe0d1449c87090eb2046c0d08ce880fb0704164404f80ae011c04580ff010600ac006804f006e070403e81591776072a03ec04f00ae011c045802b02fe01cc03e80e11b2d01f60bf8f0f041607d43a78fa5201630e41518f3b029e204a027c057008e00ac006804f0382022c0bf8073010607b468b80a9004240941248da51b42162c7bd87e50e82082c36983531fc63672027c0470056070402b804700e6020c015804f01520b24010817f01fa00e46e38e3902c6082c03e811b0192068203ecc1b01fe01b4207807c81fb00840bf8dc702c6082c033806b023610340d08e3901931c241b986ce809f05fc0708d2c808f015c039802b001a011c63381d51ade032466d80871ac60d1407e804f1f2a344207ec1b303860c7c6c040c997422e940418031039607546b7803100e6020c68882b301923594688802d00e6020c0b1820b01f90ace6b2802d00620d1404081b702c6082c035843d04d907560ea8fc919b6021c6b18fa91aca085459241d580e634447e48cdb0e6e013e2f48d64808f015c015800d008e013c0ea82b318a6021c0f68c6e856700cc30a41d5809e075459b873f006e020c0e5c94901121b320acc345025e05ba064c083080d02261118a40809f05fc03880730112)) (q (ReplayFast.packedGroup 6 0x2baa564cac9099e2b4a575c4c715d51a36348868d14c1354e1948d5181e60b026a7ca270a46288a6a6ca150622268a6a5c09504d5351e08682029a83133c470428b85160a3400d4d3d911a0b3c4224a498d221a3c5244d379d9a42ba699c139027a024c0bb4d2d8b72295a694c6b9102a1ed473983cd1199349618783151395348622f84db092134762d985af1a2f10dc1d34d1185a2296a685c2d114b933861428ce097530ca438586a31751342635c8afe9a0f03040aa81389a07064c18a8ebc988f1ae46234d018d4230b267fc329069533e63488a6299ef0c3c18a89c699e31824364465d8cba0a6a677c60b1675258e0c9819112c519863b186610535338e18a89fc923f0c5448f4ce197520bf2180c3310601336e34f84e899af04b424b420384060c0a658c2db05a22232655c5c909ae15cc653ce810d51327e34386090a322cea648c7630f920a6c6488576871b1434230838c993b064c40d87c9192f0dec39d4c958d3e1a0a1c6c4910c2a0d841c64c9186e2030424b4c8d84c2078a641c19313b131e61be8c6f966a27864f087d298cf0c543ff4c6389a20df423c4c538d823a1a623c4570f0531161bf85e898270ca40d28c1298830b444d44c3f862a30fa602c37f180a1eb423c4bc78d6e2f1c40d4c3f83262ff2033c09300cd30f621383f298770b544df4c0b98161f4a4b4c19112d130de142870b06521a745c582c2986b1a741614c33865230c61308348985f1a841634c2d8e160ca45d44be980b62fa2614ced9069d309e34e8c1a984b098c0404ba997162ea2611c81b0f92307e2e48b3497471f245d18572983b19d43564c1b8baa1ab260cc68516753056142832905fd304e3508ba8982315745984c0f92022ae4606c2db1461302e3d78480980f0b4453147678ece1da43d786c50cb611fa574cc0709a22ba2603c4c5161530163d183fc98070dfc315c62b090130061bf8ed297ff0d9c21783f097fb1adc2ae895697f7109c2274bf98d3216da5b1c27508b62d8a5fbc68f0d222952228c4510d510dce28c838506e51f763ee87c916652fd60b587de97e70b6c4604bf185b62ad2525c2d114952fbe22a87ce97db094c1164beb890211e414c8b2a93ff0b544ff4be981be04f25f2c0170026037a5f1c44f014204ea5ddc309062e2502494cbbb12512f8623f8bdd8f5e1f4a25bc67d0ce212da5edc0a1089d2f66219863097af1fb431d4bd5814609ba5e9c6ad0d661a6c2714bd1818620f25e7c01b051a2f3623586828b0b11ac077858497970df42f488069793030c4174bc78f922cd25e2c2dd10a52b663098ad88b1b0e542c64bc386fa3b525e0c4c711c1254e0618952977f22cc1ca88b8977b057440b4bbb86120c5c49d46678cce15ca5dcc8070d512ede16882dd10852ed60c88ebc9597132c5654bb384b60d225d8c8db099a233a505c309062e24da43bca0b10ed0bbe18482ee85671adc15942ef8d760bba159c8150fb20aca5d7c6911401282e16a8a009253282c18689289273134c4434161811605823efc5170fbd00ae0a5802a83e307040f8492f927224ba5b6c08f1ec106060a88180869b08c41a64125861a04921e0cb6d07812d2e0a68b4a9647143c5914b398d0e2ce25d6c23920d1200604788009757106c7e8452b82a614aa282c5110a0901562868baa804f009c02a43978a220e5a313c0850c4d2e162c98b848a0b04442824bab82222e525d4c28505852e9e31f815504860d3a5d2c5d314ad2e8e2dc86ac97430dec2b84b9f855606624a1c67f0b651ce639c85fa8da30834368419982f606dc0cc47018e020c1c1868942928b0c1c1868944973b0dfc39d4b9b862e0c644d04b998a26124a48dc01f12352e5e2568ef689fb02f427e4121812204825cac4610a052e4e2b3801a97230d7c7444b8f913e2224168890880a701dc039811f042a00a40294b8d86060cca5c5c1830405246e042891a971302640244b87886213fc29b490d8c0a15a41f185f89217242c0c781911225242e48581931219099e04f816f02ee099c13785170e7d2e1633886690cee19f40ed8b83830e06aa5abc09b16ad2d4e2c58b529703147409f4b7f8a32125a5bec45708f1205e40b854496f7153c3664b799d860e72091c15121cd0156091808700a92dc628d845c818f009c04380c682c3058401f4b6f83de39da2dac5b507890ef61db83bd19390f061e08e550786395a1e0c3bf078239a25b6c3b507760ee472f4237846e3dea10fc1b9043d2dae65583b119450026004839c8e7f182c366402f805e1cfa5b4c6891d0d16d63ca880e8b6316d433885b0818f048c06343d386ae0f4a182c1930af1031e02a8305018d2d9614c857496c7156c2514b618ab615c25afc4c302aa150a5aec69d0d592d6e28886cc8f67036c15043cb965e0f2a251c6930f66128a5abc1df00910b9e0ec82e682eb05140ba4b5582f62d4e11f819a96a3037c06c851b09212d3e03f863489fb13f408c4b4d830e06a25a5c4f302152d260588011050203625a0c3610076006a59fc50f07ba047259ec6891d591f7e09d903902b10db621985f106da0fc23dbc7df0f6d2cee36086cc9673117c59bc6a30d052cd61be8b338aba15c2598c37b0b9215c2597c4d10b8e2cb61be85e89657197c23a857696530c645904b25827604e401b806a96470f9420b47a58f4a) (q (ReplayFast.packedGroup 6 0xf410983f3042e0a1460342178426085c48043f3807a084c13f888284270e043d1803d050a310461f86a704250e5e1f98d36870300f413f888886ef1a7c34182b38aca2e4a101c383092d00f647a890306ee085c01e820317522e3a101c2b317e61e8a01ec03d0566080c3d18bf310e60c541688c3f0b7a172c2e2838114aa2bbc609898a870334a464f890685670ddc444420384060acc5d4838104060acc2668d110f450e061bb82030566133443e42138aba084a159c03d07021e8c15983770f46080c01e838110fa279c57f8ae703261a3c27b82d10b7a296c6808afa8427064c65542038f3e080c10983770f460e5c16d845f0d461a1c3aa811115690e5e22f86a30d0e1d54088887c84071e7c3d1837704062fc443e420387fa044423383970a22080c2838531002200641f88be901011e7e01e83810f3e2fc43d1479f86ee00f41c08a2684271e8c1bb8213022235a2266c1110f6a080a1c0c46107f50dde191803c8567133446f403d8f460acc46e878b0fb61e7c40a8d0909a6046c2ae87dd0b9230fc5138a011a66115c3488807100a31bc36e87a906ee0e0401e47db8f161e8c46e82b30222305418182030f6a1f6c40aca6305a228c23edc3fb08a61f6c6ce47dd9882268a3edc111182a1e8c2dc85c50b961f6c3ee8a3505a229923eecb8b19191f6e4b982d112ed1f3e348889e85671e8c10b82b31a1223743c587db1846303a282ccb110ed0ace3d182b315721e2c60642b38f461f3c2698111060607ac28886b70f161f6c40d82b30f560f24283850508a6148468347db9a4a35323e7caaf0f160b6c51047b582220064288839708ce14c4283808110120fc23cfc3fd0f3d1e8e10b89088f3f1c2c1948b8b19c21a8c6a9421384260b6c4ff421394962842107c20f0dc220545fe87ed0fb218f410685ea841f083c3f687cd0fb6248c10985ea8ccf1f742f544f78d523a0449144c58f5235c2180c1930601085e10b88f487fb00546a343cd80c22e0213cc2791619085e10b8d09098a1e2c1e683fd1206157434d881b11da2e8c0c984f687fb28c43338a26842f085c1fe84c58f3e0f3410b8c370f46131428d8d091206157440d89690f6a116c3e747b593be1ed452a496993ce296c3dac19304e62e8c3398c90898b30dc68487b515fe2bc456e852309891ed640d855d12d21ed2262c6e10f8213142a0496991ba115c47387cf913e09cc34b87ce8f6b2b9c52d8acf04e61a5c5f747a38f3e0a441e682170d82044428883fb0ce61a04230846f04061e8c10d8d828f47044434285111676183c404808107ba141429087a316320f2c56e47a38d6e0a446c08b5f1dc51e7e3c588888eaf03ec09c43cb89a20f2a39dc7950fa513de34d86ad0d5e16e427b89da8ccf1a6c35786ad144216e427bc4571b390ff63c5869b186e1a140888511072e119c29885070eaa0a3407881d50d362ffc1f884bd0026136c6b743cd8f16222418a8872860325a44d14245898a300210dc51d19e1085e1fe83011a12085c5d8878b043609143d187fd0fa20f3427b8a3113f22c641668a6306f6309c18285cd132513de10b8bb10f160ff4180821b048a1e8c68487fd0fa20f3427b86671aca276a27bc3fd042e2ec43c58301043609143d18d090ffa1f441e68667138630121e6ca19158e27340c9873b0cce0df456142458602085c5d8878b07fa086c55c8a151a4a199c5098aae843713dc4668d090f4620543da821b13f2260c4ef421b9a121ff43e888150f6a1b143ab83cd14622c6457881930f3e0b3407d8a63050a309c181899303d6091410d43cd879a39cc51189c38326325a3d1c30f1a99199e34d851b09b6348435883710f450ff63c582170602199c1fe47a38b72368a333cd0915fe279c5138ac5062232721fecd0914222a9455989c3062a064c3fe87d10f462e741fe44f795522ac455a8ab9142a116c2918d2509ed085e28e86c119e22ec4483420f8aba18f410782170cce17aa5d8c8730602230468483110dc21fb42e38e7894a7078452981e88fd734f416682d9108517ae2ae85ea86031a14088851106021fac34d839708ce14c4283875507e209fc146801306c2358c69080de8fd70fec34084610fd50c06088868517621a6c2338755050a0c023aac6c10eaa080a5d8c1111b421a04101801108de1184288878b17610fee288811107f62b4e56985068fd71444088878b0fd5368e35b8ebb1665368608881cb07f60f7429c4cf7831e21023f7c7ef0c7d2f5e04c813e9043171c5978bd68fd71fac10143fd86f60ff439d83c9032626fc4e1851b02222082623c3cd07f9284e6d08a1309a20df467b8c469b4335944574d9d89a231e26cbc02d075d364e1bf8b7d1b232f742bc4d8d897612f421a85369b07004400a8d6e9b0304e409d8d7f806e037a6bec2d711191fd63fa854087e710c41f94d7988d21a0a6b8cd7108f535ce26588ce9ae3030414f4c05944213446024d6f81be358a3fac7c70fe935b637087ed174e205a6b5c0390279341e23d8d070a8535a619882fe8fd7004400a8bb084f71f5c3f542798c262c1a062c3791da900f623d827b04f200f40624c0588ae30141e68a309acb115c1e684d11809358e09c813d012601aa684c6b71a1134ce5d786a89763037c6994aeb91e6134446d4ad3886214e2564cac909a22ec2564cac909aa) (ReplayFast.packedGroup 6 0x152425485389c9706d465f4e49813a3aca720c40119910d361a68cb89c6f03dc07884a9001e333c1dc8e359d1a3122719c1b7197d37f631c8ab78492331254cc58b06a6108c1ce45959f7213022c8c5950b21298626a8dfc90230c2c13b88109407182c12b8226937738a41858311140526a655b8a99063a2982257c9cb13520c744dd44ad895a12bc0c349ff913e27fc4604e3183d206ba5e8cbd111b938be25a86829c5b218c41380c310b538ae2d487429c530c3c18a8309135536be3b7822a977b0c4c5de4cf18c4633c2643cc871b5e075c6384c87839a073c6434bd197a22222713c67f0be62e32590c37b1641389605d8112992b2944541831d155d0dd622f8c94824b0dd40924e1f8c1a3a1a627c6750cfe16b2626cc4d1c3e312c1068c4e9c3f084410a8c74928719d44a1456f997e15bc6644c898a72142c2834c738ff642d45a54c4d989a31cc10c8c888397005c23681130395329e6538b329c3b02540344d958b6e1e042fc41679b2a059a313d06d0c4d386e0d285d6933f16dc2ed496f92de063c4cf47a587fe1e942bc4e1982223052709c4d510f110162028097084e1132706c16b0aad380e0ff870a9bfb135c469440d881a0cda6fdc1b103c137de2ad881293cf279c47a4df58a3233ca6f9c6130c7537c612a822c80b3016411640478d0e011a6f6c5b7169a0ad43414de7894e1e026f0c0e303951b5e00886d698df31bc00d47ef839a07443f78578899b17042664cb38d9604ea048c6870d7e32ca018c0310121377e11082689bb72d7c1b08044983f307c26a8ca69bb3251c28984d91baf00ec2484dd584c606ac5f4c56317d1374e28d84969b9f188c0b14dc7854e371a6e5c82f10760b544154dc7847a067a6e0c429075936fe0d281e29b7317543594db38142155a4cac5cd0b8e26526c1c0231b0536c634386f69b5706f40014da9802a03626d2c3b9077634ea6d0c599035536760c482009b2b400401f4d83839200fa36ccf3d0db13606366840b065e028c2264d79920a24042e38da29ae3003c6b84d7385720d1a6b8c017071135be11782509a870a9c6a14d69813a01226b2c607139d354e0c181a89a9b02d40794d478066037a6a0c42f06ce0eba69ec00b216134de46088f502ba20f2699c4250a8134a621286209a4b278c0f04d218c16089a688c3e50395342e05680f48a5f14bc2138500983b307476545c58b8a1dee3bd86550ca6255a683c0d51dd1340635f85110d9133ee3408675097533ce35e86050d9133c62b185ae8c4b109c31285f88b6b16d43544ceb9cea078a670c09d0fe1062e1028201031617e25cac50d17290f3e30483ce996714343664cb18186120236ec2710db91b9637286a89957182c12d865085e3181c178434d85560d32358c69b0d612fa63018be8820b01940824b238c0a2c8a5f8c50b17e1043e288810e8da714343694ca9815a03ca001c7450dde00fc001819a9943095c0f446b189ba1ac264fc0a3069d3276141829e992f1aec18686e0992317ec74185b695d70f046508aeb1965323607784bd15fe12ea637ca2714c931063398675017d0246048806a987f05ac1c84a019402389c1a18d98981f1444607491b842a246a611c67f0ce20b122d3c5a70d0505660b58158981f04740404c0d82d20d3a603c46108ca0462602c03b01bd299e5338aba88d311a41b74c018d4635e20dccdd7196606e46fc4bff9afa21125f9c307132d2fc629686da97df1aec35b8a9c95171ae435d8a8a97d3188c2fd4be7823204ea5e6cbcd1bfa33ec10a8dc0979b2f34106821919e52f3667582111b6526262158538821f043c4c44b3788ce2cda5d8c0b501e12ea61b0801a97272e4c4444ba386160c244d14b9d84b608b25c9c2dd10b129be1848a6e9703096c104822683eb179c0fa4b5f97ce01125adc681053d2c6607982c6962b11043314aff886a0ea2552caa513f92bee2508b5894cf2a8418e8a6695e30b7c42c4aef85aa25da575c3b319512b1e087801a958b1afc5ad4a7986160c4453c4ab98d42289c3414ab586be296a559c4d71a812ac61638aab81721a0a552cb1b03de2a82532c6a31799298e10085fe94b70a04141801a944f0a1c51344a5894a1a0a525c467138528c64b48aea944f0a2400d48bf8856112a40ac815117d2856351846b05121a0a509c8df15d52846267889285b7230416d890894030ce419d8d9493ff0c7445649f989a235ca4f3c8ed13bf148c4734843917e1fae44e82d310ad1cf616a82df1085074e3f5873d03ae074c0e18c7c8fd71fac42042c38d3a0b0a4e7c5170d9102ce05880b30d050b0e14482c2820b147408249c38a2214024c9ca0105ae25ca015c17f0055262623785028b4b181c2d248b391ba131c4734815902a132445942db85b622224c1c5c7163925a626a886291bf135446e48cf899e1354467487789aa133c4e74815899e2aaa3eec4030d991f6e46d84c711c90b4644482d1113d1ede07884bc8f6b145c36647a393e2064c516479f882a04f227bc4f7110d1d5633a8ee28b970d7c1d545bd8b7e2c522c6c455131113ee1c0803c89ef064c4fe44cd8c26163215bc43f056d110e57a8ae3163a11541be85c718dd0ff603f853a87e71154573420f8b76184c1074381888610ec04042178a36124a109c7b709f500f61c087a3042600f41428d0a8427)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1b7c38d419d810235bc040808316862d1c05c80b7002a06c42d38cd5084606a40d980b5197600240ce823980463c4a0cec0810307050459b400984c608e466a80151d0200240d88629010216646698183199601ce04e835a801308e466a81831996098c74080a5168e2d0c1518289001215ec2d086290b4e299405c846f197214ec6688181199a17d41ac8cc280130a24151823919aa060c66582631d0201ec0398015168e2d0c0d581b30ade331411782331986331c2f982b905761a0c65c80bd197608ec6248cbf00120674667423b903a008e0118cbe8473060c66582631d0200543088241047608d46638cc3198a08e430d86a7035607660ec82e08d4f058c0d286030c0e377c19482008c37332c0d881a91d5e0b860ed8e95189108e611a8cc51d0200543b082630476330c2fb8235198a090466386110306332c7408073002a2d1c5a182a305120ae415d8683197211bc05e8cbb047216b41708b5718910b861da8e8b199108e60d581b303b232fc62480231039060e1318e81168e2d0c0c18ccd05c233541208239198d0b8600b80150e6e16a42f88289156d08e60c18ccd085e02047408015046a331411c81a904be0cc211cc183199a10bc131823b198617dc00b8b4716860a24353418384c63a0403b8073014a00541e4861b05460a2411c8cc705722aac65c818319aa08ec11a8cc3198a08043038cbf0bf2058c5c281ab05c206cc62480231e65060e65c80170b52170c2358183017d08e614482631d02005c5a38b43048208e466a8cc30b5217cc55bca650b852aae30d8e8105720a2400b83590852330c17d80bf08d60e9a30dce81002a1cdc66a8235156d098e740801504c6335411a8cc50c361d860d4856f83b615bc669472399a22d2c666461b9d02098c66a823b19863bfc1208cc705f632ec00b800f05160b9405282a3057232e405f846f0c36332c5cb8ecd19a233345a587231f4a243a30dc017001e3a041318cd50476330c77f828b0482331c17d82b9017e11bc30d87611999186e00b800f1d02098c66a823b19863bfc1458241198e0bec15c80bf08d611bc65c82a3197608d466280a50c360bac668461b89e612840c0861b15c9098e21682628c5f0a2405a82b905fd098e7408015010231cc1048cc3045e33142778c49155618bc13181aa98e73a0400b800f168e2d0c1458c730c6a169e2d085a698e7005c1728e81014a02e423780bd08d632e41fb8cbb199a18d42bd85a9199631cc75cc53b19a13a46748846f0a753a06660823f847e33542168e808e8f10cc2f887469d6b108c759c24919953abe0ef81d90b6105e6661817903eb08ec0fa4ead813a02020cdc3d1197a32e40a1819a9d2f191c2274e87831208226f3c08f011a32f41e88c4896f308bc1068b6c8e3708d438d4b5399923a646654321811a0ce411990a30642082c1068cc305ca3a0a3b8c513092d1c762118425083e332c6688de719991c6e31c82508d4f29941d345c3886e0eba2b7c5b90492332c170835b877631221acc22f0476331466a82e781464092170c09b03b2010466980350add073e0e68cbe833b073c1e88cbd02860b846608e9702f62d4c0cc819d19aa08c42168e8719890b861e88cbd02862d1417381d903ba3314669834319c2334425080eb0e361c743b8879105c60b843538293052a170c1ce835b06b10b9e04e83d1197a050c780804119c233240088cd106a606ac250857b16f1073e1e88cbd028606cc0e781b7038e334c6608cc50096026c173804119920edc151801106a606ac2bd8ce119a212845bccb7901d53a5e3a28ec101d6126c2508cd10a9226223a9c2a91971002624f800887a31d4c1e8856f19a50f4674b83d119953aae00980429d2f10a474b43d187a2409c66a4e97813202020a2c143028a375665c82b9198d35be04e8c48955716a474b4975816e2aaa3c7c0f1197107ce117820d214625d40f94585893612843c74183968e2d0c00a80bb03061a0c532869f0361060e0528017002a126c5a38b430b4206ac0d881b30546060c66180e90e361b7c1ae85851d661c945a780830c6e37546628d6f166f028465e4183856a060c17d82090be62cdc53281189d3b3e0c74e82a305723a9e0758cb89d3b252c73a8e979996166474ac3bb19a53a462fa8b9f991214ea27ec2fb09fa0ccc5a38b43056a0aec01686830b462bfa0cdc49b047e066c5cf8cbe83371d1476082ab01d5001e003819a8e43167439083a89d0f15ec2c086330c8a334a742c3b90a92333a740c231150a331273fc1d103ae33145c28cd29cf3360c65f4d6f868635ba73bcba509d136861178231046a330c6608cd5030607746d04e49868605923c7c0f9197100260e38008876f1084038cce119a100260048cc100e20ee462440718762332478081dd076e334a004c231055600240cc8cd50e8a3d7476086e901d203ac000807102a200fc6688e4918910f463c783d11989002611a84231c96162c155819f0e8a1d247608791001203a23c7c1df17110f4604c8f0519920f4465f81b51982077402441b5836a2a642c5878f1e422d522a5cb5719890f4624d83d10a9632e21e8c4a107a239ce2158cd08a9703cc0078e8c87a3126c04c849f0942333c66887530a960f4429984e30a36178a1d9c3b3199139a638390b10256002c1ec4e57828e050c6688cb90856) (ReplayFast.packedGroup 6 0x2e405b80a5002e2d1c5a18c43217e0a8c661833305ca042c27683f70bc217dc30e86831bfa12d4669859b075d052e0818ccd00ae3354084808f0102020c0ce8cc1016a32ec05c8009002e162c21180a1197a050482382370f7e0d742f086208207015c66a841f011e0204041802b198e02d465d80b7001202940818ccb029603bc768833319a20b940a68f4d1695052e0818ccb00ae335420f83c90212023c04080830056331c0ce8cc1016a32ec05c8009014a005c1d7857b037e2e7c668410380ae33540ce8cc10b16060a02bc109011e0204041802b198e067466080b5197602e405b8009002e2d1c5a182670bc20afc666805702960cec34185f31c4e330c15180ef02fe30e43a0900b1fd62f7c7e781fb0206056a0a5c08f00ae18cc31b8b43168e02d405b80b90056331c13382bf199a042404080831976002405282bd02960ccc19882e5066a3b6466282510eb63d645a58cd109663a4202bcb43168e02d405b80b90056331c13382bf199a15ec02b818319950afe2f885f502961a0a133c08f010202e405b8017168e2d0c31a86310af6015c6658183199a11141f841838212023c04080830056331c0ce8cc1016a32ec00480a5083606fc6688183046f310c1518e36837f053462186d505463e1419982e51695056e2f0856307b2170c1ab8cca8213023c0ce8cc11c963314277810882970af45c6408f833a3304719808e82130704624408f811e0424661841900fe067466080b51976002421490250856332c66a8cd10b163f4a047c02b198e067405a80b9205a10a42158427199614240478c49011a022c6628cbd068a3ecc095c3b9199d023e65d8427199a10ac66884f3085233541e88cbd011e33140958b570b6104ae66084291812332a084c0b519760d6421380b51976002420c86d51f0a029400a8ccd021208241728b4b1ce50426666841900121c1c09585e1021213cc73941098832005c00783d907ae0d541fc8389199100ae05a8cbb016e002405280150636052c084902d057e3e140158419086e10e4219870719963344666812b09e62d2c1ab82ed02b60f62015c2bf1f0a042481680b51976052c18d819d198202e405b8009002a2d1c5a1802b0af6015c2c88ccb19a606fc11b8cc304ce0ce42f085f519a2333421084f31cd108de0a58009014a005c0bf82ed217e08dc085841b0e8213b46668feb07ee17840fd41bf837e071466284ef18910ce613385f30bea1a0c34f8c89088d00ae04082bf1f0a042481680b51976052c18d819d198202e405b80a5002e005419d836d005633341ad82671d6e330c27690f88057005c084836d0672332c81680b5197600240a5819d198202dc05c808106761c1c09583570c6a2d1c5a185e107b213b422386830be600aa223c4b30a750db6084902d016a32ec004814b033a330400b80b70172020419d870702560afc7c2831b014a00545a38b4319a20db466684f316960bb466182670be6178434183d906ae332c25a85c286db32ec1ad835d87ee0fc4287850286b717842fa802b8056330a19dcb4716860cec6688421083a332c66685c30e8e38ba19dcb4716860ce4665833b0836333219dc633088a111c1b68683096614e219cc4b10b850afe00b80b70172042405a8cbb029600240ce8cc1205a1b5420c8081067233443af87450636005405082eb013a32f46628c49067a06f41288637057e332c20d8ccd0c6615ec11b8cc30bea099a15fcb4716860afa19ccb471686108466582bf80ae0d72084c0b51976052c18d819d198202dc00480a5002a335415f8083010210a4215842719963344666858b09e604243f1879b1a522eac0adc5e104ce330a084c42b19a2109c66684f300ea3e143de81090a4e046c29e815b1d8a32f215fccd5057e067466080b5197600240a58339208e3c841538199197d0ce605b80b5084a108c20f8cd1199633347688d40857f0afc34f86a101ed0afe2bd8cd5016a32ec0a5831b033a330405c80b7001200545a38b430d06158c1338cc302fe0bb415f8bad05c242fc0c78cbe85c302dc05a8017084a108c6688ccb1da23a2215fc009014a1d447f58f851e96042c211841f09da332c7668ccc84cf0bfc104419d816a32ec05c80b700122d1c5a1819d05460afc15c8683198e052c1708ccb06b606942d3856319aa18bc77f842319860bb424e9047053a244419a8339067633141338cbc893b3bfc661800f0106020402084271892333473f85e712f90d6e1708ccb033a03bc05a8cbb01720d6c0418081084e10ac666850919a213cc6158ae686b702d465d819d05460ae466382e1199600540d5835b19aa03bc813842d197a020419d80a31ae62efa1adc1b30296002400a8423208e1b5414e86df1f0a1ef41ad80810142028c65e8cc516da0cec0ba820b12220b941008cc286b7108c0a58009014a2d14213842b199a334427981090a560c94293849d17790b8605a8cbb033a02dc05c8b4716860afc34180ef002e168c6a083af199a10d4668850909e623b20cec0b9016e00545a38b430362067466582638b4616ac341419d96862d1c05c80b7002a06c42d381a9016a32ec004819d04763124170826306b3053473942e1811a33140ed8e9484c72d0c5a385a70476312466a8423036608e211dccd508460e3c0d983d11d5e077465e8cc519a605041a1808f208e)) (q (ReplayFast.packedGroup 6 0xd5c02b839d0f121e347f58ec12106050415180e700e63a9a0a0c1a91aa605e2039c0e700e60ae41208cc680af128402b410b84162d1c5aa817b0e823fac2ef81f50d920884661410399a606cc0ed8cbf198201ec66a8b550e921e44175842719a233343fd874f00af015c65c40a580e2029466081031996162c084c07b19a9040e0388cd30af6193c2148dc1089e29042eb40a58af601c466981db0b0d01c60208c4907763aca020c09d15fa332c0208cd30efe0eca020c54b0b7201ec66a807119720f4465e8ce119a2109465f81431bce3684081804103ba33041558f1f033101062dc807b19aa01c404e804100263a2439080a4820736846f385b900f633540388cb907a232f46708cd1084a050c6658e8d0942004401a821d19922a641a98cc1073a07742bd8713054606b2038c5b901d2126c03d8cbf19aa01c466784ab16ae35a43bf8ccb198a077466481b5198101c62dc807b19aa03a46708cd1084a01c424d83d1197a14fc5ab8cc501f61cb43dd852881f7379c724407187a232f40a3807081d3002407940e782a2054c6ea40bf998633140748cc701ce33140748cc7067a05140aa8de700120d1c45082ed1976044c08d815f0e6a1b7c05f40e9845e05141518de7057232e47df83431cf2106415186e90dde3e0c39980eb02ca126c29e85250a723342073c2a31bce0b940ba877d1ffe39e205fcb79197d02f61dc83bf16a502960cd8cc080f701ec6628cd30c8610b481280a1013a31240528cc1017a08c46f382a3043e32fa05eccc5197a312466080bd1972002407840bd85561f9a052c5990c65023e1a68c4880f7334c321842d168e2d0c051807b16ae165c6248ccb011e0ed46c08cc8811f113428a844e80f7334c216857e80eb0a8c0398cc10382067a039c2a30c9e076c15c8bd5198e0cd4192405780120ac2015c3451dbd008e1758cc5197a31240118cc108322d1c5a1802b0a72408c02b8b87199a106c66585a9094e12b40d881ab0c66333c30a8c271425015e20c8539093601d405587e91d821bbc73c402b9892152416487250b5216646d28cca804701d403c807b03e1002600b8057199601cc65d80090832108420d8cd1199a13fc1f78381170d00260478cd113ba00ac65c808f19a200240a18195197900260158cb900123304155802b01d232e2004c08f19a227740158cb90012029400a8195085632f40408143013a31240118b72811f015c6658015017e330404782a3035202f46f381d91989023e05f8cc1005632e40a880571996128400480a51ff2015c66580151bce40b40478cc519aa15f42bd8cd303b606aa05fc10900ae332c05f8cd50b1600ac65c815109420024052808f1ff102fe81680bd805632e40a880571996128400480a512f5002e2c5800a816f087469e839c80171c1c3c8839d00160d4c8588cc9036606f47808c4880e702dc05e8cd500e633040158cb90292002481680bf09de07c462440bf817a10b466a40b7805632e40398cc1055633140398cc100ae332c0158cb9016e10641db8081014231243f38cbc816f33146f380b6817b015c66580731982162c0158cb9017a0aac04740bd805632e40398cc10556015c6658423016d023e02b8ccb005632e40528083010210ac2138cd103023332039c057199600ac65c80a5002a01cc04780831bce3314040902505d606c40d5842719aa334415181db199a334c2be8180811f00ac65c8149001203ec039808f0daa3b0402b8ccb014a00540d882a305123fe47c380bf0936127c668846f199e10ac2a48532811f015c665802b002a10642108cd10362020414480bf08de11ac1fe407381f6015c665802b002a023c03981a905460a2405f846f08d602dc20c84211d7102de0158cb9029203a2039c0b7198a03ec047802b1972052402b8ccb001201cc66a823b084631243cb80b9997e1ba46c1407380ae332c2cc842d00e6334a05bc0fb011e015c665802b1972002405182eb0102334420c8afa811f15ec02b8ccb005632e405280150106379c8168081198a023c215842703b606a46688ccd05460602039c0730101023e6208c4f0b5a19f405f40578172015c05b8cc680af00ac65c805716862d1c08180e7198202f465d814900123e7482387bf1e963d642ce8cd30b5233542d585a30af602e415180a5002e003c00a8dfd06660b941458bcf04c611bc085861d011e1784766853b0e4502f605d80bd04c5042601582ab1971039e0158cb9055602e202bc05718921064756405780ae040c05c82a3002a06cc0d48cc1038a06f46698cc50b2e3ad466a405780ea01e420c81030af600ac65c8009014a005c1d3849b01ce3b040018cc10b52167466a8cd30e3a015a081c0b9054600ac65c8015036203b61558cc0817310a405c40e9814a00247cd40b9801e38d41248cc5002e0e9c235849b075200ac65c80a50172129c668815101da3b046f3857b005632e40048b47168636ac66082630b5202ec66a8cbb084a2d6205cc249198a379c00b83a90af60e9c0048ccf01723b046d58cc10b3a0f0c66940b9805632e4052849b01d102de0158752811f10d42178cd109e6333202bc3c3199d00ae0478081166e015c66a82e1016a32ec0a0808f0296332c00b9105033a330405a8cbb0012023c0408083208e1efc36a8f850296332c0818ccd00ae3354084802b198e) (ReplayFast.packedGroup 6 0x20ec0618886863b0c7449843259c4a3b740894321917a215416c8884818f029c063431f8b260b1a18dc1db1dfe0892180c4810f62056a176c7b10535041e25481070db50b2633a866d05910b9618b830d140d0b8633a82c98cf61a0474342bf8226141a15ec687079d07c60a481f0816b0a2405a42bb8d0e0dd20e5c3e103950ac6285852e853b180c312428b88360f4a0e4c513039105f6051817c82071af4081408f8d3e023a13bc20b1375080e28c820284cf1af46b2425184b63482122c60b173904be286832a81db04bc07642418c06373a11fc45f1bb108f604b840c8477182c5c0423985122ac211bc60314c5083e35b820e84670a44180422f919e1f6a10fc73d0fd5087604983368433036406e803b0da5084640d8eed0f92195459841fb8f9a2cc432c86e083ef1cec73841f58ab609142dd8bdd13e507ce305804683e307c401e41978b9a1a5c1ca855b032e163a0f8c60d18a5076612f8c0c839f069c0c641c989be124a0e2c19b1785070e22b891d09f203043ab41bf80f20e220dec5171c1906d63068b3a833b0e1c698419b97ba15c20ccc6991dc5060e6d9844c830315cc3b2815a82ff2c5c58e8613163505f62168e9682f7303c1f5808082f30f946f0846f01b600ec01b8b2282eb18cc2fc416593f22f0446941618a3212420a0c48d0281057e25e80ad0f6d056e13a83090535054e3608057850a0ca402b8c1482a32e0c163414d8eaa3b2a0a5c4df0d6505263028c5281cf1aec13b87f8817f039c05f41458d6e19920a1c14312320c1c48b414386220c2c499414180762f941c5402d805a0e9a09ac011002a036a095c14302c104961be87588217174c5ae4109906a235406188808207181c36440918c16024207dc30d024903b604980eb806e01a2074c02d0755039e0e18c8681cb172405e40bf990e07040db8c7a817b171c2de40b98032080205bc6091cf902d61948c15016a0b12055c6bd0d6902961c28b7e811f15941d185ac80f718341164079802e004c06c407788620202002c00519fa33b41068cf480eb148c57940738ce61a0416240718ac6175a02bc6850d3a2d747738c35058a0d245c284a51a9901060ed8348807f028c754402586e2329a011c253069d002e1f283988013006c73d83831ba5001e76582a1016200dc09a80690a32036a002c0051bfe08546e14005843208446db40038c0a058a000c0411892000402b8cc5046a000c66a8ccb077601ea001c0010466331c1178cc3046a33541188cc100ee0014041807f008231245a38b430b52252c15a82bb1b2e126c73c8e9d0dd10006002810b014200940058ccd197a01cc66580031972002466080010dd23e0c7ae87810d2a126c2bd80070fd1002e0018cb90082107c20e8022800332f40048cc1000632e40208c4900ae0014662802500e6332c041803f001600046648e99172215ec24d8dab1d821fa2004ccbf0082312402b8cc5001200140418d830dd21bc480186df00ea330c3688071198d01d637886df00ae3314004802500e6332c00280831cea252c2ce8cd519a618e438d8801066a0cc46634009804a0a8c0048cc1000632e40028041189202840518cbd0fce3312004c2a300e6332c03c8003197200140418041189232fc05080a3197a33140e48d8300123ef405f86e901561b7c7c180eb09361f8466980751c56335203ac005014633140508cbd00e6332c31c84251002334427e8cc680e7000c65c80050082108c21080a1004733540118cd080af028c00240258216009402b407182fa07ca02bc0050106010411c8c48804b00140018cb902862cda005c041189200940028083008200fc624400981ca3cc46c14003800a028c074800b199612ac6678cc5001233041188041189206f4002808300ae02f4399857b0005015e074800b199612c466884ab199e331400280a1197a051c29f80fa801701046248cc500123304074849b00163344254812a801708c40208c49037a0014210800b028e2cda005c005010601d405b4009998a00140418041189202e46628779001203c415c8cc7197e010462482a3000a0c840a28b36800b001457e8cca800b0024002807900150016004800505461e3c002807101d900160388cc100ea01046248057037a08c40cf8f5d0dd21d243c880731bce0ee46678009007e001472b839d197a126c0798cb902a2065466840738012002e03982b1001501d62c5808e8017002c20d8421199a01d4668400b80ae01c46608231008231240de8de7016e002c047c581021101d6215804118920ed47428e41089501ce02b80711982010404740719e82333457e8ccb00e21fc4668407180ae01046248009077601ec66a8071046a379c0208c4903ee02e2038c0e702a21e3a02bccc50492020466580a500e2334c0818073063e02940388057198201046248141197a022c20c8cd3001201ec1758427047e33546688ccd028e3f3c8238fcd20160a743a787fb0b0a01d465c4141866a01046248345198e070411e82a71b8e1d1484182eb19a2054c192405782821b2c03880a5020636bc0388cd30b3233540a0820b014a040c20c82eb084e334402b8ccc828301c405281032102334a039c0411892073c039410b8082073c6244073999601c405281030832334c03d864f05d6109c66a826b19a23334105864f00ae33040858cbe80af))) (q (q (ReplayFast.packedGroup 6 0x2ab2027c78b0682013c1d4806317ee1de42e4838f0a7e2aa418382d514750e3e557830705aa28f2027c2e906822fdc3c587790b920ffc0278c1f0e01013e3c581e5009e0e3a1ffc3ff117507962e881e4871f1de43c5838f099e251445243ff86260c1c49d438f8b920d045fb87790d52201c3e6878b127a1fa4765838f0fce2a9a1c7c67f0cea1724354880d0dc6201c3d0837b0c7616d41ff8611071e01342db831b189d1fa66088aa90fcf0c4c18389348fc7183402e8df08fb30a8412987e10fb60e1c3ec86f28fc300dc019831b03c11f6e12982a105d2035c3e7831b1ea201a23cdc69f0cfe1e6c52d40638c1a0a84765828104561bcc03190668457082411547058e0a3bfc3e7404f8c1a3b2c33d804e8fb33b2c33f86810e8e1f3c2e8831b0b3a10141b747cf9d9607844f182c904491efe1be837b11850796305825703ca1ef64f1822c8de31bc411242e183d20b8409082248f770c8c101874687531a941d447138ace1c4a3bcc3410ef11e6e1d185b68ef31e6c3bc87a5899e239a3cdc79b0f761e2c5f785c911be1e923ddc69f09b2117c4a3823f0dce1ec63d8815e86ef376c3448ab506ed1ec655a8eca8f4b3bb432b869119f231e4528479b8f361a9450987798b921de435b89028f371e5c3cd87538d8209fc15d85650ace1d4a3cdc5c917de1de23cbc4d711e91e462fb82a08f1f0e8c3a4478d850217dc0528a5a8f13388452c8df88efb0b5445d47798f9e3bb23b2cbf71dd90ea640a82d507511d8640d87c90dc2201c35486550d2222444f9888e8ebf1a04765475b84a607a23acc6a510ee0c4440a4757807a1c22399c60d0e651d5656e8a83155e2dbc4ed47338d12094c3c58ecb05c2089a22dcaf308b62c02336c73312260c2c49041e59e3a0792223c66d088d1b5636a8311060e26ca3a9c5f70b3d1d4613081e887a30f443a7c0e3053d1c0e5d18702821f119c08790ae8e931a0414187b68e8f3b2c15080d114b51d1603f816906663b6a3a0c74106220c1c4d2474194720c2c4d3473b85aa230213bce2904ee2fcc4cc47358e7a2ffa292c2810a491cce18c830d132d1cb61bf8cb08e4b280c12b8cea8e47251c03c861a8e431834027471d95de211238dca5b0e2717dc14f470f928e186c1d1815e8e131c241838311136d1c264e4830b14ed0bb618b82ec8e0f0c6418a89208de3278c0f446638cc632ca059c0b301b5054633f81508ddf094c58942eb85d6155a372c6bb15051b7e3518c8c8db7409c655443d888a10f404046d5938a0c2c53946258a161b320a1c1430c4a0c3418c89aa8da3353416045fd801e01aa039c0731705062e0c585fc8d2f1a5c18a830912c11ad6230850d057e02bc28346a797d2188c6788cab1d051a5e4b5830b12bd1a5611989728ccf1a1c35f84610d05199601984968ca31a1c73d8ab88c730b1c13e80f3015a0a7a317c4cf109517de06b85f685e30a1417882fe8c4b0c4c0a1461b847e186a310cdd70925187636586508c370e2419d45ff9a9a04e208bc0af022d0d5e35e83568bef033c00d45f584be0d1a23dc23916310bb622a80c305da11ea2f9c16d0be3097c1a745ed8d7e02da2f5c6230ac1178e1998c308b87136419d45bd81aa0c8c5cc45b38c122da22d8c2531a4a2fb22d7c16b0e1206f22d4c5151679169e31480808963122c14f42138312081a080c10108b6084a0f9c1f30d0e146c25845a386e203042a64213842617b22d0c25f0101166e3e587d90bd51646365822c8b1f029400d458784aa02020b7c07f02dd161601c870e8b0301f4300457f823204f22bec1e703f2078a2b9ce1b03d1149609a829e80db025403644fb96660dc429242f19a9a0b120dac07d05e105260da814909f515be2718ee68ad71a240554181832606022afc2e71625152e30686c8805b1a2413e802c8a7f31145dc452b8d0a02da294c5631921149e28e8cf284571834032822a8a4b041403d80a317f5147e12982a103d214267ca834e801718141f2800b0bfa158c39244ff8a1e181459d44fd8a1e186227cc97501e513ce2cf8332899b157c26643c98792350c6a244ef868a0b0225ec6530cb61b9225ac51508b1039e22a80e689670ccc1a544b1815600f2256c60908b112ae0f78666838b0df42ad81c48953147c36644a78d022e62252c50d0bc510be06a842e80f7019403d44a381aa2d6c6e944a1837631d224fc60b08b112762ad85bb0ae1126e01d8d6a89330dec3d2446f8b9a16fc4c8444b82fe394a223c67f0cea19ec3408b4d0b6510ce6ce85fe885f146c24c442592c625ba211cd4f1455108604c834e883b17244ca440d9cf6125a1fbcc0118dd0fc6237846d00350cde209833687df28a40ad8a9287b30c34184892a87af1aec55043d384f22c221e8c2f91c490f3e1be8abc863b0c744a043c985562a1a1e1ce631c22179c72d43bb8612245a1dbc23312e60ece0c7819113450ebe41c80c311090ea6448889d0992224a1cec5bb16390e16051844e86471a0419143758cea19fc2d7436d8b7e156c5d0435d8996116c29184a2831b15ac0c6435b90fe134443c43598d721aec5044357944e006c2b58b38842317241084355877e0ec462d42d785ae26021a9ca0f1282030c541431d863a25321a6c0851efd0ce67498338867b2344061887c8677117c373433988be3a6c373432b91b6) (ReplayFast.packedGroup 6 0x21223acc5df02db14941a081bb029a3074765878b09c619fc2ec83a70aa205b408185a70eb21e043c4c2010c011d660d48bf8874f1e2c1a084b280fb01f42fd41bb874e06ec3ac83911f2a0a823acc68f037714941a083a70376178e13081e90ba237ea0ddc78b074e06ec60e822f09ce149411d8207068206a460e833505221d6405f86310b92215a0ddc78b0f4e053411787d90a4a081c3c483410eb20a8478785e3179a06a40dd883e8bc70d041a285e30f191e9e3d387888fc300ec05947db80760e2a3ecc3a70f9f09445d982031d951eee21f80808f671a243d8cea110451e9e2aa84e28f1b1bfc44f4789874e1df6327834e8ef3367c6bb8d050b06328a0e0c4410c9a2dec35f8c3d005d06ee3bc81bb0382324a3bccc8503a23772389c77919091bfe37f82ab054e355237fc6ff1bc506e60d481b8874f240c34483a71d960a8433d84b58cea19fc01980b28887370457543a7874e110c35284e7045e1d2c3898387081612d2389c71308861a9411784e715d63a2400b80130f650e9e22186a5045e1724273871306ee2bac0e5859f1d12036e00b801301b5072e57584491d120e9c0e589e71cdd1de66f483b51bdd1c4e02784428e0b2dec378c3810c1d0f0e38283c3076a1bc2027c6a50bae013c2ef46319ac237e4155878886eb0dd44a183a10c61110e38984428eb30d041884443845e110a3a9c42907091d3e1738e890b6d1d0604f826a8e7b07440e681c11b4d1cce52387328043008439dc78b06820cca389c341029a1c4c27147338aaa0d3a010c5550695007e010801f00011cbe645821518ed1c4e3c5870f8aaa12ca383c03b05411c166578c8f0bce32da380c3c116d51bc67368e650bce385a36ec04301ae0a82361c48d01f70e0c07d46c191e6132c47246938ebe0584348c38306763b2a347d02105411a361a78ec50a65195e03f8ec51489178e0d48ecb16920a8203ac075161916f633f836e8b6b19fc2b287128a9b2a5c4f745418fae1e9a29fc37d18162cd20f7c1ef13b114ce1c2851f97b60d3a03ac075160114163fa863e89fb27442558a7c874f10d41d381cb0a6513ee5748acb15a1134e1be8d911785133607385de898b3b145ed437786ee0a82189cbef102e2c2a16ac7fd0fa20df42b8865f0f050ace605849c84bb1cbc1598ab8843f18ec2a285410c7e34cc11a81471e51083607e874e80b3097402c808082bb083416a40fb86760a7a012c02511321df4012c0250e7603ec26a889081f71cec446802509861724262821f10560c4c28280fb099a170a07dc82b0626225c0ae8da306e21b4c2a6878b112a030407d888a899b0dc46d144c58e762844012421f89921412012c025043e1cf4446421f804a087a237c3a308c713ac3db43078cea13ac3a442d7979222c210fc6a5043e0b5a012c73b1132141401286b70e7617243468a4d0f16222c1838eec87ff2b541b68abe875f0ebc46c43a98d3e117c26c870e84af182c12b8227045a39d4692438f8c16095c11686870a2636c4677832d1e4a011219dc6810f1907ce36081f2829314740a443238d7e13f217bc5c908dd0b86185870684070bdc164416788c6080a07dc6bb01f5022e045816683af075c3f742d5811a428a0f2c6930999013e1a0804f0986079401287790f160b544b48a6106320c2c2d784d5126d0b5602784c305aa1e5c3af8947047e0c8c19d42d5804a013c26181e50ef21e2c16a85af1565013e3c581e505c21de42e4838f009e218c18588a2871f21b418588a885c30b843c581e5004a341c06a87bb053e19ec2f1860f008d0dde01d86f286471a7c3d843119a16327407a42e18ef207943c582d585aa0c64185882c85ab209c186885e83cb009412981e500f61e2c3ec851e83cb1e2c12982a103ca1f8407386f283cb1e2c1298ecb0d121ccc17040e78f16094c38287cf0fb63bfc378404f983e195c63c40258ef21a9402781e501ce009426182d502860c8c518827d06220c2c2698a70864703545b842d58ea62982012c3410ef2079407382d5007a1d04348877903ca039c16a803d0b9218e40128c1f04f9009668380d506461d046e9869100490b560f287790682131213ec27d137e0c2c535427d86220c1c4d641e58d4a039c1c78a1305aa0e3c13e80e70f160d043bc85c903ca0ddc2e487cd165a0ea460884fb15450e3e174827c81cf1e2c027877901ce0e3c1ff84d5060e22c21ffc4d511450e3e027878b01ce0b542e4877906820ddc596838e86ef201c354869114990b563bc878b06820c1c16a888a84fb1de43c584ce81cf0d0434f894708be2c7c06b84d902be0cb419d83a506ed013e3bc85c9009e0ffc0a1863904fa039c261875909930354191821687ff0ffc027803d0ef216f4262c5b50a7d0ffe3bc85c9009e1e2c0a1863904fa1324073427d8d4209f40d28ee9058e032c07940e787fe1aa440288070e82050c3618ca70aba0dc4251868f01ce0c2c53584c514d9039e61d89c101ce26aa347c14307fe329c1b884a30aba1aa440288070e821b0c1888307187626bc262c4550dba131231cc639138e0c2c53a463986220c1c4da45bd84fe1a840d286388b6b0c4418982d5122914fe4a683191395132635284c3099e16f440a83071146132445244cf899e2284186882e899f0c4c183882c87ff1a3c3488a49060e28fa1d4ca7f060e)) (q (ReplayFast.packedGroup 6 0x3b2c05f828103510ef61998ec5069500be01780070d361934356402f868213341328171099a0994344802f000e0d2c199859f1e760ef424584ea877b290c45f84be872f3cec64e80f086eb155c051832f0856113209bc731026d0c461cb801707e90bde1be88d8849304943bc423b80fe09aa017c32f089100b657583c1077a1c02003c2a1005a001c0688f95204217c4021402d800e00b4017823b0702138a11dc6c3094500be1a08007005e072e207878b066500b60a6802d000e072c2d781bb0e96089a07dc0d501f5089e2058b68839700b400384c9070d016e02d844e809f112400b83e1080a0f6c08c8be2805b001c2d7802d000e10bc117804f15d607062148532809f001c0e0842f045e1d2c5b48605005a013c48441c1800e00b4017816b037a10ac64f844c805f1124016c02d000e07040e587071dc20ba4271838707162c4c10d801906c200bc1a081b08397001c27384e90d86146c06a815900721b5c34480ab0b3e08ec58a41c1805a001c0e08ee30cde19d410d829f01aa0e1a0e0c00703821324016822f070e1d2c25641c1805a001c28d851d070d00b60168689039602ac00382271dc2128c2718c3f16260d040d781c0844f001c25184e6805b001c11386b3094608bc3a582f70492370421486a10059092617b81cb000e089c35984a3045e1d2c22c86890b5e182401080ab007a092217bc227000e1acc251822f15d509263a28a42844f072c00384a30b5e05943a586891339072e003851b0a2e138c003851b0a2e059411382a102622bac1a786470395089e00382a102621df20e5c2490c3905b6311852880e31804307400782da001c36e868f04be1082003c007039617ec0e5800702da01c43ad82270e0e2c7c765878b03d20a0452d820104be0e0c2c042bd8b92260a131c42d0c65089e0e580710eb6001c0b683411d960a840f481e70d020a0406b825f0e3606c411385630d7a1a241b782630b5638ac13f8d9d0c01089e1f483e3089901c60e5800702da1a241138707057a0d04765878b054219d455a848f1292175c03886bd03b616dc3148d80857b089c0b682a1091a0532113c1cb000e05b411380711d961a042eb82bd1d960a0415080d706821c6c33a86810f161af424584590c0e0bdc10086a706de17bc2db42f783b6252215ec6930dce1122113c00702da37d40a684df089106e63c081b88397001c35e816d0d120d0476582a10d0219d433f81cb0c0602ac6d885dd0916123c0a682270bb6110a113c6030c4636520e5c16d05423b2c14086750d020d04188878b000e1af419a8291057a307420e81cb091a089c2ee80bf0c5e080431842278542123424780d71d961af434486070dee089c1ba41cb8f16001c15e8c1d083a3b2c340816d05ee1b9c0e542f785ee001c15e8c1d0e6613a217bc78b000e0af460e841d0d7a05b434486070dee12c40e5c1bb03950af62ef816d0542035c76582810cfe19d4340878b06821af40a685dd091a122c08186c90bb21c6c15e87810b2e1e2215ec67f0d020dbc2f78bf880431b6c17a400782da001c15e851306823b2c150867b0502035c22c871b00420e0c30785e30f160d04150816d000e3b2c010848d029a0af4289867b08b2035c140871b0706183c1af82070cfe19d43408311066a0a442ee8641017e111c31782f70c611906320899e804305b415e8ecb0d02008437345dd8d122d3215ec16d0d123b2c150867b0e1e0af4365848f0bb91b2e765867b02da1c3c34086890e9e053424881bb0d961d6457584290f6230a23accecb0e1e19ec326c6890c991d3e0b682a11d9619ec1a0878b09d2122c60e86c90c962522387c16d1d960a0415080d7000e1c6c33d870f091e0e0c30784588e1f3b2c340816d0e1e1d060b084488e1f05b476582810542035c38d867f0cf61a04344848b0d9a1124299840308520dba326c6490c9e1ec41a745dd8d9a1934266c34f1d8a20620d6cdc108060dba073c7410695001e0b683350d120a4407383411d961e2c15087cf062219ec1408007035a0dd437b85a90bb2307405f82f70c5e080c110870f0c610dd676582810542035c38d8375029a177422184b5870611221bac4e90bb23072003c16d0542035c76582810f9e0d0407380070a26089c26f84cd0cfe19d40d483751a39080e1a7834901da080c11242278d020d040a684910bbe12d2003c7cf02da1d3c76582810cea19ec340878b0d12419c0038e87044d001e76582810542035c38d867b0f9e0d0407382590352387400383750a96177a317c62f10ad110e3598442896313a478384b0888706ec22144b189d21ab4364867509611d3e3068448896b2ad422341bb95661b020b6c68903761af40b68ecb096a0a822fdc5fb07211d0e64083b118fd05b60b683410f162522292c60717d905b60b681bb04c2094c1a0852506ee3b2c3c582a10cea19fc10086f300261d0c3a781b103ce175c0a6870f09c51d3e5d284e7045e2bac0ed874e8e871e0468b8600800711240be8f4100051a9e3c085970c011606226842d1e8216020dcc7430c0105b6347816d0372307411784e703760ddc765878b054219d437986a715d6004c1d541b9837605b42fd852502da06ec30182f5069e3b2c3c58645040206e22fdc6030d7a1eca0dcc67f0bf505b63ac8525068205b411784e7083a06e41bb8e5f06fa) (q (ReplayFast.packedGroup 6 0x175c64d8e450772393a031c063054103c6012810080c7000c26f851300c6001400186890156009441d887117de050c2208b21119502166e081c080c7000c26f8ecb00c6001404d406389be035c1408a5b000a136424380cf0986050c09880f1151600cc05181e90b721d94484403384021602001c033010a3b2c33d868104fe19d415d82bf0006018c224408580663b2c33d868104fe19d415d82bf05020a842fb80850d0203f2109c38d0d69077633a878e810b00cc1508ecb0cf61a0413f867505760afc2458ecb0cf62cf422440338f16000c0198005004a27fc0a6887111562274408890080670a8404281dd00661bca0eec085056e13ac79d813509c61a6c76586f30d02004c0ee84c11d1e1d4c22341dd807e294a0d4c02513fe21c445584f11201047e19685890db21bf4376811f06390216002808500060094765867518362422042c78b010903f625a874081671a6466d40b18ab6255a042c00500063b2c33a80851dc6026e0128908810b3b2c00182810f220a8406b848b016202144f1867b0d121a0433a821301fa0014395809b050202cc19681b10afa175c26d898901d627fc43989e7125e381a059ce770f36077404740b19d960a043c882a11d96122c2468281016207840d88ecb0cfe19ec3408689088e0dbc3ee844881631a04246867f08921d4c05983848007001435e80b11d960a8430386810cea0a0c13f82bb057e09243798013006e08b412a83071e7627fc19686750d02000c18987b702ca06a40b9431387562bfc67d430789c613ac79d8ba51d523a3c26042bf84ae174465042bb8d1202144f1809b00190ade27184eb0d36306a153c69b02bd04c613f8a5b017204c213cc5d517a509962e385bf11f106ee2df89a882f31f946e5416d8c8601f2078c0170a1a0fb415f409d813a0212058c6bd000a1a241508ecb0f1602c434086750cfe0a04196816d0de60ddc01980f10c0610cc60d84eb142605e43c089ff1c7632641da8e4282f3306c23183f504022fa2078c16d06ee0a84002878b065a03c4271816513fe38ec0b981790f7d05ce29a89e71c9903c60b682a10de600cc00980050f163b2c140867f0cea1a04058817300fe080407881a91b1a14dc39c84eb098218cc39b85d303cd05ce0b981a982f211220b9c0f11b1a13ac1368a5282db3b2c150878b050217dc0d480d70cfe19d434086bd000a1a24124860308660fa41f18ea302da06ec612806f15160cb410081b10afa1754274817283771a2476586810cfe19d43c586bd0c0610cc75182a10e92122c0554173828605cc0dd8bcd140226f410888708493001476582a10f160a042fb81a9065a05cc4ff82490a6a279c69b8d9a84931abc15080d71d960a0410186750d7a1a2415d874909161b343028448837308040dc42038bae07d60d8857c8203240441d88e511d622ac465810110e1072e47288f311b623ec46581f51209070661e836e83530fb435a41318cfe296c08ec3e3073103b62b4860081d72b4c28140cb87d60472059c3db06dd027e5878b030a462bd2042c04300660a82006c225045a181c7434005800a0a847ca83a6800b0d04002400787aa0032002c005039607040028007010a127c17a8bb3026213ca042c007000a1a2470f8448805f005c34f846e800f0014003802f06920d3c199859f007a04c42b5402f800a1a2401781f1089100be4a48007800a001c34482e90f160a84765874701961a0433a802f04ca02141cf8080810b118c35683330c961c32017c0051d9619d434082a101a2032c3c582e9000e1a2401786ad010a2d342ec809f0f3502163a980051d9619d400382e90f161d1c15080cb005e1ab412f8ba50b72187c2618281040219fc34080c1048612cc0aa8f3b01021304298843108721484300836f06e2021428280b313d20c4c1858a8e816709e429f84fc810b2a2c04280b30a860c2c54f40b393ea14fc4eb408587a62a444f584ab161100be33a86810ea6118a002c1c1068200bc15b802f05423b2c00285a9010a0d3c076822d0c0e080a042c02f000a16a418382a10f16001c520868904b203ac04283d1068a0cec19a85df083a0e1c0d48248810b00bc765867506961a0400382a11e7616543c580c9000a16a412c80eb0d120c1c5a6867f1482177c20e81a901ce02cc3f08125003a34146bb8d5b194638f46f582a7010a2072073c4d90b860d7c30d4005860e3b2c14086750d020a843c5802f000e2904073834f0bba080478785df083a02fc002883e81cf1e2c07383450965039e07383078e760c1a19dc4d90a260dd2183c2a11d9600bc2f986750d02001c520834b1e76165404083a5078100be01781c18cf63b2a049c09302e100be1a081c1005e0c1c25683bd06760d3a1dec0070d36193c35643078f160ef429941c186820704183834f005e12b419dc4450fe50c1e1508459060e001c19d844288b307041838007074a3b620e0c1c1060d111e0f4859d03c1110e76586810cea0fd2217c23b07090c1e19d8ecb060e001a19dc02f0a3212b421780071d960cec1cf853285770e8c15d442f805e1464256800708be0a847658b1f01ae19d433f82810e92006c361836f07b614ca04fc69b0d5a2c9c04f84b288433cec260402f805e11221fac4eb0de6004c57f8f3b09750f062eb8ecb03ce0a040d842bb8b6a0aec14087908353) (ReplayFast.packedGroup 6 0x29e44fe40fb804a0cb4251800d154a380203ec013002e0064301820100f9039e2e88256817300142ea85d10b72299c4d480250c0615a42fc83610946039c64a8bcb1ddd013e00c802d000a0cb40018449121a0094080822b0172013c08b837101f60d7c1b1810502260594132813482cb0cb472981771c1104164d485bf0209045e01684490006013c080816509460064486822b01720014196816f022e0df471e8e0102ef16fc2e3854d162105be002832d0946394c71f837d0b7e23520b2c003094600b4224890d003208ac0278101000a32544d48bef06fa06ec7318b6102ca3aea027c449000605bc027413597de059408b82d5098604d20b7c005065a05ba08fcadb03de2a02027c04f000600bc0168449121a00641158101094605dc2dc80b917de0fe40028351065a047c71f8e011c72059408b85e7083e0f543ce907502f213ec16a4179873e371439383851c45047e001802d089224342518019045600141be811e809f013c0af8eca809f000c027844882ef16e40018019089200b4486822b020200140bb8371020905de0028003005a112448685b9003208ac08084a3192a0df4082c9a917de12bc5b087d1020a1ff41078638820b2fbc3ab87fc820300b4080808f0892000c002890d004a0cb45d28a67020a0d7c2518ac909c22c742e38e4e820b313c76541018892000c002802d121a009419685d314ce0404017835f074604142518ac909c202e406b8e3b06fa2b6a080c005000600b4224890d004a174c533832d020205be1b08045044d04062e9856500260064251804f08d20dbc1f88100809f147402741658e1218e430986d482bf1a042de413585420a9c0b2402d800a0cb4001802d005e01140af874706be128c0b785b3000a00941b4832d0c5a0e8c5d28a670269057e0018747000600b4017843700320d7c1b584a30892057c0bb8c1b0d3218d20bbc005004a299c1b4832d026a0e8c5a78a4282bf090412b8236826b04d4080402f86ce1d1a016c005065a000c016815f008a16cc01741738ffa18ac3c187d1165500be0af802d000600bc0b98ba50c59047e5f7827d0d8a1ddc08f417382de1c1c07d838b00320d94019817d00f505be0828747023b15a405c811c805f0014196815f008a000c016851d0d12038c5b480250c5a1cac533816f082a000c01680fb02be147400281770e8e04ec00b8363023200bc09a416f8006128c3a3801900261594234836f09ca2b241f8817282bf00b4001815f02de086c3378c1a82df000c002802d0e8e0f8c01283610946299c0af8609065a13ac5098c2116d1057e001874707c62f62016c003005a11240a1cdb9183619d414f80d5056d04d64e184390a7104ae340867f013b0dbc3a3402d800604ac224864309920e1c04e802c8257000c17484ea823f1d54528411795c22b6456e41138bae0394225410189c22b2429a809f1c9903f65338c9501ce17241be84810f5a1ebc3e8880f0d5219542b840f190362ff475e87c906fa0ffa073ca6709aa325206dc1b103cd018e0068e3a806708041cc400d86f60df45604003813a1e2c002832d00061a24006806300663b2c15086810cf619d414186f306ee053406d8037072e27fc073822f19f61edc21a8aff0b0e111a073ce3b19320ed472187bf1d12183428a80e6806700cc15040a18f7e38ea019c00d01b6018c3ed814d000a003406d8063065a000c344803302de154c1cb81a101422d7c36680f11d1200b4324844d01c6026a06bce471c0a179c7284033800a003406d8063065a000c0198441087e40ac5af8f3b13fe035c2858547022e03f40bc40d788821a241ba899d005a111c7474033800a0034060806300063cec06b85150a8e00cc07ec22f01e333ec76540d7800a0cb4031800d1e7627fc2c480db000614f434480d70de6003c00e80371d961a0413880f1045e039c30281a881e306cc6cc8d55193204ac08987e481cf3a7c25c841681af00141968063001a27fc2c481350182000c3448ecb0d0219d41ba81e103d206c42ce815f045e00ca031c00d00c63b2c33d84c3000a000c34480e716f6181c5f784cf01ad039e1508ecb0cf60afc00280030b52130c0608033857a133c01983d705aa236a019c033097a2372031c0630541038e35e861880df1afc312406380c600140a184c3001a01bc54580d79d9619d435685b9019f0b5446e406f8006142c2a4820d0ebe140a031c005001a0304261832d00061a24031806f004a299c2c4890111b602dc4c1853e80df000c34486bd0c0a2dea031c00d09ce130c00180050182050c03180e317e1018e545803311b6300c46540338b921d82006c063029a00140018033071e018c1508ecb0d0219d406b85130922133c140828317520dc433f867b0d1200340128d78801b181c2fc823d05ce0032031c0330006001426f809b1d9619ec28982ac8067000c0318033094e0a7a019c0630006144c002832d0d12035c3af84910d220e241098361006601140b7806f0a76033c07886c91b72183a067c0ab030501be79d8213067100ce001851300c6033c3af849101ae1a4436b8213000a1a240738033015636e4078403380de047c07e86c90066183a07ec0f10067155c1fe803281cf018c0018513000a0cb43448a410b860dc434880e704260ea454589ff01fa02ac012887110762ca446540fd81ca))))) (q (q (q (ReplayFast.packedGroup 6 0x120432f8b6482031744678405980b20014080805984e20a045c9827100b2078c0f487bd0c0e0d2409a89e304490a061298b9284f3208c1a7415f87b60e840af41e38346078a128c7af18c5016602c80050202016602c8b9284130ca4178405980b2082410682788413016413c838104a62c4c352820880b30a0c21e827905060bd43058c3300fa094412285b100b23c44152828104f907063e681c0850709e435285d7034a112430685b0850319a414e427f9d620d3a13eceff04a109e600182718d4a0b6a133c6bb06a62d9a12bc015050e068c58c42559a12380c545424987161f6c1e64241821a0c0a031c0630bf108f6032860517d908de40d866112ad08d630283df085a062a017c605005d08be28e841519ad089e30487c28427064444142118cde0c9a0bcc17502f204620fdc55b03b90346370877306b2064c068407d80fa07d6352810105b50386492830d140901f603e80e106822e4a070c07d01c208020d4c0030371055e0c986bb12ad01f60fa87970b9201f40ab83171079055e03e800303ea28ac496830d0632283c4d1825306920d3c1948155175e11442a2407d8b9201f2049c603044d01f60fd8253041607d40498003036623d41688907107a084c0aa8157068e01f419481a883f708440fd89cd0457064c3bd407d8f821fb431f863b1a6601f2049c24503ea024a113c5d10bd508460018a1903f7084432986a903f6201a109c8170a8a194c22841f583ea0d045c9822703ea1a94104822703ea0d04109822b021e241c43981930f4a1712115c1f506822222109c1f50682043c0fa8341042617243df8bd111be237425e862a844f07d41a0820d1725082612982cb0be60ca4104857303c1082612981210086149411280110411087613085d11b7d084e26c8722841b17cc3dd41f583ea001410042078ece197475e402d8cb200b2101c0e105a108065db899283eb000c16841bf892618840df849082cb159c0b241ef9e7a0c920eec6b906b9073e2e381c4838328641b68a2e83772fd411187b4837320a41868874835b145c29780808127024c17a41a9907a325c45641a18d4603bc2358d8c830712045be833d1065054633e867702a105f65e2888282f317f45fa417791060c2454e417582d6145c5924085850a0ca43858b8b010905be33682e1062e0eea0b2c287039d050e22f845d0c42050a0a6c947047e117c26c814380f21b7c06c413586520822098c21d069d04ae26b887e822f094c125411385ca249a087c10f062e0c54413410f90b60c6441441058c4e0d32080c00315e22302070c00501c103f614e808081f7035443840f58e6a210a076c59b1245039e37d8a9481c3038416f8d7c81c3000c38e40d788ae163206ac4d710d1034635c86bb136102e62e382d4816f145407140b387e20f844c489c281431ffc3fe87af0fa215dc32f855b08fe2b5a04ec6bb0d6e2a6a04dcda313ed021636882fe80fb08d47d1406f8ab623da016c6bb0cb629ec0168a8280070d040014063887205d2027c6b9160500be59f83e502e900b61bf8be113e5009619882fc8033356463283b51abd000e3c58005065a000c01685170d12006405580251d960ba433d8675016e306c533802f070e139c1178062805f000c016851700323b2c33d86750d1202ac05b868100fa0c4476586810d1219ec140867f054203441748387005e26740fa402f813a0e8c3a340198f16000c3a382a1009e004c00c81f5009e026c050802d1482021400180d508da00bc35f801900de3b2c1158675070e0aec059402f805e1c5c4e140b382be0f9c2c381e1080a0c6a037c09b005a1a2404286f100dd02161508ecb005a000c0508a41009e19ec4e78085081619fc34081ac810b00b405080030cfe1a0452080d50136013c1c380848143013c04d862d000a00941968a670225026e76580a10006013c33f874700260a0c14086bd005a0ba404d8267139e053409881b9070e04ac1f68267002604642aa86628137026c00140a1800600b4520809b809e1d1c00982810405023e08c8d62809f1e2c76582a1011e000c06a804f000a2e9411784e7065a27fc15e8e4e811f000c3a385d305060014196804f000603d4047802f06be16742cb84a3045e139c37f80a1050219fc33a8d9501da181c100408f85420a0c00285d3000600b428b80d5011e026c486838702be101421382af07da2f9a047c5d3009e000c06a84e7045e0a0c07a8005065a166437f808f0143009444e408f8006174c027802d000a035406085170d12038c19684e7045e0e1c07e80a0809f013c765407d81c214b43a38367021d013e0018747005a1a0434f83a303ba0a842a48420805b1e2c00187470172013c016807d011e3b2c1648a02811f0014001804f028600b405c807d004a299c5f78019065a081c073837106c20d7c1b2808f162e156c2df81011025023e04785ad01661b0406b890081cf00641038005004a0cb4251827914ce039c0478ae306fa2c5c2df8e3c81cf2b242708e3b020a381203ec6030ad201f42fc8ecb0e4a0d9c62740b9809e00b400285b90baa1744073807d004a2fbc05c8371162e2d840808eba8173013c07d80030a3a039c002802d00fa009405c85d5065a1a242518ae306fa305c4ce410586fa047a07dc0190006013c0738005005a01f410380b90baa03ec17483868203) (ReplayFast.packedGroup 6 0x247449c805b832628c2020c7e302e100ce50984eb00b50066003810b098a008c2248cff1dce130c5ae85b900060d3c12185a107be18140c58611151603443f6863d05aa2b82004c10b0012006428880330156076433480fc806711240858007003200cc0044019800e15bc56484e50006037402c832b16ea002400c860300820036006819c80831af47724019800e15bc56484e50006037402c832b16ea002419184488013001c085856f15920164004809f00320e44020810103950106027851d0ffe1ebc3dc88db038623aa00cc1550ade2b2404f804f047d00262b784e51592000c06e832b0a6a027c69c4007844e309c224810b044e1abc0b380850d3a095c5d286870a32001c23080b303de0352003c51907f2042c113869d0d5e095c0b38041026a02145ae8ee7184e2e9419a800303660164151806f03b203ac0408373083200641a7825303b600240668ca90232006c1a883db13ce14d4171876d0ed62f7c7c1800704a21574124401983b20dcc02185350c5a095c0428687066a06cc02c82a3068a092c079818d056a1a0c0748ed70ada04641b289e7003201e41718f8d121d01e66bd8d75076a31a2037c1670216089c5d286af010a1a7412b8b5d0d0e0cd400181b300b20a8c03c81150ada0a4c12981df025632a44f382650aba01ba095c1150a6a04ac27c89e70e990a4e613868c825714d417189e711121dac7c1812b05320942020c2270082042a079c0f31dae13e2020c6af0081059e1138df502cd099629a82e30ed63e0c128824984922222128cd67121e3522124c19305262194434886703ba21aa0b3c227184e1122020cb5d0082079203cc07902cd08fe2a18b0e846b28a44f6819307dd089e02c890883db180c04085e5084e062a080c101089107961618d5082f329040428b1303b2094c2d0843b02f1068e35f8b1304a61c1208ec1670b1d021619482cb010903ae2328485090e0472004c6af0d3a059c0048a2705860b1c1a285fe816711841b980b301d60e0c563411d881a01842bf40e594822d740b58b1303b233fc0ed817903ca06b202dc0e50bae34ea019c23d1c320474019838b1646016c11a81ed072100ce08e83e5002201840198b230cfa089c1248799080d063627781e083131af414381a3031206320c0ca2515f22a244f2855b030105ee07982c4828b07640bd410b855a05145208c2704a2042c00186af11fa09942dd823f11b9099646c88ff04ca2f1a158c0b906fa066a0a2c2ad0d3a309c0a28ee30216137c157c8e7120e09c646e81cf11f905160a282b083cb1a74342867d0d0211ea0a2c2ad184e051413888dc828b0ab46138251120e23042e3810b11fa079424e83710da6130c47a89030d6e05141a18816816712942308373019a02cc00d41e58f961f5c48181e511cd09461568c27055e2904001810b0d5e23f446e82510b7608fe444823f11e9094646e88f10b7e0bdc12842af855a309c157810b11fa241c0e788e684e323d41388906855f0ab434e82af05773b8c26f88dc855f237415782b193ce23d447688e70d72132c77542af855a042c15788fd0b7e23341b6837b0fa61e5447a8e7111cd0abe2308989080d086610c888683ef0dec0fb836c855b000c16d427186fa09c2153ca330b7628b2150c455098e31e2076c295062e25644aa895b0b7603b2070ca0b01c10a161ec8a0d062e24fa0a3c37d028d0a0e14189a106162832141c315061226e20abcad715be287c4ec8a810ab616ec0ab423f86fa08fa140c6bb045501f61be82810b7e01f2140cb050f460df4268817282031a840d2810084f728dc1878aba83f707ec6f9405b964608d402d427183361ffc40d87af0f92318c32f85c70ae1094611f8a3482e705cc32c865b13c215da0cdc6590cb6318c2e3819a847f13441158b610cb609443e9422b8c560a640b9421992ae0a641c941fb84f607920a3c5c707962cbc41084d10f261f043f68d33078e151431f808d067e051c7bc41f59906287a0bec7fd10361f443d581f5093a05f20faca3317d62b7a0becad717d628b20a1c37b079d035628680d48257344c4878d0c81f709d40fd409b9d7a37dc14c8a2c80fb368c03e809a81df1ff43e886fb046e28b2065c0cb1bee27c206ac46101d5018e302840707ca018a065cd031bee28b203ec09d04e101660fa8005045601f470980cb03ea08ac26185af00fa035402c810f0b9221cc5e888ed03261ae411b40d580fa08ac06584c3119e142c29684671b660ac4040407d83ea032c02c85c9045603bc26185af00fa03ec2898687021e03545fe80e302f903be0fa80cb0456130c2d780ef0f4903560c98cf6819707d400280cb14c208aa065c22b025608ac0a180cb00b2043c06a85c90326130c55988ed0d72340c2d18236828708ac0a1805901a9050e11580cb0256146c2e483150326130c55988ed08ba1ae411f40cb81962e4a07dc85b05ba20fa065c4610a1a08ac26186210c2a032c03c8219144e02b45598143034a30ba065c22b00b21a9407d822b00b207d470c84c30da60dc430a85c915661c0c0658da317de09c66818882845701642e4887304562222065c0cd01a6143406583570b420fb43c38129069d08fe06082368147028c040843f04d5053616a8a2081df1a8c11f894701b20a2407782c7034a0532115c3150455078e3e687a908f2)) (q (ReplayFast.packedGroup 6 0x164c15a8715142a0fdc08c83b310e6112428e80610936313401e81d1076a36f2020c1690d0a2b143078b3f01010026773800909c500be34e8685002a06ac11c402d9106064c4b340098016005c61b800716ba1a14357851b0bb200241a7820502ca09ac0208095005e04ea004c00916ba001c77385d90016146c3578017186e1a7434281691712006c016800d034e16642ce85930e2a01046f6804701d6183a004cb5d000e1764005851b0d5e005c61b8685001208145ab823b02ca01041db8719008e183c00d80ff03aa0254017c119019a04fa00dc169005600b2004cc370d2e2d7477385d90a361abc5f784c30d0a0d3c0aa8169171208140408165008200bc38c86cd0c1e03ac1b9804f0012097408e801b0282057a004cee716ba1a743428289063e0022027c51b195235343cf8dd28083146c56280b30c1d00be212802f0a85002e005804104f1013634e868500e60b02020c64f16b9006600c8840805f08cc21140199092209442980c30a7d005e5ae86bd00ae006400b864f069e05a40f640178032180c5ae86bd00ae1a1400b86af005e19140c58ed907be0fac254402f805e0d3a01ecdbb03a231da017c4f5000e2e24017800d0067001c42c402f96ba001c00c8ee10c061dbc0d58011002a05b200bc01916ba193c35e80190c060d3c77384e31dc2001c34e86851712005c1a286cd09062e0c0068858802f1a7400b81ab03c9005e00a828702f500360068016805b0d2411d80808033002c2938448802f1cf42508c70801b071c0db81cd18f9002e0058007085d002e00386570a3d002600a800f002e285432884e2800f016400180070012002c613827a8017309c0018c33146e0c2455040098012002c00188888017001c18788c08013001c00180590012002c00c825305962c4c19482848017016400380090016000c5ae8ee7148216e426f8085001a24a40708bbb0542044a006cee70d0a0032005c003001600641298e0316260a1200ccb9b05060ca4207891f1255002e35e80031dce002c02b816f004615440814009800e000c02c8009005a00644438007001200b400c8059061200bc1948aa0805f0a5c18482950032094c02c834715421c2c60a8c1303d605fc31680ed0252347a00cc003174a2d7477382cb0c5a008c2dc84c3065200640aa802f145615140e087c0805f0a54184802f0fa61f1c0198545152100ce01787cd0fda1f4c3e380330a8a2a32019cdf302ed00be49180e6805b000c0168059110e00b400383090012380c02c88aa805b002470180070206008c017802d1c0606a2017c02302062eec016c1330a490026003802d0012001c016869d000630b4381402d8006016451b805919c5002635e80070006015c38140078216001c1068227000e042c3428ee70012002c006c1a302f1002e0b580230d7a149c07240098d3a001c520825702163b9c26f84c3174a1a14001800904a60b2c01182090be605542a885a50c5a04d45f78019022e0894026812100d2078400982b50ada1a0c2298bd10ffe1ca40938393129d0026003810b1dce137c0018bd11dce137c2618b5d0b7229045d280030012021402040099dce137c2618b5d0b721af402b800b001200b416a400b8d7a015c77384df09862d742dc8ba50d0a000c37280b7005e276c0c9814c80131a1405b40078216016400380090016309c619821d001a182c13e85b0801b000c03e8ae28017042c006800b04a601ec224400b80b2242477384c316ba16e45d2800d001200f45f780070006002c40d87c905aa00cc14c8bfd0df62b52019c883143a286c107899a801716e45f7800300150036003800300b200cc613832b01ba10f4006403380661122020cbef001500ce003800301ba0024085805900660cac020820b04a6183403c84eb142606942bd833503660a8c5ba8b771a4634ac118819f20161d741268b6d010634643f986cc80830024003810b00b201046098003006613ac04e832b01ba284c04f811f040a349a020c05900f200ce0018ba516ba3b9c2dc862d003230dc01983af1c5a042410788d680672fbc261800a8033094c16581170c1a1b24011822d00ba1fca005c2d50dc21fb40058883143a37cc50d400b8dc21fb411b819315c227546f989d28013001c08580590012002c61384eb003207641c8843d0102290c0ca84b705390066613800301ba0cac00c800d942613ac0064019984e000c19580dd142613ac5ba83230032010417a4019984e000c1958c2718660f5c3018093000600642dc8561088a179200cc0ef00de07d2005c0090216002c0a284490216002c003800900320164001805b0066236c47d839d11f6156c027809b08ee11d410c405b8c0a304c27581a1023220242d3808107be058a019c10b000e0024005801900b2000c11e804f017a00cc1b880cb02fa028402d82a68067305435180b506521814019851d000635fc09484170bea3d0205ec157017a01ba00cc11b0d7a1a145ae8ee700ae00643038023054a1492017cebd12ae156c0a140199516130c2dc8335000603443e087ed05aa234c10f88d880170164484800900322e9423386a30d0a06242248ee70d0a119c28784ff1a22101c0178103020e308c388800a8033001c02c8019009e000c1958a1311b6027e1be862a80f3000c19580dd006501be40d8763046a1ffc3d780ef0302) (q (ReplayFast.packedGroup 6 0x11c03e877101a616043074033804a103c03f8381005e1bbc0ba8007085a0ccc17d843f084e145c3388071042100be0128007000a08044848517004a001c2078f091626028c017843f08520e0421684270296295c3648103070e06bc0198221017e0f0c4294025805e10fc03f804f0d5a19d434c802504de3b2c04140258856145c213804f0d5a19cc2808699000e0cc402286b30aaa00bc21f807f03d209b436480db03ce088411180250fbd00be03f851713c6010c40180490efe00bc0078159009e1a14359814b00e60132041c0071c6207a40e9404f809e0b6a03ec16b0a2e12342428159027208bc7f0407b93c6013203cc2cd117100de01b80af025a036202fc05f045101ce2aa80731d52113c22484270a3a04f40f88119025e292c2714073856e306c3398dd280df0844356405b974a016c165862d022d01b62008e8b08921b5c1c38d7116821b3a027c003009d01a62468c04804b06140124065802236a2030c4ed0a69016e2ea802080af0264781404f800e03d2026c13f027602bc6a34041800e080a01ec2f9051d00be0019021106e0124017859f053e02642888136806717342df85c7131d00be41b8bd7009100b646c84c711c500ae1d683ab00fe3aaa00dc8fd072a239a00cc0431e0a199200bd01d00da07a2005c5c103f5002635c8ae6800f089c1a0802b0d3a0024356800b00361afc77184df14821a1446e8017000e1afc285873f0b72130c2f683b70f7e15e43e984d30f5e21ec462872d1061002e003805d00121a7477186ad0016006c28586bf0b72137c2618a410d0a054c01686cd0206152c00c816b1626096411181ad027e114c06088dd0f7e11f43d687d10af22ccc109401980662fbc00c887b0542220a00cc19117760064017403381c22fbc43c87bf176900b6004869d1dc61ab400381530b72137c520802d01462c4a016c8dd02de037400384c3005a242c133802f817220e2016c8dd000e05bc06e83b704ce018400cc0c3046d005e3da864b1625002e1a0800700ba002c004869d1dc61ab4003801b0a161afc2dc84df09861a140a986cd0206152c092802d003205ac5898223027e030400b402d92da25e44c283091b45002e00480070d3a3b8c35685b909be29041db800a80371a7400486ad1dc6137c5208685000e00bc1a0802d007a00cc02685b9098631e400d860b04b60bd45898b890aa21b3405580dd11ae1bd2019ca41000e1a7477186ad0b9e0d042dc84c3009a0df423c87ad0fa2297c1db85750ab621aa016c009000e00bc019805d0d3a1ab4771802d0aaa0bd2016ca4101ae173c2dc84df09861a1463c80410a2e2c4c5ab864b01561b24016871880830df40c187ad0fa22d844b8830512c900ce34e8ee309be013a017c34100560024019802f007a1a7477184df0d5a1a140a9804116262fd40dd8b5700ca0e1c1be871e809b115c1f94041805e095434e86ad0b723b8c26182d502a61a7435685b91dc6137c261837d03061eb43e88579032206e201ec0090d3a0aea017c3410d3a1ab42dc8ee309be130c5208685000e015c0268041007a063c35c805b1b2600bc0a48068805f00bc2698a1680d309dc16a405b90f20b644584057800e1a7435685b91dc6137c52080dd00ae01041908269031e091c68d805b10f20186269887a80b70b6416b40578d3a3b8c35685b909be130c0a98a8b02de033a027c007130d01360a98b131a962fd201ec84d10fa0b6445a402f85b222ba004c3410011005e29f8852801300ac004805b0d3a005c77186ad0b9e16e4261860b000e054c42c843d005e21fc0c888d3114e1efc46383011b26254c68088e8805f22240c882f502aa00bc1be81e30f821512017c8a30612013200bc05b0012082c003804f002e0c8401785cd00ae0d6c16c803c80af01cc16c8069116100be1908017108a00bc02b896d06fa051c0cd85c700dd015e18782b11091013e02d8ee70986054c02b887f009e234c453837d0501015e0038b5d0b723b9c261815300c2015c4428b5d0b723b9c261807380d221e2037c7830cbe204a02bc057120d01a61be8b2f0f26075c1e3406192e6261c4bf837d0d760c24115405b8682002402d800700ba1a7435685cf0b723b8c26186af000e0bd40488209171209540348061145501a629a8069145e288c21181f70e9a1c8450c406991fa239c45680fb11d9018647788a711c2279c5b188e880b7001c02d805d8036216202dc90716ba16e477384c30d3a1abc10488f500ae222202cc7ed174e151202bc8ad0d760c246b6404f8612229a004c34100110136026837d0dca02c446a404d82e61b9475e404190c20b6442d403d89a222c2017c4d110910026004802b8066006e46082d91111005e42788b705b221fa005c98b09a6261a004c00516ba00243be8b5d00123b840058017000e2e2400d86af005e0ecc38c821b008200f4015804c807b0e1c3df803c8083193c1a482b9001900be00d86af16ba001c5c48ee1186e2fbc2dc86970d2a1c6410d80f080373b9c5ae800717123b8461b869d0d0a138c28d801b07661c6410d804701e6192c0a88349001a06ac15a802f0022061c3338487011d006e5c48ee10b720edc38c821b109e212c42881f7108d00260038009148e0d3a004c00b002e30dc0038b5d0d0a2e2400485d90082006c1a48033040a00340b285990b3a) (ReplayFast.packedGroup 6 0xc5e84011800e0cca007c0c10a2e05640b5807d0272025c0088ef9001e0e0403540118182020c008816b0a2e016c0ac40118182056405d81bd0062004426e802080633c940228013800e3c22008c0070182056428b816b0176025c03e8069082201ac009800f002200c400181bd098604e403c840f007a00845d2833301b602842dc86ab0172015c00dc5590f7e15c43e9879500360f1205dc0210a920022041c517018205ac09c807d02b22c540078b131df2017202dc34f00b602541118a4480f300540104025804234b4012406f813a020a012c0210b7201bc012803b00061dfc3a885bf00f22202037c0bb0892146401585b900dd02ee2dc814b004102e62768470816f13b408a40b589da0462059c50311d902c628388ec815b0f7447640ab87d623b2051c53111d9028608888ec813f1444476409d8a1a23b204dc46711d9026603e8174812700b43fb4091805a3d5a047c28d0481015602a88ec811b11844764085894a23b2024c51d0091020e28088ec80ff2e54476407d8dde00ea03ac5d30075012602480e280e701240f8407180923672034c0490f69018e024818680bb0124197405b80921b3202bc0490d05013e0248b3b02d612ca026cc1b007500be016802e8097000c01d40498d0a0082020cba500772164016c02d000a009416988c0805b22241678024802b137c004400d882a32cc09f80af00d1002e3578020801300144448015001a3b8c33980090dce1d02004c00b002a187c016800b002a00341488009007616bc06e80488077002c00a800d0522002477186730c3e3b9c01d89890082012617b8d308083037428880410a0500ee03a853505ee397200ac0151dce0b3c44f401580761aca006c00b002a3b9c44d81990d663b9c2ea804b002a06bc024800d12ed012632786b2802b1acc16780150077175442c401584e6015c2ad83710016002435985b91dc61a2c339861f007615d43ea87690536056c18b80150df100ee00582cf10aa064c4fd8ee30cde00ec2a5860d08262fb201dc25300463b8c33981991dce0e1c36b8dfb1f2a026410b8493066e164200ac95d153e116c2d783fa8017005447a861f033218dc00585cb002a015c771867311ce0e54265844908022624204850113ce399a015c40b0891005601585af0c3e066400585cb00b60a440048ee700e200ec68580d9002a006c6ae82ab036237ba015cee30ce61acc31b868505223a942d7861f03323b9c4598513039218840df804d0b5e0a4406c80151f2a06c40f0843b0b41002e02b8ee30ce6187c773800b14aa00ac52e86e7039e2942015c04f149e073c0b08a5080173b8c339802b04e6015c33881990c3e239c31b8395099614f46e084491caa05841be800a80570a44167806300ae0024771867303321acc30f805d009216bc06e802b116601c600d8d3480930124576405d8dce01740ef898c80c718dc02b80091dc619cc0cc86b30c3e3b9c03880630c2e184c6e0806300fa01fc039858b01f202b469783551a6901fe19a8e750bb201fc00d8ca918b501fe0ed807f029e0ee41da808d1c1e207c6e6407f83b6053c046807f077e382c40f8dc880ff385440f8dd080fb0cd403e80731cea006c04280831c2a06bc0ed807f1ba1021662d81b1002200545a840839cea0efc1dc8e0b035e076c6e4807f82ba053a03ec2ab0b16357463083bf1aad01ce3898743077e0ee46f240718332098a031cdc100c639ac73083b51969018e0318e5907723292031c3b1077e32b202ec5090929010608880408013002402bc19911f9002630f805d00e23b8c33a80c1053e1acc2dc8673159a185424a800906e2288c14b82991d79012e0258057069d017606080631dc619d402e406380e636e4038805b01823b8c3388673033209cc03e807f14d2234c005cae10016156c56e81dd00c62b3a03fc07d00e636e4224407d81823b8c3398b990b5e19d414f8bd080e721640608ee300b619d414f82cf111101c6038805b0d6601cc2ea82cf10b101ce23981990c3e0aba038c05b1dc619d4060829f0c3e288c039887f00e225cc22a81970a82318a038c61f00e2288a039cee30cea030414f84730b5e2f42038cdb9039e28d202ec29f1111016e773889e80a31af402d403d817600f2027c5bf03ed0136175834e8093073c4694041825212ca01ac01711e90096003889e802f001c44f8025107a005c01086b102961ab434c80351192231446185bf038900d601086ad0cde14542a580210d5a19bc35984c302961ac401a888904e60104295886f11b2238c0c982ec808300840a586ad0d321ac413888e6806b000c0244017802e00860278007000a2e3a00bc017006a1ab434c80210cde1acc003854f093e1c9402e40358d5a1a640a586b1055d005e020801710e21ac40a586ad0d322194431886b018a1eb43e8836c802f0fe402080250092005c026804f00e22414039826100a20dec0f485f3008600d467240738006010427b40718092000c020804d09ee18dc02882bd0931013601283f90092005c0018051029603745e880008093216416982cf111200144604025804a00ce00388c1113e0b4c166802f9112000c42c402596262a1428b800700fe109c216842b070210fc2148025081e16bc784802f0dde05d45d88333021a0bec01986ad009219ac33e8071167501261c084c109ce)))) (q (q (ReplayFast.packedGroup 5 0x34fc1a680a70dd23e0c3c28123051601846c540378082008200ec0b70515006e01085d50ea10066010801900362d5c006801504fd006e00c801b010a00ec010801500161754004800d098a008c002801c8037008400c800d002a006c01d85d50989006e01d80070696008400480190046003403a800500ca37ec12f85d50916005400d8081008601147548036808b02ac056860e80870084004800d000a008c0058015003b130c087804f11ea1ae4775401b80423064199401980320d3c010803b0d5a19cc00a825f04c2006c0fc8803014a112200dc021007609843568673002a006c5bf84488037008401d8b5d174a0034002806501b50066010800d002a13d4010800d002a00ec13f81e8801b008428d800d009a2d7400a801900ba07cc4a440198042003400580090a361ab41088b5d000a00542618449009201cc201898917de12cc01b8155006a2224456804f0612150a006c03b00420024355851b002a306c0ec800d0032010c7eb801d180d00360108007001a146c00a800b0036023404280450696011c29c8431066602840584047801a021402a805700fd006e01080090d56306c02680470a36005400d8465090e11240398411016a04f200dc021002a00243558c1b0036007603984488037008428d800d092e0054002800b009e0184444800701ee013403a8021000e0024355801b000e015c01080090d56094c0ed8071003a36d46b38dad01263522026c021001a146c00a800b0cf243d401d849700c20764401804c801b008428d80150016003436490f500c200ec0ec8f05009b013c3a6400d8042003400a803b03b23c143a8802a801b008400486ab009a008403a800b00121aac363851b091a121400285d903b2001c78280f71112006c12981db001a0d1400e805a80bf064c42e405b8792227a006c13f001a161200dc01b1bf5015e06484b2809f277c47a4045811a0274094816900fe01dc058403d84a607f41cd4037811a01ba018c37909a22df200dc06303c1003e04d800f0165005e0ff808f0c0e18ec31f86110486017c0da400f81460202001c0210036000c4448015002e16e400780370062043c46e837d040d00c60188008806f000c4448009003a00c62aa8022803b064c439401b803a005c2dc80070062002426184dd002a2e9428b816b00fa103c027815902720e04202824f0abe183c00d8600803b005c0018007006200540d983350a7a03745f287db0236145c0b5807d00f62c4c20781d9009e076c1c080990c1e093c05780370bc2037c00e87bf007a31446458c6d18fe1cbc04380a8807b022c6c78d851236337a018c5d5002d003e01d800f00f2) (ReplayFast.packedGroup 4 0x4e01888cc801f05a4007400d801a241a007c09f0142003a008c0110b720004005816b001a2374483800511e90046010800b02aa00bc00484c3006a22b435d8309102d002e01d800d0016000c224400b8696002c0398010801b00ec01080010012000c15b400b800600ea002c0210012130c1be85e90f820162000c0210002003400c800521c200e40338095068e00242448af7082a306400840058042000400480190912003400586c90e42088c098400180020914002400b8042014401d4005804200640048489001a005401584c50d92004c1a540018042002400280190912005401d877f000e006c0158c19115a002c07b844907f201b400684c5111200b45c88025091a0cd40208029003e024437486eb0f0a3fbc000829912a2009c6748cd9003a339a000c02100120064246877f004a002c5c88015000a00ec003801b00da11241fc80f7091200ac60c88ad111200342628041005200b419a8001020a160c0218d0f069e00fc0444043842a0bba014c021001200144448275001a043c0038019091a0dc423984c3066a0f1c3c987750086316c0008c5918aa3174014805f08360aa41798a6f00a6202a021c29918be031c6254041808231ac14c8c568083001c07b844907f200b402080011a2a064c0824041805a0a646c48cdd1b0e)) (q (ReplayFast.packedGroup 2 0x8c129803d1d6237ea002c021001e0004004800b0986012c5e8800d0009003e00088dc800b00ec0018037160e171c002400d86fa0aca005c00b02d623d4010800b002205ac000800909c6003c35c8bd30b7200340398155005e130c2a287c10f8a1f1c3d087a90dc6319c0098ac313b6005c56e837b188d) (q (ReplayFast.packedGroup 1 0x84000803b0012000c15b800511b200840258001001600ec0048003056e00141d78bd30b72001c01b802f09860df424087ad0fa22ccc182886f11fe) (ReplayFast.packedGroup 0 0x66)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok32062 : (runProg 6 (evenMask 217) (s32062,get4 s32062 0) p32062).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.H1 := by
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
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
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
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z259 := (m.upC 5 0 [7, 1, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z336 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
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
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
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
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z975 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z979 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z987 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z988 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z989 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z990 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1003 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1015 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1034 := (m.upC 20 0 [22, 16, 28] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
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
  have Z1182 := (m.sepC 23 (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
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
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1350 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1359 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1459 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1612 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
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
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1680 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1715 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1717 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1768 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1776 := (m.upC 34 0 [32, 38, 42] (by decide))
  have Z1777 := (m.upC 34 0 [32, 38, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1802 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1803 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1876 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1908 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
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
  have Z2030 := (m.sepC 39 (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2091 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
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
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2163 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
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
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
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
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2521 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2625 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2626 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2630 := (m.upC 50 0 [54, 58, 34] (by decide))
  have Z2631 := (m.upC 50 0 [54, 58, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2640 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2644 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2652 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2656 := (m.upC 50 1 [54, 58, 34] (by decide))
  have Z2657 := (m.upC 50 1 [54, 58, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2682 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2701 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2710 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2731 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2732 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2738 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2748 := (m.upC 52 1 [53, 54, 36] (by decide))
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
  have Z2831 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2832 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2837 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2838 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2854 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2857 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2910 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2916 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2917 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2920 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2923 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2938 := (m.upC 56 0 [58, 60] (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2942 := (m.upC 56 0 [60, 48] (by decide))
  have Z2943 := (m.upC 56 0 [60, 40] (by decide))
  have Z2944 := (m.upC 56 0 [60, 24] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2946 := (m.upC 56 0 [48, 24] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2949 := (m.upC 56 1 [57, 58] (by decide))
  have Z2950 := (m.upC 56 1 [57, 60] (by decide))
  have Z2951 := (m.upC 56 1 [57, 48] (by decide))
  have Z2952 := (m.upC 56 1 [57, 40] (by decide))
  have Z2953 := (m.upC 56 1 [57, 24] (by decide))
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
  have Z2970 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3032 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3034 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3047 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3080 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3129 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3130 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3131 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3155 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3157 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3183 := (m.upC 61 0 [60, 29] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3197 := (m.upC 61 1 [60, 53] (by decide))
  have Z3198 := (m.upC 61 1 [60, 45] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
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
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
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
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3627 := (m.bitC 32 3 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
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
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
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
  have Z4045 := (m.poolC true [11, 62] [2] 0 0 (by decide))
  have Z4046 := (m.poolC true [11, 62] [2] 1 0 (by decide))
  have Z4047 := (m.poolC true [11, 62] [4] 0 0 (by decide))
  have Z4048 := (m.poolC true [11, 62] [4] 0 1 (by decide))
  have Z4733 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [11, 13, 52] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [11, 19, 44] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [11, 19, 50] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [11, 19, 52] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [11, 21, 50] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [11, 21, 52] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [11, 25, 52] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [11, 26, 52] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [11, 28, 52] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [11, 31, 50] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [11, 31, 52] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [11, 37, 50] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [11, 50, 52] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [11, 50, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [11, 50, 62] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [11, 52, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [11, 52, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [19, 21, 52] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [19, 25, 50] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [19, 28, 50] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [19, 28, 52] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [19, 41, 52] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [19, 52, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [21, 42, 52] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [37, 52, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 52, 62] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 52, 55] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 52, 62] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 52, 55] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 52, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [52, 55, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z6004 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 36] [57] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [60] 0 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6104 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6115 := (m.poolC false [9, 17] [60] 0 0 (by decide))
  have Z6120 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6128 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6146 := (m.poolC false [9, 36] [57] 1 0 (by decide))
  have Z6148 := (m.poolC false [9, 36] [60] 0 1 (by decide))
  have Z6154 := (m.poolC false [9, 43] [57] 1 0 (by decide))
  have Z6156 := (m.poolC false [9, 43] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6210 := (m.poolC false [10, 36] [57] 1 0 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6240 := (m.poolC false [12, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6264 := (m.poolC false [12, 33] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [12, 34] [60] 0 1 (by decide))
  have Z6270 := (m.poolC false [12, 36] [57] 1 0 (by decide))
  have Z6271 := (m.poolC false [12, 36] [60] 0 0 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [12, 51] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6308 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6320 := (m.poolC false [15, 33] [60] 0 1 (by decide))
  have Z6324 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6326 := (m.poolC false [15, 36] [57] 1 0 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6336 := (m.poolC false [15, 43] [60] 0 1 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6344 := (m.poolC false [15, 51] [60] 0 1 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6376 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 36] [57] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6420 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 36] [57] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6436 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6464 := (m.poolC false [20, 33] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6470 := (m.poolC false [20, 36] [57] 1 0 (by decide))
  have Z6471 := (m.poolC false [20, 36] [60] 0 0 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6480 := (m.poolC false [20, 43] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6488 := (m.poolC false [20, 51] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6504 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6510 := (m.poolC false [23, 36] [57] 1 0 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6520 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6578 := (m.poolC false [30, 36] [57] 1 0 (by decide))
  have Z6579 := (m.poolC false [30, 36] [60] 0 0 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [30, 43] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [30, 51] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6606 := (m.poolC false [33, 36] [57] 1 0 (by decide))
  have Z6616 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [33, 46] [60] 0 1 (by decide))
  have Z6628 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6648 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [36, 43] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [36, 51] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6700 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [46, 51] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6712 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 12, 46] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 36] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 30, 36] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 36, 54] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 12, 46] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 36] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 17, 54] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 36] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 36, 54] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 36] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 36] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [10, 17, 30] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [10, 17, 46] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 23, 36] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 36] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [10, 33, 46] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 36] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [12, 17, 46] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 23, 36] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 36] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [12, 33, 36] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [12, 33, 46] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [12, 34, 46] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 36, 43] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 36, 46] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 36, 51] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 36, 54] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 36] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 46] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 36] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 20, 33] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 20, 36] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 23, 36] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 36] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 36] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 36] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 36, 46] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 36, 54] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 30] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 46] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 20, 46] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 30, 33] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 30, 36] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 36, 46] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 23, 36] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 36] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 36, 43] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 36, 46] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [20, 30, 33] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 30, 36] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [20, 30, 43] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [20, 30, 46] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 30, 54] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [20, 34, 43] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [20, 36, 43] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [20, 36, 46] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [20, 36, 54] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [23, 30, 33] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [23, 30, 36] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [23, 33, 36] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [23, 34, 36] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [23, 36, 43] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [23, 36, 46] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [23, 36, 54] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [30, 33, 36] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [30, 33, 54] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [30, 34, 36] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 36, 43] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [30, 36, 46] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [30, 36, 51] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 43, 54] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 54] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  intro h12 h28 h36 h46 h54 h63 h64 h76 h79 h82 h87 h94 h100 h104 h114 h127 h128
  have u12 := negOk (f:=f) (i:=12) (fun eq => h12 ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := negOk (f:=f) (i:=54) (fun eq => h54 ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := negOk (f:=f) (i:=63) (fun eq => h63 ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u92 := (R u28 Z1394 28)
  have u40 := (R u104 Z2030 104)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u3 := (R (R (R (R Z4045 u12 12) u63 63) u76 76) u127 127)
  have u67 := (R (R (R (R Z4046 u12 12) u63 63) u76 76) u127 127)
  have u5 := (R (R (R (R Z4047 u12 12) u63 63) u76 76) u127 127)
  have u69 := (R (R (R (R Z4048 u12 12) u63 63) u76 76) u127 127)
  have u50 := (R (R (R (R (R Z4893 u12 12) u63 63) u76 76) u114 114) u127 127)
  have u58 := (R u62 (R u57 (R u50 Z2970 50) 57) 62)
  have good : Claims4 f s32062 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z3841,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R (R Z1070 u69 69) u87 87),(R (R Z5326 u63 63) u127 127),(R (R Z1070 u69 69) u87 87),(R (R Z1070 u69 69) u87 87)⟩,⟨(R u104 Z1951 104),Z6488,(R u104 Z1951 104),(R u104 Z1951 104)⟩,⟨Z2771,Z7652,Z2771,Z2771⟩⟩,⟨⟨(R (R (R u71 (R (R Z333 u67 67) u69 69) 71) u79 79) u87 87),(R (R Z4794 u12 12) u76 76),(R (R (R u71 (R (R Z333 u67 67) u69 69) 71) u79 79) u87 87),(R (R (R u71 (R (R Z333 u67 67) u69 69) 71) u79 79) u87 87)⟩,⟨(R u121 Z1270 121),Z5549,(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R (R Z2162 u46 46) u58 58),Z6811,(R (R Z2162 u46 46) u58 58),(R (R Z2162 u46 46) u58 58)⟩,(R u121 Z2963 121)⟩,⟨⟨Z609,(R (R Z4899 u12 12) u76 76),Z609,Z609⟩,⟨(R Z1497 u94 94),(R (R Z5836 u63 63) u127 127),(R Z1497 u94 94),(R Z1497 u94 94)⟩,⟨Z2342,Z7005,Z2342,Z2342⟩,Z3385⟩,⟨⟨(R u1 Z827 1),(R (R Z5126 u63 63) u127 127),(R u1 Z827 1),(R u1 Z827 1)⟩,⟨(R u50 Z1732 50),Z6184,(R u50 Z1732 50),(R u50 Z1732 50)⟩,⟨Z2623,Z7386,Z2623,Z2623⟩,Z3611⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3879,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1106,(R (R Z5381 u63 63) u127 127),Z1106,Z1106⟩,⟨(R u7 Z1995 7),Z6588,(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R Z2851 u63 63),Z7683,(R Z2851 u63 63),(R Z2851 u63 63)⟩⟩,⟨⟨(R u104 (R u71 Z369 71) 104),(R (R Z4813 u12 12) u76 76),(R u104 (R u71 Z369 71) 104),(R u104 (R u71 Z369 71) 104)⟩,⟨(R (R (R Z1340 u82 82) u92 92) u94 94),(R (R Z5586 u63 63) u127 127),(R (R (R Z1340 u82 82) u92 92) u94 94),(R (R (R Z1340 u82 82) u92 92) u94 94)⟩,⟨Z2207,Z6859,Z2207,Z2207⟩,(R u121 Z3059 121)⟩,⟨⟨Z657,Z4938,Z657,Z657⟩,⟨Z1574,Z5960,Z1574,Z1574⟩,⟨Z2401,Z7101,Z2401,Z2401⟩,Z3443⟩,⟨⟨(R Z943 u3 3),Z5206,(R Z943 u3 3),(R Z943 u3 3)⟩,⟨Z1803,Z6270,Z1803,Z1803⟩,⟨Z2652,Z7468,Z2652,Z2652⟩,Z3672⟩⟩,⟨⟨⟨(R (R Z188 u67 67) u76 76),(R (R Z4752 u12 12) u76 76),(R (R Z188 u67 67) u76 76),(R (R Z188 u67 67) u76 76)⟩,⟨(R u7 Z1149 7),Z5423,(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R u104 Z2070 104),Z6700,(R u104 Z2070 104),(R u104 Z2070 104)⟩,⟨Z2905,Z7776,Z2905,Z2905⟩⟩,⟨⟨Z440,(R (R (R (R Z4837 u12 12) u63 63) u76 76) u127 127),Z440,Z440⟩,⟨(R Z1388 u92 92),Z5715,(R Z1388 u92 92),(R Z1388 u92 92)⟩,⟨Z2241,Z6888,Z2241,Z2241⟩,(R u126 (R u121 Z3157 121) 126)⟩,⟨⟨(R u7 Z707 7),(R (R Z4978 u63 63) u127 127),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1620,Z6028,Z1620,Z1620⟩,⟨(R (R (R Z2475 u40 40) u46 46) u64 64),Z7196,(R (R (R Z2475 u40 40) u46 46) u64 64),(R (R (R Z2475 u40 40) u46 46) u64 64)⟩,Z3500⟩,⟨⟨(R u28 Z978 28),Z5238,(R u28 Z978 28),(R u28 Z978 28)⟩,⟨(R u36 Z1834 36),Z6340,(R u36 Z1834 36),(R u36 Z1834 36)⟩,⟨(R u36 Z2672 36),(R Z7518 u82 82),(R u36 Z2672 36),(R u36 Z2672 36)⟩,Z3759⟩⟩,⟨⟨⟨Z291,(R (R Z4771 u12 12) u76 76),Z291,Z291⟩,⟨Z1226,(R (R Z5502 u63 63) u127 127),Z1226,Z1226⟩,⟨(R u121 Z2115 121),Z6757,(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨(R u57 Z2946 57),Z7814,(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨Z491,(R (R Z4869 u12 12) u76 76),Z491,Z491⟩,⟨(R u28 (R Z1415 u12 12) 28),(R (R Z5787 u63 63) u127 127),(R u28 (R Z1415 u12 12) 28),(R u28 (R Z1415 u12 12) 28)⟩,⟨(R Z2289 u100 100),Z6940,(R Z2289 u100 100),(R Z2289 u100 100)⟩,Z3331⟩,⟨⟨(R Z780 u12 12),Z5059,(R Z780 u12 12),(R Z780 u12 12)⟩,⟨(R u65 Z1692 65),Z6104,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u57 Z2521 57),Z7288,(R u57 Z2521 57),(R u57 Z2521 57)⟩,Z3550⟩,⟨⟨(R (R Z1017 u82 82) u92 92),Z5287,(R (R Z1017 u82 82) u92 92),(R (R Z1017 u82 82) u92 92)⟩,⟨Z1902,Z6424,Z1902,Z1902⟩,⟨Z2719,Z7599,Z2719,Z2719⟩,Z3821⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3860,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R (R Z1075 u69 69) u87 87),Z5332,(R (R Z1075 u69 69) u87 87),(R (R Z1075 u69 69) u87 87)⟩,⟨(R u104 Z1961 104),Z6508,(R u104 Z1961 104),(R u104 Z1961 104)⟩,⟨(R u126 Z2812 126),Z7659,(R u126 Z2812 126),(R u126 Z2812 126)⟩⟩,⟨⟨(R u7 Z337 7),(R (R (R (R Z4798 u12 12) u63 63) u76 76) u127 127),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R u121 Z1277 121),Z5564,(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2173,Z6818,Z2173,Z2173⟩,(R u126 (R u121 Z2998 121) 126)⟩,⟨⟨(R Z621 u5 5),(R (R (R (R Z4903 u12 12) u63 63) u76 76) u127 127),(R Z621 u5 5),(R Z621 u5 5)⟩,⟨(R u62 Z1507 62),Z5847,(R u62 Z1507 62),(R u62 Z1507 62)⟩,⟨Z2347,Z7025,Z2347,Z2347⟩,Z3412⟩,⟨⟨(R u65 Z854 65),Z5157,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R (R Z1761 u100 100) u114 114),Z6210,(R (R Z1761 u100 100) u114 114),(R (R Z1761 u100 100) u114 114)⟩,⟨Z2631,(R Z7405 u82 82),Z2631,Z2631⟩,Z3644⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R Z4735 u12 12) u76 76),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R Z1126 u94 94),Z5401,(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨(R u104 (R u71 Z2010 71) 104),Z6606,(R u104 (R u71 Z2010 71) 104),(R u104 (R u71 Z2010 71) 104)⟩,⟨Z2863,Z7705,Z2863,Z2863⟩⟩,⟨⟨(R u1 Z392 1),(R (R Z4822 u12 12) u76 76),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u28 Z1347 28),(R (R Z5607 u63 63) u127 127),(R u28 Z1347 28),(R u28 Z1347 28)⟩,⟨Z2222,Z6865,Z2222,Z2222⟩,(R (R Z3092 u58 58) u64 64)⟩,⟨⟨Z679,Z4948,Z679,Z679⟩,⟨Z1580,(R Z5976 u82 82),Z1580,Z1580⟩,⟨(R Z2426 u63 63),Z7122,(R Z2426 u63 63),(R Z2426 u63 63)⟩,Z3456⟩,⟨⟨(R (R Z964 u67 67) u87 87),(R (R Z5221 u63 63) u127 127),(R (R Z964 u67 67) u87 87),(R (R Z964 u67 67) u87 87)⟩,⟨(R (R Z1814 u67 67) u100 100),Z6288,(R (R Z1814 u67 67) u100 100),(R (R Z1814 u67 67) u100 100)⟩,⟨Z2658,(R Z7492 u82 82),Z2658,Z2658⟩,Z3708⟩⟩,⟨⟨⟨(R (R (R Z192 u67 67) u76 76) u100 100),(R (R Z4758 u12 12) u76 76),(R (R (R Z192 u67 67) u76 76) u100 100),(R (R (R Z192 u67 67) u76 76) u100 100)⟩,⟨Z1197,Z5434,Z1197,Z1197⟩,⟨(R u104 (R Z2077 u100 100) 104),Z6713,(R u104 (R Z2077 u100 100) 104),(R u104 (R Z2077 u100 100) 104)⟩,⟨(R u104 Z2916 104),Z7784,(R u104 Z2916 104),(R u104 Z2916 104)⟩⟩,⟨⟨(R Z464 u12 12),(R (R Z4854 u12 12) u76 76),(R Z464 u12 12),(R Z464 u12 12)⟩,⟨(R Z1392 u92 92),Z5754,(R Z1392 u92 92),(R Z1392 u92 92)⟩,⟨Z2245,Z6893,Z2245,Z2245⟩,(R u126 Z3198 126)⟩,⟨⟨(R u7 Z716 7),Z4987,(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R (R (R Z1654 u92 92) u94 94) u128 128),Z6036,(R (R (R Z1654 u92 92) u94 94) u128 128),(R (R (R Z1654 u92 92) u94 94) u128 128)⟩,⟨(R u104 Z2485 104),(R Z7212 u82 82),(R u104 Z2485 104),(R u104 Z2485 104)⟩,Z3506⟩,⟨⟨Z982,Z5244,Z982,Z982⟩,⟨Z1871,(R Z6356 u82 82),Z1871,Z1871⟩,⟨(R u50 (R u36 Z2680 36) 50),(R Z7539 u82 82),(R u50 (R u36 Z2680 36) 50),(R u50 (R u36 Z2680 36) 50)⟩,Z3763⟩⟩,⟨⟨⟨(R Z295 u69 69),(R (R Z4777 u12 12) u76 76),(R Z295 u69 69),(R Z295 u69 69)⟩,⟨(R Z1230 u87 87),Z5510,(R Z1230 u87 87),(R Z1230 u87 87)⟩,⟨(R u121 Z2123 121),Z6776,(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u121 Z2951 121),Z7828,(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨(R (R Z517 u3 3) u12 12),(R (R Z4876 u12 12) u76 76),(R (R Z517 u3 3) u12 12),(R (R Z517 u3 3) u12 12)⟩,⟨Z1455,Z5798,Z1455,Z1455⟩,⟨(R (R Z2293 u76 76) u100 100),(R Z6953 u82 82),(R (R Z2293 u76 76) u100 100),(R (R Z2293 u76 76) u100 100)⟩,Z3351⟩,⟨⟨Z798,(R (R Z5072 u63 63) u127 127),Z798,Z798⟩,⟨(R u65 Z1700 65),Z6120,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u121 Z2550 121),Z7326,(R u121 Z2550 121),(R u121 Z2550 121)⟩,Z3570⟩,⟨⟨(R (R Z1022 u82 82) u92 92),Z5294,(R (R Z1022 u82 82) u92 92),(R (R Z1022 u82 82) u92 92)⟩,⟨Z1909,Z6440,Z1909,Z1909⟩,⟨Z2738,Z7608,Z2738,Z2738⟩,Z3825⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3866,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1079,Z5344,Z1079,Z1079⟩,⟨(R u104 Z1966 104),Z6524,(R u104 Z1966 104),(R u104 Z1966 104)⟩,⟨Z2825,Z7665,Z2825,Z2825⟩⟩,⟨⟨(R u71 Z361 71),(R (R Z4803 u12 12) u76 76),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨Z1288,Z5569,Z1288,Z1288⟩,⟨Z2183,Z6833,Z2183,Z2183⟩,(R u57 Z3022 57)⟩,⟨⟨Z635,(R (R Z4920 u63 63) u127 127),Z635,Z635⟩,⟨(R u62 Z1515 62),Z5863,(R u62 Z1515 62),(R u62 Z1515 62)⟩,⟨(R u126 Z2384 126),Z7062,(R u126 Z2384 126),(R u126 Z2384 126)⟩,Z3418⟩,⟨⟨(R u50 Z879 50),Z5185,(R u50 Z879 50),(R u50 Z879 50)⟩,⟨(R u36 Z1768 36),Z6236,(R u36 Z1768 36),(R u36 Z1768 36)⟩,⟨Z2640,Z7428,Z2640,Z2640⟩,Z3651⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R Z4742 u12 12) u76 76),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u7 Z1135 7),(R (R Z5414 u63 63) u127 127),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u71 Z2018 71),Z6632,(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R (R Z2875 u87 87) u127 127),Z7714,(R (R Z2875 u87 87) u127 127),(R (R Z2875 u87 87) u127 127)⟩⟩,⟨⟨(R u65 Z421 65),(R (R Z4828 u12 12) u76 76),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1358,(R (R Z5624 u63 63) u127 127),Z1358,Z1358⟩,⟨Z2233,Z6873,Z2233,Z2233⟩,(R Z3121 u92 92)⟩,⟨⟨Z691,(R (R Z4965 u63 63) u127 127),Z691,Z691⟩,⟨(R (R (R Z1604 u79 79) u87 87) u127 127),Z5996,(R (R (R Z1604 u79 79) u87 87) u127 127),(R (R (R Z1604 u79 79) u87 87) u127 127)⟩,⟨Z2438,Z7148,Z2438,Z2438⟩,Z3471⟩,⟨⟨(R (R Z969 u67 67) u87 87),Z5227,(R (R Z969 u67 67) u87 87),(R (R Z969 u67 67) u87 87)⟩,⟨(R u36 Z1820 36),Z6304,(R u36 Z1820 36),(R u36 Z1820 36)⟩,⟨Z2662,(R Z7506 u82 82),Z2662,Z2662⟩,Z3715⟩⟩,⟨⟨⟨Z267,(R (R Z4763 u12 12) u76 76),Z267,Z267⟩,⟨Z1207,(R (R Z5472 u63 63) u127 127),Z1207,Z1207⟩,⟨(R u104 (R Z2082 u100 100) 104),Z6723,(R u104 (R Z2082 u100 100) 104),(R u104 (R Z2082 u100 100) 104)⟩,⟨(R Z2926 u128 128),Z7793,(R Z2926 u128 128),(R Z2926 u128 128)⟩⟩,⟨⟨Z483,(R (R Z4860 u12 12) u76 76),Z483,Z483⟩,⟨(R u28 Z1398 28),Z5770,(R u28 Z1398 28),(R u28 Z1398 28)⟩,⟨(R u36 Z2253 36),Z6898,(R u36 Z2253 36),(R u36 Z2253 36)⟩,Z3318⟩,⟨⟨(R u7 Z723 7),Z5032,(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1659,Z6052,Z1659,Z1659⟩,⟨Z2493,Z7242,Z2493,Z2493⟩,Z3522⟩,⟨⟨(R u28 Z987 28),Z5270,(R u28 Z987 28),(R u28 Z987 28)⟩,⟨Z1888,(R Z6378 u82 82),Z1888,Z1888⟩,⟨Z2699,(R Z7548 u82 82),Z2699,Z2699⟩,Z3780⟩⟩,⟨⟨⟨(R u7 Z304 7),(R (R Z4782 u12 12) u76 76),(R u7 Z304 7),(R u7 Z304 7)⟩,⟨Z1235,Z5514,Z1235,Z1235⟩,⟨Z2131,(R Z6793 u82 82),Z2131,Z2131⟩,(R u121 Z2955 121)⟩,⟨⟨(R (R (R Z540 u67 67) u76 76) u79 79),(R (R Z4886 u12 12) u76 76),(R (R (R Z540 u67 67) u76 76) u79 79),(R (R (R Z540 u67 67) u76 76) u79 79)⟩,⟨Z1469,(R (R Z5813 u63 63) u127 127),Z1469,Z1469⟩,⟨Z2308,Z6976,Z2308,Z2308⟩,Z3357⟩,⟨⟨(R (R Z806 u76 76) u79 79),Z5083,(R (R Z806 u76 76) u79 79),(R (R Z806 u76 76) u79 79)⟩,⟨Z1712,Z6146,Z1712,Z1712⟩,⟨(R (R (R u50 Z2581 50) u54 54) u58 58),Z7366,(R (R (R u50 Z2581 50) u54 54) u58 58),(R (R (R u50 Z2581 50) u54 54) u58 58)⟩,Z3586⟩,⟨⟨Z1034,Z5305,Z1034,Z1034⟩,⟨(R Z1920 u69 69),Z6460,(R Z1920 u69 69),(R Z1920 u69 69)⟩,⟨Z2757,Z7619,Z2757,Z2757⟩,Z3829⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3875,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z1088,(R (R Z5372 u63 63) u127 127),Z1088,Z1088⟩,⟨Z1977,Z6576,Z1977,Z1977⟩,⟨Z2837,Z7674,Z2837,Z2837⟩⟩,⟨⟨(R u71 Z365 71),(R (R Z4809 u12 12) u76 76),(R u71 Z365 71),(R u71 Z365 71)⟩,⟨(R u28 Z1302 28),(R (R Z5580 u63 63) u127 127),(R u28 Z1302 28),(R u28 Z1302 28)⟩,⟨Z2188,Z6852,Z2188,Z2188⟩,(R u121 Z3046 121)⟩,⟨⟨(R (R Z651 u69 69) u79 79),Z4924,(R (R Z651 u69 69) u79 79),(R (R Z651 u69 69) u79 79)⟩,⟨(R u62 Z1520 62),(R (R Z5870 u63 63) u127 127),(R u62 Z1520 62),(R u62 Z1520 62)⟩,⟨(R u126 Z2391 126),Z7078,(R u126 Z2391 126),(R u126 Z2391 126)⟩,Z3427⟩,⟨⟨(R Z938 u3 3),Z5195,(R Z938 u3 3),(R Z938 u3 3)⟩,⟨Z1777,Z6252,Z1777,Z1777⟩,⟨Z2646,Z7457,Z2646,Z2646⟩,Z3663⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R Z4748 u12 12) u76 76),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u7 Z1143 7),Z5418,(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R u71 Z2023 71),Z6660,(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨Z2885,Z7770,Z2885,Z2885⟩⟩,⟨⟨(R u65 Z428 65),(R (R Z4833 u12 12) u76 76),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1384,(R (R Z5649 u63 63) u127 127),Z1384,Z1384⟩,⟨Z2237,Z6884,Z2237,Z2237⟩,(R u62 (R u57 Z3130 57) 62)⟩,⟨⟨(R Z701 u94 94),Z4971,(R Z701 u94 94),(R Z701 u94 94)⟩,⟨(R u28 Z1611 28),Z6008,(R u28 Z1611 28),(R u28 Z1611 28)⟩,⟨(R (R Z2452 u79 79) u127 127),Z7167,(R (R Z2452 u79 79) u127 127),(R (R Z2452 u79 79) u127 127)⟩,Z3489⟩,⟨⟨Z973,Z5233,Z973,Z973⟩,⟨(R u36 Z1827 36),Z6324,(R u36 Z1827 36),(R u36 Z1827 36)⟩,⟨Z2666,(R Z7513 u82 82),Z2666,Z2666⟩,Z3739⟩⟩,⟨⟨⟨Z287,(R (R (R (R Z4767 u12 12) u63 63) u76 76) u127 127),Z287,Z287⟩,⟨Z1222,Z5484,Z1222,Z1222⟩,⟨(R u57 Z2091 57),(R Z6734 u82 82),(R u57 Z2091 57),(R u57 Z2091 57)⟩,⟨(R u57 Z2942 57),Z7802,(R u57 Z2942 57),(R u57 Z2942 57)⟩⟩,⟨⟨(R Z487 u76 76),(R (R Z4865 u12 12) u76 76),(R Z487 u76 76),(R Z487 u76 76)⟩,⟨(R u28 Z1405 28),(R (R Z5782 u63 63) u127 127),(R u28 Z1405 28),(R u28 Z1405 28)⟩,⟨Z2269,(R Z6918 u82 82),Z2269,Z2269⟩,Z3322⟩,⟨⟨Z772,Z5052,Z772,Z772⟩,⟨(R u1 Z1674 1),Z6076,(R u1 Z1674 1),(R u1 Z1674 1)⟩,⟨Z2507,Z7269,Z2507,Z2507⟩,Z3545⟩,⟨⟨Z1002,Z5275,Z1002,Z1002⟩,⟨(R Z1897 u5 5),Z6404,(R Z1897 u5 5),(R Z1897 u5 5)⟩,⟨(R (R Z2715 u100 100) u114 114),Z7572,(R (R Z2715 u100 100) u114 114),(R (R Z2715 u100 100) u114 114)⟩,Z3801⟩⟩,⟨⟨⟨(R u7 Z315 7),(R (R Z4789 u12 12) u76 76),(R u7 Z315 7),(R u7 Z315 7)⟩,⟨(R u57 Z1250 57),(R (R Z5520 u63 63) u127 127),(R u57 Z1250 57),(R u57 Z1250 57)⟩,⟨(R (R Z2157 u46 46) u58 58),(R Z6800 u82 82),(R (R Z2157 u46 46) u58 58),(R (R Z2157 u46 46) u58 58)⟩,(R u121 Z2959 121)⟩,⟨⟨(R (R Z545 u67 67) u79 79),(R (R Z4895 u12 12) u76 76),(R (R Z545 u67 67) u79 79),(R (R Z545 u67 67) u79 79)⟩,⟨Z1485,Z5830,Z1485,Z1485⟩,⟨(R Z2318 u46 46),Z6986,(R Z2318 u46 46),(R Z2318 u46 46)⟩,Z3376⟩,⟨⟨Z811,Z5105,Z811,Z811⟩,⟨(R u36 Z1723 36),Z6168,(R u36 Z1723 36),(R u36 Z1723 36)⟩,⟨(R (R (R u50 Z2586 50) u54 54) u58 58),Z7377,(R (R (R u50 Z2586 50) u54 54) u58 58),(R (R (R u50 Z2586 50) u54 54) u58 58)⟩,Z3606⟩,⟨⟨(R Z1048 u5 5),(R (R Z5309 u63 63) u127 127),(R Z1048 u5 5),(R Z1048 u5 5)⟩,⟨Z1924,Z6471,Z1924,Z1924⟩,⟨Z2766,Z7628,Z2766,Z2766⟩,Z3835⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3854,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R (R Z1072 u69 69) u87 87),Z5327,(R (R Z1072 u69 69) u87 87),(R (R Z1072 u69 69) u87 87)⟩,⟨(R u104 Z1953 104),Z6492,(R u104 Z1953 104),(R u104 Z1953 104)⟩,⟨(R u126 Z2800 126),Z7654,(R u126 Z2800 126),(R u126 Z2800 126)⟩⟩,⟨⟨Z334,(R (R Z4795 u12 12) u76 76),Z334,Z334⟩,⟨(R u121 Z1271 121),(R (R Z5550 u63 63) u127 127),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2163,Z6812,Z2163,Z2163⟩,(R u121 Z2964 121)⟩,⟨⟨Z615,(R (R (R (R Z4900 u12 12) u63 63) u76 76) u127 127),Z615,Z615⟩,⟨(R Z1498 u94 94),(R (R Z5837 u63 63) u127 127),(R Z1498 u94 94),(R Z1498 u94 94)⟩,⟨Z2344,Z7010,Z2344,Z2344⟩,Z3386⟩,⟨⟨(R u65 Z849 65),Z5138,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1743,Z6188,Z1743,Z1743⟩,⟨Z2625,Z7387,Z2625,Z2625⟩,Z3613⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3881,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1118,(R (R Z5389 u63 63) u127 127),Z1118,Z1118⟩,⟨(R u7 Z1996 7),Z6592,(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨Z2852,Z7697,Z2852,Z2852⟩⟩,⟨⟨(R u104 (R u71 Z370 71) 104),(R (R Z4816 u12 12) u76 76),(R u104 (R u71 Z370 71) 104),(R u104 (R u71 Z370 71) 104)⟩,⟨Z1341,Z5598,Z1341,Z1341⟩,⟨Z2210,Z6861,Z2210,Z2210⟩,(R u121 Z3060 121)⟩,⟨⟨Z663,Z4941,Z663,Z663⟩,⟨(R Z1577 u63 63),Z5964,(R Z1577 u63 63),(R Z1577 u63 63)⟩,⟨Z2402,Z7103,Z2402,Z2402⟩,Z3445⟩,⟨⟨Z945,(R (R Z5207 u63 63) u127 127),Z945,Z945⟩,⟨Z1805,Z6271,Z1805,Z1805⟩,⟨Z2655,Z7476,Z2655,Z2655⟩,Z3675⟩⟩,⟨⟨⟨(R (R (R Z189 u67 67) u76 76) u100 100),(R (R Z4753 u12 12) u76 76),(R (R (R Z189 u67 67) u76 76) u100 100),(R (R (R Z189 u67 67) u76 76) u100 100)⟩,⟨Z1182,Z5426,Z1182,Z1182⟩,⟨(R u104 Z2071 104),Z6704,(R u104 Z2071 104),(R u104 Z2071 104)⟩,⟨(R u104 Z2910 104),Z7778,(R u104 Z2910 104),(R u104 Z2910 104)⟩⟩,⟨⟨Z459,(R (R Z4849 u12 12) u76 76),Z459,Z459⟩,⟨(R Z1389 u92 92),(R (R Z5716 u63 63) u127 127),(R Z1389 u92 92),(R Z1389 u92 92)⟩,⟨Z2242,Z6889,Z2242,Z2242⟩,(R u62 Z3183 62)⟩,⟨⟨(R u7 Z710 7),Z4981,(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R u28 Z1623 28),Z6030,(R u28 Z1623 28),(R u28 Z1623 28)⟩,⟨(R (R Z2477 u46 46) u64 64),(R Z7202 u82 82),(R (R Z2477 u46 46) u64 64),(R (R Z2477 u46 46) u64 64)⟩,Z3501⟩,⟨⟨(R u28 Z979 28),Z5239,(R u28 Z979 28),(R u28 Z979 28)⟩,⟨(R u36 Z1838 36),Z6344,(R u36 Z1838 36),(R u36 Z1838 36)⟩,⟨(R u36 Z2674 36),(R Z7520 u82 82),(R u36 Z2674 36),(R u36 Z2674 36)⟩,Z3760⟩⟩,⟨⟨⟨Z292,(R (R Z4774 u12 12) u76 76),Z292,Z292⟩,⟨Z1227,(R (R Z5505 u63 63) u127 127),Z1227,Z1227⟩,⟨(R u121 Z2117 121),Z6758,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R (R u57 Z2948 57) u58 58),Z7817,(R (R u57 Z2948 57) u58 58),(R (R u57 Z2948 57) u58 58)⟩⟩,⟨⟨(R Z492 u76 76),(R (R Z4873 u12 12) u76 76),(R Z492 u76 76),(R Z492 u76 76)⟩,⟨(R u28 (R Z1419 u12 12) 28),(R (R Z5788 u63 63) u127 127),(R u28 (R Z1419 u12 12) 28),(R u28 (R Z1419 u12 12) 28)⟩,⟨(R (R Z2290 u76 76) u100 100),(R Z6950 u82 82),(R (R Z2290 u76 76) u100 100),(R (R Z2290 u76 76) u100 100)⟩,Z3335⟩,⟨⟨Z782,Z5066,Z782,Z782⟩,⟨(R u65 Z1694 65),Z6108,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u121 Z2544 121),Z7301,(R u121 Z2544 121),(R u121 Z2544 121)⟩,Z3566⟩,⟨⟨(R (R Z1018 u82 82) u92 92),Z5288,(R (R Z1018 u82 82) u92 92),(R (R Z1018 u82 82) u92 92)⟩,⟨Z1903,Z6426,Z1903,Z1903⟩,⟨Z2731,Z7601,Z2731,Z2731⟩,Z3822⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3861,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z1076,Z5336,Z1076,Z1076⟩,⟨(R u104 Z1962 104),Z6510,(R u104 Z1962 104),(R u104 Z1962 104)⟩,⟨(R u126 Z2813 126),Z7660,(R u126 Z2813 126),(R u126 Z2813 126)⟩⟩,⟨⟨(R u7 Z339 7),(R (R Z4799 u12 12) u76 76),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R u121 Z1279 121),(R (R Z5565 u63 63) u127 127),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2175,Z6821,Z2175,Z2175⟩,Z3018⟩,⟨⟨(R Z625 u5 5),Z4904,(R Z625 u5 5),(R Z625 u5 5)⟩,⟨(R u62 Z1509 62),(R (R Z5849 u63 63) u127 127),(R u62 Z1509 62),(R u62 Z1509 62)⟩,⟨(R u126 Z2377 126),Z7047,(R u126 Z2377 126),(R u126 Z2377 126)⟩,Z3413⟩,⟨⟨(R u65 Z856 65),(R (R Z5164 u63 63) u127 127),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R (R Z1762 u100 100) u114 114),Z6212,(R (R Z1762 u100 100) u114 114),(R (R Z1762 u100 100) u114 114)⟩,⟨Z2632,(R Z7408 u82 82),Z2632,Z2632⟩,Z3645⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R Z4736 u12 12) u76 76),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R (R Z1127 u82 82) u94 94),(R (R Z5402 u63 63) u127 127),(R (R Z1127 u82 82) u94 94),(R (R Z1127 u82 82) u94 94)⟩,⟨(R u104 (R u71 Z2012 71) 104),Z6616,(R u104 (R u71 Z2012 71) 104),(R u104 (R u71 Z2012 71) 104)⟩,⟨(R Z2872 u127 127),Z7706,(R Z2872 u127 127),(R Z2872 u127 127)⟩⟩,⟨⟨(R u1 Z398 1),(R (R Z4824 u12 12) u76 76),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u28 Z1349 28),Z5608,(R u28 Z1349 28),(R u28 Z1349 28)⟩,⟨Z2224,Z6867,Z2224,Z2224⟩,Z3105⟩,⟨⟨Z680,Z4950,Z680,Z680⟩,⟨(R (R Z1600 u79 79) u87 87),Z5980,(R (R Z1600 u79 79) u87 87),(R (R Z1600 u79 79) u87 87)⟩,⟨(R Z2427 u63 63),Z7124,(R Z2427 u63 63),(R Z2427 u63 63)⟩,Z3458⟩,⟨⟨(R (R Z966 u67 67) u87 87),Z5222,(R (R Z966 u67 67) u87 87),(R (R Z966 u67 67) u87 87)⟩,⟨(R (R Z1815 u67 67) u100 100),Z6292,(R (R Z1815 u67 67) u100 100),(R (R Z1815 u67 67) u100 100)⟩,⟨Z2659,(R Z7495 u82 82),Z2659,Z2659⟩,Z3710⟩⟩,⟨⟨⟨(R (R Z193 u76 76) u100 100),(R (R Z4759 u12 12) u76 76),(R (R Z193 u76 76) u100 100),(R (R Z193 u76 76) u100 100)⟩,⟨Z1198,Z5435,Z1198,Z1198⟩,⟨(R u104 (R Z2078 u100 100) 104),(R Z6717 u82 82),(R u104 (R Z2078 u100 100) 104),(R u104 (R Z2078 u100 100) 104)⟩,⟨Z2917,Z7785,Z2917,Z2917⟩⟩,⟨⟨Z472,(R (R Z4857 u12 12) u76 76),Z472,Z472⟩,⟨Z1393,Z5757,Z1393,Z1393⟩,⟨(R u36 Z2247 36),Z6894,(R u36 Z2247 36),(R u36 Z2247 36)⟩,(R u126 Z3207 126)⟩,⟨⟨(R u7 Z719 7),Z4988,(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R (R (R Z1655 u92 92) u94 94) u128 128),Z6040,(R (R (R Z1655 u92 92) u94 94) u128 128),(R (R (R Z1655 u92 92) u94 94) u128 128)⟩,⟨Z2487,Z7221,Z2487,Z2487⟩,Z3517⟩,⟨⟨Z983,(R (R Z5246 u63 63) u127 127),Z983,Z983⟩,⟨Z1876,(R Z6360 u82 82),Z1876,Z1876⟩,⟨(R u50 Z2681 50),(R Z7540 u82 82),(R u50 Z2681 50),(R u50 Z2681 50)⟩,Z3775⟩⟩,⟨⟨⟨(R Z296 u69 69),(R (R Z4779 u12 12) u76 76),(R Z296 u69 69),(R Z296 u69 69)⟩,⟨(R Z1231 u87 87),Z5511,(R Z1231 u87 87),(R Z1231 u87 87)⟩,⟨(R u121 Z2125 121),(R Z6779 u82 82),(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u121 Z2952 121),Z7829,(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨(R (R Z518 u3 3) u12 12),(R (R Z4881 u12 12) u76 76),(R (R Z518 u3 3) u12 12),(R (R Z518 u3 3) u12 12)⟩,⟨Z1459,Z5800,Z1459,Z1459⟩,⟨(R (R Z2294 u76 76) u100 100),(R Z6955 u82 82),(R (R Z2294 u76 76) u100 100),(R (R Z2294 u76 76) u100 100)⟩,Z3352⟩,⟨⟨Z800,Z5074,Z800,Z800⟩,⟨(R u65 Z1701 65),Z6124,(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R u121 Z2551 121),Z7337,(R u121 Z2551 121),(R u121 Z2551 121)⟩,Z3581⟩,⟨⟨Z1023,Z5295,Z1023,Z1023⟩,⟨Z1911,Z6444,Z1911,Z1911⟩,⟨(R Z2741 u54 54),Z7610,(R Z2741 u54 54),(R Z2741 u54 54)⟩,Z3826⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3868,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1081,Z5348,Z1081,Z1081⟩,⟨Z1968,Z6528,Z1968,Z1968⟩,⟨Z2826,Z7667,Z2826,Z2826⟩⟩,⟨⟨(R u71 Z362 71),(R (R Z4804 u12 12) u76 76),(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R u28 Z1290 28),Z5570,(R u28 Z1290 28),(R u28 Z1290 28)⟩,⟨Z2185,Z6835,Z2185,Z2185⟩,(R u57 Z3032 57)⟩,⟨⟨(R (R Z646 u69 69) u79 79),Z4921,(R (R Z646 u69 69) u79 79),(R (R Z646 u69 69) u79 79)⟩,⟨(R u62 Z1516 62),(R (R Z5865 u63 63) u127 127),(R u62 Z1516 62),(R u62 Z1516 62)⟩,⟨(R u126 Z2386 126),Z7065,(R u126 Z2386 126),(R u126 Z2386 126)⟩,Z3422⟩,⟨⟨(R u50 Z882 50),(R (R Z5189 u63 63) u127 127),(R u50 Z882 50),(R u50 Z882 50)⟩,⟨(R u36 Z1771 36),(R Z6240 u82 82),(R u36 Z1771 36),(R u36 Z1771 36)⟩,⟨Z2643,Z7438,Z2643,Z2643⟩,Z3653⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R Z4743 u12 12) u76 76),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u7 Z1137 7),Z5415,(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u71 Z2019 71),Z6644,(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R (R Z2876 u87 87) u127 127),Z7719,(R (R Z2876 u87 87) u127 127),(R (R Z2876 u87 87) u127 127)⟩⟩,⟨⟨(R u65 Z422 65),(R (R Z4829 u12 12) u76 76),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1359,Z5628,Z1359,Z1359⟩,⟨Z2234,Z6879,Z2234,Z2234⟩,(R (R Z3123 u92 92) u128 128)⟩,⟨⟨Z693,Z4966,Z693,Z693⟩,⟨(R (R (R Z1605 u79 79) u87 87) u127 127),Z6000,(R (R (R Z1605 u79 79) u87 87) u127 127),(R (R (R Z1605 u79 79) u87 87) u127 127)⟩,⟨(R Z2449 u79 79),Z7152,(R Z2449 u79 79),(R Z2449 u79 79)⟩,Z3472⟩,⟨⟨Z970,Z5230,Z970,Z970⟩,⟨(R u36 Z1821 36),Z6308,(R u36 Z1821 36),(R u36 Z1821 36)⟩,⟨Z2663,(R Z7508 u82 82),Z2663,Z2663⟩,Z3722⟩⟩,⟨⟨⟨(R Z268 u5 5),(R (R Z4764 u12 12) u76 76),(R Z268 u5 5),(R Z268 u5 5)⟩,⟨Z1219,Z5473,Z1219,Z1219⟩,⟨Z2083,Z6725,Z2083,Z2083⟩,⟨(R u57 Z2938 57),Z7796,(R u57 Z2938 57),(R u57 Z2938 57)⟩⟩,⟨⟨Z484,(R (R Z4861 u12 12) u76 76),Z484,Z484⟩,⟨(R u28 Z1399 28),Z5772,(R u28 Z1399 28),(R u28 Z1399 28)⟩,⟨Z2254,Z6899,Z2254,Z2254⟩,Z3319⟩,⟨⟨(R u7 Z725 7),(R (R Z5041 u63 63) u127 127),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R u1 Z1663 1),Z6056,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u104 Z2495 104),Z7259,(R u104 Z2495 104),(R u104 Z2495 104)⟩,Z3524⟩,⟨⟨(R u28 Z988 28),Z5272,(R u28 Z988 28),(R u28 Z988 28)⟩,⟨(R Z1893 u5 5),(R Z6380 u82 82),(R Z1893 u5 5),(R Z1893 u5 5)⟩,⟨Z2701,(R Z7554 u82 82),Z2701,Z2701⟩,Z3782⟩⟩,⟨⟨⟨(R u7 Z305 7),(R (R (R (R Z4783 u12 12) u63 63) u76 76) u127 127),(R u7 Z305 7),(R u7 Z305 7)⟩,⟨(R u57 Z1239 57),Z5516,(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2136,(R Z6794 u82 82),Z2136,Z2136⟩,(R u121 Z2956 121)⟩,⟨⟨(R (R (R Z541 u67 67) u76 76) u79 79),(R (R Z4887 u12 12) u76 76),(R (R (R Z541 u67 67) u76 76) u79 79),(R (R (R Z541 u67 67) u76 76) u79 79)⟩,⟨Z1470,(R (R Z5815 u63 63) u127 127),Z1470,Z1470⟩,⟨Z2310,Z6978,Z2310,Z2310⟩,Z3372⟩,⟨⟨(R (R Z807 u76 76) u79 79),(R (R Z5087 u63 63) u127 127),(R (R Z807 u76 76) u79 79),(R (R Z807 u76 76) u79 79)⟩,⟨(R u50 (R u36 Z1715 36) 50),Z6148,(R u50 (R u36 Z1715 36) 50),(R u50 (R u36 Z1715 36) 50)⟩,⟨(R (R (R u50 Z2582 50) u54 54) u58 58),Z7371,(R (R (R u50 Z2582 50) u54 54) u58 58),(R (R (R u50 Z2582 50) u54 54) u58 58)⟩,Z3589⟩,⟨⟨(R Z1044 u5 5),(R (R Z5306 u63 63) u127 127),(R Z1044 u5 5),(R Z1044 u5 5)⟩,⟨(R Z1921 u69 69),Z6464,(R Z1921 u69 69),(R Z1921 u69 69)⟩,⟨Z2758,Z7620,Z2758,Z2758⟩,Z3830⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u67 67) u69 69),Z3876,(R (R (R u65 Z34 65) u67 67) u69 69),(R (R (R u65 Z34 65) u67 67) u69 69)⟩,⟨(R Z1098 u54 54),Z5377,(R Z1098 u54 54),(R Z1098 u54 54)⟩,⟨(R u7 Z1990 7),Z6578,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨Z2838,Z7675,Z2838,Z2838⟩⟩,⟨⟨(R u71 Z366 71),(R (R Z4810 u12 12) u76 76),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R Z1313 u58 58),Z5582,(R Z1313 u58 58),(R Z1313 u58 58)⟩,⟨Z2189,Z6854,Z2189,Z2189⟩,(R u121 Z3047 121)⟩,⟨⟨Z652,Z4929,Z652,Z652⟩,⟨Z1553,(R (R Z5871 u63 63) u127 127),Z1553,Z1553⟩,⟨(R u126 Z2393 126),(R Z7084 u82 82),(R u126 Z2393 126),(R u126 Z2393 126)⟩,Z3428⟩,⟨⟨(R Z940 u3 3),Z5198,(R Z940 u3 3),(R Z940 u3 3)⟩,⟨Z1782,Z6260,Z1782,Z1782⟩,⟨Z2647,Z7458,Z2647,Z2647⟩,Z3666⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R Z4749 u12 12) u76 76),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u7 Z1145 7),Z5420,(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R u104 Z2058 104),Z6664,(R u104 Z2058 104),(R u104 Z2058 104)⟩,⟨(R (R (R Z2899 u40 40) u54 54) u64 64),Z7772,(R (R (R Z2899 u40 40) u54 54) u64 64),(R (R (R Z2899 u40 40) u54 54) u64 64)⟩⟩,⟨⟨(R u65 Z430 65),(R (R Z4834 u12 12) u76 76),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1385,(R (R Z5652 u63 63) u127 127),Z1385,Z1385⟩,⟨Z2238,Z6885,Z2238,Z2238⟩,(R u62 (R u57 Z3131 57) 62)⟩,⟨⟨(R Z702 u94 94),Z4975,(R Z702 u94 94),(R Z702 u94 94)⟩,⟨(R u28 Z1612 28),Z6016,(R u28 Z1612 28),(R u28 Z1612 28)⟩,⟨(R (R Z2453 u79 79) u127 127),Z7168,(R (R Z2453 u79 79) u127 127),(R (R Z2453 u79 79) u127 127)⟩,Z3491⟩,⟨⟨(R u28 Z975 28),(R (R Z5234 u63 63) u127 127),(R u28 Z975 28),(R u28 Z975 28)⟩,⟨(R u36 Z1828 36),Z6326,(R u36 Z1828 36),(R u36 Z1828 36)⟩,⟨(R u50 Z2667 50),(R Z7514 u82 82),(R u50 Z2667 50),(R u50 Z2667 50)⟩,Z3750⟩⟩,⟨⟨⟨Z288,(R (R Z4768 u12 12) u76 76),Z288,Z288⟩,⟨Z1223,(R (R Z5487 u63 63) u127 127),Z1223,Z1223⟩,⟨(R u57 Z2095 57),Z6741,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u57 Z2943 57),Z7806,(R u57 Z2943 57),(R u57 Z2943 57)⟩⟩,⟨⟨(R Z488 u76 76),(R (R Z4866 u12 12) u76 76),(R Z488 u76 76),(R Z488 u76 76)⟩,⟨(R u28 Z1407 28),Z5784,(R u28 Z1407 28),(R u28 Z1407 28)⟩,⟨Z2271,Z6926,Z2271,Z2271⟩,Z3323⟩,⟨⟨Z773,Z5054,Z773,Z773⟩,⟨(R u1 Z1675 1),Z6080,(R u1 Z1675 1),(R u1 Z1675 1)⟩,⟨(R u57 (R u50 Z2509 50) 57),Z7270,(R u57 (R u50 Z2509 50) 57),(R u57 (R u50 Z2509 50) 57)⟩,Z3546⟩,⟨⟨Z1003,(R (R Z5276 u63 63) u127 127),Z1003,Z1003⟩,⟨Z1898,Z6408,Z1898,Z1898⟩,⟨(R (R Z2716 u100 100) u114 114),Z7582,(R (R Z2716 u100 100) u114 114),(R (R Z2716 u100 100) u114 114)⟩,Z3803⟩⟩,⟨⟨⟨(R u7 Z316 7),(R (R Z4790 u12 12) u76 76),(R u7 Z316 7),(R u7 Z316 7)⟩,⟨(R u57 Z1251 57),(R (R Z5541 u63 63) u127 127),(R u57 Z1251 57),(R u57 Z1251 57)⟩,⟨(R (R Z2159 u46 46) u58 58),(R Z6804 u82 82),(R (R Z2159 u46 46) u58 58),(R (R Z2159 u46 46) u58 58)⟩,(R u121 Z2960 121)⟩,⟨⟨Z599,(R (R Z4896 u12 12) u76 76),Z599,Z599⟩,⟨Z1487,(R (R Z5831 u63 63) u127 127),Z1487,Z1487⟩,⟨(R Z2320 u46 46),Z6988,(R Z2320 u46 46),(R Z2320 u46 46)⟩,Z3378⟩,⟨⟨(R u1 Z814 1),Z5110,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u50 (R u36 Z1724 36) 50),Z6172,(R u50 (R u36 Z1724 36) 50),(R u50 (R u36 Z1724 36) 50)⟩,⟨Z2613,Z7380,Z2613,Z2613⟩,Z3608⟩,⟨⟨(R Z1049 u5 5),(R (R Z5311 u63 63) u127 127),(R Z1049 u5 5),(R Z1049 u5 5)⟩,⟨Z1931,Z6472,Z1931,Z1931⟩,⟨Z2767,Z7637,Z2767,Z2767⟩,Z3837⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3858,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R (R Z1073 u69 69) u87 87),Z5330,(R (R Z1073 u69 69) u87 87),(R (R Z1073 u69 69) u87 87)⟩,⟨(R u104 Z1954 104),Z6500,(R u104 Z1954 104),(R u104 Z1954 104)⟩,⟨(R u126 Z2806 126),Z7656,(R u126 Z2806 126),(R u126 Z2806 126)⟩⟩,⟨⟨(R u7 Z335 7),(R (R Z4796 u12 12) u76 76),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R u121 Z1274 121),(R (R Z5558 u63 63) u127 127),(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨Z2164,Z6814,Z2164,Z2164⟩,(R u126 (R u121 Z2992 121) 126)⟩,⟨⟨Z618,(R (R Z4901 u12 12) u76 76),Z618,Z618⟩,⟨Z1499,Z5845,Z1499,Z1499⟩,⟨Z2345,Z7014,Z2345,Z2345⟩,Z3388⟩,⟨⟨(R u65 Z851 65),Z5153,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1756,Z6192,Z1756,Z1756⟩,⟨Z2626,(R Z7403 u82 82),Z2626,Z2626⟩,Z3620⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R Z4733 u12 12) u76 76),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R (R Z1123 u82 82) u94 94),Z5395,(R (R Z1123 u82 82) u94 94),(R (R Z1123 u82 82) u94 94)⟩,⟨(R u7 Z1997 7),Z6596,(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨Z2854,Z7699,Z2854,Z2854⟩⟩,⟨⟨Z387,(R (R Z4817 u12 12) u76 76),Z387,Z387⟩,⟨(R u28 Z1343 28),Z5600,(R u28 Z1343 28),(R u28 Z1343 28)⟩,⟨Z2219,Z6862,Z2219,Z2219⟩,Z3071⟩,⟨⟨(R Z675 u46 46),Z4942,(R Z675 u46 46),(R Z675 u46 46)⟩,⟨(R Z1578 u63 63),Z5968,(R Z1578 u63 63),(R Z1578 u63 63)⟩,⟨Z2406,Z7112,Z2406,Z2406⟩,Z3446⟩,⟨⟨Z952,Z5208,Z952,Z952⟩,⟨Z1808,Z6272,Z1808,Z1808⟩,⟨Z2656,Z7478,Z2656,Z2656⟩,Z3677⟩⟩,⟨⟨⟨(R (R Z190 u67 67) u100 100),(R (R Z4755 u12 12) u76 76),(R (R Z190 u67 67) u100 100),(R (R Z190 u67 67) u100 100)⟩,⟨Z1193,Z5427,Z1193,Z1193⟩,⟨(R u104 Z2072 104),Z6708,(R u104 Z2072 104),(R u104 Z2072 104)⟩,⟨Z2911,Z7780,Z2911,Z2911⟩⟩,⟨⟨(R Z461 u12 12),(R (R Z4850 u12 12) u76 76),(R Z461 u12 12),(R Z461 u12 12)⟩,⟨(R Z1390 u92 92),(R (R Z5731 u63 63) u127 127),(R Z1390 u92 92),(R Z1390 u92 92)⟩,⟨Z2243,Z6890,Z2243,Z2243⟩,(R (R u62 (R (R (R Z3194 u46 46) u54 54) u58 58) 62) u64 64)⟩,⟨⟨(R u7 Z713 7),Z4982,(R u7 Z713 7),(R u7 Z713 7)⟩,⟨Z1640,Z6031,Z1640,Z1640⟩,⟨(R (R (R Z2480 u40 40) u46 46) u64 64),(R Z7206 u82 82),(R (R (R Z2480 u40 40) u46 46) u64 64),(R (R (R Z2480 u40 40) u46 46) u64 64)⟩,Z3503⟩,⟨⟨Z980,Z5242,Z980,Z980⟩,⟨(R (R u36 Z1839 36) u40 40),Z6348,(R (R u36 Z1839 36) u40 40),(R (R u36 Z1839 36) u40 40)⟩,⟨(R u50 Z2677 50),(R Z7531 u82 82),(R u50 Z2677 50),(R u50 Z2677 50)⟩,Z3761⟩⟩,⟨⟨⟨Z293,(R (R Z4775 u12 12) u76 76),Z293,Z293⟩,⟨Z1228,(R (R Z5507 u63 63) u127 127),Z1228,Z1228⟩,⟨(R u121 Z2119 121),Z6761,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R u121 Z2949 121),Z7821,(R u121 Z2949 121),(R u121 Z2949 121)⟩⟩,⟨⟨(R (R Z514 u3 3) u12 12),(R (R Z4874 u12 12) u76 76),(R (R Z514 u3 3) u12 12),(R (R Z514 u3 3) u12 12)⟩,⟨Z1447,Z5792,Z1447,Z1447⟩,⟨(R Z2291 u76 76),(R Z6951 u82 82),(R Z2291 u76 76),(R Z2291 u76 76)⟩,Z3337⟩,⟨⟨(R Z783 u12 12),Z5068,(R Z783 u12 12),(R Z783 u12 12)⟩,⟨(R u65 Z1695 65),Z6112,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R u121 Z2547 121),(R Z7314 u82 82),(R u121 Z2547 121),(R u121 Z2547 121)⟩,Z3568⟩,⟨⟨(R Z1019 u82 82),Z5290,(R Z1019 u82 82),(R Z1019 u82 82)⟩,⟨Z1905,Z6428,Z1905,Z1905⟩,⟨Z2732,Z7605,Z2732,Z2732⟩,Z3823⟩⟩⟩,⟨⟨⟨⟨(R (R (R u1 Z18 1) u3 3) u5 5),Z3862,(R (R (R u1 Z18 1) u3 3) u5 5),(R (R (R u1 Z18 1) u3 3) u5 5)⟩,⟨Z1077,Z5338,Z1077,Z1077⟩,⟨(R u104 Z1963 104),Z6512,(R u104 Z1963 104),(R u104 Z1963 104)⟩,⟨(R u126 Z2818 126),Z7661,(R u126 Z2818 126),(R u126 Z2818 126)⟩⟩,⟨⟨(R u7 Z340 7),(R (R Z4800 u12 12) u76 76),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R u121 Z1280 121),Z5567,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2177,Z6823,Z2177,Z2177⟩,(R u57 Z3020 57)⟩,⟨⟨Z631,Z4905,Z631,Z631⟩,⟨(R u62 Z1510 62),(R (R Z5851 u63 63) u127 127),(R u62 Z1510 62),(R u62 Z1510 62)⟩,⟨(R u126 Z2380 126),Z7050,(R u126 Z2380 126),(R u126 Z2380 126)⟩,Z3415⟩,⟨⟨(R Z859 u82 82),(R (R Z5177 u63 63) u127 127),(R Z859 u82 82),(R Z859 u82 82)⟩,⟨(R (R Z1764 u100 100) u114 114),Z6224,(R (R Z1764 u100 100) u114 114),(R (R Z1764 u100 100) u114 114)⟩,⟨Z2634,Z7417,Z2634,Z2634⟩,Z3647⟩⟩,⟨⟨⟨(R u1 Z43 1),(R (R Z4737 u12 12) u76 76),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R (R Z1128 u82 82) u94 94),Z5410,(R (R Z1128 u82 82) u94 94),(R (R Z1128 u82 82) u94 94)⟩,⟨(R u104 (R u71 Z2013 71) 104),Z6620,(R u104 (R u71 Z2013 71) 104),(R u104 (R u71 Z2013 71) 104)⟩,⟨(R (R Z2873 u87 87) u127 127),Z7708,(R (R Z2873 u87 87) u127 127),(R (R Z2873 u87 87) u127 127)⟩⟩,⟨⟨(R u65 Z415 65),(R (R (R (R Z4825 u12 12) u63 63) u76 76) u127 127),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u28 Z1350 28),Z5613,(R u28 Z1350 28),(R u28 Z1350 28)⟩,⟨Z2226,Z6868,Z2226,Z2226⟩,(R (R Z3119 u92 92) u128 128)⟩,⟨⟨Z683,(R (R Z4951 u63 63) u127 127),Z683,Z683⟩,⟨(R (R Z1601 u87 87) u127 127),Z5984,(R (R Z1601 u87 87) u127 127),(R (R Z1601 u87 87) u127 127)⟩,⟨Z2428,Z7139,Z2428,Z2428⟩,Z3469⟩,⟨⟨(R Z967 u67 67),Z5225,(R Z967 u67 67),(R Z967 u67 67)⟩,⟨(R (R Z1816 u67 67) u100 100),(R Z6296 u82 82),(R (R Z1816 u67 67) u100 100),(R (R Z1816 u67 67) u100 100)⟩,⟨Z2660,(R Z7498 u82 82),Z2660,Z2660⟩,Z3712⟩⟩,⟨⟨⟨Z247,(R (R Z4760 u12 12) u76 76),Z247,Z247⟩,⟨Z1203,(R (R Z5442 u63 63) u127 127),Z1203,Z1203⟩,⟨(R u104 (R Z2079 u100 100) 104),Z6719,(R u104 (R Z2079 u100 100) 104),(R u104 (R Z2079 u100 100) 104)⟩,⟨(R u104 Z2920 104),Z7791,(R u104 Z2920 104),(R u104 Z2920 104)⟩⟩,⟨⟨Z473,(R (R (R (R Z4858 u12 12) u63 63) u76 76) u127 127),Z473,Z473⟩,⟨(R u28 Z1395 28),(R (R Z5760 u63 63) u127 127),(R u28 Z1395 28),(R u28 Z1395 28)⟩,⟨Z2248,Z6895,Z2248,Z2248⟩,(R (R u126 (R Z3210 u94 94) 126) u128 128)⟩,⟨⟨(R u7 Z720 7),(R (R Z4990 u63 63) u127 127),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R (R Z1656 u94 94) u128 128),Z6044,(R (R Z1656 u94 94) u128 128),(R (R Z1656 u94 94) u128 128)⟩,⟨(R u104 Z2489 104),Z7223,(R u104 Z2489 104),(R u104 Z2489 104)⟩,Z3519⟩,⟨⟨(R u28 Z984 28),(R (R Z5267 u63 63) u127 127),(R u28 Z984 28),(R u28 Z984 28)⟩,⟨Z1879,(R Z6368 u82 82),Z1879,Z1879⟩,⟨(R u50 (R u36 Z2682 36) 50),(R Z7542 u82 82),(R u50 (R u36 Z2682 36) 50),(R u50 (R u36 Z2682 36) 50)⟩,Z3776⟩⟩,⟨⟨⟨(R Z297 u69 69),(R (R Z4780 u12 12) u76 76),(R Z297 u69 69),(R Z297 u69 69)⟩,⟨(R Z1232 u87 87),Z5512,(R Z1232 u87 87),(R Z1232 u87 87)⟩,⟨(R u121 Z2126 121),Z6785,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u121 Z2953 121),Z7832,(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨(R Z519 u3 3),(R (R (R (R Z4882 u12 12) u63 63) u76 76) u127 127),(R Z519 u3 3),(R Z519 u3 3)⟩,⟨Z1461,(R (R Z5801 u63 63) u127 127),Z1461,Z1461⟩,⟨Z2295,(R Z6957 u82 82),Z2295,Z2295⟩,Z3353⟩,⟨⟨Z804,Z5078,Z804,Z804⟩,⟨(R u65 Z1704 65),Z6128,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R Z2556 u114 114),Z7347,(R Z2556 u114 114),(R Z2556 u114 114)⟩,Z3582⟩,⟨⟨Z1025,Z5296,Z1025,Z1025⟩,⟨Z1914,Z6448,Z1914,Z1914⟩,⟨(R Z2744 u54 54),Z7612,(R Z2744 u54 54),(R Z2744 u54 54)⟩,Z3827⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3873,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1082,(R (R Z5351 u63 63) u127 127),Z1082,Z1082⟩,⟨Z1969,Z6532,Z1969,Z1969⟩,⟨Z2831,Z7669,Z2831,Z2831⟩⟩,⟨⟨(R u71 Z363 71),(R (R Z4805 u12 12) u76 76),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R u28 Z1299 28),Z5577,(R u28 Z1299 28),(R u28 Z1299 28)⟩,⟨Z2186,Z6837,Z2186,Z2186⟩,(R u57 Z3033 57)⟩,⟨⟨(R (R Z649 u69 69) u79 79),Z4922,(R (R Z649 u69 69) u79 79),(R (R Z649 u69 69) u79 79)⟩,⟨(R u62 Z1518 62),Z5866,(R u62 Z1518 62),(R u62 Z1518 62)⟩,⟨(R u126 Z2388 126),(R Z7068 u82 82),(R u126 Z2388 126),(R u126 Z2388 126)⟩,Z3424⟩,⟨⟨Z885,Z5190,Z885,Z885⟩,⟨(R u36 Z1773 36),Z6244,(R u36 Z1773 36),(R u36 Z1773 36)⟩,⟨Z2644,Z7440,Z2644,Z2644⟩,Z3658⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R Z4746 u12 12) u76 76),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u7 Z1139 7),(R (R Z5416 u63 63) u127 127),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u71 Z2021 71),Z6648,(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R (R Z2877 u87 87) u127 127),Z7720,(R (R Z2877 u87 87) u127 127),(R (R Z2877 u87 87) u127 127)⟩⟩,⟨⟨(R u65 Z424 65),(R (R Z4830 u12 12) u76 76),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1378,(R (R Z5631 u63 63) u127 127),Z1378,Z1378⟩,⟨Z2235,Z6880,Z2235,Z2235⟩,Z3124⟩,⟨⟨Z696,Z4968,Z696,Z696⟩,⟨Z1606,Z6004,Z1606,Z1606⟩,⟨(R (R Z2450 u79 79) u127 127),Z7154,(R (R Z2450 u79 79) u127 127),(R (R Z2450 u79 79) u127 127)⟩,Z3473⟩,⟨⟨Z971,Z5231,Z971,Z971⟩,⟨(R u36 Z1822 36),Z6316,(R u36 Z1822 36),(R u36 Z1822 36)⟩,⟨Z2664,(R Z7509 u82 82),Z2664,Z2664⟩,Z3733⟩⟩,⟨⟨⟨(R Z269 u5 5),(R (R Z4765 u12 12) u76 76),(R Z269 u5 5),(R Z269 u5 5)⟩,⟨Z1220,(R (R Z5480 u63 63) u127 127),Z1220,Z1220⟩,⟨(R u57 Z2086 57),Z6731,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u57 Z2939 57),Z7799,(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨Z485,(R (R Z4863 u12 12) u76 76),Z485,Z485⟩,⟨(R u28 Z1401 28),Z5779,(R u28 Z1401 28),(R u28 Z1401 28)⟩,⟨(R u36 Z2256 36),Z6900,(R u36 Z2256 36),(R u36 Z2256 36)⟩,Z3320⟩,⟨⟨Z758,Z5049,Z758,Z758⟩,⟨(R u1 Z1666 1),Z6060,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R u104 Z2498 104),Z7261,(R u104 Z2498 104),(R u104 Z2498 104)⟩,Z3527⟩,⟨⟨Z989,Z5273,Z989,Z989⟩,⟨(R Z1894 u5 5),(R Z6392 u82 82),(R Z1894 u5 5),(R Z1894 u5 5)⟩,⟨Z2710,(R Z7555 u82 82),Z2710,Z2710⟩,Z3783⟩⟩,⟨⟨⟨(R u7 Z306 7),(R (R Z4785 u12 12) u76 76),(R u7 Z306 7),(R u7 Z306 7)⟩,⟨(R u57 Z1242 57),Z5517,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2145,(R Z6795 u82 82),Z2145,Z2145⟩,(R u121 Z2957 121)⟩,⟨⟨(R (R Z543 u67 67) u76 76),(R (R (R (R Z4888 u12 12) u63 63) u76 76) u127 127),(R (R Z543 u67 67) u76 76),(R (R Z543 u67 67) u76 76)⟩,⟨Z1472,(R (R Z5816 u63 63) u127 127),Z1472,Z1472⟩,⟨Z2313,Z6980,Z2313,Z2313⟩,Z3373⟩,⟨⟨(R Z808 u79 79),Z5089,(R Z808 u79 79),(R Z808 u79 79)⟩,⟨Z1717,Z6154,Z1717,Z1717⟩,⟨(R (R u50 Z2584 50) u58 58),Z7374,(R (R u50 Z2584 50) u58 58),(R (R u50 Z2584 50) u58 58)⟩,Z3591⟩,⟨⟨(R Z1046 u5 5),Z5307,(R Z1046 u5 5),(R Z1046 u5 5)⟩,⟨(R Z1922 u69 69),Z6468,(R Z1922 u69 69),(R Z1922 u69 69)⟩,⟨Z2761,Z7621,Z2761,Z2761⟩,Z3831⟩⟩⟩,⟨⟨⟨⟨Z35,Z3877,Z35,Z35⟩,⟨(R Z1102 u54 54),Z5379,(R Z1102 u54 54),(R Z1102 u54 54)⟩,⟨(R u7 Z1992 7),Z6579,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨Z2848,Z7676,Z2848,Z2848⟩⟩,⟨⟨(R u104 (R u71 Z367 71) 104),(R (R Z4811 u12 12) u76 76),(R u104 (R u71 Z367 71) 104),(R u104 (R u71 Z367 71) 104)⟩,⟨(R (R (R Z1336 u82 82) u92 92) u94 94),(R (R Z5583 u63 63) u127 127),(R (R (R Z1336 u82 82) u92 92) u94 94),(R (R (R Z1336 u82 82) u92 92) u94 94)⟩,⟨Z2194,Z6856,Z2194,Z2194⟩,(R u121 Z3048 121)⟩,⟨⟨Z653,Z4933,Z653,Z653⟩,⟨Z1554,(R (R Z5872 u63 63) u127 127),Z1554,Z1554⟩,⟨(R u126 Z2394 126),(R Z7089 u82 82),(R u126 Z2394 126),(R u126 Z2394 126)⟩,Z3430⟩,⟨⟨(R Z941 u3 3),Z5200,(R Z941 u3 3),(R Z941 u3 3)⟩,⟨(R Z1791 u3 3),Z6264,(R Z1791 u3 3),(R Z1791 u3 3)⟩,⟨Z2649,Z7462,Z2649,Z2649⟩,Z3668⟩⟩,⟨⟨⟨Z141,(R (R (R (R Z4750 u12 12) u63 63) u76 76) u127 127),Z141,Z141⟩,⟨(R u7 Z1146 7),Z5421,(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u104 Z2059 104),Z6668,(R u104 Z2059 104),(R u104 Z2059 104)⟩,⟨(R (R Z2900 u54 54) u64 64),Z7774,(R (R Z2900 u54 54) u64 64),(R (R Z2900 u54 54) u64 64)⟩⟩,⟨⟨(R u65 Z431 65),(R (R Z4835 u12 12) u76 76),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1386,Z5712,Z1386,Z1386⟩,⟨Z2239,Z6886,Z2239,Z2239⟩,(R u126 (R u121 Z3155 121) 126)⟩,⟨⟨(R Z703 u94 94),Z4976,(R Z703 u94 94),(R Z703 u94 94)⟩,⟨Z1614,Z6020,Z1614,Z1614⟩,⟨Z2454,Z7182,Z2454,Z2454⟩,Z3495⟩,⟨⟨Z976,Z5236,Z976,Z976⟩,⟨(R u36 Z1832 36),Z6328,(R u36 Z1832 36),(R u36 Z1832 36)⟩,⟨(R u50 Z2668 50),(R Z7515 u82 82),(R u50 Z2668 50),(R u50 Z2668 50)⟩,Z3754⟩⟩,⟨⟨⟨Z289,(R (R Z4769 u12 12) u76 76),Z289,Z289⟩,⟨Z1224,(R (R Z5493 u63 63) u127 127),Z1224,Z1224⟩,⟨(R u57 Z2100 57),Z6742,(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨(R u57 Z2944 57),Z7812,(R u57 Z2944 57),(R u57 Z2944 57)⟩⟩,⟨⟨(R Z489 u76 76),(R (R (R (R Z4867 u12 12) u63 63) u76 76) u127 127),(R Z489 u76 76),(R Z489 u76 76)⟩,⟨(R u28 Z1409 28),(R (R Z5785 u63 63) u127 127),(R u28 Z1409 28),(R u28 Z1409 28)⟩,⟨Z2274,(R Z6932 u82 82),Z2274,Z2274⟩,Z3325⟩,⟨⟨Z774,(R (R Z5055 u63 63) u127 127),Z774,Z774⟩,⟨Z1680,Z6092,Z1680,Z1680⟩,⟨(R u57 (R u50 Z2512 50) 57),Z7274,(R u57 (R u50 Z2512 50) 57),(R u57 (R u50 Z2512 50) 57)⟩,Z3547⟩,⟨⟨Z1006,Z5281,Z1006,Z1006⟩,⟨Z1899,Z6416,Z1899,Z1899⟩,⟨(R Z2717 u100 100),Z7584,(R Z2717 u100 100),(R Z2717 u100 100)⟩,Z3805⟩⟩,⟨⟨⟨(R u7 (R (R Z317 u3 3) u5 5) 7),(R (R Z4791 u12 12) u76 76),(R u7 (R (R Z317 u3 3) u5 5) 7),(R u7 (R (R Z317 u3 3) u5 5) 7)⟩,⟨(R u121 Z1265 121),Z5544,(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨(R Z2160 u58 58),Z6807,(R Z2160 u58 58),(R Z2160 u58 58)⟩,(R u121 Z2961 121)⟩,⟨⟨Z602,(R (R (R (R Z4897 u12 12) u63 63) u76 76) u127 127),Z602,Z602⟩,⟨(R Z1495 u94 94),Z5832,(R Z1495 u94 94),(R Z1495 u94 94)⟩,⟨Z2334,Z6990,Z2334,Z2334⟩,Z3382⟩,⟨⟨(R u1 Z817 1),Z5111,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R u50 (R u36 Z1726 36) 50),Z6176,(R u50 (R u36 Z1726 36) 50),(R u50 (R u36 Z1726 36) 50)⟩,⟨Z2619,Z7384,Z2619,Z2619⟩,Z3609⟩,⟨⟨Z1056,(R (R Z5312 u63 63) u127 127),Z1056,Z1056⟩,⟨(R (R (R Z1945 u40 40) u46 46) u54 54),Z6480,(R (R (R Z1945 u40 40) u46 46) u54 54),(R (R (R Z1945 u40 40) u46 46) u54 54)⟩,⟨Z2769,Z7639,Z2769,Z2769⟩,Z3839⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z3859,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R Z1074 u69 69),Z5331,(R Z1074 u69 69),(R Z1074 u69 69)⟩,⟨Z1957,Z6504,Z1957,Z1957⟩,⟨(R u126 Z2807 126),Z7657,(R u126 Z2807 126),(R u126 Z2807 126)⟩⟩,⟨⟨(R u7 Z336 7),(R (R Z4797 u12 12) u76 76),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R u121 Z1276 121),Z5562,(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2166,Z6816,Z2166,Z2166⟩,(R u126 (R u121 Z2997 121) 126)⟩,⟨⟨(R Z620 u5 5),(R (R (R (R Z4902 u12 12) u63 63) u76 76) u127 127),(R Z620 u5 5),(R Z620 u5 5)⟩,⟨(R u62 Z1504 62),(R (R Z5846 u63 63) u127 127),(R u62 Z1504 62),(R u62 Z1504 62)⟩,⟨Z2346,Z7016,Z2346,Z2346⟩,Z3390⟩,⟨⟨(R u65 Z853 65),(R (R Z5156 u63 63) u127 127),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R (R Z1759 u100 100) u114 114),Z6200,(R (R Z1759 u100 100) u114 114),(R (R Z1759 u100 100) u114 114)⟩,⟨Z2630,(R Z7404 u82 82),Z2630,Z2630⟩,Z3627⟩⟩,⟨⟨⟨(R u1 Z40 1),(R (R Z4734 u12 12) u76 76),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R (R Z1124 u82 82) u94 94),(R (R Z5396 u63 63) u127 127),(R (R Z1124 u82 82) u94 94),(R (R Z1124 u82 82) u94 94)⟩,⟨(R u104 (R u71 Z2007 71) 104),Z6600,(R u104 (R u71 Z2007 71) 104),(R u104 (R u71 Z2007 71) 104)⟩,⟨Z2857,Z7701,Z2857,Z2857⟩⟩,⟨⟨(R u1 Z389 1),(R (R Z4819 u12 12) u76 76),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u28 Z1346 28),Z5604,(R u28 Z1346 28),(R u28 Z1346 28)⟩,⟨Z2220,Z6863,Z2220,Z2220⟩,(R u28 Z3080 28)⟩,⟨⟨(R Z678 u46 46),Z4943,(R Z678 u46 46),(R Z678 u46 46)⟩,⟨(R Z1579 u63 63),Z5972,(R Z1579 u63 63),(R Z1579 u63 63)⟩,⟨(R Z2425 u63 63),Z7114,(R Z2425 u63 63),(R Z2425 u63 63)⟩,Z3447⟩,⟨⟨Z958,Z5209,Z958,Z958⟩,⟨(R (R Z1813 u67 67) u100 100),Z6284,(R (R Z1813 u67 67) u100 100),(R (R Z1813 u67 67) u100 100)⟩,⟨Z2657,(R Z7490 u82 82),Z2657,Z2657⟩,Z3707⟩⟩,⟨⟨⟨(R (R (R Z191 u67 67) u76 76) u100 100),(R (R Z4757 u12 12) u76 76),(R (R (R Z191 u67 67) u76 76) u100 100),(R (R (R Z191 u67 67) u76 76) u100 100)⟩,⟨Z1195,(R (R Z5430 u63 63) u127 127),Z1195,Z1195⟩,⟨(R u104 Z2076 104),Z6712,(R u104 Z2076 104),(R u104 Z2076 104)⟩,⟨(R u104 Z2914 104),Z7783,(R u104 Z2914 104),(R u104 Z2914 104)⟩⟩,⟨⟨(R Z462 u12 12),(R (R Z4852 u12 12) u76 76),(R Z462 u12 12),(R Z462 u12 12)⟩,⟨(R Z1391 u92 92),(R (R Z5749 u63 63) u127 127),(R Z1391 u92 92),(R Z1391 u92 92)⟩,⟨(R u36 Z2244 36),Z6892,(R u36 Z2244 36),(R u36 Z2244 36)⟩,(R u126 Z3197 126)⟩,⟨⟨(R u7 Z714 7),Z4983,(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R (R Z1653 u92 92) u94 94),Z6032,(R (R Z1653 u92 92) u94 94),(R (R Z1653 u92 92) u94 94)⟩,⟨(R u104 Z2482 104),(R Z7209 u82 82),(R u104 Z2482 104),(R u104 Z2482 104)⟩,Z3505⟩,⟨⟨(R u28 Z981 28),Z5243,(R u28 Z981 28),(R u28 Z981 28)⟩,⟨(R (R u36 Z1844 36) u40 40),(R Z6352 u82 82),(R (R u36 Z1844 36) u40 40),(R (R u36 Z1844 36) u40 40)⟩,⟨(R u50 (R u36 Z2678 36) 50),(R Z7533 u82 82),(R u50 (R u36 Z2678 36) 50),(R u50 (R u36 Z2678 36) 50)⟩,Z3762⟩⟩,⟨⟨⟨(R Z294 u69 69),(R (R Z4776 u12 12) u76 76),(R Z294 u69 69),(R Z294 u69 69)⟩,⟨(R Z1229 u87 87),(R (R Z5508 u63 63) u127 127),(R Z1229 u87 87),(R Z1229 u87 87)⟩,⟨(R u121 Z2121 121),Z6773,(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨(R u121 Z2950 121),Z7827,(R u121 Z2950 121),(R u121 Z2950 121)⟩⟩,⟨⟨(R (R Z515 u3 3) u12 12),(R (R (R (R Z4875 u12 12) u63 63) u76 76) u127 127),(R (R Z515 u3 3) u12 12),(R (R Z515 u3 3) u12 12)⟩,⟨Z1450,(R (R Z5795 u63 63) u127 127),Z1450,Z1450⟩,⟨(R (R Z2292 u76 76) u100 100),(R Z6952 u82 82),(R (R Z2292 u76 76) u100 100),(R (R Z2292 u76 76) u100 100)⟩,Z3341⟩,⟨⟨(R Z784 u12 12),Z5069,(R Z784 u12 12),(R Z784 u12 12)⟩,⟨(R u65 Z1698 65),(R Z6115 u82 82),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u121 Z2548 121),(R Z7317 u82 82),(R u121 Z2548 121),(R u121 Z2548 121)⟩,Z3569⟩,⟨⟨(R (R Z1020 u82 82) u92 92),(R (R Z5291 u63 63) u127 127),(R (R Z1020 u82 82) u92 92),(R (R Z1020 u82 82) u92 92)⟩,⟨Z1908,Z6436,Z1908,Z1908⟩,⟨Z2735,Z7606,Z2735,Z2735⟩,Z3824⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3863,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1078,(R (R Z5339 u63 63) u127 127),Z1078,Z1078⟩,⟨(R u104 Z1965 104),Z6520,(R u104 Z1965 104),(R u104 Z1965 104)⟩,⟨(R Z2821 u114 114),Z7663,(R Z2821 u114 114),(R Z2821 u114 114)⟩⟩,⟨⟨(R u7 Z342 7),(R (R Z4802 u12 12) u76 76),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨Z1282,Z5568,Z1282,Z1282⟩,⟨Z2180,Z6827,Z2180,Z2180⟩,(R u57 Z3021 57)⟩,⟨⟨Z632,Z4913,Z632,Z632⟩,⟨(R u62 Z1513 62),(R (R Z5852 u63 63) u127 127),(R u62 Z1513 62),(R u62 Z1513 62)⟩,⟨(R u126 Z2382 126),(R Z7054 u82 82),(R u126 Z2382 126),(R u126 Z2382 126)⟩,Z3417⟩,⟨⟨(R u50 Z877 50),Z5184,(R u50 Z877 50),(R u50 Z877 50)⟩,⟨Z1765,Z6232,Z1765,Z1765⟩,⟨Z2637,Z7426,Z2637,Z2637⟩,Z3649⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R Z4738 u12 12) u76 76),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u7 Z1132 7),(R (R Z5411 u63 63) u127 127),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u71 Z2016 71),Z6628,(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R Z2874 u87 87),Z7712,(R Z2874 u87 87),(R Z2874 u87 87)⟩⟩,⟨⟨(R u65 Z418 65),(R (R Z4827 u12 12) u76 76),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1352,(R (R Z5616 u63 63) u127 127),Z1352,Z1352⟩,⟨Z2232,Z6872,Z2232,Z2232⟩,(R (R Z3120 u92 92) u128 128)⟩,⟨⟨Z689,Z4962,Z689,Z689⟩,⟨(R (R (R Z1603 u79 79) u87 87) u127 127),Z5988,(R (R (R Z1603 u79 79) u87 87) u127 127),(R (R (R Z1603 u79 79) u87 87) u127 127)⟩,⟨Z2429,Z7145,Z2429,Z2429⟩,Z3470⟩,⟨⟨(R (R Z968 u67 67) u87 87),Z5226,(R (R Z968 u67 67) u87 87),(R (R Z968 u67 67) u87 87)⟩,⟨(R Z1817 u67 67),Z6300,(R Z1817 u67 67),(R Z1817 u67 67)⟩,⟨Z2661,(R Z7499 u82 82),Z2661,Z2661⟩,Z3713⟩⟩,⟨⟨⟨Z259,(R (R Z4761 u12 12) u76 76),Z259,Z259⟩,⟨Z1205,(R (R Z5463 u63 63) u127 127),Z1205,Z1205⟩,⟨(R u104 (R Z2081 u100 100) 104),Z6720,(R u104 (R Z2081 u100 100) 104),(R u104 (R Z2081 u100 100) 104)⟩,⟨(R u104 Z2923 104),Z7792,(R u104 Z2923 104),(R u104 Z2923 104)⟩⟩,⟨⟨Z476,(R (R Z4859 u12 12) u76 76),Z476,Z476⟩,⟨(R u28 Z1396 28),(R (R Z5767 u63 63) u127 127),(R u28 Z1396 28),(R u28 Z1396 28)⟩,⟨(R u36 Z2250 36),Z6897,(R u36 Z2250 36),(R u36 Z2250 36)⟩,Z3317⟩,⟨⟨(R u7 Z722 7),(R (R Z5020 u63 63) u127 127),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R (R (R Z1658 u92 92) u94 94) u128 128),(R Z6048 u82 82),(R (R (R Z1658 u92 92) u94 94) u128 128),(R (R (R Z1658 u92 92) u94 94) u128 128)⟩,⟨(R u104 Z2491 104),Z7232,(R u104 Z2491 104),(R u104 Z2491 104)⟩,Z3521⟩,⟨⟨(R u28 Z985 28),Z5268,(R u28 Z985 28),(R u28 Z985 28)⟩,⟨Z1885,(R Z6376 u82 82),Z1885,Z1885⟩,⟨Z2697,(R Z7546 u82 82),Z2697,Z2697⟩,Z3778⟩⟩,⟨⟨⟨(R Z298 u69 69),(R (R Z4781 u12 12) u76 76),(R Z298 u69 69),(R Z298 u69 69)⟩,⟨(R Z1233 u87 87),Z5513,(R Z1233 u87 87),(R Z1233 u87 87)⟩,⟨(R u121 Z2128 121),Z6787,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u121 Z2954 121),Z7849,(R u121 Z2954 121),(R u121 Z2954 121)⟩⟩,⟨⟨Z535,(R (R Z4884 u12 12) u76 76),Z535,Z535⟩,⟨Z1464,(R (R Z5810 u63 63) u127 127),Z1464,Z1464⟩,⟨Z2306,Z6965,Z2306,Z2306⟩,Z3355⟩,⟨⟨(R (R Z805 u76 76) u79 79),Z5081,(R (R Z805 u76 76) u79 79),(R (R Z805 u76 76) u79 79)⟩,⟨Z1706,Z6136,Z1706,Z1706⟩,⟨(R u50 Z2576 50),Z7364,(R u50 Z2576 50),(R u50 Z2576 50)⟩,Z3585⟩,⟨⟨Z1032,Z5304,Z1032,Z1032⟩,⟨(R Z1919 u69 69),Z6452,(R Z1919 u69 69),(R Z1919 u69 69)⟩,⟨Z2748,Z7614,Z2748,Z2748⟩,Z3828⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3874,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1087,Z5364,Z1087,Z1087⟩,⟨Z1975,Z6572,Z1975,Z1975⟩,⟨Z2832,Z7671,Z2832,Z2832⟩⟩,⟨⟨(R u104 (R u71 Z364 71) 104),(R (R Z4806 u12 12) u76 76),(R u104 (R u71 Z364 71) 104),(R u104 (R u71 Z364 71) 104)⟩,⟨(R u28 Z1300 28),Z5578,(R u28 Z1300 28),(R u28 Z1300 28)⟩,⟨Z2187,Z6850,Z2187,Z2187⟩,(R u57 Z3034 57)⟩,⟨⟨(R Z650 u69 69),Z4923,(R Z650 u69 69),(R Z650 u69 69)⟩,⟨(R u62 Z1519 62),(R (R Z5868 u63 63) u127 127),(R u62 Z1519 62),(R u62 Z1519 62)⟩,⟨(R u126 Z2390 126),Z7076,(R u126 Z2390 126),(R u126 Z2390 126)⟩,Z3425⟩,⟨⟨Z926,Z5194,Z926,Z926⟩,⟨Z1776,Z6248,Z1776,Z1776⟩,⟨Z2645,Z7455,Z2645,Z2645⟩,Z3661⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R Z4747 u12 12) u76 76),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u7 Z1141 7),(R (R Z5417 u63 63) u127 127),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u71 Z2022 71),Z6652,(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨Z2878,Z7722,Z2878,Z2878⟩⟩,⟨⟨(R u65 Z427 65),(R (R Z4831 u12 12) u76 76),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1379,(R (R Z5646 u63 63) u127 127),Z1379,Z1379⟩,⟨Z2236,Z6883,Z2236,Z2236⟩,(R u62 (R u57 Z3129 57) 62)⟩,⟨⟨(R Z699 u94 94),Z4969,(R Z699 u94 94),(R Z699 u94 94)⟩,⟨Z1608,Z6006,Z1608,Z1608⟩,⟨(R (R Z2451 u79 79) u127 127),Z7162,(R (R Z2451 u79 79) u127 127),(R (R Z2451 u79 79) u127 127)⟩,Z3488⟩,⟨⟨(R u28 Z972 28),Z5232,(R u28 Z972 28),(R u28 Z972 28)⟩,⟨(R u36 Z1826 36),Z6320,(R u36 Z1826 36),(R u36 Z1826 36)⟩,⟨Z2665,(R Z7510 u82 82),Z2665,Z2665⟩,Z3738⟩⟩,⟨⟨⟨(R Z270 u5 5),(R (R Z4766 u12 12) u76 76),(R Z270 u5 5),(R Z270 u5 5)⟩,⟨Z1221,Z5483,Z1221,Z1221⟩,⟨(R u57 Z2089 57),Z6733,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u57 Z2940 57),Z7801,(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨Z486,(R (R Z4864 u12 12) u76 76),Z486,Z486⟩,⟨(R u28 Z1403 28),Z5781,(R u28 Z1403 28),(R u28 Z1403 28)⟩,⟨(R u36 Z2259 36),Z6911,(R u36 Z2259 36),(R u36 Z2259 36)⟩,Z3321⟩,⟨⟨Z762,(R (R Z5050 u63 63) u127 127),Z762,Z762⟩,⟨(R u1 Z1672 1),Z6068,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R Z2503 u128 128),Z7265,(R Z2503 u128 128),(R Z2503 u128 128)⟩,Z3534⟩,⟨⟨(R u28 Z990 28),Z5274,(R u28 Z990 28),(R u28 Z990 28)⟩,⟨(R Z1895 u5 5),(R Z6400 u82 82),(R Z1895 u5 5),(R Z1895 u5 5)⟩,⟨(R (R Z2713 u100 100) u114 114),(R Z7562 u82 82),(R (R Z2713 u100 100) u114 114),(R (R Z2713 u100 100) u114 114)⟩,Z3784⟩⟩,⟨⟨⟨(R u7 Z314 7),(R (R Z4786 u12 12) u76 76),(R u7 Z314 7),(R u7 Z314 7)⟩,⟨(R u57 Z1248 57),Z5518,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2151,(R Z6798 u82 82),Z2151,Z2151⟩,(R u121 Z2958 121)⟩,⟨⟨(R (R (R Z544 u67 67) u76 76) u79 79),(R (R Z4894 u12 12) u76 76),(R (R (R Z544 u67 67) u76 76) u79 79),(R (R (R Z544 u67 67) u76 76) u79 79)⟩,⟨Z1484,Z5828,Z1484,Z1484⟩,⟨(R Z2316 u46 46),Z6983,(R Z2316 u46 46),(R Z2316 u46 46)⟩,Z3375⟩,⟨⟨(R (R Z809 u76 76) u79 79),(R (R Z5101 u63 63) u127 127),(R (R Z809 u76 76) u79 79),(R (R Z809 u76 76) u79 79)⟩,⟨(R u50 Z1720 50),Z6156,(R u50 Z1720 50),(R u50 Z1720 50)⟩,⟨(R (R (R u50 Z2585 50) u54 54) u58 58),Z7375,(R (R (R u50 Z2585 50) u54 54) u58 58),(R (R (R u50 Z2585 50) u54 54) u58 58)⟩,Z3596⟩,⟨⟨(R Z1047 u5 5),Z5308,(R Z1047 u5 5),(R Z1047 u5 5)⟩,⟨(R Z1923 u69 69),Z6470,(R Z1923 u69 69),(R Z1923 u69 69)⟩,⟨Z2764,Z7622,Z2764,Z2764⟩,Z3833⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z3878,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1105,Z5380,Z1105,Z1105⟩,⟨(R u7 Z1993 7),Z6580,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R Z2850 u63 63),Z7677,(R Z2850 u63 63),(R Z2850 u63 63)⟩⟩,⟨⟨(R u71 Z368 71),(R (R (R (R Z4812 u12 12) u63 63) u76 76) u127 127),(R u71 Z368 71),(R u71 Z368 71)⟩,⟨(R (R Z1337 u92 92) u94 94),(R (R Z5585 u63 63) u127 127),(R (R Z1337 u92 92) u94 94),(R (R Z1337 u92 92) u94 94)⟩,⟨Z2198,Z6857,Z2198,Z2198⟩,(R u121 Z3058 121)⟩,⟨⟨Z654,Z4935,Z654,Z654⟩,⟨Z1565,Z5956,Z1565,Z1565⟩,⟨Z2396,(R Z7094 u82 82),Z2396,Z2396⟩,Z3441⟩,⟨⟨(R Z942 u3 3),Z5201,(R Z942 u3 3),(R Z942 u3 3)⟩,⟨Z1802,Z6268,Z1802,Z1802⟩,⟨Z2651,Z7466,Z2651,Z2651⟩,Z3670⟩⟩,⟨⟨⟨(R (R Z162 u3 3) u12 12),(R (R Z4751 u12 12) u76 76),(R (R Z162 u3 3) u12 12),(R (R Z162 u3 3) u12 12)⟩,⟨(R u7 Z1148 7),Z5422,(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u104 Z2064 104),Z6672,(R u104 Z2064 104),(R u104 Z2064 104)⟩,⟨(R (R (R Z2904 u40 40) u54 54) u64 64),Z7775,(R (R (R Z2904 u40 40) u54 54) u64 64),(R (R (R Z2904 u40 40) u54 54) u64 64)⟩⟩,⟨⟨Z436,(R (R Z4836 u12 12) u76 76),Z436,Z436⟩,⟨Z1387,Z5713,Z1387,Z1387⟩,⟨Z2240,(R Z6887 u82 82),Z2240,Z2240⟩,(R u126 (R u121 Z3156 121) 126)⟩,⟨⟨(R Z704 u94 94),Z4977,(R Z704 u94 94),(R Z704 u94 94)⟩,⟨(R u28 Z1618 28),Z6024,(R u28 Z1618 28),(R u28 Z1618 28)⟩,⟨Z2461,(R Z7188 u82 82),Z2461,Z2461⟩,Z3498⟩,⟨⟨Z977,Z5237,Z977,Z977⟩,⟨(R u36 Z1833 36),Z6336,(R u36 Z1833 36),(R u36 Z1833 36)⟩,⟨(R u50 (R u36 Z2669 36) 50),(R Z7516 u82 82),(R u50 (R u36 Z2669 36) 50),(R u50 (R u36 Z2669 36) 50)⟩,Z3756⟩⟩,⟨⟨⟨Z290,(R (R Z4770 u12 12) u76 76),Z290,Z290⟩,⟨Z1225,Z5499,Z1225,Z1225⟩,⟨(R u121 Z2112 121),(R Z6750 u82 82),(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨(R u57 Z2945 57),Z7813,(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨(R Z490 u76 76),(R (R Z4868 u12 12) u76 76),(R Z490 u76 76),(R Z490 u76 76)⟩,⟨(R u28 Z1412 28),Z5786,(R u28 Z1412 28),(R u28 Z1412 28)⟩,⟨Z2280,Z6938,Z2280,Z2280⟩,Z3326⟩,⟨⟨(R Z779 u12 12),Z5057,(R Z779 u12 12),(R Z779 u12 12)⟩,⟨(R u65 Z1689 65),Z6100,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u57 Z2518 57),Z7275,(R u57 Z2518 57),(R u57 Z2518 57)⟩,Z3548⟩,⟨⟨Z1015,(R (R Z5284 u63 63) u127 127),Z1015,Z1015⟩,⟨Z1900,Z6420,Z1900,Z1900⟩,⟨(R (R Z2718 u100 100) u114 114),Z7586,(R (R Z2718 u100 100) u114 114),(R (R Z2718 u100 100) u114 114)⟩,Z3806⟩⟩,⟨⟨⟨(R u71 Z322 71),(R (R Z4792 u12 12) u76 76),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R u121 Z1268 121),Z5547,(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨(R (R Z2161 u46 46) u58 58),Z6810,(R (R Z2161 u46 46) u58 58),(R (R Z2161 u46 46) u58 58)⟩,(R u121 Z2962 121)⟩,⟨⟨Z606,(R (R Z4898 u12 12) u76 76),Z606,Z606⟩,⟨(R Z1496 u94 94),(R (R Z5834 u63 63) u127 127),(R Z1496 u94 94),(R Z1496 u94 94)⟩,⟨Z2336,Z7003,Z2336,Z2336⟩,Z3384⟩,⟨⟨(R u1 Z823 1),(R (R Z5114 u63 63) u127 127),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R u50 Z1729 50),(R Z6180 u82 82),(R u50 Z1729 50),(R u50 Z1729 50)⟩,⟨Z2620,Z7385,Z2620,Z2620⟩,Z3610⟩,⟨⟨Z1058,Z5319,Z1058,Z1058⟩,⟨(R (R (R Z1950 u40 40) u46 46) u54 54),Z6484,(R (R (R Z1950 u40 40) u46 46) u54 54),(R (R (R Z1950 u40 40) u46 46) u54 54)⟩,⟨Z2770,Z7641,Z2770,Z2770⟩,Z3840⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p32062 ok32062)
