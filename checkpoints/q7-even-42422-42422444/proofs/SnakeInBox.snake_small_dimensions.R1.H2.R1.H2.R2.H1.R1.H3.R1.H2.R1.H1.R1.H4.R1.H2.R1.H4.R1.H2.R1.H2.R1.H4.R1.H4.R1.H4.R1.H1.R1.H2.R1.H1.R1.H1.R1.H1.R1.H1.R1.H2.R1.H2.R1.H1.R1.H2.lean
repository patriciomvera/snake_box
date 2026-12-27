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
private def s37757 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 3473761) (lf 155653) (lf 155653)) (node (lf 58827831877675) (lf 8855247897879028072492) (lf 58827831877675) (lf 58827831877675)) (node (lf 129207314768067) (lf 1130512367248523272) (lf 129207314768067) (lf 129207314768067)) (node (lf 136905372803303) (lf 8191264172823892541452) (lf 136905372803303) (lf 136905372803303))) (node (node (lf 1687696) (lf 119858042454056) (lf 1687696) (lf 1687696)) (node (lf 3691421747) (lf 8486421107193269551156) (lf 3691421747) (lf 3691421747)) (node (lf 14430134467) (lf 1130507970812559392) (lf 14430134467) (lf 14430134467)) (node (lf 132507057856689) (lf 7231979443291280621590) (lf 132507057856689) (lf 132507057856689))) (node (node (lf 32437673631771) (lf 126457528238156) (lf 32437673631771) (lf 32437673631771)) (node (lf 94905178115550791936065562) (lf 8634112154473037873206) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (node (lf 136903762043093) (lf 1130531064315183192) (lf 136903762043093) (lf 136903762043093)) (node (lf 25502367804) (lf 7969849215037097885734) (lf 25502367804) (lf 25502367804))) (node (node (lf 2886000675) (lf 7084387479601361141788) (lf 2886000675) (lf 2886000675)) (node (lf 5704818755) (lf 8634112166567665778764) (lf 5704818755) (lf 5704818755)) (node (lf 1013431976714764448) (lf 8191210127429340741640) (lf 1013431976714764448) (lf 1013431976714764448)) (node (lf 3260715) (lf 8560262136579375169606) (lf 3260715) (lf 3260715)))) (node (node (node (lf 1409359877) (lf 3309935) (lf 1409359877) (lf 1409359877)) (node (lf 33538124898317) (lf 7822284272944942678060) (lf 33538124898317) (lf 33538124898317)) (node (lf 14832738501) (lf 1130496974353940492) (lf 14832738501) (lf 14832738501)) (node (lf 131407546245323) (lf 7010483405318030360596) (lf 131407546245323) (lf 131407546245323))) (node (node (lf 1319057) (lf 126455380754476) (lf 1319057) (lf 1319057)) (node (lf 3557187605) (lf 117659824472116) (lf 3557187605) (lf 3557187605)) (node (lf 121510599237829) (lf 1130514568285077542) (lf 121510599237829) (lf 121510599237829)) (node (lf 2007267) (lf 7453232287984164061210) (lf 2007267) (lf 2007267))) (node (node (lf 119859250954395) (lf 128657222615126) (lf 119859250954395) (lf 119859250954395)) (node (lf 4094074925) (lf 8486457139288823463994) (lf 4094074925) (lf 4094074925)) (node (lf 12765696388194831515674) (lf 5903624711100845686792) (lf 12765696388194831515674) (lf 12765696388194831515674)) (node (lf 3482023) (lf 7453340383171314171946) (lf 3482023) (lf 3482023))) (node (node (lf 11611218053) (lf 7896161312436369653788) (lf 11611218053) (lf 11611218053)) (node (lf 1630279) (lf 9150666041026793046100) (lf 1630279) (lf 1630279)) (node (lf 23891607620) (lf 8781623031379431981064) (lf 23891607620) (lf 23891607620)) (lf 3227961))) (node (node (node (lf 2751602697) (lf 3449251) (lf 2751602697) (lf 2751602697)) (node (lf 3288719399) (lf 119858310889516) (lf 3288719399) (lf 3288719399)) (node (lf 1695943) (lf 1103492969312894996) (lf 1695943) (lf 1695943)) (node (lf 15906480301) (lf 7969849205141493235732) (lf 15906480301) (lf 15906480301))) (node (node (lf 14161240211) (lf 1474612) (lf 14161240211) (lf 14161240211)) (node (lf 105015642742935) (lf 7084387493895012302902) (lf 105015642742935) (lf 105015642742935)) (node (lf 119311441748119) (lf 1130511270421233712) (lf 119311441748119) (lf 119311441748119)) (node (lf 2007221) (lf 8781559990880253329434) (lf 2007221) (lf 2007221))) (node (node (lf 990879889489084564) (lf 131956831289446) (lf 990879889489084564) (lf 990879889489084564)) (node (lf 12819316918) (lf 7822338327135587500096) (lf 12819316918) (lf 12819316918)) (node (lf 14832803997) (lf 7305586267904576503816) (lf 14832803997) (lf 14832803997)) (node (lf 3260687) (lf 7453376415266868084784) (lf 3260687) (lf 3260687))) (node (node (lf 127005875314855) (lf 7822230227550390878248) (lf 127005875314855) (lf 127005875314855)) (node (lf 5973270597) (lf 8855473103149164445786) (lf 5973270597) (lf 5973270597)) (node (lf 135805726957799) (lf 8781316788803793485836) (lf 135805726957799) (lf 135805726957799)) (lf 3162439))) (node (node (node (lf 95118293049477) (lf 102265050841116) (lf 95118293049477) (lf 95118293049477)) (node (lf 91882494582086001678942224) (lf 100067638165556) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (node (lf 131956429406412) (lf 1130494776270176282) (lf 131956429406412) (lf 131956429406412)) (node (lf 1080995317913796814) (lf 7305604289999667413014) (lf 1080995317913796814) (lf 1080995317913796814))) (node (node (lf 954862087519248530) (lf 136351925076026) (lf 954862087519248530) (lf 954862087519248530)) (node (lf 4362510377) (lf 9150503894947532996662) (lf 4362510377) (lf 4362510377)) (node (lf 9076770979996205891734) (lf 1130534361105285182) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 8121147497) (lf 7453367399271520305184) (lf 8121147497) (lf 8121147497))) (node (node (lf 53330676293661) (lf 7895981168451274506268) (lf 53330676293661) (lf 53330676293661)) (node (lf 1597507) (lf 119859653066816) (lf 1597507) (lf 1597507)) (node (lf 123160269373646) (lf 7305658325498614562824) (lf 123160269373646) (lf 123160269373646)) (node (lf 3293467) (lf 7969903271426765963326) (lf 3293467) (lf 3293467))) (node (node (lf 57727649128457) (lf 117659019165736) (lf 57727649128457) (lf 57727649128457)) (node (lf 58829979623499) (lf 131956831289446) (lf 58829979623499) (lf 58829979623499)) (node (lf 9076870068535266164902) (lf 7231889365801174908940) (lf 9076870068535266164902) (lf 9076870068535266164902)) (lf 3424597)))) (node (node (node (node (lf 548883) (lf 3391845) (lf 548883) (lf 548883)) (node (lf 10994736881380318609451) (lf 7084369473998944649260) (lf 10994736881380318609451) (lf 10994736881380318609451)) (node (lf 1053962173263995074) (lf 1130522262853320712) (lf 1053962173263995074) (lf 1053962173263995074)) (node (lf 136355549880550) (lf 8560289126291302236172) (lf 136355549880550) (lf 136355549880550))) (node (node (lf 3288473613) (lf 131952670539816) (lf 3288473613) (lf 3288473613)) (node (lf 3691405331) (lf 7896161325630509187124) (lf 3691405331) (lf 3691405331)) (node (lf 8043744303020015894674) (lf 1130514567882424352) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 1007735) (lf 8781505945485701529622) (lf 1007735) (lf 1007735))) (node (node (lf 50031738740763) (lf 1671244) (lf 50031738740763) (lf 50031738740763)) (node (lf 1126004372998078634) (lf 128655075131446) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 123159866687700) (lf 1130534363923857512) (lf 123159866687700) (lf 123159866687700)) (node (lf 1941725) (lf 7453367402570055188518) (lf 1941725) (lf 1941725))) (node (node (lf 1400995) (lf 8264979100320919928860) (lf 1400995) (lf 1400995)) (node (lf 630853) (lf 8265105231896812109908) (lf 630853) (lf 630853)) (node (lf 7181492323) (lf 7969876220142187741192) (lf 7181492323) (lf 7181492323)) (lf 3522861))) (node (node (node (lf 4630683653) (lf 3441009) (lf 4630683653) (lf 4630683653)) (node (lf 1351112876781576204) (lf 8855301941074556616748) (lf 1351112876781576204) (lf 1351112876781576204)) (node (lf 15906480269) (lf 1103492968776024076) (lf 15906480269) (lf 15906480269)) (node (lf 131407411765419) (lf 7231871355800711905300) (lf 131407411765419) (lf 131407411765419))) (node (node (lf 1812111379) (lf 1409068) (lf 1812111379) (lf 1812111379)) (node (lf 134152566751380) (lf 9150566944242804670516) (lf 134152566751380) (lf 134152566751380)) (node (lf 9003002018649834406084) (lf 1130500274902138922) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 2023651) (lf 7969849208440028119066) (lf 2023651) (lf 2023651))) (node (node (lf 18143888236565) (lf 123159932829786) (lf 18143888236565) (lf 18143888236565)) (node (lf 35738356244535) (lf 8634058113476532584506) (lf 35738356244535) (lf 35738356244535)) (node (lf 9224371956933029675162) (lf 7010429355525432049672) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 3211529) (lf 8560172049193664806954) (lf 3211529) (lf 3211529))) (node (node (lf 98967590600866) (lf 8486484144393913319452) (lf 98967590600866) (lf 98967590600866)) (node (lf 56630151012419) (lf 8855419057754612645974) (lf 56630151012419) (lf 56630151012419)) (node (lf 65427989127207) (lf 5682263784414951669772) (lf 65427989127207) (lf 65427989127207)) (lf 3359035))) (node (node (node (lf 92368641532036) (lf 3375485) (lf 92368641532036) (lf 92368641532036)) (node (lf 4228243499) (lf 9150638997438796218412) (lf 4228243499) (lf 4228243499)) (node (lf 14966972619) (lf 1130534358286712852) (lf 14966972619) (lf 14966972619)) (node (lf 62129856897103) (lf 7969876226739257507860) (lf 62129856897103) (lf 62129856897103))) (node (node (lf 10182836931262867980292) (lf 119858981978166) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 855784546461073558) (lf 8633913996089433210934) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 119311441649815) (lf 1130522265537675312) (lf 119311441649815) (lf 119311441649815)) (node (lf 8121147447) (lf 7010510433512864399392) (lf 8121147447) (lf 8121147447))) (node (node (lf 2214846491) (lf 136355146301546) (lf 2214846491) (lf 2214846491)) (node (lf 4362592289) (lf 7896161332227578953792) (lf 4362592289) (lf 4362592289)) (node (lf 53332690034767) (lf 8559964864919107715080) (lf 53332690034767) (lf 53332690034767)) (node (lf 3195157) (lf 8781560002974881234992) (lf 3195157) (lf 3195157))) (node (node (lf 1035927981128999074) (lf 100066832859176) (lf 1035927981128999074) (lf 1035927981128999074)) (node (lf 5973270537) (lf 128657491050586) (lf 5973270537) (lf 5973270537)) (node (lf 128108608413863) (lf 7010456379322219577356) (lf 128108608413863) (lf 128108608413863)) (lf 3342663))) (node (node (node (lf 918820095555379332) (lf 119857237147676) (lf 918820095555379332) (lf 918820095555379332)) (node (lf 106114751766673) (lf 8633913994989921583156) (lf 106114751766673) (lf 106114751766673)) (node (lf 131956429389968) (lf 1130511268944838682) (lf 131956429389968) (lf 131956429389968)) (node (lf 1974385) (lf 7453205264187376533526) (lf 1974385) (lf 1974385))) (node (node (lf 1252030385236402194) (lf 117660629778496) (lf 1252030385236402194) (lf 1252030385236402194)) (node (lf 1405158271735988264) (lf 8486457137089800208438) (lf 1405158271735988264) (lf 1405158271735988264)) (node (lf 53332287348821) (lf 1130534361507938372) (lf 53332287348821) (lf 53332287348821)) (node (lf 136905708437736) (lf 8191264183819008819232) (lf 136905708437736) (lf 136905708437736))) (node (node (lf 10625756967207516225552) (lf 9150359765465805717532) (lf 10625756967207516225552) (lf 10625756967207516225552)) (node (lf 97322144410151951708749891) (lf 128655746220096) (lf 97322144410151951708749891) (lf 97322144410151951708749891)) (node (lf 53332690018337) (lf 8560036922513145774088) (lf 53332690018337) (lf 53332690018337)) (node (lf 3244321) (lf 8560289153779092930622) (lf 3244321) (lf 3244321))) (node (node (lf 15637749927) (lf 123156577386536) (lf 15637749927) (lf 15637749927)) (node (lf 12175328513094859710530) (lf 136355146301546) (lf 12175328513094859710530) (lf 12175328513094859710530)) (node (lf 8121032807) (lf 7453340366678639755276) (lf 8121032807) (lf 8121032807)) (lf 3408215)))) (node (node (node (node (lf 1335429) (lf 3539301) (lf 1335429) (lf 1335429)) (node (lf 102266125508770) (lf 7822257251347178405932) (lf 102266125508770) (lf 102266125508770)) (node (lf 1495237412451287052) (lf 1130534357481406472) (lf 1495237412451287052) (lf 1495237412451287052)) (node (lf 136355549880488) (lf 7969669061156398088212) (lf 136355549880488) (lf 136355549880488))) (node (node (lf 9731940489) (lf 100067101294636) (lf 9731940489) (lf 9731940489)) (node (lf 12148170899) (lf 8634031088580233429044) (lf 12148170899) (lf 12148170899)) (node (lf 1531272257522516036) (lf 1130534359092019232) (lf 1531272257522516036) (lf 1531272257522516036)) (node (lf 1007699) (lf 7969885235038023893014) (lf 1007699) (lf 1007699))) (node (node (lf 10404369013426501156891) (lf 126458065109076) (lf 10404369013426501156891) (lf 10404369013426501156891)) (node (lf 9224227823600260169882) (lf 8043645209526441345082) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 136354476007636) (lf 5903588682303826657288) (lf 136354476007636) (lf 136354476007636)) (node (lf 3195139) (lf 7969885243834116915238) (lf 3195139) (lf 3195139))) (node (node (lf 12013854883) (lf 102265050841116) (lf 12013854883) (lf 12013854883)) (node (lf 117111747289283) (lf 119860995244116) (lf 117111747289283) (lf 117111747289283)) (node (lf 15504007331) (lf 7969885227341442498568) (lf 15504007331) (lf 15504007331)) (lf 3260721))) (node (node (node (lf 13221568645) (lf 3424627) (lf 13221568645) (lf 13221568645)) (node (lf 11611234445) (lf 8486457131592242069548) (lf 11611234445) (lf 11611234445)) (node (lf 1695823) (lf 1130534357749841932) (lf 1695823) (lf 1695823)) (node (lf 9224444023324234301610) (lf 7453250299084138692628) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 10134659219) (lf 116560312827956) (lf 10134659219) (lf 10134659219)) (node (lf 4228309015) (lf 9150620987438333214772) (lf 4228309015) (lf 4228309015)) (node (lf 9003002018649834291348) (lf 1103492970789290026) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 2056403) (lf 7969876230037792391194) (lf 2056403) (lf 2056403))) (node (node (lf 10478020865789331144716) (lf 136354072559706) (lf 10478020865789331144716) (lf 10478020865789331144716)) (node (lf 11732417495893935505438) (lf 9150593969139103825978) (lf 11732417495893935505438) (lf 11732417495893935505438)) (node (lf 15101305051) (lf 7969660047360073564168) (lf 15101305051) (lf 15101305051)) (node (lf 3178765) (lf 8191264189316566958122) (lf 3178765) (lf 3178765))) (node (node (lf 98967590600836) (lf 8634112140179386712092) (lf 98967590600836) (lf 98967590600836)) (node (lf 127007486173379) (lf 123159664394326) (lf 127007486173379) (lf 127007486173379)) (node (lf 65428391780423) (lf 6493920523659648335884) (lf 65428391780423) (lf 65428391780423)) (lf 3211583))) (node (node (node (lf 24740152582149) (lf 3473789) (lf 24740152582149) (lf 24740152582149)) (node (lf 7449600047) (lf 136350985551916) (lf 7449600047) (lf 7449600047)) (node (lf 16040845519) (lf 1130496975025029142) (lf 16040845519) (lf 16040845519)) (node (lf 13503521126143398363182) (lf 8191246162823429537812) (lf 13503521126143398363182) (lf 13503521126143398363182))) (node (node (lf 117108525670547) (lf 131953610063926) (lf 117108525670547) (lf 117108525670547)) (node (lf 1107989974220062870) (lf 7896071254737473241142) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 118211661586583) (lf 1130511271360757822) (lf 118211661586583) (lf 118211661586583)) (node (lf 16712130791) (lf 7305703374689027883040) (lf 16712130791) (lf 16712130791))) (node (node (lf 2080595991) (lf 2031736) (lf 2080595991) (lf 2080595991)) (node (lf 4362477601) (lf 8855392024062220468288) (lf 4362477601) (lf 4362477601)) (node (lf 12913153249393756454942) (lf 8559982879317617229832) (lf 12913153249393756454942) (lf 12913153249393756454942)) (node (lf 3211543) (lf 7305793463174249873470) (lf 3211543) (lf 3211543))) (node (node (lf 3288670247) (lf 105564391079976) (lf 3288670247) (lf 3288670247)) (node (lf 7046995977) (lf 126458870415456) (lf 7046995977) (lf 7046995977)) (node (lf 135805726941383) (lf 7010483400919983849484) (lf 135805726941383) (lf 135805726941383)) (lf 3244363))) (node (node (node (lf 253969) (lf 1277980) (lf 253969) (lf 253969)) (node (lf 132503030800529) (lf 7527136372163099492404) (lf 132503030800529) (lf 132503030800529)) (node (lf 5704933443) (lf 1130514567479771162) (lf 5704933443) (lf 5704933443)) (node (lf 202317723713584) (lf 7969741119849947774998) (lf 202317723713584) (lf 202317723713584))) (node (node (lf 10256777044239291965458) (lf 128655746220096) (lf 10256777044239291965458) (lf 10256777044239291965458)) (node (lf 1531963) (lf 8043744286519220420662) (lf 1531963) (lf 1531963)) (node (lf 66526963769431) (lf 1130531063107223622) (lf 66526963769431) (lf 66526963769431)) (node (lf 2056315) (lf 8560289137286418513952) (lf 2056315) (lf 2056315))) (node (node (lf 123708011454621) (lf 7896017197248293535772) (lf 123708011454621) (lf 123708011454621)) (node (lf 15235326147) (lf 8486457149184428113996) (lf 15235326147) (lf 15235326147)) (node (lf 15101321437) (lf 8560054936911655288840) (lf 15101321437) (lf 15101321437)) (node (lf 3211559) (lf 8781541999571487998020) (lf 3211559) (lf 3211559))) (node (node (lf 11879653513) (lf 128654135607336) (lf 11879653513) (lf 11879653513)) (node (lf 120410416455883) (lf 1130485978969063432) (lf 120410416455883) (lf 120410416455883)) (node (lf 8121032807) (lf 7453367388276404027404) (lf 8121032807) (lf 8121032807)) (lf 3440987)))) (node (node (node (node (lf 1597603) (lf 3457387) (lf 1597603) (lf 1597603)) (node (lf 128655344099490) (lf 8855274919476792344620) (lf 128655344099490) (lf 128655344099490)) (node (lf 15906480331) (lf 1130485979237498892) (lf 15906480331) (lf 15906480331)) (node (lf 61030076604459) (lf 7305604288900155785236) (lf 61030076604459) (lf 61030076604459))) (node (node (lf 10805715081) (lf 116559775957036) (lf 10805715081) (lf 10805715081)) (node (lf 12550824099) (lf 8043744285419708792884) (lf 12550824099) (lf 12550824099)) (node (lf 1531272257522401300) (lf 1130511269750145062) (lf 1531272257522401300) (lf 1531272257522401300)) (node (lf 679987) (lf 7305631313796454940698) (lf 679987) (lf 679987))) (node (node (lf 120407060603027) (lf 1736788) (lf 120407060603027) (lf 120407060603027)) (node (lf 4094124061) (lf 8855301948771138011194) (lf 4094124061) (lf 4094124061)) (node (lf 52232909840411) (lf 7969624018563054534664) (lf 52232909840411) (lf 52232909840411)) (node (lf 3260675) (lf 8191327237512327004198) (lf 3260675) (lf 3260675))) (node (node (lf 11611218083) (lf 8486367050803601473564) (lf 11611218083) (lf 11611218083)) (node (lf 112163408068740) (lf 9150621005030519259220) (lf 112163408068740) (lf 112163408068740)) (node (lf 195720049868868) (lf 8560199052099731406856) (lf 195720049868868) (lf 195720049868868)) (lf 3506485))) (node (node (node (lf 1220741) (lf 3252619) (lf 1220741) (lf 1220741)) (node (lf 130304007577741) (lf 117659287601196) (lf 130304007577741) (lf 130304007577741)) (node (lf 6375989319) (lf 1130494775867523092) (lf 6375989319) (lf 6375989319)) (node (lf 15906726093) (lf 8560081965106489327636) (lf 15906726093) (lf 15906726093))) (node (node (lf 10403111059) (lf 126455917625396) (lf 10403111059) (lf 10403111059)) (node (lf 65425170161703) (lf 128654940913716) (lf 65425170161703) (lf 65425170161703)) (node (lf 48934106488855) (lf 1130525563669954602) (lf 48934106488855) (lf 48934106488855)) (node (lf 1728691) (lf 8560181047596826542106) (lf 1728691) (lf 1728691))) (node (node (lf 88521223348365) (lf 131956428636256) (lf 88521223348365) (lf 88521223348365)) (node (lf 105565935583414) (lf 9150639005135377612858) (lf 105565935583414) (lf 105565935583414)) (node (lf 15101305045) (lf 5682272789415183171592) (lf 15101305045) (lf 15101305045)) (node (lf 3293453) (lf 7231979457584931782704) (lf 3293453) (lf 3293453))) (node (node (lf 10847144907794660253730) (lf 9150666010240467468316) (lf 10847144907794660253730) (lf 10847144907794660253730)) (node (lf 126457663250626) (lf 128657222615126) (lf 126457663250626) (lf 126457663250626)) (node (lf 108203214755541699262988326) (lf 7453151215494289850380) (lf 108203214755541699262988326) (lf 108203214755541699262988326)) (lf 3350935))) (node (node (node (lf 9887797121270329483268) (lf 92369446043676) (lf 9887797121270329483268) (lf 9887797121270329483268)) (node (lf 62126769446957) (lf 8043600170231632674868) (lf 62126769446957) (lf 62126769446957)) (node (lf 16175079629) (lf 1130514567211335702) (lf 16175079629) (lf 16175079629)) (node (lf 132507192058063) (lf 8191327227616722354196) (lf 132507192058063) (lf 132507192058063))) (node (node (lf 117110136348821) (lf 116560715481146) (lf 117110136348821) (lf 117110136348821)) (node (lf 8120623157) (lf 105565330604086) (lf 8120623157) (lf 8120623157)) (node (lf 135804116066455) (lf 1130514569895690302) (lf 135804116066455) (lf 135804116066455)) (node (lf 16577781943) (lf 7453340377673756033056) (lf 16577781943) (lf 16577781943))) (node (node (lf 6375596055) (lf 6862963500321660567580) (lf 6375596055) (lf 6375596055)) (node (lf 12953567408) (lf 8486466149786613104704) (lf 12953567408) (lf 12953567408)) (node (lf 123710025162959) (lf 8560009900915381501960) (lf 123710025162959) (lf 123710025162959)) (node (lf 3162395) (lf 8560172060188781084734) (lf 3162395) (lf 3162395))) (node (node (lf 7046766631) (lf 8043735271623384268840) (lf 7046766631) (lf 7046766631)) (node (lf 1477237858288304136) (lf 8855491124144743727206) (lf 1477237858288304136) (lf 1477237858288304136)) (node (lf 9076870068535266394310) (lf 8560009903114404757516) (lf 9076870068535266394310) (lf 9076870068535266394310)) (lf 3457357))) (node (node (node (lf 647199) (lf 105564391079976) (lf 647199) (lf 647199)) (node (lf 1080961228892078224) (lf 8855301945472603127860) (lf 1080961228892078224) (lf 1080961228892078224)) (node (lf 14698586323) (lf 1130534358689366042) (lf 14698586323) (lf 14698586323)) (node (lf 16175194345) (lf 7453250300183650320406) (lf 16175194345) (lf 16175194345))) (node (node (lf 117659959222418) (lf 116561923440716) (lf 117659959222418) (lf 117659959222418)) (node (lf 34638576050203) (lf 8855419040162426601526) (lf 34638576050203) (lf 34638576050203)) (node (lf 8120901717) (lf 1130525565817438282) (lf 8120901717) (lf 8120901717)) (node (lf 2056427) (lf 7453277330577507614758) (lf 2056427) (lf 2056427))) (node (node (lf 123158188531868) (lf 9150395794262824747036) (lf 123158188531868) (lf 123158188531868)) (node (lf 14161633475) (lf 8043744298613848326220) (lf 14161633475) (lf 14161633475)) (node (lf 15101305049) (lf 8560081958509419560968) (lf 15101305049) (lf 15101305049)) (node (lf 3326247) (lf 8781623064364780814404) (lf 3326247) (lf 3326247))) (node (node (lf 1044931881915957384) (lf 6715425585324827770924) (lf 1044931881915957384) (lf 1044931881915957384)) (node (lf 129207314784459) (lf 1130496974085505032) (lf 129207314784459) (lf 129207314784459)) (node (lf 991337) (lf 7453376395475658784780) (lf 991337) (lf 991337)) (lf 3277151))))) (node (node (node (node (node (lf 286725) (lf 3490145) (lf 286725) (lf 286725)) (node (lf 32438747488291) (lf 9150395803058917769260) (lf 32438747488291) (lf 32438747488291)) (node (lf 981897982156300482) (lf 1103492968507588616) (lf 981897982156300482) (lf 981897982156300482)) (node (lf 132506789404841) (lf 8560199054298754662412) (lf 132506789404841) (lf 132506789404841))) (node (node (lf 1187857) (lf 123156577386536) (lf 1187857) (lf 1187857)) (node (lf 3959857203) (lf 8633995059783214399540) (lf 3959857203) (lf 3959857203)) (node (lf 14430134419) (lf 1130511269347491872) (lf 14430134419) (lf 14430134419)) (node (lf 16175177905) (lf 7453340372176197894166) (lf 16175177905) (lf 16175177905))) (node (node (lf 50029725442067) (lf 128656551526476) (lf 50029725442067) (lf 50029725442067)) (node (lf 105015911276715) (lf 126456051843126) (lf 105015911276715) (lf 105015911276715)) (node (lf 136904298930391) (lf 1130534362850115672) (lf 136904298930391) (lf 136904298930391)) (node (lf 2056429) (lf 8191210143922015158310) (lf 2056429) (lf 2056429))) (node (node (lf 3422871587) (lf 7527109337371195686940) (lf 3422871587) (lf 3422871587)) (node (lf 46734412128323) (lf 128656551526476) (lf 46734412128323) (lf 46734412128323)) (node (lf 1859683) (lf 8560145008904202862600) (lf 1859683) (lf 1859683)) (node (lf 3309867) (lf 8781623065464292442182) (lf 3309867) (lf 3309867)))) (node (node (node (lf 4630585349) (lf 3342703) (lf 4630585349) (lf 4630585349)) (node (lf 33538393350157) (lf 8043645201829859950636) (lf 33538393350157) (lf 33538393350157)) (node (lf 15906480325) (lf 1130500272888872972) (lf 15906480325) (lf 15906480325)) (node (lf 130307900137643) (lf 7305631310497920057364) (lf 130307900137643) (lf 130307900137643))) (node (node (lf 1450129) (lf 128654404042796) (lf 1450129) (lf 1450129)) (node (lf 4094074901) (lf 8265123228703135580212) (lf 4094074901) (lf 4094074901)) (node (lf 121510599237781) (lf 1130522264866586662) (lf 121510599237781) (lf 121510599237781)) (node (lf 2007251) (lf 7453250302382673575962) (lf 2007251) (lf 2007251))) (node (node (lf 981886983818403986) (lf 131955757547606) (lf 981886983818403986) (lf 981886983818403986)) (node (lf 4094074909) (lf 9150539925943575281722) (lf 4094074909) (lf 4094074909)) (node (lf 122610245066907) (lf 6124985639985762959368) (lf 122610245066907) (lf 122610245066907)) (node (lf 3514795) (lf 7969849217236121141290) (lf 3514795) (lf 3514795))) (node (node (lf 12148088965) (lf 8265096193911231774748) (lf 12148088965) (lf 12148088965)) (node (lf 6912794691) (lf 131955623329876) (lf 6912794691) (lf 6912794691)) (node (lf 1892455) (lf 8560289124092278980616) (lf 1892455) (lf 1892455)) (lf 3277113))) (node (node (node (lf 1188972292932182020) (lf 3506553) (lf 1188972292932182020) (lf 1188972292932182020)) (node (lf 4228259887) (lf 8634112148975479734316) (lf 4228259887) (lf 4228259887)) (node (lf 1827023) (lf 1130514567077117972) (lf 1827023) (lf 1827023)) (node (lf 1080994218401956012) (lf 8781505944386189901844) (lf 1080994218401956012) (lf 1080994218401956012))) (node (node (lf 7748434236364146507923) (lf 105565330604086) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 135802505322663) (lf 7896044233139708969014) (lf 135802505322663) (lf 135802505322663)) (node (lf 122610110881991) (lf 1130512369932877872) (lf 122610110881991) (lf 122610110881991)) (node (lf 2023543) (lf 8191327230915257237530) (lf 2023543) (lf 2023543))) (node (node (lf 990879889489084556) (lf 136354877866086) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 1581121) (lf 8043699256020504772672) (lf 1581121) (lf 1581121)) (node (lf 14832738461) (lf 7453160220494521352200) (lf 14832738461) (lf 14832738461)) (node (lf 3293455) (lf 7969885249331675054128) (lf 3293455) (lf 3293455))) (node (node (lf 127005875298467) (lf 98967321215016) (lf 127005875298467) (lf 127005875298467)) (node (lf 7047012421) (lf 126458467762266) (lf 7047012421) (lf 7047012421)) (node (lf 131407277777095) (lf 7305586270103599759372) (lf 131407277777095) (lf 131407277777095)) (lf 3211591))) (node (node (node (lf 112710479093893) (lf 105563585773596) (lf 112710479093893) (lf 112710479093893)) (node (lf 91882494649641645491159056) (lf 7822257255745224917044) (lf 91882494649641645491159056) (lf 91882494649641645491159056)) (node (lf 123159128408208) (lf 1130496975293464602) (lf 123159128408208) (lf 123159128408208)) (node (lf 131957436268750) (lf 7453178242589612261398) (lf 131957436268750) (lf 131957436268750))) (node (node (lf 954862087049461892) (lf 1523770) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 8120705077) (lf 112162400469046) (lf 8120705077) (lf 8120705077)) (node (lf 9076798002144061472918) (lf 1103492972534120516) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 1693419988264484952) (lf 8560172043696106668064) (lf 1693419988264484952) (lf 1693419988264484952))) (node (node (lf 10625612834976808796176) (lf 8486276978811053899804) (lf 10625612834976808796176) (lf 10625612834976808796176)) (node (lf 4765294659) (lf 8634112159970596012096) (lf 4765294659) (lf 4765294659)) (node (lf 123160269340878) (lf 7453232278088559411208) (lf 123160269340878) (lf 123160269340878)) (node (lf 3473693) (lf 8191327250706466537534) (lf 3473693) (lf 3473693))) (node (node (lf 7046766601) (lf 8634058103580927934504) (lf 7046766601) (lf 7046766601)) (node (lf 58829979639883) (lf 136354877866086) (lf 58829979639883) (lf 58829979639883)) (node (lf 9076870067985174806694) (lf 7453250294686092181516) (lf 9076870067985174806694) (lf 9076870067985174806694)) (lf 3473749)))) (node (node (node (node (lf 548899) (lf 3424613) (lf 548899) (lf 548899)) (node (lf 10994736881380318601250) (lf 100067101294636) (lf 10994736881380318601250) (lf 10994736881380318601250)) (node (lf 1053962173398212802) (lf 1130525561388253192) (lf 1053962173398212802) (lf 1053962173398212802)) (node (lf 131957033582760) (lf 5682272796012252938260) (lf 131957033582760) (lf 131957033582760))) (node (node (lf 2214731785) (lf 136350717116456) (lf 2214731785) (lf 2214731785)) (node (lf 12282405043) (lf 8043735278220454035508) (lf 12282405043) (lf 12282405043)) (node (lf 1744981) (lf 1130522264463933472) (lf 1744981) (lf 1744981)) (node (lf 974947) (lf 7305793441184017317910) (lf 974947) (lf 974947))) (node (node (lf 50031738707987) (lf 117661971955796) (lf 50031738707987) (lf 50031738707987)) (node (lf 1126004372998078618) (lf 136351656640566) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 1117015867454570708) (lf 5460866824533992112136) (lf 1117015867454570708) (lf 1117015867454570708)) (node (lf 137455329968348) (lf 7969876236634862157862) (lf 137455329968348) (lf 137455329968348))) (node (node (lf 1466531) (lf 8633913981795782049820) (lf 1466531) (lf 1466531)) (node (lf 696389) (lf 8634040113371674230868) (lf 696389) (lf 696389)) (node (lf 6913024067) (lf 8560172030501967134728) (lf 6913024067) (lf 6913024067)) (lf 3178801))) (node (node (node (lf 9463472261) (lf 3457393) (lf 9463472261) (lf 9463472261)) (node (lf 11879686315) (lf 9150449846254446313516) (lf 11879686315) (lf 11879686315)) (node (lf 121509793800333) (lf 909804098797781004) (lf 121509793800333) (lf 121509793800333)) (node (lf 129207851638955) (lf 7453232284685629177876) (lf 129207851638955) (lf 129207851638955))) (node (node (lf 1812127763) (lf 102266661453876) (lf 1812127763) (lf 1812127763)) (node (lf 1499191) (lf 119858847760436) (lf 1499191) (lf 1499191)) (node (lf 9003002018649834406036) (lf 1130507971483648042) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 2023635) (lf 8560145018799807512602) (lf 2023635) (lf 2023635))) (node (node (lf 18143888236557) (lf 126458467762266) (lf 18143888236557) (lf 18143888236557)) (node (lf 34638576148527) (lf 119859250413626) (lf 34638576148527) (lf 34638576148527)) (node (lf 9224371956933029609626) (lf 7231790284410349322248) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 3227913) (lf 7453376411968333201450) (lf 3227913) (lf 3227913))) (node (node (lf 94569275605124) (lf 8634058096983858167836) (lf 94569275605124) (lf 94569275605124)) (node (lf 56630687948871) (lf 119861129461846) (lf 56630687948871) (lf 56630687948871)) (node (lf 57731273252903) (lf 5903624713299868942348) (lf 57731273252903) (lf 57731273252903)) (lf 3473723))) (node (node (node (lf 11275411588) (lf 3391869) (lf 11275411588) (lf 11275411588)) (node (lf 7449468971) (lf 128654404042796) (lf 7449468971) (lf 7449468971)) (node (lf 16040714443) (lf 1130488178931875862) (lf 16040714443) (lf 16040714443)) (node (lf 61030076833871) (lf 8560172037099036901396) (lf 61030076833871) (lf 61030076833871))) (node (node (lf 10182981046450943836164) (lf 123157516910646) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 1107989974220161190) (lf 102266795671606) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 135804250415255) (lf 1130525564072607792) (lf 135804250415255) (lf 135804250415255)) (node (lf 7986798679) (lf 7453232291282698944544) (lf 7986798679) (lf 7986798679))) (node (node (lf 2214846487) (lf 1917034) (lf 2214846487) (lf 2214846487)) (node (lf 35738356162593) (lf 8043735284817523802176) (lf 35738356162593) (lf 35738356162593)) (node (lf 53332690001999) (lf 5903651732698609958920) (lf 53332690001999) (lf 53332690001999)) (node (lf 3227925) (lf 8191327243009885143088) (lf 3227925) (lf 3227925))) (node (node (lf 126456052383911) (lf 8486340035802906968104) (lf 126456052383911) (lf 126456052383911)) (node (lf 7047012361) (lf 131956025983066) (lf 7047012361) (lf 7047012361)) (node (lf 131407143526599) (lf 7305604284502109274124) (lf 131407143526599) (lf 131407143526599)) (lf 3408201))) (node (node (node (lf 918828891648401540) (lf 128653330300956) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 132504104607917) (lf 8855274923874838855732) (lf 132504104607917) (lf 132504104607917)) (node (lf 1728595) (lf 1130512368456482842) (lf 1728595) (lf 1728595)) (node (lf 62129856913457) (lf 8191075027137100775446) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 1252047977422446610) (lf 119859653066816) (lf 1252047977422446610) (lf 1252047977422446610)) (node (lf 11511308769138041061416) (lf 8634031089679745056822) (lf 11511308769138041061416) (lf 11511308769138041061416)) (node (lf 5973401685) (lf 1130514570432561222) (lf 5973401685) (lf 5973401685)) (node (lf 136905708437720) (lf 8560199065293870940192) (lf 136905708437720) (lf 136905708437720))) (node (node (lf 10625756967207516209168) (lf 94568469331996) (lf 10625756967207516209168) (lf 10625756967207516209168)) (node (lf 13356277955) (lf 9150666030031676768320) (lf 13356277955) (lf 13356277955)) (node (lf 193520556818520) (lf 8781397851398063046664) (lf 193520556818520) (lf 193520556818520)) (node (lf 3277089) (lf 8781695118660283990078) (lf 3277089) (lf 3277089))) (node (node (lf 97318121824393) (lf 9150620980841263448104) (lf 97318121824393) (lf 97318121824393)) (node (lf 12175328519692063703115) (lf 136355548954736) (lf 12175328519692063703115) (lf 12175328519692063703115)) (node (lf 860263) (lf 7969849200743446724620) (lf 860263) (lf 860263)) (lf 3490135)))) (node (node (node (node (lf 1597573) (lf 3359079) (lf 1597573) (lf 1597573)) (node (lf 128654404575394) (lf 8043618180232095678508) (lf 128654404575394) (lf 128654404575394)) (node (lf 182524098150412) (lf 1103463281961631756) (lf 182524098150412) (lf 182524098150412)) (node (lf 1925227) (lf 8191029990041315360788) (lf 1925227) (lf 1925227))) (node (node (lf 10805715085) (lf 102266124582956) (lf 10805715085) (lf 10805715085)) (node (lf 12550856883) (lf 8855392017465150701620) (lf 12550856883) (lf 12550856883)) (node (lf 1531272257522515988) (lf 1130496976098770982) (lf 1531272257522515988) (lf 1531272257522515988)) (node (lf 1007667) (lf 8191327228716233981974) (lf 1007667) (lf 1007667))) (node (node (lf 10404369013426366930962) (lf 128657088397396) (lf 10404369013426366930962) (lf 10404369013426366930962)) (node (lf 4362575931) (lf 8265006138411358617658) (lf 4362575931) (lf 4362575931)) (node (lf 1794139) (lf 6124949611188743929864) (lf 1794139) (lf 1794139)) (node (lf 3219847) (lf 8191264187117543702566) (lf 3219847) (lf 3219847))) (node (node (lf 15235080355) (lf 7527136358968959959068) (lf 15235080355) (lf 15235080355)) (node (lf 117111747289221) (lf 8634085149367948017748) (lf 117111747289221) (lf 117111747289221)) (node (lf 15772442819) (lf 8191246156226359771144) (lf 15772442819) (lf 15772442819)) (lf 3309873))) (node (node (node (lf 10000375941) (lf 3473779) (lf 10000375941) (lf 10000375941)) (node (lf 15906218155) (lf 9150539918246993887276) (lf 15906218155) (lf 15906218155)) (node (lf 5302214727) (lf 1130485979774369812) (lf 5302214727) (lf 5302214727)) (node (lf 9224435015574619766954) (lf 8560054943508725055508) (lf 9224435015574619766954) (lf 9224435015574619766954))) (node (node (lf 10403094675) (lf 117659824472116) (lf 10403094675) (lf 10403094675)) (node (lf 3691307031) (lf 126455917625396) (lf 3691307031) (lf 3691307031)) (node (lf 1761367) (lf 909820591472197674) (lf 1761367) (lf 1761367)) (node (lf 2056371) (lf 8560172040397571784730) (lf 2056371) (lf 2056371))) (node (node (lf 88521223397525) (lf 1785946) (lf 88521223397525) (lf 88521223397525)) (node (lf 11732417495893667069982) (lf 8634112156672061128762) (lf 11732417495893667069982) (lf 11732417495893667069982)) (node (lf 14832853205) (lf 8191020976244990836744) (lf 14832853205) (lf 14832853205)) (node (lf 3195149) (lf 8560199070791429079082) (lf 3195149) (lf 3195149))) (node (node (lf 56628540153895) (lf 8855473069064303984668) (lf 56628540153895) (lf 56628540153895)) (node (lf 127008023044291) (lf 8634112172065223917654) (lf 127008023044291) (lf 127008023044291)) (node (lf 65428391780391) (lf 7010429357724455305228) (lf 65428391780391) (lf 65428391780391)) (lf 3244351))) (node (node (node (lf 42334217805837) (lf 3506557) (lf 42334217805837) (lf 42334217805837)) (node (lf 1450033) (lf 7084369478396991160372) (lf 1450033) (lf 1450033)) (node (lf 15101190349) (lf 1130500273559961622) (lf 15101190349) (lf 15101190349)) (node (lf 13503516619794991923246) (lf 7969903248337021779988) (lf 13503516619794991923246) (lf 13503516619794991923246))) (node (node (lf 117110136283283) (lf 136351656640566) (lf 117110136283283) (lf 117110136283283)) (node (lf 9076653868811560468630) (lf 8043645207327418089526) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 135804653068487) (lf 1130512370872401982) (lf 135804653068487) (lf 135804653068487)) (node (lf 16712130775) (lf 7453277327278972731424) (lf 16712130775) (lf 16712130775))) (node (node (lf 4228112411) (lf 8633832917002489233436) (lf 4228112411) (lf 4228112411)) (node (lf 11806208975238779502624) (lf 9150539929242110165056) (lf 11806208975238779502624) (lf 11806208975238779502624)) (node (lf 12913148743045081579550) (lf 6125039683181291503624) (lf 12913148743045081579550) (lf 12913148743045081579550)) (node (lf 3227927) (lf 7453367415764194721854) (lf 3227927) (lf 3227927))) (node (node (lf 26940786663433) (lf 7822338313941447966760) (lf 26940786663433) (lf 26940786663433)) (node (lf 7047159817) (lf 128657893703776) (lf 7047159817) (lf 7047159817)) (node (lf 135805726941351) (lf 7305631306099873546252) (lf 135805726941351) (lf 135805726941351)) (lf 3260747))) (node (node (node (lf 385041) (lf 98967321215016) (lf 385041) (lf 385041)) (node (lf 132504104607889) (lf 7822284277342989189172) (lf 132504104607889) (lf 132504104607889)) (node (lf 6107619411) (lf 1130522264061280282) (lf 6107619411) (lf 6107619411)) (node (lf 202317723664432) (lf 8191102048734865047574) (lf 202317723664432) (lf 202317723664432))) (node (node (lf 118209782145171) (lf 131954281152576) (lf 118209782145171) (lf 118209782145171)) (node (lf 34638710399003) (lf 8634040096878999814198) (lf 34638710399003) (lf 34638710399003)) (node (lf 8120901719) (lf 1130534361642156102) (lf 8120901719) (lf 8120901719)) (node (lf 1007723) (lf 7010528451209908797478) (lf 1007723) (lf 1007723))) (node (node (lf 123708011454609) (lf 8264952078723155656732) (lf 123708011454609) (lf 123708011454609)) (node (lf 13624729795) (lf 8634031101774372962380) (lf 13624729795) (lf 13624729795)) (node (lf 15101321433) (lf 8781415865796572561416) (lf 15101321433) (lf 15101321433)) (node (lf 3227943) (lf 8560199085085080240196) (lf 3227943) (lf 3227943))) (node (node (lf 15637815465) (lf 9150666016837537234984) (lf 15637815465) (lf 15637815465)) (node (lf 129206509478091) (lf 1130488177992351752) (lf 129206509478091) (lf 129206509478091)) (node (lf 8121098345) (lf 7969876222341210996748) (lf 8121098345) (lf 8121098345)) (lf 3473755)))) (node (node (node (node (lf 106663500726404) (lf 3244399) (lf 106663500726404) (lf 106663500726404)) (node (lf 1417261) (lf 9150422824656682041388) (lf 1417261) (lf 1417261)) (node (lf 13758980237) (lf 1130488178260787212) (lf 13758980237) (lf 13758980237)) (node (lf 58830516477995) (lf 7453178241490100633620) (lf 58830516477995) (lf 58830516477995))) (node (node (lf 11879456905) (lf 117659287601196) (lf 11879456905) (lf 11879456905)) (node (lf 12550824083) (lf 8486466143189543338036) (lf 12550824083) (lf 12550824083)) (node (lf 119311307530437) (lf 1130512369261789222) (lf 119311307530437) (lf 119311307530437)) (node (lf 13651140118577370775602) (lf 7453205266386399789082) (lf 13651140118577370775602) (lf 13651140118577370775602))) (node (node (lf 120409073885339) (lf 119861129461846) (lf 120409073885339) (lf 120409073885339)) (node (lf 4362575925) (lf 105565599039546) (lf 4362575925) (lf 4362575925)) (node (lf 50033349713947) (lf 8559919828922833928200) (lf 50033349713947) (lf 50033349713947)) (node (lf 3293443) (lf 8560262118987189125158) (lf 3293443) (lf 3293443))) (node (node (lf 12148088995) (lf 8633941003393546321948) (lf 12148088995) (lf 12148088995)) (node (lf 116561454579844) (lf 126458065109076) (lf 116561454579844) (lf 116561454579844)) (node (lf 23891607650) (lf 8781559980984648679432) (lf 23891607650) (lf 23891607650)) (lf 3522869))) (node (node (node (lf 13221666949) (lf 3375481) (lf 13221666949) (lf 13221666949)) (node (lf 15906218125) (lf 8634058105779951190060) (lf 15906218125) (lf 15906218125)) (node (lf 7449731143) (lf 1130496974890811412) (lf 7449731143) (lf 7449731143)) (node (lf 15906726061) (lf 8781442893991406600212) (lf 15906726061) (lf 15906726061))) (node (node (lf 12013723795) (lf 128654940913716) (lf 12013723795) (lf 12013723795)) (node (lf 105015642841255) (lf 9150666023434607001652) (lf 105015642841255) (lf 105015642841255)) (node (lf 52232641372183) (lf 1130531061228175402) (lf 52232641372183) (lf 52232641372183)) (node (lf 9224480056518695862450) (lf 7969903251635556663322) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 121506840682645) (lf 136354475212896) (lf 121506840682645) (lf 121506840682645)) (node (lf 105565935583414) (lf 128655343566906) (lf 105565935583414) (lf 105565935583414)) (node (lf 15101305037) (lf 5903633718300100444168) (lf 15101305037) (lf 15101305037)) (node (lf 3162383) (lf 7453340386469849055280) (lf 3162383) (lf 3162383))) (node (node (lf 10847144912193109426215) (lf 131951865233436) (lf 10847144912193109426215) (lf 10847144912193109426215)) (node (lf 126458200121538) (lf 131955757547606) (lf 126458200121538) (lf 126458200121538)) (node (lf 131407277777123) (lf 7969660049559096819724) (lf 131407277777123) (lf 131407277777123)) (lf 3408193))) (node (node (node (lf 95118293082253) (lf 94568469331996) (lf 95118293082253) (lf 95118293082253)) (node (lf 62125695672337) (lf 8633895980591412068404) (lf 62125695672337) (lf 62125695672337)) (node (lf 15101173905) (lf 1130525562327777302) (lf 15101173905) (lf 15101173905)) (node (lf 131407411994831) (lf 8560262109091584475156) (lf 131407411994831) (lf 131407411994831))) (node (node (lf 117110136283269) (lf 117660227125306) (lf 117110136283269) (lf 117110136283269)) (node (lf 4362526761) (lf 7822338321638029361206) (lf 4362526761) (lf 4362526761)) (node (lf 9076798002144061571270) (lf 1130522266477199422) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 16577650871) (lf 7969849211738563002400) (lf 16577650871) (lf 16577650871))) (node (node (lf 6375858207) (lf 7084324429206577840156) (lf 6375858207) (lf 6375858207)) (node (lf 12953567392) (lf 117660629778496) (lf 12953567392) (lf 12953567392)) (node (lf 122610245099727) (lf 6272640657369000624136) (lf 122610245099727) (lf 122610245099727)) (node (lf 3195163) (lf 8781532989073698357310) (lf 3195163) (lf 3195163))) (node (node (lf 57727112241161) (lf 8634031081983163662376) (lf 57727112241161) (lf 57727112241161)) (node (lf 1663051) (lf 9150639029324633423974) (lf 1663051) (lf 1663051)) (node (lf 9076870068535266394278) (lf 7231871351402665394188) (lf 9076870068535266394278) (lf 9076870068535266394278)) (lf 3490125))) (node (node (node (lf 647215) (lf 112161460944936) (lf 647215) (lf 647215)) (node (lf 1080969475564863632) (lf 9150449850652492824628) (lf 1080969475564863632) (lf 1080969475564863632)) (node (lf 14295916739) (lf 1130494776672829472) (lf 14295916739) (lf 14295916739)) (node (lf 132507192074417) (lf 7010555464011580047382) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 14362787991) (lf 117661435084876) (lf 14362787991) (lf 14362787991)) (node (lf 32439015923739) (lf 9150566945342316298294) (lf 32439015923739) (lf 32439015923739)) (node (lf 8120967257) (lf 1130531063375659082) (lf 8120967257) (lf 8120967257)) (node (lf 2056411) (lf 8560081975002093977638) (lf 2056411) (lf 2056411))) (node (node (lf 1008911880453062800) (lf 7084369465202851627036) (lf 1008911880453062800) (lf 1008911880453062800)) (node (lf 15235375299) (lf 117661435084876) (lf 15235375299) (lf 15235375299)) (node (lf 123709890961569) (lf 7231979435594699227144) (lf 123709890961569) (lf 123709890961569)) (node (lf 3162411) (lf 8781695121958818873412) (lf 3162411) (lf 3162411))) (node (node (lf 1400875) (lf 6862999537914772619308) (lf 1400875) (lf 1400875)) (node (lf 120410416439491) (lf 1130500272620437512) (lf 120410416439491) (lf 120410416439491)) (node (lf 8121032745) (lf 8191246158425383026700) (lf 8121032745) (lf 8121032745)) (lf 3318163))))) (node (node (node (node (node (lf 548869) (lf 3514795) (lf 548869) (lf 548869)) (node (lf 10994520702001000833058) (lf 98967589650476) (lf 10994520702001000833058) (lf 10994520702001000833058)) (node (lf 1053955576194228418) (lf 909801899774525448) (lf 1053955576194228418) (lf 1053955576194228418)) (node (lf 136904835915945) (lf 8191327223218675843084) (lf 136904835915945) (lf 136904835915945))) (node (node (lf 1140957193) (lf 126455112319016) (lf 1140957193) (lf 1140957193)) (node (lf 3959873587) (lf 9150503893848021368884) (lf 3959873587) (lf 3959873587)) (node (lf 14698569923) (lf 1130512368859136032) (lf 14698569923) (lf 14698569923)) (node (lf 16175145137) (lf 7969849206241004863510) (lf 16175145137) (lf 16175145137))) (node (node (lf 50031738724379) (lf 131955086458956) (lf 50031738724379) (lf 50031738724379)) (node (lf 105015911276699) (lf 8855491097756464660534) (lf 105015911276699) (lf 105015911276699)) (node (lf 136904298930389) (lf 1130531064717836382) (lf 136904298930389) (lf 136904298930389)) (node (lf 2056413) (lf 8781505954281794551846) (lf 2056413) (lf 2056413))) (node (node (lf 6644097059) (lf 7822257242551085383708) (lf 6644097059) (lf 6644097059)) (node (lf 5704818755) (lf 9150666036628746534988) (lf 5704818755) (lf 5704818755)) (node (lf 843875) (lf 7305793433487435923464) (lf 843875) (lf 843875)) (node (lf 3375405) (lf 8781695123058330501190) (lf 3375405) (lf 3375405)))) (node (node (node (lf 1409392645) (lf 3375473) (lf 1409392645) (lf 1409392645)) (node (lf 1351112876781576234) (lf 8486367059599694495788) (lf 1351112876781576234) (lf 1351112876781576234)) (node (lf 13758931085) (lf 1130507969470382092) (lf 13758931085) (lf 13758931085)) (node (lf 131407411962059) (lf 7453205263087864905748) (lf 131407411962059) (lf 131407411962059))) (node (node (lf 1204243) (lf 131952938975276) (lf 1204243) (lf 1204243)) (node (lf 1387141674136125460) (lf 8634058110177997701172) (lf 1387141674136125460) (lf 1387141674136125460)) (node (lf 119311307415701) (lf 1130525563401519142) (lf 119311307415701) (lf 119311307415701)) (node (lf 2007219) (lf 7453277323980437848090) (lf 2007219) (lf 2007219))) (node (node (lf 119859250946194) (lf 136353804124246) (lf 119859250946194) (lf 119859250946194)) (node (lf 4094009373) (lf 116560715481146) (lf 4094009373) (lf 4094009373)) (node (lf 122610245001371) (lf 6272559592575707807752) (lf 122610245001371) (lf 122610245001371)) (node (lf 3383707) (lf 8781505956480817807402) (lf 3383707) (lf 3383707))) (node (node (lf 12148121733) (lf 8265105201110486532124) (lf 12148121733) (lf 12148121733)) (node (lf 6912860231) (lf 136353669906516) (lf 6912860231) (lf 6912860231)) (node (lf 61029942616135) (lf 8781695088973470040072) (lf 61029942616135) (lf 61029942616135)) (lf 3309881))) (node (node (node (lf 92368641532036) (lf 3187075) (lf 92368641532036) (lf 92368641532036)) (node (lf 7449485359) (lf 8855473077860397006892) (lf 7449485359) (lf 7449485359)) (node (lf 1958095) (lf 1103500665894404116) (lf 1958095) (lf 1958095)) (node (lf 1957999) (lf 7305793440084505690132) (lf 1957999) (lf 1957999))) (node (node (lf 1220629) (lf 112162400469046) (lf 1220629) (lf 1220629)) (node (lf 135802505322647) (lf 8043618185729653817398) (lf 135802505322647) (lf 135802505322647)) (node (lf 122610110881943) (lf 1103492971191943216) (lf 122610110881943) (lf 122610110881943)) (node (lf 8121147495) (lf 8560262112390119358490) (lf 8121147495) (lf 8121147495))) (node (node (lf 990878240020267148) (lf 1884262) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 35738356260913) (lf 9150503900445091135552) (lf 35738356260913) (lf 35738356260913)) (node (lf 1826911) (lf 7969669054559328321544) (lf 1826911) (lf 1826911)) (node (lf 3326223) (lf 7969903263730184568880) (lf 3326223) (lf 3326223))) (node (node (lf 100066833784994) (lf 7084369471799921393704) (lf 100066833784994) (lf 100066833784994)) (node (lf 4765294601) (lf 8855491117547673960538) (lf 4765294601) (lf 4765294601)) (node (lf 131407277777063) (lf 7453160222693544607756) (lf 131407277777063) (lf 131407277777063)) (lf 3227975))) (node (node (node (lf 112711552966797) (lf 116558702215196) (lf 112711552966797) (lf 112711552966797)) (node (lf 106114751766697) (lf 7896044232040197341236) (lf 106114751766697) (lf 106114751766697)) (node (lf 131955221430416) (lf 1130500273828397082) (lf 131955221430416) (lf 131955221430416)) (node (lf 131957436235982) (lf 7969687076654419230742) (lf 131957436235982) (lf 131957436235982))) (node (node (lf 954862087519248516) (lf 112163071557696) (lf 954862087519248516) (lf 954862087519248516)) (node (lf 8120606761) (lf 7896161326730020814902) (lf 8120606761) (lf 8120606761)) (node (lf 9076798001593970114710) (lf 1130522266879852612) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 136905775456473) (lf 7453376406470775062560) (lf 136905775456473) (lf 136905775456473))) (node (node (lf 10625756950164884652048) (lf 8633850931400998748188) (lf 10625756950164884652048) (lf 10625756950164884652048)) (node (lf 5033730115) (lf 126456722931776) (lf 5033730115) (lf 5033730115)) (node (lf 122610177982670) (lf 7969741112153366380552) (lf 122610177982670) (lf 122610177982670)) (node (lf 3178785) (lf 8560262132181328658494) (lf 3178785) (lf 3178785))) (node (node (lf 11879653543) (lf 9150566937645734903848) (lf 11879653543) (lf 11879653543)) (node (lf 58829979607107) (lf 9150666053121420951658) (lf 58829979607107) (lf 58829979607107)) (node (lf 1908841) (lf 7453277316283856453644) (lf 1908841) (lf 1908841)) (lf 3490133)))) (node (node (node (node (lf 1161964990027153412) (lf 3457381) (lf 1161964990027153412) (lf 1161964990027153412)) (node (lf 129205167038635) (lf 7084387488397454164012) (lf 129205167038635) (lf 129205167038635)) (node (lf 1679437) (lf 1044909888595886088) (lf 1679437) (lf 1679437)) (node (lf 136355080093864) (lf 7305586274501646270484) (lf 136355080093864) (lf 136355080093864))) (node (node (lf 3288473609) (lf 1376296) (lf 3288473609) (lf 3288473609)) (node (lf 12550840499) (lf 8265096207105371308084) (lf 12550840499) (lf 12550840499)) (node (lf 46734814781461) (lf 1130525562998865952) (lf 46734814781461) (lf 46734814781461)) (node (lf 974931) (lf 7969876227838769135638) (lf 974931) (lf 974931))) (node (node (lf 10404224882845128286226) (lf 119860995244116) (lf 10404224882845128286226) (lf 10404224882845128286226)) (node (lf 1126004372998013082) (lf 7527136375461634375738) (lf 1126004372998013082) (lf 1126004372998013082)) (node (lf 136354006221012) (lf 5534653800828964536328) (lf 136354006221012) (lf 136354006221012)) (node (lf 3162371) (lf 8560172046994641551398) (lf 3162371) (lf 3162371))) (node (node (lf 1859747) (lf 8855274910680699322396) (lf 1859747) (lf 1859747)) (node (lf 5704884293) (lf 117661971955796) (lf 5704884293) (lf 5704884293)) (node (lf 15772475619) (lf 8781532959386884407304) (lf 15772475619) (lf 15772475619)) (lf 3211569))) (node (node (node (lf 10000343173) (lf 3482023) (lf 10000343173) (lf 10000343173)) (node (lf 97318390292621) (lf 105564659515436) (lf 97318390292621) (lf 97318390292621)) (node (lf 130305886822541) (lf 1130514566540247052) (lf 130305886822541) (lf 130305886822541)) (node (lf 9224444023324234498250) (lf 8560036929110215540756) (lf 9224444023324234498250) (lf 9224444023324234498250))) (node (node (lf 3422773267) (lf 105565196386356) (lf 3422773267) (lf 3422773267)) (node (lf 3691405351) (lf 9150593965840568942644) (lf 3691405351) (lf 3691405351)) (node (lf 9002984002601856041108) (lf 1130511270018580522) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 2023603) (lf 7305793443383040573466) (lf 2023603) (lf 2023603))) (node (node (lf 15944730714125) (lf 128657491050586) (lf 15944730714125) (lf 15944730714125)) (node (lf 34638576148511) (lf 8486511182484352008250) (lf 34638576148511) (lf 34638576148511)) (node (lf 9224362949183415074970) (lf 7305577260705321746440) (lf 9224362949183415074970) (lf 9224362949183415074970)) (node (lf 3260681) (lf 8560181056392919564330) (lf 3260681) (lf 3260681))) (node (node (lf 98967322116228) (lf 119857237147676) (lf 98967322116228) (lf 98967322116228)) (node (lf 12027736550504854511682) (lf 8634085150467459645526) (lf 12027736550504854511682) (lf 12027736550504854511682)) (node (lf 61029808365639) (lf 6124985642184786214924) (lf 61029808365639) (lf 61029808365639)) (lf 3522875))) (node (node (node (lf 11275468937) (lf 3416479) (lf 11275468937) (lf 11275468937)) (node (lf 4228243495) (lf 9150666019036560490540) (lf 4228243495) (lf 4228243495)) (node (lf 14966972615) (lf 1130491477466808342) (lf 14966972615) (lf 14966972615)) (node (lf 61030076833839) (lf 7453376399873705295892) (lf 61030076833839) (lf 61030076833839))) (node (node (lf 10182981059645553156100) (lf 126456051843126) (lf 10182981059645553156100) (lf 10182981059645553156100)) (node (lf 1107989974220161174) (lf 7527136373262611120182) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 122609976631495) (lf 1130531061630828592) (lf 122609976631495) (lf 122609976631495)) (node (lf 7986798647) (lf 7453250305681208459296) (lf 7986798647) (lf 7986798647))) (node (node (lf 4228128799) (lf 136355548954736) (lf 4228128799) (lf 4228128799)) (node (lf 4362575905) (lf 8486457142587358347328) (lf 4362575905) (lf 4362575905)) (node (lf 52232909938767) (lf 7305604282303086018568) (lf 52232909938767) (lf 52232909938767)) (node (lf 3277077) (lf 8560262124484747264048) (lf 3277077) (lf 3277077))) (node (node (lf 126456052375714) (lf 8633913988392851816488) (lf 126456052375714) (lf 126456052375714)) (node (lf 7047159877) (lf 136354072559706) (lf 7047159877) (lf 7047159877)) (node (lf 131407143526567) (lf 7453178237092054122508) (lf 131407143526567) (lf 131407143526567)) (lf 3490121))) (node (node (node (lf 918828892453732493) (lf 131951865233436) (lf 918828892453732493) (lf 918828892453732493)) (node (lf 106114751733905) (lf 9150422829054728552500) (lf 106114751733905) (lf 106114751733905)) (node (lf 5839167571) (lf 1103492969715548186) (lf 5839167571) (lf 5839167571)) (node (lf 202317723713640) (lf 6272640665065582018582) (lf 202317723713640) (lf 202317723713640))) (node (node (lf 1252047979033059346) (lf 123158187999296) (lf 1252047979033059346) (lf 1252047979033059346)) (node (lf 1405189058732671016) (lf 9150539923744552026166) (lf 1405189058732671016) (lf 1405189058732671016)) (node (lf 66526426882133) (lf 1130525565549002822) (lf 66526426882133) (lf 66526426882133)) (node (lf 1121531563521933528) (lf 8781559994178788212768) (lf 1121531563521933528) (lf 1121531563521933528))) (node (node (lf 106113677893777) (lf 6862999529118679597084) (lf 106113677893777) (lf 106113677893777)) (node (lf 13624713411) (lf 131954281152576) (lf 13624713411) (lf 13624713411)) (node (lf 1585320401457315872) (lf 7231889363602151653384) (lf 1585320401457315872) (lf 1585320401457315872)) (node (lf 3293473) (lf 7969885260326791331908) (lf 3293473) (lf 3293473))) (node (node (lf 128104984289447) (lf 8855491090059883266088) (lf 128104984289447) (lf 128104984289447)) (node (lf 12175328519692063694914) (lf 1130480481410842632) (lf 12175328519692063694914) (lf 12175328519692063694914)) (node (lf 66528037642343) (lf 8560145011103226118156) (lf 66528037642343) (lf 66528037642343)) (lf 3342681)))) (node (node (node (node (lf 1335443) (lf 3359083) (lf 1335443) (lf 1335443)) (node (lf 128655344107691) (lf 8486340038001930223660) (lf 128655344107691) (lf 128655344107691)) (node (lf 13758980293) (lf 666609718919331852) (lf 13758980293) (lf 13758980293)) (node (lf 61030076801099) (lf 8559964871516177481748) (lf 61030076801099) (lf 61030076801099))) (node (node (lf 11879456909) (lf 105564659515436) (lf 11879456909) (lf 11879456909)) (node (lf 12282388643) (lf 9150539922645040398388) (lf 12282388643) (lf 12282388643)) (node (lf 12544182333624451366932) (lf 1130500274633703462) (lf 12544182333624451366932) (lf 12544182333624451366932)) (node (lf 811091) (lf 8560262110191096102934) (lf 811091) (lf 811091))) (node (node (lf 10404369013426501148690) (lf 131955623329876) (lf 10404369013426501148690) (lf 10404369013426501148690)) (node (lf 4094124085) (lf 8486367067296275890234) (lf 4094124085) (lf 4094124085)) (node (lf 52232909905995) (lf 7231754255613330292744) (lf 52232909905995) (lf 52232909905995)) (node (lf 3227907) (lf 8560199068592405823526) (lf 3227907) (lf 3227907))) (node (node (lf 12013887651) (lf 7822284264148849655836) (lf 12013887651) (lf 12013887651)) (node (lf 116561924366530) (lf 9150593983432754987092) (lf 116561924366530) (lf 116561924366530)) (node (lf 15772442787) (lf 8560181037701221892104) (lf 15772442787) (lf 15772442787)) (lf 3424565))) (node (node (node (lf 1155205) (lf 3506547) (lf 1155205) (lf 1155205)) (node (lf 11879686285) (lf 116559775957036) (lf 11879686285) (lf 11879686285)) (node (lf 6375989323) (lf 1130488178797658132) (lf 6375989323) (lf 6375989323)) (node (lf 9224444022773874507946) (lf 7231916391796985692180) (lf 9224444022773874507946) (lf 9224444022773874507946))) (node (node (lf 12013707411) (lf 119858847760436) (lf 12013707411) (lf 12013707411)) (node (lf 34638307680295) (lf 8855491096656953032756) (lf 34638307680295) (lf 34638307680295)) (node (lf 52232775721031) (lf 1130514568553513002) (lf 52232775721031) (lf 52232775721031)) (node (lf 1859795) (lf 7453376403172240179226) (lf 1859795) (lf 1859795))) (node (node (lf 88521223397517) (lf 126458870415456) (lf 88521223397517) (lf 88521223397517)) (node (lf 11732412989545260630046) (lf 8855473085556978401338) (lf 11732412989545260630046) (lf 11732412989545260630046)) (node (lf 14832853197) (lf 8559955857719852957704) (lf 14832853197) (lf 14832853197)) (node (lf 3244301) (lf 8781559999676346351658) (lf 3244301) (lf 3244301))) (node (node (lf 56628540203047) (lf 9150620974244193681436) (lf 56628540203047) (lf 56628540203047)) (node (lf 127008023109831) (lf 126458199326806) (lf 127008023109831) (lf 127008023109831)) (node (lf 61029808136231) (lf 7231790286609372577804) (lf 61029808136231) (lf 61029808136231)) (lf 3277119))) (node (node (node (lf 9887652997286160605188) (lf 3539325) (lf 9887652997286160605188) (lf 9887652997286160605188)) (node (lf 35737416605737) (lf 7527091336166825705524) (lf 35737416605737) (lf 35737416605737)) (node (lf 16174932173) (lf 1130507970141470742) (lf 16174932173) (lf 16174932173)) (node (lf 132507192090855) (lf 8560199058696801173524) (lf 132507192090855) (lf 132507192090855))) (node (node (lf 99516339626117) (lf 1490998) (lf 99516339626117) (lf 99516339626117)) (node (lf 4362526773) (lf 8486367065097252634678) (lf 4362526773) (lf 4362526773)) (node (lf 122609976533143) (lf 1103492972131467326) (lf 122609976533143) (lf 122609976533143)) (node (lf 16712130743) (lf 7969786161343779700768) (lf 16712130743) (lf 16712130743))) (node (node (lf 6375596059) (lf 6641602571436743295004) (lf 6375596059) (lf 6375596059)) (node (lf 106115691323553) (lf 116561118134336) (lf 106115691323553) (lf 106115691323553)) (node (lf 123710025195735) (lf 6493974564656153624584) (lf 123710025195735) (lf 123710025195735)) (node (lf 3277079) (lf 7969876249829001691198) (lf 3277079) (lf 3277079))) (node (node (lf 57727649128487) (lf 112161460944936) (lf 57727649128487) (lf 57727649128487)) (node (lf 1477237858288320580) (lf 131956428636256) (lf 1477237858288320580) (lf 1477237858288320580)) (node (lf 131407143297191) (lf 7453205258689818394636) (lf 131407143297191) (lf 131407143297191)) (lf 3342667))) (node (node (node (lf 647185) (lf 100066832859176) (lf 647185) (lf 647185)) (node (lf 864788446778294416) (lf 8043645206227906461748) (lf 864788446778294416) (lf 864788446778294416)) (node (lf 6107586627) (lf 1130525562596212762) (lf 6107586627) (lf 6107586627)) (node (lf 132507192107241) (lf 8781397859094644441110) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 12215050386) (lf 136352327729216) (lf 12215050386) (lf 12215050386)) (node (lf 33539064422427) (lf 117659958689846) (lf 33539064422427) (lf 33539064422427)) (node (lf 6510288981) (lf 1130522267282505802) (lf 6510288981) (lf 6510288981)) (node (lf 1007707) (lf 7453250308979743342630) (lf 1007707) (lf 1007707))) (node (node (lf 105563922071696) (lf 8633886960198017777692) (lf 105563922071696) (lf 105563922071696)) (node (lf 14161600707) (lf 9150539935839179931724) (lf 14161600707) (lf 14161600707)) (node (lf 123710025179297) (lf 7453277314084833198088) (lf 123710025179297) (lf 123710025179297)) (node (lf 3260711) (lf 8191327254005001420868) (lf 3260711) (lf 3260711))) (node (node (lf 15637749897) (lf 131952670539816) (lf 15637749897) (lf 15637749897)) (node (lf 120410282221763) (lf 1130491476527284232) (lf 120410282221763) (lf 120410282221763)) (node (lf 925801) (lf 8560172032700990390284) (lf 925801) (lf 925801)) (lf 3490139)))) (node (node (node (node (lf 1089541) (lf 3260783) (lf 1089541) (lf 1089541)) (node (lf 33538393350187) (lf 102266124582956) (lf 33538393350187) (lf 33538393350187)) (node (lf 112713566560397) (lf 1130491476795719692) (lf 112713566560397) (lf 112713566560397)) (node (lf 13355992209000575549482) (lf 7969687075554907602964) (lf 13355992209000575549482) (lf 13355992209000575549482))) (node (node (lf 1187977) (lf 119858310889516) (lf 1187977) (lf 1187977)) (node (lf 6863008549520194945170) (lf 8634040095779488186420) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 119311307530389) (lf 1103492970520854566) (lf 119311307530389) (lf 119311307530389)) (node (lf 2023669) (lf 7969714100451206758426) (lf 2023669) (lf 2023669))) (node (node (lf 102265051635858) (lf 123159664394326) (lf 102265051635858) (lf 102265051635858)) (node (lf 4362575917) (lf 7822338323837052616762) (lf 4362575917) (lf 4362575917)) (node (lf 12765696389844703002698) (lf 5534689829625983565832) (lf 12765696389844703002698) (lf 12765696389844703002698)) (node (lf 3318163) (lf 7453277332776530870314) (lf 3318163) (lf 3318163))) (node (node (lf 12148121763) (lf 8855301932278463594524) (lf 12148121763) (lf 12148121763)) (node (lf 954875284410613892) (lf 9150639019429028773972) (lf 954875284410613892) (lf 954875284410613892)) (node (lf 195720049868868) (lf 8191327221019652587528) (lf 195720049868868) (lf 195720049868868)) (lf 3178809))) (node (node (node (lf 1613957) (lf 3408249) (lf 1613957) (lf 1613957)) (node (lf 1062946280693907596) (lf 8855419034664868462636) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 7449862223) (lf 1130500273425743892) (lf 7449862223) (lf 7449862223)) (node (lf 16175177933) (lf 7231979442191768993812) (lf 16175177933) (lf 16175177933))) (node (node (lf 14161207443) (lf 131953475846196) (lf 14161207443) (lf 14161207443)) (node (lf 105015642841239) (lf 131953475846196) (lf 105015642841239) (lf 105015642841239)) (node (lf 103367511432038939215151174) (lf 1130534359763107882) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 2040053) (lf 8191264180520473935898) (lf 2040053) (lf 2040053))) (node (node (lf 121506840682637) (lf 1835104) (lf 121506840682637) (lf 121506840682637)) (node (lf 12886466746) (lf 131953878499386) (lf 12886466746) (lf 12886466746)) (node (lf 15101304989) (lf 6124994647185017716744) (lf 15101304989) (lf 15101304989)) (node (lf 3211535) (lf 7969849220534656024624) (lf 3211535) (lf 3211535))) (node (node (lf 10847144912193109418018) (lf 8486276985408123666472) (lf 10847144912193109418018) (lf 10847144912193109418018)) (node (lf 126458200178887) (lf 136353804124246) (lf 126458200178887) (lf 126458200178887)) (node (lf 128108608643271) (lf 8191020978444014092300) (lf 128108608643271) (lf 128108608643271)) (lf 3547567))) (node (node (node (lf 112710479126669) (lf 98966515908636) (lf 112710479126669) (lf 112710479126669)) (node (lf 62126769446953) (lf 8855256909476329340980) (lf 62126769446953) (lf 62126769446953)) (node (lf 16174915729) (lf 1130534358420930582) (lf 16174915729) (lf 16174915729)) (node (lf 1080995317913796814) (lf 8560289130689348747284) (lf 1080995317913796814) (lf 1080995317913796814))) (node (node (lf 810733704834072708) (lf 123157785346106) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 8120705079) (lf 8043699250522946633782) (lf 8120705079) (lf 8120705079)) (node (lf 8191327264458147414166) (lf 1130525565012131902) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 1117028512710705334) (lf 8191210140623480274976) (lf 1117028512710705334) (lf 1117028512710705334))) (node (node (lf 1318945) (lf 7527046286976412385308) (lf 1318945) (lf 1318945)) (node (lf 106115624206496) (lf 8634058116775067467840) (lf 106115624206496) (lf 106115624206496)) (node (lf 1008928926708973774) (lf 6494001586253917896712) (lf 1008928926708973774) (lf 1008928926708973774)) (node (lf 3244315) (lf 8191246185913173721150) (lf 3244315) (lf 3244315))) (node (node (lf 3288670217) (lf 116559507521576) (lf 3288670217) (lf 3288670217)) (node (lf 50033081294923) (lf 128658296356966) (lf 50033081294923) (lf 50033081294923)) (node (lf 8781695141208057757862) (lf 7453232280287582666764) (lf 8781695141208057757862) (lf 8781695141208057757862)) (lf 3375445))) (node (node (node (lf 1216014783430770704) (lf 116559507521576) (lf 1216014783430770704) (lf 1216014783430770704)) (node (lf 1080969475564830864) (lf 105565196386356) (lf 1080969475564830864) (lf 1080969475564830864)) (node (lf 14295916691) (lf 1130496975696117792) (lf 14295916691) (lf 14295916691)) (node (lf 16175194289) (lf 7453277321781414592534) (lf 16175194289) (lf 16175194289))) (node (node (lf 117659959222418) (lf 119860458373196) (lf 117659959222418) (lf 117659959222418)) (node (lf 94905178124558541550665770) (lf 119858981978166) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 12691900407449987498068) (lf 1130534361910591562) (lf 12691900407449987498068) (lf 12691900407449987498068)) (node (lf 2056379) (lf 7231979452087373643814) (lf 2056379) (lf 2056379))) (node (node (lf 123158188531856) (lf 8633895967397272535068) (lf 123158188531856) (lf 123158188531856)) (node (lf 8338874188302428700867) (lf 9150566957436944203852) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 15101304993) (lf 7453340364479616499720) (lf 15101304993) (lf 15101304993)) (node (lf 3195179) (lf 8560199086184591867974) (lf 3195179) (lf 3195179))) (node (node (lf 25841543503907) (lf 8043591158634331406380) (lf 25841543503907) (lf 25841543503907)) (node (lf 129206509461699) (lf 1130507969201946632) (lf 129206509461699) (lf 129206509461699)) (node (lf 860201) (lf 8560181039900245147660) (lf 860201) (lf 860201)) (lf 3408225))))) (node (node (node (node (node (lf 286739) (lf 3375461) (lf 286739) (lf 286739)) (node (lf 10994736874783114616866) (lf 6863008545114027376684) (lf 10994736874783114616866) (lf 10994736874783114616866)) (node (lf 1053962173398221003) (lf 1130514566271811592) (lf 1053962173398221003) (lf 1053962173398221003)) (node (lf 136905372803241) (lf 8560262104693537964044) (lf 136905372803241) (lf 136905372803241))) (node (node (lf 2214731789) (lf 128654135607336) (lf 2214731789) (lf 2214731789)) (node (lf 3691405347) (lf 112162266251316) (lf 3691405347) (lf 3691405347)) (node (lf 14698569875) (lf 1103492970118201376) (lf 14698569875) (lf 14698569875)) (node (lf 1085498367919587504) (lf 8191210135125922136086) (lf 1085498367919587504) (lf 1085498367919587504))) (node (node (lf 32437673615379) (lf 136353133035596) (lf 32437673615379) (lf 32437673615379)) (node (lf 105015911211163) (lf 9150639002936354357302) (lf 105015911211163) (lf 105015911211163)) (node (lf 1117015867454570708) (lf 1130534363252768862) (lf 1117015867454570708) (lf 1117015867454570708)) (node (lf 2007277) (lf 7305793449980110340134) (lf 2007277) (lf 2007277))) (node (node (lf 1368227) (lf 8043618171436002656284) (lf 1368227) (lf 1368227)) (node (lf 5704884293) (lf 8043744303011894837332) (lf 5704884293) (lf 5704884293)) (node (lf 876643) (lf 7453367386077380771848) (lf 876643) (lf 876643)) (node (lf 3457325) (lf 8560289168072744091736) (lf 3457325) (lf 3457325)))) (node (node (node (lf 4630618117) (lf 3408241) (lf 4630618117) (lf 4630618117)) (node (lf 1351112876580225036) (lf 8633941012189639344172) (lf 1351112876580225036) (lf 1351112876580225036)) (node (lf 14832738445) (lf 1130512367516958732) (lf 14832738445) (lf 14832738445)) (node (lf 131407411962027) (lf 7969714097152671875092) (lf 131407411962027) (lf 131407411962027))) (node (node (lf 1543675923) (lf 136350985551916) (lf 1543675923) (lf 1543675923)) (node (lf 12148170901) (lf 8855419039062914973748) (lf 12148170901) (lf 12148170901)) (node (lf 121510330671253) (lf 1130534359494672422) (lf 121510330671253) (lf 121510330671253)) (node (lf 2056439) (lf 7453340374375221149722) (lf 2056439) (lf 2056439))) (node (node (lf 1286173) (lf 1753174) (lf 1286173) (lf 1286173)) (node (lf 1564735) (lf 117660227125306) (lf 1564735) (lf 1564735)) (node (lf 9224371956933029675210) (lf 6493920521460625080328) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 3178761) (lf 7453367404769078444074) (lf 3178761) (lf 3178761))) (node (node (lf 810742502202294404) (lf 117658213859356) (lf 810742502202294404) (lf 810742502202294404)) (node (lf 6912925767) (lf 8634058128869695373398) (lf 6912925767) (lf 6912925767)) (node (lf 61029942616103) (lf 5534689831825006821388) (lf 61029942616103) (lf 61029942616103)) (lf 3326265))) (node (node (node (lf 9664798852) (lf 3219847) (lf 9664798852) (lf 9664798852)) (node (lf 3154468903) (lf 126455380754476) (lf 3154468903) (lf 3154468903)) (node (lf 13893198023) (lf 1103509461987557396) (lf 13893198023) (lf 13893198023)) (node (lf 62129856929895) (lf 7453367392674450538516) (lf 62129856929895) (lf 62129856929895))) (node (node (lf 46732801187861) (lf 116560447045686) (lf 46732801187861) (lf 46732801187861)) (node (lf 135801968320663) (lf 8486340043499488362550) (lf 135801968320663) (lf 135801968320663)) (node (lf 135804250415303) (lf 1130514568956166192) (lf 135804250415303) (lf 135804250415303)) (node (lf 8121147479) (lf 8560289133987883630618) (lf 8121147479) (lf 8121147479))) (node (node (lf 990879889489035404) (lf 131957099724906) (lf 990879889489035404) (lf 990879889489035404)) (node (lf 4362592305) (lf 112163071557696) (lf 4362592305) (lf 4362592305)) (node (lf 53332690034775) (lf 8191029983444245594120) (lf 53332690034775) (lf 53332690034775)) (node (lf 3178773) (lf 8191264192615101841456) (lf 3178773) (lf 3178773))) (node (node (lf 126455112851618) (lf 8633895973994342301736) (lf 126455112851618) (lf 126455112851618)) (node (lf 7047159879) (lf 9150639022727563657306) (lf 7047159879) (lf 7047159879)) (node (lf 135805324288199) (lf 7969669056758351577100) (lf 135805324288199) (lf 135805324288199)) (lf 3260743))) (node (node (node (lf 774704907479523460) (lf 117658213859356) (lf 774704907479523460) (lf 774704907479523460)) (node (lf 132503030833321) (lf 8264979113515059462196) (lf 132503030833321) (lf 132503030833321)) (node (lf 131956429406352) (lf 1130507970409906202) (lf 131956429406352) (lf 131956429406352)) (node (lf 131407344877774) (lf 7010483406417541988374) (lf 131407344877774) (lf 131407344877774))) (node (node (lf 1237015) (lf 116561118134336) (lf 1237015) (lf 1237015)) (node (lf 8120705065) (lf 8043735279319965663286) (lf 8120705065) (lf 8120705065)) (node (lf 1777753) (lf 1130525565414785092) (lf 1777753) (lf 1777753)) (node (lf 1121531563521933528) (lf 8560181050895361425440) (lf 1121531563521933528) (lf 1121531563521933528))) (node (node (lf 87046201075363972919820304) (lf 8855211860285916020764) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (node (lf 5033746499) (lf 9150639008433912496192) (lf 5033746499) (lf 5033746499)) (node (lf 1843297) (lf 8191102041038283653128) (lf 1843297) (lf 1843297)) (node (lf 3211553) (lf 8781623061066245931070) (lf 3211553) (lf 3211553))) (node (node (lf 11342766217) (lf 119858042454056) (lf 11342766217) (lf 11342766217)) (node (lf 12175256455500821782594) (lf 131957099724906) (lf 12175256455500821782594) (lf 12175256455500821782594)) (node (lf 7584161895) (lf 7969786150348663422988) (lf 7584161895) (lf 7584161895)) (lf 3539285)))) (node (node (node (node (lf 1204357) (lf 3506533) (lf 1204357) (lf 1204357)) (node (lf 129205167022243) (lf 7527109346167288709164) (lf 129205167022243) (lf 129205167022243)) (node (lf 182524098199620) (lf 1130531058946473992) (lf 182524098199620) (lf 182524098199620)) (node (lf 1117024664621465768) (lf 7453160227091591118868) (lf 1117024664621465768) (lf 1117024664621465768))) (node (node (lf 3288604689) (lf 98967589650476) (lf 3288604689) (lf 3288604689)) (node (lf 12148170915) (lf 8486457135990288580660) (lf 12148170915) (lf 12148170915)) (node (lf 48933972254741) (lf 1130531060557086752) (lf 48933972254741) (lf 48933972254741)) (node (lf 1007715) (lf 8560172038198548529174) (lf 1007715) (lf 1007715))) (node (node (lf 10404368998033204142098) (lf 123159530176596) (lf 10404368998033204142098) (lf 10404368998033204142098)) (node (lf 1126002723126591642) (lf 7822284280641524072506) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 136354476007638) (lf 5682227753418909384712) (lf 136354476007638) (lf 136354476007638)) (node (lf 3187075) (lf 7453376409769309945894) (lf 3187075) (lf 3187075))) (node (node (lf 11476983971) (lf 9150422815860589019164) (lf 11476983971) (lf 11476983971)) (node (lf 5704818693) (lf 9150566961834990714964) (lf 5704818693) (lf 5704818693)) (node (lf 15504007363) (lf 7453376393276635529224) (lf 15504007363) (lf 15504007363)) (lf 3244337))) (node (node (node (lf 1122437) (lf 3359091) (lf 1122437) (lf 1122437)) (node (lf 130304007577771) (lf 7896161321232462676012) (lf 130304007577771) (lf 130304007577771)) (node (lf 8707854107422429315212) (lf 1130525561656688652) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 9224444023324234498218) (lf 7305676346494193844244) (lf 9224444023324234498218) (lf 9224444023324234498218))) (node (node (lf 5570256915) (lf 112162266251316) (lf 5570256915) (lf 5570256915)) (node (lf 4228309031) (lf 123157382692916) (lf 4228309031) (lf 4228309031)) (node (lf 9003002017000365523092) (lf 1130512369530224682) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 2056419) (lf 7453367395972985421850) (lf 2056419) (lf 2056419))) (node (node (lf 18143888187405) (lf 131956025983066) (lf 18143888187405) (lf 18143888187405)) (node (lf 96111964126363120197550110) (lf 8855446063959214129210) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 9224371956382669815962) (lf 7453151213295266594824) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 3293449) (lf 7969903260431649685546) (lf 3293449) (lf 3293449))) (node (node (lf 98967590551684) (lf 123155772080156) (lf 98967590551684) (lf 98967590551684)) (node (lf 118211393151171) (lf 9150593984532266614870) (lf 118211393151171) (lf 118211393151171)) (node (lf 61029808365607) (lf 6272559594774731063308) (lf 61029808365607) (lf 61029808365607)) (lf 3162431))) (node (node (node (lf 1155085) (lf 3441021) (lf 1155085) (lf 1155085)) (node (lf 7449468967) (lf 131952938975276) (lf 7449468967) (lf 7449468967)) (node (lf 16040714439) (lf 1130494776001740822) (lf 16040714439) (lf 16040714439)) (node (lf 110620845065368920025317422) (lf 7969885233938512265236) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 99516339626131) (lf 128655075131446) (lf 99516339626131) (lf 99516339626131)) (node (lf 1107986125593821334) (lf 7822284278442500816950) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 122609976631447) (lf 1130534360165761072) (lf 122609976631447) (lf 122609976631447)) (node (lf 7986667575) (lf 7231916398394055458848) (lf 7986667575) (lf 7986667575))) (node (node (lf 6375612447) (lf 1966192) (lf 6375612447) (lf 6375612447)) (node (lf 35738221944865) (lf 8634031095177303195712) (lf 35738221944865) (lf 35738221944865)) (node (lf 105784551419033653416149022) (lf 7453178234893030866952) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (node (lf 3162391) (lf 8560289146082511536176) (lf 3162391) (lf 3162391))) (node (node (lf 1384489) (lf 102265856147496) (lf 1384489) (lf 1384489)) (node (lf 5973254153) (lf 9150621011627589025888) (lf 5973254153) (lf 5973254153)) (node (lf 127008828350631) (lf 7969687071156861091852) (lf 127008828350631) (lf 127008828350631)) (lf 3195211))) (node (node (node (lf 918828892453707908) (lf 136349911810076) (lf 918828892453707908) (lf 918828892453707908)) (node (lf 132504104607913) (lf 102266661453876) (lf 132504104607913) (lf 132504104607913)) (node (lf 6107603027) (lf 909811795379175450) (lf 6107603027) (lf 6107603027)) (node (lf 1657386792662138928) (lf 7453232285785140805654) (lf 1657386792662138928) (lf 1657386792662138928))) (node (node (lf 1252047979033116695) (lf 126456722931776) (lf 1252047979033116695) (lf 1252047979033116695)) (node (lf 1405189058732654632) (lf 116560447045686) (lf 1405189058732654632) (lf 1405189058732654632)) (node (lf 6510288983) (lf 1044943973456347206) (lf 6510288983) (lf 6510288983)) (node (lf 136905574121688) (lf 8560262115688654241824) (lf 136905574121688) (lf 136905574121688))) (node (node (lf 123705863938193) (lf 7822230220953321111580) (lf 123705863938193) (lf 123705863938193)) (node (lf 14161584323) (lf 136352327729216) (lf 14161584323) (lf 14161584323)) (node (lf 193520556769312) (lf 7453250292487068925960) (lf 193520556769312) (lf 193520556769312)) (node (lf 3162407) (lf 8560181070686570725444) (lf 3162407) (lf 3162407))) (node (node (lf 128104447402121) (lf 9150638995239772962856) (lf 128104447402121) (lf 128104447402121)) (node (lf 113813212455107) (lf 1130484879457419272) (lf 113813212455107) (lf 113813212455107)) (node (lf 7584161895) (lf 7305793435686459179020) (lf 7584161895) (lf 7584161895)) (lf 3359067)))) (node (node (node (node (lf 1597587) (lf 3441003) (lf 1597587) (lf 1597587)) (node (lf 1053944578930204834) (lf 8633913990591875072044) (lf 1053944578930204834) (lf 1053944578930204834)) (node (lf 14832738507) (lf 1130484879725854732) (lf 14832738507) (lf 14832738507)) (node (lf 61030076801067) (lf 7010456383720266088468) (lf 61030076801067) (lf 61030076801067))) (node (node (lf 1187981) (lf 112161729380396) (lf 1187981) (lf 1187981)) (node (lf 12282388627) (lf 116560312827956) (lf 12282388627) (lf 12282388627)) (node (lf 1531270608053633044) (lf 1130507971215212582) (lf 1531270608053633044) (lf 1531270608053633044)) (node (lf 811059) (lf 7010483408616565243930) (lf 811059) (lf 811059))) (node (node (lf 102814874558611) (lf 136353669906516) (lf 102814874558611) (lf 102814874558611)) (node (lf 4094124077) (lf 8633941019886220738618) (lf 4094124077) (lf 4094124077)) (node (lf 52232909905947) (lf 7453115184498247565320) (lf 52232909905947) (lf 52232909905947)) (node (lf 3252619) (lf 8781559997477323096102) (lf 3252619) (lf 3252619))) (node (node (lf 15235113123) (lf 8043645193033766928412) (lf 15235113123) (lf 15235113123)) (node (lf 954875284410613892) (lf 8634112170965712289876) (lf 954875284410613892) (lf 954875284410613892)) (node (lf 1053968771877191842) (lf 8781541966586139164680) (lf 1053968771877191842) (lf 1053968771877191842)) (lf 3473717))) (node (node (node (lf 13221601413) (lf 3539315) (lf 13221601413) (lf 13221601413)) (node (lf 15906250925) (lf 8043744281021662281772) (lf 15906250925) (lf 15906250925)) (node (lf 7449731147) (lf 1130491477332590612) (lf 7449731147) (lf 7449731147)) (node (lf 16175177963) (lf 7453277320681902964756) (lf 16175177963) (lf 16175177963))) (node (node (lf 14161191059) (lf 123157382692916) (lf 14161191059) (lf 14161191059)) (node (lf 34638307581975) (lf 9150639001836842729524) (lf 34638307581975) (lf 34638307581975)) (node (lf 52232775720983) (lf 1130522265135022122) (lf 52232775720983) (lf 52232775720983)) (node (lf 1859763) (lf 7969885237237047148570) (lf 1859763) (lf 1859763))) (node (node (lf 86322065875085) (lf 128657893703776) (lf 86322065875085) (lf 86322065875085)) (node (lf 106115691405495) (lf 126456320278586) (lf 106115691405495) (lf 106115691405495)) (node (lf 14832853149) (lf 8781316786604770230280) (lf 14832853149) (lf 14832853149)) (node (lf 3260685) (lf 8560262121186212380714) (lf 3260685) (lf 3260685))) (node (node (lf 10846928735012546469922) (lf 9150638988642703196188) (lf 10846928735012546469922) (lf 10846928735012546469922)) (node (lf 117661570228418) (lf 9150639020528540401750) (lf 117661570228418) (lf 117661570228418)) (node (lf 108203214782563847118798918) (lf 7305577262904345001996) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (lf 3309887))) (node (node (node (lf 9887797112474236461060) (lf 3383707) (lf 9887797112474236461060) (lf 9887797112474236461060)) (node (lf 62125695672361) (lf 7822239241346715402292) (lf 62125695672361) (lf 62125695672361)) (node (lf 16175079631) (lf 1103492969447112726) (lf 16175079631) (lf 16175079631)) (node (lf 132507192090831) (lf 8781559987581718446100) (lf 132507192090831) (lf 132507192090831))) (node (node (lf 117108525670533) (lf 105565599039546) (lf 117108525670533) (lf 117108525670533)) (node (lf 3691421737) (lf 8633941017687197483062) (lf 3691421737) (lf 3691421737)) (node (lf 135804653068439) (lf 909831586588475454) (lf 135804653068439) (lf 135804653068439)) (node (lf 16577781975) (lf 7231979448788838760480) (lf 16577781975) (lf 16577781975))) (node (node (lf 4228112407) (lf 6715389547731715719196) (lf 4228112407) (lf 4228112407)) (node (lf 106115624206496) (lf 8043744292016778559552) (lf 106115624206496) (lf 106115624206496)) (node (lf 123710025195727) (lf 7453205256490795139080) (lf 123710025195727) (lf 123710025195727)) (node (lf 3293463) (lf 8191237178713918963774) (lf 3293463) (lf 3293463))) (node (node (lf 2751782921) (lf 7896161319033439420456) (lf 2751782921) (lf 2751782921)) (node (lf 1477237857080344584) (lf 136354475212896) (lf 1477237857080344584) (lf 1477237857080344584)) (node (lf 135805189808295) (lf 7969714092754625363980) (lf 135805189808295) (lf 135805189808295)) (lf 3391821))) (node (node (node (lf 385055) (lf 102265856147496) (lf 385055) (lf 385055)) (node (lf 1080969475564863656) (lf 8633941016587685855284) (lf 1080969475564863656) (lf 1080969475564863656)) (node (lf 14430150867) (lf 1130531060154433562) (lf 14430150867) (lf 14430150867)) (node (lf 16175194349) (lf 7010528442413815775254) (lf 16175194349) (lf 16175194349))) (node (node (lf 14362534034) (lf 1572928) (lf 14362534034) (lf 14362534034)) (node (lf 34638576115739) (lf 8634058111277509328950) (lf 34638576115739) (lf 34638576115739)) (node (lf 66526963769429) (lf 1103503968053215306) (lf 66526963769429) (lf 66526963769429)) (node (lf 1007675) (lf 7010555472807673069606) (lf 1007675) (lf 1007675))) (node (node (lf 123156108116112) (lf 8855247889082935050268) (lf 123156108116112) (lf 123156108116112)) (node (lf 15235342531) (lf 116561923440716) (lf 15235342531) (lf 15235342531)) (node (lf 15101321377) (lf 7969786148149640167432) (lf 15101321377) (lf 15101321377)) (node (lf 3309863) (lf 8560262135479863541828) (lf 3309863) (lf 3309863))) (node (node (lf 128104984289417) (lf 136350717116456) (lf 128104984289417) (lf 128104984289417)) (node (lf 129206375243971) (lf 1130494775062216712) (lf 129206375243971) (lf 129206375243971)) (node (lf 7584161833) (lf 8781532961585907662860) (lf 7584161833) (lf 7584161833)) (lf 3162463)))) (node (node (node (node (lf 872488965) (lf 3285391) (lf 872488965) (lf 872488965)) (node (lf 26941055131661) (lf 7527136367765052981292) (lf 26941055131661) (lf 26941055131661)) (node (lf 130305886871693) (lf 1130494775330652172) (lf 130305886871693) (lf 130305886871693)) (node (lf 13355992207350703931434) (lf 8191048004439824875540) (lf 13355992207350703931434) (lf 13355992207350703931434))) (node (node (lf 11879587985) (lf 123156845821996) (lf 11879587985) (lf 11879587985)) (node (lf 1482805) (lf 9150548929844295155764) (lf 1482805) (lf 1482805)) (node (lf 121510330785989) (lf 909818392448942118) (lf 121510330785989) (lf 121510330785989)) (node (lf 2056437) (lf 7010510430214329516058) (lf 2056437) (lf 2056437))) (node (node (lf 119857237680274) (lf 126458199326806) (lf 119857237680274) (lf 119857237680274)) (node (lf 4362575901) (lf 112162668904506) (lf 4362575901) (lf 4362575901)) (node (lf 12765696389844703002650) (lf 5682263782215928414216) (lf 12765696389844703002650) (lf 12765696389844703002650)) (node (lf 3416479) (lf 7231979454286396899370) (lf 3416479) (lf 3416479))) (node (node (lf 12148121769) (lf 105563585773596) (lf 12148121769) (lf 12148121769)) (node (lf 116561924366468) (lf 128657088397396) (lf 116561924366468) (lf 116561924366468)) (node (lf 23891558468) (lf 8560262102494514708488) (lf 23891558468) (lf 23891558468)) (lf 3211577))) (node (node (node (lf 1122313) (lf 3424633) (lf 1122313) (lf 1122313)) (node (lf 3288719403) (lf 9150566939844758159404) (lf 3288719403) (lf 3288719403)) (node (lf 1695947) (lf 1130507970007253012) (lf 1695947) (lf 1695947)) (node (lf 16175177901) (lf 7453340371076686266388) (lf 16175177901) (lf 16175177901))) (node (node (lf 12013756563) (lf 136351522422836) (lf 12013756563) (lf 12013756563)) (node (lf 100617327796375) (lf 136351522422836) (lf 100617327796375) (lf 100617327796375)) (node (lf 103367511432038939215151126) (lf 1130507971886301232) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 2007253) (lf 8560199061995336056858) (lf 2007253) (lf 2007253))) (node (node (lf 121506572181645) (lf 128658296356966) (lf 121506572181645) (lf 121506572181645)) (node (lf 12886466742) (lf 136351925076026) (lf 12886466742) (lf 12886466742)) (node (lf 14832804045) (lf 7231799291609604079624) (lf 14832804045) (lf 14832804045)) (node (lf 3244303) (lf 7453367408067613327408) (lf 3244303) (lf 3244303))) (node (node (lf 100616656707747) (lf 94569274638376) (lf 100616656707747) (lf 100616656707747)) (node (lf 1035945575865442498) (lf 8634112174264247173210) (lf 1035945575865442498) (lf 1035945575865442498)) (node (lf 128108608643239) (lf 8559955859918876213260) (lf 128108608643239) (lf 128108608643239)) (lf 3457347))) (node (node (node (lf 112711552868493) (lf 100066027552796) (lf 112711552868493) (lf 112711552868493)) (node (lf 91880723694654925561987088) (lf 9150404814656219037748) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (node (lf 16175079569) (lf 1130491477735243802) (lf 16175079569) (lf 16175079569)) (node (lf 131957436268774) (lf 7010456384819777716246) (lf 131957436268774) (lf 131957436268774))) (node (node (lf 954848892909928580) (lf 128655343566906) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 8120623145) (lf 8633995060882726027318) (lf 8120623145) (lf 8120623145)) (node (lf 9076798002144061571222) (lf 1130531062570352702) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 2039929) (lf 8560145022098342395936) (lf 2039929) (lf 2039929))) (node (node (lf 53328528777233) (lf 7822194192156302082076) (lf 53328528777233) (lf 53328528777233)) (node (lf 12953452704) (lf 9150566950839874437184) (lf 12953452704) (lf 12953452704)) (node (lf 123160269373654) (lf 7231871349203642138632) (lf 123160269373654) (lf 123160269373654)) (node (lf 3277083) (lf 8560181067388035842110) (lf 3277083) (lf 3277083))) (node (node (lf 7046832169) (lf 8043744278822639026216) (lf 7046832169) (lf 7046832169)) (node (lf 50032947060803) (lf 9150666050922397696102) (lf 50032947060803) (lf 50032947060803)) (node (lf 9076843046387410583718) (lf 7969741114352389636108) (lf 9076843046387410583718) (lf 9076843046387410583718)) (lf 3391829))) (node (node (node (lf 1695889) (lf 117659019165736) (lf 1695889) (lf 1695889)) (node (lf 1466419) (lf 8265060178308352278580) (lf 1466419) (lf 1466419)) (node (lf 14698602707) (lf 1130500274231050272) (lf 14698602707) (lf 14698602707)) (node (lf 16175177961) (lf 7969786155846221561878) (lf 16175177961) (lf 16175177961))) (node (node (lf 1269787) (lf 123158993305676) (lf 1269787) (lf 1269787)) (node (lf 94905178124558541550665754) (lf 123157516910646) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 123709622509781) (lf 1103509466550960216) (lf 123709622509781) (lf 123709622509781)) (node (lf 1007677) (lf 7453340380972290916390) (lf 1007677) (lf 1007677))) (node (node (lf 1335331) (lf 100066027552796) (lf 1335331) (lf 1335331)) (node (lf 1613893) (lf 119860458373196) (lf 1613893) (lf 1613893)) (node (lf 15101272225) (lf 7969849198544423469064) (lf 15101272225) (lf 15101272225)) (node (lf 3244331) (lf 8191327255104513048646) (lf 3244331) (lf 3244331))) (node (node (lf 32438747504683) (lf 8633886968994110799916) (lf 32438747504683) (lf 32438747504683)) (node (lf 129207314800843) (lf 1130511267736879112) (lf 129207314800843) (lf 129207314800843)) (node (lf 8121098345) (lf 7969903243938975268876) (lf 8121098345) (lf 8121098345)) (lf 3440993))))))
set_option maxRecDepth 524288 in
private def p37757 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1bec37c804917e610fc7ed8c070c32278a870c24520d9437e0c380350d661a7c83282a9035d4376632815118a5436e631815118a1419609c9064a1b31f3c1f450d7908a1d3a834c04300fa41a439350d5897603c2869c81f0ebd434637e809320ad433e37e8201139d433637e86f92197063c10c50c98116010a863c2ab068642e2862c2650091430626d80f6a17b10c404050b584821bf403e906d0e7e0d0c38b833b0ee60aac0db5073839e071415580e8a0a7054407441b18dfa0cf483990b51922430c63c905f055606c411a8ccf217a30440468231197a08fc829821b0686077486080810e1e10c43b7906d20e2054465382c118b9430e09a9090a183077404687270f16097c1a181750272312485fc021008542f6839803520a6011a85dc35104bd42e612f9001036d42de422876ea16b057483981b1046a42ce37e9056a0e706c485790a7192230c410d86fd067a0d0c83981270256424463c5073810e41cc0b187670e261ccc02a801d003e3f3460850b1908e1d6a857c7030dfa1be4857505383621c0c37e86f9067a09a482990af847a42860c48218a0a706c437e833d04d2024c1af41b1a10232f44549053214e333c10f8c310126420465e9053214e333c454821f186200d4033813518f2049c4549081197a414c8538ccf043e30c401a806700d61bec850841b19fa14640d847c1908a1f02850cccf043e30c4850841b19f942b6423873ca143333c10f8c310272312405490a0a1571d6c38990a98e7a01f2850c40d0df63eec2128d0719d2418c0aa90a0a14f1bf4852c3550679428e21f8080a1430d9408783e70ebe207c3e9509f8eca059283fc23f06a2419e0479094a0a7324437e905320ce415a83cd0790e85416637e9058a0a7420465e905f20a60b04653824703020aac64890730dfa41fc041833d06860d7c0b1809b0eca304438781d70ede06da83fd081197a417c82982c1194e091c648907320fe426284ec1d106a206dc84dc1630ede21143b250998dfa0cf40408343212f10c484ac16300fa41a43b2507f9922021c045907ea0a7417c1558c9120e61bf435986a718ba0b3c19e834306be414c074874f0e1e1d9483381630106021c0458c31182207ac849c02b0091419e093909118f2419c09580951861424637e86fb0241423e05880f4a11b1d5440f8774a11703a402190898e9e211439350878ece42164238748a107215c41750818dfa1be410a507f9862304483ec02b008d41ee20d8406a0a702940559052a0f306dc83bc71d0eed41d63bb807d0e3a1d0a837c6fd0df641ba0d8cfbb1a0d06a60d48011036141ce37e86fb0292052c63c906f18b941c60c081b6a0df02e4092506d84be41ae03e878b20d3211439d5067824e04a40958c49186241960198066a0c71bec37c8439086a4186679900719f9417e37e8340a0bb061c0e2505b8d4e1a7c374482b830e071a390c7211055416604d905786be0cf282ac0311f79414e8258c78a0a30244024504f89e6226a826c0990089412e37e86fb024941262268564a08f1acc35382cea08b1bf419e50438e061be413786870dd7111433341938d7e140437541918322064c35d50198a864062391c7231085410635f870aa07f1b142f886e2a07b1b8c81dc71f107940de36090368e4b1c94424c8490e0140e6425856a897b1b2c1d384bca06f0a2c15450358daa40aa2b6c56d10971ff438fc71f10961c02373c6bd0dcd40ce0c5801aa06300d40d5502f8d7a11dc28080d9095540b629a870aa0571af4375483190621a6a3f0c8410fc140a635e86010da21ba2813c7dd0fdf215c3f746e78c021b9a186c6fd06160c3414c8212a04b407c35d479590821e52811c35d204309cc040501f802a005c2cb501d8a8601740b78142a037065c109501982da01740a144698d5e1a847d7446188c201fc234501789d640562368490a027003c00b8396a0230c3c807c1890425403626a84cd0185012e0fa804aa01714ec0bb5009854e02d406e5007888e0dcc205500581ba00540d6500384c240063b78fff908a1e2a187c6fd061d3ff622684d50ab91ebe42287ae9ff701fc0bb4ff987721b5c1db4ff78f8e3fd640f87549fe70ee42de85c70d753fc62d08fef8e02202c420884e8317062c0c686ba89bb1b5c26e844707713fb622383b69fd711242054fe9813205d27f3c45101013f9635486b509bd3f8e221855c9fc31b443764fdf813205da7eec099008d3f6e2898fbb1f891fde42287f69fb302c406f4fd78c821c2a377c6bd0ddd3f562bb8fd38886119a7e8c6f90dfa2cea7e7c6110c161b443754fcd813607c40244fcb83ea0122271c4e30d5613727e4c57d0e153f1e2b8870a9f8b301c28c8c0a9f87137c26e86d71f813ece1b68fb29f8311047dfc36b07713ef604e80489f7715dc7dcc4430ac13ede22083b89f6b02740234fb3882a10fc2014fb188820eda7d7c5430e153eb637a83e11f57147438087ef1f53215c4244fa7831e08427d2c83d101321344044fa38dea08943c3c7010f0e20b44284fa18c823e7e29d870a9f3b1bd41f085209f3717547c74f998182047a7cbc6b50d5607142ef499d863e0c945144967933a0c744b34f9588f611f400d4f9384b219ca7c8c6f7050a0ca418982fc9f1f063c0e64f8d8dea151c239851c9f1313bc7c44f8b84b208927c4c3a707a9) (ReplayFast.packedGroup 6 0xe240328b80a2831c0c12281cf0df219a434381f5200618645ee50039942301c859808d200544ee02086a70d5e178c52350c19352010435386af0bc641bc0d89047048a073c85790c1228244ec60f8c1b183a42cc047814920e9450621d913b184d430682381b10df643048a0843d08763eec67650c1a0de1bec35886a7010602340448bed1f7644e40238fdf001e15fc8605141a15e26a402086a70d5e178c82381cf036241bc12286fb1f7644cc89dc21f148d44ce60f8c1b185e44c689890b29353010435386af0bc641bc0d89047048a073c37d913b2246324c6578bf9087602348a08c21003e0f146568fb3196a26a405091329353308463187050df61be40a18c7d0256451c4d883e11351451e0a4812b00fa015c39d88450e6145068a0913b22462fe465783c5195a025c8a2c425228700dc0355141a08e44ec020912317f202340d88caf0876324c12281cf215e025c89951238dfa1be410a9123215d44ee37e86f92276085410c90af002244fe0488046a277010435386af0bc641bc0d890470e06318c04e9139227626cc0fa8686a27b00ac033513b8cd607d465d4b358dfa2cda4d9c6fd0df62f0459a8105136544e602391378e0a00ac0168144a0f710fc83d5135886e10ec6755133a0de318c37e834101020aac22181bb197244c63b98155225f1c5c896c73f00f9434641c87c4a16706040dc5047808206c482390d1010644b483e90b2a23f16d41b383aca16732548918ca9030241bc6328083049e073c37e86fb17f6022c63f8fbb199600d485987130ee2447c1558340a167442c3be87cf216641ec66386190a32081c1f5821b081a01aa83dc6fb0df241ea896d0d100e2411c0d88041192a093c0e78c53224632a40c0912d17f6022c63f90c3056631940db80ab1fb73f6c3ba512da08e4344895c08320f944a61008b34a24f1bf435986a7059e0d7c19d512586ce12ec1d6511b8df6446a868c041192a06c4823912319520604885824f039e1bf437d86f90d661abc35383410556434416781b7010241bc3b98c650e2e1cfc03e81551996113422485e31986331c2da8619166604245df51238dfa1be41188214a243005410c511f8dfa1be40db907102fe0864654511da18631fa88dc4d50ac9445e00f8042a08f411c82f510d805e3f7286dc031008d411e02081b1192a42bc8408ca90302093c0e782ab036e1dcc38b873f0ee21c4c3e78c2322161acc353904700fa021c63f90db059d442e37d86f9086e10ec875ccc7200e330a86dd06f18ca42bc8408ca90df63eec0508ccb010242ce21e843f0882331c661861906ce14641f650478df6411c8378c6502aa052466590579f7631fa020c1b10dfa1bec020905721b642cc19e834105820d7c8758c5302b23eec66550eb86be0d0c038824b039e1bec875821f04be1e2c3c6870f0e261dec3998fbb014243940409091026610fc0938055000600941038619188543ae1af86fb221a3062859c1b121b6092c82b81cf00821bf437d90b3067a0d0415582c1222e43ac60c81e717da444c21e910aa1d70d0c87584312233028404051178df6308c7dd824b039e332c21e911703ce2fea88bc01f010a41a287cc02d1fb943ae10f808921c1436e82b8041215e42040d88ca921b642cc12286fd22320d0415582c118a2444c0f38bf8a1b7010485790810dfa1bec1a082c1216631440ac9116a0af0104857908103621bf482b8ca91842091404490b306820aac1608c5121d6446486e90f921b5446637d843d222f3eec65c50eb814a02ac8258c62a0af1bf48759056a1eb31ac8038c70a1d743d40d8824b008242bc37e834105560b048758c190df63eec617843d02b2444c5f69115805e3ef2889c08d03ba01f439d873f0e1e1c5c39387532223010c00080e8a21f00bc7e5510d82b2442e7dd8c2ea1d7087c87589bf221343a4883c099220b00bc02450eb843e43ac050808904960204055815108624372875d0f9137e07745f98099005e43aa87cc6b30d3e43e2881c05504be440639990ff908e1e3287ac1b1008242bc37e8c2321660d0415582c121ea43f637d8fbaa1f702ac86e50f598a6092c359869f199610f487a8c6521f3412c8488133001e005415481a6a1eb056405590f90ea643d438b812d0e7e30f403e8083010a2fec0168044a1f3056407450f7805a413287ac7510ea61c4c38b875b0e7e043c03e85190106428c66350dda1ba01f2879c8390ea543c6047835120d943be1a88c84a1c71d4c86fc8390e7d43763a08fdb9fea03a2020d0d1030e00d486681b10dfa0cf41a0808106860d7c15582c10862430c86f821b21c6073c0e390dd21d63f6c6548c53049602ac0248bfb01d21d4c38b873f008201f27edc6af0d4e3f6c876c4410bb13f6e0e785c9009243a40ee86fb0df21ac43538c0117f210fc2218fdb180e1394605861909762e9a38ec71d0f2543ae0e78c6503ba01245f950dd839e437402490e902a207745f950e983ba2fc2871c6fb21c6439e7dd90e5a1ca31d40ac8c4aa1cb05440aa8c5aa1c70aac8718c6518a602ac2208cc321ca079c0f48bfb07963332872c18701d21d3c387879d05d20a7c0d650e38862061c35786a721c202348718bf903ce3f2c22085d9038d438e220808d0e061bec87181e703d207045f98c010d0e303c21f8fdb0cd616945e050e3811a)) (q (ReplayFast.packedGroup 6 0x32aa8c5c3430c963f427ffc77b1ffe097a325c6f90c960ca45b4518999b210dc6705187816604928c2c6f91295460e832835ea2ff1bec37e917ea3031bec37e801f0042309461f917f816604dc0915043a0de1acc35386f90dfa094c12d8341067a0b3c0e0865f03d2410a832c09320c94426212806a8f530bfc392c7250f5126fe37c84450cf2198a375d17f0dd626fa82ccc630c3231c2375c2530dd601048bf81d103ba2fdc017804901324162375d17f0dd644240e881dd222a2fda7e2cfc517e544268bf89be8dd71bf419e834122fe1be416086eb04a60d7c35386b10baa171487e84e5137e44248c08a390976077c678518183be34128bfc25304b61bf419e917706bd45f60178046a2f7020c8ba5179847e09046495177814245d62228080a2e711442b050d582b243528b8c091227945be059904a983745bc8b88c170252306a8b8c12f025630d28b7cc3718be04b460e516d9912052c62c49a99352312c0a48c4ca2d731f40a4814b18c641bc6285169840e42b603e90ad0ef9459e422877a809700bc02551658ae613828b1c6fb0df232d48038caea16b1be40c090b5219e27c28b0c6fd0df2085410c821b02fe42d28afd071037616d4657515d80fa2f14838515b90721dca8acc0e918a1455e046808917d945563b4915390721caa8a8c1d3217d453e37d86f9086e10ec65090071935453603e90e301e1452637d84b309761594652512390ae1ea2880c0a10afe05f25d9c4bb17652c061598b00984f1bec37c9007080e106c6135047811e02345fa49a98296054462f470f8efa43fc130464b8df22c2212dc25b008216b637e86b30d4e0b3c1a0425ba246096a2d3cca10b6a33aa12dc25b0362411c12281cf00821bec37c89a90b5a169c650870f0c96191c83d843f1f66307c2038c99043e009c206826122020162835c8470e651c5e83582608c97010432590468e1f02243874713a0f642ba387d07b183d192e37c907b215e307c10f8a4a8b4f06c4020906f04b616b42d889a9208e09140e786fd0df61be42d3864b200e2f7467d8cf9087a05540fa8c07011a01f439d873f0e1e1c5c3c5877320e20aac19d834304c6191c4a5464b836216d40c09047048a073c37e8ceb229a192c103877b0efa1c3c389878b0ee241c4155833b0686097c04491488c9706c42da9047039e1bf437d864b20f642bc6138a41143a022408490b4a29b06c42da9047043e452683d8c2698e70aac83845b18df61be46308c710b6a401c63545ada0de096c2d18041036216b463085a70b6a31dc63581f517e611047e083bd18d213241e78c728b5b06c44d4825b0082453430c9149194a2f7464d85b10b5a186437e86f9229e146c8a882f5167545360d889a9229a096a8a8c6f11f520bec7e84fa98d361c047d4882ea29f1bec37c8bc8a29b169c2d785b30c321bec37c86f117923f4428d82fb2297166c841c69b2106201a8a4c6fb0df214645e451339fde166a427c84f0e0126a6837825b0362411c12281cf00821bf437d86f91926318c2da8caf200e2f748998cb5197210dc0aa851900fa1cec39e873f0e1e1c4c38b878b0eb61f3c3b989a9229206dc155833b0686098c3238bc8a293086c37c86fb0b6a32bc8038cb5086e001c005810f07ce049c0298c212283025c86cc03500cd26a621b824500fa1cf438987cf0e761c3c3c590b504c2002c32383ec84b741bc0d89047048a073c02089a917ba096c8918c931972318c21e913317ba32e437e815521b201f4836873f06861c5c19d877322770aac0dd5133810602340448bf920fa308286ccbdd19720554837821b21b201f4041808d01122fe461091392279436639f87170ee606ec155905e903700ac89f425b93522f7483781b1208e09140e7804104b6206c30c911b18c24364652511b830242cc103877121bf211c3be50d9836201040e790471352096c40d8619086e091437d86f90d5e1a9c0aa8519177e28ec2ed8605033e2f1c55290c105c641b2860c08313631104040481b97ba1be437d900720de31c46508cf902aa060421e90b5010602340448c0720fa30b212dcbdd0df21bec803906f048a073c10d821f136219a412c825b103631c46508cf902aa42cc21e9074978b437c3b9481b839e10dc30c8bc50df61be4899881b0e2e1dcc8598c61012e110428c803508ce2d74033900382e20d7a40dc81b0ca52f166178ca5006a025c03590b3081a10943b88ce70e260d9486c49b197ba41bc12281cf136210dc30c864f10361c5c3b98bc5216632925e2c1cf0e061bec37c8bc50d0e180c8018bbe978b1bec37c8bc5200742cc28c8c609363087c10d8bdd0df21bec8038245185a328467c90b3006a10f43b887730e261c5c3ad873f1036193c10089b097bb113488d49b18df21bec803906f18e2091404b844100ce446c0938cf9087a055403e810d011e02a46449065188526a602086af0d4e178c4d489b10df22cd41008bdc93673eec1af49b1a18226a4020906f0362411c12281cf136231840c090b30ee21c4c3be82070c3241ec63849b1935244ec86080410d4e1abc2f1906f0362411c12281cf012e41ec89a9141136232840c090b30ee21c4c3be8205229226cc89c9002a293073c37d866b19f62f0c0fa8109180e023485a49b18dfa1bec37c86f10c322ccc5df8bd905ea04143358ff11362) (q (ReplayFast.packedGroup 6 0x1a9c37c86fd00fe1104328807d011602340428c89198e30b48538cd905f22cec2d98743167a191c59b85d903da08d413c4743888233ac37e868521da33ec2d28b368ca3042c28c8cfd040632d412581550dfa1cfc41c87530ee619449328cd88ca31d0c3fd88210e82207c3da8cfd0496418c0aa82f906620d0c3288347198d194622085b319d601fc67e91ef0cd21a1432885a519f547be37c86fd16761abc353827d167a07b432385d9166d16ce67e86af0d4e1bf42d950b583a642d22d9c5e30b4e2cda2d7c5b30b5e3ea230bc24b0dfa328430b8cd906820aac8f746179942060412581550de20be4102820b06620cd418e8617240949961a082ab23de497c65051ef83ae41c23c9c2af1941042e37d86f90f26042c803844b23dd498e8a9877ea233451c3314d0587c63f42085c4450f2633e408586f90cc619f433c8ccb0406341465c9263029244646465263847e078404686f90cce168c1e58ced23da32940c090b320ea1dcc1f188390efe082a930c1d304c64004838525f858246f491f525d811a02146114c998ee60f1464c8cc10302074c0dc525783a641d23c9c51902aa1be437e9257088a198c33386690cfa19e42d18203228e336465a8cc719f60cf4046823f03c20d0c131878f0f2620e43fd87730e8642cc03e8ca1087247b4675525ba14e331a90ac4450df2198c33e8203242932ee1e58cbaa4af146437c84450cc619f41019147242b0204909ccc7196a0c9c38186fd0142025c644835d240330b411e91f3843e484a8a3c6fb0df247ca101c6f90dfa4282085c109020a042c101914718b61be437e925719ba0d0419e82ab068646d46469201214e43346658cb9011a077411f911122261fec21887932407198c3348262a28f111437d86f90cc6451c8f9d1f3080d451e22286f90cc619e48a385190406336467d85ad23da4852101c6f90dfa080c92b8cdd06820cf415582c1068632940eb84450cc6199c334867d0b46480c66552578df21bf417c90a11971080e37d86f90dfa14648a3820324720d0419e82ab05820d0c2229259137e198c333900719f619a433e85a31942076c6639203811a09049014203a28e1464085810502121bec37c83a10872495c2229259242e3364042801f080e102c206836100ae1cd43998839108e1c5439e800d040601f292cc4450d5e1a9c37c86fd137e0d0433382c10bbd41e60c081d720f201f292bc6fb0df2111492a8cb5080e198c8f9c45d0101451e37c86fd05f2451c8509236a28f0be48bb84390742146437d86f9088a495465a8c7d2492101c045801f081a451c12191f2a4ab111435786a70df24334929c6630cce19e42ef5251896603aa927c6f90cc647b433e8cc2a49b341c25d8c5ca49741ec618521799ba309428c9216a49332e4610851920f632d2923c2f90229491637d86fd05f22caa921c6fb12651d163a2807ca48302ac086521f85f21be437e921ea47f316c28c8c58a47b317421b8c58a477458c21b8cbca46b47a491a50618df61be483052398df61be46698cdd200e146466c5237a2c6146465c52359956092c6705233897603aa918c2ab066948be2068406a45b00dc033522ba30a416463c52298c320fb2913c519135947a612491e8a44b0f1465652238966488605580ea98ef0f2c63b521f8c322cea8f6c6f923d9487612482f90012002c08a83e5041544d689a8cf3086633f290dc2cd0389486639d807ca42f41ec66c5215879633aa909c34b05f22832908d1f1048632aa907cc63241b060483a50f58df61be421a843921e9333666685c31985482e905824f04a2325a905cca7049a3382674c3c519d1467e1b6919ea4131bec65a85191785481e64c8c1f004604ac02b520585720ad47d45075a0ea06e28efc6fb0df210dc21d91dea40706ec8008262a40316b466e51a9811a422a3bbc05523521dda8f0c6fb0dfa47841948b2aa3ff1bec5b051998df246628fec2f9065d47ee12f804323f3454c3c751f78116074c120908aa3eb168c33351f3a33232a28f8c249047e32fa8f7c40b19da0db41e28ce6a3db175433351eb803e008460f917f187147a61288cbca3cf433438186690d0e17546578cc3190a334c124808d23cb0d2c13151e385623362845d1110ff61ddc0db80070006422a888c72f0eae44427edcfdb20e1418e21e9062978b2f140dd51e18df62bf28efcc89200e32128eec81f0f69476e11a91d98d0a09e28ebc68504f9475665f82b718a5474e055815105f20adc08691bd23a343cc3ae51cf8e8608148e6c7fb0f0546fe0c491bea397131407b51c582a647128e4c18904791f263dc87c8a38f1be437e822d04294716197810d0f6e1fec3b051c3a12226a28e0cca905f232fa8dfc6f90dfa08ac10b5155a2aa058a8dec0ab01d146ee17c8204a37311cc2a3851ea337466c03e50ed8cb21abc35390eca36f412c0598146a36b022c0a5816301d246ce8798768a363207c3c051af8d661a9c16551ad840e46ae02a878323531fec39c51a7812a08d413a51a5812a08d486c51a3a14e31928d0c913018e21aa8cfc3c518d14676007802b028e048a8cdc81f0e81466633e86628e471c8c3f25197a14e1a7c359916f2096430c1548015001e42bc0d3483f908220fa8cac74300f9464e633906f18a9464685390aea31f312c8b78c328fbf21343ef518d8432) (ReplayFast.packedGroup 6 0x1bec38186f90dfa10740fd82f90a36401c2248ce522be330c613804f043e08f450e4ce58206146c37d86f90892102c1b6856107920f142b98ce48a37054c08186fb0a3610c42b285610966159c6768d0519d62f7462c80ab01d61d3c42287651f7632240b4834b20f12b2e15b8aca9a0b107428d82f91a0933c61a58b1699db1bec2188561086633d228dc41d0492054c08186fb00fa1cfc41c87530a3633c490f8ceb17ba11346768c5899e3146c20e824902a601f439f88390ea61cec422878b064e040c37d90b50aca12cc87d8cf11fa2439417b8ceb17ba3162678c6f923da198c333914f1986171487e8cf103c2479a87dc6fb216a1594259922121f5453e129924ea1cb1bec08190b50ac21594259841d0492054c03e873f10721d4c39e88470efa0be437c86fd1fa2060410583e105ee43ec87291470cba116458f51478b4641d40e981db199943ee6798bdd18b90bde0a982f6a1cb42d48cc8ce719e542d6226845119e5146e20e81030df6146c90f8d030ac233d61e4857319e9340e221810299770abc838451b8a36485467e45af8cc6199c33d85de8a371074124815300fa1cfc41c87c50e7a211c3be875b0206487437d86f9088615942b084b3075a0f242d186670ae6340a20ec103083a1bec22486f90816006437e821908920f6c2d79162883b054c08186fb083a146c65d843b226a10dc91d8bdd219a48f47dd914f056e32248fb907999ce331a65dc51b04a2054c08186fb00fa1cfc41c87531976433483c8caf17ba11346768c50a0f3433422185af8df615841e485ae9977146c081820319753f4637d8c9b17ba11346278ceda4461592651c5731945339e226912e997709440a9807d0e7e20e43e286fb196a324c6738caf17ba113465d8c5099cf1bec1b385b5075a12cc22185648a37040c20e83270df61acc35386f90dfa32f467e90cd194e146c89a83e317ba0b4c62e8fbb231602ac15b8c91159204148da451b997a433465383272416054c37d851b19e62f742268c5d1977159405582b70966453228dc6fb0792340c22185730ac1107637c8451083a43348f68667195e171465d441d82a6107430a851b0a2e2f741018c931952314464cc1d30ca30adc84545178a2e49546574517874210cc28b46158486093464a451b883a11440a986f900fa1cfc41c87c50ee6146c30b91f50c29185e37d84510aca12cc0a98bdd0406324c17b8c508c2b1be437e8c9b195e330c10c81d302fe06e228dc6fb08a2159425986f90a360d9c8fa83ac8b5f15cc65b451b8742145e92a8cb4883b11448cc42f781560adc8a6410b843606aa081c41d02061be437d900719da0f147d98ce68207042c20e8d0719f2040c045808d010a32346658c2f214e33748e382f6868b329468386af0d4e1be437e8ced0bc60cc62da8b328207042c20e8d0719f210dc07f86fd020633741018cb9049618641988ca506820aac16090e521f648fa198c10b083a341c1018cb904961be41988ccb04b6074c4f843318dfa429c1a08c8d0556052483c4103821610746838103219a0bde90f8cb88573082c003810c8207042c20e8d07086e054c128807d0e7a211c3be8ca5020632e430c82f90302082a081c41d194a042c683843702a6094403e8741103e1ed428d86f10206332c0e982f7066a0cc47e882b9056a0d1430a8fa885ef054c12882f705e616bc30b41038e7a211c388873b108a1cc420e86f90dfa471c10a8219185e086c0bf801f21da01541ef81030019107608585170ca2107485a8c99010a485c8af8040993319440858517083a42d4670824b20c6055437d86f900fa1cec4228731228e010465f8c99242d42d60aa82f90e8609240fd86f90df6401c83187030dfa01f43a0881f0f6a457c198907b1f6633a411e8b3d143a096466083c51985326610f843f245e43b220ec517083a457c912441d8ca2042c20e8ce104961be437d8517200e418c0aa807d0e761cfc42288390e62451c85a907b1f6610fc203840d0102326405085b5240e31ea85accd31936330c12d90b4a28f457c28b441d82161a9c37c86fb0a2e401c35785e30ca2055437e82f9083a2cdc59d8647167a33a621f9146883b1074042924a883b329c0c082490df21bec803906300fa1cf4423877d040a457c6678ce9043e0db4618841d0811457e21f912f81460202328c6f90df6145c803810b0d4e1bf43588651225e433491b8cab06820cf402082ab05820d0c8538c5109ca31f405584bb236a0414593512fa25e145c37d86f90dfa4812670c1b119c144be32886f90df6145c803810b20c6055465e8c931956093c3a1912f0ee6093c37e83410556075c8af5225a0f64972909c0f509c933a66748cf28ca3145c37d87430ca2433491b8fb324491d0e04190a28ca3042c37c86fb0a2e1bf43288743240b086400c91ef887e102a876c01f00b11d0e085906302aa0c9c905807d0e76211439886a70df21bec28b90070d5e178c37e9237192616d459b8105249210fc00f922f00ad194637c86fd214232f230bc07d0e7e20e43b990750376061415c8fa88a2f042c28c8cfd0a2e418c0aa86fd040632d412586510e8633641a082ab19f601f439e873f0e82211c41c881f0efa1d4c3b987b524be185a67dc08b011a496c64447438102028c90946518216146467e8203196a092c83181550d5e)))) (q (q (ReplayFast.packedGroup 6 0x1cfc41c8753187a317430c924d01d531769198cb8987b496462e4c3398b233e425d89ca966b331c6548619199d1bc61d082b519d6040c90586f120de2cd491d844322912cd667582b524161bc437d86fd024a029400a86a720de43ec1d086b10e2e2cd42b291650ac12cd615a920b19d61bc483790fb0df61bf40928015014a1c5c1d0913500fa1cfc41c8753187a0ad4675920b0de241bc37d86fd024a029435986a705a643ec1d09135186631dc840821b03a60e8435386af0bc6486c83685b5166a0ca45e24c77a3aa314c902914c98671bc483790fb0df61bf40928015014a1c5c1d091351866493c6488cc70302169c92b47178df21bf410c90e28de30e8489a81030df631e463086f1029a48ec7dd8c5e8de316d40818c6503a6023428ac2af17890ad608186fb0dfa111463b82b523da31ac28a90908c37055c0a6923b1f76313215acceb088a31dc15a90910df61bf428ac1250166020438291f0856b185408186fb18ca31c46358c61011a074c15a856509aa312c0ab8650856b040c1018c630302461430d8c6503a6023437d86f10df21bf491d8c7521ea41d403e91470e7e197441c86690ee61c5c838821d04021b3415a8b2b0a2a3ea263bc4450e0a1bec37e8c7721220494059808123e3028404b81469933328464c8c58a293040c37d86a70d62055c0a6923b189a15942b0911d8aea138287dc08b011a447492e4c3386ce10cc30a86fb0dfa0494052906f00fa1cec39e873f108a211c41c87270e221d4c3b990fb186630f6627914901d530ce37d86fd024a02cc052906f030200340108c3d1866074c15b9070a1f71bec37e8125016632a461d9151192531de22281030df243ec33385c518ed43ee1d090faa24347c49088ca899d7040c8c286fb0df21bf48cc8ceb18ce3384092801722421864935d1ef19b144866759120a4cf317465e8ca719e6055c15b818124be1d5440f8775037a492e2d183b8a47b1bec37e8125014a41bc8c284370c32324c62882b701d21d5440f874100fa022c0428c7d21863082648c10324761bec37e8125014a41bc683925f20c61d5440f8741192201f2675cceb225d486e37d86fd024a02948378103247631749268ca7056e4534648c08b010a32428f3c7050df61bf491e5059820648aa675d18524ce433482c8ceb23cd41668cc90cd20b241bc37d86fd024a005492586b30d5e1a9c1d0921aa4d331448da8c7ca0b3040c8c28c7922be4162933c1030886461437d86f90dfa499c8f39269024a005410c8ceba38e18648af844119d549a62208c6aa4cf457c081923b2332482c8c286fb0d661a9c37c86fd24ca41bc09282d3002a029410c90e3011602149278c910c3232248618c2ca49f1a9c35783a10bc6494c92752658206461463c91bf20b1438e218918521c601f439f88390ea6497c30c8ca124aa316292fcc5d24aa329a871c4311926314415b807d21c6456290dc5d903da486a92dc15718ba316492cc61918a1495615b80e8992332448618c30a4a732f42da8c92a49f324c62882b71605492e35986a7059a073291fc24d192548f684881250166020404a809f028d46662229198a243040c37d86f90dfa319c6559121024948ee0ab815b18b641bc63a4bbf992e338437d86af0d4e1be42f18cd30b6a2efa081c103248548be85887c2a4530d2c5885225824e05d28d7d1af06b247fe8f091fea4471bec67092219a0e3eec1ae8c91243b0d2c8ff510ba216333a85cc1d3217101b604b806ca42f086c12f5215812e019a903c21704361c5a875c6fb0df243aa902cccb0976314a8fac6fb179542e637c86fd043208540bf821b2171479e222844119e5471e2208caea1df1bf4877518b86ce48a28bcc6fb0dfa2caa893c15302aa337287ec1b120c610dc8af913517ba33e2877c33d0df2408433150e58006010a82bc73b0e7e211441c87270ee6075c0218003036d2f165e2807c9a0b091c8384d03874e2f0a661c5b51785326e42387ce93670abc0de45af813e05da20ec03700d1040e0818ced02061bf482b89b320ae326c86685af1a06107437d86f919a632fc80391ed242246246824c9b8b5e1bec08190fd21ca415c7dd8c9b17ba449a64dc64504b6326c66181d321de0d7c43c50e5a1fa19142d7841d0df61be466990e5200e462287ec1031a061074670919921fa458e37e89b3867a1bec4d950fd8206107468186fb0aca15848cc85af0ace12cc37c8c9719a632fc8a7900717ba080c8bc814919b231546558d0507c602ac0c080eb0e9e1d54422881f0eca1e040b28105041543969058d058b5e040c37d8d030aca12cc20e8cd317ba3154651c0ab02a2272e03e90e301d516be08186fb1a06158420e90570b5e272c02083c921c9272e1d086fb020615842b2841d0d4e1be435886670b8a15cc27092590796337a2d7d0570742340c20e81030df61abc35386fd21fa33842f1843b194634143e288390e7e01f40a481090b5e453c12d8fbb18f616d40e989caa29f1bec83c50fd8742340c87dc6af0d4e1be492950e58ae6336a83ccfbb1901415e681912e99471bec2b08ca306c20d9c67a8fd18df61be42054ca388761bec2b284b30ac20eb41e485b519453416122824f192933b60418ce588860202613c2b70c322b2220ec41d0106340c04045af8df6415a28dc6af0d4e1be42d7441d8206) (ReplayFast.packedGroup 6 0xcc41d085b3089a159425982f71f7631f40438c2100563f322d9c6fb246e2bf2198c6af0d4e32bc2f192531605040e0819199245616cc0d883308b67040c8cc84430882186c66c82f90b65186e30d8cdd1a0e0be41a2c6190689186e28c9245177e186467045b18d0a182a198c03f0df61abc35386f90dfa2fdc5fe8c0718220be430c8b291f8a2f742f183311801146e0158fdc8363026c0404103a33200fc5fc809b18c6020435786a7238e110c22092531972178c904405980b209241238c9680b348fc655403f8dfa016401f8103067a0d041a182ab058206c428d90a713521cfc22491e68a3706c4081871700b106c602c86fd067a146c0d8835f0b62410c8cb45b1820601640d880410a36424437e833d06820d7c0b6808108a20b0401f8c5302b2332a0d8c51b00b2040c37e834105820aac19e8343219a429c8f38c190e7e11440d8451b80b2040c37e8341058200fc37d90e71351040e02c87430a3600fc038807700b2040c37e8c6118ca16c4631833d06820d0c15590b88b63146c0818c6518c2074c37c86fb0c36401c1ed8059230a1abc3538c350362096c2f185b1219e1c4c4de4c35807e01c403b80590df21bf4225833d0682198c1a182ab0cd2498230dcc350c351d3640f874c983300fc8c2916b0c3245b23a1d06f0b591cfe37d86fd024a0294848812720de00fc39f91b502b2323239fcc4d029e316a30dc51b007e01c403b805902061be437e8c6118ca074c30d90810432086c19e834102fe431a30dc103007e01c403b80590df21bf482c8c63067a0d041a182ab24c219a422286628a3700fc02c81030d661a9c37e90a722be0d04167906f18be053c63a8bdd24ca0ad6228851a807f016401f8743056a186c38bcc190081186e8af803e856b30d401f915f0df21bec8038059020631846358c6503a6090415a81b1087616d48b0920e807f01648c286fb0dfa186c866833d06820d0c15582c1007e33ec61d9091024a43ec09380a5214e46649348619036100fe02c861b0dfa0d04160833d219a00fc38b90910e7e01041af816d22e91cfe37d86fd0e2e04940529091024e01641a082ab067a0d0c8539269049646640d8471782064164631823f2332319201fc0590c361bf419e86fb1886424409280a50e2e0d7c0b68081086201f402c86fd06820aac39d873f108a20e4393875301d2016437e83410582040c01f918f18a643a485f47178df61bf409280a5002a4244093805922de0d0416090a723ce01fc218909900fa313461b80210e2d310e02c861b0dfa0d0416082ab219a040c6389059189646646329113086210cc8f68c6a8c37016435986a70c3630ec83782cf20bd30ee046808b00b2040c8d18c5e8c37016435986a70dfa186c1a08c3b20de0b3a61dc10318c209041278c65233231e230dc61b186b41bc2d680588c37186c02c810318ca31c46308c35086a458c63a4c3583a6040c02c86fd00fa458439f8c6310721dcc63983408c37016408186b30d4e1bf41a082ab059e41bc630905700fa10c487790fc80b3040c37d86f90dfa01646338125002e49ac08180592326319c37d86fd024a029400a8ceb21f646048c2861b192e433465591210c3233843788c3302b2052c83c8cdc98671c5c03e46f1886210cc8f68cd28c37040c02c91930c3605640a5914f19b9186e6758059197e040c8c98c670df61bf409280b3187e43ec8a88727108a1d3c39d8241014a01f40758431086a12cc2b28cdc80b3016437c86fb200e040c37e861b0de231aa60cc6f90896446230dc6f90df61bf430d86f1824a005c8f7461b820610fc8cf8fd0856b1be437d90070206112c7e8801706da412c63483c518d501668c282b500b2433482c906f24b60ad402c90cd20b21bec37e81250166029400a8ceb21f641bc8c28b3523d21bc430d906118b2310c010871700fa418c67c8fbb06ba477c1a588f68e2f1cec39f884510721c9c3a990730085186e15a8059219a416437d86fd024a02cc0528017002a33ac87d906f230a2cd48f486f10c3601f421a843707c6488230dd185219a30f439d873f108a20e439387530c36186461d915900420aac02181cf0389186e39f88390ea61cec4228727189233cc010804301d607842598d090b920eea02cc6f1056a33ac08186fb241630cc837861b19d60ad4378920b186643ec8378059193243aa02cc2b5241633ac3788c3320de43ec37d86fd024a005405287170d661a9c1699185186a01648858435086e0f8c9114059a102086c37d86fd024a0294848812721f641bc03e873b0e7e211441c87310ea6497c62e805923d601541188c1e80b301f439f88390ee61cec422878b0e62086c8c281d304c241b432391e120ea06ec1f08003056e01641188c1898bb314c92a8c94986b1bec37e8125014a005c837923d24cd30ce0818c7920b231946388c6b18c210dc619815724762f746254c3383a6023408191850df21bf403e873b0e7e211441c87270ee630cc62582b7178a06dc323817f240d30ce0e9808d020630cc0589151186930ce0818043003a008c0c4801b06d631a2378c2b519d6461437890cd20b241bc87d925b20b21bec8f483a1226a30cc62e8cf51f71317637d86fd024a029483791e9230a30f403e873f10721d4c22192510ac930ce82c86fb0dfa0494052906f074244d48c28c3300fa)) (q (ReplayFast.packedGroup 6 0x1a142ec81c700223ef215ac051068a46642d98ce7013607ac15a86850e250ad635786a70bb20ad40e34713813607ac1ad827c8b67433401f8c11243e2fe21a2c051219a00fc893834517fa33646558c8119ba07ac04d84350a32466467092350c3216cc669918b0f9e211c39e807d010e424c612434580a2433437e8345191232d417c835b06922c6a1a2c051219a46641ad8713191a32e417c834906891c4e28c92450df631f41a48b60866342b41054203889e47b2028c20318c201446338c650d661a9c1ac871284c30f8c90e420380a2080c1308359007e0cc45fe45a780623ed2130c203192e014465f824119b21bec6408149011e09848c4807d0e7621143b285a706a23ee42b381688b4f336401f8bfd19ba146404e910f19c232fc381868719be19ac8fa4261997e3204047814906ba325c120835103a21d0c66e878b00fa10cc669803f17fa027422882410b4e19a4130478b88a2023c12086f90e7621143c592028e871bec37c86fd086a14648368b1116ba086c1008215195509860478149007e2ff437d85610aca2f742b384b318aa02ac075874f108a1d943c5816504c2049c095821b227a30922d3c4510df2198a198c099227205d2101c6fb04063eec02886b30d4e169c1988cc705961e4c28b43318b4e014435986a712fa0cc4652871385960d1c30dc2af15b1185601f8bf91f8a49122d3c05106b1145e1a38ad8868b1bec37c86fd16222c5c28c86191a0d080e028835d007e080c6038cc719120d2c40d8c890e0a30b40a1865c85a70d1401580910a2d080e101805106ba0b4c30d85a70c9618540488ce48c2b169c028835d0c2a1bec22185610ace1d0a32ec12b133d192e01f86f90dfa30445fc8bf50c320be4678461b8df21bf459a91c116750b4e37c86fd21420b4a30bc703047a00fc5fc899717f5169e028861b0e250b4e02886b30d4e1bf41698cc7196a0be416583590f260d1c5604517807e011c6034345996a331c38186fd24010b4e02886fb05a63eec28b85a7068a146c37d8fbb00a200fc7e291ae868b0be4028861502a61bec38186f90dfa08f41a2821f0112284c50b851907c6329403e8181239d169e37d8fbb12f9145e37d8fbb0b4d0b4e22280510c2a054c01f86fb0df21bf41ae82d317ee324c64a8c7b013a0be41a5808f162e2c441f1851900fa329439d8561108a159c3b28167025204ac61c8c1f05ef00cc02342d380a20d74222861502a61bec30d85610aca159c2b984b30e86025c16982f90302145c17b802b235e185c6458347088a1be437e8b1707c22c342128459190619741e683c1191e170c6424617888a1be437e834b011e2c5c1f083e3161a116432e80490b46073c83a42f78ae600fc37d86f90dfa2fd4604904706962c5c58883e107c62c3417b842517e22ffc5ee83c11801145e028861b0c2a0d7422286fb0ac2159c3a182d305f215cc63f8cc9235e0d2422286f90dfa2c5c1f08b0d084a1164660865d079a0f0466642d38df611142b085730ace0d7430a86f90dfa32a463e8cb70696023c8d782d3162e0f841f18b0d0c2e109465783c119590b4e0a986b30d4e04140b3876b103e1d0403e83e30a2e192c5ee82d28e871c14381823d02861d0c3da8997135300bc7da4997807e1bf45fa91f317d91ed617c86fd18fe308c095834913011d0e0a986fb0df232a46108c7d025602241a581671336265c3b583e323351cfe3a0807c8c3701441ae861502a61be437e873f0e860be44be91af0a3232341a5808f162e0f8c03e8741103e1ed430d497d8662332a3a1c04f249246ba39fc7050e061bf411e81430e7e0be43a1897d0a3232348f98c2e92fb1bec37e8b1114260d2c10f8c1c8e871bec37e8c7f1846332c0958519130d1cfe37d8ca9184231f465c812b069614644cb4717807e1bec37e8bf917f62fd47e282f924511c4e1988ca48c370abc8fe45a7866232e21a2cc2f066314648d742b580220122028d1bf00a1040e05189b080b3028c67240518d5e1a9c37c86fd00a20164915815302a2449c66c8c971956338462a8bdd0c32178c6698bbf0b6a042459940598206319c0ab923b00b2312a081c15302a2449c62a805997ba0ad2028c059007e1acc353810305a646649158331068a01445fe8cd9192e338462a809b0c320acc2d345b3807e2ff41d086fb0df248e4024802d005644dc60d89aa8b4f02ac01f8bfd07421bec37c86fd15922bdc082923912fa11342b29137096603c43aa881f0eea41c41f2c1cf0091014635986a705a61bf417c805119422b2c62c40518d661a9c169805907420be42d9809b00a20816157861a80a30be437d86f90dfa2b1456483e30a3230f430c83e50156329c68390b50302159425982f701e21d543a9881f10721c643c0875d001a0814086801d00a2086c093806718610d1619891990d661a9c08182d30d5e1be42f1834519b2325c6698ce118aa16d430c8b00868b1a9c8cc86af0bc60cc491586b302060b4c37e82f9068a328462c8cfd0b4e0adc56343458662466491582f90d661a9c08182d3068a16cc221809b0df61a9c37e86b10ac215942708575008e00b401591371836264230dc2b1189d16ce01f86f90dfa2fdc5f88c2718210d1617c91790a320d146834331a33248ac35986a702060b4c02c803f0df62fe46558cb51926314465e82b7086e) (q (ReplayFast.packedGroup 6 0x3c74126818105f2082c3be88470f62054c3e282af068a47f23e2c7d501ea049c05289968eb709843ad87c50f9e3b3430dc34b06ae186a3e2c24303021f3c40d87c51b9a3a6c10f82070efa211c3c681d113792b16044821f02561e0a509ca13025604a46dc4a139baa04b4712478385f2082c3c187fb0e72265c0008054937b090c4de47c58302090c17c820b0efe20e43b982af0f8927163bf88390ee6090c65d49bd811e0d2c12f49ab840e1df43c188470ff61e3439c825f00aa0d0c9124615855e18524cbc15305f21dde3bb810c8fab0d647f4475b84863bd4750815305f21f3c765808f1036377410f812b04121e0c3fd87390ec21f5215cc76b0ece207c42387810eb60ae24c1d0ff0ef91f3e07a800f1fb90ade8d5820884c3098415b8eff1e763c847418ea70156054412082b303a23f6a15bc2b71d4a3be478e8e7d05f209340c0875384161dfc41c87530f6d0ade40d8983056e3a8c73c8de301124434766834b0256054c3db91b302c50ade1218181056e1f3c73147d580aa000408642b78302090c15b8987056e060412182f90faa082a4c3cdcd043e081c3eac7d50efd260e1218ef51d4239bc6ee815305f202ac10f82090f061fec3b0810d025604b476590f91c5525f612f8263043617b479981f5034d1f5641c87730f891f3e17c820b0efe20e43b98243056a1f160e890708f6f054c15b91bc8de315dc7f1426184c21bc475347b5811a010c0118f530f27086c8844755803206ba130c2611df23bd46b18ea11cde0ad428b474f8412086c86c451782a6023417c8243237a1d3c3aa8753108a207c41c87270a2e1e043d9820904aa47f228bd1110ff61e0c872820a84c30ad412685171a9e3a94731808d03a6098228bc24d02a61e4c17c818104161dfc3be8839108e1dcc3d890710a2e47f23c9cf1d049a054c73c8d6f0f17074c8d447778e86082a3afc5610ac611fc2964743a3621d7a38bc0a108c91c4e3fd87b68c2b09340a991fd0c2a41c21f1c1d107c51bc677f8f3b1afa3a0c120808d03a61a7e0a8865d8566422a325c3471e3918563b988390f65145e1a383e383ae35d21a2c34706923b4a15ac2af056239ba130c157211508163dc87d481330b4c8df80992309080e4228758813300fc32e40318132192c66383590d661a9c018906f059a31648f1851719b1026601880ff0d661a9c83782cd230a192c01f86fb0dfa09848619091024a049c0998015040a464c5fe8cbf184a30fc04c8089004a0ad48668cab0c32087c670805504061bc439a8081039a334c41c84510b461f148928cdc856b00c413090c3040a30948488133187e009407f91930c9632fc37d86fd024a005409386f9192e0acc0e8918d04820224838821f0eed081613080310c961c5c10281e70062192c13087170df61bf4092800f1f79081601886b30d4e41bc16691850c960d64130871721861c1438182050c2a0d12130c0310d661a9c83782cd0c960d641308713039e0ad46408cbf07c6079c64b43e386a203fc8c9814b230a1bec37e82b304822b4c56083e321e2086c100908119550ad638980310c9609840f380310d661a9c83782cd0c960d6415a82608c2b169c21742b5a0de461415a86150e0a1a7c37d86b30dfa424409280150166051c1548065035d1c4e018864b04c200c430a87050df61bf48488125016641440a342618d661a9c83782cd06b200fc5fe8bfb17e20984121834705621c4c4e290cd03a22fda3a0c12702c509860e7918520de00fc5fe8bfb17e21c5c121815706ba411c5fa87130696420410d826120d91c5e8488133024e430c837803f0df62fec5f8915717da2fbc1218157004a1c5c02a8733108e1cf403e84351f76302a38bc03f0436087c8408bf88e2741bc01f8bfb208e2fc45fa815706961c4c5f780a7007e41bc5f886fb2122049c0b187690ed620e440f87530e8203ac03e84b3086210d42b28c0a8e2700fc5fc8bfb0e0645fc5f6823d043e28b2325c0310c96461437d86fd024a005438b8713001e027c02347178df21bf410c4345868a47fa389c03f180e19765fc86192332304215ac2b523fd192e01880510136185402346178166006a30ac02d0e0a1bec37e919c856b0f8415a82b115c50d161f08ae285a700bc7e642b5989e31341a482af159901468c2803f180e46646088619237e2fe2018c051006200fc5f981e7007e44545f9403180a200fc15a8bfd03ce00c2024c9fd147e0b8c5114031856a01440188049007e2ff41ac8344809300fc0248bfc856b014415a81e705a50ad601882d3056a0d167f4913720990ad615a835885a700c402890cd0df63eec30a42b580a200c48cc82b5009200fc603921f18210ad602890cd007e2fe4018804983d6441a018c051007e00c45fe809d220a00fc0f38bfc80630ad41ae8051219a00fc0188c0705a63222018c051056a0d741a28031009116ce0c381aa809302741ae90cd195231f41a585b30056079c02445b398fa1c140a1865d184100c617c8fb50e0a1bec38186f90dfa00b401591370062306c217898713160f844c14345a19a00fc37d86f90dfa2fe45fd8bf50e2e185c17c864b069611441018b171622198c60083e10cf22c34607842507862ffa15ac051007e1abc353834523320ad42d98bfc856b46641a28051007e1abc35382b5180e16ce0f58ce70e26) (ReplayFast.packedGroup 6 0x92428b8ddd043e08243c091dd068e302228bcea11dfe054c77a824905f23be4018807d0556206c6b1808d0a2e39bc3a78ecb06960cbc42987b30f6238ac3d090df006602c4105820902fe086c00d8755053e0774174474f9d42054c17c874f0ec204e471547619d420be40a9874f024e092405487cf021a47143b08255239a08223a7c093049205d43a783430f02477419747cf80423a84054808d02a60be43e7485382922c42428c08f21390d3e11f834e8f0709243c1475580261d52426c02d008d137626e84de908f09244cb4845848647922a9c43d0aa5210621a91249073150c805483780724012418c14b01d520b60a591f69047091c88d461f8de6187a30ec6f30c39147637a851c85fb1bdc17e45218dea148228fc6f50a3d0c0637b830085ff1bdc17f4821933a259a40fc31d1f15202e4208830900b210440547d7909a1f5a38ac8390e291e8641c87a08e9720e43a547bd908a4862386c8450e191eb63de87ac8f371ef43cd47898f7a1e22401c80510051fd640287f48fd720143f547e5900a1f923edc8050fb51f3640287cc86d320b41b44819905a20623ecc82d0fb12036416880c8e37215c38d481590ae2052409c85710251ee63dc88228fdb1ee43f647fb8ff620823d2c7fb0f491fe640f87f88f47207c3d1476b903e1daa388c8470e211c0642a8700906b214c380483390a21c0234dc8370d3520be41a869a8f7f20cc34d471b905e1a6a1b4c7bf06d1003638d800c8e331c6400647158e2a0032388c71100191c36386800c8e67022c3994c0985f2054c124832e8efb05243be4c078156414a1d1c14907453006048909297ff1bd48dc4bfd8a8240ba0c9c6d303252fee35e8fe097f300e48044bf7807a3f2a5fac0a11fa918be37c862e86171bf418544ab8d7e12aa294c6fb0a5118ce37c86328a571bec295452d8df614b2293c6fb0a4d12c635f84b0895b1afc25644a98d7e12a2257c6bf095d18c637c86308c6b1be431a462d8df218b2154c6c105511ba635e86e88ddb1af437643098dfa0c22297c6fb0a5d1b9e36886e697e70dcc7f64bf1807e30425f7c03f18152fb601f8c0897bb00fc6034bbf807e3002594c03f17fd2b6601f8bfa958b00fc5fc49c5807e2fd24c1c03f17e11dee01f8bec8edf00fc5f94759807e2ff23a4c03f181d0d1609c875a84c310a4385407d84c201f477f8f3b1e4209040c083451db2023c3a48de9043e07441a8834e8e933cec1a28ed91d4e3c8466b881b1afa0adc3a1d08f1c7d0d3e7ff8206856f074c04781490302090405481290efa00848a8834f0e4e211438687590ede00341d1810f216641c42c5847505f60ada39dc54302810d1679081811d4e3cec120908f1c7e0d146f48089043e009409691ac8e5711c47d44345a11e38fc753851b1afa008479d808d01523c840c0824119aa03d400a800f0eb6049c8a887270e522114423877b0e92081c064831184360a7c0d742b78d9a3ea203ec261068a0c44594824300fa0adc7508d4f1b9a3a8c74d81d3043e0604103898313790ade0a982b70e5635bc6f18ecd011a074c00f834b02561cce8aa80428e57090c17c818104161cac0e989c48e57090c6ab8ac51a2d0ade1218ef51ac63b2c6ee82f9011a04ac00f821f056d01f63a18ea31bc6423c718812d1dea35bc0e9808d02a6008412191510e4e1ca43958845108e20e439d87330f1e01f402b8ad90c96098a56cc40d086219a438b4743a11e090c3a18e1b1d42353c6e68181043e081c3bf88390e562b1a3a1d08f0486054c17c87430302082c3bf883915b12cd6697812d1a2d1d0e6ee8e2b043e02a409682090e860432188c34506222ca67528ef90c373c7417c824d0302186a1d1c0a902520432188c34504c20c447518ef51ade054c1d18ecd06961df48478e309593164c00d48cb884a11923bec08d025245548a847738c721c2a1d1ccb11dea03d4007875b0c9603d40588e31027a02f400780fb0126074c04681531962090c1d18f2f0956454439682af103e230c46387a302e20bb427b88ca8747023426484c51e563cc421c906d043601ac1e284251e4d0c461a2826106220e8a30dc20b0efe20e456443a396520e8c30d8e9a8e7b0d2c0a6808d0302090c8a887270e56211441c877b0ed2081c0b1821b024e45021d1c3a3211e2cd21d1c24303020be4105877d108e1cf43bf88390ee61c540a980a9132e04a46ab808d03a6008403e90b3001a10c42d1836107460ee47724b358486060417c820b0efa211c3c6873d0efe20e43b981531a5e389404681d300fa42cc8f284310b4619a432486651cad2ca61218d631d423b2c046815305f20d2c588908f1c552c4609487d58572058a188c34504c20c443ea4ad984862b263b982af07c641c2563c08d22a10c460c0824301ea03ec00a800f002e029405d80b106222b1c6368d4f1c3602340e9802115b22b2410382a91603086c0d74ad982b63af426a84c51d6a0f2475d4acb88523f22564c1810efe1df441c88470e2a1dcc39e800d216601f41d185a308620ee475a4ac781260be44cb812700d2019c0bb86410a761c2c36086bf0d42310431991a114d11f561a282611ac63a8407a80b11c56077401080a5001e0be40a9808d193a1d6c3e7c127021a1d743e2c8390e56010a3adc09300d2019c7d08176868b09843ad8ea51df2))))) (q (q (q (ReplayFast.packedGroup 6 0x1f47128c1f958e25f639390b722ce06dc10582ab12f9306e07a8c19802a06ba4bec2f106811cae006872b0a2d1d060c581ae8e57024c01f80350e82086c8328067027a1cac83b872f158e25f462089968e5700d404987410436019c0939065043a1caa4bec08d158e010c0118e468e57060411f81b7055a42cc36682ab0a9a25f4393872922ce421410586f70756383c05480210e1a032c2c5872a92fb2b1c1d58e0e8e8302340c0823f1832081c1a1877f22a6024c4be8175027205f429e803f158e3104385470f8e821dfa1d5cb0101e90036006808301120eac8be8d168757003404183ab20fa355a1d5d12b006a300c5ee875b027a1c2c11d8c1a805310a403540278106011a006c517030208fc014800d1baa087c103877f239a456c39c81b70556009c2a6908f1cd1009e6ea8a130e1e3892006c181047e443468b821f1046081c2d1877f239a43cc8ad8739036e0aac60f908f1a86054405580eb232a12cc1d584311b1e0efc1b0836b001a009c6c34c1f9a2e2cd43878d2e983b1dd43d182e897ef15346e24b118a7a0512387c02500a900a628b802900661c3c89f8d568e1f060404990650272086c1a7834302e900a628b8b110052355a215c23f0e1e081a014c02b01221cec7128181015200ac048823f043608ec4118207069e1dfc8e6874b22b606dc85e842b232a01a40aa8151024e05047748e690a7a14dc7fe8ee505aa16ac0648eeb00522fdc770442b815202446438c89217a46540aa81511dd239a4385853b0a6a10ac7fe8ee11dca00a41b187149623145c28d8d2f01522c4410d8c1b806a024c033813d00d6300c5ee82609623300c5ee8093030208fc103834f0efe0d0c3a5915b036e0b545888127027a032401489971b0d2c4601a8c0317ba024c0bd806700d214ec30d4b01802a02ec15481ae9197316462b82608a9b0acc682908d180d145e28b88cb0a991fae3f5882e9197077c0258f148e6b02ac0a487350e621cdc87982030ed603a4086816305560bc41a183388a931fbc2a4851c8a2f145c765808f1622358c580808f02920d4401a8c19043630740118f0918360d44047823f20fe058c218876d0e3a098c33488ca983b1ccc60dc1272429306611f825f069e1e3c00187c49823052409480210e65232e04b88ca981f081c93180429623145c765808f10362c066ee812b06a2087c11f910300060d3a39dd1710e7601aa28bc07d0a2e2c042a681cf220d2c066ee8089043e2c04715812d004a015439a9153221a010c6b14b019bba43e46b1801f0112087c6508c9d16020d0c6058e6f0162423c07b82c5162202c401c8bf902f23f6423b853909fe062c35d84a906e2006a605c01f0e7a0aac19f4b11824e01543e287349603007c044821f047e47ea4cec0a102ed145e28b81cf03ba30046b1454d83ba358a28bc5170a9a01f24cbc8450e15261e1b8836f0d75211601a823b085a01aa30dc23b0e1515364228e2b006a024c6508c9d0eb6049c09e851b1ac60234010854d008639bc393872f057a1c74154861b0e1625f601a823b12fa01ac31c88a304b223c230dc2c5193a3284049823f0c36020400a818b086203dc3de84cf02aa3c4a4bec035047601ac31e8639128d21166508c9d06891cf60219089180d145e40d8d6303ba206c6b1807d1942327428b8021011a010c397871d0e52421405480351942327411f875b024e032414f854d1cde03d400a80bb061e0cec30dc03506862c0412f454d804202340218729210a02a406482a301961c9c10190d7193e08fc0a880eb0f7a043c236854d1f55145e1a28e2a80fb00c403e82ab0a2e186c79d8ea51e3a092417c81530302082c3c091dd0669192e09682d08c37186c28b803100fa0aac325873d1d463c846f18ecd02a60d2c095835703a221146b7801f0e6521166f18ecd1d4604ac0448153108a04ac1a581d1011209040a9909b037521160e8834b02c621e43b4876d03ea1e8438e8f3305da17b4422464b8a2e0744018807d0a2e1cf4751861b221a192a4b3c0a108c5192e7908de31ade192c155896690a7049c09688531c61259e00f80890482054c02187270f5e0cca39ec5170482186c018807d055606044c3818104821cf43bf915b03a206da3a0d15b1a091cf6105820705f2087c6f4461b8a2e206c39e8f3b0c363a9239ec81b0a2e00c403e873d1d463c846b7815312ce3b341a5877d1c620aac4168e791e420d2c0e982410e8206dc001897d0e651d06155882d1cf23c841a5808d0eea1dac3a0497d824e214a4b3ccb100620d147188093011a3c840a98241158e215e3938855a17a1ef23dac467159611921a2c03306891d8604681d319622b1c0218e31003a0d1239ec5170482206c018807d055606043b0873d1afa335c7538ed903a60adc6828e3f0ee241dc86f872f040e00cc04b87b48e7b060412082ab0e7a074c6ab8d4f06960be4604820b21be1ec239ec18104820aac68287710eea437c3b5820b05f2353c74d808d0e7a0d2c416814d1c36398c3a0c74110a702c45fc87cf81ee1b6c16547618302090415587611afa074c682877120ee437c3978207043641945638e3e8ec30aac1f18181048234143b8907721be1cbc105820705f2086c6a79065158e386a3a7c29f12f90b46054884685930b2435682d08a2f00c403e82ab1d423bfc77a8ef905f2) (ReplayFast.packedGroup 6 0x2a40108847162205fc3ae874b006a08d4064806b053e069c21281f31e120f4478a4b1185f2054c0864ac7801a214609391a48fab0d540ba47c5867a0cfc149830e8f7f092417c83490ef91ee611b86330d6e063415481ac8f6b00ac04d81f1234a1e4e11a827900d618f47d7477d82921f523b0c6570101192625980f68a2f01ac13d813d07c718f4385407d85a600360068ea51e3a3be4123807d135235d41f185171da6052404586491bca007c09580430e661c9c1a18c268eb710342b384628c93025c0458149048e42f43de87271862010a28bcf1d0a9a39f41238517010601d40428de522ea3d243248f410e9f16d485987790f72194a324d1751e923c741238cc5198e110432485a321661de43dc864f0cd21ed2324c4411f820ef479f84c9079e3d1228bc1810a2e379400f80430e4e1ca485b906b210a3414155908f1c6e02a4096870d0196015c1b0848b081a0e0c79f8397807a0e5a28bc181048e024c28b85a30e9e3d1c7f386491e9216d47a0474f8126055485e90a90f7a437c39382070086086c01090651c6d145e12388232166086c83b90650e5e42fc71b43aba0d61d9a188c9870735088e3ad8fba801b145c00681d11d4601f41888ecd02920d441118d6f0756378c378c01f02561cca1d5c24103a205241a88035011e025c1d5812702c61ccc3b680230e3a3c9c3c9825e8757025c03380690436109412f8f270f1e008c3e242239d9a0d447518149011e074412083270de200bc09581630ed21db48ad87a10e3a088c42881bb05da0ba40bf874e84473a8c766808f048207441a883ab187639e40a4812b02c61d9c858876d0e3a097c11182ab055a3a8c766812b029232cc07a80a5021a1c9639282fc8de3206c6f143ab8292023c3ab90d70e3a1d9412f81630436049c09591711bc50c460068311010602240468de320fa35ba188c517001a3a8c88683ab1bc61bc40aa83111e61146e2288664862307446b782410d3e39e4188800f0ec10c460e88d6f003e010c394908520d61c9c85b82410d3e39e428d81b702fe001c1888e3101621d8607b91cb09aa3cbc1e48f2a862335bc00f812d01920c4402a46f183a235bc00f80430e4e42dc120869f1cf21ef4378800f01ee03d43b0913a8de309040e88d6f003e010c39387bd086242dc101869f1cf2146c0db81bb000e168c3b080f7002e02c41df8e311e5604b421c810f1e62144c37847618b4635bc3b08f3108723cac7e084c91e4e0f3c79747618b4610c426a8f2b087616ac79a8f330ebf19e4332451b9ade007c021872f0e3a1ca484282ab01ea423c0528e31025a146c06443ab801a145c751910d07551d6e29b875e86d30da43df43ab848207446b7869f1cf2024c01a83ab02aa3cc47f38f35196a32c43b083450eb61c9c394872f1c62049c85b90850e3a02a401080c90a3606ec2d185b51e56192622686488a370a7c15582d5242e306a1d5c093048232d442b8760869f0acc603908d03750ade31b8632801b145c0c08241056e087c103877f22b6454c044804f001a07441a78d0506860d4415582b31d36398c8478e1b162200946a78c35024e3fa2006c5170302090415b821f040e1e043b58089001a0524095835102c50ade28b82b703a237340c0807d0756023c1a8834f043600d440d8d4f0a36025c6368c7100ce01ac09f82608a3707440c08241183e386a1d5c2b71b9a31b46388e9b068a0adc6e68e9b0a2e074428d8d4f006a06041208e1b158e1c9c85b91671a0a081c15582b304360eac731464989aa0ef215bc51700fa003432481d106a230ac0a48bf71882345c15b8db900721df40938c3c988307445fb835102920574017877d024e30f4509477d83a2023c1a8815d0482058c3b2835f184d1926006851710362f7432481d30292023c0c0877d06a20d3c10d809706a200cc0e9806700d6049c09f8733004610942148ce30e151df60e98149011e06041a8877d069e086c01a809706a2019c03581270e66008c61fc4251c8d19260e88351006a05242a68d430c92049c0948d2f187b02c407a80dd05560a7c60ecc1d1a0919261a881d1011e090483f816308621da43b6915b0e3a42cc13185a30c9219a43328d9a98770acc6034c39803e02148d64c378a7e12aa61ac21f2359145e75085171de930c604b8247030200740118f3f084a01ac10d82071046437c2d190a91f820e947a04c2f8882118a3dac0930f6930b633f870a884f025c09f842700d1303e00c83989357062c0d5474d8d7a1c2a395c0cf0336006a38cc74d0e31003628b81d10a2e060411f800d011a1cac4d58c0f1ba926ae05089aa984f060485b9167184306dc10582ab05e20ce2588c08d158e010c00f8db893571cac006851700fa26ac5884c0f843e007c60749ab830226ac614808d007e00e45fb908f01620b1415e82ab01ee341483b872f0086008c6f88987184237fc612c4a507353086614803f07a60f247018df9088213447f94b118e56003428b8181135636e458882ab1a0a41dc3978ac6962300343958b109357023411f821f003e26aa588c517184205f45888174984302340c08343069e086c10f8bf701ea003c580472b8e56003428b8c21012e153473480b1011a08fc611c035030203d41558d050ee241dc86f872f040e010c10d802300d610947704c218e56003428b8181047e)) (q (ReplayFast.packedGroup 6 0x10c3938729216e459c38690851a0a42cc10582070b161b3417d82f50202032c238871b0f0a08a21b4c13d0e1507fe006810b015e0ae4123818103fe0ab410586f705f20bec6f4801f00861c9c39490b70f7a41ac8428d0521660aac366874304060da2156c2470efe437c8a9915b2152010c85984310046007c1d285a31be23efc6fc41ff801a042c05782b903fe00fc1d48cd5046a0ab476c87af1c7e00cc033806b027e0f8a3d7c0a91822008409480430e4e1ca485b90851a0a0b5406444758c7218ca156c24720ca38fc0108857008507fe1a182ad03fe18546f486f11db107fe1a183a91db2304471f823503fd0ea64288c1a855b0d0c12381810f5e185466b8de9003e010c3938729040642dc3de906b210a341485982ab0d9a0ab48478e3f06d302a4096870d021e015c065858b075211d41c183688f5f091c0c087af234a08d401a806b110e18e423486328f5f099483280810862465489691cd22a6082c02182f9004238fa15cc24703021ebc74182f91836082c093877f22a6010c00f82b88f5f091c34f42b9a34a37120ffccd5007e00cc033806b024e04fc399870b004610b47a940af8216003405781ff02c9088685e82b883ff028c123818105a615dc6ab814903fe073c0ec8d990442345c09587af02c60d0c8eb47af8f5e1d9a110d1a7234a02041a18127212d07fe16985771aae05240ff8d170256192a0ffc149048e06043258081044207fa3d7d0df040e086c8ec4783a1ae427a3bec3430f891d6e0a4815500b23ba239ccc8719121ed2325c247010210c415c8343212915de1aa87c48a930d543be833901ea02ec18742b9848e0604896919522b647346104221843610c48b440af801a028c00680af02cb0b4c6a740af8216091c0c0800d0aee192c111873905a630146be8d5705f2211c3c182b9041602bc11081650f02437c86990a910921524088473982560b4c6ab464b848e06042a682d31afa0be40a9864b23a6082c6978d430f02423c8ee92308e6f19ec13c454d809e091c0c08127025a15346be8b3505f2082c3c091dd1855153639b8e3f005a43dc0e7854d1d063fa41a18c3c8e6f091c0c082f902a6082c3c091dd1fd20d0c3ad45778216091c0c085770e6e088c39c907d1bd21efc6ea47378aee042c123818100fa35f468b82f9108e082c05487811a5e477409c8c2a8aef042c12381810e6e088c2bb87399afa0be439c4577a0fa15da3c9c2af1a091d6e157832e8e6f049c085824703021cdc3ad8d7c8e6f042c1238181001a1cdc6f4875b85f2054c39cc20b21be42f48544737a2e21cc47f4473598763a0a398c265180115de4268a128447054c0a48ed883ff049c8b880671aae00cc0948d2e821700347508ef500fa358c3c98ddd02161ce40ff8ecb0f5e15dc051824b1e2e021400f82228aef00340518ef5001a3a8403e8d630f2637740858739010a07fc7658149003e15dc39387290e5a1ef4835876b0862015c3ad81648aef1ebc0a48739010a007c0218577039e3c5c13a821b1872015400387310e6e080c3de876b021e10f421d81650a263c4c78785671ffa1cd473747af82921ce4042801f06861ccc0b181cf0ece1dac0f1906b1e2a015402b821b0f5e1cfc1258f170cf62b1e05182788f5f103421880a30d0a1192111c5770e5241ac02a821b041319f413d41ff801a3bd403e87931bba042c0ff8355013e3a846b18739010a007c104813b04461ca48358055043609d40e787ae8f631a0c38547af810a3a846058e6f211e1df615e830f0679088e6508c9d0086073c13a82370e1507fe1aa809f1d42358c39c8085003e38ac054822300ee092c78b81ff0aef010c0e7867d04f9088e7508d6304120d5404f8739010a007c650877d0e4e1ca48358055043609ec33e8f170f5e055478985770886088a3d7c7bd087a3c4c2bb817c8efb02141aa809f003e1df40be41ff8e4e1ca4101906b021a07fc02a477d813e328464e8043039e09d411b8fc88e73049c0958ecb0413027c3ea410b80fa358c3c98ddd010a007c77a8ea1001a3bfc12482f902162c4460d8731039e015410d820901463b2c3be834304e9082603e8d631dea3bfc12487931bba0214085801f1d422c4460d81cf0e62015c02a821b041238ac206815319423274006809f0e7210c413a873f23ba2b1a39cc09f08c611943418fc884132c443a380a90c960324065817f053e0e1c0d3803d1e11042e7508eff02a63bd417c824900fa358c3c98ddd010a007c6508c9d001a04ac765809f0f5e010c0e7810b04ea086c11b820921be47348548739086243b42068fc908c5042e7508ddd025a38ac01c81cf1dea3bfc17c8249158e1ec486f820b041205fc0854c2b958e05d23d7c12b1d96027c0968e2b024e3bfc0a982f90492021439391670f5e1ef4104821b158e09ec33e8f17087a3c4c0bdc57702f52b1e1a18c090556423c15a4793994232740068095158e073c8d280350f252b1e006809500fa358c7508ca11dea32745638ecb1856008c0108f091c564694422c845027e1c2a615c08b0292010c8a98081086244b412591751e2d307e29f870a98372c4439380430002000c4234b1185f2092410191671622001c1054ac7801a01f46508ef51d4232745638c1b1dfe145e1aa8095234a00d411a851687c70f8c13d4c1b812a358c8d281391c56) (q (ReplayFast.packedGroup 6 0x2e408e41a78c8210ba0c2c5231f31060e03f86650b1a198a0b2c1f323b104fe05f828d0239044e23f85310aaa149a086c0b302660472085c1a903560a3c1544101823a04840608526815f00ec612407d8b2a2b22039c5cb0ba21aea038c5970d7500fe29f9040805b1504385402986ee0dd435d402784920be4198400d801a02bc041802700fa35bc04580851d9a378c65a8cb10059009e057800d004e022c04280291d3637340818eb507960f141e48ebf1d5e3aec34284250afe1182016d1a5006a04f40d34029815e009c042808b00e201cc041810b001a00a46ea802d007e15dc6f4403f83020be4105877f21e6456c3db8dc5211e0aac0eb8d04805b00b46f48355007e073c0ed82b91c0500fe6dc80a9005a37a41aa80210302309c3a38bf70faa049c3bb80cb05e20ce41558d050ee2437c38882070702086c6f8827503fe07cc701402d83ae0612014c0af004e022c01f808302160034014803303ae00b409f8c87036d00b601480af004e022c085818100e600b40868ed8805b0604832821b040e1dfc879915b1a0a0aac84782b50e6900a605780270216003401481d70116060403980830aee3894054802122ea040c7768ee50b6a42cc411877104361c441b191451dc100a605780270116042c0c0807100e600340148ed91c4a0be405488510eed00a6013810b03ae02bc013803f00e6042c0068185006a3354041802906d24692013c00d02ca02bc085800d0202044c0c180271a2e021c2bb8d56804f00b4013420388ee12a20c1c1130306300c5ee8033010606de21381a780521c2a09fc355027205d2014c2390051044e0c0807100e6044c1698d2f166a345c05480870eee355c17890a4822701d40398083022604fc8ba81031b361d3c6c7413f839e07648ed8d988227020c01583e5010601cc2bb81810e7245d4081813f0436081c411877f0f02456c8698d050556069c19c82f10746044a0d3c02b218904fe015873a8227395c2da8e4c82030404006810b030202bc03982d31afa04fc08982f9055e02c4847820b01ee1b6c165878105160a4c8ee88ab05c230220c1c08305ed04060858181001a02bc041807302020b4c0c14185830204320c1cd7d05a234ba080c1270202469450941018202073c093854d234a445468b413f830235f46a182f90ea5040609f8181021a040209fc113024e15347f48343027e18546f4413f8e6245c2089c1811afa043617c82af0e1e082a080ce3f02523b62057c0af001a042c08081831d46075c0868de3003e010c39390d7187639e42a48ecd0146044a086c10d1c62075c7518cb5196202548d28139027e3b3408980430046265c79341138292454c0408431225a093c8ba8f34821b075c1938ea304a602a401080430e4e1ca4101906b210a061406480cb05460a840d38de300aa08943c291230fde0bf4086811302aa11bc28e41a79d46075c65a8cb10a2e3b343be8c10830b049c09691a51bc5060e08080af1d46042c00682531e4209340a981d7055e1a7c73c81831e6607cc0c2824d03ae0abc0a982530152008402187270e52080c85b906b036e05fc0d38de3025a08a20d3c1d70042010c3949085015200d411a91a5034e049c14f80c883073c8412681d7055e1a7c73c815304a6060c0c2ce31030a378c00f80430e4e1ca410190b720d606dc003822304530154086810f05e63e8a111c853211d061612681d7055e08d48d29065024e3b341a4873302c6000c3b4915b036d060e12681d7055e054c65982530152008402187270e52080c85b87bd20d642140db81bb086206140c185a90446378c096810d021e015406582f308de08943c4869a844702540404107889e0ee2080c0af001a0b4c6b740af821600340578101020e088c6e681d704510ae605191d68453007c6378327048e06040218727216e459c682820b040e0c5c14287a88447075c04a810718da00fc11182290e4e010c0118021234a3abc4228e1a8453025412390b7184e42cc1aa8e9b029e020475e8451089a3b042da8eb484470254111872700860074011823500d610947574223848e2152083c1d7020e05241238181044608a46ea801f12fa010a156c44d077d08a6111810702aa091c1aa8c270e4e010c00f80591c01088e0838155007e1d6c02c8cf70a2d041e0eb81070146060412382ad040e086c42b803f00860074011801f004237c45fb8c291b7207fc70181f304f206ac340801907360886253870a83ff0f2c1e98df91bfe0dac2648fb0820f041c04a824710ae075c021801d0046008404a91a5046a049c0358543187e091c0ff80b10c96308a0ffc2470d3e232a083c355012a08840e791a6820302bc080800d0216041c75381d71b9a007c0218727216e1e4a083cea7020e075c0a68e9b03fe1c9c0218021234a04e470d41ff848e060485b91671a0a0cb410541079d4e041c74d81d7012a091c0c08349055e34143b8877520ee437c3b5872f040e058c021821b024e007403341079d4e091c0c081d7055e34143b8907721be1cbc1038043043600848328e1a8203003405180af0216075c057810b048e060400682b903fe054c1118de9003e010c3938729216e459c83590851a0a082c1558101020e423c02b870d1c7e10341b080cb09160e0c1cb8f528447054c66b8223048e0604129804f046a419471f80a90042) (ReplayFast.packedGroup 6 0x4b2663ccc5198d327e0aa8c9e98f314d463c4c898d7e32220b2c0a302c9389612491ba9c4310cc8c5455382b6154a6ffc5371bfd37ae2998dea9c37179c3df45778a6e15da678c5bf19e1385e313901a9c0700f41cc4e01880e101423c836d095d37fe08d852a9bd7046c6904de985260b2a6f2c67302ba094c1af47638e121d8a6f1c505205537763028c6c9baf17943744dd5871216620e4c18703912cd659a862e9ba31ae41674dcf851a0c2a6e6c1e520b906f60c081bc9b93269c18c8b269b8b0e345fb4cd986460c945014c2b99b230ac74e4d9b8a7212aa6c2c6cb0d8e2f8a6bec905071a24526bcc30f045640425c0c389170135d626690489adf1684414866e9aaf25741c6895e9a9f06240d54d438a62348623c85289a2f1aec4c38d118b22006a684c36b1f61341e46a88c105b2254267ec30f068133ee2e1810699f3063c1094515849a14523c1c1510f06301a67bc4490a4a158267ac6390b260fdc3164275813e05d40be827504fa32fe29e8cbe99e7061c0e64cf18d521a8435786b503da33ae0c881c699cf474408a404d81360132671c543028d338629f84ae99bf11bc2484735907a11bc39a484b909615ba608c127182133762bc870a85fb021c17e4cd9825e04a46e74cd782b248ca66ac5410c9504b6012812d0195333e288850f199b14fc23b84ae999708047c84cc9811a074c12087bd13961c9c0008042879b0f1c1e68d84998f331c7b683d31edd331e1e783d11f0133161e283cb07923dda123c247216533066ca83c11b1532fe31f870a997b1ad435484e08ca31b047d745e1849a19422eec5e10d52177265dc53f0c9532e665c8e99025a374a65cc12f0252372a65bccb71a42342c0958d1e996f32dc688812d1a9532de09781291a1d32d62c284bc996716142cc4cb18a6a1852657c4e702ba15b2656c6d30dd132ae36a86e88fd714dc385458b98fe162a25ec6cb0fd612f2026c1f700990bce0a682f299530864149830a994f17246114ca580fe199a650c1910389327e28c8114993b120464cc37b0d75325e1b6803b003506f612381bc992b14d41f881fe99271b047eb4c918286461c1144c8f889618941bd84048fe720643f948919122014c42f4c8d8dfa1c2a645c6c50dc5322623b8c878db61aea642c38b1907161c2cc4c81871217e42cc4c7f89ea17d41c58738891b1a54246859e98fb0c942094c7b82860504019806a98f30fe42174c778b32103c3edc7db101d104e02988330fb2104a63ac6db09b531ce3208065047931c601b806e905320144144c6f9d120abc73a46f182921bc2636c6d10dd131ae74382b31e0531a613c835e98cf1d1c3db4c658a061d0a631c38d0b3131861c6882f905e317e3f2849098bb0f847c64c5b86820d623cbc80d0f2d316629c84ff0c95315e2c3859a98ab0f8428e4c5388de124a30fc58704020f8430f47e78f361f9a628c5bb0d751eae41987210cd90c0610083010c3a20643d54c4f906620342cc47258dee0c5c3924c4d989a0ba2338c8330e4219c261ac6f70e4930c661a8c311c4204b46e84c35986a3a5a626c7a50e5d312e169835e98931f942494c439d523b6c0958dea988311fc29647238e46124a61fc747092130f6371883d1873202438f868f0b3530d670b812f1b9130c6094812b1b6530ae0968dd6985307942d94c27830e07940e349d38712274a392c2010e4906560ca81970d75309635d8197061d308e0c381e9038d308621b911e9837101420585350f0d08b604a822d00d53046183811c9817027c0404c05889e0ef2601c22b03120842600c01711963e5406f41d183a235e40eb8efa83a3077c0e881dd1ad115de23f8576872f14f427f8477072d2fde2c3859e966b18d431c8402962314641f34ac98072038a537c5d50399284e0a89240932f029c0558da892fb00f400d48cb8b1e1b6435d485780fe198a42ac44d07791dde223877686730c1c1084131864a014c20983390261214e11c8851812a01aa423c33705260c22422c54300ca051a411c05906bd1f56537832114391f161588e708f7f16142cd47b788da13a424947b59012166a3d7c6ff0b0a452a3d4c5390e151e4e29c84a88f0f11fc29440e581660472070c0e5001e03823c2c47909511dfe282873a8efb18dc385477786e60ee23b1c4a90d5640aa3adc805102d0e7e01d8398872b0e54009839e8ea720cc39086728e9f025c03547478fca20d23a1c6d320551cee299847909551ce63ef88090b321a5424847358fbe1242398c479095d1ca637c870a8e230a34154470f8db61392386c6db05991a7e13786868d3711dc25642278f0e089a325c47709551856360870a8ba305c41ad45cb8a6a0fe429345a98a6e15da2c5c7fd0ad515de08d85288a9b1fc43f084928a9309bc1af452381ae12ba28bc4790a4d11c634e870a884f05bc04044258c421c2a1f2c26b06bd0f8e106862e87571f643f942b584ca0d62111c223056a0acc77f43a988860e9622f80808747161c30f439781b212aa1c1c46f0a410e06183834086731f643b14335a1a244b2198c09301010cbe80c8080865b14d429642fd82c60eac02a42fb85f20cd20bdc0a102f50bde0508ce485eb12ec4208ff701e10bce121834b065d0b462c6862c8543090c1a591950e260cba114c53d028d088e15a8e8283ff156c23f8526836f)))) (q (q (ReplayFast.packedGroup 6 0x455e42791558fc22bc28a8c0ff20212bc65788492a29f031481b514b851a40428a4c4ef1215451e5b4831d14952d5e5b0831d148128de5ab831d146d2bc606282a895cf038c89e49df95e20b5c4ef49d995ce0b5c4ec51458e3e209c6f2884aa28344f4872c03702892d2e8728b4aa27f0cfc185501784b219ba412c81310492c160c385de94f30b645824a5d8de62fa238cc44908090a261c39016850f297453c40c989260a24143871901911f6623783e109ea1f6289ec141028a024c0354de9908e33e47df8117066e37a416486db01ed433e2378f9c94f71bcc8674a2b945629ec18e8a02a2772a944ff9056a273401c26d4e479c8e1b8a89bd08f1f853cae27d84f91519398e1718f2a975f24ec27a8916972b11242b14b89971213d47314b89971213e45d74b89971213cc5ca4baf89d62eba89ac6c922571b145815127866e449607b82c8a2430a3488fc0d90551446e5558547154144661f78466a21f29f418e8a0493ff27fc18e8a76a217442c45b4a0194020c7453c510b89e222ca884c50f0951440e08b909ea1ff13cc48e429985320a6c00d50fb91860b5c43c4ad18d921b1c56850f7a1f643da87ed007242543ee1a1909d05aa234a87bd09d11e943d68f7842ea1e30df400d4f8d8dea21243f78f8d07c22422877c31b064228b2876c44508cd43ae23b8501095143a62ef85db21cf113c1db50e585aa2b9a871c2d915f9436616c8afea15b0a4c8564fe3866e211c36d8fe2a19f1bd45e44bfb8c0a2fea866c3211fe1415e37a9056a18f1b647fb50c5866e0d6a861c6c9161141ce8398b5ca17b0c8445150bb86360c8451350b98c7a1d32349c693054942d631f8c8c8d2f1e5434b82a4a1670c845284969864225a2856cfe3061128ae18d83211455429636c85910d750c3619f830ca1431b5c28750978d6a1aac84b4137826e12ba84fc213061d427617182d91185426e2fc84fb0b3642667d286e2a12f070c2f150958d7e18f429f8c8ca10b1e5440282a5210a167a1cfc53308f20e7a849c84f211b2014845c38917ed422636b86ba873f12a439d836d073d42161bf80c5095d41f6299847920f300f401c84ae9cd339a454b507385aa2bda838c38b20df321462fcc5f101d41b61908834a0c70e2c61f506189ea0e2c24850598dfa3eba821c43f2085415e2378c3ea0a70e3439c4fbd866e07047de505185b2282a826c3211e7d1f661c687d90fc612427fec3211ff9412618e8834a08f0b9c4e1504388b2101a752c6f31d4a213a820c09300cd40be36986baa04f10fc20343a383f60e8a5a2cb45101d406e1498847066e1b5467c82caa02b1b54165500b85b22822804c337200b09bc1ac4fff8db20b3a7fec5f91e7d3fde42383371fc53c0e02e8f028d331a641524ff3a0420d7a7f6c6d51fa93fa613880809f9b1b647e64fe399f237a27f0c84f100a2d3e2fc8c848fb72bac16a8b4e882310443ed859e9fb720146eb859a9f8b3f144274c9986f232627eac6070dd13f3630086e89f971af46464fc5900a37127dfc293066e0c2a7dec6d91bd13c860628b44844f014c1134b53806a01a2576ca9515da2d4a52bcf2114ad1e5e3cb82a49f5725247d4cb691f470b8c55c4b458fca12621bdc37b0b2d2b865a282d515c12b3616c8acc94ab29c416e8a549f43144463a4f9985c62d1a760c2d916111e663cc879b0fca1c04348849697a718047604bad97a613d45d64bd389d22f4a3ecc7d9081d3e461c687478e8e12627c5c38d20293dbe2368f49871a30fa7a3c6d70bb13d161b9844708093d0608d85290d463232576c2d515d9269627689a49e7f1bcc2c391329e7714fc20a843f095211ec23c840a9e6b1b442f14cb5850611cc65a4f338dae178a798c6c70d922bd230bc4a909560db430b45238a7e0e4c2914f2f821a1602648c17119213cae17289d093ef0b844fb4f27802606b2790c2e305b22b3a78ec2e311ed3c5e1718b6095a70b645694f1588da202a789c48100353c3e24c848d092129ce40a882494af29cc16e8a569e130b7452c4f0381c6051277fc0170026038a77dc68b0dc53be623380a1028529ae18a8323132125d653589749deb0b6457b4eed892e3bae3f2880e9dd31ad435484da8bff17fc37146998d32124a772cf8d204e1eda770c0a108cd297616e8a5c9db3112c3314ed3904e19b2766c38b0b413b2e051827c9d831b442ec4ebf8dd21bbc36985089d7b031c4384ebb80360a6c75ac4830d750e0e2378383204e1242757c0b1059d1c3e24180f30e1d3aa61c5873910793a9e01e839a9d4b20146424ea38c8e2e6a2dbc3a70b6d3a861c590169d3b0edc2f14ad785c62b5a74dcb6705aa2c1a40bc80b102d262618a832313113a66275891c935f031c4d74e9791d20e9c4774e8782c2212a535c3150646262a4bbc977063229aa3adc75b0b353a0e1c58bf69cfb20f43714e7985b20b9443a4e758bea32125c5c4ef171539c613583589cdf0b645754e6985b2231a731c91709e2242a72bc31506462612534ca6911592b5e16c8ad69c8f1b245304a6985ba29824baca69063225d271fc6f3157138de27b88be992314f4648472b83461caa013c153004d2c060588b009c630224881478381161e0a32ec1d70cb90c0618b83009c57023c85d42f582b20bd217dc24905f51e2e120878a825b027442640a98152) (ReplayFast.packedGroup 6 0xe3e569838f1fc62bc4569838f13aa438c62e4af18e362b4c1c789d5116920ee2c3909a871f032441d8c5d071e1c6c62e8ad3019220ec45a8bc917561b1c51e82d90bd22bf48638bc295a72bc45848ad30e3631745c182e308ee1b6c35f8c2502362d825c1c4770db61afc612811b11692c265788c5d0e361edc78b88b48f6f1edc08d847f0aee14dc84f852d0ab6004400c84051e060202578c0c910762bc478b8c5c95e31c6c064883b15552b4e62e871b15a62ae608d913e93ab046c6e2909e907711e48cd471ba23e03221c7c4f112350e160cd81a30035032662e8af1123227548c48bfd157229ec27b81270b0e27d42fc904d15562984723846f0d9220f441d906f0e361f7c1c2838f01912ae658482d9157127d68288a0493ab24645788c5d22ca252c65784f713aa28f436488d493ab1b0427b85f30bf624cc1c189d520220aa40998549129d27564ea8a3913e92bc662e80e3231229ec48c8af11e2a3f847d54b5785c62aaa534d09d14d12bc648c8b5709ee29ec42787e115e224ca5abd14712322d5c23784f70bf22e0a78ad0ef221d3c261718a969b8b046c00c85370aee11fc2ad852d010240642024caf851a2ff63db8bfc98cf0e345a28dc498bb038c4a84bff8902232a5fec847066e33e485686db224d2ee618e85f31e7d2b4e56982e31e112b4e5698a749707315c5aed161101d2d0e2379154843b3cfc10e88271012315a566c5fb147929ce367882e948f0c84566884915ad28f63718fa518ad28e631e9058881f3bac5fb43ab8756103a4f8cc5f1b8921263798fc49017140437640e381c624f23dbc015220513a638d880718ad0cbe405884e844b018c67140e381c629ec27482251296161c3698fdb109d038e071832f09d31edc11280e320362124274854114f6252c2c3884f147a27c42398a3893e327c457a4a3d95fa27c61408fdb0d564212274d01b14f627c45e48bb9173e151c27449f1909e161c51e89f089d31c7c3fe84e90ad528f648c846f124e28e646a880b85021b3c40549f197562bf45c882810d9e3c52424c7b7053e089407186fd023614dc8cd86ab0d7211e4243909f10921e248b4484982361af429b8c8d0c86406404083f11bfe15144248be70b162e7a424c6f3053e459c657902a8f6f1edc460481781fe05023dbc225051a452c154811b018a036453d87b71756319c5c8458b89ea162a1d1c7cd101d0896071822513e2205c42486cd07461b4c0c986e9152e1794237917e93e3038c112832f90921b4c80d86bd023614dc2bb847f0ab614b4612829b01ea0cbc3698f45080a1384009850115cd2126369828d22960aa43748133103f05941af4225844a1edc4608817864222a23dbc28d22960aa407f80c501b2249c5ff87f10fc21edc48c47ef89d23e2a3c4c54321711bfe553832114790e8e52083211555089649980e3023614dc8cd914b08d61ad435c8479061e427c8b48cf903f6046c8a5853720361bf480c90b901020fc46ff8fe7089a3cd41d182250d9b42f455c43a3957a0c8452742258b0e1bfc1128321148e282c36686470502205c1864225940a2acc2f38647043a29cc18640e39686038c53d881f233e2ff411283a321f620cc40687890fde2ae45f382d516120e247f685a10bfa27c23f7cb43103e467c5fe80e3044a0e8c87d8a7b10662034845878997062fdc5ae838b16ed0e8e071881f233e2ff45a1822516d229f48778b5d07462d52112cfad121229ec87d88490fde08945258c5d1471089653d8833101a21243f787010f12422c55c8be717722ffc16a80ff16120a4c7f6830f13e207ec12a8224a1f70c6c88750939bae41325aec6d30a82140487586ed06fe424a5a1cbfd103e038c5ae8b42a12717948cc4b5d94f62f245208b7f063a424a5a1ca7b14ea2d0c5ae8a230642424a867c1e90dd13eb65a38b5b16c22da453e84730a8e43bc7d64bfd903e038c47b90fb17fa29ec49988a91212252c8678918a1f7038c454828d14f60c748a890fa903f150c37e90b9233e253a3adc31d1066203473a421d8b0e19bc10e875b061919c618e87010f12207c30c8670a33f22a407188f714f60c748cec71f104e17d47c94d6f8bea35ba8cbc80917ed43ee42487ef12662ffc493461da1f60b541708874861b161c30e40e38d7a046c29b830d232e1b4c2bb847f0ab614b46128405051a0a6c009836d227a43ac0715197a3361ae48c4430d82361af48cb86d308fe3094149830c984b1bf4612909ea32f046c8cb86b92021466e29b811b0b522e565ca852ca3331bcc7f78c82a32f046c19685a907e2158a8c9c41f028520a64148672a31f0e2c82b4ed38bea31fc769518d871617d4237906ea3170b54463518982364042578c46f15e1461e24b8eeb190546162f587be90330f8420747d988da41ba1d1c3a314ee13d41c590bb20ad0e8e3ec88e487070f841c68cdf07061f8c07f881907460c3a8c0c987073145fe27a907096972d2c54544898dfa427c1878015091145e601483be891300642448194a2e30e348b7ccdf22db3bac2d04a378de60e346e2880f101a1f94419849108da28da8b5c4df09c211342b051698022005457351678282050c01980e2a2cb046c8a550498de64122867c28d063a21243f79151219d458e16f88c2a2c31f94578467184b20c74338515f8892101a8acc4810d75)) (q (ReplayFast.packedGroup 6 0x28e42c386f31066203464088f88dc31b8416e82e314b51e5e77a8aa48dc32b5c53b44e9870623920b2c0e302ca103c071816509d23c247d185a905c628122d4c31d0be63a92274cb69145a17cc8268a7c881f103c5b644118db2176a207c2e315790596071918902ca24621aec46f22ad05960b2835d114a05941ae8a7b063a213c5a1892e86bb252c5dc88a882cb23cc5b4918d16c1038e06481650d7209fc352828d05260d742748a39081e05c40718577157e104458382d70a9227ba208c171149e2bec16b854913c9038e06481710a7a28cc5ce8b75152a161c2bb8b8f07c20e243cb8411018a038a2bbc1710b52155c7f9440f8d4a28e4149828d145615d457685771d36103c4248b7c8aef28ac2bb440f881e0e3457044e982ca0d742744577950a212455b44e9851a03242748577174a1b843ed8a4913b22f1a3edc0c90aee2a22370cab71576463455442618a7a0982274c293051a09fc2748ba514ba28ec5248bb7064211b41c58c5c8a43046c8c9852c89d32a5455b8abb153e297c37985870fe1124614990f686bb032463284e9019214f437e874d0c860a3414d86a5092205c48b383050f620d72248c4e9019214f437e874d0c86124414986ad0dd2181c30e449189d2032429e86fd0e9a190c149828d053609fc71f852102e215248b3811b0922275c45d846f0b0e1b82290c28d09d238fc2908a83153a2a444ff8f6e8a4313a42ba828d1c7e0a4c13f85870a4227c423786e1950e2a84530838d14e515d6146829b0d72032429e811b0b5214b42ab840500262b9a290c28d152d13a60648c6501920a6c29084e905260a342ba883b0dc229ec839846f148115d63ed8a9089d3032414d84e90a4305c4290830506b513a635280c914720a4c146827f09d215d44648a0113aa28fc51149d58d5a424a464c9d511920b544754a3f8636463a500c46f071619c4500905693ab161c3798a99154e29643f8c46d0d9e420c73a44e98d4a28e4149828d0dc213a22dbc6470b6d13a65a588b123161bcc5a48b51159e11cc2fa84e88dc303242bac53d0dfa1d3435686b9023616a4296841f028615d4815416582ca1fc44a489d5149e275437081650fe203242bb853d0dfa28fc1d2c457074928fe3218615147e2df45548321109127560b287f1122d15de2aa85768dc305943f886e113aa292c5458b9d14922f1c4ec8ab695171b844ea8ba515132f34527c38b081d292e37089d50d8228e45258b9d178e2f942fa838b22dd292e3708ba5019227545e6846f0a7a1bf430a81710852338c06284930fc6203474146e18dc2245c5258a4916ce279c5e34a4b8dc2245c525863d0dfa19445e68a2b231d103e2078cde94971b845258916949b0e2c6b74a4b949628fc8c68a4c94972974525831d179a11bc8314a4b96be46345b54a23944646345144a41871644ec85d8c3e8fe33194064416582ca1fc2116c0c902e214f484f830f02860044116835e93bf032429e811b22d2427a4ecc321231d275e4eb89db15220b5c57549d793b2275c54482d715c927662398a9715de27742fe84e98d9e13a2248c9d90922278c57b82d71549124624889df153112461c5846d081e12424ecc9d9151528de3d8835e8fe31fc44a549f193e22e1c51b8b7893e327c45bf47f1a022046c52087f1171a0e0c5bd47f1a02203fc23987f1070624223f8cb771f3a42343f84a4196fe2eac4f8cb91071a11b44f841658192059422c894914772ef45d28beb091311b4338432f8c7a032429e811b1e8240742ab808082cb252c064832f091214f437e90b902c91d6e22985648a4303240b8853d2296459a274c587050213a20b2c16508de290436886710eb505960648ba30a421b440b24489865e12245cf8b6913ce292a3adcd1117c1122637e80c90a7a42e419784890eb628ea520c38b1bae41ba51dcb6d149e279e18e918e8eb746342444671871617d483744898dfa032429e90b9174612243688521946a08745cd44898a261af424480ff0dea28d45aa8b8d209211cc3fa86710a410cbe37e80c90a7a42e43ad8dff065e1b445e48b9113ce2ea45e0846d1a21279e4f38a40865f29ec80d832f125905960b8835f02ca1ba237fc07f0ac90cbe44e85871722279c57c8ba908da28ec37f832f154d28ee15486e9018a17941c5918693cf08745d58bc308da37744f385f7209a315c5ae8aaa8eb71bf4064853d217239bc6ff8a7b16c21d6c5d38a3b08da0c74831475b94820c743ad8ba91d8311b48314e6f972237fe064811b203a02041f885571bfd391e8418e1a9a230e2c2f5906e98bb20cc4068c3f17ee2e7210ec5e70c8e08725fec45b08a6020255cc54109551fce3f98f9c8f6f062481846e18dfa046c23f8ab90f6e427c18786db0d820652071c04f028d03265fe8c5d01c6032414990d881c703243708d1101c60a4c76040e38dc2038c4a44dc59cde2a42688c0c90dc220ee14688ba8f2f0c843cb8bf68dc32ff462e80c90526414482686e1107530968af90fc97fb032414688c097071b5c35d8b098b1e3442578d0a500352b4e08d830a93c30e4425740c9819224f238dc03d07320e3e00c81aa8193252c38d80e301920e3c7f18d06871f2b4c78e8c5c81930324569838f18ba3c74454832105b241342f485fb0be62bc457a8bb51f7a2782578cf8d212a253a569c71b1181) (q (ReplayFast.packedGroup 6 0x2d1a54fc637153d225e032889696bf18e463c4ab78a622ada08cc53702311e16299878496bb02c407b4b5780323002150c14d05411ee611587b896971dd43968043000606e25a4c26901012d1e28186ec9687028c1af4b2b85220aa258dc8b105ca21f252accc71b1229546cf4b0781e6138452cca5909bd2bf64fb8a2e95f70ed432c8f4695f31aac35680c2812302440354af79fba051a576c1710a91275e4eb8f3d06a23b6a570c53715c12bae853803095cf1adc35482cc8ba7174c35d4ae582e208a2570c1ff01012b7e21f846295bb1b642ef4ad982da0d7a4fcc26f13f205b42a44ad7828e050c0598ac894a7294c00d4a5794ae2dba567c48106f92a8e36d9158905f361441748eb951a337c55148ad91d622b47319046959b458c43c48cb8516232a55bc5550f0d2ad684380ca8dd72b64375877a95571bdc3798b3a954f1bd437b8b2a954b0ee42b084e4953f19543174a9d8dae3ad254cc125028520ee22185628233046441d4a9188fe321a545ca790e152a261898a1c8dd74204375821f15892a0e0c4821694fb02e407a4a79a36e050a53bc36d003529d653a88c0940b0c5c18a8a0494eb0b9444642078c32081a539cfd1006129c61bc840294c312bc52fc6b90551296e07b82ce915b398c4564a59889a0ee251bca3714a1295e59f83291615276e173888c8f9f1f3c16449c985ba272239ac9db0e6929561e18d9094a714dc243811914a61c6638c852c94a714dc2948a4f8232006a3f5c6fb0fd527e64fc868694970c5c18e8b1a948f1b644fb86ba94830dac5004a3f89f643fa51cc2cf017a1aea51bcbe904022cfa517c6db1d6928ae10886329447033c00d4a01851e0a4400d49f7852a27da265c4cb13ff130435d49fd8bf62eba4fcc44508c527de14b801a93eb110c23149f19a9212ec6ca435d86ba23d24f2c6db09060a5c35d49e38a823e5400d80d10955277e2d48bae93b72d1c1c38b548f2f23dc3cb895093b344d4371473596de2d945aa8b610e6a40fa4ebc34706923b524eac32911c5271e27a9148921724cc47ec547124d23ae45f89f711e921ce47a861d91a60b6c44541df85ba0b9c43a41d98c3a07460e881e303be07646ae461d8c3a21ca474c6d51139232629e874c816b02d405b86ba913b0a5c16548978a86069a443c5370a4d212653082df1385009e0c080269077121c294482f8d8a2ed2394c63b0e511fc648c84eb124d1f6e47384eb11d10d761ae84ed11d11e5e17188c08eb713cc5ad46e19e122d52366c5f517d50b6616c89128bf713e444c45a989f224622bbc4f309f2242a1c1c4f909e628ba1aec4f316910b66275892084c3245c2758924809303241ae8171218a012413080e391820b6446a404986ba1bf4064853d00921afc38580e30c8605c451b40e381920e0c37e80c90a7a1afc3858171084610a4254814308f211dc071457581ea13821aec5751e3a0d722bac26111810d761ae8521874a0322274c53d0e150d761ae895081c71d6c0714491826644fa1aec49106ba124481a80c90a7a1bf43a68643009213a421190ea89d30324024853d0dfa1d342488643227e038c08d875a8923032402483838a0a2542071c53d01c604cc2c0435d8d5a40aa197c36b07750a1e8be81f884c34484024422d8bd62f7a071c423096101260248de900920984197822d050e038c6e2879707161b3482b422d819208b435c8576865f01241308287019205c407186c1195e152451c9165065e0d742488adf0706271a248c2df110d0e0e2fd917086bb2bdc16f89e2865f32bc06481710a922bac16f89da84c301246f4828701c609841ae832f1b890d7653c8ab4865f430c2f98ea90dc5098614380c90092038c29e86fd0d8218543218dff2186244c496846f04c2031424987e510861b8c2f9894684c305c429e8261028d0a1e064804901c60a1c35c827f0d4a0a34149832f0aee0e0c4fa8a3909220d7419082d910922b8a1aec46f0b0e1bcc530835d150d124645a832105b2212456e4383851a0a4c734432f8dfa032429e8049050e1a943858293051a1ae40b880e30c86148473489f5065e3ff41c142878092038c1438de9045a39a441d832e870711bc3388abc865f2bf416c8aaa845b046c6ff822c850f032402480e3195e4624143832f0d8228e4248838315c605c42a486c114721b24566887a89232bf40b885490d922b34440432f819232bc57781710a921b24566887c850f032429e86fd0c2a190c0b2cbfd019101260718049051a0a4c37081650b0e1bcc0248293051a1a9413f80e3050e28e4197849105c61bcc2c3849114aa0e3427489fd13f211bc364882e89d30c7442444918922291c805449194ea294c538846f06bb1b24630432f8d4a28e42ba428782ca0124149828d01c60cbc1718a0505c616a4143432f80920a3407186df092229f20b2c0e300920a341498a568093038c02489131f52228c5b4831d231229ec1ae892c8093059407187db0fe213a419780491e2a463a024c6df00911fc63f887db13ce1fc407181650fb613a419784e916ad20ee237838b0bf241ba3f8c1650fb613a41978b610706239422c80c889d31b0451c84e923121fc444e8383112d1fc6379831d06ba0c7442488fc89d346243608a3909d223aa3edc16501c61f6c5aa8f0901c50cbe19789de8fb7239c44c831d0d82) (ReplayFast.packedGroup 6 0x153428e4e23817e04725adcaef164a0ca45aa4b27964e2bd41948b5a985711dc84440ab985602aa70fc6411f5d387635686b70bb138660e081f899731b5437640a9997202a270ac5630a6214b26adcd5b0c3235aa709c47709fe1382708c841245e327a707c63f0e990cb600b8485023a0cb2641d09919050fc61f885570a4d38362f18bf30c592a165428a949bff3e942ce4dc58bc618226a1cfa51c352a161c68a849a67178c3064d31a3f2098a697c6850c2134a608d8fbe9a4f13e4458441b85ca220a04bc41b012e10fc2324d2582e21602691c20d108d347e27d890e9a3b420c2cc4c559742179c5cc490b921624f2107c20d041e06aa607c53f17812db6323866c805b1afc0164b4f8bc6328415d86ba95fb130c5f94a9f8d7e0b3c51c8c8901ed284e39c8e7c93e7004460749ad95fa006a414c1dd0fef20a42d045b78bde16da3c1c15102920554735476782a2052469d474b8e12050a048c6bf0df62db2015c02b012109de01a874e845f08bc13b4715969e13e484c454f98b214e427f83df807612a21eec47318a90f1e2288662865709c40e381fd8b1a2a7a0c2c0b3016e14a20b5c541095d059e32a82d082030abc080411190c621bc16e885e820309340dd40cd88820ef2065c6070ddd02b60508580815302a46db40ab9b7638740958e268153388c0958e18814f17f42fa89f280af1afc3d4405583a62d2a012c15d004a371402a8539094a160422186bf1c7d015637d8fb300a20d7a027c307020100960438dc50a9e013c5728055004a122c2b38343014e015c0ae8c5902d61da43a580cb0152029405585731a1203dc1a1808702d61d943fb8d471a7235040a78439023e144c2a840ab8a7216040c28d251a71015e24585670686021c02a80a7004a05746e2804f15ca31642a7816b0ed2454c3a5804301520334172886f0a0a40d40c28d0901f637fa02ac15d009e2b9429c86bf00aa061424d85731cdd015662c8d09010e37140278ae50a9e0d0c2b38d1f0292059c3b487670eca42c483580ad1a5a007c02b80550156350c7288fb3244e3932055c21b081a052429c857308863494255873b1c1a29c450980ab1c9a21a417883df07ba1c543de817f03fa084471740ad8686021c2a785671b8a316468f814902ce1d9c8358c9b2162013c572832b064e0f1c05685731a4a3472056cd431a663ecc21c8d2f06ce14641f6810f02220004056872500a90f1e1a180870a9e159c29c8dc518b2057468f814902ce1d9c83590b10ed243cc0278ae5003e01541e385811a8614147d987831cea384c9138e0e8f070f2c1e48a1301561e0c37b831710621b3c81e886e878f31642b984430e761592195c343010e153c2b38dc518b2347c0a481670ece42c43b2804f15ca26b41e38d230ae61cec7d98d1d079239047298e110866284c3c1832b0f7934766988d1d0972219a1e3cd290156043c2898fb31a4e15cc7058d31078e34d2705c3c90796396a694cd1d079638524d6c54f1b8a316468f804f15ca34946a18d231f6626b4693cd27079634cc28c8d2e9a4f397428c8e549a4b316429c8573095611f407b4d238686021c2a785670292059c3b3906b0ed2454c6e28d231c1634ca691c343010e05240b3876508721ef470f8d290486093412882491a4e348c69b8d25031e07b42e281c69c3f0d0c043814902ce1d9c835876922a6382e00f8055043605741ab80a30d0a09e40e790c89a3f34240278ae51a3e38641e48e1d0ae6387c73a8e0b0976219a2a7c15d024e04ac0978e6118b234242a78e69030a38741e48e189cd3153c7308c591a1204ac09783430a72159c35f8505093615cc7398e191c3e053c73a8e0b097639a273ac0f7001e005c5fe83989ce7049c737ce6f0a4e10541b68e029cdf048408f8c8d001e005c21183989cd3007c0438169124a1da48a990f300860b7c077454f9cc23164684815d010e3714093812b025e0d0c2b38d2d1a3e357468e814b030a15cc6998439097605a43b4876521e61fdc075854f014a144c08f41858a720612732c21f047e097a731c1950421398629c815d094a160409386bf1b8a04ac3b784431c7f37a41af41858b0206142554dff9a7239941e48e608edf42443b74de98e16108c3d880a308c9375e0078dd6956b0b041ab40a7814e2ad26ebc01707310a7600c8017053937160ae90db01360d7a55ac14b025e009455a8168853b0a744c34d95847e098a6c2cef30c323c126b7c18f0389357605c80f69a43111c1b983be9a2306a42d98ce3851600e41544cb1801641d20b0c8f7127a05844384caf887a15aa643c43d0ca531e61fc832c98c302c407c4c5d8aae10fc2934c1f807a06ba600c28d0d752f962c783b30bbd2f862f98bdf987a1a2c34491329793036481b4bc78df614dc3a64bc38d721ab426f48cb8d82232a5e0c6f90c721d322ffc5f3071613e42d08fa50bfd2ee60e082c88bb716342ed4bb7887e195c3164bb58802149a17fd12305fd2ea637d8cb097373fac89c4b8f807a29da26dc2f70882136a5c3c0a12145085604e8ce4832f085410881970c592dfe314866296fb14cc6904b7b8c7a307a39ec085003e1cf25bcc35503f12db6299870a96d70ac41578e7296d3031c24c4b678d6e1aa416747238e461b8a5b0c63f04d61a1a1f1c63b07c50bee0a982fa8f170acc3c54b478da6)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x3c00a8c1718261aec2c681ef1b5e060417c82751c4a086c17d920d039e06aa17dc0bb0172005c21e843b1b7a36dc8068fb084eb026c052878121be434c8548115087610dc2898db7200e36e20f7c30b043106f60de877523ba0bea022c0b91b5202f405d809b182e304c0f782ab058e0b0435d8db302a617346db85530382174c2c68dc11c22432c21d8daf05f201148ca871318120d0c1a383491b6209d46d54045a19636bc00780830102011421f8d0b1b723b5430c89cc8aa717346db81ef01e602e46d480bd0aa6020c040843f088636e42978dbd0a32340c5d54553817236a40f782ab058236cc2e68db7002a071c2a98dc101e645dc2228dab01020d240518ab51d2d154e0e781530136005421d91950e7e1c4c38e90d30ff2154c04080a1014636ac6d88e2b06920bcc10d8c0905e208446d745538876054c04d80a5182a10fc2218db91b7a146408785530666154425a8c6a8b9b02e46d481ef017602f460b8c13058e1aec07980170b9e34841df8db9089a36f42978519126507be05e80bb002a305c60981cd03de36dc117c5cf0bae1aea0f7c0bd017600540e681c5017236a404d81ee840f055473a41ef9826305c2e981ef045e342a0f7cdc108760e840e7910d040e07bc6d58db11b7e05241a8808f232a1c747da422f879607a46df418f82922a4204dc64d0136370400a8ef5045e073432d80810b8a36fc0c78db7049302747d2422f813637040c78db70c9a3bd40528c1718260aac14b822f0b46173432d85d3145e02f42438da70aca36f417a8db90c523e8c6d7422f831e36dc77a8015038e08bc0f38d0a845f308c78e409b831e36dc3268ef5002a1914128824b048a36cc6d78db10136198411781c703d707ac124422f85a2070431b863b045e0cdc10846619b6e07340e28207049307b478e8d0a813709146d88ef5002a026c326824b1b5e18ac1228db104a236cc322818f1b6e3bd460b8c13052e0b0c35d8487184e1764124804d1a1509261e28fb31b69063e77a8661052e09246d982c1174e063c6e0824b048a36bc6018db0831f369c00b85d51f5a120c0c780c284930a5c3268ef5002e305c6098251049237046d785d50c4e28bc7d64ba78cc23bd41608297002e3e8c2208daf060e030c24183b68cc33bd400a8a6f1b820914628464d9dea00543308dc1048a36c4326809b838a07b404d8dbe8ebb36f464f8db88c9b3bd43308dc1049636bc86582511b660c1c6d48017001e0a6417880a505560b046d380c3090e19346db8d75200e36f46dc8c9f0eba43cc603464d802e003c77a86611b82092c6d790cb053209446d983070582030c243864d23de36e2326c017001e3bd43308dc1049636bc865829904a236cc18382c10186120c2438da7055636a41228db1014a193402c8dbc8c9b146425d82f50c9a2e9a330c4450cc1384614b80b905820c2a330cef5002a020470882191b5e08fc6d881b11a163ad43304fc59f8a36fa330c66104e2071a708cef5002e003c60b8c130532384433385d38b9a174a708c01705e23bd405280bd090e03042418da7081636a46dc86670b4617546db8e11208f15946de4f179e2e121c2b24ef59b5a093e1278dc1088a3bd260dc44b0c4a306a818c43b203b040c6db4f038296029400089971e061cca103c1f703d617720bfcdaf02fe092c103501b813a0202805c1890456084a800c5a30cc933ee21c8db7087a10d46e08db906e633ea7fec67d08cd06560ca82189fe7023c0468dab221a342a7dac2451f693f8e6da8fc11b6d3f861de8db69fbb10ec6e04fdb8a7212ba57ec43b087a10dc6db8dbd15fa36e27e2c3cb1b6d3ed633582629f5f05746d98dcd1b620d5c1a582b111853eb622783be9f57028c6d8409b820636dc04d8fa58796342a7d1c23f049636c46e08f9d814645d204dc09b03d644127ccc2b11b4d3e3600980469f170d1c199414d829605347a0cda7058236ca75ac5d51e813a1e07a8da6865712cc25d8e86831f305c6098015017e063c35d8a2f0dae07320c7c0a5002e00542598c17182617340e381cd039e0aac0c78daf01da1d5c38e81070e1e3f9c28d8ca5010619a41958db11d6a2a460508daa831f0aec0c783070432189c5488a2f02493d1e86b8f4705560b047b7c0ef1b4d3d1e7cd8f8f1e8336dc2e28f1d879636fa78bc6291e2b38542b24007800e06e2784c3c90ae636ea782c2f11e07049c08e4ef5848244bc6d84ef3888a15cc2b14ed583ba078c6d88cf11b7d25f64c3897c9d7b305c6098043003a061c011801b130e36d275ac3511b293a6e1a881689d0f03f46d34215887208546de4e75888636f2739c3c31b6939be3a29075040a002c1f64e6b829e052c6de8da7088615cc26285629cd307540e98dbf0096342a730d0010375397620a8db48f171e2c6d34e5581f603d4262800f1b760f24729cfb51a15347e3358c51820636c261ac5b506c610ec1d64b65a23a13922e0c5c118a1016e02d8146966f13e468f4b03a06e287601c80de94170c5c1428c3489a72d9459b8329160513365168a0b065228720c8c4cd09a606424eac8d513aa23da728c08b02c5389e71389189c9b136435d4e4193ee1c3271fc5d5180922be4838f99115d31ae18f8e868bb719542ed4b6b96d631aa717c57d12cd389e75e88c08a9b1adc3138cfc88270e24209451d88de) (ReplayFast.packedGroup 6 0x121c08a864f00e6184c80385650eb9030605f80c1045d054e01382b31b4d04260138da7056602ea075c0eb1a1610c480d40eb81d603c405d82ab002a04220a4c1d71b5904260e781c51b5a076c0e98dbf1b62170c8188dc081d701d403c843101e2168c0138da70136029400b83b7096603ac7fa8b4b1b5a17542e480fb9b8236fc022cafd008903c605d82ab004e369c00a81cd01db0acc6d640bb888202ea05ec0a50136437205dc00f1ca6040c6d88017076e120c25983b9004e369c05280bb098636f40ac80f11fea3fcc2d180271b4e026c60b8c1300aa36b411785d5017e37046d4843d194502ee0818db11fe6005c1dc85a3076e026c6dd80bb1fea01546d685c907a636fa05dc0271b4e029425980ec8173009c7cc408f845e0ee2039c44d088e36f428c8db8808b0f4c6dd4027811e020454880731b820bec05c8da90292023c0a98db7002e492c0228dad017236a404d808f0102020c8ca87fb0e7e434c0a98db7021236e40398dc101f6009c6d980bd0176029400b8c1718262f1490682ab1b5e0d0417881150a26102c309862b0c9e1aec68f84d91b7e171c1df4153821236e40398dc101f6023c0408083008a36b405c8da9017a026c00b85b5087602846d58149232a07543fd85150c26194a084c0731b8210dc04780810106009c6d980b91b5202ec04d80a5021236dc0a980f3201a0d046de82f102aa42ac64f4153821236dc0398dc1086e0f6c07d808f0102020c0138db3008a36b405c8da9017a026c0528017077e168c0de8f151b7904260398dc1008a36b42da818e80e703ec04780810106009c6d980451b5a02e46d480bd0176026c00b8c17182607bc30982051b7201cc0a982750d76189c2a68daf055603cc0c08d050ee2456c86f8c9b225a082c084815e82a7023c03986650cd2304c60b80b9017602f40138db303de08146dc80fb0102020c6d4809b014a0b140a98341067e0bc41a190211b62098c3c690b1193e36f426b8f1680e7304c60b80b9017602f40138db303de08146dc85a300e6063c6db42058c4a18a40a986ba83df023c04080bd0176005c60b8c130cce198c2d180731b6e063c6dc845d0809063e07d808f0102020c0138db3008a36b405c8da90136029421981bd1b7a063c0eacbc5055639520dec155178a1cfc15590d306820bc464f415f8c2616341f68fad06ce36da07dc08f008a36b47348db1036203ea0a9c2c519f9023e0228dad05a6023a07dc1d71a15023e04780fb1b5e10c403f80451b5a02e46d4809b088245d42218db71b8236f42da9130811f009c6d98045017202f48bd8441088610fc6db852f011e342c046808b1b6236ac1aa9101021f0f246dd408f9b5210fc6dc84431b7a14642208dc1221a36ac0478db1021e01342ee410f9b5a11046618db681f702e46d48207087e02e46d4809b08621cfc86980a5002a36e407d821905e2327c73a40fb9b7210c404d8745040a184c07d85191ce903ee2188017001e0fb41f58365081a0e646da4027817236a405d809b014a0054193815301f645ec08790d3004e10c4227845108961d146db8dbd1b72081428c8c9f06ce0be40af83ec804f043c86980fb22f602e46d48153064e01146d680bd0176026c00a8c171826009c2d180730b8236dc6df81d5048e36bc0f781bd0c2618a46de8db908721464737424782a6026c052801703020be49068247022a10cc3b885131b72437c2058613041507560ea81db1b6206c468541bd83de189c31486bb0dae38542a940278102043c86980fb22f602e46d48153064e01146d680bd0176029400b801504ea15440138db9055a07bc7f58daf0a26491a013c01701f615440de8db722f602e46d4809b02a601146d680bb017a020413a8745040a0d9c3338c171826184c1f685130aa61aec31380268aa7135c2b2455181f645ec05c8da90136054c0228dad002e02ec05e808104ea1d14102810f21a60c9c0528015182e304c6de85511b72146464f82f91b5e07bc31386130d760fb41b38db709b23eb22a8cda9055a145620584050a6a14a2156c6130c52009e0138dae84eb305c60982751b7a10e421a8db71b723eb460d8e4c84eb305c60981bd1b6e09d42198db884eb199422e845f191e1aec26b8562837b13547d6410f802e02ec05e80fb017236a40a9809b008a36b48bd873f086202040de8dbd0f221dd419380150142016404e8dab1b62342c1a581d304c619a40878db7086636e433285a3048e36bc31481ee821f305c609810e837b305c60984391b6e043e039810681f702e46d48153064e01146d680bb0136029400a8dc101f6020c0408441088610fc6db8dbd1b7216d428c810f103a1f4c6438e2102bf184c0f78dae821f110c6de843f1b72146403a90d30ff2043c2a881270ace057c7fd8daa81f7370405c8da902a601146d6809b01f609d48ca912d20ee43440de84b3055a36dc2da83ad001626ca156c0171f6d06f605c8da90136054c0228dad04ea46543fd8017055a36f40de85b5077636da0dec09b190e184c0de42ad808a36b405c8da902a609d400b82ad1b6e16d428a82d39cd2075c6d882d31a1509d605d80b9087a10ec21b8dbd1b6e36e48068d2081f709d436b86d901f506f605c8da9064e01146d680bb002a07bc6d782af037909d62d18dc1017236a40a98327008a36b405e80bb0136)) (q (ReplayFast.packedGroup 6 0x93c6e08dbd1b72053c896919521a2456c3898c2110820cac05c8da681370d0c0258d0b06aa36cc0eb824d055e04043ba91dd00b236f40ad833280f7309c0b18dbf0b8a370404d821b031e06442188059087e36f403d8db88137058c0c891d91b7d01ee1b3807b075a1f0c3e390df1fea47740bf82ab029a026c7b7417f838a35bc0bf409b829a026c16082511b6501ee25d807a832307cc6df407b80f6369a0c7c163031e36b40c88db70b6a06c605e8dc08323058c6df85a30d0a1104066846718ca18220c7c5a302c636fc0f685b082c7012c68583cb2039012e04e89b11b6e012c6df85a71ce5057e7f98e9a82a7009c07b4151829e36aa0a6c15902b63d0208ac1e31b7e171461341099b5e36c40a88db302a636c40a88db3069605340ae82ab1fe6009c1ab81090382235c47782f91b52047409381630ed21db43d0871d022a0bb20a8c23f029a0aac7f9802705820b0c15d8da722260d4475e843105561c9c39690d70ed603bc0b484b30ace152c2b18dbc81d307046d8835103ba05341558ff3004e05440af8db305820b0c15d8da71d7a23bc393833721ae3c0c074415f838236c40a8835102ba0c9c1ab88ee82a306fc0e0835103ba0aac0a88db30486054c108821b1c561e3c3d08c2305da17c46df4153829a0aac7f9802705e20a4c17987b30e26454c8888ebd058e369a0a8c35103ba05341558ff3004e0b0416182bb1b4e444438e87a505da04546d78ebd0e4e1cb486b876b180e39446088da8822b168c1a88ff31b2a17b46118dbe821336c41a881dd02ba0c9c1ab887881e30f241e78fe2817b02f46d88dbf0cf211148ba80a1013a36ac68581091b5a03c40a88da7022a36bc0a9815f029e36f42628ef282bf0aac12081dd06a23fcc3228c1502be36d401190c90e661cb439787a30e3a0ba413183230f55057e1208ff3055606240ee8027007a29dc00d8db906d636dc21990011789054e6d88dab1a1636b40a88da7004e03d208ac0bd1b6236fc8ba80a11b56027468584450cf204246d681511b4e03c412081dd1fe604520a8c2b31059045601391cb01ea36f41558cfb029e4572078d175013a36ec22286791a1619942e180f08213171433240f1879236da075c78b1a1502f66df8679088a305c60980a3017a01342e18d0b1b6e03041e28de91b690306232853b08cd02f66df84450ebd02e6155809b1b5a075c0dd409b85561a140f682c11d9636cc1a1833280f7009c324407582060f146db407380b236ac6858db1086201ec6d680731b663ebc03a85730752026c3324075855636ac1a58d0b00f210c460b8c130ac6158403a84b30db6144c23f89971b5203bc3a8875721621c4c38e811518120bc46d78e63043607744de40758862305c609856300ea1582039cdab1a1601ec6d68431182e304c05c856322e601cc03accf71b7210cc6db85d5098606440e681c70cca36ec39d8fed13bd01ce2188563096601d401389971b5201cc178883106823fd415d82c30e5a077475e40b99a1615cc1d4851b013717542e28e0b1b6d01ee03a807900f61972039c0790862158c8b984b30a26339c4184027802e01cc6db80b91b52009c2188439086636f46dc852508062ff467b4027818236f467680271b4e03046de809b02960bdc6d5409b804e369c04d8dad0566009c05e8da6813703046de8ced017236a40398db7004e369c04d80a5002e005417b84431b5602040a5809d1a1603ac25984b91b7615cc2ae85130a4a36e41b390a91866326c01183e71b6a103470140eb804e03ac6d340c180e636dc00a81091b5a030415581c501e23fcc0f58db0818304246d680271b4e05640398db70976026c052914d00e636dc00a8ff322f603046d88dc10b4a168c6df81ed038d04260a980731b6e04246e085b5004e369c0ac84bb01360294060914c821345ec078c0271b4e05640398db7097603ae04d80a51395002e2da800a81770cd465883ac80171d143e483ad00160d8c83a8db5039e074c82a8d0a817302ec0758dc1017236b40138da702a2026c8bd80f10362197468540f181d611146e040bb804e369c05c8dad056636c405c8dad00e636dc0138da7017610c410a80810142342c4168daa817736c47f980ba81d701cc6db80b91b5a16d40138da701d60acc06040eb804e369c05c8dad056601cc6db843b017503060398db7004e369c05280830102110c21f8dbd05ea36e205cc0731b6e009c6d380a5002a02e406080831fe636c4040917500b207340e3843f1b8236f415581ed1b7236fc2d282f48183009c6d38151013603fc05c80c10e7e3fd40398db7014a00540e682ab052e453486a80c3096612e46de84871b76110c2b9855c818301cc6db8027002a10c421c8dbd039a020414b80c3090e120c37f40b981fe01cc6db8027002a030405c81c505560a5c0618487090602ec2188439208d02ee0138da702a202f205cc0ff004e01cc05d81e9017102ee0398db70b8a111405d8dbe8183168c0398db7004e369c052801501063fcc8bd80811b6202e4221843f03da07146de8db905560bd205dc249010102e657c8e1d0bb21ad40614073817601cc05c8db280e7009c6d380eb1826305c07881091b5a03046d48151013643048ca87fb215242c42e48dbf0baa37042eb85cf0b4602ec15580a5002e003c00a8d1f06820bc414c8ebb045e) (q (ReplayFast.packedGroup 6 0x85606b84a521e1060e10a8143067a046c8b981830752146a0c1cfe7067e114410a8143067a046c2b286db0dfa0a4c1138707030608b435d41838cee060a116c21502860cfc19e86fd0236045c0a384510aca45cc11382930e0e2ffc36d84cf045a006c06a82cf0b8a07045a388ac845b070c1674227842a050c19e811b22e60cfc2288565028e0c1c37e8293044e1634644863317fa29c420188cb1dfd089e10a8143067a046c8b984510752198a10ac5370a7a45ca105c6f30ea5081e103895b06262562103c31d062e2602102c029076d07be008801501bd07ae06a80cf161107861c589d283b7181465541d5811a43241a88d3083a710d458841bd83a6090483441b9816e3c4a0d8c5590882138a0c8c63b0e99063e14588cb15e105fe31f809082c702cc08f4033806601a203dc16312a201ec280892680f714fc48484b3129614cc29c893312160e2403d41639296058c29f89090a660f84499416382c614fc48441638bf20e242c38c7682b717e40ad415f8d3a1a9c7eb415b8bea08b20abc0270bf242620a9c019042105462ca800a829b005400781aa829314fc85c41158c7a3e7a087c6f90ef904261c98ce08203163c1d985d881f700bc0d740f1851640dc1ac82cb007230a2076c01700260372075c449010103a62a38bba81830b9445e40bd9ff6158a05dcd5d0a1e1b5416640b98b1a1822047c6bd0daa32ac81a9015059a0d6467889ff1ab9020e0f6835880f70f841d583dc80f3028c7e9407786fe320a03ac325044d01ce1bf85a080ab1504884404b84023cda022c26506bd009e2fc85a0803b0c7438f400b87f211d2003c01b1f2a0e440b540058cbe19942258632800718e41684001800a012c685800100ea36c412280031b8236dc1e580bc800b012c68581490002012c68580051b66090c1288db1022a3702002c01d0171000e00082431b6608fc6d782451b8209046d68077000a020c03f804b1a16009c60b8c130baa3e6c15d82c322f212cc75e8f470e4d0006002800301420002001c0751b62012c68581d300f236b2000c00300aa36e46d5807b1b6e002c6d380451b5a000439390d7216e2fcc3bb84b30b46001c41840558016369c0258437086a01ca000cdab008a36b40058da70096342c03a80051b62000c03d8db70106010c04780011b6a3f0468485a3096601547fa8830808b012c6858045000601ec6db8187194e29bc07d407980f2000a022c003055601146d6800b1b4e00140258d0b0142028c6d5882d1b6101160028079008a0794548804b1a1603a4084404580f636dc6538dbf030e012c68581c70baa01146e0407b8016369c002804b087610e405080739b8201cc6de4079830e012c68581cf038e01d46d881e11b7e329c2e28fdd1b6d01d60518004803b061c0e781c70db2012c6858027182e304c15d897d03ba36d403a8db08007012c6858027182e304c03d80031b5a007405c82bb058607746d8807900ea36d205cc1cf20b9007605c80031b5a002c6d380050106012c6859069003a000401190dd1b6a0aac0604003800602e6002800b1b4e052c5484003817236c4169800b1b4e0014041807f0096342c89690691992456c00184b303720e9c2d18fe08173002c6d380050106012c685809f1b56052c32e407b800a3eac03d804b1a1602ec0e980b9030e36b205dc0050106012c685800b1b4e36cc0ab80bb0bc236b205dc07b0016369c6d98157000a020c3de8727011e36d405d801d0183061c0258d0b004e071400d836b03d23f1205dc00b1b4e36cc0ab804b1a1600140419068811f012c6858023011d02e60258d0b039e074c0e28dac811f0014041804b0086342a03dcdb30556002c6d38157000a020c3de912d0eca43cc0058da702ae0014041804b1a16009c05080a31b5636c4603834b054236a47828e5080f3061c4be400b800a028c0a980791b6e13246dd8db1001636b4120804b1a16074c002808300f603c43b585a3169501ee0a980791b6e13546de84c91b7636c400280a11b56053c2b4815e80f3012c6858db1001636b40a984b300f236f4262810e80f309040258d0b03a6001421c8079029e2a4203cc005010603ac05d400b9b62054c00280830096342c01380f50db60afc0ee800b0e4e3af2005c0791b6e012c6858db11e3a009c07a82c11b66090c15f81530db6305c6098c230b7e002c35d84cf1b7901e601380f5057e054c36d800500fe305c60984d10052023a005c439000a020c05081510f79001600289b11b6d0016013800500f2002a002c027000a0aac7438005017203b2002c0b91b5a03ac0258d0b00f6074c12081bb216e1c9c3bc87c901823fcc1e48dbb004e010c0028e6b075a36ac25980f71b4e056417b8dbc8183009c005c0c10c92002a075c5b50201002e0058433087236e40758dbc801701ec05c8dad0482012c68581d31fe602ec00581018b5606c2075c4430096342c1e28f091cba118a060c07b017236b402580ea8173428c6dc89b11b6e02e46728dbc817301ec0258d0b004e0f2c6df80bd1b8202e4122836708663fcc013912d232a434438980c110820eb46d3832b05820aac7c58db28183168c61140b9829a0564743407b9b62040c03d409b88ca03047eb407b810236dc0b18dbf03220ae40c7816300f636b40258d0b013636ac04584311b7e009c05e8059087e) (ReplayFast.packedGroup 6 0x2cc2964b579a222c425a5c6bf0df611e435d4a478d7e3e545234b3180262d5a588c2cf16170a2c07b80b105512c06279887e956b036c55a497f852625fc1854afd863e081a57cc6b50b9e13922dcc41d0b710f7e1ef84aa8b730e642dc4af18d6a134456e4ad98166048a2f0c6f90bc12b4e58181ef01e61d5a55ac0d300352ab6286882295230a2c81b8eaf070929c61f68a5a8a9f11b4063854f092529be388828d0336068c0cf86c10dfa06e45378b8303d616340698a2294df06e48444a67870a29962408b8294730204517c173145709b41af4a23851a284e0d190110e2227fe05980de93e31bec08a49eb8caa1a7a4f0c34120090b1e23b82c693a713fc2dc42c798b213fc163464f8aaa193a4e8c4010c59272e06c89891b35265e31e8650896312c40328996904705c441182e8938f14ec64949bd8cb6020230fc4a30551041608284730c3d1f4e19a87d2936700f47ca47d38d7e15043e94981930240423f9c37f018a1a6a30fc7f30c3d20561368080861b201c40a830c936311dc5c149ad895e11f423d81a5033a006a0bac07f02e9265e2a0873b095611f43c3499180fa18d23c3c125028912c62a0873b095612c423e847b024a1e1a14ec29d07311e1e3c38398931b0e7c219498981b2297a4adc46d12b526060a6811e92ff357416643e380fa0f8a169c2d3048e05924bbc509206925ce360810e92b716143658e4692b33e7480148b5908a2e1c44b45f38be60e3445a88ac919719043a642058d820a2c1024393871a0e4c45ac68b0d1a317c2cc48ada0a639f2420c6bd0229161e2a18bc08603161c180483fa1f20d7a295c13b06bd002e31c83f9001618c42c6851a809f14d41fc800b009e14aa418c487176a006a417c07d0d7520b60cd83850b261cba40ec5350c72323240bc5350ee51ffe1c882748823035451141c3838610422dbc711068116262c485b68e471a2434887228ff718e43fcc53b0c291fbe1bf8ff08f6f20143db47e786820d6a3e9c10f01911f2631e86148f8f04ec1f242f58716161417a47c38d72366a398c5330e611ef632390168ecf03643b347b78dea213a3d9c28d15a51eae06c8a5f02d51e962c2846d0d960e2c68e479185663bda3c6c63f0c291e2e2c285e70b311e1e01d90e48f031c243b6477d8bfa17ac4f5410b807a042a3bcce9f0566397a3bac0ef1ed5177e35b86ad0d661ae465085de8ee307a46e2476d9cc618ca3b5c6f5064a3fc23afc3230ebd1d9e2a084b082533b8c75981291c951d9688d8aae814f17e4053475f96d2031c2a741e783ce44523aec2b116151d5e36d84e1197a1ac435c87448ea33e542574745954626b239fc28b05991cce1a483511cf508fe363823e8e5f1bec35d8487890e121400d472786f2232a38ecaad04a22cc2389c319062a25e2383c6f7167d1bae4f88da28d9f1d9c6a5814b1a711a762b984608cef0c14711466387162dc22b4c569132119867bd8f290c323dca32ec31512b1194e16081cc8c9f11fc26f464d8e2240dc19d46498b26100431a462b8bce2faa14cc33b053244fa314c0bf065a2802313c0a308cd189623d847d070918761c68b4518c517c600b8fd08bdb17ac2c28dd4897b13bc2398547097917a645b84f5116106b60c581ac8bc327dc00d8595191117561e783c11a59030e35b86b501e6030a16fc2df13a117360cc81a1003515a62b4899e810b021488b45b19f7616c22e3c90d018e22d22dcc4770f2516c623b8fc30f2516ae48b886f018e22fa2b4c32912fd157671190250239154e479888905c222f20dbc1130aaa11fc3c381b709b9154624c87e704a1153e3f382a48a9b13140db87868a972adc2aa8f2e832b1ab435281948a5f25dc18a832313191496191831914c9065635986b90329145e4c4851712e5147e08e852c8a2f262418c8a66817f02fc09145158d7e2dea199c2470665136635f8c2a865b0fd419644d78112399226ac53118b9133e31b8bb685f314e417c40438146010a0afc53b02bd064637c8190898719045d441018dae040225dc2310f6d08260518208889b14fc4f04447a15e1baa1f8c53107e110f636b8be48877112c5bf44358dbe20ba219c5330a2d059e31b8166883b11dc2a7440599a61bec01886f9200d100e224856087db0a5c51c43eb8c6e28aa1f3c6d11d390f860078b0084c315dc13043dd83be18721e9c29521490efe1b58375095d0eb6049841c875700e481943a981ba038401d878487471aac6e84393871a13dc509436789f615ac3fe87ff101220fc77d8c8086c70e8c7c4434b8b0a1fbc2f38eeb18c50cd631f802c86670ccc06441b38bfa1b3c1d38585036616e2199c64120b10cae1368ad885f71b142f4903c85f3141425542f5857e3a82179c64100590bc62378c530a3e031440b42ed81da0e62174c53d1a490b4e3208c8c858f44dc3c942c5872a392215fceeb0b310aee368902a85731bec23c907d135506d6056846481df2f8c5f5864717d1010e2228ffc8013021400f80430e4e435c3e081590872335c25d9069001203bc0da83ac856f2b841ff8080855b199431642a1938e3a6448742758a7e12a2131c4e1016215d2128c283062a0a92127c6fd011f0a4c19b808f1f7d093667582ce8493141437742478c72416211fc4f1147908b60d481ad0c7e4722113c07d056d060e7f38b430305)))) (q (q (ReplayFast.packedGroup 6 0x38210ac49d042906f604681bc831f1b040c741e383c620a215cc6bf057107560ee81d487e3420473143838d9616220b2c9a309ee13c44d0407380ee059481b80730c0634b2039c16505161b640e082cf206e02c407b8a9100e5059603984e7033e01dc685816514de0e0c2fd8b37064a0c5c41184f913090e0e03984e702ca339c3128c5901a6224a0b2c07700e6139c0cf8d0b02ca0e0c4118a3e82cb01dc03984e7033e0a34808816519ee2cda0b2c7110346066c27380d90c4a058c2998617086628fc2ab8a3880e701cc0cf83f11a1617e4451816511320c5c46c48a391460c5c46f43f187e201cc0cf80771792036469282a90d662784321802c91271b5c676471598c22cac07c43f19a16067c039838282d705ac192831713150e0e1c18325062e21821c1c85b0632224a0b5ca1706322592039c19f00ee1b7c3888a6f00e6032406c8aac80e717e403b8fbd14de3cc4371883d1012067c5118711051a40440b185330c4a1b7c0b5850f00e612a20b5c6c1191a0e941f841658e2a1a3483840779a161b7c0b2819f070601dc273816b040e22b44fe895d063a0c5c27b8b12915b036466a416b89ce2cdc14686fd08ee13642c78591156a12b465d8dd7070901de1c1819f1a1617e445680c90fb201dc4ae816b206e031462b8a3d101e1a34624416b9a16067c1c188ad0192281c3648d0b033e0e0c45680c90bf21f6403b871512b901de5e480d91312281c0b586c900ed22b60cf81651a16081c45688da8707067c0b28d0b070625841cb897b8bf60c7427c88e692c30e0c0cf81651a16081c37e828d170617ec27c8325063a26521c1c19f02ca342c2fc8383040e1f641cb895d18ae28f4407868d0d921f94249914f140d25764ae8a21062e2c3a4aec31d062628421c1c19f02ca1b0437e828d115a0e0c0d19011022e299a456c6fd1a050e0e685819f09da059437e828d170617e451e868d0d9233aa0b2cd0b0bf2067c0b282070fb2257445684e70706257e06c8989157105960b2819f0192342c51688db9326236a1aec97b064a28220b2cd0b0bf2067c0b282070fb225741ae88ac92bb1b6414581c1206e0b3c06780f6915b2b0c51e47d98fb2289c18b8b168fb30c741898a1682cb067c685816509ce0e0c4e5875b92d61d6a0b2c19f0fb205940cf8d0b0bf213b4516899315a228f23ecca2d033e267c0248d0b145a17e4276895d0fb22b444568a21064a26523ecc31d063e25846ab87d912bd28b614686d903822c424cfd121033e342c4ae8d0b033e13b42fc899f15a20e24641499f9a16067c4c9c31d063e0b744ab495d92ba264c1928a1e92bb0c7418f895c933725ac46dc99f064a28b2276c4ed144e0c944cd44ed863a0c7c4b2435d8dbe139c46b89cb06ba0c4c46c84ed11b5235e6ca88d70632218a6cac31f06262182561c6c70d922b441898ac29aeb3d7c6c183c51eb131d636b86b718ea280250ac1131e8a28526b7c6b70d5a1ae41be8ed90bc534e61c5838911f134c636081a5230134b6137854921f23862692c625089a327a58ec38b07122c725c1c6c108ee316420e80d31705348636081a30621347e2c88b4a9a3b01cc3d54a9189ce2a421f8ca3907e2190a4d8c28d0e22034c4d84c758766178a548c19b19c640dc0dc8ce30db207045488b09076631d41e38f329a1717e479f894a9a070a2c36c81c1059e1b040798cfb97fe0e1267bc823144533c6279892699db098c1d9838499d741c45774ce789f624f2672c6b9089a0422669c3b3190d04261478ab50212280260ecf37183a3c6a478c2dd11e13326798903c918b213c402871f107a1b8c34586c9118e318c4624cc388f60e121c1c6df07060c741ae4cb18bbe0aa25ddc19f01912d561e39212962b032450c4a25973e2c945aa8ccb146928562aa8c92806b00d4428c23510a127ee07c8c6108fa366a4b6cbbb08e62f2a4aac9fb12aa0c5c4b645df8d4a177a4cccb15063a0c4c50a4963944a258c18e8998944b0c7c1928a2493030a344c04ca784de328e67981f8940b039415447d5940a1f5264fc1a303362b02649c47f0232484a643c6b9052215d2544ca4b151228b2640c07f02da0d048114ac1940210441544a0795820c741898a0695832b0418b8a0898ef0b7447b496b863e25aa566c1df159925ae18e896a912322444624c6b867e0a34807830898cf0aa450ec14d14392c165828f9693f70c9418c89fa96d30e345b442c78aaa0b1a628cb710e7530ce62c80ed0b7100fe320803e93631afc4d849c9939221e2615ca0116972ad41544b1988ee14cc2968e23169528a662c85b90766098a50cca2906260c7450c4a2994520c5c58c4c2981c200022a7c3230a9d308e298851e98430c94190896c983701fc13d474b8e9e1d2a60bc0b501bd00d601a8039028d30561b590e89827120c5834c119f2a12a2604c2652005016602c8580980f215c876473d921638146ce8e930e7a3b0a4d2c6f71649268e4d289a2960f1b6c5834be996a608f25f2c3e50bca2f168bb8b609783117422a8080976f2404633893e962b289418b8b14976b13c448f49e59606407c4f24ba785c622e254dc2e315352bf6298870a941b0c7c2b64207840e2bf418c832514192e1e00c8b7f802606aa164cd5d059101ae007806a96f7242c72c463188ee13920cbc1970c612dc623c85330a3e) (ReplayFast.packedGroup 6 0x86c0d282fd025604bc76289ff1cb52bce2dd873f0a1921ae03e862e8e7f012c37786e919561ab415480390fce142406f857b032205322ddc6110d823f3c435873f06b2012c30585090af606442dd473f8096300c308860b0da22c348158355013e1424372857b0e7e06446e687370c16163479a8bf30c6921ae3608fcf00961424435892d0fcd21ae37c86c10c7633720b4c03b0735012e0258169014205dc430c457010119de36081959f922672055c2af11a9012e579816907ca0d7c1ad8711055246940ca86770d5a2e0c374850d04c202ac437886b10c2216c2fc804a970705a45a2c68506bd2bce0b48549054e0f946334adf9dc63acc6fa86f11b152a4622c868319ba1bec8138050882f105c56f46eb9522352437582b315e516966b48d671ac235ac69e87a10b4a2eca490c03913550ac66c282b118de186473647c5968a3592157c7c505660abc74247c58f8a3c02004cd771cfe3d0c7a58de703ae002216cc2d912423b044894b2186820d5a0b4c169129524b681b8ce303de06aa481c913125a45c4481438f871e0e6a0b4c1690dbe17e4286826116422e0c58681cf06860a7c0f381f50336067c5118217161d2e0e88a8b2096ff1b7c5b9c2610a1a2d660668a5496af005c00980de964305a436f82610bf22c846718b58964305a42fc8b731606005c1cd8b03002e2c840b486df04c214345ab83bb14a92dce36f826116b33cc451e4b578dbe09842868bed0d8240dc1458b03140e02dc1178a54968b3c2c1e28f1096432c440b44b179bc237c430c8df696273374522cbfd0c8519865488661078a2912588c6df0c1201cc3084b0f9d2a3c6c1598c1c94774434625416982d228ea586c7150516278251dc26114752be62c785dd1db20df2562cd9f010a381a55cc4410c4d28867d885e2940f0a2c36c8b10920b027c13c424b8d82281a0b4c169222a092c65586ef0dd21ab415480391d7e037c059857f06be35e43f347f9958e0b022ddc6d11442319c244c28d0681092e55c86d1049640ac28482c18afe0d7a125cab90da240ac284816904960b041ad809f0af63b6439b8051046e1852160c1691572092c160885704f10b062e285bb0da20694160828d05160d02160c6c10552278406f82cf20be02d2125c6d120561424125857f06b5092e3688087049609e4633807f0d6e0a3c5bf83e684971b44815850909ce179411b824b05521acc30a87f90a62122448a890522e224ba125c1a5046e1b4404386c101be092c5f985bd00a202d2125c6d1205614243608f350d5e3372043c355234a1b0482e85bf05820aac81b8b031a22029405a822b04d202043bd8bf1158a27148e189830862092c04390dc957305a430540218042007c00047a19ab6358a3b4c1cd03f105a655c8af919561bbc0cf8a230afe1f9a045c2ef0f421e8c3b4872d010a022c6ec83cb1ba5022e045816895f3067c5118af9206a2ab2582cb051a890d966c78d931a9a0d940e94b058782335c6ce4af9957215fc568c1f306bd1b3e56887690d9d29e66b68d8d0c32361a367c6cf05de1e7486b8a791586021c0b44ad5888e0d62568c7a105dd122624489189573142475f9035033e2ae2561cd0d1a2630ec6874ab994462ab60f98c5a952336646b886191b4929e669d8d531876352a534ccc71981299e35a86ab160929167c28f7d0c323cb2515d0651456019a521c4a50e330e4438c4a39927613bc4924a3388c228b629f862504ea12ac1c880d3070928a61af8a279ff627f24c2c07f1ff631a24b2c6c112c926060cf86fd051a1c4480884a302c61d344c2864292cb0a343888a0f12c903a60748bd4857328841a082b9130128861458b56943f20ac5884a1783362622508c6b706f9283e35b858f1a3d28268948a44940f40dc58186d90169122624489268fbb204c3ee4a0587162d146424201840228ca4fec6271dc20d7a074c0e91795278615480391fb127362e782ce933f1c441468163133e26024e5cbad17162e4a4d1c38b22da3a824d0c07f0779267e119830e815f00ec0578995802e037a4c9c19f0c21262e7fd8ee0931332ac36a828b19c606ac0f48b10930b106441d843292a7254c18c89cc92cb127435d4961906620341c585990d2a30fa4abcb450f1523c60f485bf038d18762f385850c390c7e23c831f06da14b2467c6c50d8e2d622b5c3f5149d0916336856f0ad619cc6578245029e419a09fc13f14091c6608482a8863f11e438c8b7c83bf077c46788f103bf077c63b831f09f2231a18fcc771186077c27385f912ae217c18f8f3e92af257c53448df89e623ea17dc4f310cd0b7e67282a883bf0bec16f81df11850b7e17d82de919b0ecc3fdc5110ae90f76356835d8a22321a16fc6df07ba0b7a085c0d902161eaa17dcc77119e31dc4ab88df0de617e4534807705f623343fd903a85f70d7417d8ad4919b322c46648df98ee255c53480770de617e40248a0711bd255e0cf8a6891bf44ac81e48db972e17b45b948a386260c745074893943e0c5c58648299462332c59048178dae11dc27f8a288ff70c7c18e89568fa72f6412c8a4282131ae4084477d8dfa1f4a365c6a915f10e4e27b839285a7150c16946178df6205a2fdc5f90ef90d9e2fc83668b230c5c61045898df21fea0e1c59103850c0e3828a78832b0c0c0ca444d88f611322abc13b0946)) (q (ReplayFast.packedGroup 6 0x298406d80a71a9e190c79d84530cbe159466386eb0b49207e3088a2d0c851e0e3c986ab0d6a1ac429c8a61054e036c3608a71030e3e523b1c04b00e61b042bf835f0146428c0288b128e7f46948c146cf8c2218240f48a068d9315fc40f469d8d820652125c6430c29052613a846080e7000c03981490a1e04bc5f6851504960ae42a446838dba3002125c07300060524287812f17da1454025871b04960524287812f0096187e5c38fb114a9092e0a486c100e6143c0978bed032b19fc0ca414980e640a40a486071fda329a0a4c0730096000c12586ef20561a9c3568b8702920aa406d83990ec61b040cac685032a0d7a125c07300061b0412586e90d4e1ab40a482a909461c2c34185ad86be0ae67fd8966849701cc025814d2052000c342835f06b23fec07b8967105616b40a44073800601cc519824a80e701cc02580030d82143c12581a303360ae40f986e90d561a9c35686a9055230ac251870b0c8612942fdc0cd08320df215cc50f00960d6450b80030a1e26041a0424b809626144fe407384960aec15c807312a10ae612582bb025e012c15c861f007a0aec1a1829f014e18442d98d4f140e07442fd461f8572092c0258003014a036c15d8343053e029c30885b31a9e074450382210bf71c5458742b980962b1a125c04b0006143c6ee86d104960ae41ac424b8096143c6ee824b058324141ad424b8006143c6ee804b0da20ae205ec39108c1012e001819f009602f4125863f07ca015c5e286a71bc61832125c003017a012c0cf83430d820a7c30582490bf61d243d48233046e20ac0e8822105822c3c58589fa84432c0444540bd809606940ce8003033e088430580bd18560db40e2867d031d08864ce83e4817b012c0d2819d0006067c305824b0442000c0cf850f031e0d7c6558359017a0d04219899e838b1bbc0e2418f8a1e416c0c7424b8006067c025860b034a067411b8051031e088637781c503bb11841c88c2a838b04bc5ac41bd8abe3e1a0c7c50f0dd21d340aac6ad0c3d012e001804b17e605540c7817f2085063e0d2819d1856005c1b68f950f2614140cf8993014e1d240c7905d15f105560258003033a0694615836d02aa09ac0de4155800606740d28c2b06da3e540e281550e061c2412541c58f0a09d42038ffb06bd06f60ce81a51f2a2fcc0cf81bd206e1cc41548ce1038a35bc20441bd84d2067455a911908c1012e0ce80030d82012c0de863f07ca267429c8c8d02e6086422c8be8837b012c0d2819d0006067c11081bd0e0619041af8dd707323e540c7836b20ba077434e82bb0c2245dc2ee469d8a0a12943088cb08cfb190423041bd833a000c36081bd0f520d7c1ac86b323220aa42c483ac837b0674001819f02aa0aec30881bc8b130e4455a41bd88c2342460381bc8443012c0d2819d00060884381870904960b047ca8792849706940ce86c1141e26b47ca82a709521aec368850e8443012c00186c103ba1ea41af86b10afe1e4a0eec04b14510556001850f06be1b441ac8ffb066208f48c889650431012e0ce8003033e1b041358237009631b405387490f5205540ee90370552071435686b7182a177a0eec2370d8208820dec3911c3a2d2a0aac003234a01ec230412f947e28e2052ca5f095901ee29f842e8097000c1358237033e1844368902b00a201ec3a64003947604bc0258003011707742a44003825e012c0d1819b033e0024001402388c228bc2324009872a0e6c1b68639002e164c0de86328007055400180cd01160d7c2bf800904c2182452a4009825e022c025800306be1624517846508620d642bf8bf50346067c0378155019a2c340e78343053e1b7c50b902b19e60d04355871109aa037c0b180a500120bbc3ce87a321ae1cb4011824b158622441598d41078234fa125c3cf079202146f740238046075e6b083c11abd008e1e780851bb500263e2800905de1e743d190d70e5a008c6c48b051b21008e01180851be506f610880df0e210556097819f0336068c025858d0df2092c6ee82610a1a168c0018b0d01161624517806f072a11941ac89bd0862110c21f84410c6a0ce40e78a5503d21f14004824103ae008c68c8d4505662242011c3c500463adc7bf81550379022e0018a2880872fcc8738634800704bc1378b0d039e0d0c14f91a503ca07cc045850d04c2000c0ad8e951e362b141598c4c800704bc0f981e5009609b413780030b120d3a001c4610086428c001408b825e07cc3778ebf0afe04bc0f98ebf0dd21ab415481a301be02cc025826f1bba162400b83bb072a159c37786df03ca469458681cf06860a7c34e86cf0b762b7c1e5808b0f063ab22ddc3d10b7519de2328445214626422ddc3c51dce3ae43788dfc869f119408184450bb90bf66028634841f11840218cf4825f445409741d79d620d3c746412f841e0d7c097867d025e09ac025863703ad083e097804b03bb18dc37c867683af287438882a918061adc317412f825e012c14687110072037c059820f061d0016002862e825f16ec39f8261161a04bc286804b0df2029c6cf82fd03ba075c7a68f1b06aa37346138ae704950bf6445887710b2222418c8be0829721b4437885f10ca1b242ff412f95e62c342dd873f04c2029c6cf8eef06be3a540a58343053e46946018e07003e04bc0a68b031b9a2c3c0eb8f1a825f) (q (ReplayFast.packedGroup 6 0x2041fe837c837b400c0f990030a7a05c454582370ff1027e04580030d82143c0b8853d2006174428680d90f562f240a3803d20be13a452188528117000c04f8823206a0aec37780250d82182c0f9835901160ccc1a0409f813e000c0de8823025e2fb4102422181b21c62102c4230ca106f604f800300e60e544f980d9136612aa02ec05d08cd0656230801707ea025c1f781251df1027e0018823004a000c3b38261013e2954052c44113f9027e001808b0ece09845f686510c72009458889508117000c012804302e20ba42218b4308c9010e2308025804a000c021808b007a027c28483950736400c3c4836d00a1027e03980d9013e290c15486070e361acc707408b800614342878a4301b215040b8814115da1b046eb871b209632fa021c0250006010c81586a70d5a1e2415480d90729010e01280030116029406c8043095502960128261072a2fb43e4408b804a000c039c5410a860e52012c0730d82009408780030f561424548900280e7000c03986ef0f5609845f680a50116033422086d90409022e0528025000601cc37787ab04c22fb430a86c1104618f40a8810f0192022a052c07300061bbc3d5826114a9022e6408c2e80e7009400187ab10460a845f686c11859009600185410a7a1424001853d0a861c2401289f9004a054400185410a7a0a8430f4025800600942a49005027640dc2db40258006150c03990370552417435686b72056183433c8685004a178c1af83b11c5d01ce001813b1689010e358847b007a009e28a8398804b19e451040238c6a190a001ca3b004a010c045804300e6000c011819b03ba06540fc803d06fe067c05280250df21b043128c2b002e164c0de876918b60a343888d170ba6129c361863506b20ce42968027038b17e4366402783fa055c17d84f3209e071401341fd90de24c43b588a6837b005c37c86c1051606f44be41dd807a0db46154195808609b40f2819b004600f40528073004a1be400186c1032a30ac00b8391069e077414686dd12f907760218003004a008c136819b007a30ac1c88017180619da0cac04303ca008c01e8025000640dc503819501a6300c03e863501731114332402380e6010c01280030346066c05c80230ed207e481b80d305161be4360862500fa1aec0dec2c306b1008e0218073017207e40cd81a3004a067c0018625185606f41fe83f7004506f62c686f90d820df411785d71c7e0a3473186348173010c0cd81a3004a000c13680b918560ff41fb84648173010c13681e5234a066c0d18073033e029401286f900061b0405c81bd0c4a30ac2c9837d069e063c3418210837b40dc50380d3032a300c07b828b059e0e8c354818f06fa30aa0cacfbf066e0b2205cc63900f502961f380738006009402180a500e6065405c803d0df21b040cf819b185618941b681bd0e220aa425586ad0f0106f6052803d0086067c001802500e606543678a2d00de066c615836b06da005c31286090e2a07cc0f480b90bca073c37c83430d820a7c15384a712fa1704361863506b20ce41af852d08c2159c24581bd06fe055c17d84f3209e16840e2c3250f6e246a0cac4a5206e1c445564073814a00f40218003004a303c6ee832f0dbe17940e7848b06860a7c0cf81e903e601cc037835f0e2a06542308567037b0dfc5fa81bd05de1e9c3f685a1101e1f341eb83d909fa12d425c8d46837b0bbc3d387a30fda1cb404281bd079213f46fd84b71b8506f66ef8dc705662352052c0a50086000c31281bd145a1e4c23041bd8086067c364850e832b1414230418f97e60bf2052c003004a010c37c81a3033607cc0398f9506be0d646158593014a1e4c51340a58d821b9424486ba8087009437c80030d82010c31b810f014a127c25384a10e220aa435686b705220a3c8158b8f02ce1db43068151978a0f92052c0430006009437c863700ae1b04087815102aa143c2d280a50caa07f406d8b611a9d055637481550ddd054636080250df20654021c0250086063c01e8150831f000c021803d004a1be4360863b033a1ea40ee409f8dd21bbc35684a50551010e04f80030496009437c86c10b2a029c0c7814d170e06f429c905d14c2036c55a8d4f00fa010c0e2863316b2088456381d08c67127436e818a838b14e453387f9095106f65c3850f025e07140528d9f0b1a036c6638d4f0085063e37c86c10c761ea40c7812f0f0a242c0de4595813e0f9e01280030492165204fc611049618cc00180250c16417437c858d0da20aec4b28505170e26141f387e706820d6404f87368c67000c01286f90d8218ec3d486110b2b303c230424b804a40dc125867519c6054638d81ab1a9e18e40a885951f6618ca33ac0030df21b0431d819d0f521624230424b8006009403986110496344450385a50ff21e0a2d2c50f0389092e1458ce3206e009437c80030d8218ec0ce87a9031e07142c68b31148d01ce81b86f90d8240d436a84a3093a062c0c8898880d319d4699404b8d823282012c025074a01ca012c04b000601cc2d2803d049614e4375819b145e28b461580690c860db430a877b00620094223835513891bae12585390d821c6c7e78249014e1d242118614849714e425282a90d66290c12545a5800601cc02587630f2618943c9847b0d561ad481585390d6218543c1881f20ba43a41dd87150f0a) (ReplayFast.packedGroup 6 0x33f202cc05906b216dc020805906be0f9c00182a700f6319c043c4ff058e16c203dc03906be0f9c0018c65033606e427e86d7010d016602c871101260164160800300820aa45178291070a16dc35686b906b602041f383af16c901660208003054e01ec081835518ce13fc29c805882070b0403dc039008205ac1aa807b020626541cd4103808205ac1aa807b03e6073c01c91a5000631941a180df016605dc537815b02062b7c0a585bb1a3635640958d5082ef0d040b5c041145e000c1ad908f01021564081857f09c5027e27f89d306d616e2049c3550fcd021e0d38b6480f7000c36084ff145a012e27f8539069d0106001804b0d4e1acc154807b0126064c37481ef13c21c3416781e9038e171404380408127012c04f80a504d60f94857809302ed029635982a90e7e2b546748050813f012c045807b00961acc1548039033e28ac56a809b8df61abc37c81e500a207cc803874915ba056a04cc6b3055200e40cf8a2b04de111c802407b80961acc15480390dfa000c62d805100f6064c25c85f101bd01ee02586fd18b64694001807b0df61a9c37c86b100f20ba422a902115a901ee025807b033e022e30883cc80f7012c35982a900721bec35386f90dfa1ac4001873f0136066c03c82e905de14441f78c2a80f300c45ee8099088d012e00186c100f61b4c0c986e9009640dc671828b03de305c4f088f1059d012e03d809f00961f2403c835d06bd01e600186d30d0a1ba2025c00300f61b4c3748193013e1b0402580790c2e130c64a860b14461f9c6058c5a80f301ec001804b0da61ba4305819f000601ec36986e90096182c00186d30dd2064c3608079051a1c4451189e103de068c0f981b9182e0d7c2c98ffb154901e625c89fc8097000c03d86d30dd2064c36080a500960aa40f781a5011601e4514404b813e01ec00180a5034a012a084c38b0931012e00186d31bba1ae402586b7014a064c3608c17051a0a4435c86d3140231d41d98b551bba0fdc3dc8c5a814b37740c98c67051a026e2e08c5a80f7027c00180a5206e338c084819f00f6054428a809b0c1901ee0528109033a067c00186db0516338c81b86c100f606e404d89e10499026e36d861f096d01ee0528109033e029c308819d013e190400186db0516338c81b84771912034c2c4807d04ea283c04d865f09ce0dec4c5807b0bc6469425d8337038e0744330895313da2f844f74109800602941458ce3206e027c36084b5021214542888fd9045d042608480a500061b040b589e500060a2c3608ce303361d14109c5930d6a01f42888b0682d70424052860902b6066c00186db0516338c81b809f1912034c03e837b0b2e0e441bb80f10426262c19b835f04a605ac32f866082d72aac0b5875317cd042605280030db6027c0848515125a0ee614585490c0607042eb4109814a0a2c67180030d82174c2d981ab0c223ffc57883d2814b0294084835f013e1f241aec45d107104261ae80a504d609bc0848b871f6d0d76052810900060ed481040a5814a04220d3c6c100720a9c0cd80250b7a173c0fc41098212069c04f863d1752000c1ae849f08aa15821aec3dd05510b7e89a8156839306f431341a78212069c0e4815b0c120aa401c80df0a22277c00b8f811b3e0e6c66241c987ba000a0d3c00302120724154803903de069a0e4c0030dae0d720d3c6d7037214441314109813e000c0e482df01360aa42338ccc8137000c08487770a7e1f2436080db01a6026c1dc801b033a261204dc53f07222e1c1d781a700be026a084c3b3141e042426c42df8392027c00184770d8228b452184c7199e034c1d582a70051072604f82df013e14fc3e485950bbe0724069860f000611dc07a863314863f0c03c86248c67183c29f8625234a189c0de843f034d18960e8888c87df0fbc4fe45df8a7e1f2400186110bbe283c26c4595813e14fc3e48003145a290c66780d30b2a066c1c286090ed209b47e980f5214618c43548ace8b2b027c5168a430a7e1f24001847714de1654507837d07de189c4c58b208c3f0a2c3608c1713c227322f1c2cb184e0d5a2ebcb790595174e68180028b8324143f345ad856621d22d2d08f09c9027e04f84608b2b283c26c8291070913f6304876889730d047fd835a813f027c00186d30d3a1ba204fc0030b5a09bc135809f206e12d614584b518cd12de360851115a512d636d86c108ee248224fd08f0a22138a244c6d71612178a233c03d1481027e2d6827302ee16b413986c1013e000c1ad83410e22423c20484a30a21102661789f509c508be36d82cf030e1d5c0dc8029045e3eda1f3d08f165603d21ebc6f90df6401c38286a70d6215cc83d84e514fa050a1e6c0a70e910f0e45689df17d90ec629e87b0869f160405187b10886119217ecbbf16520f0c697874885df401c2ba801717350ba661280170811092e1c58914837b01fc13c409f8f621182045c6d701be06e460b80b10b7a1392021ca55198e0f3453440358df21634012ca9d14ca006a001ca3b0006022c012803517fa142201aca430f5500960018043004a400c29e8171006a2b92012c003013e010c801808b004a1b0406a824b195621440de424b80060354067809f0116010c28283950ba2400c29e8171004a1b044288143151608dc321807d037a1ba463686ab0702063c3fc8a2f0e56))))) (q (q (q (ReplayFast.packedGroup 6 0x1ab40bb41ff8336164c1f5837307ee18dc00b81a31f2a1b04153803503fe09c41088ca30cf221aa0ffc59306fa0ff423141ab94ee0faa0b9c19b034630ac7ca8003035605cc146801703fe14cc41d8830841f275c15788c283ff005c08f41738346000c0f0801702e61134037812283c3005c29984010a3d05ce19d81790216157c4ea817283a70cec097850f039327540c341ab9352000c0cd81a303560a3437c89b10d823e5461585930d761b4c30481cd041e07e208fc11f227d06ae615801703560aa422686ad00de048c2c984011631048e4ea8207067605e45538123115230c4431919d10d906f66188110835730ac2c98f950df21b0415380350d761b4c0c7c15b0c120cec0bc89d502c23b7a0c3c55f12163d8a0bbc0f50ac218c20b9c90b02c23b720b5c211031d04164a4886f124a24c44708907020a229a0a6c9251276245c4a189070696253209dd02706f9042e2008b7082071adc04c8a00800b084400240f18802308a053c09b00610296324851b1061026e37c865f04b607cc0f8874881330fdc23a40938abe242c7048da31de21bc4763408b8b2618d203ccb950a5101a60dc86d7006a2d54080405187fe07fa020c38d174100ce51e87bf127d00365eb8bcd0a8e2ef2001ca3b00061b04019804119c600340b8853d200601443818a8b17fa2142028d00310460a2c36084e9076208dc04d8c9f1546164c589400d800601040198bc9206e00340498cab00d21a14020800300662f240068093195640dc03480cf19c607cc3058051033a08d400d83b300f20c0c1b68aea80f31c1435786fd032a2b3a028c6fb0df206f45c3840b00a101a656a813906bd00360198041206e003403487c70f1901a60068041206e000c36d828b19c61b0403487431faa16cc49084c1059d01a602080030db600340788ce3051600cc5e486c1062240dc288806900f216cc49082cf09a2010a03cc04100061b6c1458ce3206e1b042a483b90336175c329822e80d3000c02086db001a00cc81b828b19c61b0403c81ab0b662484306818d059e134403490970c2a19ec295407980660104360800d206e022c2a4400d8082338c14580030db600cc5e486c1001a0c440cf9037019e02645ff80290c1632ac03c400d8082338c14580030db600cc5e486c1062240dc067800d124216cc35a82cf0996134481a8078801b0104671828b00061b6c0198bc90d820c4481b80cf055612cc64f8d0306c22a8c0148c9d0b262eec54180790dbe1d0c65581f303d20d7c167834502da04ec099870b010213143218431081a197c0e78343053e0bac3cf879d0f46326c3e090b70e5a003408187a114f2029c0524103810a2c5c1e28dfb1bf2074c6e540a7986a0d92052c7a11a0a35ca006c3e9001901e6288807b008501060198003008205c4411900300f20f5c02840798066010480186c109d201e411b809b8d82400c1d88ac680f300cc0208003072e327c51780170902020407a8559075e13945fe90a30d520e545674041800600cc02086b3055203640498cad00f2067c04c905d0136182c13583e502722b5204dc6fb0d5e1a9c35883b31e6645cc2d24079800600cc02086b30552036404980d50e0a1bec35387030df21bf4358809b1faa0e3c5c387e7027201e487a82e88137000c01980410d660aa406c8093195a1bf43f3813915aa07cc0e440938a220f0a020c0330082024c3c683e51ce204ec2db4099833a06945604093808200cc3608e1f08c1012e00b86d711990106019804100960d641af83410e22032409d8972811704ec616404b80661b0402580878666118203dc6c10c22182402cca65193d012e62d80418066000c025804104de09cc03d82a901aa0e3c02c8cad0a221b040218c2f0a861ec203dc04104de2e1c81086b70d5a1ae40a6804b000603d402c8afb195a144452c87fa80b31a14020c04b0082072401982a901aa033c00183430d820a7c0e78c9f03e629946568dcd13be144402c820f201501660ad908f161d010602581c905221ab400181f30dd20102025c0330006150406c87ab2242042c154803d04420e641b6826d05222144570878680831ab435c8ab90ff500ce001804118ca012c35982a90066016402586b3055201040018c65014a1cfc56a809b0115016602586b30552000c0208c6500b200ce0cf808b04d60f94857817308b200ca02cc04100961acc154873f15aa000c35386f90df601e4803805900961be437d90070d660aa401c80030082319403d8099071e0bf203dc6f90df6401c35786a7011607cc76c87490bb2056a02cd08f1c25012e020800300b240dc671804b06be01ec36d828b0d82271c0cf8087160627842418b650c3e0932043cd3113a501ee02c80030db60a2c020804b00f60b3c0c3903706be338c68881c1010e2c0c00b84830afe2c1a043c6c113a6034c4c3801a80f7000c36d828b0d8203cc4f0847713a6062c4be404b8006016436d828b0082012c1aa807b01e2274c4e38d308097016402080030d82012c03dc6db0516338c81b86c1182e278416781e5184e1b2c49685591691012e29c89d30096108c385405980820e94020800318ca01644e3819f20ba1844053807b06be07441f38087072a078478685ad1d1d01ee0208059034a1b0411582370f52024c1ad85b7054e01ea049c6c11f9101ee1ad80df0166) (ReplayFast.packedGroup 6 0x139c04f833b017a1b0405782a90336068c3568291003603947ea86e91bba17944ea80f102e6040c1bf8aab1fe105ce63289d50d6e1acc35c820709ce0cec078853b0bf61d32078c6b900da05cc07881bd8c8607f20b9caa7017e30c44b0886481cb02bc15482910336068c00d809f017a000c28680f505521ab413f86b90676275407280bf02e6040c131417380da06f2072c55502260dcc27240af813e02bc36080bd01ca05cc29d822f1bba319404f8003050b2aac10382d91fde46147418910845f1be43b9417381ca02f46ee8c65018a000c04f86c102e6181c0d180df002e0eec273833b13aa35d42bc810f036b17ac5db891082e7039405e8ddd0006081c04f833b0d8206d432181fd02e61d6466e41fd8df62bf20dac0e51bba000c273809f03fa2a9c06282071fde0a1441a91850d2a1f94249891082e7134c11a81b502e507f604f81ef017a14c42b981851062004c1c241b5954e3fba0b9c5850b3217b41c58b1d15b60ca45a040e58006027c06284e7067602f436080e502e6077c52b87591292245c08a86cd140905ce05e86c10df204ae31c8cdc81cb027c28684e7017a000c06282070246039455b4123954e041448b8f91120d04162fc88c480df07bc19d86c100de0a9c01a815b0c12275476f8ded1d5604ac0a5409f833e02f40fe809f0f860aa204fc1fd017a14e4001833b0d82034c06d8cc3095208bc1cc817306da027c0188175024615940da81050e9a032c32141b5821e06d2091d08f02e616c204fc0bd0a7207f40698cc30952036c11789f302e6000c360809f0246043c0658104824701bc09182c10e9a0a6432142c1820a0a662c086ff02ed027e06981fd017a14e4001833b0d8231944e9837f045e027c0b98817154e275414c810f03be229c4378c7d120d0a660ad86091b063d7c1e48f64845f0e441c241fd817a14e400186c109ce13fc282822f055229840cd81a30d720a441bf8a771486308c0fe810f020b077c08241fd85321b340fe42999e62055a117c0bd0a0a14e41178003017a1b0408781df10de229c555820708b2104c483413b819a04ea117c0bd0a0a000c0aa80d3070a000c05e850509fe1274273820703c22a9c14c86cd045d0a662fc8cc884e7000c0aa422f999225420bbc2110ced02f60cf80bc82e70e7c5b841078d5a334a05ec107017a288c05e810702ee08bc15486ad000605ca117c12d00060cec0ef81790d822754117875917f6068c06f901f016a1b4c15081611db508be45388e111a6282c4a44177817a041c2888273055208bc0d18a01031e1444001850909ce081c55581770c520b0403391a510ae0a6465185e512c23cfc48942c1867605e44ea8c3110e10a66302810084e702f4288822f04e50a1689985f5106635f4406859e84e702f408381a3242a1b04001851101be142436981790246305c6ee901e82ef063c23040bd820e02f40018c6a817b000c05e81770196041c0ef88e111a60a141314177800602f40838177055209fc3568fd504c7077c4ea88a711c21c944a44177834602f40bb806f08ba019a0bbc4a3017a041c00181790d8204b40918c2d0f6205dc2878fd50da2328a0bbc1df03262542091c33b0eb21dbc4e2877b025615a205ec107000631ac05e40918ffe190c04840bd9352066c0d18c2b0246066c0d18f95017a0522091c19b034630ac00b8f95000605dc226806f024614cc3988a770a3d05de001819b034630ac7ca81070d82129425181770d4e1aa40e481550a021c2c2fd864283931b448504177894a0a9c001819b034605dc6158f95020e081c555833b03be1b040e481550a02098c3ac802919322dc441d890b1b023d5c1e28f5c84c7134c11a81d38b0a44ca0e4c00306761b0450786bb0eb2260c6ee875c82ef30ac00b80f482e740ac0aac1df12a1041e0cf815502e6063c065815502e6068c0bb81030552037c05b80b318f2005c4f0819b0012000c083913f03a5041e0c781a302060aa431c819b0df2000c360803505320c2c0838cbd025a11741f58043082e30b20c7c5090a221b4c7ea4173834605dc08182a902aa037c05b80b318f2278431c819b00061b041398173227e2fec0d180df016e005c001833b020e063c15081c8831f1b4c13141738006068c0aa817702060aa406f80b3227e0554001819b034605dc08182a901be02dc0598c79031e05cc0e9427381be02dc0598c79002e18e428485110da600d489f81071f721392081c28d1402054c081417782aa05dc136c461049b181c75f42378bea17ac4a042358bd6134a083c1070eee065a117c1f51d7d05de0d1819b02aa000c28889df08c205dc1178a0100360aa405989df0a2201bc0bc913f06762754088cc43022108be00b859301be1c4432683eb080207220bbc1a302aa1444230863702ee277c0cd8009000605e436081ff1402006c154803501660a640968fb70812010c138822b83d2083a0ffc0170b26037c15487110d5a0fac1b98c8682ef1be436089e107c21ae435686b7051a280407c8c8706e61db20b9c6c102e6280401a4173802e120406f804b0e22063a0aac9a902e6068c0cd8c2b02aa18dc04881fe82ab1be40b9863702aa066c0d18c2b1f2a000c0f0817703a505563a6860702a907fe0018017051a047a0bbc1730336068c6158593002e3e540f083eb03ba0ff41b981ff0552)) (q (ReplayFast.packedGroup 6 0x3bf430c85b50fa62d8a055c0f90a120a8405541ef959e160c2cd8809104e201c891838b17462e7c5b681ee832b00240ca8460844317940048461000a33d40cf8129000608841bf821c8443000c004800508c233d42f2819f02521eac5ad838b043b134c55584cd196620341108833043a1f62110caab162a20ca094c005025204042308009000633d40ef833b1bba295c110836b0f562e242838beb0bea3d92110c5dd03ca28e42878f3d1ece3d943358bea825311840048003000a33d40ef833b0c0a295c094804b06d60ecc44b87ab1712141c0a980b51eaa0e2c5ce412980060024002846119ea077c3028a57067604a4102c36d00620812094c6050b1e004c00c87ab032a2b3c1be8487025106562a18194841328643ec8647133107be5748b9f10522d320c2c6b9142105f655385f9226a276481e883d12ba414c0c2400580060cec0048005009600c41048c9f06d61eac0be89970006077c1ba833b0cbe0ecc6ee8a5703dd08260048c9f00120014025844f00320dac1bb87ab08c208241108fd50da2199a110c00303be295c1ba833b03de0ecc6528c2e8413067c1f541ef83de04a2025c373193d0016001833b001200141048031132e012a0c3c8330e8e30fc406848c8097082400280090096061c6ee865e834f2aac4ae87010f5a069a0c3c17d007a08841cd801906e2067c06f417d912e327c0a1c59302a60262025c003067608240188009000a150c360822f0ca2077c32f885714ae061c2168009000a08841048543000605f464f8143002e0dbc092804b03dd061e00487ab193e0064009858f159e0df42858b89090e061a104c0050012082411587890d4e3f52115c0090006001464f83f703be0db43d58a57041218f419d851113be336c32842098012327c1fb8ed8800b0024002846103ff032c7ea86ad055203640c741ef910e11442b141e180fe19920b3c6b90d6e0df464f400580120014230867902cd06ae2c983ea82cf257c1ca89a9008500160048c9f033e00142308013002e006400480030a2203643d5854106e206ac652914302fa051a002c461000a059c13941b18cca306c651409d94ae2d6c1c582de800b067c0048c9f06da1eac22580050a1202720d3ca2515dd06164518892800b1b04647844b0012327c002818505521b5c0d38679000608240968ca2834f112c33241858026006464c872f0df2101a002c009193e00141b6844b013b11842318679013a010a002c005030a112c2b141858d5a002464f836d0f560de400b844b0ff6063c6ee866482f710048b940058012327c1b687ab0a121ab40048c9f06da1eac1bc80170032112c6478c93080e18843fd818f1bba00120bacba31d462e7a0b9c2591499055e37a8b90829713e4419880d02960b748c28b4c82972b6c2f68ae8827f195463541318c12056c3ba41298a0e2e242af800d1ec5048e52b8b5b022a17e41c584990fc61f9440688430dc61a2c2cc411f909e3cfc7f888050716236a08aca5709f22d6a088c401090a0df2082c0bf1ea903d605f918517ee2f6a06fc21108e902fe1c4838b16e902f6226853303c2147c1fd8e00813f07841c2409387c203e2037c8f702c221c4506893c80cf024c77883511e9d00264d480bd000600241468711033e068c04f8067019601bc81586ab0a7212a41bf86ef0bca1684404882711ee22a4057cf93129d027e004828d0e22068c001806f00121c4406986c103361bf414680bd0a72019c0d18f95095225f455a81dd0ffe03140cf80030d860dfc89f811f01fe044c04f88a7120e04c4437409f82ae413c46f813105f5019e004828d0e22068c001806700df037c059913e80cf00240cf80bd00061b0429c8067021e31aa033c0bd0ae6002438880bd01a614e414681a30336067c37e80030d82337408f8831086610643214009833e02bc03382a90d5a40ac0d1819b013e000c037800902a901be00180670552068c500827f0d66066c057809f067602f4360806f022a275405f826101e334e47aa40bf83fe098a037c003067603944ea814b017e09847aa806f03d20e2c15788c6817f1ab4083864f1786056c30480bf17ea04a46c183cf00dd039614880f480cf027c5ab81ef000602bc05e816900ce31943778bfb0196423c815838503d207cc35480e502ea15f40bd82110cca061459a828481cb319419d87f1041d019e001809f16ae02bc19d80bd0d82019c0ba857d07ce05ec0508a730e1603947d880430cfe1194117815481cb1b0407240b59ec23c8c30c8f6680cf000c04f8b57015e0cec05e86c100ce116422b806d14e6423c4ea80b50a6215c456c811104c203965e18fe509c60e1454e8fb6816b1164360834f185a010c7db81a71f6101be7aa8d7f07a23d92033c003013e2d5c06280af067602f4360908f13aa1d64033853b0ae2039413081b109c63f941c28ff90169019e001833b015e027c84789d50eb22d5c05e86c100de019c007838480cf116c5ab820701be019c05b80b30296310c13080f10c72077c4a489170d9a3a92078cfc709ba10ba037c1a3027e000c19d80af013e423c4ea875916ae081c05e86c101be03c42218fc7069e190c03783b704c208ac02140f1816e2d5c0628185024609840d884e31ff2137a057c19f015d03960e288d701ca1c1c4b0891681cb04143918918815f02f42bf8003040e) (q (ReplayFast.packedGroup 6 0x190c00c82170832005c07c88d503d2088c32f894b05620acc73b86191d11024e5ad84d30f4a2c9a045c395027501ee01480130cbe000c0ef833b14ae04c2009c009193e002400982a901b2001403d86f9119218e41ca8c650336067c014859302d60444004801305520364002807b0df2232431c8c650052066c0cf859302d6068c36080cf011603c4377408b8b2618e41ca8c6501160df435580f12055022e31c86f90a7a32641fe86e5084e0a6203dc00900260aa406c8003005201ec304808a80f7002464f8005001214f4009819b03460aa406780b50df2000c06c819f067600a403d815b00d2024c67a8395013a3d6205ac5551061027605f8aa702fa25ec0a54093822a0272009c0b5001200a435b8c9f00260a3c35c80050a7a067c15380930206100408082f902d60e540b34101801200a464f80050a7a004c049819f02060a9c30480690c9207246018fa703f103c6092857f0e9502d60048c9f00261ab4002853d0086024e153819f0522040c043c125227901a60148003010d00a600480291bba01a4890819f0126098402440938006002403491211bba00a40cf8c9f027e024c05a40e5929a245c453817311e902d61308917114e23d44f38930812700a4798800900d244844a785ff123101a60018ddd001201a404982a901b200a40454093801201a415480d90052067c0498003067637740f482610a1a0abc46981df193e00240028003067601a4014819f012607cc0f48ddd05520364130850d041e05bc0d180cf033626f467a817680d3002464f802900d200146ee80090a7a000c05a80e5077e022a072c0b5033e01a435c80050012387407283c71db2221c07840e581ca387205ac0690012036401480031bba022e130850d067627540e28f6480d3002464f86050522000c19d8029001203e4034804b06d617242e187ab04c2143415780b5051e1adc3568e0d011618ec1084069852200a407c86050d6e1ab4001833b000a0024034819f03d21dc407281df01e2040469282610a1a0abc46941018d8206f2078c009033e0a4400986b3000a14f436081250f0e0504565913c81cb004c32d8103084e1d3c11440698522000c3028009000a14f406c806902aa33d41ca8185012e10fc38b8401153101a63028029001203642868261052203e4001833b0b8a0abc03480b583be234a034c0090c0a00a4002800301b2031429e86c1045e0cec2868261072a048c078402980121b0401486fd051a1c4464f81a3019e2992014c0090d8200a4154819b0346033c05a8c9f076601a205ac00900520aa406781a303360014632800303ea0cec360803500f6077c52b87588053002464f8009000a1b5c35c8029052204041d9810716aa02d435986c1025502d61d981010d660e5c29e86c1072a10940c240438226155464f8373192500a60048c9f0052001463286b70dae0ecc3b84029800a170c14886b90dae15d4072857309c9001600486c1000a1bf414691210e22327c0cf80c50192164c014813f016a18dc31683db1932010c0ba86dd0196139c4858195124e24647728932832b243c28e892882eb00140049121193e1c44847819f0192164c01480b50c6e18b409f840306e6063c271404386da0dcc301810117a6177428581e7008504fe08d8537090a10042964129890240ba05ac0050012067c0648c9f005233d4230408783c245f40d8402980120014360833300120014890826d000a00243608333000a00240cf80c90d82000c0438657027e0cfc002828d001244844ef851100061c443d9830b010204cc13889d70e6900160048c9f033e000c004802903fe0014094817503be295c55580190676085c0d3837f06da0dac1b880b517c616142f58195189d07260158af6816b04042ec81c9147202d44a441a78032085c00181df06761eac1268a57034e04045d2838b17c617ac7ac41a79712141c7aa81a71e4505d60cf8152825300a400280030bca181c301819f02a6077c555812906fe2f8c65981951fdd04a601481750012150c0cf8003000a054c0ef81290c0e0cec36087ab174a0e2c6688c2c834f0e2c055417580320024014819f000600140a9821703be04a430385e502ea0e5403980d90552450413f80ff167e347440382ff032b292c528417583be0cec3d580bf146e3c7a0a9c013002e006431b821110d504a600186070c06179452b84d303be18dc2c9862d06da1eac08a8b5b1d5240fa014c005000600242308cf50252067c0a9802902ea0dfc0ca81ef046e069a0f7c33b1ed60804792419589a617ac10e4175800a11840048029025206543d58cf5033e054c001833b03de05d41c58f591e3e08062f585f514122f620f7c00306761eac7b58f5b071617ac488419580121eac002846119ea067c014812900062d6c2698aab071608d47bd8cb304123fba014c4610012065401441a7955608247f8419580060cec10240ab973a0804591402981560024025800508c233d40cf81290c121eac11085e502a62aac206800306c20cec0ca8f5b1e3e3d4c10481750c3210dc1f487d122a600a44e5896080530e8420286c1039e1b4c01481f303ea0a9c79c8d7b1c7a023485f4195801200142308cf50f56067c001838b034d02ae001833b00121eac230800519ea067c11081530252179400b819503e607a405581ef1eb63d4478f8f531e72) (ReplayFast.packedGroup 6 0x195c2b140438336068c03a80050df217e414580090d82010c3a28593156a40da021cfa7179201b40f381e903ca068c0cd86370df240dc02b8003179205e40e780d300862b642af890b00cd01d60f381e9000a068c0cd80090c6e1be414586df0d82029c38880b50e8a01f4059830f1c2e01d205ac39516e5029e36081a3000a0a2c37c819b014e1d1400486df00fa40dc360828b0df21d142c98637016a337410940a78012066c0d1809103ce07a45bf40a5a06e0012050cf1b1c0e3cdc7a680890302087c2154091a0260e745c781aa80eb07940f486868093157c39e404380361004113401380fa274400d400980060014145804301ca00140218bc90092139c14580750db640dc0cd809100121bf4045853300250026002804300ea01240488bc90006081c55590370336034c36d85f905161b0400481dd014e25f2004c47709ce17e414584a90e0a00246444091800a010c03a903701a6036c14586f900fa322203ac0750346066c0248003000a010c5e4875b0bf23e540488a7b0fde03e2048c0750086066c0d18f950092139c002903701222ad203ac1a303360124001800500862f243ad85f91f2a40dc0508075014a0dfc7f886f509e62eaa052c0430346066c7ca804909ce1b7c3c9812e80eb2f242739037156a1ffc36086f90516034c03e86bb0bf21b7c299878508020dac2968609014a1f3c0f3807519de0f2460640a5860e029203ac2c3061207ec82782fb00ea237a050c4e701ea2a9c0698f950eb62ad43ff80f9094e28fc14c80a102ed03e62738793226616145da89348027034c06d86c10036261c00940f58e76042c55a4043800a0a2c00186c100861b640e080770df216341f68cfb14e1010e00185f90086251447b87bf1012252c454894f104e1ef2061cf3f2266161449f40438092139c002828b0d821be402187110336068c2bb87450372164c583807c815704fc64f40438df20124002828b0d8215dc0cd81a30e8a164c64f80430d820014024857705161be40cd81a30e8a164c273812100fa02d406140438346001402485770db6010c81b80cf01f1010e36080050bf201242bb828b0df2066c0d187450b26139c055804300d102d605b8b0680f71bdc3488b1f00f62c92024c0050516000c02480b501cb1b640e080770df2163454f40b5809200145e480b4809300141458003009207047ff807716161be46814049800a0a2c072819b206e035406280cf00061b0407a80490dfa17e403e8745086a1b8c41e88090b361efc347801d8d2a1f7c249801c81eb000c2fc80f481f30a2c360882c81eb03d434586890d8a266489940f58dc630f441e88091432386c4cc40e5800a0a2c05a81c113c23ffa055c6c107f2066c06f86b50d5202ac2e540b5800617e405a86890d8a258c07240f1954e039681e86c51289036622882ac816b1b8c41e8809187a208470d896281570fc4005409d873e3142049c6f51799022e0b1909e810f32541fc82ac80f70e347768c6280d3242448c839312790076518801d1699016619f830880971a442498156808714c40db402989ce080c097401381b63042004c5832265001600186c10012001429e8013021e00a485a8c6a805300140098459000a002429e86c10026043c0218003067600a40aa860701963f5412486ab0d5a0aa44ea8059009603141ca84e7025a06d46ba405980060014004853d0d82004c08781a3008600a40aa860704923f5435682a9019e1aa4355819b0116006a014c19f000a002400980430a7a1b0408781a30336000c19d81df0c06377452b802901b230ac1df82a9227a387413f80ff0c8a23844a48301114d010e002801308b2000c0028c65001214f43608013021e077c52b8397033e2a0c0d1819b0676049c1ca80bf1e3e02ac02182a9018a033c02c80690a9628545298ab70226155484784c702660fec7ab8e811ea23b5c7f48159087241fc79c4069817e03d440787e5092e11bc498405999a21b0402c40438346067c29e86ad05220a9c021808680530e5428682610209004e01480130012000c002819f22421bf4360806903be01ec46482d30c8501ee07780e480d300a4009828d033607343888009211e000c0028491019e03140d1819f193e448437e86c100fa02d403d80691192091c0968395067e0c2431188d5013a024c0f980f901e102763ed809c81f31ccc1a8879081e3399c1598ec8816b00240098711019e068c03e8c9f00520a340018005092203140cf91210dfa1b04193830900f601a44648247025a188c1ca809303e603341ca837d0d5640ac273809d068e0d246aa8ed1078a3b3a04ec8e711e6239430e88ee81271ba465186ab04f626841be406980260a34004819f193e448437e80290c12056c36e850d04c201a46908f7719ea34e203dc0130e2200a40028c650c1204b40cf80031946028c13d40138012327c0cf80128097012c42a88868027004c00286c100f629140fe407b800a01ec632801700262aac001833b0052002429e80f9013a067c15487870d721acc13f86ad0dd20be446485e503d2190c049841f085a061442a812511aa1de41118b6b0a32246c497892b12b6243204ec00500f631940098003067600a4004812d033e27543ac88c90c86027437486ab0d52108c2fd409d8012001403d80030676319409680290026067c4ea87591192)))) (q (q (ReplayFast.packedGroup 6 0x19c200bc04f002e011e60481c8802f013c04e805508c20684195883b0102011c21f860303d210d41ca86df0a1e28fc2fc8a3d01ee005c08c83bb121636747bf83c51ee903de07b8b670746133c443890280ab027413286df0a1e013c02a900907ca12c419a8139215d0156027809d0dbe143c51f85f90c1207047de84b116ba0e8c02a837f024220f440485a082431b8c3638926813b1b7c28780050bf222bc089839306ce1b842a2898d1215013e00285f90dbe072404e81210db207047de816503c22ff436f82610c82075436f850d04c2163403b865b009d07860e086d91772227407b404f81c2158c0278e2716f5059632082650d7e054c3d482b5137e096a0a9c50f02a61b640df81c103423e544fb8c3716ba3ffa090c6df1782182204ec1c9000a17e436f82ab03d207d40f085a30db205dc7de809d04c2048451781dd0c7626f403b41218bf2059204ec005034206641328343039e086c04e81210a72077427381e59f2a05620eecbdf12ea077451e409d8dbe28fc287809d1216157c78c8f4b1b3a09040468e6104bd07860e486df0c120f940b182b883bf3f7c1af41dd8d8e37220b2c16517bd07565ef851712ea08fc29289a6839300140b5c6df0f2d026629f809907220fdc118842e82cb0014297816514d605aa0b2c51702ca13c42924113822623b20dfc015052a06fc52d41c594f6348c5534169873605a411241bd822e0c3a06cc0d90c5906ae032854303562b5a0dbc15313c506d64278697226506c631c83f3088a065a043c639010d04de2a1842d026d06ae0b6808107e6225c8bb8cf51d4d069e31e846883471a9c238419f80323c9a0cdc61b15ad01ae080806b024906566a18c8a830b161409841818072306406e417d93e6307a0bbc60302a105d636f80a50f2d05ce4b7831914c504a6002812882df18dc30189ea82d7001454b85f3150d059e27f8c3282c728bc43040e38f321a4c7f8407b8d1e01ea021c04301c5056e73c884882b312ac1ef82ed0951055e299831e82ab005c60940998b2602620a9c47b0ffd052e3b88610827f42442ae413b81a20852045c08b0e8104c637a84bc825f17d417a412d950e17b4559412b992208e4274412990ba0c6445541238a7a317404041218d7e1be431d87a8822b2a041c68a8e82270b8c45b41118db603cc241916a82172e9c47741078932337c2e38868820b1b1c3628a9b119d00a688582e5005101ae0358c90820722ec18a8b3a820305c429e8c7a80970a4c19b884719f2012a07fc9550b220c8c32e4025804a006c35c83b309c903d623b864b07be03d207ccc59083a11dc27f80f581da2c1c06e40f1866e0862072cc8b1289036e58d84f708363caa060c0c11111034e1d6835e818713ec45b40b584ca096a059ca8d14fe0e1c47540ab8a4a25c2053c0a706460c8442d40a7911e0c9442e40a5800a276c47b40438006010a050c6f9105d027e26780808123033c14586c1033a10444be8727112d015e4c380568117001436089aa80fb00ac45340778b1a383203acacd10e501c61868c5680af062c03840498f7e2cca021c04305ce458a021c005139101060d2819d185500ae27d889e8053220c278887e801317d44b040058d8201240148c650012327c00286fd051a04a40cf8056800b01240028cab009200a43698003000a0a2c0f4833d0595002600280090092064c014c049005200141459037019e00aa014c005014a010401480428083012436a80408053012400290350a0a00a2021c0490daa142402181e9197101be29d822e80cf121c1fa883b110d015e2c980c880571b540154009801200a44a8404980122542021c0050516278416740418516034c015d0cf14b500a636a828b13c2433c167401f80822e1200ec6f70de62ce2009d199149100260cf80030012004c3018077000a1b640e085da802700245e0801f000a1b6c00e87110516004c80880b30346066c00d86c10dfa327400485210116044c4be85f90dbe000c0158533086600a42a280330d1201ba00fc009074a007a019c6e3107a20242d08a3d0f7e2e0200fc00500260074388828b0346066c00f8bc9011614cc7ca84350bf21b7c0018a3f0a1e1b8c2548c3d107a0dfc8cb84ec8057001400e80130516284a00fc577002617e421a86e3107a2024019401d80062a240098aab0bf2030a009c0091782068c0cd80090c6e1be400282ab0dbe073c00f8043003a2f24036802b0e22015c0698013147e143c096804880970b24185404996ba058c024402b8336068c00e8f95000a2f2400f8043001218dc37c85f90006081c81b80d300ae027c51f80f0803b0074002801f0086000c033401d8dbe001400f804304c200ac38880c5086a17e400180ab0dc620f440487df0096166c3df801c80cf1b7c13084350bf2266c61e40438346066c37c828b0d821b6c3a282cf0b2603cc1c2402b8012066c0d18091003e184c2fc86690dbe073c03382610a1a01d40fc802b008501d60048005003e066c0528075019e0e1433c815280eb18dc14589e1059e084435486790c5d019e0f981f116e5010e10880a0803f068c0cd80090c6e1be400285f9051619a400186c103ca07a40f3807517923e5403680430e22015c61580d302f2164c64486bb0586004c2af890b1c123d3c7788f691b46007c12181d4802718dc29980131062) (q (ReplayFast.packedGroup 6 0x1de48c89390bd6092c03b40f381ca3fb407981db128a253c0978926813724f404d894e81e7039436a80f301ef40ac282891881e7246407980f5921624f449989270dea13bc81c40f381ca076c07989450bd624242f68389101e1f3449e8f89124d03ce23c883b0b9503b61c483630bd90396002879680fb0a5c058807c81370e2c04d40db9576179c55840d988da13ac8384071864626dc4da89b90bce01c2061ce5702e503063898a6d0646263a042c38b010902f605e8a03062e29b205ec321062a286a05bc38b00ed02b637b818680270e2c05685eb002502b65e7838b014b13d404c40a38c063862014c6d9038200a204ecabf06362dba044c08916d901765af81b100b9026e0468835109e1f9440290610d2a17d42cc4099830e1a3c3488c5f0b3d0236347869120c217d415f407789ea061c659869100ee203a044c825070502162fa858b18fe3b4c27a87cb0ffa209c65783d90ade19cc046834d029e4382034c833109e20343f080850f1601a2042cf0f174101a67878b9880a30e24331402f8a6600ba00ec2830309004e8cc801d002500ce419880d0f7e06d4558402f88f201e2015c6390b960fe406c401d803a0212003c175000600bc0198d27005605d401784e7104600cc0288007014e17e471389330dea06d2028c033005e00ac27385770a62155423f80ad09aa0202019c007035205d4015802f09ce208c0198cf0805705d4001802b166e00ba015c02f018600bc0348051000e029c01585f909ce28fc49986f5219a1fcc0da4069805e01a4003802a80d300bc02880c30a8217e419084e7147e24cc32586f500d1014653a84790a6600bc27383df0e76014407683a913ee02c451f80f500fb07047ff4051805e001c36f807d005e001c0ba8d2909ce1e141bf873b0bf228fc3ea805123322aac042d0cd117500be00385f9115200bc460405181a2035c29980510bc220542008c4102660d7a034c0c50369011e051808108ae09e2019c6db083a316406e829701e60b3c0e080f8805f0c845ef40298c06176a003c00700060294003ca7502d600a400383430bf2073c1328a2f03320ad4801802f0c8218ec5a980f10066038471382ab1c7238cc00084d70f1e454c8ad8d051c5a079c0428d34806717e40b58029056a0cdc017863b0c820994801816703ba139c0d0870903320792017c16b04ca0d7c003802f221a3862017c02902d6099480185f9000e00bc07082b5033228bc0a8803301e2197c5f4825b0a761c2c7138c46806700a40b58265200617e4003802f06be03842fc8e27188e1ca42bd85a91cb500be132835f056a1afc3d4874910364642014c16b006629d40b580690052001c0a8867d01323864017821b008e07040e785a3068617e436f82ab1712142c6808cff1e9a3c6c12081bb22b61e3c12f8e2b01123bbc1b48e068133386401781510dbe011c0a9846080d300a40b5800714ea077c70c403384ca29d2014c16b14ea0994014816b000e06640198c7300d206ac07882b480d3190463981a1033205442fc86df0d7e06dc7ca850f0db601a41ab8845066e026c06883ab01320862034c6bf0a8619040d0819902a202dc03480bd0b9901a6320844d013204cc654403382d600a42fc80690d7e150406087030c760d641af809d0db611dc019864b095204cc0ab916b057a015a019c4e701ca00cc41e868b0f69027621a809c818300a42fc816b000e01a42a086bf02a217e405b82b48053001c0b58151005209940b5899d06bd02f60798e40816f026c38540298bf2030441b80b7032a139c01486db01b61afc325869b08ee1c1401e81ac816f221417288b8813b28fc0194047838210f44fb80470b9901de3f2906080b71b6414586c11606278405b8fff059a17142e485bf208a2d3a02ac6db0516278441582ce800f001c00180a5000f001c53a404f85161b0436c89e116063ffc05b85bf03ce2fb435d4017866e25fa003c007002e058c0e44017800e005c36f860903922ff41329003145e00140b38395034207040408559076a1c3c58485cd09122b3c4de8ed8808f03cc7ff4007800e2f040038603002e072436f804f0a2205541f290090db617e42e68481008e0cac26d8080808f1b7c4ef8005008d013e0e480071ce20f9415c833522ee02d2023c0e517be20f45358025901204b2003c1c9002e001436f860903823ef400389df0a2211840d081f517da009407985cd09020ecc7d0848922e62b24228832d1dc22112012c1990c123ef40e086db17723ffc5b386a5052e013a003c01703921b7c30481c104ca06640d08461008e31cc0db8025099203cc2448b09000e10ec09d404783420664002805501e6173406e844c804b15040d0819908ee1afc30481c10db63ffc5b386b3052e27dc0238025076629dc0a584e102763f9c0b6805a80ab11dc35f86091f7a070436d8fff16ce1acc14b89f717f200941d980bd22e6052a027c6090342173401283b3029645cc7f3832d02da017c0c140478c1206842e680250766052c567817b078d005e0278047009e005c00286df0a1e01541328c73033206840db81ab00ee1824804821880ef3ef410c4055947e013c00b81f50dbe143c5f68641000a17e408982f30dc20e2c02a8603020a042c37185851bfd015600286df0bf2182420786d903823b4c63f8645107a01dc3718fa90d1a) (ReplayFast.packedGroup 6 0x46005831b11ed00360058005000e0034008801304ca0ad4801833701810046003800b001a00440028cab206a31942f285050096006c4ba80c314d60364055401ba06a1af400d4011800a004400982651a46400c060401399b202f419b85d112d225e2008c6f9000a40d4009808f01fe01142bd8190801b002c0028007001a007c00888bf0016003400f8011000e0c540108337167d008619182a3062a0044132821b0686073c0038357167e0a4c4238fbf1f7a07ec077865f00e2045c09981350f9e38ec72180010486079c71880211a6d00460028ddd195640d415a865f008a17942738337002205740148aaf0ade00943fe4029862a00a44078803005e15bc597402f80522024413880f100600bc2b78b2c805f2db4081402998ae012200fc005003e001c45f801f00160c540068d23000e238200fc00d0c76348c37c800b000a1af46ee8cab206a064402285e509ce05742ab801f0052161c01687eb006600bc40740338f7e04542d0402f8fca200c2b780b28053348c094401f808a064431d86f904ca086c1a181cf062a0a8c1918a6b0b0e00b409e807303ea07a458e80011a5638d47148021048238c2006c00b003e0034005801f0daa00147fb87d4803f00140038abf000e42ca006c6f90016001404787d48017019c005816301be002c03386bd206a0034009801b80f201aa009c171008a1be42c3805c801b002c03390350a0a001471390350a0a139c65585e518ca3774002801300960032009d0350a0a139c65585e50df2023c00d801300f6258200dc6f9011e40d42828cab0bca377435e89a500de00a2009c6bd00dd002e03380070036002c085801f1fda09bc804900514ba0cac04080a300262f9431f810500ca047a009c00500262e9200fc0670216002c00d800700be099403b8a5d109e201400f8fbd005e245c019848f17ee2522019c84f100a123406280991e920dfc45a8906805f213c3ca80050e3a018c017803300a238da019c84f0f2a20d43f280050e8e314c34c837f150a00cc554402f952a0944591401f8016001c033810b00ee2974427880500be099400d8baf00d200bc1bf80c51286020c0198e1b003d00ce29b8c7300ca225c0c48145034215aa017c005005e00ca03bc05f00ce002c00d8ddd19560ad432f85e5066e0044555802880bf001c02f895080c7001403e8ac880bf40d42738cab0bca3774085800b01922aac00d884f100a258479f87bf172d014612888e0801b2aac006402f805e3152008c265056a02d4320874d008a041402f8838801b258438f8827036a22ec5498b6d151d002e00d8067000e00340058fed0a22004419585491782020461782f71dd2133a008cfed000a03842d5801113be144403140119fda00142d58fed20121c1c31b816f000a00cc2f2869f08ba1d82005c00d00ce002c03b846100ce002c00d800d0022001c0288083928618ac4a18585012644ca028c6391f7a14440888125203226f404083f305a100be06d884f0f2a20d43f286988023049c37c8cab206a023c0084029909e20147f887bf00a1004655384e70bca0d0c61c87fd104e258448782451229002e0038951001a00446ee847f0db61af405b8461206a1af423f8535103a31e42e580870322153457383390015004600d80070022024c00285ab13be245c1c587468023006c033898b008a1184862903509ce32ac2f2835f04a620541f98639032e19145538c39104e19bc4b08ba2801b019c00680290a6e0044087832b0d42027a008c46100ce006c014800d000a0042014c01b12ee2e24285800501c2001c2d58c45001a00a431b802f00c702fc162402f8df240b2014c01b12ee2e24285800501c2001c2d58c45001a185c230400d8036019c4bb8b89000e00bc00680630a92020c014814c8107024c2a188350fca1fd448b82f11261018e0ae89771712003404980e4805f25dc2858b89000a03842d5855f001a396200dc0df1fda118403380df032603ec02586d5037e377435f853f00c611e400d813f005d018e29f806701be1b540c981bf01f6020c0258cab206a3fb46ee810b00c62b44291865f037e03c435f835504b631cc045410b80ce037c65581f31fda28a2041c0df00ce064c04140fb81be303c06f8fed08c103465539132810732ac04180d0814709bc00281770c06028c32c81c301f5041611e818901e103962b68bd681bf001c4a8402980521182068c8e9224901ae632804b20060cac132881508a601aa03cc6fb20060994589404b866e0ad4025406388fa126c24e8062803711e4291801b00f20e4452740638ea2018c3c3405d98ca32ac0b89003065643140f6806b01a2048a008c1ab1a52050c008839b16be01740d883310a9100460a183f90022018c06f8b5f0d6a069c0b48bf50b9502de37c818a80ef0cac15b406781ca019c6328fed00ee076c0c98945020a179c05b8918820b24544a382371d4903e6004838b0119019e07286d51fda019c81581db0a0a03d6493894f01e72464097894480cf019c07a40d18daa1af435a86b914e1026e6ae802e80cf03947f6806701362462033c0e51fda01dc4a788f70bea076c4a280f30f160dfc3c284e7127a252c379820b06a2212a00dc73108f2148c0688067003503ce403881312960e0c493407781ca3fb40798c6503b6064c4a2891900ee179c05bc0b71279))) (q (ReplayFast.packedGroup 6 0x2d1c12486e90da2226c44c88a105121f8c40685ec8003103400c801300a60104002806d0002006c01c8053081a0e240218a2f22f9010e002817d0eaa274c6fa8d1507963ec46f7400180261034020806d000a014c12480e11c4e0002020c88d05b60b5c460800311ed00e62d58c288027004c01ac00711ee235416d82d500472304002888c8027400c897853d000e01fc21f844508862ff422b844100261744411905f007230240808a7d0682045c18380410dd200d435186b50046323201acbfd09ca143401680351fb6035c33b86428083004c2e8807f17fa00e46048101000e11141a0830708ae10fc29e86a90046068a01cc013000e000c0ad89510a7a004c00385d102e2417c801804700061af4124819a8027012422b8bfd088610fc03f853d000e006c5a38249067e1ba401886ab0d5a1b44293804b04fa072c0e8804111920aa401c801300860162025c53d087e006c37486d1000e0cfc01886ef0afe092435e804908ae01fc0028ca3033609ea024c07f22f9010e1198d4e8083001c6798ca303b1006e00d8796806b05c429e84a509362b940a08137228500ce030823c804f009c753402f9bba007415a865f016900a620a8fb308c227cc1ca8dd7192e1dfa00dc005003500967c7863f17d1007e289855e803b181c0a8401b800e01d200cc0070085005e48a84eb1245004e43e887f09d62a9c43c887f10ee220443d887d062611cc7a44011877a0eec03f8f8c801f25141d38926801b005400781ae801717bc04440098dea2eaa003c0df0daa1af4003800b18ca40ac282801700120a2c00880188013009436a800b0dd2002400b86fb2056141463286bd1232004c2f284e713e234e42d0880f13461f9445988fb16d2219a004c0070042002c36a902b0dd2005c29886fb0bca14142738c650d7a093c006870b0322232c0048171200609a411c8123028e11ac06289191a7245b424a4009803a2aac00488b301b222ea004ca6b0036002200ec0c3155634e47f84009801221b200dc0c70369004e2748681200500460089037002603540f5819d0e5d00661458a1e802f1b5400586e90bca40ac28284e7003240dc0628919002e042200cc0250016006400d86d52056141437486bd049e00748018c9102560134032839507162ca200ec6d50dd21794815850509ce0e2c8b681068037002c36a80f680331b5481580070a0a319400680118516004200bc7e3101a3b32009c6d52056000c282805b0dd100460198c668017006c7e6801b0d7a0064009819d034a0a2c00e8035206e005c00586d50dd2243c06280070bca00447e7401d8036006400989a9206e005c36a850905421bb45f6804f0dce007a00dc017000e00640099037033a002c48781a5018a0a2c36a86bd003606e402a8cab019e40ac2f280a10023139c50289368017001c0098017003240dc0ce81a505161b5435e89770372002c65586012056179402a84e7019e028448c80c5140a252a005c0130032005c00889770daa002c37486bd033a06941458035206e001c06285e51f9e139c48c801d140a251a00ec5e50039007e04884608033009400980170daa006481586e90c021794273863f049e2f0400f88b7121e237469c88ff0aa245c44d78bc71251007e46083e502ba007c1c587390ffa15ba00fc8d9062a012200cc0170026086c0038019003e154c01485fd008217a4170802e8083017c170801d11cd00a62a9801f10f200a402089c10716021404685f500a1010618d80f910f9006600b903509ce093c00c88b70096243c46e838b015900660038cab0bca40d4273824f0032010445e8cab0bca40d4273805f803a22c2028cc3f0d2a313a020c051129d00761c58c7f0f96078c1ec4019938627744e7838b0dee0c540c340178026001c00b90370082006400e828b0daa32ac0c986010035007600b8bc9000605e400989a90d7a0a2c02090370032001c00e8b3102c2271200ec6d50c16202c00d40178026017c00380210daa1ba430085e52056139c0c9800707ca05fc00b9107038a00740318aae803b157c00e8ab315421d940768bef007e2a1a00ec945124e238c00e893280c724d446e891d121632d4494405f800e017c010c0211119017e4a78cab0bca40d427386d50326005c49e8051118101764138de50add014647186f7062a4512025c31511b900ce145903701aa033c2d98a5a8027004c00680070066012a024c049071626940e9891080971b5481585090516319c14586d50d7a40dc5c380d5082216cc0c682cb059e411426540338026003401980110daa40ac65586010bca2f240c9804b12d622a412a8161051630e43f487bb09ce0d4c19382cd00a2039c04d868b0d2a161448584bf123d014614582cd0176026c6e780d08097004c47b4049813226947f84033801a004c0198011127a012402588a5122a092c18e80a4809717dc12e87f70ce60e2c4138899063a30e2024c04916a217f4017838b0b42203c7909036809317dc44a88e704ae0e2c3fb403380260034003888d179223dc4b585fd115230e441380ae805f13d4473402989ea21f2012c011004323dc17088c0803f220c47682e1116d006e0e38eaf14b5004e001800c8023001c446400d800e06a2005ccab0c16001e0038005001600340088fed013900467f6800520122afc18a8b3e801b003400880051181) (q (ReplayFast.packedGroup 6 0x181c653401b8036009c02c80170032004400586070012007c4c580450006008a013c0190036007c0088027002e181c4c54027802e0114013402389ce029c02b893d0dea40e200dc02306be006400b826f0dd21aac008801b19c2118200dc0170036009e00f80030301008e00c801f002216bc00c801f0022005c6ee8cab03be328a00dc0191bba32ac00f801104ca006c022401f80321504011801f1956004401380410efa316a013c0190046002c00485410dd2068c65580030022139c230804d0092106441d8aab0fce00ec0ae80211182238c02b83150ad9008e00b8019000e008c2a080110016009c02d805900a60d6c016856308920d04034806c805b008c02c805f00c20152013c01900121b947ea801f005a1504008802708fa12742308049085201c40a240278032150401184af01ae004400486e51faa007c23080470095007e00c80230a82004400586b12486005c257801f06562134013402380321504008800b00461d34921801f002e0cac86d802780ae2fba011c019004632ac0088c6d002e0cac86d8ca70029008e00c80090dca008c00c80510c16006400487030a82129400380510dca126c0018039034208ec0c8803f056a009c0a28305009d018608687e680af23f449e405380b60194099816d00aa03ac036403380ca00ca01dc05b00ad00ce08e806c80630e1c27a8cde800b018c002806e801f0834030863b0cda19cc322825300660f8a002c06b0101000600c800f000a230400880010bca00c401d80a712320e2c071403b801215fc022400f80f200042f2800700ea002427385030022377429e817100a6174401d8ae502822ff404b838112b2190c007863480f30004002801101c207cc80140758c0e0002018c017006201d40028e268087001c1a04031818a2b94021907b006201de003905e808703145728053008610a413b400f8b0634e42cc880f0f9a003c1ea407580220062039ccb7079602a202bc06500ad01c6289812480df14a4499406d8a5a24ca035c55b126501a608d893280cf14dc49940658a6624ca031c47f1265007600e801880c30a6c0de405f9bd624ca02dc479126501663988932809b150c02640578a4e24ca02acb7d1265014e604801680a3181400b4027804e0a72027c02700ad0136013822e8097009c0454049804e0cca023c0271c3d010e01384e88083009c3d8403b804e32340b887e68073009c83c808a80473f5400b40138026008a015c005002d009e35e8018804b377400bc88d0027005c001801305b623da00bc8c105ae004a008c5050011002e0c980188013000c4608027002240ac35580090f260522004c00b004e1d0c00b800b004e004414f8009004a208c0708038804b002c0138011053e002481586ab0e8640d4015883b004a00e61258e48804b038429b80250a5100ae074855f04963dd2013c027206a0b5c46a402780561bba008c00b002240d4468829f20561a9c3778607007a067c01340118dde0b5c008802b8c0e2232008c281005616141bf800b00121bbc2f2902b0d861aac3a1859d10221e6c152825106461ebc4dd8b3d12da208c8cd400b802224f43a182bb0cd2002c1978011005640ac3558927074e13bc230841510761084293890b1efd005621184608023004441187430576002c1978043053e002481a804b0076318406e8015001e3a4415981cd1e210046411800b053e40ac3558743007a1fc429c82f902b203740af8015183d002e015902b0d561d0c81a800b15ea004457f8793025e2bba008c04115c604bc13a8aee801740ac3558011050200ac35482bb0e86249c33483a709de159c06684611eda09d41c5800a80230a7c16b80490056002481586ab05761bbc3a180470072208c07080110fe2012e0078e4e807300e45d840478f26011c0fb89e8809319a4015800905761bbc3a1903500960334024804f00a201342da80fd016239142ea8e4e80a307a4305404f809e01340f481ca809f0acc2da8e911a820f3c745404d8f8a075c1e783c91e0d012e15d80b8809303340248f831ef20f146d0404980923dc41e48d8c80930f041e78d96808f20fc256402582360092004c00900570aec4a240098e8600ac024902b0d5a031415486ef0bca1aac5c6873b095a00241bf8aa105463fc2015c0c5005640ac35680468057012c06580490086031481586a90d560aec140804d009e30dc487800b9746002c2c28b9f026200ac5c8404f809a012c0658460809b031481586ab1b36208c35682a91c4d012e44680c52056010c35682a905ae2302024c04900861bbc025860705ae2232025c48b05761d0c07a4049808640ac35680c505521d0c550804b116e01244e1846d03661f7483040498e860124550404ba0561ab406282a90916208c7134049819604bc55e404785522302021d03511a900be37c802e808317ac0764039825e243a012c1330fcd0086000893c80373f7c6514013800e2352000c00711aa004c438800100322d1c12486e90da2006c48088fb11f217ac17a401b80321ba435386ef09ce09245a3801b11820a040108841122a153c49140218032092437486d1168e03cc493401b800a0102000c0010033006c00380031a0d0006000840d00321ba436881510d4e1bbc00980070af2117c3c6802104ce009414340198dd21b441248b4701e9000600c8001114e) (ReplayFast.packedGroup 4 0x6a0064001801700020014004818f001621b400c8003002e0024000818f0016245400c8003002e0024000818f0016001c00984e707162344140875e80170064007800300120014273802b1c4e0034005400f80062462005c017000200945e885f5001500361c58956800b00340b8893d0032003400a81710006002428480050dea3afc2f280110092057400984e70ade1ff440088030fae1f7c390906d00362ddc51a800f173e0e2440c401b80622422002c16d00090046008894e800b019c0348004802b00542f28003001a05c40088919129e002c49e4015803200340ae80130012139c01088e30dee0c54425400d802e0044006800108c100361ad800d0092010a008c0170032000c0048001031d003600080168017006400484e707161ce43fe805c80070064001801f0036002c9168037208202541ab8009094231c42168fcb0085002e00c80030012006c250801f00221d3401f823901a5000e00580030019004600c802f002d000e00d8003003a09ac01e822c801b006400d80090942007c008801513161d3403b835a80170064004801b0942129424d837f003e000c008800b0b4e342400380170046029c00a898b1f9600a4006811d004e00ca012c0250031009e37a887100e63fc2011c0191bba)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok37757 : (runProg 6 (evenMask 217) (s37757,get4 s37757 0) p37757).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.H2 := by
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
  have Z141 := (m.sepC 3 (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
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
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z466 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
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
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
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
  have Z611 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z624 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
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
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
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
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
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
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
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
  have Z975 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z979 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z987 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z988 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z989 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z990 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1003 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1015 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1024 := (m.upC 20 0 [21, 22, 16] (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1034 := (m.upC 20 0 [22, 16, 28] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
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
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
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
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1359 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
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
  have Z1416 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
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
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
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
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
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
  have Z1680 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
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
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1768 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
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
  have Z1841 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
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
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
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
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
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
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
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
  have Z2265 := (m.lowC 43 0 [42, 41, 47, 59, 11] (by decide))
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
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2412 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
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
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2622 := (m.upC 50 0 [51, 58, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2625 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2626 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2630 := (m.upC 50 0 [54, 58, 34] (by decide))
  have Z2631 := (m.upC 50 0 [54, 58, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2640 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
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
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2679 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2682 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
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
  have Z2821 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2831 := (m.upC 54 0 [55, 50, 38] (by decide))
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
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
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
  have Z2947 := (m.upC 56 0 [40, 24] (by decide))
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
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3080 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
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
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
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
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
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
  have Z3531 := (m.bitC 21 3 (by decide))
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
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3587 := (m.bitC 27 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3627 := (m.bitC 32 3 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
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
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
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
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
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
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [11, 13, 52] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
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
  have Z4773 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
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
  have Z4788 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [11, 25, 52] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [11, 26, 50] [] 0 0 (by decide))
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
  have Z4851 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [11, 37, 50] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [11, 37, 52] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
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
  have Z4871 := (m.poolC true [11, 42, 50] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [11, 42, 52] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [11, 44, 50] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [11, 44, 52] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [11, 47, 52] [] 0 0 (by decide))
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
  have Z4917 := (m.poolC true [13, 19, 52] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [19, 26, 52] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [19, 28, 50] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [19, 28, 52] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [19, 41, 52] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [19, 44, 52] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [19, 52, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [19, 52, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 52] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 52, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 52] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 52, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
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
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [37, 50, 52] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [37, 52, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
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
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 52] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 52, 62] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 52, 62] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 52, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 52, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [52, 55, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z6004 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 36] [57] 1 0 (by decide))
  have Z6007 := (m.poolC false [3, 36] [60] 0 0 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6023 := (m.poolC false [3, 51] [60] 0 0 (by decide))
  have Z6024 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [60] 0 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 36] [57] 1 0 (by decide))
  have Z6079 := (m.poolC false [5, 36] [60] 0 0 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6104 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6128 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6146 := (m.poolC false [9, 36] [57] 1 0 (by decide))
  have Z6148 := (m.poolC false [9, 36] [60] 0 1 (by decide))
  have Z6154 := (m.poolC false [9, 43] [57] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [57] 1 0 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6210 := (m.poolC false [10, 36] [57] 1 0 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6264 := (m.poolC false [12, 33] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [12, 34] [60] 0 1 (by decide))
  have Z6270 := (m.poolC false [12, 36] [57] 1 0 (by decide))
  have Z6271 := (m.poolC false [12, 36] [60] 0 0 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6280 := (m.poolC false [12, 43] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [12, 51] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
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
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6420 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 36] [57] 1 0 (by decide))
  have Z6427 := (m.poolC false [18, 36] [60] 0 0 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6436 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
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
  have Z6647 := (m.poolC false [34, 51] [60] 0 0 (by decide))
  have Z6648 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [36, 43] [60] 0 1 (by decide))
  have Z6662 := (m.poolC false [36, 46] [57] 1 0 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [36, 51] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [43, 51] [57] 1 0 (by decide))
  have Z6696 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6700 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [46, 51] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6712 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 36] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 20, 54] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 30, 36] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 30, 46] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 36, 54] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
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
  have Z6910 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 30, 51] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 36, 46] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 46, 51] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 12, 46] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 36] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 20, 34] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [9, 30, 33] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 36] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 30, 54] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 36, 54] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 36] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 43] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 36] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [10, 18, 20] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [10, 18, 54] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [10, 20, 30] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [10, 23, 30] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 23, 36] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [10, 30, 33] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 36] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 54] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 36] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [12, 18, 30] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 23, 36] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 36] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [12, 30, 51] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [12, 33, 36] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [12, 33, 43] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [12, 34, 43] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 36, 43] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 36, 46] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 36, 51] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 36, 54] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [12, 46, 51] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 30] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 36] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 20, 36] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 23, 36] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 30, 33] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 36] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 36] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 36] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 36, 46] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 36, 51] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 36, 54] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 20, 30] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 23, 30] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 23, 36] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 30, 33] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 36] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 54] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 36, 46] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [20, 30, 33] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 30, 36] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [20, 30, 43] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 30, 54] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [20, 36, 43] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [20, 36, 46] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [20, 36, 54] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [23, 30, 33] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [23, 30, 36] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [23, 33, 36] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [23, 34, 36] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [23, 36, 43] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [23, 36, 46] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [23, 36, 54] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [23, 46, 51] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [30, 33, 36] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [30, 33, 46] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [30, 33, 54] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 36, 43] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 43, 54] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [30, 46, 51] [] 0 0 (by decide))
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
  have u82 := posOk (f:=f) (i:=82) ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mpr h82)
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
  have u18 := (R u82 Z864 82)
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
  have good : Claims4 f s37757 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z3761,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z1032,Z5205,Z1032,Z1032⟩,⟨Z1914,Z6004,Z1914,Z1914⟩,⟨Z2697,Z7024,Z2697,Z2697⟩⟩,⟨⟨(R (R (R u71 (R (R Z333 u67 67) u69 69) 71) u79 79) u87 87),(R (R Z4760 u12 12) u76 76),(R (R (R u71 (R (R Z333 u67 67) u69 69) 71) u79 79) u87 87),(R (R (R u71 (R (R Z333 u67 67) u69 69) 71) u79 79) u87 87)⟩,⟨(R u57 Z1239 57),Z5368,(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R u121 Z2123 121),Z6316,(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨Z2917,Z7257,Z2917,Z2917⟩⟩,⟨⟨Z602,(R (R Z4854 u12 12) u76 76),Z602,Z602⟩,⟨Z1472,Z5499,Z1472,Z1472⟩,⟨Z2271,Z6696,Z2271,Z2271⟩,⟨(R (R u62 (R (R (R Z3194 u46 46) u54 54) u58 58) 62) u64 64),Z7601,(R (R u62 (R (R (R Z3194 u46 46) u54 54) u58 58) 62) u64 64),(R (R u62 (R (R (R Z3194 u46 46) u54 54) u58 58) 62) u64 64)⟩⟩,⟨⟨(R u1 Z823 1),Z4966,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R u36 Z1714 36),Z5743,(R u36 Z1714 36),(R u36 Z1714 36)⟩,⟨(R Z2503 u128 128),Z6853,(R Z2503 u128 128),(R Z2503 u128 128)⟩,⟨Z3522,Z7828,Z3522,Z3522⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3824,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1084,Z5237,Z1084,Z1084⟩,⟨(R u104 Z1961 104),Z6056,(R u104 Z1961 104),(R u104 Z1961 104)⟩,⟨Z2748,Z7073,Z2748,Z2748⟩⟩,⟨⟨(R u104 (R u71 Z369 71) 104),(R (R Z4779 u12 12) u76 76),(R u104 (R u71 Z369 71) 104),(R u104 (R u71 Z369 71) 104)⟩,⟨(R u28 Z1291 28),(R (R Z5389 u63 63) u127 127),(R u28 Z1291 28),(R u28 Z1291 28)⟩,⟨Z2173,Z6428,Z2173,Z2173⟩,⟨(R u121 Z2951 121),Z7326,(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨(R (R Z649 u69 69) u79 79),(R (R Z4872 u12 12) u76 76),(R (R Z649 u69 69) u79 79),(R (R Z649 u69 69) u79 79)⟩,⟨(R u62 Z1518 62),Z5546,(R u62 Z1518 62),(R u62 Z1518 62)⟩,⟨(R Z2320 u46 46),Z6733,(R Z2320 u46 46),(R Z2320 u46 46)⟩,⟨Z3335,Z7654,Z3335,Z3335⟩⟩,⟨⟨(R u82 Z902 82),Z5012,(R u82 Z902 82),(R u82 Z902 82)⟩,⟨Z1765,Z5786,Z1765,Z1765⟩,⟨(R (R (R u50 (R Z2586 u18 18) 50) u54 54) u58 58),Z6880,(R (R (R u50 (R Z2586 u18 18) 50) u54 54) u58 58),(R (R (R u50 (R Z2586 u18 18) 50) u54 54) u58 58)⟩,Z3583⟩⟩,⟨⟨⟨(R u36 Z160 36),Z3861,(R u36 Z160 36),(R u36 Z160 36)⟩,⟨(R u7 Z1135 7),(R (R Z5291 u63 63) u127 127),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u104 (R u71 Z2010 71) 104),Z6146,(R u104 (R u71 Z2010 71) 104),(R u104 (R u71 Z2010 71) 104)⟩,⟨(R u126 Z2818 126),Z7141,(R u126 Z2818 126),(R u126 Z2818 126)⟩⟩,⟨⟨(R u65 Z431 65),(R (R (R (R Z4798 u12 12) u63 63) u76 76) u127 127),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1384,Z5418,Z1384,Z1384⟩,⟨Z2219,Z6504,Z2219,Z2219⟩,⟨(R u126 (R u121 Z2998 121) 126),Z7387,(R u126 (R u121 Z2998 121) 126),(R u126 (R u121 Z2998 121) 126)⟩⟩,⟨⟨(R Z701 u94 94),(R (R Z4895 u12 12) u76 76),(R Z701 u94 94),(R Z701 u94 94)⟩,⟨(R (R (R Z1605 u79 79) u87 87) u127 127),Z5598,(R (R (R Z1605 u79 79) u87 87) u127 127),(R (R (R Z1605 u79 79) u87 87) u127 127)⟩,⟨(R u126 Z2393 126),Z6757,(R u126 Z2393 126),(R u126 Z2393 126)⟩,⟨Z3386,Z7712,Z3386,Z3386⟩⟩,⟨⟨Z952,Z5078,Z952,Z952⟩,⟨(R u36 Z1820 36),Z5829,(R u36 Z1820 36),(R u36 Z1820 36)⟩,⟨Z2644,Z6900,Z2644,Z2644⟩,Z3642⟩⟩,⟨⟨⟨Z290,(R (R Z4737 u12 12) u76 76),Z290,Z290⟩,⟨Z1205,(R (R Z5326 u63 63) u127 127),Z1205,Z1205⟩,⟨(R u104 (R Z2077 u100 100) 104),Z6244,(R u104 (R Z2077 u100 100) 104),(R u104 (R Z2077 u100 100) 104)⟩,⟨(R Z2874 u87 87),Z7181,(R Z2874 u87 87),(R Z2874 u87 87)⟩⟩,⟨⟨(R Z489 u76 76),(R (R Z4824 u12 12) u76 76),(R Z489 u76 76),(R Z489 u76 76)⟩,⟨(R u28 Z1405 28),Z5462,(R u28 Z1405 28),(R u28 Z1405 28)⟩,⟨Z2239,Z6600,Z2239,Z2239⟩,⟨(R u28 Z3080 28),Z7462,(R u28 Z3080 28),(R u28 Z3080 28)⟩⟩,⟨⟨Z774,Z4928,Z774,Z774⟩,⟨Z1659,(R (R Z5631 u63 63) u127 127),Z1659,Z1659⟩,⟨(R (R Z2451 u79 79) u127 127),Z6811,(R (R Z2451 u79 79) u127 127),(R (R Z2451 u79 79) u127 127)⟩,⟨Z3447,Z7783,Z3447,Z3447⟩⟩,⟨⟨Z989,(R (R Z5164 u63 63) u127 127),Z989,Z989⟩,⟨Z1879,(R (R Z5867 u63 63) u127 127),Z1879,Z1879⟩,⟨Z2664,Z6974,Z2664,Z2664⟩,Z3710⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3776,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R Z1047 u5 5),Z5209,(R Z1047 u5 5),(R Z1047 u5 5)⟩,⟨(R Z1922 u69 69),Z6016,(R Z1922 u69 69),(R Z1922 u69 69)⟩,⟨(R (R Z2713 u100 100) u114 114),Z7034,(R (R Z2713 u100 100) u114 114),(R (R Z2713 u100 100) u114 114)⟩⟩,⟨⟨(R u7 Z337 7),(R (R Z4765 u12 12) u76 76),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R u57 Z1251 57),Z5373,(R u57 Z1251 57),(R u57 Z1251 57)⟩,⟨Z2131,Z6328,Z2131,Z2131⟩,⟨(R u57 Z2938 57),Z7264,(R u57 Z2938 57),(R u57 Z2938 57)⟩⟩,⟨⟨Z615,(R (R (R (R Z4858 u12 12) u63 63) u76 76) u127 127),Z615,Z615⟩,⟨(R Z1495 u94 94),(R (R Z5505 u63 63) u127 127),(R Z1495 u94 94),(R Z1495 u94 94)⟩,⟨(R (R Z2290 u76 76) u100 100),Z6712,(R (R Z2290 u76 76) u100 100),(R (R Z2290 u76 76) u100 100)⟩,⟨(R u126 Z3207 126),Z7606,(R u126 Z3207 126),(R u126 Z3207 126)⟩⟩,⟨⟨(R u82 (R u65 Z843 65) 82),Z4972,(R u82 (R u65 Z843 65) 82),(R u82 (R u65 Z843 65) 82)⟩,⟨(R u50 (R u36 Z1724 36) 50),Z5754,(R u50 (R u36 Z1724 36) 50),(R u50 (R u36 Z1724 36) 50)⟩,⟨(R u57 Z2518 57),Z6859,(R u57 Z2518 57),(R u57 Z2518 57)⟩,Z3534⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3828,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R (R Z1102 u18 18) u54 54),Z5244,(R (R Z1102 u18 18) u54 54),(R (R Z1102 u18 18) u54 54)⟩,⟨(R u104 Z1966 104),Z6078,(R u104 Z1966 104),(R u104 Z1966 104)⟩,⟨Z2761,Z7099,Z2761,Z2761⟩⟩,⟨⟨(R u1 Z392 1),(R (R (R (R Z4783 u12 12) u63 63) u76 76) u127 127),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R (R Z1337 u92 92) u94 94),Z5395,(R (R Z1337 u92 92) u94 94),(R (R Z1337 u92 92) u94 94)⟩,⟨Z2183,Z6452,Z2183,Z2183⟩,⟨(R u121 Z2955 121),Z7366,(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨Z653,(R (R Z4876 u12 12) u76 76),Z653,Z653⟩,⟨Z1554,Z5562,Z1554,Z1554⟩,⟨Z2344,Z6739,Z2344,Z2344⟩,⟨Z3352,Z7665,Z3352,Z3352⟩⟩,⟨⟨(R (R u82 Z912 82) u114 114),Z5031,(R (R u82 Z912 82) u114 114),(R (R u82 Z912 82) u114 114)⟩,⟨Z1777,Z5793,Z1777,Z1777⟩,⟨Z2622,Z6885,Z2622,Z2622⟩,Z3589⟩⟩,⟨⟨⟨(R (R Z190 u67 67) u100 100),Z3873,(R (R Z190 u67 67) u100 100),(R (R Z190 u67 67) u100 100)⟩,⟨(R u7 Z1143 7),Z5308,(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R u71 Z2018 71),Z6168,(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨Z2831,Z7148,Z2831,Z2831⟩⟩,⟨⟨(R Z461 u12 12),(R (R Z4805 u12 12) u76 76),(R Z461 u12 12),(R Z461 u12 12)⟩,⟨(R Z1388 u92 92),Z5427,(R Z1388 u92 92),(R Z1388 u92 92)⟩,⟨Z2224,Z6520,Z2224,Z2224⟩,⟨(R u57 Z3022 57),Z7414,(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨(R u7 Z707 7),(R (R Z4899 u12 12) u76 76),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R u28 Z1612 28),Z5608,(R u28 Z1612 28),(R u28 Z1612 28)⟩,⟨Z2403,Z6762,Z2403,Z2403⟩,⟨Z3413,Z7722,Z3413,Z3413⟩⟩,⟨⟨(R Z967 u67 67),(R (R Z5101 u63 63) u127 127),(R Z967 u67 67),(R Z967 u67 67)⟩,⟨(R u36 Z1827 36),(R (R Z5834 u63 63) u127 127),(R u36 Z1827 36),(R u36 Z1827 36)⟩,⟨Z2649,Z6923,Z2649,Z2649⟩,Z3651⟩⟩,⟨⟨⟨(R Z295 u69 69),(R (R Z4743 u12 12) u76 76),(R Z295 u69 69),(R Z295 u69 69)⟩,⟨Z1222,Z5336,Z1222,Z1222⟩,⟨(R u104 (R Z2082 u100 100) 104),Z6264,(R u104 (R Z2082 u100 100) 104),(R u104 (R Z2082 u100 100) 104)⟩,⟨Z2878,Z7196,Z2878,Z2878⟩⟩,⟨⟨(R (R Z514 u3 3) u12 12),(R (R Z4829 u12 12) u76 76),(R (R Z514 u3 3) u12 12),(R (R Z514 u3 3) u12 12)⟩,⟨(R u28 (R Z1415 u12 12) 28),Z5468,(R u28 (R Z1415 u12 12) 28),(R u28 (R Z1415 u12 12) 28)⟩,⟨Z2243,Z6628,Z2243,Z2243⟩,⟨(R (R Z3119 u92 92) u128 128),Z7476,(R (R Z3119 u92 92) u128 128),(R (R Z3119 u92 92) u128 128)⟩⟩,⟨⟨(R Z783 u12 12),Z4935,(R Z783 u12 12),(R Z783 u12 12)⟩,⟨Z1680,(R (R Z5649 u63 63) u127 127),Z1680,Z1680⟩,⟨Z2461,Z6816,Z2461,Z2461⟩,⟨Z3471,Z7794,Z3471,Z3471⟩⟩,⟨⟨(R u82 Z1000 82),(R (R Z5177 u63 63) u127 127),(R u82 Z1000 82),(R u82 Z1000 82)⟩,⟨(R Z1894 u5 5),(R (R Z5871 u63 63) u127 127),(R Z1894 u5 5),(R Z1894 u5 5)⟩,⟨(R u50 Z2668 50),Z7003,(R u50 Z2668 50),(R u50 Z2668 50)⟩,Z3718⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3783,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R (R Z1070 u69 69) u87 87),Z5225,(R (R Z1070 u69 69) u87 87),(R (R Z1070 u69 69) u87 87)⟩,⟨(R (R Z1949 u46 46) u54 54),Z6028,(R (R Z1949 u46 46) u54 54),(R (R Z1949 u46 46) u54 54)⟩,⟨(R (R Z2718 u100 100) u114 114),Z7049,(R (R Z2718 u100 100) u114 114),(R (R Z2718 u100 100) u114 114)⟩⟩,⟨⟨(R u71 Z361 71),(R (R Z4769 u12 12) u76 76),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R u121 Z1271 121),Z5378,(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R (R Z2157 u46 46) u58 58),Z6348,(R (R Z2157 u46 46) u58 58),(R (R Z2157 u46 46) u58 58)⟩,⟨(R u57 Z2943 57),Z7274,(R u57 Z2943 57),(R u57 Z2943 57)⟩⟩,⟨⟨(R Z623 u5 5),(R (R Z4863 u12 12) u76 76),(R Z623 u5 5),(R Z623 u5 5)⟩,⟨Z1499,Z5513,Z1499,Z1499⟩,⟨(R (R Z2294 u76 76) u100 100),Z6716,(R (R Z2294 u76 76) u100 100),(R (R Z2294 u76 76) u100 100)⟩,⟨Z3319,Z7614,Z3319,Z3319⟩⟩,⟨⟨(R u65 Z851 65),(R (R Z4978 u63 63) u127 127),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1743,(R (R Z5767 u63 63) u127 127),Z1743,Z1743⟩,⟨(R u121 Z2548 121),Z6865,(R u121 Z2548 121),(R u121 Z2548 121)⟩,Z3548⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3837,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u82 Z1108 82),Z5272,(R u82 Z1108 82),(R u82 Z1108 82)⟩,⟨Z1977,Z6100,Z1977,Z1977⟩,⟨Z2769,Z7112,Z2769,Z2769⟩⟩,⟨⟨(R u65 Z415 65),(R (R Z4789 u12 12) u76 76),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u28 Z1347 28),Z5410,(R u28 Z1347 28),(R u28 Z1347 28)⟩,⟨Z2188,Z6470,Z2188,Z2188⟩,⟨(R u121 Z2959 121),Z7373,(R u121 Z2959 121),(R u121 Z2959 121)⟩⟩,⟨⟨(R Z677 u46 46),(R (R Z4881 u12 12) u76 76),(R Z677 u46 46),(R Z677 u46 46)⟩,⟨(R Z1577 u63 63),Z5570,(R Z1577 u63 63),(R Z1577 u63 63)⟩,⟨(R u126 Z2377 126),Z6744,(R u126 Z2377 126),(R u126 Z2377 126)⟩,⟨Z3372,Z7675,Z3372,Z3372⟩⟩,⟨⟨(R (R u82 Z916 82) u114 114),Z5047,(R (R u82 Z916 82) u114 114),(R (R u82 Z916 82) u114 114)⟩,⟨Z1803,(R (R Z5801 u63 63) u127 127),Z1803,Z1803⟩,⟨Z2630,Z6890,Z2630,Z2630⟩,Z3608⟩⟩,⟨⟨⟨Z259,Z3877,Z259,Z259⟩,⟨(R u7 Z1149 7),(R (R Z5312 u63 63) u127 127),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R u71 Z2023 71),Z6188,(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R Z2850 u63 63),Z7155,(R Z2850 u63 63),(R Z2850 u63 63)⟩⟩,⟨⟨Z473,(R (R Z4810 u12 12) u76 76),Z473,Z473⟩,⟨(R Z1392 u92 92),Z5434,(R Z1392 u92 92),(R Z1392 u92 92)⟩,⟨Z2230,Z6572,Z2230,Z2230⟩,⟨(R u121 Z3046 121),Z7437,(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨(R u7 Z716 7),(R (R (R (R Z4903 u12 12) u63 63) u76 76) u127 127),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R u28 Z1623 28),Z5614,(R u28 Z1623 28),(R u28 Z1623 28)⟩,⟨(R Z2425 u63 63),Z6777,(R Z2425 u63 63),(R Z2425 u63 63)⟩,⟨Z3424,Z7769,Z3424,Z3424⟩⟩,⟨⟨(R u28 Z975 28),(R (R Z5126 u63 63) u127 127),(R u28 Z975 28),(R u28 Z975 28)⟩,⟨(R u36 Z1834 36),(R (R Z5846 u63 63) u127 127),(R u36 Z1834 36),(R u36 Z1834 36)⟩,⟨Z2656,Z6937,Z2656,Z2656⟩,Z3665⟩⟩,⟨⟨⟨(R u7 Z304 7),(R (R (R (R Z4750 u12 12) u63 63) u76 76) u127 127),(R u7 Z304 7),(R u7 Z304 7)⟩,⟨Z1227,Z5341,Z1227,Z1227⟩,⟨(R u57 Z2091 57),Z6272,(R u57 Z2091 57),(R u57 Z2091 57)⟩,⟨(R (R (R Z2902 u40 40) u54 54) u64 64),Z7223,(R (R (R Z2902 u40 40) u54 54) u64 64),(R (R (R Z2902 u40 40) u54 54) u64 64)⟩⟩,⟨⟨(R Z519 u3 3),(R (R Z4834 u12 12) u76 76),(R Z519 u3 3),(R Z519 u3 3)⟩,⟨Z1447,Z5473,Z1447,Z1447⟩,⟨Z2248,Z6648,Z2248,Z2248⟩,⟨Z3124,Z7486,Z3124,Z3124⟩⟩,⟨⟨Z800,Z4943,Z800,Z800⟩,⟨(R u65 Z1695 65),Z5712,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R u104 Z2482 104),Z6827,(R u104 Z2482 104),(R u104 Z2482 104)⟩,⟨Z3500,Z7802,Z3500,Z3500⟩⟩,⟨⟨(R u82 Z1008 82),(R (R Z5189 u63 63) u127 127),(R u82 Z1008 82),(R u82 Z1008 82)⟩,⟨Z1899,Z5964,Z1899,Z1899⟩,⟨(R u36 Z2674 36),Z7010,(R u36 Z2674 36),(R u36 Z2674 36)⟩,Z3737⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3806,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R (R Z1075 u69 69) u87 87),Z5232,(R (R Z1075 u69 69) u87 87),(R (R Z1075 u69 69) u87 87)⟩,⟨(R u104 Z1953 104),Z6036,(R u104 Z1953 104),(R u104 Z1953 104)⟩,⟨Z2735,Z7061,Z2735,Z2735⟩⟩,⟨⟨(R u71 Z365 71),(R (R Z4774 u12 12) u76 76),(R u71 Z365 71),(R u71 Z365 71)⟩,⟨(R u121 Z1279 121),Z5382,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R (R Z2162 u46 46) u58 58),Z6420,(R (R Z2162 u46 46) u58 58),(R (R Z2162 u46 46) u58 58)⟩,⟨(R u57 Z2947 57),Z7300,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨Z632,(R (R (R (R Z4867 u12 12) u63 63) u76 76) u127 127),Z632,Z632⟩,⟨(R u62 Z1510 62),Z5518,(R u62 Z1510 62),(R u62 Z1510 62)⟩,⟨Z2310,Z6727,Z2310,Z2310⟩,⟨Z3323,Z7627,Z3323,Z3323⟩⟩,⟨⟨(R u82 Z891 82),Z4986,(R u82 Z891 82),(R u82 Z891 82)⟩,⟨(R (R Z1761 u100 100) u114 114),Z5781,(R (R Z1761 u100 100) u114 114),(R (R Z1761 u100 100) u114 114)⟩,⟨(R (R (R u50 Z2581 50) u54 54) u58 58),Z6872,(R (R (R u50 Z2581 50) u54 54) u58 58),(R (R (R u50 Z2581 50) u54 54) u58 58)⟩,Z3569⟩⟩,⟨⟨⟨(R u82 (R u65 Z69 65) 82),Z3854,(R u82 (R u65 Z69 65) 82),(R u82 (R u65 Z69 65) 82)⟩,⟨Z1118,(R (R Z5284 u63 63) u127 127),Z1118,Z1118⟩,⟨(R u7 Z1995 7),Z6120,(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u126 Z2806 126),Z7126,(R u126 Z2806 126),(R u126 Z2806 126)⟩⟩,⟨⟨(R u65 Z424 65),(R (R Z4794 u12 12) u76 76),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1359,(R (R Z5414 u63 63) u127 127),Z1359,Z1359⟩,⟨Z2198,Z6484,Z2198,Z2198⟩,⟨(R u121 Z2963 121),Z7381,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨Z689,(R (R Z4886 u12 12) u76 76),Z689,Z689⟩,⟨(R (R Z1600 u79 79) u87 87),Z5582,(R (R Z1600 u79 79) u87 87),(R (R Z1600 u79 79) u87 87)⟩,⟨(R u126 Z2386 126),Z6748,(R u126 Z2386 126),(R u126 Z2386 126)⟩,⟨Z3378,Z7697,Z3378,Z3378⟩⟩,⟨⟨(R Z940 u3 3),Z5054,(R Z940 u3 3),(R Z940 u3 3)⟩,⟨(R (R Z1814 u67 67) u100 100),(R (R Z5813 u63 63) u127 127),(R (R Z1814 u67 67) u100 100),(R (R Z1814 u67 67) u100 100)⟩,⟨Z2637,Z6895,Z2637,Z2637⟩,Z3613⟩⟩,⟨⟨⟨(R Z270 u5 5),(R (R Z4733 u12 12) u76 76),(R Z270 u5 5),(R Z270 u5 5)⟩,⟨Z1197,Z5319,Z1197,Z1197⟩,⟨(R u104 Z2070 104),Z6212,(R u104 Z2070 104),(R u104 Z2070 104)⟩,⟨Z2857,Z7167,Z2857,Z2857⟩⟩,⟨⟨Z485,(R (R Z4816 u12 12) u76 76),Z485,Z485⟩,⟨(R u28 Z1398 28),(R (R Z5442 u63 63) u127 127),(R u28 Z1398 28),(R u28 Z1398 28)⟩,⟨Z2235,Z6580,Z2235,Z2235⟩,⟨(R u121 Z3059 121),Z7455,(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨(R u7 Z723 7),Z4923,(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R (R (R Z1654 u92 92) u94 94) u128 128),Z5620,(R (R (R Z1654 u92 92) u94 94) u128 128),(R (R (R Z1654 u92 92) u94 94) u128 128)⟩,⟨Z2432,Z6791,Z2432,Z2432⟩,⟨Z3441,Z7774,Z3441,Z3441⟩⟩,⟨⟨(R u28 Z979 28),Z5149,(R u28 Z979 28),(R u28 Z979 28)⟩,⟨(R (R u36 Z1844 36) u40 40),Z5863,(R (R u36 Z1844 36) u40 40),(R (R u36 Z1844 36) u40 40)⟩,⟨Z2660,Z6944,Z2660,Z2660⟩,Z3675⟩⟩,⟨⟨⟨(R u7 Z315 7),(R (R Z4755 u12 12) u76 76),(R u7 Z315 7),(R u7 Z315 7)⟩,⟨(R Z1231 u87 87),Z5349,(R Z1231 u87 87),(R Z1231 u87 87)⟩,⟨(R u121 Z2115 121),Z6292,(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨(R u104 Z2910 104),Z7232,(R u104 Z2910 104),(R u104 Z2910 104)⟩⟩,⟨⟨(R (R Z543 u67 67) u76 76),(R (R Z4849 u12 12) u76 76),(R (R Z543 u67 67) u76 76),(R (R Z543 u67 67) u76 76)⟩,⟨Z1461,Z5485,Z1461,Z1461⟩,⟨(R u36 Z2256 36),Z6664,(R u36 Z2256 36),(R u36 Z2256 36)⟩,⟨(R u126 (R u121 Z3155 121) 126),Z7582,(R u126 (R u121 Z3155 121) 126),(R u126 (R u121 Z3155 121) 126)⟩⟩,⟨⟨(R (R Z807 u76 76) u79 79),Z4950,(R (R Z807 u76 76) u79 79),(R (R Z807 u76 76) u79 79)⟩,⟨(R u65 Z1703 65),Z5717,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R u104 Z2491 104),Z6837,(R u104 Z2491 104),(R u104 Z2491 104)⟩,⟨Z3506,Z7814,Z3506,Z3506⟩⟩,⟨⟨(R Z1021 u92 92),Z5193,(R Z1021 u92 92),(R Z1021 u92 92)⟩,⟨Z1905,Z5984,Z1905,Z1905⟩,⟨(R u50 (R u36 Z2680 36) 50),Z7016,(R u50 (R u36 Z2680 36) 50),(R u50 (R u36 Z2680 36) 50)⟩,Z3754⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3762,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z1034,Z5206,Z1034,Z1034⟩,⟨(R Z1919 u69 69),Z6006,(R Z1919 u69 69),(R Z1919 u69 69)⟩,⟨Z2699,Z7025,Z2699,Z2699⟩⟩,⟨⟨Z334,(R (R Z4761 u12 12) u76 76),Z334,Z334⟩,⟨(R u57 Z1242 57),Z5369,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R u121 Z2125 121),Z6320,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u104 Z2920 104),Z7259,(R u104 Z2920 104),(R u104 Z2920 104)⟩⟩,⟨⟨Z606,(R (R Z4855 u12 12) u76 76),Z606,Z606⟩,⟨Z1484,(R (R Z5502 u63 63) u127 127),Z1484,Z1484⟩,⟨Z2274,Z6700,Z2274,Z2274⟩,⟨(R u126 Z3197 126),Z7602,(R u126 Z3197 126),(R u126 Z3197 126)⟩⟩,⟨⟨(R u1 Z825 1),Z4968,(R u1 Z825 1),(R u1 Z825 1)⟩,⟨Z1717,(R (R Z5749 u63 63) u127 127),Z1717,Z1717⟩,⟨Z2507,Z6854,Z2507,Z2507⟩,⟨Z3524,Z7829,Z3524,Z3524⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3825,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1090,Z5239,Z1090,Z1090⟩,⟨(R u104 Z1962 104),Z6060,(R u104 Z1962 104),(R u104 Z1962 104)⟩,⟨Z2755,Z7075,Z2755,Z2755⟩⟩,⟨⟨(R u104 (R u71 Z370 71) 104),(R (R Z4780 u12 12) u76 76),(R u104 (R u71 Z370 71) 104),(R u104 (R u71 Z370 71) 104)⟩,⟨(R u28 Z1300 28),Z5390,(R u28 Z1300 28),(R u28 Z1300 28)⟩,⟨Z2175,Z6436,Z2175,Z2175⟩,⟨(R u121 Z2952 121),Z7337,(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨(R Z650 u69 69),(R (R Z4873 u12 12) u76 76),(R Z650 u69 69),(R Z650 u69 69)⟩,⟨(R u62 Z1519 62),Z5549,(R u62 Z1519 62),(R u62 Z1519 62)⟩,⟨Z2334,Z6735,Z2334,Z2334⟩,⟨Z3337,Z7656,Z3337,Z3337⟩⟩,⟨⟨(R u82 Z904 82),Z5014,(R u82 Z904 82),(R u82 Z904 82)⟩,⟨(R u36 Z1768 36),(R (R Z5787 u63 63) u127 127),(R u36 Z1768 36),(R u36 Z1768 36)⟩,⟨Z2613,Z6881,Z2613,Z2613⟩,Z3585⟩⟩,⟨⟨⟨(R (R Z162 u3 3) u12 12),Z3863,(R (R Z162 u3 3) u12 12),(R (R Z162 u3 3) u12 12)⟩,⟨(R u7 Z1137 7),Z5303,(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u104 (R u71 Z2012 71) 104),Z6148,(R u104 (R u71 Z2012 71) 104),(R u104 (R u71 Z2012 71) 104)⟩,⟨(R Z2821 u114 114),Z7144,(R Z2821 u114 114),(R Z2821 u114 114)⟩⟩,⟨⟨Z436,(R (R Z4800 u12 12) u76 76),Z436,Z436⟩,⟨Z1385,Z5422,Z1385,Z1385⟩,⟨Z2220,Z6508,Z2220,Z2220⟩,⟨Z3018,Z7392,Z3018,Z3018⟩⟩,⟨⟨(R Z702 u94 94),(R (R Z4896 u12 12) u76 76),(R Z702 u94 94),(R Z702 u94 94)⟩,⟨Z1606,Z5600,Z1606,Z1606⟩,⟨(R u126 Z2394 126),Z6758,(R u126 Z2394 126),(R u126 Z2394 126)⟩,⟨Z3388,Z7714,Z3388,Z3388⟩⟩,⟨⟨Z958,(R (R Z5087 u63 63) u127 127),Z958,Z958⟩,⟨(R u36 Z1821 36),(R (R Z5831 u63 63) u127 127),(R u36 Z1821 36),(R u36 Z1821 36)⟩,⟨Z2645,Z6910,Z2645,Z2645⟩,Z3644⟩⟩,⟨⟨⟨Z291,(R (R Z4738 u12 12) u76 76),Z291,Z291⟩,⟨Z1207,Z5330,Z1207,Z1207⟩,⟨(R u104 (R Z2078 u100 100) 104),Z6248,(R u104 (R Z2078 u100 100) 104),(R u104 (R Z2078 u100 100) 104)⟩,⟨(R (R Z2875 u87 87) u127 127),Z7182,(R (R Z2875 u87 87) u127 127),(R (R Z2875 u87 87) u127 127)⟩⟩,⟨⟨(R Z490 u76 76),(R (R (R (R Z4825 u12 12) u63 63) u76 76) u127 127),(R Z490 u76 76),(R Z490 u76 76)⟩,⟨(R u28 Z1407 28),(R (R Z5463 u63 63) u127 127),(R u28 Z1407 28),(R u28 Z1407 28)⟩,⟨Z2240,Z6606,Z2240,Z2240⟩,⟨(R (R Z3092 u58 58) u64 64),Z7466,(R (R Z3092 u58 58) u64 64),(R (R Z3092 u58 58) u64 64)⟩⟩,⟨⟨(R Z779 u12 12),Z4932,(R Z779 u12 12),(R Z779 u12 12)⟩,⟨(R u1 Z1663 1),Z5643,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R (R Z2452 u79 79) u127 127),Z6812,(R (R Z2452 u79 79) u127 127),(R (R Z2452 u79 79) u127 127)⟩,⟨Z3455,Z7791,Z3455,Z3455⟩⟩,⟨⟨(R u28 Z990 28),Z5168,(R u28 Z990 28),(R u28 Z990 28)⟩,⟨Z1885,(R (R Z5868 u63 63) u127 127),Z1885,Z1885⟩,⟨Z2665,Z6976,Z2665,Z2665⟩,Z3712⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3778,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R Z1049 u5 5),(R (R Z5221 u63 63) u127 127),(R Z1049 u5 5),(R Z1049 u5 5)⟩,⟨(R Z1923 u69 69),Z6020,(R Z1923 u69 69),(R Z1923 u69 69)⟩,⟨(R (R Z2715 u100 100) u114 114),Z7037,(R (R Z2715 u100 100) u114 114),(R (R Z2715 u100 100) u114 114)⟩⟩,⟨⟨(R u7 Z339 7),(R (R Z4766 u12 12) u76 76),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R u121 Z1265 121),Z5374,(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨Z2136,Z6336,Z2136,Z2136⟩,⟨(R u57 Z2939 57),Z7265,(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨Z618,(R (R Z4859 u12 12) u76 76),Z618,Z618⟩,⟨(R Z1496 u94 94),(R (R Z5508 u63 63) u127 127),(R Z1496 u94 94),(R Z1496 u94 94)⟩,⟨(R Z2291 u76 76),Z6713,(R Z2291 u76 76),(R Z2291 u76 76)⟩,⟨(R (R u126 (R Z3210 u94 94) 126) u128 128),Z7608,(R (R u126 (R Z3210 u94 94) 126) u128 128),(R (R u126 (R Z3210 u94 94) 126) u128 128)⟩⟩,⟨⟨(R u82 (R u65 Z845 65) 82),Z4975,(R u82 (R u65 Z845 65) 82),(R u82 (R u65 Z845 65) 82)⟩,⟨(R u50 (R u36 Z1726 36) 50),Z5757,(R u50 (R u36 Z1726 36) 50),(R u50 (R u36 Z1726 36) 50)⟩,⟨(R u57 Z2521 57),Z6861,(R u57 Z2521 57),(R u57 Z2521 57)⟩,Z3545⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3829,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u82 Z1103 82),Z5245,(R u82 Z1103 82),(R u82 Z1103 82)⟩,⟨Z1968,Z6079,Z1968,Z1968⟩,⟨Z2764,Z7101,Z2764,Z2764⟩⟩,⟨⟨(R u1 Z398 1),(R (R Z4785 u12 12) u76 76),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1341,(R (R Z5396 u63 63) u127 127),Z1341,Z1341⟩,⟨Z2185,Z6460,Z2185,Z2185⟩,⟨(R u121 Z2956 121),Z7368,(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨Z654,(R (R Z4878 u12 12) u76 76),Z654,Z654⟩,⟨Z1564,(R (R Z5565 u63 63) u127 127),Z1564,Z1564⟩,⟨Z2345,Z6740,Z2345,Z2345⟩,⟨Z3353,Z7667,Z3353,Z3353⟩⟩,⟨⟨(R (R u82 Z913 82) u114 114),Z5032,(R (R u82 Z913 82) u114 114),(R (R u82 Z913 82) u114 114)⟩,⟨Z1782,(R (R Z5795 u63 63) u127 127),Z1782,Z1782⟩,⟨Z2623,Z6886,Z2623,Z2623⟩,Z3594⟩⟩,⟨⟨⟨(R (R (R Z191 u67 67) u76 76) u100 100),Z3874,(R (R (R Z191 u67 67) u76 76) u100 100),(R (R (R Z191 u67 67) u76 76) u100 100)⟩,⟨(R u7 Z1145 7),(R (R Z5309 u63 63) u127 127),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R u71 Z2019 71),Z6172,(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨Z2837,Z7150,Z2837,Z2837⟩⟩,⟨⟨(R Z462 u12 12),(R (R Z4806 u12 12) u76 76),(R Z462 u12 12),(R Z462 u12 12)⟩,⟨(R Z1389 u92 92),(R (R Z5430 u63 63) u127 127),(R Z1389 u92 92),(R Z1389 u92 92)⟩,⟨Z2225,Z6524,Z2225,Z2225⟩,⟨(R u57 Z3032 57),Z7417,(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨(R u7 Z710 7),(R (R (R (R Z4900 u12 12) u63 63) u76 76) u127 127),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1614,Z5609,Z1614,Z1614⟩,⟨Z2406,Z6764,Z2406,Z2406⟩,⟨Z3415,Z7727,Z3415,Z3415⟩⟩,⟨⟨(R (R Z968 u67 67) u87 87),Z5110,(R (R Z968 u67 67) u87 87),(R (R Z968 u67 67) u87 87)⟩,⟨(R u36 Z1828 36),(R (R Z5836 u63 63) u127 127),(R u36 Z1828 36),(R u36 Z1828 36)⟩,⟨Z2651,Z6925,Z2651,Z2651⟩,Z3653⟩⟩,⟨⟨⟨(R Z296 u69 69),(R (R Z4747 u12 12) u76 76),(R Z296 u69 69),(R Z296 u69 69)⟩,⟨Z1223,Z5337,Z1223,Z1223⟩,⟨Z2083,Z6268,Z2083,Z2083⟩,⟨Z2885,Z7199,Z2885,Z2885⟩⟩,⟨⟨(R (R Z515 u3 3) u12 12),(R (R Z4830 u12 12) u76 76),(R (R Z515 u3 3) u12 12),(R (R Z515 u3 3) u12 12)⟩,⟨(R u28 Z1416 28),Z5469,(R u28 Z1416 28),(R u28 Z1416 28)⟩,⟨(R u36 Z2244 36),Z6632,(R u36 Z2244 36),(R u36 Z2244 36)⟩,⟨(R (R Z3120 u92 92) u128 128),Z7477,(R (R Z3120 u92 92) u128 128),(R (R Z3120 u92 92) u128 128)⟩⟩,⟨⟨(R Z784 u12 12),(R (R Z4936 u63 63) u127 127),(R Z784 u12 12),(R Z784 u12 12)⟩,⟨(R u65 Z1689 65),Z5650,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R (R (R Z2475 u40 40) u46 46) u64 64),Z6817,(R (R (R Z2475 u40 40) u46 46) u64 64),(R (R (R Z2475 u40 40) u46 46) u64 64)⟩,⟨Z3472,Z7796,Z3472,Z3472⟩⟩,⟨⟨Z1002,Z5185,Z1002,Z1002⟩,⟨(R Z1895 u5 5),(R (R Z5872 u63 63) u127 127),(R Z1895 u5 5),(R Z1895 u5 5)⟩,⟨(R u50 (R u36 Z2669 36) 50),Z7005,(R u50 (R u36 Z2669 36) 50),(R u50 (R u36 Z2669 36) 50)⟩,Z3722⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3784,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R (R Z1072 u69 69) u87 87),Z5227,(R (R Z1072 u69 69) u87 87),(R (R Z1072 u69 69) u87 87)⟩,⟨(R (R (R Z1950 u40 40) u46 46) u54 54),Z6030,(R (R (R Z1950 u40 40) u46 46) u54 54),(R (R (R Z1950 u40 40) u46 46) u54 54)⟩,⟨Z2719,Z7050,Z2719,Z2719⟩⟩,⟨⟨(R u71 Z362 71),(R (R Z4770 u12 12) u76 76),(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R u121 Z1274 121),Z5379,(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨(R (R Z2159 u46 46) u58 58),Z6404,(R (R Z2159 u46 46) u58 58),(R (R Z2159 u46 46) u58 58)⟩,⟨(R u57 Z2944 57),Z7287,(R u57 Z2944 57),(R u57 Z2944 57)⟩⟩,⟨⟨(R Z624 u5 5),(R (R Z4864 u12 12) u76 76),(R Z624 u5 5),(R Z624 u5 5)⟩,⟨(R u62 Z1504 62),Z5514,(R u62 Z1504 62),(R u62 Z1504 62)⟩,⟨Z2295,Z6718,Z2295,Z2295⟩,⟨Z3320,Z7620,Z3320,Z3320⟩⟩,⟨⟨(R u65 Z853 65),Z4980,(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1756,Z5770,Z1756,Z1756⟩,⟨(R u121 Z2550 121),Z6866,(R u121 Z2550 121),(R u121 Z2550 121)⟩,Z3550⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3839,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u82 Z1109 82),Z5275,(R u82 Z1109 82),(R u82 Z1109 82)⟩,⟨(R u7 Z1990 7),Z6104,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨Z2770,Z7116,Z2770,Z2770⟩⟩,⟨⟨(R u65 Z418 65),(R (R Z4790 u12 12) u76 76),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u28 Z1349 28),(R (R Z5411 u63 63) u127 127),(R u28 Z1349 28),(R u28 Z1349 28)⟩,⟨Z2189,Z6471,Z2189,Z2189⟩,⟨(R u121 Z2960 121),Z7375,(R u121 Z2960 121),(R u121 Z2960 121)⟩⟩,⟨⟨Z679,(R (R (R (R Z4882 u12 12) u63 63) u76 76) u127 127),Z679,Z679⟩,⟨(R Z1578 u63 63),Z5577,(R Z1578 u63 63),(R Z1578 u63 63)⟩,⟨(R u126 Z2380 126),Z6745,(R u126 Z2380 126),(R u126 Z2380 126)⟩,⟨Z3373,Z7676,Z3373,Z3373⟩⟩,⟨⟨Z926,Z5048,Z926,Z926⟩,⟨Z1805,Z5807,Z1805,Z1805⟩,⟨Z2631,Z6892,Z2631,Z2631⟩,Z3609⟩⟩,⟨⟨⟨Z267,Z3878,Z267,Z267⟩,⟨Z1182,Z5314,Z1182,Z1182⟩,⟨(R u104 Z2058 104),Z6192,(R u104 Z2058 104),(R u104 Z2058 104)⟩,⟨(R Z2851 u63 63),Z7159,(R Z2851 u63 63),(R Z2851 u63 63)⟩⟩,⟨⟨Z476,(R (R Z4811 u12 12) u76 76),Z476,Z476⟩,⟨Z1393,Z5435,Z1393,Z1393⟩,⟨Z2232,Z6576,Z2232,Z2232⟩,⟨(R u121 Z3047 121),Z7438,(R u121 Z3047 121),(R u121 Z3047 121)⟩⟩,⟨⟨(R u7 Z719 7),Z4917,(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R Z1630 u64 64),Z5615,(R Z1630 u64 64),(R Z1630 u64 64)⟩,⟨(R Z2427 u63 63),Z6780,(R Z2427 u63 63),(R Z2427 u63 63)⟩,⟨Z3425,Z7770,Z3425,Z3425⟩⟩,⟨⟨Z976,Z5138,Z976,Z976⟩,⟨(R u36 Z1838 36),(R (R Z5849 u63 63) u127 127),(R u36 Z1838 36),(R u36 Z1838 36)⟩,⟨Z2657,Z6939,Z2657,Z2657⟩,Z3666⟩⟩,⟨⟨⟨(R u7 Z305 7),(R (R Z4752 u12 12) u76 76),(R u7 Z305 7),(R u7 Z305 7)⟩,⟨Z1228,Z5342,Z1228,Z1228⟩,⟨(R u57 Z2095 57),Z6280,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R (R (R Z2904 u40 40) u54 54) u64 64),Z7224,(R (R (R Z2904 u40 40) u54 54) u64 64),(R (R (R Z2904 u40 40) u54 54) u64 64)⟩⟩,⟨⟨Z535,(R (R Z4835 u12 12) u76 76),Z535,Z535⟩,⟨Z1450,Z5477,Z1450,Z1450⟩,⟨(R u36 Z2250 36),Z6652,(R u36 Z2250 36),(R u36 Z2250 36)⟩,⟨(R u62 (R u57 Z3129 57) 62),Z7569,(R u62 (R u57 Z3129 57) 62),(R u62 (R u57 Z3129 57) 62)⟩⟩,⟨⟨Z804,Z4945,Z804,Z804⟩,⟨(R u65 Z1698 65),Z5713,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u104 Z2485 104),Z6828,(R u104 Z2485 104),(R u104 Z2485 104)⟩,⟨Z3501,Z7806,Z3501,Z3501⟩⟩,⟨⟨(R u82 Z1009 82),Z5190,(R u82 Z1009 82),(R u82 Z1009 82)⟩,⟨Z1900,Z5968,Z1900,Z1900⟩,⟨(R u50 Z2677 50),Z7012,(R u50 Z2677 50),(R u50 Z2677 50)⟩,Z3738⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u67 67) u69 69),Z3821,(R (R (R u65 Z34 65) u67 67) u69 69),(R (R (R u65 Z34 65) u67 67) u69 69)⟩,⟨Z1076,Z5233,Z1076,Z1076⟩,⟨(R u104 Z1954 104),Z6040,(R u104 Z1954 104),(R u104 Z1954 104)⟩,⟨Z2738,Z7062,Z2738,Z2738⟩⟩,⟨⟨(R u71 Z366 71),(R (R Z4775 u12 12) u76 76),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R u121 Z1280 121),Z5385,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2164,Z6424,Z2164,Z2164⟩,⟨(R (R u57 Z2948 57) u58 58),Z7301,(R (R u57 Z2948 57) u58 58),(R (R u57 Z2948 57) u58 58)⟩⟩,⟨⟨Z635,(R (R Z4868 u12 12) u76 76),Z635,Z635⟩,⟨(R u62 Z1513 62),(R (R Z5520 u63 63) u127 127),(R u62 Z1513 62),(R u62 Z1513 62)⟩,⟨Z2313,Z6729,Z2313,Z2313⟩,⟨Z3325,Z7628,Z3325,Z3325⟩⟩,⟨⟨(R u82 Z892 82),Z4987,(R u82 Z892 82),(R u82 Z892 82)⟩,⟨(R (R Z1762 u100 100) u114 114),(R (R Z5782 u63 63) u127 127),(R (R Z1762 u100 100) u114 114),(R (R Z1762 u100 100) u114 114)⟩,⟨(R (R (R u50 (R Z2582 u18 18) 50) u54 54) u58 58),Z6873,(R (R (R u50 (R Z2582 u18 18) 50) u54 54) u58 58),(R (R (R u50 (R Z2582 u18 18) 50) u54 54) u58 58)⟩,Z3570⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3858,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u82 Z1121 82),Z5288,(R u82 Z1121 82),(R u82 Z1121 82)⟩,⟨(R u7 Z1996 7),Z6124,(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u126 Z2807 126),Z7127,(R u126 Z2807 126),(R u126 Z2807 126)⟩⟩,⟨⟨(R u65 Z427 65),(R (R Z4795 u12 12) u76 76),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1378,Z5415,Z1378,Z1378⟩,⟨Z2207,Z6488,Z2207,Z2207⟩,⟨(R u121 Z2964 121),Z7384,(R u121 Z2964 121),(R u121 Z2964 121)⟩⟩,⟨⟨Z691,(R (R Z4887 u12 12) u76 76),Z691,Z691⟩,⟨(R (R Z1601 u87 87) u127 127),(R (R Z5583 u63 63) u127 127),(R (R Z1601 u87 87) u127 127),(R (R Z1601 u87 87) u127 127)⟩,⟨(R u126 Z2388 126),Z6749,(R u126 Z2388 126),(R u126 Z2388 126)⟩,⟨Z3382,Z7699,Z3382,Z3382⟩⟩,⟨⟨(R Z942 u3 3),(R (R Z5055 u63 63) u127 127),(R Z942 u3 3),(R Z942 u3 3)⟩,⟨(R (R Z1815 u67 67) u100 100),(R (R Z5815 u63 63) u127 127),(R (R Z1815 u67 67) u100 100),(R (R Z1815 u67 67) u100 100)⟩,⟨Z2640,Z6897,Z2640,Z2640⟩,Z3615⟩⟩,⟨⟨⟨Z287,(R (R Z4734 u12 12) u76 76),Z287,Z287⟩,⟨Z1198,Z5323,Z1198,Z1198⟩,⟨(R u104 Z2071 104),Z6224,(R u104 Z2071 104),(R u104 Z2071 104)⟩,⟨Z2863,Z7168,Z2863,Z2863⟩⟩,⟨⟨Z486,(R (R Z4817 u12 12) u76 76),Z486,Z486⟩,⟨(R u28 Z1399 28),Z5454,(R u28 Z1399 28),(R u28 Z1399 28)⟩,⟨Z2236,Z6588,Z2236,Z2236⟩,⟨(R u121 Z3060 121),Z7457,(R u121 Z3060 121),(R u121 Z3060 121)⟩⟩,⟨⟨(R u7 Z725 7),Z4924,(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R (R (R Z1655 u92 92) u94 94) u128 128),(R (R Z5624 u63 63) u127 127),(R (R (R Z1655 u92 92) u94 94) u128 128),(R (R (R Z1655 u92 92) u94 94) u128 128)⟩,⟨Z2438,Z6806,Z2438,Z2438⟩,⟨Z3443,Z7775,Z3443,Z3443⟩⟩,⟨⟨Z980,Z5153,Z980,Z980⟩,⟨Z1871,Z5864,Z1871,Z1871⟩,⟨Z2661,Z6963,Z2661,Z2661⟩,Z3677⟩⟩,⟨⟨⟨(R u7 Z316 7),(R (R Z4757 u12 12) u76 76),(R u7 Z316 7),(R u7 Z316 7)⟩,⟨(R Z1232 u87 87),Z5350,(R Z1232 u87 87),(R Z1232 u87 87)⟩,⟨(R u121 Z2117 121),Z6300,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨Z2911,Z7239,Z2911,Z2911⟩⟩,⟨⟨(R (R (R Z544 u67 67) u76 76) u79 79),(R (R Z4850 u12 12) u76 76),(R (R (R Z544 u67 67) u76 76) u79 79),(R (R (R Z544 u67 67) u76 76) u79 79)⟩,⟨Z1464,Z5486,Z1464,Z1464⟩,⟨(R u36 Z2259 36),Z6668,(R u36 Z2259 36),(R u36 Z2259 36)⟩,⟨(R u126 (R u121 Z3156 121) 126),Z7586,(R u126 (R u121 Z3156 121) 126),(R u126 (R u121 Z3156 121) 126)⟩⟩,⟨⟨(R Z808 u79 79),Z4953,(R Z808 u79 79),(R Z808 u79 79)⟩,⟨(R u65 Z1704 65),(R (R Z5724 u63 63) u127 127),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2493,Z6848,Z2493,Z2493⟩,⟨Z3517,Z7817,Z3517,Z3517⟩⟩,⟨⟨Z1023,Z5194,Z1023,Z1023⟩,⟨Z1908,Z5988,Z1908,Z1908⟩,⟨(R u50 Z2681 50),Z7019,(R u50 Z2681 50),(R u50 Z2681 50)⟩,Z3756⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3763,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R Z1044 u5 5),(R (R Z5207 u63 63) u127 127),(R Z1044 u5 5),(R Z1044 u5 5)⟩,⟨(R Z1920 u69 69),Z6007,(R Z1920 u69 69),(R Z1920 u69 69)⟩,⟨Z2701,Z7031,Z2701,Z2701⟩⟩,⟨⟨(R u7 Z335 7),(R (R Z4763 u12 12) u76 76),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R u57 Z1248 57),Z5371,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R u121 Z2126 121),Z6324,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u104 Z2923 104),Z7261,(R u104 Z2923 104),(R u104 Z2923 104)⟩⟩,⟨⟨Z609,(R (R Z4856 u12 12) u76 76),Z609,Z609⟩,⟨Z1485,Z5503,Z1485,Z1485⟩,⟨Z2280,Z6704,Z2280,Z2280⟩,⟨(R u126 Z3198 126),Z7604,(R u126 Z3198 126),(R u126 Z3198 126)⟩⟩,⟨⟨(R u1 Z827 1),Z4969,(R u1 Z827 1),(R u1 Z827 1)⟩,⟨(R u50 Z1720 50),Z5750,(R u50 Z1720 50),(R u50 Z1720 50)⟩,⟨(R u57 (R u50 Z2509 50) 57),Z6856,(R u57 (R u50 Z2509 50) 57),(R u57 (R u50 Z2509 50) 57)⟩,⟨Z3527,Z7832,Z3527,Z3527⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3826,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R (R Z1098 u18 18) u54 54),Z5242,(R (R Z1098 u18 18) u54 54),(R (R Z1098 u18 18) u54 54)⟩,⟨(R u104 Z1963 104),Z6068,(R u104 Z1963 104),(R u104 Z1963 104)⟩,⟨Z2757,Z7076,Z2757,Z2757⟩⟩,⟨⟨Z387,(R (R Z4781 u12 12) u76 76),Z387,Z387⟩,⟨(R (R Z1313 u18 18) u58 58),Z5393,(R (R Z1313 u18 18) u58 58),(R (R Z1313 u18 18) u58 58)⟩,⟨Z2177,Z6440,Z2177,Z2177⟩,⟨(R u121 Z2953 121),Z7347,(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨(R (R Z651 u69 69) u79 79),(R (R Z4874 u12 12) u76 76),(R (R Z651 u69 69) u79 79),(R (R Z651 u69 69) u79 79)⟩,⟨(R u62 Z1520 62),(R (R Z5550 u63 63) u127 127),(R u62 Z1520 62),(R u62 Z1520 62)⟩,⟨Z2336,Z6736,Z2336,Z2336⟩,⟨Z3341,Z7659,Z3341,Z3341⟩⟩,⟨⟨(R u82 Z907 82),Z5022,(R u82 Z907 82),(R u82 Z907 82)⟩,⟨(R u36 Z1771 36),(R (R Z5788 u63 63) u127 127),(R u36 Z1771 36),(R u36 Z1771 36)⟩,⟨Z2619,Z6883,Z2619,Z2619⟩,Z3586⟩⟩,⟨⟨⟨(R (R Z188 u67 67) u76 76),Z3866,(R (R Z188 u67 67) u76 76),(R (R Z188 u67 67) u76 76)⟩,⟨(R u7 Z1139 7),Z5304,(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u104 (R u71 Z2013 71) 104),Z6154,(R u104 (R u71 Z2013 71) 104),(R u104 (R u71 Z2013 71) 104)⟩,⟨Z2825,Z7145,Z2825,Z2825⟩⟩,⟨⟨Z440,(R (R Z4802 u12 12) u76 76),Z440,Z440⟩,⟨Z1386,Z5423,Z1386,Z1386⟩,⟨Z2222,Z6510,Z2222,Z2222⟩,⟨(R u57 Z3020 57),Z7393,(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R Z703 u94 94),(R (R (R (R Z4897 u12 12) u63 63) u76 76) u127 127),(R Z703 u94 94),(R Z703 u94 94)⟩,⟨Z1608,Z5606,Z1608,Z1608⟩,⟨Z2401,Z6760,Z2401,Z2401⟩,⟨Z3390,Z7719,Z3390,Z3390⟩⟩,⟨⟨(R (R Z964 u67 67) u87 87),Z5089,(R (R Z964 u67 67) u87 87),(R (R Z964 u67 67) u87 87)⟩,⟨(R u36 Z1822 36),Z5832,(R u36 Z1822 36),(R u36 Z1822 36)⟩,⟨Z2646,Z6911,Z2646,Z2646⟩,Z3645⟩⟩,⟨⟨⟨Z293,(R (R Z4741 u12 12) u76 76),Z293,Z293⟩,⟨Z1219,Z5331,Z1219,Z1219⟩,⟨(R u104 (R Z2079 u100 100) 104),Z6252,(R u104 (R Z2079 u100 100) 104),(R u104 (R Z2079 u100 100) 104)⟩,⟨(R (R Z2876 u87 87) u127 127),Z7184,(R (R Z2876 u87 87) u127 127),(R (R Z2876 u87 87) u127 127)⟩⟩,⟨⟨(R Z492 u76 76),(R (R Z4827 u12 12) u76 76),(R Z492 u76 76),(R Z492 u76 76)⟩,⟨(R u28 Z1409 28),Z5464,(R u28 Z1409 28),(R u28 Z1409 28)⟩,⟨Z2241,Z6616,Z2241,Z2241⟩,⟨Z3105,Z7468,Z3105,Z3105⟩⟩,⟨⟨(R Z780 u12 12),Z4933,(R Z780 u12 12),(R Z780 u12 12)⟩,⟨(R u1 Z1666 1),(R (R Z5646 u63 63) u127 127),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R (R Z2453 u79 79) u127 127),Z6814,(R (R Z2453 u79 79) u127 127),(R (R Z2453 u79 79) u127 127)⟩,⟨Z3469,Z7792,Z3469,Z3469⟩⟩,⟨⟨(R u82 Z997 82),Z5170,(R u82 Z997 82),(R u82 Z997 82)⟩,⟨Z1888,Z5869,Z1888,Z1888⟩,⟨Z2666,Z6986,Z2666,Z2666⟩,Z3713⟩⟩⟩,⟨⟨⟨⟨(R (R (R u1 Z18 1) u3 3) u5 5),Z3780,(R (R (R u1 Z18 1) u3 3) u5 5),(R (R (R u1 Z18 1) u3 3) u5 5)⟩,⟨Z1058,Z5222,Z1058,Z1058⟩,⟨Z1924,Z6023,Z1924,Z1924⟩,⟨(R (R Z2716 u100 100) u114 114),Z7046,(R (R Z2716 u100 100) u114 114),(R (R Z2716 u100 100) u114 114)⟩⟩,⟨⟨(R u7 Z340 7),(R (R (R (R Z4767 u12 12) u63 63) u76 76) u127 127),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R u121 Z1268 121),Z5375,(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨Z2145,Z6340,Z2145,Z2145⟩,⟨(R u57 Z2940 57),Z7268,(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨(R Z620 u5 5),(R (R Z4860 u12 12) u76 76),(R Z620 u5 5),(R Z620 u5 5)⟩,⟨(R Z1497 u94 94),Z5510,(R Z1497 u94 94),(R Z1497 u94 94)⟩,⟨(R (R Z2292 u76 76) u100 100),Z6714,(R (R Z2292 u76 76) u100 100),(R (R Z2292 u76 76) u100 100)⟩,⟨Z3317,Z7610,Z3317,Z3317⟩⟩,⟨⟨(R u82 (R u65 Z847 65) 82),Z4976,(R u82 (R u65 Z847 65) 82),(R u82 (R u65 Z847 65) 82)⟩,⟨(R u50 Z1729 50),(R (R Z5760 u63 63) u127 127),(R u50 Z1729 50),(R u50 Z1729 50)⟩,⟨(R u121 Z2544 121),Z6862,(R u121 Z2544 121),(R u121 Z2544 121)⟩,Z3546⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3830,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1105,(R (R Z5246 u63 63) u127 127),Z1105,Z1105⟩,⟨Z1969,Z6080,Z1969,Z1969⟩,⟨Z2766,Z7105,Z2766,Z2766⟩⟩,⟨⟨(R u1 Z404 1),(R (R Z4786 u12 12) u76 76),(R u1 Z404 1),(R u1 Z404 1)⟩,⟨(R u28 Z1343 28),Z5401,(R u28 Z1343 28),(R u28 Z1343 28)⟩,⟨Z2186,Z6464,Z2186,Z2186⟩,⟨(R u121 Z2957 121),Z7370,(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨Z657,(R (R Z4879 u12 12) u76 76),Z657,Z657⟩,⟨Z1565,Z5567,Z1565,Z1565⟩,⟨Z2346,Z6741,Z2346,Z2346⟩,⟨Z3355,Z7671,Z3355,Z3355⟩⟩,⟨⟨(R (R u82 Z914 82) u114 114),(R (R Z5035 u63 63) u127 127),(R (R u82 Z914 82) u114 114),(R (R u82 Z914 82) u114 114)⟩,⟨(R Z1791 u3 3),Z5798,(R Z1791 u3 3),(R Z1791 u3 3)⟩,⟨Z2625,Z6888,Z2625,Z2625⟩,Z3596⟩⟩,⟨⟨⟨(R (R (R Z192 u67 67) u76 76) u100 100),Z3875,(R (R (R Z192 u67 67) u76 76) u100 100),(R (R (R Z192 u67 67) u76 76) u100 100)⟩,⟨(R u7 Z1146 7),Z5310,(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u71 Z2021 71),Z6176,(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨Z2838,Z7152,Z2838,Z2838⟩⟩,⟨⟨(R Z466 u12 12),(R (R Z4808 u12 12) u76 76),(R Z466 u12 12),(R Z466 u12 12)⟩,⟨(R Z1390 u92 92),Z5432,(R Z1390 u92 92),(R Z1390 u92 92)⟩,⟨Z2226,Z6528,Z2226,Z2226⟩,⟨(R u57 Z3033 57),Z7428,(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨(R u7 Z713 7),(R (R Z4901 u12 12) u76 76),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R u28 Z1618 28),Z5612,(R u28 Z1618 28),(R u28 Z1618 28)⟩,⟨Z2412,Z6772,Z2412,Z2412⟩,⟨Z3417,Z7728,Z3417,Z3417⟩⟩,⟨⟨(R (R Z969 u67 67) u87 87),Z5111,(R (R Z969 u67 67) u87 87),(R (R Z969 u67 67) u87 87)⟩,⟨(R u36 Z1832 36),(R (R Z5837 u63 63) u127 127),(R u36 Z1832 36),(R u36 Z1832 36)⟩,⟨Z2652,Z6926,Z2652,Z2652⟩,Z3658⟩⟩,⟨⟨⟨(R Z297 u69 69),(R (R Z4748 u12 12) u76 76),(R Z297 u69 69),(R Z297 u69 69)⟩,⟨Z1225,Z5338,Z1225,Z1225⟩,⟨(R u57 Z2086 57),Z6270,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R (R (R Z2899 u40 40) u54 54) u64 64),Z7215,(R (R (R Z2899 u40 40) u54 54) u64 64),(R (R (R Z2899 u40 40) u54 54) u64 64)⟩⟩,⟨⟨(R (R Z517 u3 3) u12 12),(R (R Z4831 u12 12) u76 76),(R (R Z517 u3 3) u12 12),(R (R Z517 u3 3) u12 12)⟩,⟨(R u28 (R Z1419 u12 12) 28),Z5471,(R u28 (R Z1419 u12 12) 28),(R u28 (R Z1419 u12 12) 28)⟩,⟨Z2245,Z6644,Z2245,Z2245⟩,⟨(R Z3121 u92 92),Z7478,(R Z3121 u92 92),(R Z3121 u92 92)⟩⟩,⟨⟨Z798,Z4938,Z798,Z798⟩,⟨(R u65 Z1692 65),(R (R Z5651 u63 63) u127 127),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R (R Z2477 u46 46) u64 64),Z6821,(R (R Z2477 u46 46) u64 64),(R (R Z2477 u46 46) u64 64)⟩,⟨Z3473,Z7799,Z3473,Z3473⟩⟩,⟨⟨Z1003,Z5187,Z1003,Z1003⟩,⟨(R Z1897 u5 5),Z5956,(R Z1897 u5 5),(R Z1897 u5 5)⟩,⟨Z2671,Z7007,Z2671,Z2671⟩,Z3732⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3801,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R (R Z1073 u69 69) u87 87),Z5230,(R (R Z1073 u69 69) u87 87),(R (R Z1073 u69 69) u87 87)⟩,⟨(R u104 Z1951 104),Z6031,(R u104 Z1951 104),(R u104 Z1951 104)⟩,⟨Z2731,Z7051,Z2731,Z2731⟩⟩,⟨⟨(R u71 Z363 71),(R (R Z4771 u12 12) u76 76),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R u121 Z1276 121),Z5380,(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R Z2160 u58 58),Z6408,(R Z2160 u58 58),(R Z2160 u58 58)⟩,⟨(R u57 Z2945 57),Z7288,(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨(R Z625 u5 5),(R (R Z4865 u12 12) u76 76),(R Z625 u5 5),(R Z625 u5 5)⟩,⟨(R u62 Z1507 62),Z5516,(R u62 Z1507 62),(R u62 Z1507 62)⟩,⟨Z2306,Z6723,Z2306,Z2306⟩,⟨Z3321,Z7621,Z3321,Z3321⟩⟩,⟨⟨(R u65 Z854 65),Z4981,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R (R Z1759 u100 100) u114 114),Z5772,(R (R Z1759 u100 100) u114 114),(R (R Z1759 u100 100) u114 114)⟩,⟨(R u121 Z2551 121),Z6867,(R u121 Z2551 121),(R u121 Z2551 121)⟩,Z3566⟩⟩,⟨⟨⟨(R u82 (R u65 Z67 65) 82),Z3840,(R u82 (R u65 Z67 65) 82),(R u82 (R u65 Z67 65) 82)⟩,⟨(R u82 Z1114 82),(R (R Z5276 u63 63) u127 127),(R u82 Z1114 82),(R u82 Z1114 82)⟩,⟨(R u7 Z1992 7),Z6108,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨Z2771,Z7120,Z2771,Z2771⟩⟩,⟨⟨(R u65 Z421 65),(R (R Z4791 u12 12) u76 76),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1352,Z5412,Z1352,Z1352⟩,⟨Z2194,Z6472,Z2194,Z2194⟩,⟨(R u121 Z2961 121),Z7377,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨Z680,(R (R Z4884 u12 12) u76 76),Z680,Z680⟩,⟨(R Z1579 u63 63),Z5578,(R Z1579 u63 63),(R Z1579 u63 63)⟩,⟨(R u126 Z2382 126),Z6746,(R u126 Z2382 126),(R u126 Z2382 126)⟩,⟨Z3375,Z7677,Z3375,Z3375⟩⟩,⟨⟨Z935,Z5049,Z935,Z935⟩,⟨Z1808,(R (R Z5810 u63 63) u127 127),Z1808,Z1808⟩,⟨Z2632,Z6893,Z2632,Z2632⟩,Z3610⟩⟩,⟨⟨⟨(R Z268 u5 5),Z3879,(R Z268 u5 5),(R Z268 u5 5)⟩,⟨Z1193,Z5316,Z1193,Z1193⟩,⟨(R u104 Z2059 104),Z6200,(R u104 Z2059 104),(R u104 Z2059 104)⟩,⟨Z2852,Z7161,Z2852,Z2852⟩⟩,⟨⟨Z483,(R (R (R (R Z4812 u12 12) u63 63) u76 76) u127 127),Z483,Z483⟩,⟨(R u28 Z1395 28),Z5438,(R u28 Z1395 28),(R u28 Z1395 28)⟩,⟨Z2233,Z6578,Z2233,Z2233⟩,⟨(R u121 Z3048 121),Z7440,(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨(R u7 Z720 7),Z4921,(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1640,(R (R Z5616 u63 63) u127 127),Z1640,Z1640⟩,⟨Z2428,Z6782,Z2428,Z2428⟩,⟨Z3427,Z7772,Z3427,Z3427⟩⟩,⟨⟨Z977,(R (R Z5147 u63 63) u127 127),Z977,Z977⟩,⟨(R (R u36 Z1839 36) u40 40),(R (R Z5851 u63 63) u127 127),(R (R u36 Z1839 36) u40 40),(R (R u36 Z1839 36) u40 40)⟩,⟨Z2658,Z6940,Z2658,Z2658⟩,Z3670⟩⟩,⟨⟨⟨(R u7 Z306 7),(R (R Z4753 u12 12) u76 76),(R u7 Z306 7),(R u7 Z306 7)⟩,⟨(R Z1229 u87 87),Z5344,(R Z1229 u87 87),(R Z1229 u87 87)⟩,⟨(R u57 Z2100 57),Z6284,(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨Z2905,Z7226,Z2905,Z2905⟩⟩,⟨⟨(R (R (R Z540 u67 67) u76 76) u79 79),(R (R Z4836 u12 12) u76 76),(R (R (R Z540 u67 67) u76 76) u79 79),(R (R (R Z540 u67 67) u76 76) u79 79)⟩,⟨Z1455,(R (R Z5480 u63 63) u127 127),Z1455,Z1455⟩,⟨(R u36 Z2253 36),Z6660,(R u36 Z2253 36),(R u36 Z2253 36)⟩,⟨(R u62 (R u57 Z3130 57) 62),Z7572,(R u62 (R u57 Z3130 57) 62),(R u62 (R u57 Z3130 57) 62)⟩⟩,⟨⟨(R (R Z805 u76 76) u79 79),Z4948,(R (R Z805 u76 76) u79 79),(R (R Z805 u76 76) u79 79)⟩,⟨(R u65 Z1700 65),Z5715,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2487,Z6833,Z2487,Z2487⟩,⟨Z3503,Z7812,Z3503,Z3503⟩⟩,⟨⟨(R u82 Z1012 82),(R (R Z5191 u63 63) u127 127),(R u82 Z1012 82),(R u82 Z1012 82)⟩,⟨Z1902,Z5972,Z1902,Z1902⟩,⟨(R u50 (R u36 Z2678 36) 50),Z7014,(R u50 (R u36 Z2678 36) 50),(R u50 (R u36 Z2678 36) 50)⟩,Z3739⟩⟩⟩,⟨⟨⟨⟨Z35,Z3822,Z35,Z35⟩,⟨Z1078,(R (R Z5234 u63 63) u127 127),Z1078,Z1078⟩,⟨Z1957,Z6044,Z1957,Z1957⟩,⟨(R Z2741 u54 54),Z7064,(R Z2741 u54 54),(R Z2741 u54 54)⟩⟩,⟨⟨(R u104 (R u71 Z367 71) 104),(R (R Z4776 u12 12) u76 76),(R u104 (R u71 Z367 71) 104),(R u104 (R u71 Z367 71) 104)⟩,⟨Z1282,Z5386,Z1282,Z1282⟩,⟨Z2166,Z6426,Z2166,Z2166⟩,⟨(R u121 Z2949 121),Z7303,(R u121 Z2949 121),(R u121 Z2949 121)⟩⟩,⟨⟨(R (R Z646 u69 69) u79 79),(R (R Z4869 u12 12) u76 76),(R (R Z646 u69 69) u79 79),(R (R Z646 u69 69) u79 79)⟩,⟨(R u62 Z1515 62),Z5532,(R u62 Z1515 62),(R u62 Z1515 62)⟩,⟨(R Z2316 u46 46),Z6731,(R Z2316 u46 46),(R Z2316 u46 46)⟩,⟨Z3326,Z7637,Z3326,Z3326⟩⟩,⟨⟨(R u82 Z895 82),Z4988,(R u82 Z895 82),(R u82 Z895 82)⟩,⟨(R Z1763 u114 114),Z5784,(R Z1763 u114 114),(R Z1763 u114 114)⟩,⟨(R (R u50 (R Z2584 u18 18) 50) u58 58),Z6878,(R (R u50 (R Z2584 u18 18) 50) u58 58),(R (R u50 (R Z2584 u18 18) 50) u58 58)⟩,Z3581⟩⟩,⟨⟨⟨(R u82 (R u65 Z71 65) 82),Z3859,(R u82 (R u65 Z71 65) 82),(R u82 (R u65 Z71 65) 82)⟩,⟨(R Z1126 u94 94),Z5289,(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨(R u7 Z1997 7),Z6128,(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u126 Z2812 126),Z7137,(R u126 Z2812 126),(R u126 Z2812 126)⟩⟩,⟨⟨(R u65 Z428 65),(R (R Z4796 u12 12) u76 76),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1379,(R (R Z5416 u63 63) u127 127),Z1379,Z1379⟩,⟨Z2210,Z6492,Z2210,Z2210⟩,⟨(R u126 (R u121 Z2992 121) 126),Z7385,(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨Z693,(R (R (R (R Z4888 u12 12) u63 63) u76 76) u127 127),Z693,Z693⟩,⟨(R (R (R Z1603 u79 79) u87 87) u127 127),(R (R Z5585 u63 63) u127 127),(R (R (R Z1603 u79 79) u87 87) u127 127),(R (R (R Z1603 u79 79) u87 87) u127 127)⟩,⟨(R u126 Z2390 126),Z6751,(R u126 Z2390 126),(R u126 Z2390 126)⟩,⟨Z3384,Z7701,Z3384,Z3384⟩⟩,⟨⟨(R Z943 u3 3),Z5068,(R Z943 u3 3),(R Z943 u3 3)⟩,⟨(R (R Z1816 u67 67) u100 100),(R (R Z5816 u63 63) u127 127),(R (R Z1816 u67 67) u100 100),(R (R Z1816 u67 67) u100 100)⟩,⟨Z2642,Z6898,Z2642,Z2642⟩,Z3620⟩⟩,⟨⟨⟨Z288,(R (R Z4735 u12 12) u76 76),Z288,Z288⟩,⟨Z1200,Z5324,Z1200,Z1200⟩,⟨(R u104 Z2072 104),Z6232,(R u104 Z2072 104),(R u104 Z2072 104)⟩,⟨(R Z2872 u127 127),Z7170,(R Z2872 u127 127),(R Z2872 u127 127)⟩⟩,⟨⟨(R Z487 u76 76),(R (R Z4819 u12 12) u76 76),(R Z487 u76 76),(R Z487 u76 76)⟩,⟨(R u28 Z1401 28),Z5456,(R u28 Z1401 28),(R u28 Z1401 28)⟩,⟨Z2237,Z6592,Z2237,Z2237⟩,⟨(R Z3069 u127 127),Z7458,(R Z3069 u127 127),(R Z3069 u127 127)⟩⟩,⟨⟨Z758,Z4926,Z758,Z758⟩,⟨(R (R Z1656 u94 94) u128 128),Z5628,(R (R Z1656 u94 94) u128 128),(R (R Z1656 u94 94) u128 128)⟩,⟨(R Z2449 u79 79),Z6807,(R Z2449 u79 79),(R Z2449 u79 79)⟩,⟨Z3445,Z7779,Z3445,Z3445⟩⟩,⟨⟨(R u28 Z987 28),(R (R Z5156 u63 63) u127 127),(R u28 Z987 28),(R u28 Z987 28)⟩,⟨Z1873,(R (R Z5865 u63 63) u127 127),Z1873,Z1873⟩,⟨Z2662,Z6965,Z2662,Z2662⟩,Z3707⟩⟩,⟨⟨⟨(R u7 (R (R Z317 u3 3) u5 5) 7),(R (R Z4758 u12 12) u76 76),(R u7 (R (R Z317 u3 3) u5 5) 7),(R u7 (R (R Z317 u3 3) u5 5) 7)⟩,⟨(R Z1233 u87 87),(R (R Z5351 u63 63) u127 127),(R Z1233 u87 87),(R Z1233 u87 87)⟩,⟨(R u121 Z2119 121),Z6304,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R u104 Z2914 104),Z7242,(R u104 Z2914 104),(R u104 Z2914 104)⟩⟩,⟨⟨(R (R Z545 u67 67) u79 79),(R (R Z4851 u12 12) u76 76),(R (R Z545 u67 67) u79 79),(R (R Z545 u67 67) u79 79)⟩,⟨Z1469,(R (R Z5487 u63 63) u127 127),Z1469,Z1469⟩,⟨(R Z2265 u12 12),Z6672,(R Z2265 u12 12),(R Z2265 u12 12)⟩,⟨(R u126 (R u121 Z3157 121) 126),Z7597,(R u126 (R u121 Z3157 121) 126),(R u126 (R u121 Z3157 121) 126)⟩⟩,⟨⟨(R (R Z809 u76 76) u79 79),Z4962,(R (R Z809 u76 76) u79 79),(R (R Z809 u76 76) u79 79)⟩,⟨Z1706,Z5730,Z1706,Z1706⟩,⟨(R u104 Z2495 104),Z6850,(R u104 Z2495 104),(R u104 Z2495 104)⟩,⟨Z3519,Z7821,Z3519,Z3519⟩⟩,⟨⟨Z1024,Z5200,Z1024,Z1024⟩,⟨Z1909,Z5996,Z1909,Z1909⟩,⟨(R u50 (R u36 Z2682 36) 50),Z7020,(R u50 (R u36 Z2682 36) 50),(R u50 (R u36 Z2682 36) 50)⟩,Z3759⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z3775,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R Z1046 u5 5),Z5208,(R Z1046 u5 5),(R Z1046 u5 5)⟩,⟨(R Z1921 u69 69),Z6008,(R Z1921 u69 69),(R Z1921 u69 69)⟩,⟨Z2710,Z7032,Z2710,Z2710⟩⟩,⟨⟨(R u7 Z336 7),(R (R Z4764 u12 12) u76 76),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R u57 Z1250 57),(R (R Z5372 u63 63) u127 127),(R u57 Z1250 57),(R u57 Z1250 57)⟩,⟨(R u121 Z2128 121),Z6326,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R Z2926 u128 128),Z7262,(R Z2926 u128 128),(R Z2926 u128 128)⟩⟩,⟨⟨Z611,(R (R Z4857 u12 12) u76 76),Z611,Z611⟩,⟨Z1487,Z5504,Z1487,Z1487⟩,⟨(R Z2289 u100 100),Z6708,(R Z2289 u100 100),(R Z2289 u100 100)⟩,⟨(R u126 Z3204 126),Z7605,(R u126 Z3204 126),(R u126 Z3204 126)⟩⟩,⟨⟨(R u82 (R u65 Z840 65) 82),Z4971,(R u82 (R u65 Z840 65) 82),(R u82 (R u65 Z840 65) 82)⟩,⟨(R u36 Z1723 36),Z5753,(R u36 Z1723 36),(R u36 Z1723 36)⟩,⟨(R u57 (R u50 Z2512 50) 57),Z6857,(R u57 (R u50 Z2512 50) 57),(R u57 (R u50 Z2512 50) 57)⟩,⟨Z3531,Z7849,Z3531,Z3531⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3827,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R (R Z1101 u18 18) u54 54),Z5243,(R (R Z1101 u18 18) u54 54),(R (R Z1101 u18 18) u54 54)⟩,⟨(R u104 Z1965 104),Z6076,(R u104 Z1965 104),(R u104 Z1965 104)⟩,⟨Z2758,Z7078,Z2758,Z2758⟩⟩,⟨⟨(R u1 Z389 1),(R (R Z4782 u12 12) u76 76),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u82 Z1322 82),Z5394,(R u82 Z1322 82),(R u82 Z1322 82)⟩,⟨Z2180,Z6448,Z2180,Z2180⟩,⟨(R u121 Z2954 121),Z7364,(R u121 Z2954 121),(R u121 Z2954 121)⟩⟩,⟨⟨Z652,(R (R (R (R Z4875 u12 12) u63 63) u76 76) u127 127),Z652,Z652⟩,⟨Z1553,(R (R Z5558 u63 63) u127 127),Z1553,Z1553⟩,⟨Z2342,Z6737,Z2342,Z2342⟩,⟨Z3351,Z7661,Z3351,Z3351⟩⟩,⟨⟨(R u82 Z911 82),(R (R Z5028 u63 63) u127 127),(R u82 Z911 82),(R u82 Z911 82)⟩,⟨(R u36 Z1773 36),Z5792,(R u36 Z1773 36),(R u36 Z1773 36)⟩,⟨Z2620,Z6884,Z2620,Z2620⟩,Z3587⟩⟩,⟨⟨⟨(R (R (R Z189 u67 67) u76 76) u100 100),Z3868,(R (R (R Z189 u67 67) u76 76) u100 100),(R (R (R Z189 u67 67) u76 76) u100 100)⟩,⟨(R u7 Z1141 7),(R (R Z5306 u63 63) u127 127),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u71 Z2016 71),Z6162,(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨Z2826,Z7146,Z2826,Z2826⟩⟩,⟨⟨Z459,(R (R Z4803 u12 12) u76 76),Z459,Z459⟩,⟨Z1387,Z5426,Z1387,Z1387⟩,⟨Z2223,Z6512,Z2223,Z2223⟩,⟨(R u57 Z3021 57),Z7395,(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨(R Z704 u94 94),(R (R Z4898 u12 12) u76 76),(R Z704 u94 94),(R Z704 u94 94)⟩,⟨(R u28 Z1611 28),(R (R Z5607 u63 63) u127 127),(R u28 Z1611 28),(R u28 Z1611 28)⟩,⟨Z2402,Z6761,Z2402,Z2402⟩,⟨Z3412,Z7720,Z3412,Z3412⟩⟩,⟨⟨(R (R Z966 u67 67) u87 87),Z5098,(R (R Z966 u67 67) u87 87),(R (R Z966 u67 67) u87 87)⟩,⟨(R u36 Z1826 36),Z5833,(R u36 Z1826 36),(R u36 Z1826 36)⟩,⟨Z2647,Z6913,Z2647,Z2647⟩,Z3647⟩⟩,⟨⟨⟨(R Z294 u69 69),(R (R Z4742 u12 12) u76 76),(R Z294 u69 69),(R Z294 u69 69)⟩,⟨Z1221,Z5333,Z1221,Z1221⟩,⟨(R u104 (R Z2081 u100 100) 104),Z6260,(R u104 (R Z2081 u100 100) 104),(R u104 (R Z2081 u100 100) 104)⟩,⟨(R (R Z2877 u87 87) u127 127),Z7193,(R (R Z2877 u87 87) u127 127),(R (R Z2877 u87 87) u127 127)⟩⟩,⟨⟨Z493,(R (R Z4828 u12 12) u76 76),Z493,Z493⟩,⟨(R u28 Z1412 28),Z5465,(R u28 Z1412 28),(R u28 Z1412 28)⟩,⟨Z2242,Z6620,Z2242,Z2242⟩,⟨(R Z3118 u128 128),Z7472,(R Z3118 u128 128),(R Z3118 u128 128)⟩⟩,⟨⟨Z782,Z4934,Z782,Z782⟩,⟨(R u1 Z1672 1),Z5648,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2454,Z6815,Z2454,Z2454⟩,⟨Z3470,Z7793,Z3470,Z3470⟩⟩,⟨⟨(R u82 Z999 82),(R (R Z5171 u63 63) u127 127),(R u82 Z999 82),(R u82 Z999 82)⟩,⟨(R Z1893 u5 5),(R (R Z5870 u63 63) u127 127),(R Z1893 u5 5),(R Z1893 u5 5)⟩,⟨(R u50 Z2667 50),Z6988,(R u50 Z2667 50),(R u50 Z2667 50)⟩,Z3715⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3782,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1067,Z5224,Z1067,Z1067⟩,⟨(R (R (R Z1945 u40 40) u46 46) u54 54),Z6024,(R (R (R Z1945 u40 40) u46 46) u54 54),(R (R (R Z1945 u40 40) u46 46) u54 54)⟩,⟨(R Z2717 u100 100),Z7047,(R Z2717 u100 100),(R Z2717 u100 100)⟩⟩,⟨⟨(R u7 Z342 7),(R (R Z4768 u12 12) u76 76),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R u121 Z1270 121),Z5377,(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2151,Z6344,Z2151,Z2151⟩,⟨(R u57 Z2942 57),Z7270,(R u57 Z2942 57),(R u57 Z2942 57)⟩⟩,⟨⟨(R Z621 u5 5),(R (R Z4861 u12 12) u76 76),(R Z621 u5 5),(R Z621 u5 5)⟩,⟨(R Z1498 u94 94),Z5511,(R Z1498 u94 94),(R Z1498 u94 94)⟩,⟨(R (R Z2293 u76 76) u100 100),Z6715,(R (R Z2293 u76 76) u100 100),(R (R Z2293 u76 76) u100 100)⟩,⟨Z3318,Z7612,Z3318,Z3318⟩⟩,⟨⟨(R u65 Z849 65),Z4977,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u50 Z1732 50),Z5766,(R u50 Z1732 50),(R u50 Z1732 50)⟩,⟨(R u121 Z2547 121),Z6863,(R u121 Z2547 121),(R u121 Z2547 121)⟩,Z3547⟩⟩,⟨⟨⟨(R u82 (R u65 Z64 65) 82),Z3833,(R u82 (R u65 Z64 65) 82),(R u82 (R u65 Z64 65) 82)⟩,⟨Z1106,Z5268,Z1106,Z1106⟩,⟨Z1975,Z6092,Z1975,Z1975⟩,⟨Z2767,Z7111,Z2767,Z2767⟩⟩,⟨⟨(R u1 Z405 1),(R (R Z4788 u12 12) u76 76),(R u1 Z405 1),(R u1 Z405 1)⟩,⟨(R u28 Z1346 28),(R (R Z5402 u63 63) u127 127),(R u28 Z1346 28),(R u28 Z1346 28)⟩,⟨Z2187,Z6468,Z2187,Z2187⟩,⟨(R u121 Z2958 121),Z7371,(R u121 Z2958 121),(R u121 Z2958 121)⟩⟩,⟨⟨Z663,(R (R Z4880 u12 12) u76 76),Z663,Z663⟩,⟨Z1574,Z5569,Z1574,Z1574⟩,⟨Z2347,Z6742,Z2347,Z2347⟩,⟨Z3357,Z7674,Z3357,Z3357⟩⟩,⟨⟨(R (R u82 Z915 82) u114 114),(R (R Z5041 u63 63) u127 127),(R (R u82 Z915 82) u114 114),(R (R u82 Z915 82) u114 114)⟩,⟨Z1802,Z5800,Z1802,Z1802⟩,⟨Z2626,Z6889,Z2626,Z2626⟩,Z3606⟩⟩,⟨⟨⟨Z247,Z3876,Z247,Z247⟩,⟨(R u7 Z1148 7),(R (R Z5311 u63 63) u127 127),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u71 Z2022 71),Z6184,(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨Z2848,Z7154,Z2848,Z2848⟩⟩,⟨⟨Z472,(R (R Z4809 u12 12) u76 76),Z472,Z472⟩,⟨(R Z1391 u92 92),Z5433,(R Z1391 u92 92),(R Z1391 u92 92)⟩,⟨Z2228,Z6532,Z2228,Z2228⟩,⟨(R u57 Z3034 57),Z7436,(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨(R u7 Z714 7),(R (R (R (R Z4902 u12 12) u63 63) u76 76) u127 127),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨Z1620,Z5613,Z1620,Z1620⟩,⟨Z2423,Z6773,Z2423,Z2423⟩,⟨Z3422,Z7730,Z3422,Z3422⟩⟩,⟨⟨Z970,(R (R Z5114 u63 63) u127 127),Z970,Z970⟩,⟨(R u36 Z1833 36),Z5845,(R u36 Z1833 36),(R u36 Z1833 36)⟩,⟨Z2655,Z6928,Z2655,Z2655⟩,Z3663⟩⟩,⟨⟨⟨(R Z298 u69 69),(R (R Z4749 u12 12) u76 76),(R Z298 u69 69),(R Z298 u69 69)⟩,⟨Z1226,(R (R Z5339 u63 63) u127 127),Z1226,Z1226⟩,⟨(R u57 Z2089 57),Z6271,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R (R Z2900 u54 54) u64 64),Z7221,(R (R Z2900 u54 54) u64 64),(R (R Z2900 u54 54) u64 64)⟩⟩,⟨⟨(R (R Z518 u3 3) u12 12),(R (R Z4833 u12 12) u76 76),(R (R Z518 u3 3) u12 12),(R (R Z518 u3 3) u12 12)⟩,⟨(R u28 (R Z1420 u12 12) 28),(R (R Z5472 u63 63) u127 127),(R u28 (R Z1420 u12 12) 28),(R u28 (R Z1420 u12 12) 28)⟩,⟨(R u36 Z2247 36),Z6647,(R u36 Z2247 36),(R u36 Z2247 36)⟩,⟨(R (R Z3123 u92 92) u128 128),Z7484,(R (R Z3123 u92 92) u128 128),(R (R Z3123 u92 92) u128 128)⟩⟩,⟨⟨Z799,Z4942,Z799,Z799⟩,⟨(R u65 Z1694 65),(R (R Z5652 u63 63) u127 127),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R (R (R Z2480 u40 40) u46 46) u64 64),Z6823,(R (R (R Z2480 u40 40) u46 46) u64 64),(R (R (R Z2480 u40 40) u46 46) u64 64)⟩,⟨Z3498,Z7801,Z3498,Z3498⟩⟩,⟨⟨Z1006,Z5188,Z1006,Z1006⟩,⟨Z1898,Z5960,Z1898,Z1898⟩,⟨(R u36 Z2672 36),Z7009,(R u36 Z2672 36),(R u36 Z2672 36)⟩,Z3733⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3805,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R Z1074 u69 69),Z5231,(R Z1074 u69 69),(R Z1074 u69 69)⟩,⟨(R u104 Z1952 104),Z6032,(R u104 Z1952 104),(R u104 Z1952 104)⟩,⟨Z2732,Z7059,Z2732,Z2732⟩⟩,⟨⟨(R u104 (R u71 Z364 71) 104),(R (R Z4773 u12 12) u76 76),(R u104 (R u71 Z364 71) 104),(R u104 (R u71 Z364 71) 104)⟩,⟨(R u121 Z1277 121),(R (R Z5381 u63 63) u127 127),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R (R Z2161 u46 46) u58 58),Z6416,(R (R Z2161 u46 46) u58 58),(R (R Z2161 u46 46) u58 58)⟩,⟨(R u57 Z2946 57),Z7298,(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨Z631,(R (R Z4866 u12 12) u76 76),Z631,Z631⟩,⟨(R u62 Z1509 62),Z5517,(R u62 Z1509 62),(R u62 Z1509 62)⟩,⟨Z2308,Z6725,Z2308,Z2308⟩,⟨Z3322,Z7622,Z3322,Z3322⟩⟩,⟨⟨(R u65 Z856 65),Z4983,(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R Z1760 u100 100),Z5779,(R Z1760 u100 100),(R Z1760 u100 100)⟩,⟨(R Z2556 u114 114),Z6868,(R Z2556 u114 114),(R Z2556 u114 114)⟩,Z3568⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3841,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u82 Z1115 82),Z5277,(R u82 Z1115 82),(R u82 Z1115 82)⟩,⟨(R u7 Z1993 7),Z6112,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u126 Z2800 126),Z7122,(R u126 Z2800 126),(R u126 Z2800 126)⟩⟩,⟨⟨(R u65 Z422 65),(R (R Z4792 u12 12) u76 76),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1358,Z5413,Z1358,Z1358⟩,⟨Z2196,Z6480,Z2196,Z2196⟩,⟨(R u121 Z2962 121),Z7379,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨Z683,(R (R Z4885 u12 12) u76 76),Z683,Z683⟩,⟨Z1580,(R (R Z5580 u63 63) u127 127),Z1580,Z1580⟩,⟨(R u126 Z2384 126),Z6747,(R u126 Z2384 126),(R u126 Z2384 126)⟩,⟨Z3376,Z7683,Z3376,Z3376⟩⟩,⟨⟨(R Z938 u3 3),Z5052,(R Z938 u3 3),(R Z938 u3 3)⟩,⟨(R (R Z1813 u67 67) u100 100),Z5812,(R (R Z1813 u67 67) u100 100),(R (R Z1813 u67 67) u100 100)⟩,⟨Z2634,Z6894,Z2634,Z2634⟩,Z3611⟩⟩,⟨⟨⟨(R Z269 u5 5),Z3881,(R Z269 u5 5),(R Z269 u5 5)⟩,⟨Z1195,Z5317,Z1195,Z1195⟩,⟨(R u104 Z2064 104),Z6210,(R u104 Z2064 104),(R u104 Z2064 104)⟩,⟨Z2854,Z7162,Z2854,Z2854⟩⟩,⟨⟨Z484,(R (R Z4813 u12 12) u76 76),Z484,Z484⟩,⟨(R u28 Z1396 28),Z5439,(R u28 Z1396 28),(R u28 Z1396 28)⟩,⟨Z2234,Z6579,Z2234,Z2234⟩,⟨(R u121 Z3058 121),Z7453,(R u121 Z3058 121),(R u121 Z3058 121)⟩⟩,⟨⟨(R u7 Z722 7),Z4922,(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R (R Z1653 u92 92) u94 94),Z5617,(R (R Z1653 u92 92) u94 94),(R (R Z1653 u92 92) u94 94)⟩,⟨Z2429,Z6787,Z2429,Z2429⟩,⟨Z3428,Z7773,Z3428,Z3428⟩⟩,⟨⟨(R u28 Z978 28),Z5148,(R u28 Z978 28),(R u28 Z978 28)⟩,⟨(R (R u36 Z1841 36) u40 40),(R (R Z5852 u63 63) u127 127),(R (R u36 Z1841 36) u40 40),(R (R u36 Z1841 36) u40 40)⟩,⟨Z2659,Z6942,Z2659,Z2659⟩,Z3672⟩⟩,⟨⟨⟨(R u7 Z314 7),(R (R Z4754 u12 12) u76 76),(R u7 Z314 7),(R u7 Z314 7)⟩,⟨(R Z1230 u87 87),Z5348,(R Z1230 u87 87),(R Z1230 u87 87)⟩,⟨(R u121 Z2112 121),Z6288,(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨(R u104 Z2907 104),Z7229,(R u104 Z2907 104),(R u104 Z2907 104)⟩⟩,⟨⟨(R (R (R Z541 u67 67) u76 76) u79 79),(R (R (R (R Z4837 u12 12) u63 63) u76 76) u127 127),(R (R (R Z541 u67 67) u76 76) u79 79),(R (R (R Z541 u67 67) u76 76) u79 79)⟩,⟨Z1459,Z5484,Z1459,Z1459⟩,⟨Z2254,Z6662,Z2254,Z2254⟩,⟨(R u62 (R u57 Z3131 57) 62),Z7579,(R u62 (R u57 Z3131 57) 62),(R u62 (R u57 Z3131 57) 62)⟩⟩,⟨⟨(R (R Z806 u76 76) u79 79),Z4949,(R (R Z806 u76 76) u79 79),(R (R Z806 u76 76) u79 79)⟩,⟨(R u65 Z1701 65),(R (R Z5716 u63 63) u127 127),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R u104 Z2489 104),Z6835,(R u104 Z2489 104),(R u104 Z2489 104)⟩,⟨Z3505,Z7813,Z3505,Z3505⟩⟩,⟨⟨Z1015,(R (R Z5192 u63 63) u127 127),Z1015,Z1015⟩,⟨Z1903,Z5980,Z1903,Z1903⟩,⟨(R u50 Z2679 50),Z7015,(R u50 Z2679 50),(R u50 Z2679 50)⟩,Z3750⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z3823,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1079,Z5236,Z1079,Z1079⟩,⟨Z1960,Z6052,Z1960,Z1960⟩,⟨(R Z2744 u54 54),Z7065,(R Z2744 u54 54),(R Z2744 u54 54)⟩⟩,⟨⟨(R u71 Z368 71),(R (R Z4777 u12 12) u76 76),(R u71 Z368 71),(R u71 Z368 71)⟩,⟨Z1288,Z5388,Z1288,Z1288⟩,⟨Z2167,Z6427,Z2167,Z2167⟩,⟨(R u121 Z2950 121),Z7323,(R u121 Z2950 121),(R u121 Z2950 121)⟩⟩,⟨⟨(R (R Z647 u69 69) u79 79),(R (R Z4871 u12 12) u76 76),(R (R Z647 u69 69) u79 79),(R (R Z647 u69 69) u79 79)⟩,⟨(R u62 Z1516 62),(R (R Z5541 u63 63) u127 127),(R u62 Z1516 62),(R u62 Z1516 62)⟩,⟨(R Z2318 u46 46),Z6732,(R Z2318 u46 46),(R Z2318 u46 46)⟩,⟨Z3331,Z7652,Z3331,Z3331⟩⟩,⟨⟨(R u82 Z901 82),(R (R Z4990 u63 63) u127 127),(R u82 Z901 82),(R u82 Z901 82)⟩,⟨(R (R Z1764 u100 100) u114 114),(R (R Z5785 u63 63) u127 127),(R (R Z1764 u100 100) u114 114),(R (R Z1764 u100 100) u114 114)⟩,⟨(R (R (R u50 (R Z2585 u18 18) 50) u54 54) u58 58),Z6879,(R (R (R u50 (R Z2585 u18 18) 50) u54 54) u58 58),(R (R (R u50 (R Z2585 u18 18) 50) u54 54) u58 58)⟩,Z3582⟩⟩,⟨⟨⟨Z141,Z3860,Z141,Z141⟩,⟨(R u7 Z1132 7),Z5290,(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u104 (R u71 Z2007 71) 104),Z6136,(R u104 (R u71 Z2007 71) 104),(R u104 (R u71 Z2007 71) 104)⟩,⟨(R u126 Z2813 126),Z7139,(R u126 Z2813 126),(R u126 Z2813 126)⟩⟩,⟨⟨(R u65 Z430 65),(R (R Z4797 u12 12) u76 76),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1381,(R (R Z5417 u63 63) u127 127),Z1381,Z1381⟩,⟨Z2212,Z6500,Z2212,Z2212⟩,⟨(R u126 (R u121 Z2997 121) 126),Z7386,(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩⟩,⟨⟨Z696,(R (R Z4894 u12 12) u76 76),Z696,Z696⟩,⟨(R (R (R Z1604 u79 79) u87 87) u127 127),(R (R Z5586 u63 63) u127 127),(R (R (R Z1604 u79 79) u87 87) u127 127),(R (R (R Z1604 u79 79) u87 87) u127 127)⟩,⟨(R u126 Z2391 126),Z6756,(R u126 Z2391 126),(R u126 Z2391 126)⟩,⟨Z3385,Z7706,Z3385,Z3385⟩⟩,⟨⟨Z945,(R (R Z5072 u63 63) u127 127),Z945,Z945⟩,⟨(R Z1817 u67 67),Z5828,(R Z1817 u67 67),(R Z1817 u67 67)⟩,⟨Z2643,Z6899,Z2643,Z2643⟩,Z3627⟩⟩,⟨⟨⟨Z289,(R (R Z4736 u12 12) u76 76),Z289,Z289⟩,⟨Z1203,Z5325,Z1203,Z1203⟩,⟨(R u104 Z2076 104),Z6236,(R u104 Z2076 104),(R u104 Z2076 104)⟩,⟨(R (R Z2873 u87 87) u127 127),Z7179,(R (R Z2873 u87 87) u127 127),(R (R Z2873 u87 87) u127 127)⟩⟩,⟨⟨(R Z488 u76 76),(R (R Z4822 u12 12) u76 76),(R Z488 u76 76),(R Z488 u76 76)⟩,⟨(R u28 Z1403 28),Z5460,(R u28 Z1403 28),(R u28 Z1403 28)⟩,⟨Z2238,Z6596,Z2238,Z2238⟩,⟨Z3071,Z7459,Z3071,Z3071⟩⟩,⟨⟨Z773,Z4927,Z773,Z773⟩,⟨(R (R (R Z1658 u92 92) u94 94) u128 128),Z5630,(R (R (R Z1658 u92 92) u94 94) u128 128),(R (R (R Z1658 u92 92) u94 94) u128 128)⟩,⟨(R (R Z2450 u79 79) u127 127),Z6810,(R (R Z2450 u79 79) u127 127),(R (R Z2450 u79 79) u127 127)⟩,⟨Z3446,Z7780,Z3446,Z3446⟩⟩,⟨⟨(R u28 Z988 28),Z5157,(R u28 Z988 28),(R u28 Z988 28)⟩,⟨Z1876,Z5866,Z1876,Z1876⟩,⟨Z2663,Z6967,Z2663,Z2663⟩,Z3708⟩⟩,⟨⟨⟨(R u71 Z322 71),(R (R Z4759 u12 12) u76 76),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨Z1235,Z5366,Z1235,Z1235⟩,⟨(R u121 Z2121 121),Z6308,(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨(R u104 Z2916 104),Z7244,(R u104 Z2916 104),(R u104 Z2916 104)⟩⟩,⟨⟨Z599,(R (R Z4852 u12 12) u76 76),Z599,Z599⟩,⟨Z1470,(R (R Z5493 u63 63) u127 127),Z1470,Z1470⟩,⟨Z2269,Z6694,Z2269,Z2269⟩,⟨(R u62 Z3183 62),Z7599,(R u62 Z3183 62),(R u62 Z3183 62)⟩⟩,⟨⟨Z811,(R (R Z4965 u63 63) u127 127),Z811,Z811⟩,⟨Z1712,(R (R Z5731 u63 63) u127 127),Z1712,Z1712⟩,⟨(R u104 Z2498 104),Z6852,(R u104 Z2498 104),(R u104 Z2498 104)⟩,⟨Z3521,Z7827,Z3521,Z3521⟩⟩,⟨⟨Z1025,Z5204,Z1025,Z1025⟩,⟨Z1911,Z6000,Z1911,Z1911⟩,⟨(R u36 Z2683 36),Z7023,(R u36 Z2683 36),(R u36 Z2683 36)⟩,Z3760⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p37757 ok37757)
